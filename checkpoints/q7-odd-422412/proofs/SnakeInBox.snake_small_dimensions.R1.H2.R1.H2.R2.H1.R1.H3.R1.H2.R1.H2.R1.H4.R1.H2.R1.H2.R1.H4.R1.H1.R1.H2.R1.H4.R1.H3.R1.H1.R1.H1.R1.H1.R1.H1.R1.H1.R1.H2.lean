import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1428847 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 10940022812) (lf 155655) (lf 155655)) (lf 3288703019) (lf 6510288921) (lf 139104933028053)) (node (node (lf 7674638256168252850316) (lf 123156980039726) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 7852171315) (lf 8265136760400524181660) (lf 8658034801)) (node (node (lf 51129237069837) (lf 126458870415456) (lf 51129237069837) (lf 51129237069837)) (lf 1630279) (lf 127558852821190) (lf 3227973)) (node (lf 8265006124671624741008) (lf 15101206733) (lf 132507057627309) (lf 3342709))) (node (node (node (lf 13355835527) (lf 95668115193886) (lf 13355835527) (lf 13355835527)) (lf 1360113478899417126) (lf 12765570287955625001034) (lf 113643749955258445950943320)) (node (node (lf 1237015) (lf 126456320278586) (lf 1237015) (lf 1237015)) (lf 1405189058262892584) (lf 14967070879) (lf 3375377)) (node (node (lf 10551960966121102983190) (lf 16913309820) (lf 10551960966121102983190) (lf 10551960966121102983190)) (lf 7047159881) (lf 132506789404873) (lf 3359067)) (node (lf 1876137) (lf 1728595) (lf 132507057856721) (lf 3539325))) (node (node (node (lf 24740957921293) (lf 11678277678) (lf 24740957921293) (lf 24740957921293)) (lf 11216124826914660876304) (lf 9224362949183415074970) (lf 16846315739)) (node (node (lf 88520954929301) (lf 16644571256) (lf 88520954929301) (lf 88520954929301)) (lf 33539064504349) (lf 123709622460577) (lf 3522847)) (node (lf 18144022470673) (lf 15772377291) (lf 1630362445917274154) (lf 3309923)) (node (lf 15503515783) (lf 6241853525) (lf 13651122103080490647634) (lf 9664225296))) (node (node (node (lf 10671497359) (lf 15436374118) (lf 10671497359) (lf 10671497359)) (lf 8855234388183685070992) (lf 68725718491165) (lf 139105067180253)) (node (node (lf 32437673615371) (lf 16241942642) (lf 32437673615371) (lf 32437673615371)) (lf 1663171) (lf 860261) (lf 3162419)) (node (lf 106113677910161) (lf 14966989003) (lf 68727060930667) (lf 3375473)) (node (lf 58827026571307) (lf 5973368855) (lf 2007157) (lf 95667712540696)))) (node (node (node (node (lf 13020446854) (lf 13087506460) (lf 13020446854) (lf 13020446854)) (lf 7315267629) (lf 123709622493337) (lf 9298276040563618513108)) (node (node (lf 1812127763) (lf 128654538260526) (lf 1812127763) (lf 1812127763)) (lf 16443154611) (lf 9298167940976408625308) (lf 3187075)) (node (node (lf 121506840682651) (lf 136354475212896) (lf 121506840682651) (lf 121506840682651)) (lf 15503794375) (lf 1908841) (lf 3162439)) (node (lf 352291) (lf 16174948553) (lf 9298226494919463764140) (lf 3424633))) (node (node (node (lf 7305658333200028598407) (lf 13087522846) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524510375) (lf 122610379350227) (lf 136905641238745)) (node (node (lf 2080579607) (lf 136351925076026) (lf 2080579607) (lf 2080579607)) (lf 32439015923739) (lf 70925010280481) (lf 3391763)) (node (node (lf 88521357615255) (lf 136354877866086) (lf 88521357615255) (lf 88521357615255)) (lf 14564335817) (lf 136905372803273) (lf 3539291)) (node (lf 1026919682631073954) (lf 6107586579) (lf 132506990739664) (lf 3441023))) (node (node (node (lf 112160656195725) (lf 1573027) (lf 112160656195725) (lf 112160656195725)) (lf 97318524493969) (lf 53332555817037) (lf 16846119099)) (node (node (lf 7969714099905612644488) (lf 15033172035) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 68723570860061) (lf 1013431976446263456) (lf 3326245)) (node (lf 53328528793617) (lf 7315497035) (lf 138004616011979) (lf 3424615)) (node (lf 2751782921) (lf 14564368595) (lf 138005152948451) (lf 9664503824))) (node (node (node (lf 783713206245908614) (lf 16107462768) (lf 783713206245908614) (lf 783713206245908614)) (lf 1466419) (lf 139103322218715) (lf 139105000128732)) (node (node (lf 85231410240267290920763402) (lf 16913031292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 696393) (lf 1908965) (lf 3211577)) (node (lf 106113677893785) (lf 114362766901390) (lf 68727060930637) (lf 3482023)) (node (lf 58827026554891) (lf 6376022087) (lf 68727329415221) (lf 13087473688)))) (node (node (node (node (lf 2617368583) (lf 126454307012636) (lf 2617368583) (lf 2617368583)) (lf 15906218155) (lf 136904298930329) (lf 9298276040562678857908)) (node (node (lf 5570256915) (lf 138550143057966) (lf 5570256915) (lf 5570256915)) (lf 11946737814) (lf 6510338079) (lf 3293443)) (node (node (lf 990878240020267148) (lf 15704342629) (lf 990878240020267148) (lf 990878240020267148)) (lf 1035937878814244998) (lf 66527500755017) (lf 3342667)) (node (lf 1400995) (lf 16174948497) (lf 62129722695761) (lf 3187075))) (node (node (node (lf 900812294652559497) (lf 15369224222) (lf 900812294652559497) (lf 900812294652559497)) (lf 96768768688270) (lf 138003542139035) (lf 136905574121688)) (node (node (lf 87421443301511) (lf 14631305306) (lf 87421443301511) (lf 87421443301511)) (lf 1414162721943142426) (lf 106390194929471084095471648) (lf 3391773)) (node (node (lf 87421577519247) (lf 136355146301546) (lf 87421577519247) (lf 87421577519247)) (lf 1663051) (lf 8855486620552901755048) (lf 3408225)) (node (lf 10846892702916925472774) (lf 133605361361107) (lf 1085497268139327664) (lf 83572547584016))) (node (node (node (lf 17043571204107) (lf 14630469667) (lf 17043571204107) (lf 17043571204107)) (lf 106114751766673) (lf 51133398294557) (lf 68726792364093)) (node (node (lf 32437673631771) (lf 1876163) (lf 32437673631771) (lf 32437673631771)) (lf 12953452704) (lf 106994141352965631956762658) (lf 3309867)) (node (lf 53328528744465) (lf 14027432139) (lf 129207851638955) (lf 3342697)) (node (lf 7046897705) (lf 16443449557) (lf 134706483585203) (lf 131951059927056))) (node (node (node (lf 82209907429036952849072136) (lf 16644333688) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11289920812058490978322) (lf 139103053766813) (lf 1056863)) (node (node (lf 120409073885339) (lf 126458467762266) (lf 120409073885339) (lf 120409073885339)) (lf 1745091) (lf 57731273482311) (lf 3440955)) (node (lf 123708011454621) (lf 1712209) (lf 139104396091627) (lf 3391859)) (node (lf 129204361732267) (lf 12617996333166321254422) (lf 112434676543674628493180980) (lf 15369175064)))) (node (node (node (node (lf 10134560903) (lf 136349911810076) (lf 10134560903) (lf 10134560903)) (lf 1062946280693907596) (lf 1794139) (lf 7986896999)) (node (node (lf 46731190542357) (lf 119859250413626) (lf 46731190542357) (lf 46731190542357)) (lf 11946737814) (lf 15101321435) (lf 3514795)) (node (node (lf 18144022454287) (lf 16242221170) (lf 18144022454287) (lf 18144022454287)) (lf 7047028807) (lf 108807456308923179341512744) (lf 3424599)) (node (lf 1417379) (lf 132506252353737) (lf 13577380161132188991568) (lf 3416479))) (node (node (node (lf 5033287691) (lf 133051511095326) (lf 5033287691) (lf 5033287691)) (lf 62125695688749) (lf 9224371956933029675210) (lf 16980599019)) (node (node (lf 86871620378758) (lf 15436611686) (lf 86871620378758) (lf 86871620378758)) (lf 137451504287914) (lf 123710025179297) (lf 3408159)) (node (node (lf 999887088878010510) (lf 138554572243056) (lf 999887088878010510) (lf 999887088878010510)) (lf 12175328511995280900106) (lf 59930565173323) (lf 3514795)) (node (lf 15503532199) (lf 5973385299) (lf 64329148555315) (lf 10939924496))) (node (node (node (lf 25840603750411) (lf 1876003) (lf 25840603750411) (lf 25840603750411)) (lf 132504104607913) (lf 68725987057741) (lf 14020102025498287898684)) (node (node (lf 32437539397643) (lf 15705071722) (lf 32437539397643) (lf 32437539397643)) (lf 614467) (lf 8929260084949279064226) (lf 3457327)) (node (lf 123705863954589) (lf 14832771277) (lf 1062978719843958954) (lf 3506539)) (node (lf 15637815465) (lf 16443416725) (lf 1126034063570518194) (lf 85772107743256))) (node (node (node (lf 114910844690577) (lf 12886327342) (lf 114910844690577) (lf 114910844690577)) (lf 1089973376486105250) (lf 123709890863261) (lf 2048222)) (node (node (lf 119859250954395) (lf 136354072559706) (lf 119859250954395) (lf 119859250954395)) (lf 1745101) (lf 13208400238163494748198) (lf 3350935)) (node (lf 123708011454609) (lf 62128917192777) (lf 139104127639725) (lf 3539315)) (node (lf 1053937981860438178) (lf 1777753) (lf 136905641320629) (lf 133051108442136))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 95667980976156) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 3020251149) (lf 8120901657) (lf 139104933028021)) (node (node (lf 7674638256168252850312) (lf 11677769774) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7852204085) (lf 9298167940976811344028) (lf 8658034785)) (node (node (lf 51131384569883) (lf 128657893703776) (lf 51131384569883) (lf 51131384569883)) (lf 6912811079) (lf 127558852821158) (lf 3260741)) (node (lf 8265006124671490523280) (lf 16174948557) (lf 139104127393965) (lf 3252619))) (node (node (node (lf 11208417415) (lf 102265185058846) (lf 11208417415) (lf 11208417415)) (lf 1360113478899417102) (lf 12765570287955625000986) (lf 113643749955258445950943288)) (node (node (lf 17044108140563) (lf 128655343566906) (lf 17044108140563) (lf 17044108140563)) (lf 1531963) (lf 1826975) (lf 3457297)) (node (node (lf 10551960966121102983182) (lf 128658296356966) (lf 10551960966121102983182) (lf 10551960966121102983182)) (lf 14027399367) (lf 132506789404841) (lf 3391835)) (node (lf 1482925) (lf 6107603027) (lf 132507057856689) (lf 3359103))) (node (node (node (lf 42333143965709) (lf 12482723875) (lf 42333143965709) (lf 42333143965709)) (lf 106114751783085) (lf 9224371956382669815962) (lf 16846315707)) (node (node (lf 88520954929289) (lf 16913006716) (lf 88520954929289) (lf 88520954929289)) (lf 68723570860085) (lf 1013431976714764496) (lf 3178789)) (node (lf 53328528793629) (lf 1053962173263995074) (lf 1630361895557480490) (lf 3342691)) (node (lf 8486285992611741450374) (lf 7852466261) (lf 13651122103080490647602) (lf 13087408144))) (node (node (node (lf 10671480967) (lf 15704342563) (lf 10671480967) (lf 10671480967)) (lf 8855301943827497320592) (lf 105181121517887267174711324) (lf 139104664527069)) (node (node (lf 50029859659787) (lf 16643981379) (lf 50029859659787) (lf 50029859659787)) (lf 1728707) (lf 893029) (lf 3277107)) (node (lf 123705863954577) (lf 14966939847) (lf 62129722712109) (lf 3408241)) (node (lf 58827831877675) (lf 6376071239) (lf 68727597867123) (lf 102264782405656)))) (node (node (node (node (lf 1105927) (lf 119857237147676) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 136903762026649) (lf 9298276040563618513076)) (node (node (lf 3422740499) (lf 131953073193006) (lf 3422740499) (lf 3422740499)) (lf 16443154581) (lf 1826911) (lf 3195139)) (node (node (lf 720662262378037388) (lf 138553498501216) (lf 720662262378037388) (lf 720662262378037388)) (lf 13490512007) (lf 66528037642343) (lf 3211591)) (node (lf 417827) (lf 14027399313) (lf 9298240007367613317292) (lf 3449251))) (node (node (node (lf 13745036271623) (lf 119857371365406) (lf 13745036271623) (lf 13745036271623)) (lf 97318524510351) (lf 122610379350171) (lf 136905574121688)) (node (node (lf 1677910023) (lf 138550948364346) (lf 1677910023) (lf 1677910023)) (lf 1414163272303001642) (lf 106390194929471084095537232) (lf 3490067)) (node (node (lf 122606352326811) (lf 138553901154406) (lf 122606352326811) (lf 122606352326811)) (lf 15638077641) (lf 136905372803241) (lf 3244381)) (node (lf 1368103) (lf 7718199315) (lf 132506990739632) (lf 3473791))) (node (node (node (lf 112161729937549) (lf 1597475) (lf 112161729937549) (lf 112161729937549)) (lf 132503030849705) (lf 68725987057755) (lf 9298289549712696230074)) (node (node (lf 972865490711134356) (lf 15033983072) (lf 972865490711134356) (lf 972865490711134356)) (lf 68723570745373) (lf 1859683) (lf 3211559)) (node (lf 18143888220177) (lf 6241787981) (lf 130307900137643) (lf 3457383)) (node (lf 7046766631) (lf 14832804051) (lf 138005152948403) (lf 15369109520))) (node (node (node (lf 1187857) (lf 16241279011) (lf 1187857) (lf 1187857)) (lf 63225878454323) (lf 123709890977949) (lf 139105000063196)) (node (node (lf 85232590957988797898440714) (lf 123159932829786) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 11953940565911115726914) (lf 1941733) (lf 3326265)) (node (lf 123705863938201) (lf 122059750981774) (lf 68727060930605) (lf 3506545)) (node (lf 58827831861259) (lf 5570617367) (lf 68727597867093) (lf 119856968712216)))) (node (node (node (node (lf 4764852231) (lf 128653330300956) (lf 4764852231) (lf 4764852231)) (lf 11879686285) (lf 136903761928345) (lf 8121147507)) (node (node (lf 82814444134824463330082835) (lf 12886425658) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1458342) (lf 778331) (lf 3326211)) (node (node (lf 990879889489035404) (lf 15705350250) (lf 990879889489035404) (lf 990879889489035404)) (lf 1646665) (lf 66527500754985) (lf 3277139)) (node (lf 1466531) (lf 132506252353741) (lf 62129722695729) (lf 3219847))) (node (node (node (lf 1006739467) (lf 126454441230366) (lf 1006739467) (lf 1006739467)) (lf 96768768655502) (lf 120410684874907) (lf 16712007896)) (node (node (lf 10671562903) (lf 15033958496) (lf 10671562903) (lf 10671562903)) (lf 102816351084699) (lf 106390194929471083827036192) (lf 3490077)) (node (node (lf 122606218043535) (lf 138554169589866) (lf 122606218043535) (lf 122606218043535)) (lf 58829979623499) (lf 9150634525732254580904) (lf 3440993)) (node (lf 10847144904496058220550) (lf 119860996235458) (lf 1990771) (lf 85771570872336))) (node (node (node (lf 25839664226315) (lf 14631067738) (lf 25839664226315) (lf 25839664226315)) (lf 132504104607917) (lf 68725718605853) (lf 14020102025498824900700)) (node (node (lf 50029859676187) (lf 15435874371) (lf 50029859676187) (lf 50029859676187)) (lf 12953452704) (lf 106994141370980030466244642) (lf 3359023)) (node (lf 88521357631641) (lf 14832738507) (lf 138004481532075) (lf 3359083)) (node (lf 89464347826477860678582280) (lf 14564368533) (lf 138005018599603) (lf 133050571571216))) (node (node (node (lf 97317584773263) (lf 16912449571) (lf 97317584773263) (lf 97317584773263)) (lf 12550840499) (lf 139103322218709) (lf 974943)) (node (node (lf 120409073901723) (lf 128657491050586) (lf 120409073901723) (lf 120409073901723)) (lf 1679561) (lf 13208400238713586335814) (lf 3473723)) (node (lf 106113677861009) (lf 62128917192781) (lf 132507057873101) (lf 3424627)) (node (lf 129205167038635) (lf 12618104422856315781142) (lf 112434676557187076642734132) (lf 126454038577176)))) (node (node (node (node (lf 13355786375) (lf 138548935098396) (lf 13355786375) (lf 13355786375)) (lf 1433647) (lf 51133398278219) (lf 974963)) (node (node (lf 117108525703317) (lf 123157785346106) (lf 117108525703317) (lf 117108525703317)) (lf 66524279119897) (lf 1843423) (lf 3547567)) (node (node (lf 18144022421519) (lf 16643981413) (lf 18144022421519) (lf 18144022421519)) (lf 4899528713) (lf 108807751456828358694338600) (lf 3473751)) (node (lf 1482915) (lf 123709085524113) (lf 13577380161132188991536) (lf 3441021))) (node (node (node (lf 5033385995) (lf 136350046027806) (lf 5033385995) (lf 5033385995)) (lf 26941189333009) (lf 8191345281055680184474) (lf 16980599003)) (node (node (lf 1253401) (lf 15705047146) (lf 1253401) (lf 1253401)) (lf 137451504287898) (lf 123709890961617) (lf 3440927)) (node (node (lf 999886538786652302) (lf 136355683172466) (lf 999886538786652302) (lf 999886538786652302)) (lf 14698520779) (lf 59930564976683) (lf 3539297)) (node (lf 127004935774343) (lf 6241820755) (lf 64329148424243) (lf 95667175669776))) (node (node (node (lf 25840603750407) (lf 1335397) (lf 25840603750407) (lf 25840603750407)) (lf 132503030800529) (lf 53332555702301) (lf 14020088509751603462204)) (node (node (lf 50031738724379) (lf 16107044931) (lf 50031738724379) (lf 50031738724379)) (lf 680003) (lf 8929278099347788546210) (lf 3506479)) (node (lf 88521357598865) (lf 15906513101) (lf 1126029664986939562) (lf 3244397)) (node (lf 1044931881915957384) (lf 6376071251) (lf 1126034063570387122) (lf 86871619387416))) (node (node (node (lf 6493974569610265067656) (lf 11677491246) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1482805) (lf 139103322218653) (lf 8658067577)) (node (node (lf 1286173) (lf 138553095848026) (lf 1286173) (lf 1286173)) (lf 1876173) (lf 128108608643271) (lf 3547567)) (node (lf 8264866511433774596240) (lf 53331750363153) (lf 130307900154029) (lf 3178869)) (node (lf 1053944578930204834) (lf 6510288981) (lf 139104664576213) (lf 136349643374616))))) (node (node (node (node (node (lf 1335431) (lf 102265050841116) (lf 1335431) (lf 1335431)) (lf 7315234859) (lf 66526963769369) (lf 136905641074869)) (node (node (lf 1543675923) (lf 15369355310) (lf 1543675923) (lf 1543675923)) (lf 7852236853) (lf 9298167940976811278492) (lf 8657969249)) (node (node (lf 85837127663781805736280084) (lf 131956428636256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 6912794631) (lf 127558852591782) (lf 3293509)) (node (lf 1335331) (lf 14027432081) (lf 9298240007368016167116) (lf 3375481))) (node (node (node (lf 13355901063) (lf 12886196254) (lf 13355901063) (lf 13355901063)) (lf 1360113478899384334) (lf 12765570287955624935450) (lf 113643749955258445950812216)) (node (node (lf 1677910035) (lf 131953878499386) (lf 1677910035) (lf 1677910035)) (lf 33539064487963) (lf 1843297) (lf 3490065)) (node (node (lf 10551960966121102950414) (lf 131956831289446) (lf 10551960966121102950414) (lf 10551960966121102950414)) (lf 14564270279) (lf 136904835915977) (lf 3440987)) (node (lf 1876141) (lf 7718215763) (lf 132507057660081) (lf 3383707))) (node (node (node (lf 9887797121271134789642) (lf 12483584058) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 132503030849709) (lf 1810525) (lf 16846250203)) (node (node (lf 119307817394327) (lf 14630469699) (lf 119307817394327) (lf 119307817394327)) (lf 33539064438813) (lf 1013431976714764448) (lf 3195173)) (node (lf 18144022437905) (lf 1679437) (lf 138004616012003) (lf 3359079)) (node (lf 3288670247) (lf 5973385237) (lf 13651122103080490516530) (lf 119856431841296))) (node (node (node (lf 11745222791) (lf 15704809578) (lf 11745222791) (lf 11745222791)) (lf 8855301943827497287824) (lf 123709890978005) (lf 1139548161054703836)) (node (node (lf 50031738740763) (lf 16644595832) (lf 50031738740763) (lf 50031738740763)) (lf 1859779) (lf 958565) (lf 3309875)) (node (lf 123708011454623) (lf 13624729743) (lf 68726792478797) (lf 3441009)) (node (lf 32438747488267) (lf 5973270551) (lf 66528306159701) (lf 12886147096)))) (node (node (node (node (lf 2617319431) (lf 123155772080156) (lf 2617319431) (lf 2617319431)) (lf 11879686315) (lf 136904298930377) (lf 9150688575524852891828)) (node (node (lf 5570224147) (lf 133052584837166) (lf 5570224147) (lf 5570224147)) (lf 134152566751380) (lf 6510338139) (lf 3227907)) (node (node (lf 990879889489084564) (lf 15435874405) (lf 990879889489084564) (lf 990879889489084564)) (lf 127007083520135) (lf 62129454243913) (lf 3342663)) (node (lf 811043) (lf 16175079633) (lf 1974385) (lf 3473785))) (node (node (node (lf 22541666230281) (lf 123155906297886) (lf 22541666230281) (lf 22541666230281)) (lf 97318524477583) (lf 138003542139083) (lf 16712106216)) (node (node (lf 2080563219) (lf 1572931) (lf 2080563219) (lf 2080563219)) (lf 1414163272303001626) (lf 106389051217826615441096736) (lf 3424537)) (node (node (lf 88521357582479) (lf 131957099724906) (lf 88521357582479) (lf 88521357582479)) (lf 15638143177) (lf 136904835670185) (lf 3318163)) (node (lf 56628003282983) (lf 63228026183699) (lf 132506990543024) (lf 3506559))) (node (node (node (lf 112161730035853) (lf 1335363) (lf 112161730035853) (lf 112161730035853)) (lf 106114751783057) (lf 53332555816989) (lf 2072701)) (node (node (lf 972861642219094152) (lf 1876035) (lf 972861642219094152) (lf 972861642219094152)) (lf 1581232) (lf 63229100089443) (lf 3326247)) (node (lf 53328528777241) (lf 5436448781) (lf 138004481728715) (lf 3211625)) (node (lf 3825606697) (lf 16443416787) (lf 134706483716307) (lf 126453501706256))) (node (node (node (lf 82208726765350394861289480) (lf 16241680498) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 63225878437907) (lf 139103053766869) (lf 139104597410012)) (node (node (lf 102815008792731) (lf 14630559834) (lf 102815008792731) (lf 102815008792731)) (lf 1646787) (lf 2007269) (lf 3359035)) (node (lf 106113677893777) (lf 122059750949006) (lf 110016382146554406048989228) (lf 3539313)) (node (lf 90067113590792198824411146) (lf 7986634775) (lf 68727597867061) (lf 123155503644696)))) (node (node (node (node (lf 2617434119) (lf 131951865233436) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 1008925627771322520) (lf 8121147495)) (node (node (lf 1220629) (lf 12482797626) (lf 1220629) (lf 1220629)) (lf 1458326) (lf 6376087583) (lf 3350935)) (node (node (lf 1302559) (lf 16107044965) (lf 1302559) (lf 1302559)) (lf 5436416071) (lf 66528037642313) (lf 3359063)) (node (lf 1859747) (lf 123709085556881) (lf 70926084186193) (lf 3375485))) (node (node (node (lf 1812062219) (lf 128653464518686) (lf 1812062219) (lf 1812062219)) (lf 96218677297294) (lf 138003407855771) (lf 136905574121688)) (node (node (lf 10268893319) (lf 1572965) (lf 10268893319) (lf 10268893319)) (lf 138001260109979) (lf 106390194929469984315408416) (lf 3522845)) (node (node (lf 999887088878043286) (lf 133057014022256) (lf 999887088878043286) (lf 999887088878043286)) (lf 58829979607051) (lf 9150666052578913616040) (lf 3473761)) (node (lf 11745435815) (lf 133055135768770) (lf 65428794531923) (lf 86871082516496))) (node (node (node (lf 17043571204103) (lf 15033172003) (lf 17043571204103) (lf 17043571204103)) (lf 132503030833297) (lf 68725987057749) (lf 14020102025498824900668)) (node (node (lf 32437539397651) (lf 15436636262) (lf 32437539397651) (lf 32437539397651)) (lf 1597507) (lf 133606435250403) (lf 3408175)) (node (lf 88521357631633) (lf 15906480331) (lf 1126029664987136202) (lf 3391851)) (node (lf 11879653543) (lf 16443482325) (lf 133605898215603) (lf 136349106503696))) (node (node (node (lf 97317584773261) (lf 16912769148) (lf 97317584773261) (lf 97317584773261)) (lf 16308936883) (lf 123709890928797) (lf 210015311806558)) (node (node (lf 102265185861787) (lf 131956025983066) (lf 102265185861787) (lf 102265185861787)) (lf 1745097) (lf 13208400238713586335782) (lf 3506491)) (node (lf 123705863905425) (lf 53331750395921) (lf 132507057873069) (lf 3473779)) (node (lf 129205167055019) (lf 12618104422856315682838) (lf 139104933028083) (lf 128653061865496)))) (node (node (node (node (lf 10134610055) (lf 10603487262) (lf 10134610055) (lf 10134610055)) (lf 26941189349415) (lf 51133398278171) (lf 974951)) (node (node (lf 116560313385109) (lf 12483076154) (lf 116560313385109) (lf 116560313385109)) (lf 66524279021593) (lf 15101321375) (lf 3383707)) (node (node (lf 17044242358287) (lf 16644874360) (lf 17044242358287) (lf 17044242358287)) (lf 5973352521) (lf 108807751488355205353373736) (lf 3490135)) (node (lf 1417385) (lf 132506252353681) (lf 13577380161132188794928) (lf 3473789))) (node (node (node (lf 5033517067) (lf 138549069316126) (lf 5033517067) (lf 5033517067)) (lf 62125695688745) (lf 9224371956933029675162) (lf 16980598971)) (node (node (lf 84626873552489231146975240) (lf 16107700336) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 137451504222362) (lf 123709890961569) (lf 3473695)) (node (node (lf 1318945) (lf 138554706460786) (lf 1318945) (lf 1318945)) (lf 15772262603) (lf 1630362445917470794) (lf 3162467)) (node (lf 11745419399) (lf 7852433491) (lf 65428660052019) (lf 102264245534736))) (node (node (node (lf 87420906365063) (lf 1876131) (lf 87420906365063) (lf 87420906365063)) (lf 132504104607889) (lf 68725987057693) (lf 139105067245805)) (node (node (lf 32437673615379) (lf 16107724912) (lf 32437673615379) (lf 32437673615379)) (lf 811075) (lf 1876069) (lf 3522863)) (node (lf 106113677910169) (lf 15906611405) (lf 1126029114627145898) (lf 3309933)) (node (lf 1400875) (lf 5973368903) (lf 1099011914909499570) (lf 10200834072))) (node (node (node (lf 7674566190327676371080) (lf 13087653934) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3825639475) (lf 139103053717661) (lf 8658067569)) (node (node (lf 33537319477275) (lf 15033213024) (lf 33537319477275) (lf 33537319477275)) (lf 1876181) (lf 128108608643239) (lf 3178821)) (node (lf 8265006124671624773784) (lf 62127843385361) (lf 139104396091597) (lf 3277173)) (node (lf 1053944579064422562) (lf 6510288969) (lf 139104664576181) (lf 138548666662936))))) (node (node (node (node (node (lf 1597575) (lf 12886179868) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 136904298930389) (lf 139104664330421)) (node (node (lf 3422724115) (lf 126455514972206) (lf 3422724115) (lf 3422724115)) (lf 7852171285) (lf 9298154428528259072156) (lf 3162371)) (node (node (lf 85837127663781805736280076) (lf 133055940280416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12027736542807803314182) (lf 127008761233574) (lf 3342661)) (node (lf 319523) (lf 15101206729) (lf 8855504637150434525356) (lf 3408249))) (node (node (node (lf 13356032135) (lf 10603749406) (lf 13356032135) (lf 13356032135)) (lf 1360112928808026126) (lf 12765570287405265141786) (lf 113643749955258445145505848)) (node (node (lf 17044108140551) (lf 133053390143546) (lf 17044108140551) (lf 17044108140551)) (lf 33539064422427) (lf 53332555800657) (lf 3522833)) (node (node (lf 10551960965571011592206) (lf 133056342933606) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 15638012103) (lf 136904835915945) (lf 3490139)) (node (lf 1876149) (lf 7718264915) (lf 132506789224625) (lf 3408255))) (node (node (node (lf 95118293082253) (lf 1572899) (lf 95118293082253) (lf 95118293082253)) (lf 106114751783081) (lf 53332555817045) (lf 16846250171)) (node (node (lf 119307817394325) (lf 14631329882) (lf 119307817394325) (lf 119307817394325)) (lf 68723570860077) (lf 1013431976714698912) (lf 3309861)) (node (lf 53328528793625) (lf 5436448843) (lf 130307900334251) (lf 3408231)) (node (lf 3825541159) (lf 7852433429) (lf 13651122102529593851954) (lf 123154966773776))) (node (node (node (lf 11745353871) (lf 16107044899) (lf 11745353871) (lf 11745353871)) (lf 8855301943827363070096) (lf 123709890977997) (lf 139105000128748)) (node (node (lf 50031738707979) (lf 16912449603) (lf 50031738707979) (lf 50031738707979)) (lf 630857) (lf 1876195) (lf 3326259)) (node (lf 88521223381137) (lf 122059750981830) (lf 68726792478765) (lf 3457393)) (node (lf 58827831894059) (lf 7986683927) (lf 66528306159669) (lf 10201096216)))) (node (node (node (node (lf 1543626759) (lf 15369207836) (lf 1543626759) (lf 1543626759)) (lf 11611234445) (lf 123709622395033) (lf 9298262528114529304756)) (node (node (lf 3422773267) (lf 136351119769646) (lf 3422773267) (lf 3422773267)) (lf 12013854871) (lf 794719) (lf 3260675)) (node (node (lf 990879889489084556) (lf 15436914790) (lf 990879889489084556) (lf 990879889489084556)) (lf 15503777927) (lf 62129454243881) (lf 3162443)) (node (lf 1368227) (lf 15101206673) (lf 70926084186217) (lf 3506553))) (node (node (node (lf 84122371432583) (lf 10604027934) (lf 84122371432583) (lf 84122371432583)) (lf 96768768688294) (lf 121510733373595) (lf 16712106200)) (node (node (lf 2080563207) (lf 1597632) (lf 2080563207) (lf 2080563207)) (lf 1414163272302936090) (lf 106390194929471084095537184) (lf 3244315)) (node (node (lf 122606352326807) (lf 133056611369066) (lf 122606352326807) (lf 122606352326807)) (lf 8560262142083443769480) (lf 9150666052579048063144) (lf 3375457)) (node (lf 56628003266567) (lf 102158438020455122562727954) (lf 132506722107568) (lf 3539327))) (node (node (node (lf 1171471) (lf 1597603) (lf 1171471) (lf 1171471)) (lf 132504104607919) (lf 68725718605909) (lf 68727329366109)) (node (node (lf 1269787) (lf 1597541) (lf 1269787) (lf 1269787)) (lf 1581216) (lf 106993846205060452603936802) (lf 3522857)) (node (lf 53328528777233) (lf 7315628109) (lf 138004481728683) (lf 3309929)) (node (lf 7046832169) (lf 14832836821) (lf 134706483716275) (lf 128652524994576))) (node (node (node (lf 82209907429036952849072140) (lf 16643981347) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11289668610479358230546) (lf 139103053766861) (lf 1056887)) (node (node (lf 120407194837147) (lf 15369715802) (lf 120407194837147) (lf 120407194837147)) (lf 1679555) (lf 1892455) (lf 3391803)) (node (lf 123705863938193) (lf 122059348295822) (lf 110016824868412175078228012) (lf 3359091)) (node (lf 102816082665643) (lf 12618104422856315781190) (lf 112434528969722038816768052) (lf 10201374744)))) (node (node (node (node (lf 4764917767) (lf 133051376877596) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 1117012018828214424) (lf 991351)) (node (node (lf 15944596496403) (lf 13087752250) (lf 15944596496403) (lf 15944596496403)) (lf 1360022) (lf 778271) (lf 3482023)) (node (node (lf 18144022454295) (lf 16108003440) (lf 18144022454295) (lf 18144022454295)) (lf 5973286983) (lf 66528037642281) (lf 3408215)) (node (lf 10773348927599370633250) (lf 132505178579089) (lf 70926084186161) (lf 3391869))) (node (node (node (lf 2885804043) (lf 131951999451166) (lf 2885804043) (lf 2885804043)) (lf 1450033) (lf 138003407790235) (lf 16980599027)) (node (node (lf 10671546503) (lf 1876160) (lf 10671546503) (lf 10671546503)) (lf 102816283967642) (lf 123710025212121) (lf 3359007)) (node (node (lf 999887088878043278) (lf 136355548954736) (lf 999887088878043278) (lf 999887088878043278)) (lf 12175256454401242972170) (lf 1925227) (lf 3490145)) (node (lf 11342766215) (lf 1744981) (lf 65428794531891) (lf 9663963152))) (node (node (node (lf 25840603766799) (lf 15033720928) (lf 25840603766799) (lf 25840603766799)) (lf 106114751733905) (lf 53332555767837) (lf 14020102025498824769596)) (node (node (lf 50029725442067) (lf 15704342595) (lf 50029725442067) (lf 50029725442067)) (lf 581699) (lf 8634112179769926238370) (lf 3440943)) (node (lf 106113677910173) (lf 13758980237) (lf 1126029664987136170) (lf 3457387)) (node (lf 15637749927) (lf 14832803989) (lf 1126034063570518226) (lf 138548129792016))) (node (node (node (lf 114909770817673) (lf 102266258800686) (lf 114909770817673) (lf 114909770817673)) (lf 16308986035) (lf 139103322218701) (lf 2056415)) (node (node (lf 119857371906203) (lf 133055537627226) (lf 119857371906203) (lf 119857371906203)) (lf 1876169) (lf 13208400238713586106406) (lf 3522875)) (node (lf 123708011454617) (lf 62127843418129) (lf 139104127639757) (lf 3506547)) (node (lf 837765199746654370) (lf 12618104422855913029654) (lf 136905641320661) (lf 131951596797976)))) (node (node (node (node (lf 11208351879) (lf 10940039198) (lf 11208351879) (lf 11208351879)) (lf 25841409253391) (lf 50033349713947) (lf 2039929)) (node (node (lf 116560313417877) (lf 15369453626) (lf 116560313417877) (lf 116560313417877)) (lf 1405154423310975000) (lf 1827035) (lf 3326221)) (node (node (lf 86441664234464075638292494) (lf 16912449637) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 7047094345) (lf 136905372803303) (lf 3539287)) (node (lf 1482921) (lf 8855446076609772716176) (lf 13577380161131920359472) (lf 3506557))) (node (node (node (lf 15944059559947) (lf 11677319203) (lf 15944059559947) (lf 15944059559947)) (lf 62125695688721) (lf 9224371956933029609626) (lf 16846315755)) (node (node (lf 84628054252200188107210760) (lf 16241918066) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 1126002723126591642) (lf 123709890896033) (lf 3490079)) (node (node (lf 18144022470681) (lf 138555109113976) (lf 18144022470681) (lf 18144022470681)) (lf 129207314784459) (lf 1630362445917470762) (lf 3195235)) (node (lf 15503581351) (lf 5704933397) (lf 63228563054643) (lf 12886081552))) (node (node (node (lf 9731956871) (lf 15435874339) (lf 9731956871) (lf 9731956871)) (lf 7084346957107568115856) (lf 68725718556701) (lf 139105067245789)) (node (node (lf 50029859659795) (lf 16241279043) (lf 50029859659795) (lf 50029859659795)) (lf 1630403) (lf 827491) (lf 3309873)) (node (lf 123705863954585) (lf 8707854109071898132620) (lf 1941613) (lf 3285391)) (node (lf 32438747504683) (lf 7986683987) (lf 1126033512673722546) (lf 10939990040))) (node (node (node (lf 7674638247921714299016) (lf 119858445107246) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094074931) (lf 139103053652125) (lf 8658067553)) (node (node (lf 33537051025421) (lf 15369764960) (lf 33537051025421) (lf 33537051025421)) (lf 1026937276964864194) (lf 128108608413863) (lf 3195205)) (node (lf 8265006124671624773776) (lf 62128917192721) (lf 139104396091565) (lf 3309941)) (node (lf 1417261) (lf 8120967257) (lf 134706483601589) (lf 86871887822876))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25063e3823f1101 0x250e3df823f10f1 0x251616b82dd09e5 0x251e0c3818d09e9) (w 0xdaa4a4c32905fd 0x13ca4a5c36f0646 0x250c2cf494d8c2a 0x254602b8222929f)) (q (w 0x1ada3a2c7a50e89 0x142c48449538f4a 0x10143f949559202 0x241420287f692af) (w 0x255c4804959926e 0x33c15d49579252 0x25763c5878892b7 0x1d963c4878b0ec9))) (q (q (w 0x1b4a4afc4d50a01 0x1e2c39946d38f4a 0x18824b1c78912c3 0x1cba4b2c50b0c2a) (w 0x25a6092896792a6 0x25ae34e87a30ce9 0x1cbc4b6c7a50f45 0x12cc4b8c67512df)) (q (w 0x13cc3a2878492e7 0x1d1630a850b12ca 0x1cbc376c7a50dd9 0x24941bf87cc92eb) (w 0x25e634b874a92ef 0x25b43c2497b89f2 0x10e24bec67512db 0x75c29a497f8682)))) (q (q (q (w 0x260e1a889489303 0x1e943b0498586da 0xbfa4c4c7a3130f 0x1b024c5c3850716) (w 0x1e0c3ad498d8d36 0x15be175856f0e02 0x8d2352c7390d49 0x77415e475b83ea)) (q (w 0x264613b8294931f 0x264e05a81bd052d 0x8844cac6d30ec1 0x266606782bc932f) (w 0x266e47a844d1029 0x1eba4cec7ad0ce9 0x267e36086750d36 0x268636c87690d79))) (q (q (w 0xa524d1c30106d9 0xb942aa49a58142 0x54425949a785c2 0x187449449a986fe) (w 0x124c47549ab8c2e 0x39409149ad891e 0x26c630b888e935f 0x253a4c2c98506dd)) (q (w 0x79c111494f8a16 0x26d641088231367 0x1b824dbc1930011 0x65c13886c30f22) (w 0xc9c27f85328dc3 0x16bc1ad85aa9373 0x8f428b859a9377 0x26f64d08122847b))))) (q (q (q (q (w 0x26fe24e81650271 0x27060b4816b1165 0x22c445984691185 0x27162b885a89387) (w 0x131426383c91305 0x260e24c843f087a 0x176a4e3c1bf0a05 0x1e6439849c98bea)) (q (w 0xe3426449cb8f2e 0x273e294862a939b 0x224e8c067026d 0x1e524e9c87511d2) (w 0x1ce439b469d8d3a 0x1a7634e86b693ab 0x47c4ebc9670961 0x124c41549d98922))) (q (q (w 0x1c863d2872093b7 0x1e6437749dd8e5e 0x224f0c6b913bf 0x22422c897108a) (w 0x1e52429c8c710a6 0x212400449e38e42 0x232c00449e5915e 0x1a54383485790ae)) (q (w 0xbfa4f3c6c905d6 0x11dc23989e9870e 0x27a24f5c4c50992 0x1ea433a49e988ce) (w 0x27be1c084c693db 0x103c20482ff08ee 0xbfa4f8c49b13d6 0x20d24f9c47708e6)))) (q (q (q (w 0xcec21f49f583ce 0x260a4fbc63b08de 0x1a5c36c498388d2 0x27e603388808db3) (w 0xbfa4fdc48f1101 0x27fe45b89fd8702 0x2092500c4971079 0x21740044a03892e)) (q (w 0x10e2502c2ff10bb 0xab2503c2e105c6 0x13b43324a0984d2 0x1e2c38c4a0b89d6) (w 0xfd4507c6bb141b 0x284e3d287149423 0x1db235bc9870d6d 0x1eaa50ac59f0d36))) (q (q (w 0x1a6c36e4a178ed2 0x286e0df82989433 0x1cba237c46f05fd 0x1e643cb4a1d9426) (w 0x288634c86be943f 0x2422511c1d70351 0x1cdc2584a258c2e 0x90c0d44a278d32)) (q (w 0x28a649088751122 0x1afc11286990db5 0x28a412388908d33 0x28ae37e82ea9453) (w 0x28b627584ed0ccd 0x21d649088750351 0x20ea517c6171151 0x1a543644a318c2e)))))) (q (q (q (q (q (w 0x17d43174695832e 0x125c247882c8d93 0xb3410682b89467 0x13b42fc8a22946b) (w 0x288e0c7862f0c66 0x89451bc6d30e5d 0x28ee247889a9473 0x28f603384a30275)) (q (w 0xb3251fc61b117d 0x272c25a4a41849e 0x290e31d8678896b 0x1c8a522c49b0cf1) (w 0x292638b8a478f32 0x19ec41e4a4b8846 0x293e33d88c0949b 0x24e2528c3a70845))) (q (q (w 0x2302529c891049e 0x19ec4844a558d02 0x1a0c41d4a578cfe 0x1a144844a59905a) (w 0xe9c4154a5b8d02 0x1a0c4604a5d9072 0x5dc1674a5f9166 0x298e24b882094c3)) (q (w 0xc42532c06906d9 0x125c4184a6785be 0xb841a982fe94d3 0x492535c4c706ce) (w 0x29be4108a6d9422 0x2472538c38114d5 0x125c4ed4a738c2e 0x29d60df850493b7)))) (q (q (q (w 0x8d253bc4971051 0x20a40044a79837e 0x19243218a5c94f7 0xb7c172850694fb) (w 0x2a0624b883a94ff 0x2a0e420887d0011 0x2a1641c84cd1069 0x23aa543c4cd1205)) (q (w 0x175a544c80d01a6 0x492545c4e709da 0x16a2546c2251342 0x63c0e14a8f8b02) (w 0xa242e582788387 0x6d412382329523 0x20cc06888109527 0x1ce43d64a959142))) (q (q (w 0x49235fc6bf0f5b 0x1a0c49b4a97933e 0xae254cca5b120a 0x13b43164a9b84e6) (w 0xcb42d74a9d89d2 0xd441cf4a9f8652 0xdb41b783291543 0x1a5e34b87669547)) (q (w 0x23aa3b3c3ff111d 0x2a96406890b08a6 0xe7e17a82f9073d 0x1e14553c7a50ea5) (w 0x2aae187836c9553 0x2ab616481e7055d 0x2abe19883a10885 0x1d4a3b9c78b0ee5))))) (q (q (q (q (w 0x1e943b74753930e 0x1d4e3a9853e8edf 0x189a4c3c76f0ec1 0xdc41b64ab18f0a) (w 0x2ad627585889567 0x2ade2d785ab0706 0x1a1a55cca1f0f0d 0xc3618abb8f22)) (q (w 0x7840f48abd832e 0x2b060318856957f 0x1dc2561c5e31075 0x2b045194ac58f32) (w 0x1e643a34ac1891e 0x2b0c41e47478ee2 0x1a2434380028ee3 0x1a261918a668d0f))) (q (q (w 0xb32561c0b70011 0x1d8a563c1f9041a 0x941b64763943e 0x2b2e2f086549593) (w 0xdaa566c1bd0469 0x7ea344c36f0d12 0x1e6436a4acf841a 0x96416646ef8dde)) (q (w 0x22a40f3888e95a3 0x2b561c482fe95a7 0x195a34dc69b0ded 0x139c26c4ad78592) (w 0x1bb43ca44d9832a 0x2b6e031813895b3 0x155a56ec34106dd 0x17842e14adf8ae2)))) (q (q (q (w 0x2b8e1ea848095c3 0x11ba572c37f0b3d 0x11be21c846d88da 0x1f1a573c3d10c19) (w 0x19a2574c82d00ae 0x2bb62228aeb8bc2 0x8c23abc7690ead 0x1e643aa4aef83aa)) (q (w 0x2bc61e683b48eab 0x161a579c38906d9 0x1a6c1554af58b4a 0x2be629085a895ef) (w 0x16a24cac9950445 0xf543354afb8abe 0x1c3e3c8870e95fb 0x2bfe17583370dfa))) (q (q (w 0x130a4f4c46513d1 0x19c5414b01871a 0x158432c4b0380c6 0x2c1e03189e4960b) (w 0x2c26501848b06de 0x2c24585c0270011 0xa52584c8af1092 0x122c33c4b0d84d2)) (q (w 0x2c4633588c2961f 0x2c4e03180230275 0x2c2458784370012 0x122c50184931162) (w 0x4ea21bc849115e 0x15842ce4b098866 0x2c5e3c58748962b 0x27fe457838713fd))))))) (q (q (q (q (q (q (w 0xbfa58cc46705fd 0x19c1b54b1b879e 0x16b40ec8532963b 0x5642634b1f8b52) (w 0x103417f4b21904a 0x10de21b82969647 0x2124457830b0011 0x2c662328b18964b)) (q (w 0x98e132819d04c5 0x2b0a132c30f0011 0x280c21b8849115e 0x21261c389fc886f) (w 0xb7c221813106dd 0x26542ce41318916 0x2c0c2b0823f03ce 0x23a446c8897009e))) (q (q (w 0x18ec322864906de 0xe343e188dd0262 0xb7c1b38371071e 0xdba098c6710916) (w 0xe341b349fd80ce 0x2b0e32385549407 0x231a36eca150db9 0x124c4294a158926)) (q (w 0x1fa43ef8008964f 0xc55d86fc8fbf 0xe6417f4abb85d6 0x13241ac84c48733) (w 0x2cae284862c9653 0x13d24f3c9e7032d 0xca42624b2d8a1e 0xf443324b2f898e)))) (q (q (q (w 0xb8c0988a149663 0x124c43f413185c2 0x15842298658942b 0x139c26b4b338ce2) (w 0x2cd633f88c289af 0x120e24182f90909 0x1daa242c37f0965 0xf542eb476b8e72)) (q (w 0xd9a59bc3b1087a 0x10042574b398682 0x2cf623486689677 0x12ba59fc6691121) (w 0x2d0e0908b4192ce 0x2d1624b80a90241 0x2d1e32182770bbd 0x18925a4c7990d71))) (q (q (w 0x178c4b6c67512da 0x25c42574b4b8c26 0x2d3e52387a6969b 0x19fc22586750842) (w 0x27841574b51891a 0x18325a9c0d1168a 0x16225aac2890ba2 0xaa42e3458986ba)) (q (w 0x178431042a98a86 0x2d5e28085d70a12 0x14f25acc2590b55 0x126c5014b5b8ac2) (w 0x2d7628f85ae9407 0xb3a5afc0e50241 0x2d243914b6182d2 0x3942128b5f1693))))) (q (q (q (q (w 0xea41d18aba96c7 0x103c20482fe96cb 0x2c8e2038b2296cf 0x16221ccc3930731) (w 0x16262d785a9042a 0x12ca5b4c2890571 0x3440904b6b92ce 0x2dbe321867896db)) (q (w 0x10925b8c6370cc9 0x2bbc11a4b738896 0xdb400f8a6495df 0x108c4ee84ae96eb) (w 0x19d435f812293bb 0x1a4c37c87108d7f 0x21da5bbc0030672 0x1dac39b4b7984ee))) (q (q (w 0x14341bc85988ed7 0x6a42ba85348a1b 0x22425bdc5ff0bee 0x19ec5bec88b0ae2) (w 0x25842574b7f8d02 0x283c09247198e32 0x19fc5be496187e6 0x2dac0904b7d8d0a)) (q (w 0x2846508812096d7 0x6e45c0c5230a05 0x2e1612b82d29707 0x200a5c3c1d50385) (w 0x2df44404b898286 0x223c2fb862f1646 0x1eb438e4b7d96fe 0x267c5af47ad8cea)))) (q (q (q (w 0x2e363d386749717 0xbe443e888516f9 0x2e3e22e8b4c96fb 0x2e464108b8b10ed) (w 0x2084054814704ee 0x122c24f84a310fe 0x22043f088870c3a 0x176c3178b230816)) (q (w 0x18fc43e88850bee 0x151c15c4b9385f2 0x2e5631f8b4704ee 0x2e5e3cb87991719) (w 0x22442258b998ca6 0x2e6e30a85e10bf6 0x2d325cec1b7052d 0x15e44488b9f8896))) (q (q (w 0x2e440508b9d0352 0x21e25c8c8851082 0x2e8e09e8ba1859e 0x2e6c2ed82751722) (w 0x122c2af863f172a 0x1d9c43f88870c2a 0x127c251849b1102 0x1e643d34b91911e)) (q (w 0x1c1c1754b958f2e 0x2e265c484ae8e0f 0x2e465418b931721 0x2e025c9cb4710ed) (w 0x2e060d4858b0376 0x2dec28080270a05 0x17fc2fd8b81033a 0xbe431f84d50bae)))))) (q (q (q (q (q (w 0x2dec5be8b9096f7 0x2dee44288411506 0x1d2a5bec5cf0525 0x142c4a68675142e) (w 0x5dc4f8474b9116 0x285e203862e93e3 0x196238ec7390e39 0x19e25c0c675172a)) (q (w 0x1a6c3d74b918c7e 0x2e6e33a82b1172b 0x16625d2c9670241 0x222c28589650eca) (w 0xb244014ba7910e 0x2eae1b885989753 0xd9a5bdcb7b1721 0xab25d6c36b0042))) (q (q (w 0x1dac2554baf8592 0xe345d64bb18b32 0x2ed60b1825e9767 0xc425dbc1b90a05) (w 0x48a188c367175a 0x2eb40044bb992ce 0x2ef643e88411777 0x2bc167813d16bd)) (q (w 0x108c01e8b6510f2 0x1c8c28682b1084a 0x1e643b086c10dee 0x1ebc3d387a50df6) (w 0x187407286750f46 0x20fc43d84a31042 0x112c246867d1106 0x157c134827710ee)))) (q (q (q (w 0x15cc443888b068a 0x2dec17f85771122 0x1bde5c8888510fa 0x1e643d3861d0ce9) (w 0x176c2f086530f2e 0x18fc246844b0dee 0x221c445867d0abe 0xbfc2bb88910ae6)) (q (w 0x1bde442887d16f6 0x21e2391c87d0621 0x25f44b2479782ca 0xa5401181c28f4f) (w 0xd54391497d8526 0x21f45bd82ff06b6 0x3945cd4723910a 0x220424d8722977f))) (q (q (w 0x127c21c46f78dee 0xd5431f86f710fe 0x21f45bd82ff06ba 0x57c41046f7910a) (w 0x2ede2938bb68e47 0x177c14481a90c22 0x15ec37b84d50bae 0x21045bd82ff0aee)) (q (w 0x1bde31f887d110a 0x200a5bdc3cd0c5d 0x4f406780fd021a 0xbfc5918b7a81fb) (w 0x2f060b2882096f7 0x1bf24c4c9890ce9 0x1bf6175873d0f22 0x1f825e1c17710f1))))) (q (q (q (q (w 0x187444347238e46 0x21f424f83b2978b 0x2f1e17c8b910dee 0x2d3409e82d110f1) (w 0x1934225858b042a 0x222c342848b110a 0x2f2e4c888769793 0x18bc3b38bc9167d)) (q (w 0xf241e683cb10fe 0x22145e382ff0762 0x2e4437b863f10fa 0x142c4a64b3f978a) (w 0x2f2624d8880978f 0xb4a59fcb91167e 0x21e43dd8bcd84ba 0xfca5e7c13d0292))) (q (q (w 0x2f3c5a64bd1941a 0x2f561e4862e97a7 0x2cfc2b982ff079a 0x2f5e37b888510fa) (w 0x1c541f980a11321 0x39439788770f4a 0x2f5c3b389dd095e 0x20844408bcf0896)) (q (w 0x122c1d084a30936 0x22441d8887f1722 0x15cc17f861d0ae2 0x1bdc442887d167e) (w 0x18bc4474715910e 0xf241e6871516fe 0x221459f857305fe 0x18ca38ac6f710fa)))) (q (q (q (w 0x15ec0d44b3f8a4e 0x18bc1e685f905fe 0x10641d983c9167e 0x1bdc43e88851082) (w 0x9d42ec4bd78e2a 0x2edc0d48bd98bf2 0x21041d882ff0af6 0x1bdc31f887d110a)) (q (w 0xbfa2bdc71509aa 0x2f562bb85f517aa 0x15ee2bd8bd710fd 0xeca380c70105d5) (w 0x2f5e37b887d0832 0x194a5edc49f10fd 0x140a5eec5990ec6 0x67429a85011616))) (q (q (w 0x2f7e13a81a89617 0x240dd830f0a0d 0x2c2c1e685d917be 0x13542bd86f717ae) (w 0x221443e863f0e2a 0x260428341bb9082 0xd6c5dd457b8a02 0x127c1d882ff06aa)) (q (w 0x21f442081bb10fe 0x18aa0ddc8850dee 0x7c1b649818a3e 0x112c3b38bd29617) (w 0x128c24d88211102 0x28544c089b11722 0xec41e483cd10fe 0x15c42b9889105fe)))))))) (q (q (q (q (q (q (q (w 0x1bdc43e88850376 0xf3431541bb8e2a 0x15cc28f8b2305fe 0x19f433f888b1102) (w 0x2dfc4478bd51122 0x21f444287150376 0x17d45b841bb8dee 0x1c5607282b08def)) (q (w 0x1f844018b6110f1 0x12c45bfc1470286 0x19d43d187a50e5e 0x27cc37b4bbb8896) (w 0x19f434288911102 0xc425e9c87d110a 0xbfc4248bd5867a 0xcfc233843897af))) (q (q (w 0x2f7e0eb8530867f 0x2f862fc82750bb5 0x194c5f1c5e10c59 0x2f9e284859117cb) (w 0xc041b4805f0011 0x1e543a48be709e6 0xdfc3d2878b0f76 0x2eec3d187a906e2)) (q (w 0x187444588410cea 0x21f4440844b110e 0xcf441085550996 0xbfc31f84a30936) (w 0x222c5e9888510fa 0x10925ddc48b0376 0x2eec5c84be781ca 0xfd450e84aa9777)))) (q (q (q (w 0x2e445dd8bda97d3 0x2fae2fa86669777 0x6ec31f8bbb1122 0x1c1638282ea9777) (w 0x175a5f6c4950ce9 0x2fc62f08bef8996 0x1e143a48965129a 0x1e8c3d487a50f16)) (q (w 0x18423a4c50b0d02 0x1ea62eb85df0512 0x15ba5f9c1651651 0x258c31042098412) (w 0x17c4db85da8adf 0xe144b283690bc2 0x1e9418087bb0f0a 0x2d343d187490292))) (q (q (w 0x1854340887d17da 0x208431f844b067a 0x122c44788870946 0x111423f8b88870b) (w 0x1e243c587330cd6 0x208433385e10c42 0x1854340863f0946 0xe14448848b0a16)) (q (w 0x223c44588870ece 0xbfc5dd8b911792 0x2f6c0dd888510fa 0x72c28e43859722) (w 0x2c7a28ec4f309f2 0x2f840d447498706 0x16a42d6852b041a 0x18fc19e83830ab6))))) (q (q (q (q (w 0x6ec43e82ff070a 0x6ec3a48841110a 0xe14442887d05fe 0x21e412e87ba870b) (w 0x1ce439347498292 0x258e5ca86748e4f 0x9dc3608b5f10ed 0x51c257873b0df6)) (q (w 0xfe420587e10152 0x2e264ba82b08d83 0x128c41086c10c5d 0xe142fb85db0896) (w 0x2f245c8848b0c7e 0xf3c31746c19722 0x2eee44886f7172b 0xe142fb81bb0d82))) (q (q (w 0x2204591862e8d83 0xbe443e88850cfe 0x2eee2fb8bbb0bee 0x2e445dd86c117b5) (w 0x222a360c3850376 0x18543a547a78f4e 0x18543d3474b910e 0x1d844a747a7910e)) (q (w 0x1e8c3f087a502ee 0x18543d386750806 0x4e23d1c88b110e 0x3f432b47a5816e) (w 0x1c943cd84af16e6 0xab207ec44b0e66 0x11cc5b8494f92c6 0x1a0c44888810bf6)))) (q (q (q (w 0x2e8c5cf4bbb8cf6 0x50c5a64bdb8c2a 0x2dc4222847d1006 0x221c30a8bdb1122) (w 0x208444087671776 0x127c251849b10fe 0x1b044478b910916 0xa4a5edc1bb070a)) (q (w 0x8340d48bf583aa 0x1e3c31085090b56 0x155439b85cf0e72 0xdc41b084ab0ab6) (w 0x21fc22587a7163e 0x126c4408767093e 0x17842ff85fb1122 0x18fc442884117b6))) (q (q (w 0x2e4424588870c2a 0xe14360888f1776 0x25bc25843858376 0x108a2ffc44b17da) (w 0x1322360c675169e 0x2dc239bc4c7079e 0x9942bd496f93e6 0x2c025a7c5d70bee)) (q (w 0xf545a78b018936 0x21f4442884107a2 0xcf417f4b4f8bae 0x21f44428b4f16e3) (w 0x18fc1c284d50aaa 0x9945ab4bbb8376 0x1d9c07e878b0f12 0x178443e88411362)))))) (q (q (q (q (q (w 0x21fc246888f0bae 0xf542fb88910682 0xcc42eb85fb07b2 0x18fc0dd84d50aaa) (w 0x2dc45dd8881070a 0x13542aa887d110a 0x3f60dd863f070a 0x222c132c51f0b51)) (q (w 0x19ac44887a90cfa 0x2d3c17f835306a2 0x22423c4c87d110a 0x1a0c33f888f0bea) (w 0x155407e87891102 0x18fc1c284d50bae 0x6ac27a40fd8376 0xa540118292870b))) (q (q (w 0x2f4c340888e8f13 0x2d3e31f8a449083 0x135a26cc2e509b1 0x64c13c44d7832a) (w 0x1826276860884f3 0x18321d9c2e30765 0x13b4307460d89da 0x136e0ca84da8c1f)) (q (w 0x7ea0fbc19103ed 0x6440fc41fb8322 0xed617183b483f3 0x182a4dcc4e91371) (w 0x13b4308460b89da 0x7f60c881fc8c23 0x161a1a1c2e10685 0x13a4297458789d6)))) (q (q (q (w 0x14c627485308a5f 0x162a29ac4e90a69 0x13ac2c2458b89d6 0x14ce27485328b0b) (w 0x2a424fbc49f13ed 0x128c58e41938326 0x2bc61718af09523 0x2b3a573c4ed15cd)) (q (w 0x128c4fe4acf8322 0x2c762768b5493fb 0x25925aac49d17e5 0x138428c49658d02) (w 0x17c627285f08a33 0xcda19cc2d90671 0x138428d433785b2 0x17ce27285f28a37))) (q (q (w 0x9c22f7c4e50bdd 0x62c13742718316 0x6c60c381b084df 0xeba2b6c4e30ad9) (w 0x6240f643af85b6 0x6ce0c381b283db 0x1342183c2d7060d 0x63426744d1831a)) (q (w 0x134e0c684d2899f 0x2bd2589c4a31625 0x12545af4af589d6 0x2cf631d8b3c96af) (w 0x2e725afc49b1765 0x12345b94b9d816a 0x25fe24f897e96e7 0x8f24d4c6851351))))) (q (q (q (q (w 0x1a043a2423d8d02 0x27ae24d89ea8e8b 0x1212563c191158d 0x190459b44858d0a) (w 0x1b860c586e0966f 0x29ea5bbc2d916ed 0x62455f481f903e 0x29ee2468b9e8313)) (q (w 0x2fa255fc2db16c9 0x12445b54b65891e 0x2e7e3428bb096d7 0x224eec48d13b9) (w 0x126c53541998332 0x29c61798a7094d7 0x17fa5d8c6370cd1 0x298c53745ff8922))) (q (q (w 0x1a46348800294df 0xa349c6930005 0x1a34001468b8d16 0xe34780028d1b) (w 0x24a347c6ab0125 0x1b0c0cb40938d52 0x1aae36281968d53 0x74a0cbc6c7032d)) (q (w 0x1bfc17541d38d9e 0xbae38182ea8d87 0x19d2362c7af0ce9 0x1e6435846758f56) (w 0x24e3cc80928d63 0x1a8a356c78b0d59 0x1ce435946a38ed2 0x1a3e39c868e8d67)))) (q (q (q (w 0x1ad2353c6fb0d4d 0x1bec0e946b58df6 0x1b1e3c8873c83a7 0x1cfa367c7910e11) (w 0x1e4c34546fb8f26 0x1aae3c986aa8d17 0x1a32361c7930d85 0x1e0c380468d8f06)) (q (w 0xe3af80028dff 0x1a42175c75f05d5 0x1cb438246918e5a 0x1a7e37c869e8e03) (w 0x1b9a366c6f90d99 0x1be437546e78df2 0x1a4e37c86928dd7 0x220c7c18f0011))) (q (q (w 0x654004419b8336 0x6160c28008832b 0x220c8c1910011 0x216c00446f9909a) (w 0x1c1643080088e07 0x22384c86d0011 0x2004004472d90d2 0x1cf643880088e73)) (q (w 0x2239fc8650011 0x140d440098f72 0x6a642781a8800b 0x133a268c2dd09a1) (w 0xb7426944cf85ba 0x134626f84d089a7 0x134a267c4df099d 0x234442e44d389be))))))) (q (q (q (q (q (q (w 0x1da617284d68ebf 0x26e226dc4e709b5 0xf3458e478383ae 0x65617281948f17) (w 0x1be20c2c84b0309 0x233c38142d585aa 0x6a646881a88df3 0x25fa381c35b15e9)) (q (w 0x235438247918c8a 0x1c2647087088e0b 0x1ce2396c8dd0e59 0x239439e47399012) (w 0x1cfe46c873e8e7b 0x2d8a004c7c30011 0x4fc5a94793892a 0x1eae33f8a7a8f33))) (q (q (w 0x17fa3d7c2fb14e1 0xc041b345ff8cfe 0xc3c0e085068f73 0x15844b788908f87) (w 0x21f428585990abe 0x20065a78889110a 0x20264458b7b111e 0x253a425cb7b111d)) (q (w 0x11d440180db0592 0x2d12426c61d04d2 0x594401882101b6 0x4f443c87e102e2) (w 0xdc426184c70812 0x14cc2d748019002 0x213e55a8215033a 0x2004445838d163e)))) (q (q (q (w 0x19d44ce86971442 0x221417f888f109a 0x22445a7887f10fa 0x221c30e8a1510ee) (w 0x213606d8bae9003 0x221417f8a171001 0x190c31b85dd10fa 0x2d3c43e84d70bae)) (q (w 0x19ec50b888e9003 0x175c31b88911002 0x21f444282ff09ae 0xe3c3d14801969e) (w 0x19ec2628a15071a 0x223c26183711122 0xf442fd85f707aa 0x221417f88010bc2))) (q (q (w 0xe3440447a390fa 0x18741e686750d2e 0x221c43e888505fe 0x18dc33c480186e2) (w 0x216e33d88911013 0xf2c26188011096 0xbfc3d18a150792 0x19e23d1c87d110a)) (q (w 0x1e8e3d188018c82 0x26da425c01f0531 0x3945a2485d800a 0x5643f0882110c3) (w 0x21e20b5c13d02d6 0x2134401886582e2 0xeca434cb8d13be 0x21c63d1886d85f2))))) (q (q (q (q (w 0x200c23c816b13dd 0x2e3451089df109a 0x2854467c61d133a 0x190c134889110ee) (w 0x221c2eb85dd0c6e 0x21fc3d1887d09ae 0x1e8c17c83b3169e 0x25be1ae85ac91ab)) (q (w 0x2d124bfc4bd059d 0x208406d884d13c2 0x4f40b881651006 0x10443f0897f098e) (w 0x223c43c83930c5e 0x21dc33e867b1116 0x18dc32182691122 0x21fc43685d70bba))) (q (q (w 0x23545a7887d09ae 0xe0426148d58f46 0x22143d484771373 0xc744f349ef85f2) (w 0x18841e28203039a 0xabc2cc859b0c46 0x1a5c4ae8105020e 0x1e743cd86b50d36)) (q (w 0x142c2b086570f42 0x200c44582c901b6 0x111423c83590b12 0x20fc43d8883110a) (w 0x224430a8889068a 0x67c13d85331372 0x18dc321861110ee 0x135c594813d13de)))) (q (q (q (w 0x1e8c17c888710fa 0x80e44785e1169e 0x188e1fc8a150f4d 0x188c3cdc57d163d) (w 0x135c44287a90702 0x2d3c3d182f910fa 0x2354101888f0bc2 0x2ae44b249b990fe)) (q (w 0x1e9c1648b3313df 0x11e42c488031116 0xe044488887110a 0x144c4f34a179112) (w 0xb1c2278a718a22 0x1e1432a86530c42 0x18545c6896b143e 0x20840b28bb4889f))) (q (q (w 0x26ec2af844f092a 0x285c2638623163e 0x68c13d85330702 0x22443088877033e) (w 0xfe44dc86370c86 0x220c442888f0406 0xbe4443883f10f6 0x2d3c43f87a3068a)) (q (w 0x2de2101c8d50bc2 0x177c1348a15119e 0x1e8c443887d09ae 0x17d44488b4f10fe) (w 0x195a227c8d50406 0x188e22284791752 0x5ac401845315ad 0x28843118381098e)))))) (q (q (q (q (q (w 0x18744b5899d0f2a 0x113c3218877142a 0x221c10185f51122 0x23542f0887f0f46) (w 0x80e07b82ba82d7 0x108a0b5c87102d5 0x113e5c68a4712b6 0x1502311c9890b39)) (q (w 0xe4c58f42a7854e 0x1a04448888b0afa 0x1e8c442888f0cf6 0x21f426b8b4690e3) (w 0x14ec32d48cf969e 0x291c50f82af084a 0x2d143f0465b93be 0x2d5409e81771042))) (q (q (w 0x196c35c897f1652 0x11e440180db0592 0x19c42f08889088a 0x25fe43b889110f2) (w 0x114c164865b0d71 0x1f8440180e5168a 0x5940bb81711042 0x21dc4bf84c7027a)) (q (w 0x222c43c8393119e 0x21c42fa88910cfa 0x17843d18b4f1112 0x23540b5886d0ce2) (w 0x105a0b5c87f0f46 0xcec188486d9786 0x233e0af841690e3 0x5ac43e838110e1)))) (q (q (q (w 0x2104445416b8f46 0x20821adc35b0726 0xf342ef47a38f2e 0x19ec44748d58bb2) (w 0x25fe2fd85f71122 0x20820b5c49b02d5 0xd0c1b349b98246 0x16bc10a8ab49377)) (q (w 0x1d5c33a4a178b52 0x29ee444888b16b6 0xdc41c789430b39 0x2ae60568692956b) (w 0x2bd60928ad7815e 0x36c32c89e30849 0x1e4a58ec2c908a6 0x20843f084530152))) (q (q (w 0x5c40b281771006 0x17dc4c04b33827a 0x2d560e0818e96a7 0x2d8e2ce823705a5) (w 0x287c5c6862f1361 0xb2444585610cb2 0x9a44a74b799112 0x26c427d85dd16f7)) (q (w 0xe345018b53142e 0xf54222833116f2 0x36c44882c90796 0x21e227dc4751006) (w 0xe342648b799666 0x13ec58e85611116 0x224444484751006 0x1a7634e865889f7))))) (q (q (q (q (w 0xb2422980db168a 0x5dc40188210fc2 0x2ebe09e817102ca 0x222c2b08bb390f2) (w 0x222427d84c51602 0xc3c54144fb9122 0x2ad25ddc57b176b 0x2ecc263837116c6)) (q (w 0x222c2b0896b0ec2 0x18dc4488b4f1112 0x190443f864310ee 0x177427e8292956b) (w 0x18dc448886904d2 0x190443f864310ee 0x2ad41c684c7142e 0xf2459183d11362))) (q (q (w 0x5ac5a784fb079e 0x18dc43e888505fe 0x190443f864310ee 0x19e43208a150cf2) (w 0x21a61d08bee89f7 0xa5a27dc49b09f5 0x1d0a55ac0b70382 0x5bc2634b638d26)) (q (w 0x19525d9c479072a 0x21942634bd38ec6 0x2fa61d985d697b7 0x176a5f6c0051505) (w 0x33c2134bef8742 0x2fde0698b4497e7 0x5dc0b887e11006 0x15845c04bf9827a)))) (q (q (q (w 0x1e625c0c8891116 0x20841648baf0a76 0x2ccc0bb87e102ca 0x11e44018879059e) (w 0x22445a7888909f6 0x291432188770c6e 0x2ebe1c084fa9667 0x130c27d82f910d9)) (q (w 0x291433b8baf098e 0x14ec34e4b339666 0xb2409f87990246 0x1a7628f85888a77) (w 0x14ec5fdcb031041 0x2ff606d836b009e 0x1a744458561163a 0xd4c23c87e11006))) (q (q (w 0x2ca42638411088a 0x2c764488889110a 0x26345fe81230e45 0xb242b086590f42) (w 0x1a74401888b01b6 0x2244442844508f2 0xdac0278b1d027a 0x1a2391c3311112)) (q (w 0x106c29d88031766 0x48c35d8a0d07e2 0x4f441080e50152 0x10443cb87e1009e) (w 0xc0439184c307f2 0xcc41b58367175a 0x2de458e88911112 0x21dc5998baf163a))))))))) (q (q (q (q (q (q (q (q (w 0x19dc31b86431122 0x13ec0b58b4f148a 0x1aec2018bd08a77 0x2c760e08a828e47) (w 0xa5414981c10171 0x188e2b086229653 0x2cce29f803d066d 0x19045bcc4990cf1)) (q (w 0x14ee29d887f175f 0x298c19d8b0306d5 0x14ec50a83810916 0x2d4c44744fb89f6) (w 0x224433e867b1116 0x210229dc3cf08e6 0x2d3c44586690b0a 0x221417f853b12fe))) (q (q (w 0x14ee0b584fb10fa 0x223a2c2c40716a5 0xbfc29d858510b6 0x5ac27d887d110a) (w 0x222c2c2888e8a77 0x14ea42dc67d0cf6 0x216c44886370936 0x13ec43e888505fe)) (q (w 0x1a74447453b82d6 0x2104448888b0cf6 0x221443e835d13e6 0x14ec1ad816b169e) (w 0x178432d484189f6 0x114c164862d0d72 0x20844018bf901ca 0x21e428f816502e2)))) (q (q (q (w 0x19f433d888b111e 0x131c448887710fe 0x19dc31b86430c82 0x14ec1ad8841148a) (w 0x22240b584fb0ce2 0x2884090416b969e 0x278c211435b933a 0x108c52483f289f7)) (q (w 0x184c1d384030152 0x196e5a484228a77 0x20843f080d3168a 0x210609e816502ee) (w 0xb2406d84fb0cad 0x216e2b08b9889f7 0x13ec43b86471112 0x223c2f18613074e))) (q (q (w 0x1114445816b111a 0x21fc23a8803142a 0x11cc4488a4508ca 0x25fe43e888505fe) (w 0x10842e085390ca5 0x1c843b789e3943e 0x178c30987850f0e 0x100c5e187e08f0f)) (q (w 0x285c28487870c42 0x191c444838d0992 0x11141d384fb10ee 0x21fc23a8803079e) (w 0x184c522867708ca 0x5ac446888f0bc6 0x221417f84731122 0x119450a897f10fa))))) (q (q (q (q (w 0x1e1e43e888505fe 0xdb24bfc84110f1 0xd0c1884b5394ce 0xf5431787869787) (w 0x21f444282ff079e 0x21342dd84228f0f 0x9a42e245bb8cae 0x113e5c6844f158a)) (q (w 0x4da08fca0f023d 0x8442c54bd19606 0x2ffe2aa855d17fb 0x2082600c2370599) (w 0x1c8a601c16517f2 0x184c1d38bf90152 0x5dc3f081651042 0x178c2b08ba68e47))) (q (q (w 0x2fe600f818e974f 0xfcc602c2691349 0x1c8c43c4c078b8a 0x302e380874e9813) (w 0x100c054814512c1 0x303e05483f2981b 0x4e25d3cba71115 0x2aa45ad405d80ba)) (q (w 0x2aa62f184cd12ca 0x268e1fa804f1345 0xd6a608c4331779 0x2d12609c0a9027e) (w 0x5945314c15828a 0x305e43c848b098a 0x131260cc79714c5 0x223444786771812)))) (q (q (q (w 0x306e522878702d6 0x1e540b88ba90ca9 0x222c2b0896b10f2 0x21dc44885e31602) (w 0x1914324863b1112 0x1e1c2628c1b10fe 0x5ac446888f0c26 0x13ea5d4ca450cee)) (q (w 0x15a44f344fb88a6 0x2eec5d345698ad6 0x222426d8891071a 0x304a2b5c6450c76) (w 0x594401882101a2 0x192443b887902e2 0x1f845d08c0910fe 0x221417f8ba90812))) (q (q (w 0x2234447861310fa 0x28525d0ca4502d6 0x131c1fc83710ad6 0x22140b5888d098a) (w 0x19dc447878710fa 0x2e8460c8ba1148a 0x28564c485988ad7 0x195a5d0c5610b31)) (q (w 0x16f42da884d15b2 0x180431745b588a6 0x200c2298840974f 0x1c341834ba982e2) (w 0x33c0904bbb8d26 0x304e30086689813 0x2ffa60cc6010cc9 0x17845ee4bff8682)))))) (q (q (q (q (q (w 0x18cc31784530a12 0x158443c81711006 0x30761d384fa9837 0x5c4401862f0bc2) (w 0x36c2dd4c1f880e 0x307c43c45bb88a6 0x191c60d8888983f 0x222c1b88c1f10ee)) (q (w 0x2e9c4484c1b880e 0x5ac4468b011836 0x291433b84c3098a 0x221417f84070f0e) (w 0x166260dc56b10fa 0xb2428485e117a6 0x5c440186330c5e 0x2c04445856110f2))) (q (q (w 0x18ec44488771122 0x306c43f86450c92 0x19dc26284c306e2 0x15ac2038787148a) (w 0x2f4e43e888505fe 0x15ac5e98407182d 0x21f444282ff0f0e 0x34c22984228ad7)) (q (w 0x2f4e09388208f0f 0x19aa5f6c88517d9 0x306e2228c178afa 0x146260fc4450cd5) (w 0x133429e451983a2 0x11f423f82fe9843 0x1554198842088fb 0x11fe07e84d50742)))) (q (q (q (w 0x2cc2611c6131339 0xaa42134b31879e 0x30962b086528553 0x194c32b820b0ad9) (w 0x194c2848afa8adb 0xc8c2d44afb8c42 0xcac2d54c27864e 0x9742d74c298b5a)) (q (w 0x18fc26a87a89857 0x263e4c78876985b 0x17c2617c4d50aa9 0xa0e31086270506) (w 0x55c3f080a91041 0xeba2f8c2cf16c2 0x2361f783f5011a 0x1c4c07e831305d5))) (q (q (w 0x220c1f7808d0742 0x3f2046c88d10f6 0x221443e82ff0762 0x188428c8624875f) (w 0x17c62f888788a33 0x1466361874d0a31 0x118e37f872b08c5 0x822312cb0d0b89)) (q (w 0x8262cc859f069e 0xd3e32b89cb095d 0x221461682f501f9 0x1c043ae856c8dff) (w 0x1c4e2f18c248adb 0x162a395c0a107e5 0x15740dd821105e6 0x141a3a6c4d5185e))))) (q (q (q (q (w 0x17842ec430d861a 0x2a0c0e0830c8ebb 0xc9c281430d89aa 0x275c0904c258a0e) (w 0xca419689c493af 0xbe41da833e985b 0xe64263433f8932 0x108c1528656985f)) (q (w 0x1dcc5238a1f0b8a 0x1092152c9ed171a 0x2a454b42a7854e 0x30ce0f9858a9863) (w 0x113e2f183a7089d 0x30ce2ae8c331585 0x285a61ac1f30579 0x2bea61bc2f30a42))) (q (q (w 0xa4a57dca1f12ba 0x132c3ae4c3984ee 0x30ee32d81208ebb 0x2ff261ec45d0961) (w 0x2ff62aa855d06ba 0x267261fc70f1455 0x128433c4a27944e 0x302e605851a9883)) (q (w 0x73c190845508b2 0x16642ce84b10966 0x19d44ce869713aa 0x12c44e586589887) (w 0x18ba4e5c45d0592 0x2b41fb4c4587f2 0x15cc2aa4c478756 0x312e29482fe9893)))) (q (q (q (w 0xbfa626c5250a01 0x183a627c4130816 0x28431682950512 0x314e28f863298a3) (w 0x25261e783591291 0x16a262ac5290c65 0x14943194c578ae6 0x316e307862e98b3)) (q (w 0x18ca62ec3b50871 0xf041fe82090a12 0x21ec44184b10966 0x73c60542098c9a) (w 0xc862cc859d0642 0x19aa1e0c6030c59 0x180c3344c0b8af2 0x27b43b985c098bf))) (q (q (w 0xcfe322833e98c3 0x302a631c2730575 0x14ac3194c0b8c72 0x319e3018bec98cb) (w 0x15aa634c20d04bd 0x307a635c2f505f2 0xeb43494c1f8c7a 0x1c1c43b82a903d6)) (q (w 0x220c2248447183e 0x157c2a1883f10f6 0x191c33c42a98a7a 0x31be2228c0a98db) (w 0x16b262bc39918ad 0x12bc255874906e2 0x31c62fc862e8e93 0xc94196895f1789))))))) (q (q (q (q (q (q (w 0x31ce1948c36978b 0x146a63ac4450cd1 0x1342174c5ef05d2 0x27543ac451b8dfa) (w 0x1d661ac82fe8dfb 0x199a63bc2770575 0x9dc4be4c798afe 0x31f630d888c98f7)) (q (w 0x16ea3dcc3310f71 0x55409b45bb8592 0x20844018c7f80c2 0x320606780e501b6) (w 0x1c841f787b90841 0x2e8c2574c839426 0x2ff417c8c5c990b 0x7642984bfd97fe))) (q (q (w 0x322609a8820990f 0x108c0508117019e 0x4f438e872707e6 0x22045d18b4c9917) (w 0x3236446861b07f2 0x19e2647c57305fd 0x324e43f8c918c8a 0x140201ec03d15fd)) (q (w 0xc941884aff976a 0x45c6444c9586ce 0x26746458b4c822f 0x322e31c86789913) (w 0x26e264bc3a71911 0x31724dcc04f1606 0xb9c1834c998676 0x2243498b770e1a)))) (q (q (q (w 0x108421180170076 0x7da173c3f307de 0x1334279470d8422 0x327602f8a829937) (w 0xce6515870f0671 0xc041fb80a1022d 0x45e09e80cf06ce 0x194c64fc5e10c5d)) (q (w 0x1552651c8911943 0x322c6514ca589b2 0x220c29b83390692 0x70a651c03b10f6) (w 0xa5c653c52b0a3e 0x1eec1bf888b0c66 0x2bd4050882100c2 0xc0402784b107ee))) (q (q (w 0xd9c1b58bad022e 0x222a08bc83f10f6 0x18cc284851f1742 0x142418284f29743) (w 0x1784047862b0d0e 0x32a626685c10b8e 0x17042e382810be5 0x32b630082fe9957)) (q (w 0x222c1c189810712 0x224465585390642 0xdc465488871742 0x1c1c175877d022e) (w 0x328c44483331456 0x21ec441888510fa 0xfec1fe861f107e 0x25ac3ca87610e5e))))) (q (q (q (q (w 0x1dcc58b871d1442 0xec1988c9713da 0x267439384210846 0x28aa08bc88d074e) (w 0x133c65543219952 0xbac380877d0e82 0x220c64f856c85d7 0x31f408b456d90f6)) (q (w 0x21da08bcc8d1102 0x45c649477d98da 0x222c2b08ca098fb 0x25ac3ca86330a3e) (w 0x324a64fc8891927 0xbfa649c8890c36 0x324c4484ca19826 0x32344468c7d1486))) (q (q (w 0xbfa63ec11710fe 0x306631d846d1832 0x170c649c2690525 0x13d40d5862f0bc2) (w 0x1dcc58b84cd0a12 0x18cc446861b13da 0x21fc4438c911112 0x45e646811718fa)) (q (w 0x3325fec34117f9 0x6e53380250036 0xc1a066c76b0b39 0x31f61f983ef002e) (w 0x184c4408767192d 0x32364468117111e 0x21fa173c3a705cd 0x2bec3994c8d991a)))) (q (q (q (w 0x13bc6524afb8e62 0x32446464ca38662 0x312619e8c48991b 0xd043c88c11087d) (w 0x2ef61a08bbc994b 0x32be3098c9710fd 0x22442f18afb1909 0x2a0a57dc6130c76)) (q (w 0x2ed4283836d003e 0x321643e84db1507 0x200c18085f116c9 0x195c28482c90a02) (w 0x21dc44885e30c42 0x17c630986490c76 0x19e25b2c5e30cad 0x1ccc50f895d0be2))) (q (q (w 0x32141b884ab0e62 0x223c4408767195e 0x323443e84db022e 0x80429f45f1911a) (w 0x71c0cb85630b36 0x179c31384f50e02 0x142c1bc83730bca 0x21ec441888b0f4e)) (q (w 0x1e143b084cd107e 0x1d544f68b1712d6 0x32163098887171a 0x12ac1b88afb0cf1) (w 0x325c255887f190a 0x184c4b5872f0ece 0x17c44468889111e 0x45e08b8881191a)))))) (q (q (q (q (q (w 0x320a2f8c2f50901 0x328c2104afb874e 0x284c29b83a705ce 0x6ec23f4c838e42) (w 0xe8418680fc88ff 0xcc41a0887f0842 0x18fc30e88870e9a 0x321618480fc861b)) (q (w 0x45a646c30109e5 0x8dc2cd4c979722 0x328e31682cd0a12 0x21a65ad88690841) (w 0x1a543a8878105d1 0x16642ce81cf040e 0x5b416741cf850a 0xb2443c880305d3))) (q (q (w 0x19e43a8c64310ee 0x18740e7837f0f76 0x25ac2d9883f1106 0x194c39a86970e5e) (w 0x15843988a1f0cb2 0x2f4a657c8911112 0xcc41b5804f00c2 0x1c84211842507da)) (q (w 0x19643d08795131a 0x190c43b8c810ea2 0x17ba3a8c64110fe 0x194c5e9c7010efe) (w 0x322416187950746 0x220c3a88b8112d6 0x22242b085b310f6 0x21fc32188771116)))) (q (q (q (w 0xde43dd86790c82 0x12ac1b8837f06e6 0x22044488c97195e 0xc1a64bc88b022e) (w 0xd4c58d4caf8026 0x45c4048c969637 0x26c45d187aa992f 0x32c6320887f0c3e)) (q (w 0x26c437f83a11911 0xfd405788208dff 0xdac349830100c2 0x21a4198833506ce) (w 0xde42f087bb0e0e 0x194c1b8837f06e6 0x1c7439387550956 0xe8c1d4872f0f2a))) (q (q (w 0x32244b5899d171a 0x220c37f88890ac2 0x2244445883f10f6 0xd043a646ff9362) (w 0x13445998a7a8e9b 0x17ac51586c70e1e 0x12ac329837306f2 0x2e3439787950eaa)) (q (w 0x1d34444856112d6 0x13bc4d886ff10fe 0x222c2d9887b1106 0x325c4488cb10c3e) (w 0x166a37fc881022e 0x15a40cb8659040e 0xde427a8701038e 0x12ac31384cb06e6))))) (q (q (q (q (w 0x1e143ca8b170bae 0x17842f6872f0ec2 0x25ac4f683a10746 0x21ec4418c890f4e) (w 0x142c30a8cb1107e 0x2323a6c88b110e 0xdc41b983670602 0x17ac397871d0956)) (q (w 0x222c3d3896b133a 0x21fc1a088870c2a 0x73434a408d8b66 0x1c1c2cd8627040e) (w 0x1d843c2837306f2 0x2e045cf85ed0bd6 0x22242b087a712d6 0x1854285874d011a))) (q (q (w 0x220c44886ff110e 0x45c440883f10f6 0x45c4048c971116 0x1e9c5f8874a811b) (w 0xdfc3a887ba8dff 0x17842848bdd06e2 0x22242b0862f0c66 0x222c31f8c9f0c7e)) (q (w 0xdcc5e9474b87f2 0x196432981cf050a 0x25ac18688890ac2 0x16cc41f887b1106) (w 0x1cbc39088911116 0x1cc450f87350d2e 0x2ed458e85068e9b 0x1d2c33c475189aa)))) (q (q (q (w 0x2f4a3a5c88f1122 0x194c15383c30666 0x1e5439387550a1a 0x26745c682c30ec2) (w 0x158430e8b8112d6 0x18fc43b887f1112 0x21ec44186430c82 0x221c448888b0b66)) (q (w 0xf0c5e942a78e96 0x194c1b98285850a 0xa1432943c38cb2 0xa9c33c42858cb2) (w 0x1b244408117011a 0x223c04683f9022e 0xa9c30f8766854f 0x16a2046c881011a))) (q (q (w 0x31416742a786aa 0x172c20a82950e97 0x147c43c862d0bee 0x221c434c63f18e6) (w 0x19e404681170c3a 0x2344348116963b 0x2f4441048698cf2 0xcc421280cf01ca)) (q (w 0x4f41b88727192a 0x1cbc25784ab133a 0x19044b5887710fe 0x2cce33c887d0c86) (w 0x2cca56ac38315a9 0x45c4408b1d10d2 0xe242948a1690d3 0x314c4434b1d85fe)))))))) (q (q (q (q (q (q (q (w 0xbcc5ea4b338c3a 0x2f5609e8bd0973f 0x10943a480cf1042 0x21c4198835510fe) (w 0x1d2643e82f30622 0xd0c32083b10bad 0x2c7417a85f70622 0x1cbc393874917e3)) (q (w 0x135c5a6896b133a 0x2e44442887d18a6 0x25c425547499666 0x21a4599874906e2) (w 0x1d2604681171102 0x2f54008800d00d9 0x20843dd8693008a 0x39464080e701b6))) (q (q (w 0x20fc43d864310ee 0x13dc33c80cf0d3e 0xea41ee8509046e 0x108421285a90b5a) (w 0x21fc19883550ace 0x21c41888707050a 0x220c43e82f3068a 0xfec1fe85b310f6)) (q (w 0x1c9c58b8bf1110e 0x26744f686a10f2a 0x222462984d712d6 0x2244442887d1722) (w 0x3644783f91666 0xe2417f85f70c5d 0x1d241fc800d0706 0x45c440888510fa)))) (q (q (q (w 0xbfa006c08d111e 0x462b88c2d1662 0x3608b88090019 0x213a022cb0306d9) (w 0x135454140e786aa 0xd160dd8885163e 0x1754581884b00d1 0x284198855506de)) (q (w 0xfbc1f984210602 0x1cbc43f8a130e42 0xe441c184ab075e 0x6ec1d0834506e2) (w 0x1d9c4d8863f01fa 0x55c16743458c3e 0x36c4018879075f 0xcc44d784251042))) (q (q (w 0x2ed41b68367009e 0x190443f864310ee 0x1a7e05082968bab 0x1cbc4c687210ba9) (w 0xb3a2eac4af0e76 0x2e8c2ea46a1827a 0x285a2eac61f0ece 0x175433c42a7854e)) (q (w 0x39e0738b1e8bab 0x221443e85d50622 0xdba1a2c3450c3e 0x26c44b845d58662) (w 0x1d9c1a283710956 0x3943be43458c3e 0x13c1a0812310fe 0x285a3a4c36d06ce))))) (q (q (q (q (w 0x190431f89bb064e 0x19e43bec38905e6 0x23408b8881068a 0x3608b8809001a) (w 0x1cbc509872105cd 0xce2046c61b095e 0xb9e211811781c6 0xff41fd872706e6)) (q (w 0x2d344ce85ff16a2 0x21ec44183a70c36 0x21fc25188211102 0x344468891093e) (w 0x21da1a2c5371116 0x223c2f1844f054a 0x221a152c3a70c36 0x327c2118a2b1952))) (q (q (w 0x2b1458b8373066a 0xfe41fe83fb0e4e 0x2e344f685ff16a2 0xd144448b4d133a) (w 0x208441f887b1106 0xa941d3861b0946 0x21fc448888d1116 0x22040068677093e)) (q (w 0x128c410888116fe 0x1b8c13742a5801a 0x113e30d87aa868b 0x2d443ca83470ad9) (w 0xff41fd896b0bfe 0x163429b844f07f2 0x2244446861b074e 0x128c410849f10fe)))) (q (q (q (w 0x15b6152800d1102 0xccc19a83210845 0x2d443938ac5162e 0x221c4ce8b8d13da) (w 0xfe41fe83fb18a6 0x220c2b68889089e 0x2244440883f10f6 0x21fc44683a70c36)) (q (w 0xc86152800d093e 0x220419087670f55 0x21fc446861b1122 0xa945e7800d093e) (w 0x3425188211102 0x1c8418687aa854b 0x21fc44884af0e5e 0xb9c210430d893e))) (q (q (w 0x1d0426984f307ba 0xdcc14287010b22 0x17fc5238a1f162e 0x221c30e8b8d13da) (w 0xc341fe83fb0ea2 0x208443d88830a6e 0x127c43f88910946 0xb9e30f888b0b66)) (q (w 0x33c072898f0a7d 0xef45f489dd0996 0x73c1bc874d076e 0x287c32c86530bc2) (w 0x1cc430e8aa70d2e 0x12bc5a6872f0e6a 0x16cc43f883f1106 0x73e448888b0ac2)))))) (q (q (q (q (q (w 0x48429f803503d9 0x2a9c268812516ae 0x1e543a086d1131a 0x194c38081ff0f42) (w 0x31c42f0837317da 0x1d3431784b1167e 0x220c30e83e7110e 0x158430f85b310f6)) (q (w 0xff41fc88911116 0x1e541e1403587f6 0xff401a896b0bfe 0xb9c4448561039e) (w 0x19dc43d88830c3e 0x21fc44884a31042 0xd644585b3093e 0x73e4d887671699))) (q (q (w 0x11fc4434035806a 0x7b630e8b33178a 0x14a42d4855f17c9 0x1cc450f80fd0712) (w 0x3940508bca83ff 0x7fc1d089dd07e6 0x1cbc509872103da 0x45a0f6c891095e)) (q (w 0x45e2108423068e 0x17dc2e68c4905fd 0x18cc29480fd0c5e 0x221443e81ed07f2) (w 0x132c0ee854283db 0x107c13b8b47057e 0x2d5c0908877019e 0x1cec4c683a107da)))) (q (q (q (w 0x21da0ffc72f154e 0x277406780e518ee 0x7fe5a684af03fe 0xa9401a81ed1112) (w 0x128c410849f10fe 0xb9e440800d0cee 0xf841ad80e51725 0xc1428e430d8742)) (q (w 0x1c1c29c874f0d26 0xcd406f82850e02 0xc3421084230666 0x2c5c629888709ae) (w 0x26744f687950e4e 0xff41fd8b3312d6 0x7b444482e707f2 0x21ec441887d0c3e))) (q (q (w 0x128c4108677107e 0x16cc24f887f1122 0x3415280350b1a 0x2dfc44081cf1102) (w 0x3425188211102 0x73e30d8b4c806b 0x45c0f6ca471719 0xfec4b5872f0962)) (q (w 0x220c29b81cf07fa 0x45e1d3861b10f6 0x1a4c08e801307ed 0xcd406f870715ea) (w 0x12c4210842306e6 0x1cbc510871d0e4e 0x25ac4ce83fd07f6 0x21ec4418889169a))))) (q (q (q (q (w 0x222c1d3861b107e 0x320c3974013822e 0x18ba08bc61b095e 0x136462481cf995a) (w 0xdc44e2851f0a52 0x21f44b5872f0962 0x45c1fc8767110a 0x186c41f887b0ae2)) (q (w 0x1c043bf4117911a 0x2b142108cab0666 0x13344ce8b8d0e4e 0xff41fd8c53110e) (w 0x2d341fc83ff0ece 0xe9c00981171112 0x21ec441888d0c36 0x21fc25188210cee))) (q (q (w 0x2e9a009c64d093e 0x13542eb8be90792 0x26c430e85f5110e 0x127c0098b4d022f) (w 0x1b243b342858cee 0xa14173c3f9054b 0x220400680350026 0x222417381fe850b)) (q (w 0x128c4108677050a 0xd4009849f10fe 0x482006c881001a 0x2e8c0064013934a) (w 0x14fc286803c801b 0x19d453d87550d2e 0x220c30c84cd171a 0x2224445856110f6)))) (q (q (q (w 0xfd46578a96806b 0x48a01ec9ed141a 0x7ac07085410072 0x1b3c56b803c8073) (w 0x129c1bc87071456 0x12ca01ec45908aa 0xe401e8c4307fe 0x25ac3aa898d0e5e)) (q (w 0xd430d8b8d0d8a 0x21ec441888b0ac2 0x21dc22c8455107e 0x21fc32288890c92) (w 0xf6440800d0896 0xcec2798509142d 0x127c1b6836b0602 0xe419b853c83ff))) (q (q (w 0x14642af870f099a 0xc7c1b885a91456 0x1cbc31084b30a12 0x25ac3aa895d131a) (w 0x16345c689ed0d8a 0xc0462883f48073 0x147c50b850105f2 0x223430d887d09b6)) (q (w 0xc5418f84f2850b 0x2b407086930e0e 0x13c54b8123015e 0xa1444384cd03fe) (w 0x263439784b306e2 0x1b144b58a0d162e 0x20fc43d888313da 0xa16446861b1112))))))) (q (q (q (q (q (w 0xa1444785e30071 0x116422a887b1106 0xf4444864910ee 0x34225887f0c8a) (w 0x223430d88911102 0xd6c0708ca88073 0x133428e83dd07ca 0x2c5c34b8ba1110e)) (q (w 0x2e344f68675158a 0x186c41f887b1106 0xff43b383ff07f2 0xff451587010e9e) (w 0xf42c68039094e 0x192432288771112 0x116422a887b1106 0x34448844b10fe))) (q (q (w 0x19e201cc88d1102 0xc7c28c403d893e 0x1cbc3c284b30c42 0x112c01e887e850b) (w 0xe44488881001a 0x12141ff8c428073 0x15844b5872f06fe 0x21ec441888b006a)) (q (w 0x2bfa01ac61b1112 0xd443e84db0a3e 0x127c0778c7f0f76 0x117440180391042) (w 0x1164446887f0c8a 0x2244006844b08aa 0xd9409d403d9102 0xb9e1d080a10876)))) (q (q (q (w 0xc64603850107ea 0x220c31085190a12 0x13bc30d849f10f6 0x11624f8044861b) (w 0xc041fa82e707dd 0x27542598371008a 0x284c3b7830d0f1e 0xf444785e3050a)) (q (w 0x136c43d888309de 0xd42c6861b10fa 0x127c0778c7f0f76 0x117440180391042) (w 0x223443f8645088a 0x34225845508b2 0x7fa01ec8811122 0x2c5c25983711606))) (q (q (w 0x13344b589ed0e5e 0x186c444803d110e 0x3bc63f87bb006a 0x200c01c8821093e) (w 0x223443f864508ba 0x34225845508b2 0x2f4201ac8811122 0xd420087e102a6)) (q (w 0xe441080ef093e 0x1174401844b10fe 0x3104440800d1122 0x112c01c882110fe) (w 0xd64408891001a 0xe60e0830f0a09 0x21fc24f88010069 0x3444088910896))))) (q (q (q (q (w 0xf60ea8504806b 0x307c022c1f70aad 0x7fe31c857118de 0xb9e280832d0af5) (w 0x1454186c56f0965 0x1b3c63e431586f2 0x1c743bb43219456 0x186c1758321076f)) (q (w 0xf0e2f085c485d7 0xa54134841f98ea 0x1dbc1f9843b8142 0xde4259872f1426) (w 0x21ec441861f05d6 0x186c22384490c9a 0x13bc31c8537074e 0xc84576831485d7))) (q (q (w 0x21ec441872f1426 0xc5627784470892 0x133c5628aeb0b81 0x28ac19086c70e2e) (w 0x223c18a84b306f2 0x21ec441888b05d6 0x342238449088a 0x22341d3861b1102)) (q (w 0xd431c853710fe 0x15c433542eb89de 0x3422282eb089f 0x1a4a175c0350c72) (w 0x109c410808901c6 0xda41b683310946 0x5c1808707193a 0xfbc1b883790f76)))) (q (w 0x1c9c259848507e6 0x25ac4ce872f0e3a 0xbac26c81ff1116 0xd441f887b1106) (w 0x220400684470892 0x21fc44683a70c36 0x5d7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(2,1026919682631073927),(4,9664774160),(6,8264925041732094754862),(8,626473226634517448221701800130),(9,10552339302574729715738),(13,8486475161390424465556),(26,76170591560763370100867104),(28,15571148935),(30,1044962120431968425),(34,75566571647587284057178284),(46,8191075032088662122631),(70,1427404240209083502869967680863102545730748448),(73,126033542186047456325828627),(102,13023977838920902246448),(115,5111781311226121239412233716981960),(126,8966176081197418266670),(139,626473226708304419016095490094),(143,103668857163972541377855502),(152,1013417129213616223),(181,1094498417932353582),(194,1097763),(196,2170465435547780508135207559380998),(199,13020487814),(200,13020520582),(201,138005152481459),(202,1859718),(203,14905419600110310195234),(204,13020536966),(205,13020602502),(212,107214464712872),(216,1324083581899038726),(217,1324114368224616454),(221,8966185102140568354862),(225,1035923583082487942),(231,76473745596113478644990146),(233,130870057148278909912268808),(246,190773858320478),(251,102266259734699),(252,128654538801323),(253,128655344107691),(254,128655344124075),(255,9335137998015013699677),(257,9224353924389826445468),(260,275402448356743908844728387031838903921609958528237600),(286,13577348635934796931113),(305,1080969475564880016),(306,1121528814205984976),(311,1378133375302656018),(312,1378164161628233746),(316,133053390684339),(321,62481261175213735669985597362130321492),(322,2525648443372210990819499435423456353196075182381066633248),(338,76473524181118301676183598),(339,9298244509318241714379),(340,152227352160000400256456400129040987429432291351444861224925642758),(362,1097795),(371,74962256293719262833090758),(372,12953297041),(373,40213913793413593774952601708541624352),(387,1468229558448218118),(390,21270102396309607776060447882545332256),(392,8486502187386436911298),(394,145228483570177267344839011289316757915045495759678268608805716000),(400,465525886129835041520353019666609767776322),(411,1486237360156401674),(412,262473514573386303199385239562),(415,1090000317541212365),(417,128657491853515),(418,1801471740275482642),(423,2596457949339663019897467078934560),(429,38689980082625488284237846),(450,13208620922791976034402),(460,8892357587952331268290),(463,1080987070167130256),(471,12953313437),(473,14631469267),(474,16242082003),(475,3039575),(480,139104932921525),(481,13651694061332678197298),(527,916152102853175553559618011186),(539,1572959),(541,916152102853175553559618011159),(551,1139548160853369052),(561,2515266406971510306941989988876316),(566,9335079443522806939842),(567,5132068668660478366202474809327810),(574,9335079443521531822237),(577,1135030266232520860),(578,106389641527148872540094481),(602,115154907121676045832028192),(616,194621209362531),(617,194621209395299),(620,16242229475),(621,133056612294850),(637,316950433268988321034756644893),(653,282281160255261593010564563010),(663,1117024664621465768),(664,1080992019110232232),(665,1117020816129196200),(666,1117024664621220008),(669,299616249592778214167334305817),(692,20771479616325677961960456857401491490),(693,8301953677456122576942),(706,9187573055923462873301),(707,1080994218401956012),(708,76171219020335037466517712),(709,1135039063399170220),(730,2596457950247021453879343940329501),(733,63145348290971402350547985950191345693),(746,122059079401547),(759,13724918087124272185396),(760,8265136760399987286172),(761,13724936103172250435636),(767,37783285731457754166722591),(772,1135043461982863572),(773,1135043461982863540),(774,1117027414004367540),(775,1135041812513849524),(776,1135043461982617780),(785,316950433342860874519413391408),(786,13651266219368145379410),(813,10588854487257897910298),(826,233105055989854),(835,14351864145614343323654),(836,1035949973643051142),(837,14499438098204019736582),(838,14647012050793696149510),(839,129660319644891343849947155),(840,14942159955973048975366),(841,15089733908562725388294),(842,15089887040847405711394),(843,3481969),(844,1292559484488826894),(845,3547451),(846,623997044324487282064988283088),(847,1359895),(848,1581089),(849,3481873),(850,3514641),(851,3547409),(852,14315123789751604543522),(853,14499591230488700059682),(854,3449113),(856,3416349),(857,3514653),(858,3547421),(859,3023135),(863,38689980082625488284237838),(864,38689980082658477660061722),(865,14499591248083033849922),(866,237503102500958),(867,3187043),(868,139104933011672),(870,3350823),(873,3383599),(876,3481903),(878,11179303431549678649392),(880,34458075442046894512341010),(883,3350835),(885,3350841),(886,3383611),(887,2580783),(891,1139547611231781084),(892,1097829),(893,3219811),(894,2974049),(895,2787923944158480392622176751435610477396803630),(896,14942313105852063088706),(897,1067481768574460076),(898,15436136550),(899,15052993570294320398402),(900,16241442930),(902,130304611565739),(903,3187019),(905,940873120095347694268727517276),(906,11584965138294637936671),(908,103670111835338168452448288),(910,3514711),(912,3383643),(913,4564020058271003552001129316048942),(915,3514715),(917,12618253054838561243218),(918,16107225200),(923,1013431976244936864),(924,10470080540),(926,16644096120),(927,15704572010),(930,36574286196931022469922886),(931,3039591),(932,47524667765275849489883863985649090591),(933,119309964877975),(937,1661887643309064234),(938,3416427),(939,3481963),(940,8412710709691464351938),(941,1058448728514674830),(942,1126033509451735139),(943,1876102),(945,3121521),(946,3088753),(947,1116988371609788462),(948,15705358563),(949,3023201),(951,3383667),(952,9298275992726473170974),(953,3449203),(958,9298289550262921838793),(961,136355079839911),(963,104576695506072249255059485),(964,1458311),(965,136355885244595),(968,129207382008018),(969,27808651491856696322809878),(971,1013405584475807790),(972,2213875024314985848857),(973,626472622171585122908373622984),(977,1013405584474882078),(978,999887088877944967),(979,4868347809887468241392365545914414),(980,623997346814237133501460283602),(981,4612217496515839197216),(982,188574835064926),(983,8302034748848565960864),(988,122059749941319),(993,15503999111),(1007,10201645080),(1024,16309272795),(1028,16980533470),(1039,10604298270),(1056,37388452317356060101765486935456202781),(1058,12483346490),(1060,1026944424327389378),(1062,11585118278274758623261),(1065,14630830170),(1067,15033483360),(1069,316950433342874388617702916188),(1070,8412589094907325808808),(1072,10551947470165694996505),(1074,1013405584475791406),(1078,614086269569743740314831822894),(1080,69521425968612585948905666),(1082,1135006073687965820),(1127,74961702828337858925043871),(1130,1126033512673747122),(1184,8264925050529462878257),(1185,864786795631353905),(1186,1612353544764842051),(1187,1612353544764842019),(1188,1026942225639678146),(1189,122059348320398),(1190,13208413749512468447302),(1191,38689980082640883326271514),(1192,11142049619144025038865),(1193,3383583),(1194,9150621011627119288416),(1195,9150621011629736509529),(1196,9150666047626010296409),(1197,137451504287771),(1198,3449209),(1199,1094503917638443206),(1200,292182262275106958398390976526),(1201,173181672276062),(1202,13872496542763753201752),(1203,2892063),(1204,13023824671998182866958),(1205,227057742037086),(1206,38690090871222505315172408),(1207,1085489020191482032),(1208,194072393203806),(1209,38689980096170375852458016),(1210,2892091),(1211,8855473062466563088465),(1212,3481959),(1213,15680263944040574664742),(1214,126455783997608),(1215,4563973012618029799479677112664093),(1216,1121530463808970968),(1217,626473226154857061359633563802),(1218,68916963049800270660255886),(1219,3039601),(1220,202868486226014),(1221,1026937277300359313),(1222,3547423),(1224,16308986006),(1225,11745304711),(1226,1661854653933240334),(1227,1661854653933240358),(1228,137451504222235),(1229,8855419025868775497821),(1230,235304079245406),(1231,157788509487198),(1232,2482463),(1233,846818089928565731052352618511),(1234,1458199),(1235,137454793089219),(1236,106389641527148872540037137),(1237,16644882551),(1238,15034171487),(1239,86441664500191847218667534),(1240,136351119761454),(1241,11142315338119512449038),(1242,747772005199160331514836926478),(1243,13020586118),(1244,86444616213450063763210266),(1245,8634076145474074149062),(1246,11179150264627227738126),(1247,1013416029701980302),(1248,88521223381088),(1249,995401079087431770),(1250,1139543212648366288),(1251,127558852821167),(1252,9335178538109382574258),(1253,2596457946921811380661609713369117),(1254,1085491220154351776),(1255,1121530463808848073),(1256,999895335282401434),(1257,16912531580),(1258,3514721),(1259,2596388618048186500197491214073878),(1260,2596388617443280652359075392307214),(1261,14631026783),(1262,316941969902793790644325449754),(1263,3416379),(1264,2580767),(1265,38094512531770451473069501516647638381518255775826),(1266,1572998),(1267,2028448957264014187371642338213922),(1268,8412728729038447321282),(1269,9335079445721628819616),(1270,230906032734302),(1271,14056963983500848717912),(1272,9335079445720152416409),(1273,9335079445721964413122),(1274,8633787827675942182942),(1275,139102919434394),(1276,1008893737302753326),(1277,123156980031534),(1278,111063963394207),(1279,123709286916288),(1280,138549069316191),(1281,132506252296390),(1282,954875284611940486),(1283,1126021967399051459),(1284,1414228693312036890),(1285,139105000005852),(1286,3449175),(1287,2810143),(1288,292182262275052915202862563350),(1289,3383639),(1290,38689980168235667545636944),(1291,9298244509318241714380),(1292,3547439),(1293,127005539819670),(1294,2892119),(1295,3416445),(1296,3514655),(1297,1121529912374952103),(1298,136354475204704),(1299,38689980096170376120893472),(1300,9298028306845622304814),(1301,14315123807345938333762),(1302,16980590821),(1303,136351925067834),(1304,136350046019614),(1305,15033679967),(1306,1126006022265520301),(1307,2892079),(1308,1589797059895279630),(1309,123157785337914),(1310,96217939001494),(1311,16241918071),(1312,16174817455),(1313,16980361435),(1314,2048225),(1315,3416411),(1316,2842967),(1317,12654889823513367691290),(1318,1134993976173994014),(1319,136352327803005),(1320,12765664864647378591770),(1321,9298028305192797995054),(1322,136352327802993),(1323,136354475286653),(1324,1117015863494451230),(1325,136354475286641),(1326,1089990967194968094),(1327,136354475802753),(1328,15101075609),(1329,95668115595310),(1330,67103057725954976705020038),(1331,126457260597382),(1332,15369224287),(1333,68917073707744515891708064),(1334,292182262275052915202862530574),(1335,3529530495754363454799488212975630),(1336,20106703344301110340738612848971055138),(1337,16644874359),(1338,127558852591791),(1339,13087522911),(1340,127005338452110),(1341,39881586388236554587750916329493315630),(1342,1130506321411072030),(1343,15503745190),(1344,136350046027871),(1346,8929278060856559296542),(1347,8634085096041432768608),(1348,8265123215508995563547),(1349,137455262802130),(1350,232747236229651964539936358414),(1351,1085495067505434797),(1352,114362766712991),(1353,106114617516174),(1354,8486340030308973068315),(1355,38689980082625488284205070),(1356,136355549806721),(1357,137451504312490),(1358,2040037),(1359,132505715417264),(1360,8855446076609705607312),(1361,72543814318141199938093198),(1362,9298167939323382202461),(1363,3383659),(1364,309521584070648513799190675530),(1365,1040453573673074823),(1366,94905289007684416478355482),(1367,9224371956378910744651),(1368,124524082331790107717861432),(1369,122059079401553),(1370,15503450247),(1371,9298244509318241452204),(1372,123615100178952994078932998),(1373,2028448957264014187361744988487686),(1374,2028404384168011861222355525255174),(1375,247615513981974117185715519494),(1376,15033557087),(1377,1062978719843958971),(1378,3416435),(1379,128655813886123),(1380,999913476620140679),(1381,14020628948305098670140),(1382,96218677100679),(1383,128655344148651),(1384,16174817449),(1385,9150422825756194070571),(1386,1085492868750647490),(1388,3121467),(1389,999887088878010503),(1390,1058467972921213070),(1391,9335178533710799323306),(1392,13651694061332678328370),(1393,9039913523944877555868),(1394,111225898279992692725645329),(1395,1117027414004408500),(1396,8264852992934283698191),(1397,139104999932021),(1398,139104999088221),(1399,96218677321870),(1400,16443654355),(1401,1085489569477476494),(1402,8296213658008196325213164938575882),(1403,1950091627960090666),(1404,1085497268072218825),(1405,8377184874554079163460022900056152),(1406,1139548161121812693),(1408,132506252443864),(1409,10671480878),(1410,114852675792884724251983932),(1411,12886204559),(1412,67103463612887336456732814),(1413,999913479774462087),(1414,1228851),(1415,2048095),(1416,1126029663980224636),(1417,91819892490375),(1418,111225898334040836727767088),(1419,3449191),(1420,8412728729038447247554),(1421,8412710712439840768194),(1422,623997044324487280414646960322),(1423,74962293209726508034818248),(1424,68010268698597898235125790),(1425,9187505493132019597506),(1426,13490512064),(1427,14630830175),(1428,127005539680408),(1429,16712106089),(1430,108203214796074095909085222),(1431,1013431976714641568),(1434,138551351058529),(1435,8966135555399117086874),(1436,1058467972921295046),(1437,106390194929471084095078425),(1438,139104597319899),(1439,136904701575337),(1440,86745150360733360006561824),(1441,2596388618048186536226288233037846),(1442,1288047087694594073),(1444,2842911),(1445,38690238458685344117882936),(1446,38689980096170376120959008),(1447,16309379297),(1448,4612217496515839148106),(1449,8486502187386302218374),(1450,15503736999),(1451,10551947470165694996502),(1452,1085497268139204777),(1453,13356005721448725102666),(1454,1121528813870252208),(1455,132506252296327),(1456,12953297049),(1457,13097485548602093813766),(1458,114852675792889122835365948),(1459,8412728726838417309849),(1460,1126034609567867050),(1461,316941969755170267668999782422),(1462,86441664356061815668711446),(1463,16309272763),(1464,8670996651920387014850),(1465,12765709902292852490266),(1466,67103057725954977309114512),(1467,32039338462675541940060166),(1468,16779059419),(1469,54104153325713962316554266),(1470,134706483716262),(1472,39881586388236554587750914130335727662),(1473,132506655146153),(1474,106114214789265),(1475,1035925232752582790),(1476,1589803107410591770),(1477,316948316837133727796056809494),(1478,228707009478750),(1479,316950433342788809778146836509),(1480,16309379294),(1482,136905574031573),(1483,209465555992670),(1484,38690238445175095931158620),(1485,38689980082640332966412314),(1486,11342651527),(1487,8671005664617535480002),(1489,11677319201),(1490,13023824671998182899734),(1491,139104932790485),(1492,4564020058271003570003982752038958),(1493,13577744960948678787176),(1494,122059750981767),(1495,16309297371),(1496,139104597467356),(1497,1013431975707648145),(1499,136904701657257),(1500,13023824671998182899726),(1501,252561531298705554139634548742),(1502,8670969634171248820270),(1503,316948316837133727797264859167),(1504,8301904123565697253406),(1505,579425459811522077639044563138),(1507,13208413754460270772294),(1508,122607224225838),(1510,132504104468625),(1513,2434178864865468816033824912195636),(1515,581901340111485299967867289794),(1516,1126036812349587637),(1517,68010268698597897027166254),(1518,316950433269073898775002185808),(1519,8855486620552901755047),(1520,1126036812349456565),(1521,16712007797),(1523,104575551798932479471476767),(1524,9224471048769685373140),(1525,1139548161390305516),(1526,810743601982406702),(1527,1126034063570124883),(1529,12765845008632406229066),(1530,11946827945),(1531,10551947455322220896281),(1532,13020487823),(1533,95667108560926),(1534,623997346592862697666354331867),(1535,76171551088751611135877324),(1536,1581105),(1537,86446498006569551689113646),(1538,417815),(1540,10552235719783300194326),(1541,139103993299117),(1542,299617156287097856157190070286),(1543,103367511432038938879189017),(1544,67103463612890086242476078),(1545,1139548161390117077),(1546,1288046537603227665),(1547,1139548160853246157),(1548,626472924218563573681246240962),(1549,1139548160853123165),(1550,316950433269082898276802846749),(1551,139104060137565),(1552,13355960682703672369226),(1553,1927611017379864670),(1554,127008761258150),(1555,132506990485703),(1556,132506990485680),(1557,1085495067505336465),(1558,1139543212648243401),(1559,596756016009306079611418329248),(1560,38689980082625488284229646),(1561,623997346519053198424100389051),(1562,1126029112009662618),(1563,9298244509318174605513),(1564,16308986022),(1565,232760536037179362330903003158),(1566,871548477895258300936232370205),(1567,12212194982943049449538),(1570,16712106073),(1571,103367511526617828783546387),(1572,1126032413766205645),(1573,75264524651118265860980930),(1574,1121523315976511686),(1575,9187505488733100589209),(1577,136905372786904),(1578,136905372664009),(1579,596758131887771846590951170242),(1580,136904701575369),(1581,9298280542512233480372),(1582,75566792949966077096001738),(1583,1139548161390117045),(1584,38689980181750314315792466),(1585,137451504312474),(1586,136905372663977),(1587,76473745672651580418359342),(1588,7084346957107501006992),(1589,1013427025824710702),(1590,15772401851),(1591,139103992914013),(1592,136905506881717),(1593,9298244509318174679241),(1594,139105000128605),(1595,137455262458010),(1596,1139548161054744749),(1597,1094501165839007912),(1600,67101803108621547827740699),(1602,73450914551750341852250158),(1603,1080992019110232241),(1605,16980467934),(1606,13208765037980051890274),(1607,72846525446943617089863874),(1608,15772401883),(1609,1359923),(1610,8486502192334641905858),(1612,75566792949966077096001741),(1613,108203214805083494590242886),(1614,95667243573294),(1616,626473226929633823804744073410),(1617,111230362982079011971014764),(1618,619041052225937777969121837102),(1619,9187564044322335940742),(1621,7545972485668620737230982064275538),(1622,76473745672681269380055234)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1428847,get4 s1428847 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1428847 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c7425983790641 0x222c4b5899d0e5e 0x2fb223fc87b1106 0x75410a84cf8782) (w 0x12cc1b885af0b52 0xc041f78a0d0e66 0x135e28f85010a06 0xa2c3908bf30221)) (q (w 0x19b42f0860d050a 0xbe42be833106ae 0x21ec44189bb06ce 0x223c2c684ef10fe) (w 0x13c4d78bfa8517 0xd5c1a1836a86af 0xa142f0866d0afa 0xfbc38f8a13131a))) (q (q (w 0x18f443b828b0602 0x200c222887b1106 0x135c447858d089a 0x112422384ef08fe) (w 0x21f417584db001a 0x223430d887f074e 0xa12145c881006a 0xc041f78a1315d6)) (q (w 0x220c1458c171376 0x223c2c6844510f6 0x111c277847f09ae 0xbac26d800d0892) (w 0x186c43f83a710fa 0xa164408035111a 0x1404145c5a10cd9 0xc0418c86210bc2)))) (q (q (q (w 0x284c4ae83ef0642 0xdc4259872f0e66 0x223c277887b1106 0x15fc5f6431989ae) (w 0x31d417f866b0c0e 0x221443e85230a42 0x181c5f64357888a 0x75410a82ff18ea)) (q (w 0x16bc2d485030612 0x19dc60b83570a02 0x13bc23f8319050a 0x112401a8445110a) (w 0x186c440800d088e 0x136c43f888d074e 0x1a4a142c87d05d6 0x22c38382a9066a))) (q (q (w 0xfbc2e380170606 0x1c9c3aa8ac507e6 0x13344ce8b8d0e3a 0xbac4448285110e) (w 0xd441f887b1106 0x220400684470892 0x21fc44683a70c36 0x31bc6338c748117)) (q (w 0x2d844a142858c72 0x109c43b86771902 0x157c29c8c1f0cd6 0x2b142cc859f1956) (w 0x26745c687610e4e 0x1934222888b12d6 0x342268803088e 0x147c28488891102))))) (q (q (q (q (w 0x223459f82850c66 0x1d841044285801a 0x7fc445896b0e5e 0x220401a861b0a6e) (w 0x2b146554209801a 0x82444484cd171a 0x1dfc142888709b2 0xff420087010fc2)) (q (w 0xfe425383ff0ece 0x111c30d83a70116 0x21ec441887f0892 0xd4326800d1102) (w 0xc24626408b911a 0x127c52180348413 0x26e2045c08b050b 0x32141b642a9819e))) (q (q (w 0x1eec1908c9d0742 0x12cc242837106f2 0x25ac4ce872f0e3a 0x111c224887b1106) (w 0x13540ff888b09de 0x220400680350116 0x14040eb8bec83ff 0x175c1848c250512)) (q (w 0x3f626a80fd0bbe 0x135437b82090375 0x21fc08b81fe8377 0x7fe01a808b0c6e) (w 0x223a175c637022d 0x2ec418085f50dfe 0x12143dd8c9d06da 0x22c31b84451116)))) (q (q (q (w 0x12cc1b8800d006a 0x18dc222844f1102 0xc6600680350116 0xc041b6874917f5) (w 0xdc418c83a107de 0x1cbc510871d0966 0xc66440896b133a 0x135e31b8445089d)) (q (w 0x22c0ff82eb0631 0x1eb419041ff806a 0x223c18a84b306f2 0x13bc07e81bb0742) (w 0x18dc222887b1106 0x222c63784470892 0x3401a808b09ae 0x143c0d840fd9102))) (q (q (w 0xfac05784f309f2 0x109a0d8c41d0242 0xda4349833101c6 0xfcc1808305015a) (w 0x1b1c26981b107de 0x1c1c5158c9d0d9a 0x12141b883790f76 0x1c9c4ea8b170966)) (q (w 0x26744f68a210e3a 0x16cc41f887b1106 0x3422384490116 0x208407e88871102) (w 0x18dc0ff84a3022e 0x21fc26b888b0a6e 0x3f600680350116 0x31d208bc5270c59)))))) (q (q (q (q (q (w 0x6c631b89b10bea 0x6ee01a88090115 0xdc36384d10a85 0x2bc1bc8abf1456) (w 0x1d541ad81230966 0x106c20e8a2113aa 0x222c23f899d171a 0x16cc41f887b1106)) (q (w 0x3422384490116 0x128c41088891102 0x2fb4184803c806f 0x31d42fd85fd05fe) (w 0x21f42d485af0afe 0xf631b8357110a 0xe2417f85fb18e9 0x18dc442887d007a))) (q (q (w 0x13bc0d880371836 0x3401a808b0c6e 0x17d43d3888e806f 0x18dc63a403d8bc2) (w 0x2fb412c88788363 0x14242d485af0afe 0x17f401e888f0c42 0xdc40d885e10bea)) (q (w 0x27b44ea895d0966 0xdc443861d133a 0x3404580350376 0x3643f80fd1102) (w 0x220404582a50069 0x161a006c00d07f2 0x304421c403585f2 0xde24f833b13ee)))) (q (q (q (w 0x167a006c2850019 0xf61bf84850ed6 0xfca006cba30019 0xe9c213408b874e) (w 0xfba07ec36b0662 0x142c2cf41b1874e 0xe9c5b7888c8377 0x21dc35c8a470842)) (q (w 0x3424d8793024a 0x1e9a0ffc8210152 0x1534173888d0bc6 0xd9c44783f90c7e) (w 0x3463588490936 0x30ac33c887d110a 0xcb419289bb10f2 0x131c2b58b2308d6))) (q (q (w 0x212424d84c91766 0x224443e888518d6 0x2582142c00d02de 0xa9630d80a9074e) (w 0x186c054830114dd 0x21f4591833b06ce 0x20841fc849b110a 0x212424d8bda85cf)) (q (w 0x21f4442800d18d6 0x111458181fe85d7 0x11ac5b387e110fe 0xd9c198836d009e) (w 0x11e42b584c9064a 0x31ac424849b05d6 0xc5643e8885001a 0xdb418a814517f5))))) (q (q (q (q (w 0x13245b383250fc2 0x221463588490936 0x15ac14287bb10fa 0xa1600682eb08f2) (w 0xbae2108a4907ed 0xa1600688650509 0xdb418087ad0361 0x291c3c38bfa862b)) (q (w 0xe9c30d81b10e2e 0x1ebc1a9830106d6 0x132426383f9090e 0x3463588490936) (w 0x224443f887d110a 0x25fa18cc2851006 0x114c190c00d074e 0xa14401889110fe))) (q (q (w 0x10b433c43198632 0x15ac192835786ce 0x31ac424849b08ce 0xc6443e8885001a) (w 0x13c3cb82e68837 0x104419d87e106d6 0x31ac424849b1646 0x4f443e8885001a)) (q (w 0x31ac179886c88ff 0x136c28044d7801a 0xcb419283670682 0x178c3d384d70ad6) (w 0x106c263847f111e 0x3463588490936 0xfe42d9887d110a 0x285a20dc8910632)))) (q (q (q (w 0x15ac19683251672 0x221463588490936 0x59412f447f90fa 0xb9c2c0807303aa) (w 0x1f842d485af0a06 0x131c09e84110a3e 0xcec1b5804f08ce 0x5d403442e78936)) (q (w 0x136c173841702be 0xcfc2638bad06d6 0xbcc233833b10e2 0x212424d841b08fe) (w 0x21f4442800d18d6 0x2ff20afc3190b66 0xaa415e441b8c8a 0xcc40ee864906d6))) (q (q (w 0xb2453d853f10ee 0x22245c08561099a 0x2e344c687550836 0x200c44384d90d8a) (w 0x111409e85b3050a 0x1324261861b1116 0x21f44428c6b1092 0xc640af800d0936)) (q (w 0xc241ab42a99122 0x130c233856b0552 0x2214635884902be 0x3418c849b10fa) (w 0xd5e5de8b1c8553 0x1a223fc88510fa 0xc9c2d780730f2e 0xd045d6836706d6))))))) (q (q (q (q (q (q (w 0x221463588490936 0xf7431044d790fa 0x1dcc4ae894d0b82 0x142426689ed162e) (w 0x222461b8589110e 0x11fc44785e309ae 0x119c2b582a90c36 0xc640af84c90986)) (q (w 0x3463588490936 0x57e448887d110a 0x13c198879703fd 0x4f43f0836d06ce) (w 0x130c263840f064a 0x126c43f848708a6 0x21f44428c6b1092 0xbcc14288031122))) (q (q (w 0x340af888d02d6 0xa16054812483ff 0xaa609e81651042 0x57c446880103fd) (w 0x1e8a0afc00d0936 0x1f8418a804f054a 0x27cc263813d0c36 0x2214635884902be)) (q (w 0x1044006849b10fa 0x7fe1fc800d081a 0x57c18ac49b1915 0x126c07e4319801a) (w 0x22140068c6b1092 0x233c26340fd90fa 0x31ac424815f13e6 0x3424d887d110a)))) (q (q (q (w 0x48c02780fc87bb 0x200c1ee882101a6 0x27cc263813d10ca 0x221463588490936) (w 0x2634006815f10fa 0x184c4ce87270d8a 0x26ea07ec1ff111e 0x3f417981ff864a)) (q (w 0x31ac424849b0632 0x21fc43e8885001a 0x18a433640fd911a 0xf762be83198b52) (w 0x21242068b2313e6 0x57c43e888518d6 0x30b44dd447f801a 0x21fa26bc2f3064a))) (q (q (w 0x223422284c90642 0x3f4261847b1006 0x21f44428c6b1092 0x3f60af800d0936) (w 0x57c190c6371489 0x7fa07ec00d01fa 0x2cf20ffc2f30022 0x19ac2c381a30c1a)) (q (w 0x326431d84691646 0x18ec2348ca50986 0x31ac424815f01fa 0x3424d887d110a) (w 0x4f461888208a1b 0x223423f888f0c26 0xdb40278b670fc2 0x18ec01b856b064a))))) (q (q (q (q (w 0x11a426384c30a1a 0x31ac424815f01fa 0x3424d887d110a 0x3f423484c70f2e) (w 0x2214635884902be 0x11fe006849b10fa 0x1b144c682a910f1 0x1f8420689b1098e)) (q (w 0x130c23f816b081e 0x31ac42480fd08d2 0x57c24d887d110a 0xc941b6804f001a) (w 0x11a423f84c302d6 0x31ac424815f01fa 0x3424d887d110a 0x3f62d182cc801b))) (q (q (w 0x18ba0afc65d0c5a 0x18a433442a98c06 0x96462f8bec881f 0x103c2d485af0afe) (w 0xbfc1ae8666881f 0x221443e832d0c52 0x15f4656447f879e 0x21f4294866b0cd2)) (q (w 0x180c31a450d910a 0x16bc2bf825917da 0x94c63345198b52 0x14ac07e85ad0cce) (w 0x169c166451d8a32 0x2fb4301866c8a43 0x14842d58b5904a6 0x57c442887d1292)))) (q (q (q (w 0x199c1ea82fe8a43 0xcac2d0850d06b2 0x133a29cc88510fa 0xb34267c25304b2) (w 0x15ae1d388408a9b 0x1324263840d13e5 0x15be2fe86668adb 0xc622bdc69b055d)) (q (w 0x16a2207c40f02be 0x7fc23f82ff06ba 0x103c1e7888510fa 0xbfc1a98c9483ff) (w 0x57c2d4851f0a52 0x21f420783cf03fe 0x1a0c4478879110a 0x1a14445867f1122))) (q (q (w 0x103e300862c83ff 0xe2429082ff0a72 0x221443e81ff0706 0x2244341888f10f2) (w 0x7fe342888b0cfe 0x16b412982a917d9 0x147428c815f0a56 0xe0c1c481ce82bf)) (q (w 0x22440ff815f0a33 0x19fc43c888f1116 0x221443e86830d0a 0x2ea443c41ff801a) (w 0x10340b5888d074e 0x1476006867b111e 0x14861ae82651929 0x2c8c28e84c706a6)))))) (q (q (q (q (q (w 0x223c43f888510fa 0x19f4445838d0cf6 0x14760ff8881001a 0x15ae0b8856b1005) (w 0x1324580844510fe 0x19f4445838d0a3a 0x2204006889110f2 0x31540b5458983fe)) (q (w 0x223c28e8589111a 0x224433e867b1116 0x14760ff8881001a 0x1aec4108a0d181d) (w 0x343378c0302ca 0x223426383a710f2 0x5ac4f983810fc2 0x21f42068b230822))) (q (q (w 0x7fc440887f110a 0x22322c4c3f90a3a 0x131c43f816b0e46 0x21e4340888b071a) (w 0x22040068589111e 0xe3426b89f303fe 0x162444786811116 0x2204006888510fa)) (q (w 0x22322c4c51d03fe 0x16244f5887f0ad6 0x21f4442851d088a 0x130c36481ff1102) (w 0x14740ff88810b12 0x1ee41fa456b90f2 0x1aec5238a0d084a 0x100c60180a90d72)))) (q (q (q (w 0x5943f0882101a6 0x15ac447887902ee 0x130c222847b1006 0x27ac43f800d0cde) (w 0x21f428e88850b12 0x223a2b5c1ff1102 0x222c4248681174e 0x1624006856b071a)) (q (w 0x220443e851d110a 0x14342a641ff83fe 0x15ae28f85008a3b 0x21c444684db05cd) (w 0x1034591816b067e 0x19fc33e88811116 0x2a7a173c88510fa 0x1474236847f099e))) (q (q (w 0x21f434288791116 0xcfe448863b110a 0x101c234816b1931 0xcfc440840d1646) (w 0x21f417388910c76 0xb9e0ff800d110a 0x18b219fc3811645 0x18ec28682ff07a2)) (q (w 0x19fc44588910706 0x252419f88810d0a 0x221443e82e70652 0x2cf2173c1ff001a) (w 0xe3401b82ff07a2 0x221443e84690c76 0x133e07a843c806f 0x2b1c2fe8af116d2))))) (q (q (q (q (w 0x85412c8bed167a 0xdc1968a9f0b52 0x131c652816502e2 0x222c234863b071a) (w 0x1a04440889110f2 0xb9c44786830cf6 0x224201bc1ff001a 0x21e4447888b02be)) (q (w 0xb9e34186850cfe 0xb9c44585191121 0x221443e86850cfe 0x19f41ab888a85cf) (w 0x11a423284671122 0x2204442887d0986 0x18ec650435785ce 0x1194445867d1122))) (q (q (w 0xe044248387071a 0x21f4173888106ae 0x11a458042e7910a 0x2204448888b06af) (w 0x223c341867b0d02 0x340ff803705ce 0x199431485a8806f 0x11fc28641ff8afa)) (q (w 0x223c44588910a9a 0x1a0c342867f10f2 0x19dc006849b1102 0x1a145e442e7806e) (w 0x199a23fc037001a 0x19fc5e4450d842a 0x14764488037001a 0x21e40af85390a99)))) (q (q (q (w 0x19dc23f888b0a3a 0x2f220afc2e7006e 0xdc0af888f0d06 0x764166400d801a) (w 0x57e1e8860e806f 0x33424242e78c5a 0x9e414940cd86fe 0x11740a7834e88ff)) (q (w 0xa5401180b8869f 0xb2c4f3451d8526 0x14e626a85d88597 0x4e22a6c3c90765) (w 0x77429f458980c2 0x173606d84228b43 0x1a5c31ac5090b3d 0x1b1e011818e8cbb))) (q (q (w 0x1962366c4d50ab9 0x145c2b446cf8592 0x38434946d18a2a 0x38c34840dd81ba) (w 0x11d417f46e381be 0x1bfe261847588f2 0xaf2391c61912d5 0xf242eb473381e2)) (q (w 0xe9c52543c987a2 0x2b3c11a47418362 0x2a453647498466 0x101c62b8b228e9b) (w 0x1d46033836c8e9f 0xfba3c7c3510685 0x22a3c9c4271492 0x36c556408b8c36)))))))) (q (q (q (q (q (q (q (w 0x34c24a81228f2f 0x1e9e0a787fe8f47 0x2c12237c63b08dd 0x1eb61648aad15b2) (w 0x2c123d7c1ab0449 0x166225ac37f096a 0x1d1c2e04599930e 0x1ebe50c87ae8e8f)) (q (w 0x14fa3dcc01d136d 0x1d5c2cd84f5043a 0x19cc338869712f2 0x1b7636e8224843b) (w 0x1eee58a81e71329 0x27e210ec21d0f39 0x19e2401ca330436 0x226c4d688218c92))) (q (q (w 0xf2c3ac483f8916 0x1d223acc443087e 0x6f4151848b1922 0x200e41f880310ae) (w 0x26b23c7c78f06d9 0x6f43a448039006 0x21060df8296907f 0x212e0c8818f0469)) (q (w 0x213e16f82e113f9 0x240a401c48f1005 0x18c3d2486583ce 0x1e96519848b10ae) (w 0x192432288651135 0x1574386855490cb 0xdac19187588e1b 0x123c3d2432386de)))) (q (q (q (w 0x67c13c82948eb3 0x22ca3d2c2970386 0x1d64519894102c2 0x6b455e48699006) (w 0xd74240486d835e 0x21ee334866710ef 0x1ef2441c4cd0b81 0x2a7448e4885847e)) (q (w 0x253656285c4919f 0x2af24b0ca190441 0xb3216ec2dd09be 0x1dc018497f84a6) (w 0x261e164881480ef 0x2b142a18aaf0b8d 0x7c14b498f8eaa 0x8428349958f4a))) (q (q (w 0x200c4fd4021803e 0x26c62fa862c9007 0x26da4dcc48b1485 0x6ac14c49e7816e) (w 0x8840d5829693f3 0xa4a4fdc6f30db2 0x242a4f3c29713ce 0x20341648a499486)) (q (w 0x28cc245843702ae 0x292e24789ad0eb2 0x122c0f38c911205 0x29b62478803135a) (w 0x4ec537c0b710ad 0x277c15780cf1582 0x200c24582230daa 0x123c5198a4b10d2))))) (q (q (q (q (w 0x29bc5194a7b94da 0x27ec1574a83891e 0x122c541813b019e 0x28cc52588691006) (w 0x29ec0278a6d091e 0x27ee0d58c9290d3 0x286434d82210556 0x279c58988569497)) (q (w 0x28cc079848f1196 0x21a64d688691476 0x24121dac3cb0769 0x241a434c869091e) (w 0xc2c5794a6d8bb6 0x10dc0ab880c94f7 0x28ec3ac8a330592 0x2c3c31d890b0c92))) (q (q (w 0xf4420a4a83935a 0x8243168633155f 0x2b3e4348ac18a3e 0x8dc56bc1ab0441) (w 0x16ac575c50315b3 0x1954310855f0a12 0x1bcc36c85e30806 0x1bb43ca86f112ba)) (q (w 0x2bcc567890895e7 0x241c43486730ce2 0x232c26d863b1216 0x2a0c15586410c8a) (w 0x200c43286491476 0x5743f689ad161e 0x24223acc7591466 0x17842f184f31656)))) (q (q (q (w 0x13342e385c307d2 0x25e43b987591202 0x19cc15586f30de2 0x200c43286491476) (w 0x190448386451206 0x26b4587863b1216 0x75416646f19506 0xa4c05b81c30eb3)) (q (w 0x29bc14a4803852a 0x10dc37882691466 0x21a628485ae8de3 0x2aaa378c48f0de1) (w 0x26fc21b49ad80c6 0x28ce0b28436937f 0x28ee4ed80b7164d 0x28ec09c806310a5))) (q (q (w 0x28ee24989db0916 0x131a541ca9f191d 0x1bc424584c5067e 0x2b3e1a98342953f) (w 0x276c3788a331475 0x19ce33988829477 0x1952441c32714cd 0x1b2c0d94af38ac2)) (q (w 0xc94533468b8d16 0xfc0208abc94cf 0x35c04b81048083 0x2af626685c281af) (w 0x157257fc5290b51 0x1efa589c55706aa 0x2c7645988250292 0x229441b80d11029)))))) (q (q (q (q (q (w 0x15d62ba8556964f 0x22fa598caf70d89 0x19aa599c7d3049a 0x143844b398c7a) (w 0x90c0024b479232 0x90c5a34b59848e 0x90c42e4b67848e 0x144224b69848e)) (q (w 0x192415f489f913e 0x6440c7822e857f 0x8ba5bfc1a9000a 0x27725c0c23117f2) (w 0x128c56d4b93874e 0x20c4002881e95b7 0x22dc00289e49743 0x2ea605a82989747))) (q (q (w 0x2ec61d385e309f5 0x141a5d9c30f0051 0x56c02e4bb589aa 0xf2e1e583b2977b) (w 0xeca57ecafd0c19 0x7c43a443b391aa 0x15e42ab4bc5846a 0x182e57e860a9793)) (q (w 0x2bf6225844d1035 0x2f2e40c84050fb1 0x20125e7c3990b5d 0x1025e8c89b089a) (w 0x1d0c26840418056 0x117447d46958d2a 0x24ba5eacafd1016 0x178c3e94bdb8bc6)))) (q (q (q (w 0x1c640454be58fae 0x2fc61ae85868e33 0x2fba5f9c1f50ab9 0xbd42434bef8bc2) (w 0x2f545524bf985e6 0x2cbe5fc8b2e954b 0x19a25fcc5611069 0x2fee3338bf197e2)) (q (w 0x2ff620281510199 0xe561ca839b05fd 0xe6e00e80230465 0x26da601c61512d5) (w 0x301e14b82930736 0xd644f9846d0901 0x1362607c3d508fa 0x15662ad85590c7e))) (q (q (w 0x18b4317832d17bd 0xbd45ef86329823 0x306e608860f07a2 0x30da60fc50b0b35) (w 0x30ae17a82ed0732 0x19aa620c3590901 0xf02607c667181e 0xdc45134c438b46)) (q (w 0x31462b88666989b 0x315e63282a91741 0x19b42d182cd1049 0x19dc64a4c678c52) (w 0x15f41a988290cce 0x319c4a483cf05fe 0x20a4294851f0c52 0x2092633cc571062))))) (q (q (q (q (w 0x31be2d78c6b84b2 0x16ac2be840f05fd 0xca4418882918d6 0x319c62b8ba118de) (w 0x1c7a207cc670782 0x147c4194c579432 0x301a633ca310c3a 0x1d1c2794c6b837e)) (q (w 0x158450a47478c32 0x79c29f4a158cfa 0x31d6225882a98df 0x207a63ec30f103d) (w 0x31f426a85070382 0x31f61a0836a903f 0xfe41ff86331075 0x320619389ba98ff))) (q (q (w 0x295c4858683127d 0x2cd659a88b294af 0xa4a641c9f31601 0x32264db8c85831e) (w 0x25ee266897b0ce9 0x2202175c3a705d5 0x100c3f147678ece 0x2dc3ef4c8f9152)) (q (w 0x32661d385cc992f 0x233a64ec32b0a69 0x1fb264fc8ff07fe 0x2422650c3ff0806) (w 0x329665087fb0802 0x9e2654c24705a5 0x8c22e8c2890ba2 0x32ae19585310b4e)))) (q (q (q (w 0xa4a657c38d0b5d 0x6f405c4cb18512 0x32d614a8cb38526 0x32de48184010fe9) (w 0x63a65cc2430599 0x5741674cbb85da 0x32fe1ff88c0997b 0x30f2660c2470599)) (q (w 0x5a43da87ff06fe 0x2e8261ec13d02e6 0x2a0a661c25904a6 0x18cc55b862d07a2) (w 0x22c1db85c69507 0x32ac1b64cc5874e 0x14ac55b4cab9106 0x2fae31b8bea998f))) (q (q (w 0x33261fc86331949 0x1e12665c84f031d 0x1482601c9651806 0x178414645219636) (w 0xab432b809504d2 0x1ac44ef8a1f020a 0x16434940958592 0x181c17f4ccd8e0e)) (q (w 0x136e17284da999f 0x1bc2381c2150e05 0x13a45ef41318262 0x33463238c3497bf) (w 0x2e1262fc63d18bd 0x128c4d64cd382e6 0x2c6e1708b1a935b 0x2f9a66ac63d0cf1))))))) (q (q (q (q (q (q (w 0x19f458a4be7892a 0x335e24f8c90962b 0x2d9266cc38915fd 0x19f45824b658cf6) (w 0x22e249808a960b 0x113a058c0b11779 0x18f4399444f8c72 0x1e1e24a8786977b)) (q (w 0x311a4d7c495135d 0x186c0d84c47892e 0x2fde09f8bf68363 0x3226bc32909ad) (w 0x19dc3be4cdb8de2 0x6360c682dc8efb 0x2ffa16eca8b0f51 0x124c29d47a98c8a))) (q (q (w 0x4631c80108a77 0xce2545c4e517a5 0x19f43d642d985b2 0x1eb63238c328673) (w 0x331a5e9ca9d1821 0x1a046014bff833a 0x2d2e33d8b4a9807 0x2f725ebc49b17ad)) (q (w 0xbcc4384bdd8cfa 0x16d633785b490e3 0x15a2606c4971819 0x124c3c9456989c6) (w 0x33634280cc8f27 0xd3a368c4e10da1 0x1254152434f8cfe 0xc8e24f8322854b)))) (q (q (q (w 0x12d2436c18710d9 0x138453844b58d0a 0x1d3624b874c94e3 0x2ff2186c6830619) (w 0x125c57a4bfd8d06 0x30463428c3c95eb 0x2172046c48d0119 0x18f415e485d8352)) (q (w 0x30f630d8c469867 0x1c4a0d8c4930361 0x127c43847138d02 0x16d616485b490e3) (w 0x272a606c6171819 0x124c3a049cb8cfe 0x106e24f841a8e83 0xbaa4bdc61912f5))) (q (q (w 0x57460842eb8926 0x1eee33e87ba9823 0x2bea623caef1955 0x186c4b54afb8926) (w 0x331e10885869957 0x1762217c42f0685 0x2e4a2ecc8d50c22 0x13d2308c44d01b6)) (q (w 0x3e409d48d5899a 0xc8e1a0832299bb 0x16aa66fc9d5095d 0xa5a670c4e909d6) (w 0x19042a64ce3803a 0x29144164ce58bba 0x33a60df8bd299cf 0xa5a675c1a9031d))))) (q (q (q (q (w 0x309429a4ced99d2 0x5e43da4c258a06 0x1ba414f4cef905a 0x11343e24cf18d56) (w 0x33d62f2870699e7 0xb3a67bc51f0c59 0x18c53d4cf982ca 0x33f60b082ce99f7)) (q (w 0x63a67fc303157d 0x213c4f38d01837a 0x341605b884a9a07 0x2e2564c0651591) (w 0x26dc1494d0794c2 0x18b414482949a13 0x34361648b649a17 0x162a687c2750525))) (q (q (w 0x212a2c5c5571626 0x90c12381a916b2 0x2c4e5ac87049097 0x2d6648e80050e79) (w 0x23aa688c5610199 0x230a689c9070116 0x112c461444f889e 0xe441c6817a9a2b)) (q (w 0x34662168b009a2f 0x2a6a68dc0c50171 0xb3268ec1a303f2 0x17ec6204d1f9986) (w 0x190c15c45fb8b5a 0x34862bf866a9883 0x17662ec81b90ed1 0x348e2bf860b18f1)))) (q (q (q (w 0x14ea692c3711629 0x9405c453b88a6 0x34a61be85689a4f 0x34ae63d81d51871) (w 0x247448c85e31241 0x274c2f18b469a5b 0x34be69680050e7a 0x652024c0490431)) (q (w 0x217210cc4e7000a 0x178c49a4d3184e6 0xb7c1b34d339272 0x126c2608c95992a) (w 0xb8417787ac9a6b 0x9c1b647ad85ca 0x34e666b882a9a6f 0x1d8e58287631629))) (q (q (w 0x34ee12882571a61 0xa5a620c2771881 0x8c14a4d3d804a 0xa5269fc2771872) (w 0x8c0db8d419a62 0x1dae3b58b149a87 0x182c6a2c63d0ccd 0x3526201808a9a8f)) (q (w 0x2fc631e8bf11a89 0x18f46a380350c19 0x18045ca403597e2 0x11f423680f6972b) (w 0x15762ae858697e3 0x18ca2c3c01f19c5 0xda2194c32b0652 0xedc2e2432b8616)))))) (q (q (q (q (q (w 0x338e20880b8876f 0x352e13b82730c1d 0x351a6a6c0370c65 0x155a6a7c035042a) (w 0x1ed26a8c58b042a 0x6fc1494d53847e 0xa5c0dc8d309aab 0x2e5c5b24d57852a)) (q (w 0x2fbc32b4b658cf6 0x142c27a4b978846 0xb9c3194bef950a 0x2d926adc52b1ab3) (w 0xb9c59f4b658c26 0x87432a42e78a4e 0x158433e85e30a16 0x1fc400287de843b))) (q (q (w 0x244c002873e8fbf 0x357600281909227 0x19dc31685a706cd 0xb840d48c430cce) (w 0x66c23f4d5f85be 0x26bc068880a9ac3 0x359634c8d638246 0x2fac5d68ca71ac1)) (q (w 0x14a458d85a70cee 0x357c30f88cf0c5a 0x199c3178ad104a6 0x29046a282cd0cda) (w 0x357c2d1862c9abf 0x18e456f4d5f859a 0x358631e82b895bf 0x1412981a91909)))) (q (q (q (w 0x357c276860310ba 0x357e166825315a2 0x2f8a6b3ca191365 0x146424d698a12) (w 0x187c4678d6b90ba 0x3444094d6d8352 0x1260fe80489adf 0x1f8c34184051699)) (q (w 0x214a0fec6f11136 0x35c639c8857089a 0x1ec26b9c00510ad 0x44a6bac14f029a) (w 0x1a0c4b94d778096 0x36c07287fe9af3 0x35f606988049af7 0x35fe3f180a91045))) (q (q (w 0x36060a281470f8d 0x360e11189a1135d 0x88a6b9c8ff1ae5 0x143824a37946e) (w 0x12545e04d85921e 0x2f06006887f059e 0x28c13683ad0125 0x7944368093812e)) (q (w 0x360c6b286b903be 0x204c24a80570f46 0x5c43fa88351af6 0xb3c09e817702ca) (w 0x24bc49187cf04f6 0x3596489891111ae 0xdac2af83310a81 0x26cc027838d0b52))))) (q (q (q (q (w 0xac437986d90eae 0x19dc6b281e71af6 0x97411b86370c72 0x9641278bc104a6) (w 0x6226b2c63b059a 0x88c1d681af035a 0x2b1436c85c7044a 0x15c3d186b90d7a)) (q (w 0x201430984cd04f6 0x1ef4450889f1046 0x229c44e88951152 0x5940b88d651146) (w 0x25f413482cf027a 0x8dc31b86391abe 0x93c5e0825304ba 0x18f431d82cd04b2))) (q (q (w 0x15c34c87a2835b 0x5940b88823100a 0x6be3de82cf027a 0x288415889af13e9) (w 0x89436a86db13be 0x79c0d8892e8d33 0x1b5c4ef8a0d0562 0x15c41a49f58daa)) (q (w 0x8846b2c1e70f9e 0x13ac64183f913ea 0x1a641c685a90612 0xc0409e81711af6) (w 0x6ac0d7850105be 0x18dc31c84db0a06 0x97431d824f1782 0xb3c31e82cd046e)))) (q (q (q (w 0x9a46838294835f 0x140c0e08cf9035e 0x18dc31c84db035a 0x5c44ed8d62835b) (w 0x1b6c51082cf027a 0x33e441580571366 0x6b447988990f8a 0x18e431d863d1782)) (q (w 0xb34127825d046e 0x6be02b8d82835b 0x9a414a80a11a91 0x1b5c4ef8a0d0562) (w 0x332466246998daa 0x9a448080a1099a 0x6ac1498503052e 0x1fb406d86990442))) (q (q (w 0x20b41d7815d101a 0x79c167813d035e 0x24243e388810c26 0x241c475889b1206) (w 0x18f46af81ad0de2 0x18dc31c84db0c76 0xb34127825d046e 0xa5c05b8688835b)) (q (w 0x13c0d583310a06 0x1c9c4d98221084a 0x1bc437986f50db2 0x19bc1fa469983ce) (w 0x1b6c50689d5095e 0x332411083010dae 0x2cc0d58501027a 0xa4c4be82cf0142))))))))) (q (q (q (q (q (q (q (q (w 0x1a641588269052a 0x1a660f384a50de2 0x9a450c8ad70525 0x1a0c3098b9b0d8a) (w 0x1a642268819102e 0x1a660f384a50de2 0x5740508d490fb1 0x26cc02782cf0276)) (q (w 0x27b43628a0d1432 0x206440b86830c26 0x1bc434c80cf01b6 0x25843624699894a) (w 0x1fd42028b928de7 0x113406d82cf02ba 0x24c4409814f0d06 0x357c34c892f0f9e))) (q (q (w 0x18dc31c84db0cee 0x3412e8259046e 0x93c0d684a50de2 0x7f234cc3af059a) (w 0x184c0a782cf02ba 0x22a43de8bd1100a 0x18dc6af8699114e 0x18f40d684a504ba)) (q (w 0x21b20a7c3af059a 0xb141608b9b01aa 0x25f44788a4b04d2 0x88402981ab0a06) (w 0x1a0c3628a191366 0x23e440581e70c26 0x226446288ed0f8a 0xebc0a788f311ee)))) (q (q (q (w 0x18e426d863b1abe 0x97412c82370c6e 0x6b425286f1001a 0x53e166824f0c7a) (w 0x1a0c02b8d670d89 0x1f1447c882b0c26 0x1bc447988f71132 0x2442e341fd894a)) (q (w 0x82c134886d1736 0x13346378a4b0526 0x330c281827b1066 0x14c0d58827105e) (w 0x79c4d9822100ae 0x1d544f68773046e 0x2463628a19171a 0x20d402b8149135d))) (q (q (w 0x1bc44ce8a210122 0x27ec1584091894a 0x1ed40f380e50442 0x277c50c80910f9e) (w 0x97411b8b8d0d8a 0x1a0c30984a50de2 0x79c0a481ae8123 0x24bc3e988390417)) (q (w 0x1f54105883a8d33 0x136c34c80911262 0x2282048c25d046e 0x7840d5886d0a06) (w 0x88c11280e301be 0x1b145108a190246 0x9ec02b81491846 0x227c41186830c26))))) (q (q (q (q (w 0x227444a88a90f7a 0x7f404888a3114e 0x1294378800d029e 0x974129824f035a) (w 0x136c166823704b2 0x18e431e863b0c6e 0x19f433a40919abe 0x6b60f98bc8829f)) (q (w 0x7f659a860314bd 0x82e14986c70529 0x271234cc8cb0512 0x1e02304c60915aa) (w 0xa0413885ef0dce 0x1b1e2f08c4484e3 0x18aa373c657095e 0x22f23c0c4ed09d2))) (q (q (w 0x158463749db9286 0xb8c17882dc93eb 0xf4420b42dd85ca 0x2b5e12882d093f7) (w 0x48a5e0c49f18f9 0x6ba5e4c0e500ae 0x11543804c7d83ce 0x116422a87069907)) (q (w 0x320e22c8c829acf 0x7046c1c0b5052d 0x178c2f686949b0f 0x2cde59b82fe8d2b) (w 0x48228dc3790a35 0x17c5554d898142 0x36363ab853e9b17 0x2d7a6c7c44b0961)))) (q (q (q (w 0x10443174d918682 0x15846c6814e9b27 0x15ee2bd86c49b1b 0x36562b9833d0ab5) (w 0x365e24d838f0991 0x2e5a1d9c3b30bbd 0x21c22efca1f148e 0xdfc3b14b978702)) (q (w 0x36661c68b5c8ec7 0x363e33e837f1b1d 0x214007831d1575 0x195c1a68033078e) (w 0x48c09084af0962 0x27543ca8107020a 0x1bd437686b31442 0xb24068845d055a))) (q (q (w 0x275a019c67f0922 0x19fc24880e50896 0x19ac614847c810b 0x30a4236434d8afe) (w 0x1ace22685cc878f 0x18ca1dec3bd0be5 0x15f42f9c52b189e 0x366e2948bce8ddb)) (q (w 0x131426384090729 0x18dc2fa8668872b 0x198e331862a9b3b 0x289a6cfc5271361) (w 0x18fc3664da1889a 0x31bc3ae86548d9b 0x368e2b0859a8ebb 0x365c54f84671645)))))) (q (q (q (q (q (w 0x11ac54f4d9782f2 0x126c4e64da582e2 0x2cc60f38b30939b 0x2c8a6d3c23f1629) (w 0x11e626384c908f2 0x171a264c60115a9 0x2d8a1dec5c3077a 0x13d427b84d3002e)) (q (w 0x16c02c869089a7 0x81c0ef822096c7 0x36ae2b885ac9b53 0xe760b1839d098d) (w 0x177a4d0c9a10445 0x394504844b01ca 0x36be6b486549b5b 0x156e10682150ab5))) (q (q (w 0x16b42d785811895 0x312e0f382aa8b03 0x306a040c0470101 0xf2a6d8cbd30512) (w 0x9d42fe85db0852 0x10a626685c68797 0x321a2edcc29181d 0x303e36489b1065a)) (q (w 0x180c298832d0c5d 0x104c3194c298782 0x1d542a14c878a4a 0x36ce30e84cd171a) (w 0x11fa6dac0571365 0x2a9c4fa4db7836a 0x4940d5869e9b73 0xe526dec2271b77)))) (q (q (q (w 0x1bbc157439582ea 0x2f22377c1e71366 0x36fe33f844b1682 0x25f22d5ca830b55) (w 0x206a541c51f049e 0x24ea6e0c8170bc6 0x17126e1c6170c36 0x6f46034dc5874e)) (q (w 0x83415e4dc7800e 0x372e3d5882a9b93 0x185c24f87ab1161 0x4f465f88c31182) (w 0x37360328234997f 0x19dc15e820f0221 0x1a3435780ea9b9f 0xa54159823081d7))) (q (q (w 0x48409180a1009e 0x84415e4231819e 0x374e24f88ea9ba3 0x22ca2efc5df120d) (w 0x287c3734dd5997e 0x1b9e4a9872f0d72 0x15c6ebc49f0f89 0x12cc1bd8d669bb3)) (q (w 0xfb45d24d67895e 0x30ea1f6c9dd095e 0xf9e1f683df07ce 0x34c21f6c37f1271) (w 0x21040da8db1048a 0x28400682970462 0x2a74091812100ae 0x1c22118c277019e))))) (q (q (q (q (w 0x187430d89271b0e 0x75c6e78d30974b 0x18b406280c7052e 0x12063ca9d0c5e) (w 0x16aa61dcb9d1b9e 0xfe41a74dcf8a56 0x18b43198ddb8bc2 0x1ffc250880a9bbb)) (q (w 0xf0a6efcafd08ba 0xfe4392862f0ee6 0x37861d389dd0846 0x37821e1c3c30c5d) (w 0x8c26f0c61b01a6 0x279232dc0cf0cb6 0x31c6a5809b1876 0x9cc45f83a70cb6))) (q (q (w 0x31e45b813d04ee 0x196e14a80b513c9 0x196c461844b018d 0x30ee24f88b0818f) (w 0x37540bf8825018e 0x30ea063c4a30f7e 0x9a413b88bf1bc2 0x11740ad8825027a)) (q (w 0x196c4618167100e 0x31e6ea8b35018e 0x1b120adc6c70b89 0x375613b89070c36) (w 0x1e1a063c0c71165 0x140a1efc3df148e 0x373a6f1ccf70b9e 0x14ac6984dcf84b2)))) (q (q (q (w 0x379e3198de592fe 0x12bc1bf83f911ea 0x23dc30d89710962 0x37a613b8a9d0f8a) (w 0x37ae40a8de11269 0x37b63d98de10fa5 0x363c1fc8de71bd5 0x9a433f8a9d095e)) (q (w 0x8dc2cf4de784ee 0x37946f5837f059a 0x19fc54e86330a12 0x1cd434b827704d2) (w 0x37241664deb9bce 0x18b40eb8d311b93 0x37ac062815f052e 0x379c39d898d0462))) (q (q (w 0x9dc1398de91bda 0x5a433b813d04d2 0x8c633f8a9d02e6 0x5740b486770405) (w 0x37945f185c49bcf 0x1a1439289390ee6 0xe9c0698de10846 0x24f440d88fb0c36)) (q (w 0x379c13482770462 0x2a740b4813d154a 0x2f8e33b8dc88463 0x8c6063849f0461) (w 0x48400780511571 0x1e1c394898d0246 0x23e438380d3074e 0x246c43788191276))))))) (q (q (q (q (q (q (w 0xdec1ff83fb11c6 0x3e25884af06ea 0x32e4549884b16fd 0xdd60278057001a) (w 0xa5c5f187591a61 0x49409180a1019e 0x3c39d898d06ea 0x2e4a549c27704e6)) (q (w 0x1f4c1ff8ab981a6 0x2dfe3ea87b30f8a 0x246439083a70f0d 0x2a4c39788ef101e) (w 0x295c5528b7f001e 0x23ea007c49f04ee 0x24f440d8aa51572 0x3c49f83ff093e))) (q (q (w 0x267a007ca5704ee 0x34c09086b907be 0xf7e1ff881911f2 0x1cec4c6895b0241) (w 0x28433b83df095e 0x3c52b8aa5052a 0x256e0698b4287bf 0x206c49f88fb07fe)) (q (w 0x28424f8aa507be 0x8c452b800f052a 0x31c0b98169027a 0xf7e1bf8a268463) (w 0x20e4661861b106e 0x20f433f827704e6 0xae405a81909527 0x1ed41668a93052a)))) (q (q (q (w 0x8c441e8ddf1052 0x5cc0b48677027a 0x24da118c0c702ba 0x12c4257837f07fe) (w 0x2d0e28f8de29573 0x374c3d1898d1ba9 0x2e4e13988ff06ea 0x24144bf8dcf1a61)) (q (w 0x232c47f8b930cfa 0x253435c4b939216 0x253630d87a3074e 0x2e4c48485e31ba6) (w 0x9cc13488ff06ea 0x20b413b89071216 0xa5405a885686eb 0x8c440687c706ea))) (q (q (w 0x31c0b4817302ba 0x127c47c40c7827a 0xdd625783ff0463 0x2e4e33b81090575) (w 0x2d326e4c3d51a95 0x4f431783f9174a 0x372413b8b35088a 0x196e32d8cbf018e)) (q (w 0x120e0b4849f0905 0x196e45980c70cb6 0x196a65fc67d1209 0x1f92063c0c70906) (w 0xcb420a44838802 0x196e317862d079e 0x23c26e4c44b0e31 0x16ba6efc8f519ee))))) (q (q (q (q (w 0x96e1c8852b04b6 0x120a2bac1f30ae9 0x1eac3f54483818e 0x2a46e44de38ffa) (w 0x2cd46e588b1117e 0x230c251849f04ee 0x31c09e849f1bc6 0xf446a544838906)) (q (w 0x378e28f8cf70c66 0x28fa6f2c0b9052d 0x8ca241c48304ee 0x22fa124c249036a) (w 0x35726e4c8b11b92 0x37143e94d5d8352 0x13ac6a24de7958a 0x21dc5f54de989da))) (q (q (w 0xf8421148779b3a 0xb845b84deb8e4e 0x283c0454ac39586 0x1a46268368941f) (w 0x111400382df05c2 0x15fc66c866b08fa 0x167a5b8c4a30cee 0x1efc45e837f1312)) (q (w 0x2a7409e8b7113b6 0x1efa626c6330a12 0xa5c0508a9700ae 0x4f46268d3103ae) (w 0x18cc0b38a9d001a 0x17145628b8c989b 0x20e46f7c3a71bdb 0x17846268df19056)))) (q (q (q (w 0x9a413b83f90c5e 0x31c459849f0946 0x379a6f9c277174a 0x379e4b98b8d06fe) (w 0x1efc6fac0570449 0x344ed86c51432 0x2dc654e813d16e2 0x379c50c8df50fa1)) (q (w 0x37d600689db0d8a 0x37d42d7837112e5 0x75c0ea862d0bc2 0x6ac61d8b711a62) (w 0x4f462680c5052e 0x9dc1348167153a 0x2e9613b8ba496e3 0x2e946f98b711165))) (q (q (w 0x17846f84b71818e 0x379c41b4c4d8c5e 0x19ac334857d0bc2 0x31342098c4f08fa) (w 0x2dc441688291056 0x9a413b8df3174a 0x128c24f813d0cee 0x2dc60b380c7153a)) (q (w 0x18cc10881d70351 0x31462f866b0322 0xa4c3c48b930572 0x31c33b8b71052a) (w 0x2e962bf85ac96e3 0x11346f04c5f84aa 0x9dc1348807117e 0x37bc4834de19876)))))) (q (q (q (q (q (w 0x18bc2f08de111d6 0x9dc134849f07f2 0x2b146e288169bc3 0x379e5a68b8d089a) (w 0x9dc134862f0bc2 0x19a42c184809bdf 0x19dc6f385e11a8a 0x35c45a64de7893e)) (q (w 0xa5c54e849f1a86 0x37bc062840b1bce 0x9dc13480c7027a 0x379e2f08dec9ae3) (w 0x9dc48382690c5e 0x160c6f38d449bdb 0xa5c6a188568b07 0x2846f68c4f0b06))) (q (q (w 0xe9c6ea898d0242 0x35c446589071512 0x127c09e8de11876 0x9a45b88a9d018e) (w 0x34c1f3458384ee 0x241c40b88f7089a 0x127c09e85830c36 0x2d322c1c27716e2)) (q (w 0x113430d8c4d07f2 0x20b441587ff1072 0x4f413482770b06 0x80c5b884a3093e) (w 0x128c24f867716e2 0x11f460b82fe8b07 0x18bc31986010a52 0x2b540ff4b718cee)))) (q (q (q (w 0x104c2058c4f08fa 0x1a1445e88af16e2 0x37a445981ff8cee 0x317c6984b71818e) (w 0x22dc45e839104b6 0x2dc40bf88b30d0a 0x215a5b8c0c70946 0x31366f481ff0f12)) (q (w 0xe841d389c9117d 0x263400949c98cee 0x34c4e484230e52 0x22cc4128807089a) (w 0x160c4588b71189a 0x128c24f813d018e 0xd1c02d8ccc8027 0x10943d183ad0772))) (q (q (w 0x291c18e898d0846 0x2e3451386c5169a 0x107a1dcc0d3089a 0xe9c4f68b4d0ee6) (w 0x22c446088bf07fe 0x107e09e8dc30cee 0x235c431844d0119 0xee22c1c92f1026)) (q (w 0x204c48888d710c6 0x9dc20f4863925e 0x4c52f80c704d2 0xffc066441f893e) (w 0x276c46087bf117a 0x8442af81f90ae2 0x59c5c982b90cd6 0xd6a46bc13d0cee))))) (q (q (q (q (w 0xf9c5a6899d1bd6 0x256e226895a9393 0xd6c38e841d07e5 0x256a20ec99d169a) (w 0x230440383ff134a 0x107c61d88d7104a 0x4c52f84a3027a 0xee2009c8b3018e)) (q (w 0x19dc61a441f8c26 0x2dc633b8dd091af 0x25860d589610e75 0x83430085db0b01) (w 0x19dc5b882bd18f2 0x176e33b8d208b03 0x2dc4220854b03f1 0x19a415d866b0f16))) (q (q (w 0x19dc5de847101e2 0xbf42408a0a8883 0x23d23c5c67705f6 0x1f125c9c9390896) (w 0x20f261ac7d70896 0x34c47a4c3b98ea 0x23b42314c4d902a 0x16b41cb848088c7)) (q (w 0x31e42bf82550c02 0x19aa1cbc6770bb6 0x1c1a1e3c677078e 0xa5a22bc45b08ae) (w 0x26343d1445b8f5e 0x1ebe07289c88bb7 0x20ec41e83ff1b95 0x116a62fc4a3093e)))) (q (q (q (w 0x116e54b86c50142 0x31d63e28c350f5d 0x2db2666c61b08b5 0x1b9e3738269134a) (w 0x97a690c61b102d 0x287c2dd4d7183b2 0x6e423f4dd18e42 0x139427086209bab)) (q (w 0x314653863289c3 0x139614a82930f12 0x135436683630a0d 0x28fc0ee81ab1172) (w 0x116c11182250c3a 0x1b6402b89b31176 0x127c4588bc90d7a 0x314c45c4363827a))) (q (q (w 0x1b146ca861d189e 0xac40ee81e71176 0xd8c4ed84e504d2 0x2f2435c898d13be) (w 0x22dc09e86770f7e 0x127c45880e5115e 0x1b3622687ae86c7 0xd8c6cac167100e)) (q (w 0x3409e849f1162 0xd8e00988931166 0x1efc6f0c99f1791 0x127c4588d95027a) (w 0x185c449800d027a 0x22cc00983631182 0x3656251882486c7 0x7fc0bf436386c6)))))))) (q (q (q (q (q (q (q (w 0x297c59a88b3116e 0x9d426c417f822a 0x99412a8ba3008a 0x7fe33b85711b56) (w 0x17d42eb8cf70ed1 0x1acc1d083a7117e 0x79c15886f50e4e 0xe4440381ff1176)) (q (w 0x3940bf816704b6 0x3433b849f1162 0x9a459a80131126 0x22cc34288bd09ca) (w 0x4e6ca836314be 0x9dc69f81950765 0x37c55d417f8cee 0x272418e834707f6))) (q (q (w 0x30d42ff87ab16a2 0x1edc3e087c50fae 0x10ec4e440df8f92 0x1dcc1d386770242) (w 0x7fe362898d13da 0xaec045826902b5 0x37c0ff80cf023a 0xe9c33b805b00b2)) (q (w 0x27b43b98a0d0f8a 0x56e0dc8c3881bf 0x7fe17282df0a01 0x21da040c2550101) (w 0xfca12ac6c90816 0x1c1c55f8693015a 0x19a42f08621063e 0x28342228449088e)))) (q (q (q (w 0x27b45a6897312ba 0x48c071831d8cee 0x1b1454b898d015e 0xd8e1a38424863f) (w 0xe4412d808110b9 0x205c06989c88103 0x7045d9443b91ee 0x139601780b500be)) (q (w 0x318a2ffcd3112f9 0x11c08748778cee 0x23cc1ff85829577 0x1be420f45839262) (w 0x214c38482d5030a 0x107e0bf87390e7a 0xaf4023820d00f5 0xbc5ce8587000a))) (q (q (w 0x42a03dc8770cee 0x1be633b82bd041e 0x205a55fc0050011 0xa2442e4bb388ba) (w 0x365611b85ac98c7 0x313c6f3cc5505fd 0x16b46b885a89bd7 0x14b442e897c9ae3)) (q (w 0x18bc6568a9d190e 0x2a7462782a90c66 0x32b60eb847e990f 0x24fc6f6c44b0f5d) (w 0x2b4c4984def91f2 0x150619b854095a7 0x18744808d8710ad 0x1b8c056835a9be7))))) (q (q (q (q (w 0x642371c05b16c6 0x37d633b82b90f12 0x37de0cf827312f9 0xe9c2e28aed0845) (w 0x30140934aed8cee 0x37e64ce8a21129e 0x20aa6fdcd4b0c5d 0x3a26fec49f0946)) (q (w 0x3512074c68d0d5e 0x1a3633b8d470512 0x186c6fa82771071 0x6ac37946af9052) (w 0x37fe30d88a69a8b 0x37ac31783d90195 0x1d8431a43d9989e 0x380600287388c6b))) (q (q (w 0x380e30e861b124d 0x186c4198d9f1071 0x367e5188ba10c3a 0x32e205809b0195) (w 0x1cb22b9c57304c9 0x112c4794e05800a 0x15342eb4e079266 0xb94170870c9c13)) (q (w 0x19dc6248dea9c17 0x383633b81ac9bd7 0xbfc561c5771585 0xd242f08b989c1f) (w 0xfec01d82d90c5e 0x2d4421183f907fa 0x1c9c38e83a70116 0x2e8a01dc44b133a)))) (q (q (q (w 0x36ac1548c65041a 0x15546248361189e 0x22bc45b867715be 0x17e431643618ae2) (w 0x38467068ba287f7 0x18b44be852b17a5 0x26940454e138526 0x9a470988c107fe)) (q (w 0xe9c63085c70bc2 0x27b43b98a0d099a 0x2efa4d2c8b90c3a 0x9a413b889303ce) (w 0x269445f83b3177f 0x128c45888250c3a 0x19dc45d8769093e 0xece43c88b91166))) (q (q (w 0xb645bb83031879 0x108c21384470892 0x1ec4f242d9874e 0x3944038893116e) (w 0x1efc16c80cf01a6 0x22d402c805700b6 0x27b45068537108e 0x1ee30e8b8d148e)) (q (w 0x39421383310e19 0xb661d386770546 0x321c17982f91585 0x37ac6d849a59c1a) (w 0x201c14a82970196 0x230c01d87870142 0x14dc45788b7134a 0x291c16c8893074e)))))) (q (q (q (q (q (w 0x22fc26c861d171a 0x127c45884a3104a 0x33c201dc8b51172 0x179c1008627039a) (w 0x1714112822709e2 0xa5c13481ab0b8e 0x6c404580a1052a 0x1ec01d88c107fe)) (q (w 0x1e1436c8a0d0ee6 0xe9c4b5867513da 0x211c45a80bb117e 0x209424f88b110f2) (w 0xee45c861d0946 0x1b24627857717d5 0xd242f78b9880f7 0xe8c5b18b770efe))) (q (q (w 0x2dcc21182c30752 0x1ec461844b1b5a 0x211c45b867701ca 0x16cc29b88af115a) (w 0x277c30f805b00b2 0x22e430e8b8d148e 0x22c40bf889310f2 0x2f9c1a384aa8197)) (q (w 0x33fc1fa41cd8892 0xa0a100c61d07e6 0x111c3bf87070a22 0x1eac5a686e30d26) (w 0x164100811b015a 0x25ac3c283ff00b6 0x46e30e89ed141a 0x2d34255811906c5)))) (q (q (q (w 0x1cbc523811b0892 0xffc30e896b171a 0x46e0bf88928233 0x22d406581191181) (w 0x22c443c88ad108e 0x2dda065c5b31172 0x2e6c1f081e5039a 0x112c5b982690846)) (q (w 0x2bc05688c3052a 0x394093807b0142 0x14dc4578847116e 0x2e34523896b0e5e) (w 0x22e430e899d1442 0x1ee458811b10f2 0x1b7c28585130481 0x36a40f2869109a6))) (q (q (w 0x9a40d58b9b044a 0x1b646fc8295052e 0x49c050867512f2 0x2bc056899d1442) (w 0x3944d781270292 0x209429b88ad108e 0x22cc30e899d1442 0x21e403d88c10236)) (q (w 0x32c2d988b91162 0x127c25188250076 0xee00988b30766 0x35c203dc143100d) (w 0x67412d86ed15aa 0x32e709897d0c02 0x34c208cc1e70e29 0x1efc12d8081072e))))) (q (q (q (q (w 0x127c45b804f00ae 0x492040c4a3104a 0x1de44c68cc50952 0x46e33783a70b8e) (w 0x15f41c18d950449 0x28414b83d90356 0x224c6fb80810236 0x1de450c869b0232)) (q (w 0x22e426683a70b8e 0x22c4009866f10f2 0x9a42518825093e 0x22cc34288bd0196) (w 0x22bc01d8b3514be 0x17d47044013916e 0x1da400988bf0d92 0x297c24f86771176))) (q (q (w 0x1362009c03b166a 0x4c1b0857117d6 0x2cd452f8685117a 0x201a009c8b30076) (w 0x361c4f2403b889a 0x15f413240138026 0x313c56a85728103 0x32e28f86330816)) (q (w 0x38e0718335084d 0x217208dc20d1ab9 0x5fe6f4803504b2 0x1ca20e6c0d10245) (w 0x357c49842018bb6 0x1f3a120c933125a 0xa0e45188351792 0xb0e0a181490f65)))) (q (q (q (w 0x23e216ccd53106d 0x24c449f88190f2e 0x34455643479152 0x24fc40c883b06c3) (w 0x19fc49c43639152 0x79c49643978d0a 0x26bc41e43a3914a 0x6a46b543b39156)) (q (w 0x17f41e5866887b3 0x102e33b8dc30797 0x102e2058a7307b1 0x111e39d81e715ed) (w 0x11260cf81a304c1 0x1ed2254c1731799 0xa5a269c2c30f4e 0x221445244f183aa))) (q (q (w 0x1b6460089b28a23 0x5cc16745138d7a 0x15de16780128ae7 0x289a2edc14316d9) (w 0xa0c47945ef8c36 0x1ffc6bd83388507 0x128c6fe88351046 0x31ba36fc4a3107a)) (q (w 0xcf457146e3899a 0x8542ad866b0cce 0xb3c166817304c2 0x1ffa376c49f0cee) (w 0x1c562518dfd089a 0x1c543bfc3ff1699 0x134c6af8a311076 0x1e9e2518b610952))))))) (q (q (q (w 0x15c3d986cd0f79 0x3411b845b1bb2 0x102c25184a909a6 0x357c5b082cd04a6) (w 0x107a366c0130f4e 0x1e9c3668d41016a 0x12a4269800d1abe 0x1e2c16682530946)) (q (w 0x1b36009849f16c2 0xe9c0d58d0f1275 0x291c36c8423044a 0x15c09186b90d7a) (w 0x23e43ea80d3089a 0x1b343418a591032 0x134c0068d5f046e 0x94c1ec84a30952))) (w 0x4c5b0878b059a 0x6cd893e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(2,1026919682631073927),(4,9664774160),(6,11677712430),(7,23021416385296395665489051522139692359040993853471),(8,76473450479740094625972418),(9,8265145753303577206878),(13,8486475161390424465556),(16,127008760782983),(25,20771215915279992755492794126762762269),(26,626472622208523650349191823532),(27,15637946537),(28,15571148935),(29,864776896872423515),(30,2596428235151942711924780267995153),(32,136123913954124955811270482328714163101705),(34,75566571647587284057178284),(36,4787228084062259559890915496788112),(46,8191075032088662122631),(59,7711639835105849180297),(61,864776896871931935),(64,9335174030110903369933),(66,309514329630138465305336471574),(69,1540294300586934294),(70,174243681666147888533857810186313987801120),(72,1139548710609158337),(73,8458049558437021455910275148619795),(74,8458212977707206202495681706565658),(88,999886538719502471),(99,76170591781472191932211294),(101,75264524660127115456823449),(102,279807093454717274161278091281),(107,703177750965524787600633831443),(110,123615100291544634567647238),(111,1526532447028414320430030724752309965354472676118845587471),(113,104576031423285595711201291),(115,5111781311226121239412233716981960),(116,1338782645162543749576811622776838),(117,1825580289944514897476308764278790),(126,132507057856705),(139,136905574113449),(140,94904624852840169098043423),(141,1026919682966642856),(143,103668857163972541377855502),(152,107213055254623),(167,1909594969401598046),(173,133606166454441),(175,1135041812513890484),(181,1094498417932353582),(191,42041866003513378390705030607846908076),(194,1097763),(196,2170465435547780508135207559380998),(198,29922832695026112912244742),(199,13020487814),(200,13020520582),(201,138005152481459),(202,1859718),(203,14905419600110310195234),(204,13020536966),(205,13020602502),(212,107214464712872),(214,9335178530411660140717),(215,225322920576877649162462814225),(216,1540294300586934342),(217,1324114368224616454),(221,111225898316026437949849648),(225,1035923583082487942),(230,86441664356061815668711438),(231,76473745596113478644990146),(233,130870057148278909912268808),(246,190773858320478),(251,102266259734699),(252,128654538801323),(253,128655344107691),(254,1103505066894467201),(255,15571148995),(256,12802450232314786193422),(257,9224353924389826445468),(260,136904701657289),(261,1589426),(268,124806650757288),(270,20771641890461717504352015853178814511),(280,136354408104026),(286,13577348635934796931113),(288,8633945489401927565418),(292,96218610016398),(298,76473745663671872041222297),(301,136905372278929),(305,1080969475564880016),(306,1121528814205984976),(311,1378133375302656018),(312,4427745561524495081490),(316,133053390684339),(321,47524647472956074956047890093449797664),(322,10551960966121102974990),(325,9335151512112900833489),(338,34759975017676365386424334),(339,9298244509318241714379),(340,139104932790453),(351,986391134678106266),(353,702640713216827423),(357,170157800514327138535910292746713447022621),(362,1097795),(364,8855148803289835233310),(366,1135044561695826115),(371,9298280542513239851177),(372,12953297041),(373,35667554844149712314482710),(387,1468229558448218118),(390,2454463750953809599534918059819040),(392,8486502187386436911298),(394,16980467937),(396,76473745654671269990965456),(398,12706220994237119464995757817707500927951593203226805153120262),(399,1551052367460585872191864967981872671869090967190772113422),(400,16980533473),(401,75566534722570091492491406),(404,16711819465),(405,936859786657513607),(411,1486237360156401674),(412,309519165923766777377276010522),(415,9187505493132019638466),(417,128657491853515),(418,1801471740275482642),(419,6369300612288459218998474782474287),(422,626473226634485904329860817053),(423,309520072249205630018011766801),(427,1139543211977171160),(429,38689980082625488284237846),(432,94905289007684416478371869),(433,6369300612286688061334925932847151),(442,7140022266147210784745075629572128),(450,13208620922791976034402),(458,68917073752787108832157841),(459,138554572284001),(460,8892357587952331268290),(461,96768768532615),(462,8892344075504718176401),(463,1080987070167130256),(465,8855491099955487432747),(471,12953313437),(473,708177871660773671217211375630),(474,16242155731),(475,12654997923100174729266),(476,11693328999160442753600325697767228170427322064925),(478,7545972485668620737230982064013362),(480,139104932921525),(481,111834825765744304433283122),(483,626470506366924346622926667952),(484,1126033512673779925),(485,1139548160987488437),(492,125356406571176),(494,76473745654662473696542925),(495,316948317538137043440264019985),(499,2596443088316683262692484683391002),(502,9298239945236414078993),(509,136905507012789),(517,9335169516611711598711),(519,9335174030106943537182),(525,9298249016216605442267),(526,2596440612436604687426685990330390),(527,2765595972714346828672474789755366052196515871),(532,111829992263927382047080498),(535,1053963822531436699),(539,1572959),(541,40213568824063283309053447629231620127),(544,76473708680108981215412381),(547,13023883234188380749871),(548,1080963428250927248),(551,1085496717578076284),(555,123314123386407213708361757),(557,316948316836940066415010111502),(561,4421872330836653025046226767724572),(566,9335079443522806939842),(567,626466576841461225469628711106),(570,8412728729037172129949),(572,616563056637872157411526312093),(574,9335079443521531822237),(575,133053390684326),(577,5111721884662519632709290503708766),(578,106389641527148872540094481),(596,132504104411281),(602,2535581007247682056356711945732113),(612,76473745672688417816322242),(615,619037123143232545580559614108),(616,194621209362531),(617,711654512695975969),(619,9335137990867651600585),(620,16242229475),(621,16242262243),(624,13872528070710259392600),(626,127003861852295),(632,11879653526),(637,316950433268988321034756644893),(646,1139548161054220461),(648,8855274904080005603375),(649,10589300351865197027342),(652,76473745654666871675953346),(653,18943791104790258640237320400450191426),(654,11946672280),(656,41377109994087748048263459373711950018),(663,1117024664621465768),(664,1080992019110232232),(665,1117020816129196200),(666,1117024664621220008),(668,9224471048770289459378),(669,309521584070549392820980105241),(672,896368328807712180498394857482),(678,14631510227),(684,1062978720112394410),(685,1126029113016328365),(686,619042563936641631817901113514),(692,2535581007851665260734022372622370),(693,1121528813870399686),(694,626472923923402159352547131552),(695,1139548160987594933),(697,12953264273),(698,9224457533572756496557),(699,8265145743407033032798),(701,38689980082640883326205978),(704,5132066196709630088123955753099418),(705,41210976791878306362948250076959219744),(706,9187573055923462873301),(707,1171591),(708,999887088878010513),(709,76171551088751611135492266),(716,13688060625574446301264),(720,1630397080600928354),(725,623997044324478273214184030380),(730,37783322706010695080042525),(733,63145348290971402350547985950191345693),(742,104575551798932480008347677),(744,134704335896755),(746,122059079401547),(748,5111786265102230624640269358014631),(749,86441775194167088290963478),(751,38093174321009052314101254293971181812931818389530),(759,38689869415705933863583776),(760,8265136760399987286172),(761,75264524628587072376348825),(765,42041805158762564721035490984786788508),(767,8486529197437449765032),(772,5030644245473768577275683046850754),(773,9224489064268780372148),(774,1117027414004367540),(775,1135041812513849524),(776,316947410253449497211163639837),(785,316950433342860874519413391408),(786,13651266219368145379410),(794,15201166525826175991856),(813,1121530462668038296),(814,15680781871742624333872),(817,9335174027911947329752),(825,111829918476951087208980562),(826,233105055989854),(835,14351864145614343323654),(836,1035949973643051142),(837,252559716766156402435941285894),(838,76473708765686722400313523),(839,129660319644891343849947155),(840,14942159955973048975366),(841,15089733908562725388294),(842,2535600817310809674953263623241762),(843,3481969),(844,134705208270944),(845,3547451),(846,623997044324487282064988283088),(847,1359895),(848,1581089),(849,3481873),(850,3514641),(851,3547409),(852,14315123789751604543522),(853,14499591230488700059682),(854,3449113),(855,1004405531844993054),(856,3416349),(857,104575662488404121520398365),(858,3547421),(859,3023135),(863,38689980082625488284237838),(864,38689980082658477660061722),(865,14499591248083033849922),(866,237503102500958),(867,16711065689),(868,139104933011672),(870,5132046384530882100545968604455006),(871,114852675792881974466011165),(872,2535600816102142132265419658395682),(873,3383599),(876,3481903),(878,316946806048744545341571121166),(879,5111746643463083839738027008450590),(880,34458075442046894512341010),(881,109412029912708484048576559),(883,2776617022560081162245889792274491687982850077),(885,3350841),(886,42041703726902367419628941329376182425),(887,32340979549718945017839630),(888,1835103),(889,38689980082634285451132966),(891,1139547611231781084),(892,67404514305009850864844948),(893,3219811),(894,2974049),(895,564568668182813988854263464093),(896,14942313105852063088706),(897,130307833077937),(898,15436136550),(899,15052993570294320398402),(900,16241442930),(902,9224430507025579327662),(903,3187019),(905,114852565094406983399596124),(906,1004388485320908830),(908,2596433184796368979650289248501782),(910,3514711),(912,3383643),(913,1860057022566555742),(915,3514715),(917,12618253054838561243218),(918,16107225200),(921,1126020315916615837),(923,1013431976244936864),(924,10470080540),(926,16644096120),(927,15704572010),(928,35667554844149713254006810),(930,36574286196931022469922886),(931,35063091988392191936053318),(932,1053944579131490446),(933,119309964877975),(934,35666558620858101717475342),(935,616566986015765833424005963970),(936,999913479774527647),(937,1661887643309064234),(938,3416427),(939,3481963),(940,12953395367),(941,1058448728514674830),(942,4237634358131423850344534046387251715051577391),(943,1876102),(945,309519165923789313518227292177),(946,3088753),(947,1117015864567865390),(948,15705358563),(949,13023964328121953026096),(951,3383667),(952,9298275992726473170974),(953,3449203),(958,1135045111116079305),(959,38690090871212059954741280),(960,16711983320),(961,136355079839911),(963,12765709898993713274909),(964,1458311),(965,9335083948771970334876),(967,8634076145473738555534),(968,129207382008018),(969,35666669382414827944198170),(971,94905289007702009469853725),(972,2213875024314985848857),(973,626472622171585122908373622984),(977,10551947455322220896270),(978,8929260061855977750662),(980,9298240006267967594700),(981,4612217496515839197216),(982,1135039063264878779),(983,316941969976585272186514964511),(988,106664641618063),(989,309519165923712734181814820878),(993,15503999111),(1007,810742502202212376),(1024,16309272795),(1025,1035934029114097823),(1028,16980533470),(1039,1094503917570736158),(1040,14899962043),(1055,1053944579131293831),(1056,15503581334),(1058,12483346490),(1060,1026944424327389378),(1061,8412584591307564245134),(1062,11585118278274758623261),(1063,13087662239),(1065,14630830170),(1067,15033483360),(1069,316950433342874388617702916188),(1070,1026919683100868776),(1072,10551947470165694996505),(1073,2698708699240185756948639949722782045783195679),(1074,9261274451721691979819),(1076,132505111232617),(1078,2089335797133173826439968242941962),(1080,1035948324778778818),(1082,1135006073687965820),(1083,122608097337498),(1085,76473782561663619088154780),(1089,128108541304966),(1103,837768498281513018),(1127,1876088),(1130,108203214805083494590242854),(1131,1058468520529338522),(1161,1053941280395296874),(1184,8264925050529462878257),(1185,864786795631353905),(1186,1612353544764842051),(1187,1612353544764842019),(1188,1026942225639678146),(1189,122059348320398),(1190,287236849089054763356143198222),(1191,38689980082640883326271514),(1192,11142049619144025038865),(1193,3383583),(1194,9150621011627119288416),(1195,9150621011629736509529),(1196,9150666047626010296409),(1197,2596388618048149642738140813959190),(1198,3449209),(1199,1094503917638443206),(1200,1589862480904314922),(1201,173181672276062),(1202,13872496542763753201752),(1203,2892063),(1204,13023824671998182866958),(1205,227057742037086),(1206,38690090871222505315172408),(1207,1085489020191482032),(1208,194072393203806),(1209,38689980096170375852458016),(1210,2892091),(1211,8855473062466563088465),(1212,3481959),(1213,38689869460746878073749542),(1214,126455783997608),(1215,16174817453),(1216,1121530463808970968),(1217,626473226154857061359633563802),(1218,68916963049800270660255886),(1219,8855139785649448001595),(1220,202868486226014),(1221,1026937277300359313),(1222,3547423),(1223,567632530902230831973812924580925016522794),(1224,16308986006),(1225,11745304711),(1226,8929260061855977750671),(1227,1661854653933240358),(1228,137451504222235),(1229,8855419025868775497821),(1230,235304079245406),(1231,157788509487198),(1232,1292559484488859662),(1233,846818089928565731052352618511),(1235,137454793089219),(1236,106389641527148872540037137),(1237,16644882551),(1238,127007552954503),(1239,10551947470165694996494),(1240,139104933011688),(1241,11142315338119512449038),(1242,747772005199160331514836926478),(1243,13020586118),(1244,16980336735),(1245,8634076145474074149062),(1246,11179150264627227738126),(1247,1013397337400262751),(1248,88521223381088),(1249,995401079087431770),(1250,1139543212648366288),(1251,127558852821167),(1252,316941969976585272184703016986),(1253,309517654397566396361548759069),(1254,132506252411040),(1255,1121530463808848073),(1256,999895335282401434),(1257,16912531580),(1258,3514721),(1259,2596388618048186500197491214073878),(1260,2596388617443280652359075392307214),(1261,1080969475363307569),(1262,316941969902793790644325449754),(1263,3416379),(1264,2580767),(1265,38094512531770451473069501516647638381518255775826),(1266,1572998),(1267,13020479647),(1268,8412728729038447321282),(1269,9335079445721628819616),(1270,230906032734302),(1271,14056963983500848717912),(1272,9335079445720152416409),(1273,9335079445721964413122),(1274,109412398870107956040917039),(1275,139102919434394),(1276,11946606631),(1277,1117027412326547608),(1278,111063963394207),(1279,123709286916288),(1280,138549069316191),(1281,132506252296390),(1282,954875284611940486),(1283,1126021967399051459),(1284,1414228693312036890),(1285,139105000005852),(1286,3449175),(1287,1292596321081557014),(1288,292182262275052915202862563350),(1289,3383639),(1290,37783285803524145908793424),(1291,9298244509318241714380),(1292,3547439),(1293,127005539819670),(1294,2892119),(1295,3416445),(1296,3514655),(1297,1121529912374952103),(1298,136354475204704),(1299,38689980096170376120893472),(1300,9298028306845622304814),(1301,14315123807345938333762),(1302,16980590821),(1303,136351925067834),(1304,136350046019614),(1305,123705863954527),(1306,1126006022265520301),(1307,1589797059895312398),(1308,1589797059895279630),(1309,1785951),(1310,96217939001494),(1311,16241918071),(1312,16174817455),(1313,16980361435),(1314,2048225),(1315,3416411),(1316,1008928377019531360),(1317,15975150616248928559146),(1318,1134993976173994014),(1319,136352327803005),(1320,12765664864647378591770),(1321,9298028305192797995054),(1322,136352327802993),(1323,138555109933185),(1324,1117015863494451230),(1325,136354475286641),(1326,1089990967194968094),(1327,136354475802753),(1328,15101075609),(1329,95668115595310),(1330,67103057725954976705020038),(1331,126458401448070),(1332,15369224287),(1333,68917073707744515891708064),(1334,75566866745944070878543968),(1335,123155973857376),(1336,2454431560583041301546289728946210),(1338,127558852591791),(1339,13087522911),(1340,127005338452110),(1341,1085489569477017735),(1342,1130506321411072030),(1343,15503745190),(1344,136350046027871),(1345,75264524651099022125572264),(1346,8929278060856559296542),(1347,8634085096041432768608),(1348,8265123215508995563547),(1349,297140974714950986839901093940),(1350,232747236229651964539936358414),(1351,1085495067505434797),(1352,114362766712991),(1353,2810156624076456871397286461674141877845344273),(1354,8486340030308973068315),(1355,38689980082625488284205070),(1356,136355549806721),(1357,137451504312490),(1358,2040037),(1359,9187505490381696663647),(1360,8855446076609705607312),(1361,72543814318141199938093198),(1362,1135030266030686301),(1363,3383659),(1364,309521584070648513799190675530),(1365,1040453573673074823),(1366,94905289007684416478355482),(1367,1103505068572344472),(1368,124524082331790107717861432),(1369,122059079401553),(1370,15503450247),(1371,9298244509318241452204),(1372,7140022271285145518107249621598225),(1373,8117346603139205382289),(1374,111829992268435379989569586),(1375,8412526040113757683728),(1376,9187564043226314440856),(1378,3416435),(1379,128655813886123),(1380,999913478230827143),(1381,14020628948305098670140),(1382,96218677100679),(1383,128657693294795),(1384,16174817449),(1385,9150639005139001606187),(1386,1085492868750647490),(1387,106114483224721),(1388,1360184405452513322),(1389,87971601760391),(1390,1058467972921213070),(1391,1139543212648317098),(1392,13651694061332678328370),(1394,111225898279992692725645329),(1395,1117027414004408500),(1396,8264852992934283698191),(1397,91282459710610474537443370),(1398,61483813145240284446563263998113234970),(1399,96218677321870),(1400,16443654355),(1401,114852675792886373922201660),(1402,1012721392766666868564733050890),(1404,1085497268072218825),(1405,1022605575507089741633169350744),(1406,1134992874514653275),(1407,1121528814205796553),(1408,132506252443864),(1409,10671480878),(1410,14020088508102268911676),(1411,12886204559),(1412,67103463612887336456732814),(1413,999913479774462087),(1414,1228851),(1415,2048095),(1416,1126029663980224636),(1417,69521647212432485109850214),(1418,13577366650333239574576),(1419,3449191),(1420,8412728729038447247554),(1421,1026942225639629000),(1422,1008911880251637793),(1423,74962293209726508034818248),(1424,68010268698597898235125790),(1425,9187505493132019597506),(1426,13490512064),(1427,8855274911783164182555),(1428,127005539680408),(1429,16712106089),(1430,108203214796074095909085222),(1431,76170628670473784838586524),(1432,316948317316762585062955171887),(1433,1089968428347703312),(1434,138553499058305),(1435,4929190102657770195420293478498458),(1436,139104060407995),(1437,106390194929471084095078425),(1438,139104597319899),(1439,136904701575337),(1440,86745150360733360006561824),(1441,9187573055923462496422),(1442,1288047087694594073),(1443,1089970077414260850),(1444,2842911),(1445,4612231017210527285304),(1446,38689980096170376120959008),(1447,16309379297),(1448,4612217496515839148106),(1449,8486502187386302218374),(1450,15503736999),(1451,10551947470165694996502),(1452,1116991675178483832),(1453,13356005721448725102666),(1454,1121528813870252208),(1455,132506252296327),(1456,12953297049),(1457,122406174417886809864421391),(1458,4612231017210527318076),(1459,8929093425371431690354),(1460,68915929924028158407221423),(1461,316941969755170267668999782422),(1462,86441664356061815668711446),(1463,16309272763),(1464,1067475719784079514),(1465,12765709902292852490266),(1466,67103057725954977309114512),(1468,16779059419),(1469,54104153325713962316554266),(1470,134706483716262),(1471,337600321554395023875196451311420325486608),(1472,106664440488106),(1473,132506655146153),(1474,106114214789265),(1475,1035925232752582790),(1476,1589803107410591770),(1477,316948316837133727796056809494),(1478,228707009478750),(1479,316950433342788809778146836509),(1480,16309379294),(1481,9298239996914467348573),(1482,139104932831445),(1483,1035951624051859650),(1484,38690238445175095931158620),(1485,38689980082640332966412314),(1486,11342651527),(1487,8671005664617535480002),(1488,810742502202261534),(1489,105565197271208),(1490,1139543210835968173),(1491,139104932790485),(1492,97867676196999),(1493,13577744960948678787176),(1494,122059750981767),(1495,16309297371),(1496,316950433453550339013898362909),(1497,8928926761944420720733),(1498,1094503917571063974),(1499,136904701657257),(1500,13023824671998182899726),(1501,252561531298705554139634548742),(1502,1139531114798727325),(1503,40379195037831944804481882114476072991),(1504,129207314808974),(1505,579425459811522077639044563138),(1506,837765749569536142),(1507,13208413754460270772294),(1508,708130115585571620661728894993),(1509,9150287705671201398812),(1510,132504104468625),(1511,72846340947976033335263408),(1512,8264979100320718872634),(1513,1121530463741853863),(1514,1135026963334570077),(1515,71032878431577794735046850),(1516,1126036812349587637),(1517,8929278042715825545322),(1518,37783212016548400826384464),(1519,1080992019110232231),(1520,1126036812349456565),(1521,1004408832326475930),(1522,9298248963432396005392),(1523,12765561280205473407007),(1524,9224471048769685373140),(1525,139104933011692),(1526,810743601982406702),(1527,59487861733902764436764260410608369694),(1528,76472970801328388687773851),(1529,9224430507025579335855),(1530,11946827945),(1531,1288079523287638041),(1532,8633787863964255625246),(1533,9335178535360402374828),(1534,299615645646399760565159534609),(1535,9298280541963685331113),(1536,1581105),(1537,4464634545523806421080),(1538,417815),(1539,106664440488102),(1540,10552235719783300194326),(1541,139103993299117),(1542,4464481378051263963150),(1543,9335174031211019157681),(1544,7139886074005461652203005257957406),(1545,1139548161390117077),(1546,1288046537603227665),(1547,1139548160853246157),(1548,626472924218563573681246240962),(1549,623997044361407791260415459495),(1550,316950433269082898276802846749),(1551,111225898316026438285582384),(1552,13355960682703672369226),(1553,1927611017379864670),(1554,9150666051479267508390),(1555,132506990485703),(1556,9335174029561080225960),(1557,76171219020334487710736585),(1558,1139543212648243401),(1559,596756016009306079611418329248),(1560,38689980082625488284229646),(1561,139100771664026),(1562,9298140877039728304144),(1563,9298244509318174605513),(1564,16308986022),(1565,9298140884736309698590),(1567,12212194982943049449538),(1568,16308986026),(1569,9335174030111305801905),(1570,16712106073),(1571,70428415494721391773728902),(1572,1126032413766205645),(1573,11585037196439035723823),(1574,8855419025868774957083),(1575,9187505488733100589209),(1576,1139548161054744811),(1577,136905372786904),(1578,136905372664009),(1579,2810159),(1580,136904701575369),(1581,9298280542512233480372),(1582,75566792949966077096001738),(1583,76171477225149792543571998),(1584,38689980181750314315792466),(1585,1103507265045233832),(1586,136905372663977),(1587,1085495613905100830),(1588,7084346957107501006992),(1589,127006613569711),(1590,15772401851),(1591,13355929156955920621615),(1592,136905506881717),(1593,9298244509318174679241),(1594,41875103789083866580131251306516176912),(1595,137455262458010),(1596,1139548161054744749),(1597,1094501165839007912),(1598,264946673646399610962649014289),(1599,1044921981478838302),(1600,70730757630113133375357129),(1601,122408351372412926619615298),(1602,13020577926),(1604,1589382),(1605,16980467934),(1606,13208765037980051890274),(1607,1116994972370542650),(1608,15772401883),(1609,1359923),(1610,1035949974650224842),(1611,87421376192536),(1612,104576326571191325424050205),(1613,108203214805083494590242886),(1614,1117024664621293736),(1615,15369764953),(1616,123155503849561),(1617,111230362982079011971014764),(1618,136354475475033),(1619,9187564044322335940742),(1620,106114617516192),(1621,227057742012510),(1622,1089999215412019369),(1623,132506722246832),(1624,16443154598),(1625,801736951543824535),(1626,97868280217752),(1627,1053965468308422745),(1628,12953444525),(1629,13490249862),(1630,12953313433),(1631,1080987064529297504),(1632,12953444521),(1633,8892199937224012447774),(1634,292188609504648892310696116246),(1635,1080994218401956011),(1636,127558382452825),(1637,96218475913350),(1638,316947410142575355443129081870),(1639,76473598022154291630325941),(1640,129205167038618),(1641,106114214731921),(1642,16980361403),(1643,1925339),(1644,136905372827849),(1645,15033810990),(1646,67103426606785008896229518),(1647,129662016957052695708631072),(1648,16175112368),(1649,9187491977931131117702),(1650,9261364536917104468146),(1651,137449557458974),(1652,1121530463741403303),(1653,810742502202335366),(1654,1121530463741403286),(1655,7121168378859754864656),(1657,8043428987816261165072),(1658,1010195646379969729036085166146),(1659,136905574195431),(1660,15101075615),(1661,1085489569477156999),(1662,12953313425),(1664,13020553383),(1665,1433759),(1666,873794545648853134),(1667,1013416029634879622),(1668,13020479622),(1669,136904768397462),(1670,114852565094406981989916701),(1672,2535581007247682065363910395166737),(1673,103372086810108639601950742),(1674,1135012665723953243),(1675,8892271984371414827160),(1676,9261351016222147936459),(1677,977369640429871238),(1678,1126028562253914286),(1679,1085473625149259806),(1680,133051376918556),(1681,76473782579687914745528493),(1682,13577744959299411337264),(1683,109412011409559),(1684,20771479616320842147974504603294384145),(1685,1094501165839032494),(1686,1135043461781430389),(1687,76171477310752275358351477),(1688,1026923531391565992),(1689,9298249016208954138736),(1690,1035951623917617313),(1691,999913477693882503),(1692,129203220201502),(1693,8412584595155989176465),(1694,13356023943),(1695,16308985991),(1697,1026923530921762951),(1698,50477375866870073987031082),(1699,76473782579687914410041524),(1700,12618117945200270843926),(1701,1135041810500378803),(1702,136903694753961),(1703,5132068674705845428627354372440241),(1704,76171551088751611135533226),(1706,15503605935),(1707,1040456870798917782),(1708,1135044011537268916),(1709,9298280542513910939817),(1711,139104932995265),(1712,139100771729578),(1713,708167594684214036332414230542),(1714,70727990267133884027461647),(1715,555399311443244053174594868276047936487441),(1716,16711065705),(1717,1026927379749372072),(1718,136901278662824),(1719,8633778846316015902747),(1721,1008905284121591904),(1722,684626314707345437),(1723,66498447125093785481150608),(1724,36574359911844774796722208),(1725,711654509138894875),(1726,6862891406993494630427),(1727,837756402310529047),(1728,1008885483583037465),(1729,11141324935),(1730,1035926881885814886),(1731,15503401095),(1732,10552217705384790712346),(1733,1040453573673099399),(1734,37783285803524145506140202),(1735,871547570758171732196060299281),(1736,1085496717913841799),(1737,136905574064281),(1739,616563056637858638915995574367),(1740,1121528813870391472),(1741,616566985757479882396976824496),(1742,139104933011676),(1743,9334863243798563971102),(1744,316948316947827720632603508765),(1745,111225898334040836727963696),(1746,616563056637858638915995672671),(1747,111225787599529898594918417),(1749,1139543212648169648),(1751,114857139918467957982568508),(1752,623997044361407791260415451303),(1753,38689869460746878073782314),(1754,91277847249875045982658577),(1755,1089973376486072489),(1756,124826203070194478018420783),(1757,10551960969969460830222),(1758,747802225392671710156836560910),(1759,20771155060631098421093527886581981201),(1760,9298248970029465772060),(1761,16644980855),(1762,13651122103080490590258),(1763,11812593799),(1764,40213568913194966543429197043310264342),(1765,539789614310518074224056467486),(1766,96218677297287),(1767,623997044324460240123909734569),(1768,69294386692920082924646498069824102429),(1769,123160268374106),(1770,1089998115900391593),(1771,122605210910736),(1772,8227896424701978992655),(1773,606656208087673347605614796817),(1774,616564261873779944664212938769),(1775,9187577546870719561818),(1776,2596440611529799498113543787765777),(1777,9298280541963484094643),(1778,91270069551238),(1779,75264524628593670654361794),(1780,16980418747),(1782,316950432568012046232249958431),(1783,41875712444587102793044007841912061983),(1784,4908882913698125441144346888257566),(1785,123155570942048),(1786,122608567148722),(1789,9298280528218313679027),(1790,14966013982),(1791,133053390184506),(1792,8412526040113757782044),(1793,16242229367),(1794,8855464075063215849584),(1795,9298212975316300472413),(1797,1126029112546640046),(1799,626468692683038006251968020667),(1800,626468692609237508162258895016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1428847 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ba1e5c6770795 0x20dc3da883906fe 0x37c3d787bc8bdf 0x186c22d8dd900ae) (w 0x37e12a85ef0876 0x1e9e5188c7f1699 0x22163d78d7d1391 0x376447985131ac5)) (q (w 0x31043d388851132 0x8dc06f860b0a6a 0xb3c0b9813d059a 0xf5424082f3088a) (w 0x2d8433b866b0cce 0x22941348d6081bf 0x15c63e8935129a 0x1f4440a892d04aa))) (q (q (w 0x1a1454c883711ea 0x4f4166823701be 0x199c2f082cf02e6 0x128c006867716c2) (w 0x854376820d0892 0x5cc36682cd04c2 0x4c24f8b61059e 0x11345e487b281bf)) (q (w 0x26744428a2117a2 0x4c56880de8903 0x1c546cf83de8c17 0x2d8426988370f6a) (w 0x259c6b146cd8946 0xa5a3d3c4850ddb 0x7640ea8633018a 0x20624a6c2cd059e)))) (q (q (q (w 0x12044428617089a 0x37641ff87a68903 0x226447a88f90f8a 0x128c269849f0902) (w 0x127c366894d083e 0x134c5ce819d033e 0x37c2518b6119a6 0x24d220fc60b0026)) (q (w 0x291c21183a704aa 0x313402b87a30d72 0x20dc47a87d1102a 0x107c3428a991336) (w 0x37c66984d3093e 0x182c251801316c2 0x37cc4ce40df801a 0x1f1c02b87a31442))) (q (q (w 0x20b416786a102e6 0x2d84406849f11d6 0x128c06f88810026 0x8940d58d08883f) (w 0x1b6456889051282 0x182e0a087a30d7a 0x9541ec82531531 0x9a4576890704ea)) (q (w 0x1b6411281ab0526 0x1ae435e8a47158a 0x8dc3e380570f46 0xb3c16686a102e6) (w 0x203454488eb0f16 0x182a12ac66f16c2 0x2e7466987c700ae 0x23ac406841f04aa))))) (q (q (q (q (w 0x37c4658881105a 0x4c251849f16c2 0x319c5bd897c81bf 0x35ec1648ddd0a3e) (w 0x31c16742558ffe 0x128c5188c5e883f 0x107c41182550c17 0x37f425487b50d42)) (q (w 0x4c5b080df107a 0x1a8400942558946 0x368430e88328d9b 0x1ed42f7837f103e) (w 0x127c61d86df0ae6 0x20dc5b087ff1bfa 0x954366841f0946 0xdd212ac0df0026))) (q (q (w 0x221444c8dd90dda 0xb24373437589a6 0x23b442888c50066 0x221444c880b11f6) (w 0x2d8455282550d9a 0x107c24f80df0026 0x2212366c01301be 0x185c3bf46df96c2)) (q (w 0x95435086df11f2 0x37c0098b61154a 0x4c20f86cd093e 0x5246df425581be) (w 0x134c4a6860a8d9b 0xdd236fc4a319a6 0xb340ea8293001e 0x1b7c66984d3154a)))) (q (q (q (w 0x2d8424f84a3129a 0x3e06f801304aa 0x24f413a897f1ad5 0x108c06583a712fa) (w 0x1ae42898a471266 0x107c06987a31156 0x2d84552894d1036 0x12a43eb814900ae)) (q (w 0x233c474883d11f6 0x1a0c33f8a57072e 0x4c251849f001e 0xefc138400f81be) (w 0x1e1c2dd8657010e 0x291c50f8105109a 0x1e8c35c86b113be 0x21e16480570282))) (q (q (w 0x2a9404385730f8d 0x242c5b0880d1512 0x3c416849f11d6 0x4c25180df001a) (w 0x107c44d40cb8c3e 0x37c006800f0196 0x9a42ef40cb8026 0x291c50f884d0b76)) (q (w 0x2e34164867713be 0x226c063857684ab 0x2a940658a2504aa 0x242c5b0880d1512) (w 0x3c416849f11d6 0x4c25180df001a 0x2f844bf8d72818f 0x1e1c1d083a7120e)))))) (q (q (q (q (q (w 0x50409186b9148e 0x12a43e380571512 0x20b44858b61101a 0x373a065c67711d6) (w 0x19f448280cb033a 0x232c48580c714ae 0x37c006800f11fe 0x3e009849f0946)) (q (w 0x180c009c65b0cd1 0x32e0a387e4818f 0x37e3f58b8b0fc5 0x9562fa865b1b39) (w 0x9c620080a90839 0xdd62fa86770cd1 0x1ebc0678c771125 0x23021dfc67707ce))) (q (q (w 0xefc30b844506ea 0x1f940658271147e 0x86c00788b1104a 0x25a21bac49f094a) (w 0x24d43e989a900ae 0x2a41dfc4010c36 0x129410d800f04aa 0x4944b389a887cf)) (q (w 0x9c46ec87c511ea 0x15c54b441d8802 0x107624f841c883f 0x10722bbc05708b5) (w 0x15da1f3c3e70152 0xf9c3fc87b10c36 0xb3c12a823702da 0x86c0078d5f059a)))) (q (q (q (w 0x2b445ac43e7894a 0x19ac334857f0bfa 0x12bc4d48445126e 0x15c092898d0e76) (w 0x2a430b82e90faa 0x3c6528dc30cee 0x118a20ec4a50436 0x12bc1bd834b0776)) (q (w 0x4944a9872f0966 0x2a46ec87c5181a 0x1442943bb918a 0x23e417483ba88c7) (w 0x193420e80fb04e2 0x129410d800f194a 0x16402d831c81f7 0x1fac3fd8617063e))) (q (q (w 0x3ec3f787dd0fce 0x86c00783e7194a 0x20e207dc49f094a 0xc76518861b04aa) (w 0x1ed418fc37f12e5 0x357c167883702da 0x129418e87db0802 0x100418f88368777)) (q (w 0x129410d800f0fb6 0xf2c66143e78f6a 0xc7417483e7059a 0x129410d800f01f6) (w 0x2842f086248797 0x111456283f30cd2 0x308c5a68b8d0e3a 0x20ec1e58839074e))))) (q (q (q (q (w 0x1f6c200831d0776 0x3c33b80fb1056 0x1a8424f84a50436 0x149c4d8847e81f7) (w 0x31c1ec43bb8372 0xb3c0bd825704a2 0xf2e33b84a5059a 0x185c47c895b1031)) (q (w 0x5ec128840a87cf 0xa5c16682cf0372 0x2a43fd440b9356 0x284205441d8c2e) (w 0x3c1e58ca507ce 0xf2e252878b0436 0x22641f3c0d106b5 0x37e06f82711016))) (q (q (w 0x1f643f5844d1109 0x80a06fc0df0152 0xb34167817b1a76 0x1e2c06f82038cee) (w 0x86c00783cb094a 0x37e252849f01f6 0x1c54200831d1699 0x86c00780df0fb6)) (q (w 0x1f6206fc4a501f6 0x1ffa18ec1470286 0x53618e87db029a 0x86c00780fb01be) (w 0x9740bd40df894a 0x381207dc2cf059a 0x37c1ba43cb922e 0x145c0c3868a81bf)))) (q (q (q (w 0x61e11f859f044a 0x8921bac8ef08c5 0x17ec335440b9b76 0xb3409784f088c7) (w 0x1f2c55f4517859e 0x1f640a887b28aef 0x128c06f45df9aea 0x185c6f78a2e81bf)) (q (w 0x49402b87bc8bf7 0x1ff4202893e8cb7 0x1b7e2528ca48d17 0x226440580a90bb5) (w 0x26346fe849f0fd6 0x129410d800f0e76 0x1bb622e88188dcf 0x3945e48b450f61))) (q (q (w 0x1e2e02b81248e2b 0x196e38a8d7f0cb5 0x3c30585fb133e 0x182e20c84a50436) (w 0xa4c5a18d11106d 0x20d40f382210356 0x187441c8833103e 0x1ed42008dcb0c36)) (q (w 0x196c41e87db1046 0x3c39d8a19131a 0x182c20c84a50436 0x318c5414715846e) (w 0x18bc3198a9d04a6 0x9d426a897c8f4f 0x94c43a88ed97b2 0xa9449c8e07127a))))))) (q (q (q (q (q (q (w 0x1ff402b848518fa 0x112c61d8c351156 0x106411b821b095e 0x1ff46c787b0929b) (w 0xfe420087a70fee 0x19dc3058715129a 0x182e252821b001e 0x37f43f58dd90509)) (q (w 0x3c39d898d093e 0x377a38ac4a50436 0x1b1447b861d0bf2 0xf6436285fb199a) (w 0x49447a898d04a6 0x376420080a9090a 0x37f447787eb0f8a 0x5b43058715093e))) (q (q (w 0x4f4252821b001e 0x182e1668237059e 0x1c5649c845d1029 0x127c3f58aa51675) (w 0x1b9c252821b001e 0x221420087da8dcf 0x129410d800f095e 0x2bf4442494d95fa)) (q (w 0x2e846bd809492cf 0x259c41e88230ffe 0x1b9c57e894d0e62 0x4f4305817b04a2) (w 0x86c00782cf059a 0x18cc36f460b894a 0x129410d800f07f2 0x30d42428b928dcf)))) (q (q (q (w 0xcaa4a6c4af093e 0x354417983290686 0x18cc1e885cf082a 0x7dc28289ab0c5a) (w 0x2e44b58587004a 0x1b9c4a6872f093e 0x76414b829308fe 0x4f412b825903aa)) (q (w 0x67c0ce82cf059a 0x86c00786770c16 0x34c46fa41f7894a 0x5b44a682530c17) (w 0x231c3f582030802 0xb3416784a511de 0x2484474860a8dcf 0xfe43d38ca48c17))) (q (q (w 0x94c305844b095e 0x1ff2305c2cd094a 0x1abc6f847a78802 0x2dcc394898d0242) (w 0xda405083310f4e 0x7042c3830f052e 0xbc41cf8531136e 0x18bc30785e105ea)) (q (w 0x32941348277019e 0x28d45f183f91992 0x182c2248261129a 0x127c37382cd0cee) (w 0x129410d800f03ee 0x80c64f84ae8c17 0x1b9c305816d15fa 0x86c00782cf093e))))) (q (q (q (q (w 0x24fa305c1f7094a 0x376409246af8dda 0x1fac10180a902da 0x86c0078dfd11de) (w 0x1472373c49f059e 0x2a43c546ed84e6 0x330c3ef87cb0f17 0x1ec23e5c25307b2)) (q (w 0x24860918b4500ae 0x24843da8c3b1525 0x98451a8be3019e 0x3c33b86ed0f96) (w 0x203a376c4a50436 0x80c41887f117ee 0x127c37386ed02da 0x86c00782cf059a))) (q (q (w 0x182c39d898d094a 0x25c44a6420383ee 0x30e46ac8ca51b86 0x95c12c81d503b2) (w 0x3c101819f059a 0x1a840fb84a50436 0x80e68b85ac83ef 0x3562305c16d05a5)) (q (w 0x67c0ea81d91872 0x1ff45fb881a8dcf 0x370c0ad89aa8ddb 0x34fc05c829482b7) (w 0x5443ed47cb84ee 0x51c3d8494d8292 0x24c24b3c94d0f6a 0x12d63ea8937096a)))) (q (q (q (w 0xd1a4b4c61d11e1 0x128c0fb43478c2e 0x112c5a08b4483ef 0x230c24f88b101ca) (w 0x209406588930fca 0x86c00780df03ee 0x7dc3f28401094a 0x129410d800f01be)) (q (w 0xa5435c8d8892e3 0x2be204ac0d1012a 0x194c20a855f0652 0x33dc31985e107a2) (w 0x128c4b8499f8a3e 0x201c078887692e3 0x2696225845d1162 0x1cec4c68c0910ed))) (q (q (w 0x269420080a9095e 0x209406587e51186 0x86c00780df03ee 0x83c0874877894a) (w 0x3c415d82bd0906 0x112c22e88b1100e 0x230c33b84a5088a 0xaec0678b44841f)) (q (w 0x372439d8277131a 0x127c20080a9095e 0x32c43b8ba3041e 0x1f944618677104a) (w 0x7dc252821b001e 0x272107c97101be 0x42e085810f07ae 0x45a087c4a3041d)))))) (q (q (q (q (q (w 0x22e40dc8bb716fa 0x28fc30b861d1182 0x127c13888b0822f 0x32c08787e5022e) (w 0x3c06f81f7104a 0x37e25184a50436 0x1052087cb2912f9 0x147c6ac86330c0a)) (q (w 0x370c7018c3719ee 0x45e33c86410c8a 0xefa0fbc8cf10b9 0x200441c80a905d2) (w 0x2004690420f8c36 0x2ec2528117041e 0x28344d1420f86e2 0x2f321ebc9ed152e))) (q (q (w 0xd04386448382da 0x21de05483d68e1b 0x292c02986510a81 0x335c41a81e7136a) (w 0x286441184190436 0x1b145c687550a83 0x268e648883492e3 0xdec515870f12e1)) (q (w 0x120c16687b5046e 0x21dc413882f0ffe 0x83c1b8845908aa 0xba43da470f88ba) (w 0x20dc4d2c37f12e3 0x83c38788770ffe 0x1f4a107c45d06e2 0x45e08b88010722)))) (q (q (q (w 0x138c4888c6f1139 0x1c2c37d86c309a2 0x69417f8313060e 0x43c16b827503ee) (w 0xcec1d083b107e2 0x281c21f843d0682 0x185c30d821b0c82 0x13444fa42d78c3a)) (q (w 0x37466b8743125e 0x229c46f886b126a 0x16c08b82d701bb 0x2d1409280cf00ae) (w 0x187430d80bb0152 0xc1e400883885af 0x2a9c4ce861b05ae 0x1cbc4ea898d1426))) (q (q (w 0x129410784b30e76 0x1a8422c8455088a 0x45c40080dc841f 0x16c5a6861b0c3a) (w 0x2a45a2812500ae 0x1cec4c680bb094a 0x83c257872f154e 0x2d3430d830681bb)) (q (w 0x188206ec20f01ba 0x27b44ae8b990b22 0x37635080dc822f 0x83e30d88011279) (w 0xb5e4b9837107ad 0x20f40a380a9041e 0x105431940dd81ba 0x377c28f877d0bee))))) (q (q (q (q (w 0xc1e2c6896911ee 0x120c39d898d0cb5 0xc1c2258885095e 0x187430d84a50cf2) (w 0x33461a43078bf6 0xb3c166816d046e 0x23d45c88e070ac2 0x12942258aa511ee)) (q (w 0x23d43d788a48627 0x31d4174880a87e3 0x2212268c7af0bb6 0x134444c87bd05d2) (w 0x1cec4c6812500ae 0x2ec1838313095e 0x51c06e861b0152 0xa4c56c82cc8627))) (q (q (w 0x1b640f3811904d2 0x1ae435e8e0713be 0x24f43d78b571722 0x186c18988ab11f6) (w 0xc4e054814701ba 0x1346054814705ad 0x370a2c8c2570599 0x96466b880117fe)) (q (w 0x1b0e11f8d108bf7 0x2a40a38801077d 0xc4c32685fb0b22 0x17ee06f84010c9a) (w 0x30d470386c311e9 0x1f1237dc64d0896 0x2634092865b00ae 0x2e4437d84af0e76)))) (q (q (q (w 0x10040a380bb077e 0x17ec18385910152 0x2ec06f864d0626 0x290a183c401028e) (w 0xba469045fb81be 0x202447b83bf12b6 0x10040a380df1abe 0x370a32dc61b0152)) (q (w 0xc4c2fd865b1012 0x462189c40101be 0x24cc35c826913be 0x6e45c88b570526) (w 0x83c49e892b11f6 0x2a40a380df1156 0x1052107c61d0c36 0x26c436483c90a5a))) (q (q (w 0x67c6ea8e028bf7 0xc1c189820f1012 0x9dc087420f81be 0x267c0b683be860f) (w 0x10ec3988a1f059e 0x192447b844b095e 0xc1c701893d0cf2 0x2ec06f84a50436)) (q (w 0x186c0548401028e 0x2dbc6e14307841e 0x83c06f83070627 0xc1e10780df19aa) (w 0x1f2c7018cd505cd 0x83c183819f02b6 0x43a0adc0bb01be 0x33dc28f8d590512)))))))) (q (q (q (q (q (q (q (w 0x10040ad84d0841f 0x15c152415b81be 0xefe0d18d22860f 0x19e2268c5710089) (w 0x37c400465b81be 0x17ee31b85fa8e17 0x1eea387c0df1011 0x1d0e02b837f047e)) (q (w 0xb3c166825702f5 0xece1d988fa8f77 0x1eee12b860b0f75 0x12bc61a86fb07d9) (w 0x39447d46fb8966 0x9645ff486b9156 0x1f1407287bc91bf 0x2446092812100ae))) (q (q (w 0x17660cf85d90525 0x256e0d182610599 0xce622e80d10671 0x25a63098615124d) (w 0x24f21b1c3631261 0x186449d499f9766 0xa544ad8278936b 0x28ae6858d589393)) (q (w 0xb3412e85a716e9 0x37c10d8ca7004e 0x2a0e0f386f294e7 0x246c49f80331031) (w 0x2a4e45488e310de 0x2afe6e089651021 0x2b0e45581e71265 0xa5c4ca8d370f49)))) (q (q (q (w 0x2b660cf8dd4932b 0x1f5c3de85610dc5 0x1b8e3e787d10fa6 0x17fa571c25d0599) (w 0x24a22ffca9d12fe 0xb324dac969136a 0xcb462d4aed9a76 0x9cc6ac853105ea)) (q (w 0x2f944b24af792fa 0x2bf63ea89770fa2 0x34c46978c03121d 0x2ca613983cb16b2) (w 0x24da59dc19f1ab5 0xb325a0c9350c26 0x6bc3ea46e78dce 0x6a4002818e9687))) (q (q (w 0x2ac64b58ab096ef 0x19a433685a30121 0x2fea5bdc2cd0512 0x142c558450d8a1a) (w 0xa4c3ac897c96fb 0x2ece13c897c9727 0x18bc301847f03ae 0x337c37a4bb78c66)) (q (w 0x2f465e8889897f7 0xa5414b81d51a61 0x33525ffcde9059a 0x9d468f4c0981be) (w 0x1ffa611c21b12fa 0x272c11b82d90c16 0x182e41b8561162a 0x25c261ec5091ab1))))) (q (q (q (q (w 0x83a4b8c14d129a 0xf4420a82590efa 0x33dc319897f0b56 0x308a107c6790a3e) (w 0x16ae06f8b9111be 0x1ed42a0837b187d 0x11543aa82e9046e 0x3ec166882b08b2)) (q (w 0x25cc5a686c5171a 0x16ac41c86190f56 0x129410d820f1066 0x209c41880bb01be) (w 0x56c41e882f1052 0x182c4d287fe86f7 0x1cd434d86970f2e 0x20ac61d84af0e76))) (q (q (w 0x20f440f8641106a 0x30f401e4541906e 0x86c16c87b512b6 0x20d22d5c15b106e) (w 0x287c58285bb1a72 0x1cbc398869b0e42 0x117416484af0e76 0x2b642d582e90ffe)) (q (w 0x37c33c85411072 0xdec41b883d1046 0x3343da454182b6 0x12ba2d5c83705b2) (w 0x9a422e82c9088e 0x1eec174897d0ffe 0x129410d85610b56 0x20dc411883d0176)))) (q (q (q (w 0xdee2a0815b06f6 0x20e441586190f55 0xdec41a8b9119ae 0x20f406f85411066) (w 0x2ec4b8840102b6 0x148c55b437b82b6 0x1eaa223c19d04b2 0x20f4400882b1462)) (q (w 0x56c1bd883b080a 0x335c6e5452381be 0x15063098405107a 0x2b442a080dd0c95) (w 0x20ec20285231072 0x37c33c815b06f6 0x253424187b481bb 0x56c05d80dd029a))) (q (q (w 0x194c163869481bb 0x287c4fa823d160a 0x1cd43988aa70d2e 0x5362b084af0e5e) (w 0x28c46bc851b1b19 0x79c0a6845908aa 0x209c2d9881f106a 0x20ec41e882f103a)) (q (w 0x65a0a6c4ef106e 0x320c2b48655058e 0xa6c1bc84550f2a 0x35e45a6896b053a) (w 0x209c3b886131696 0x101441e882f103a 0x8e40cb423d9076 0x1d8414e8c1f1906)))))) (q (q (q (q (q (w 0x2ac42f6864f06f2 0x300c6bc8b4d12d6 0x53441986150a16 0x2074413823d1072) (w 0x20ec202883d105e 0x45c255414d906e 0x53208bc99d13aa 0x208c1bd80dd0d42)) (q (w 0x258423f40dd82b6 0xb643da895b1352 0x2e220a6c8370436 0x27742578b4d0b7a) (w 0xba43ff8d7b089a 0x25c4521882b029a 0x322c41a81e71abe 0x2b640ad88391046))) (q (q (w 0x37c05d80dd04aa 0x17ea11ec401094a 0xcb42988c8b0ed2 0x357c25289b10d92) (w 0x20ac31d866a84ab 0x1ffc637844d0abe 0x322c1748835150a 0xdfc22287550f6a)) (q (w 0xfe44b98b4d171a 0x95441c8bb70c32 0x25c441b823d1066 0x2ec06f821b1abe) (w 0x8f606e815b1046 0x19b212ac70f01b9 0x18842d182c78bc2 0x19e40488509059a)))) (q (q (q (w 0x1134521882a86f7 0xdec0a682e90ffe 0x79c2028b4d088a 0x184c4b587851046) (w 0x20d411e883b1072 0x56c06f80dd1916 0x536350825515b2 0x25fc5d08b7b12f9)) (q (w 0x96465685b086f7 0x31bc2af837b033e 0x86c6458835150a 0x292a1bdc8331046) (w 0x1ffc0ef8239058a 0xa7438082e9032e 0x2ac42f285e70f6a 0x142c601848506f2))) (q (q (w 0x11141a5837b106e 0x37c6bc8b4d06e2 0x374417881d104e 0x1c8c39786c5080a) (w 0x95441c8b8d0eaa 0x53441986151046 0x1a840ad823d1076 0x34fc0c882b881bb)) (q (w 0x536414864304ee 0x20ac41d86130f55 0x129433c86491582 0x17846514239907a) (w 0x1cc434b8a1f0ca6 0x1ffc22e84af0e6a 0x30ea11ec56105d2 0x1dc430981171042))))) (q (q (q (q (w 0x15842d5823d1076 0x20e405d8239106e 0x20d40a684db107a 0x56c06f80dd18da) (w 0x20da11cc6a10802 0x9cc3da8cc306fe 0xb3c16682bb02da 0x117432487ff01e2)) (q (w 0x1eac5a684b31056 0x17fa11ec99d13aa 0xdc57b42559676 0x101441d863304aa) (w 0x1a8411e403787f2 0x8e44198619006e 0x37410d814d1072 0x374604815b107a))) (q (q (w 0x21d46f6889e806f 0x111c4bf85f906ea 0x2e4433c8cf70c82 0x9d422e809481bb) (w 0x9440b687df0fb2 0x1d0c3d882cd059e 0x1f8c3fe87f50fee 0x15c377415b806e)) (q (w 0x2c9c40a87d10592 0x8e649c88a5125a 0x34402b8bb90909 0xd2e45188130f9e) (w 0x3343de83390f65 0x28dc242437b8ac2 0x22ac3eb81e700ae 0x5cc11c834b06f6)))) (q (q (q (w 0x2d8416682cf046e 0x3745c8815b0697 0x172c33c40dd81be 0x149c149815b8c5a) (w 0x1a8406e437b8372 0x1faa06ec0df06f6 0x19043d884478d9a 0x1f6222ac67904ba)) (q (w 0x1d0c19c87b102da 0xb3c16684550fee 0x1faa22acb910fea 0x11543fe44599002) (w 0x115606f80370fc6 0x2d3439d869b068d 0x12943208aa5095e 0x2d8406f8b9101ba))) (q (q (w 0x37622a80df0cf2 0x372161cb610585 0x8fc51c40dd8d42 0x98222ac057090a) (w 0xcc40a451b842a 0x229446d8867122a 0xce440c45239272 0x1d722a0c9371262)) (q (w 0x2cc43ca875504d2 0x1ff22b4c96b171a 0x3143d887e3088e 0x28ac16682cf04ba) (w 0x1eba223c51f0c66 0x1ff43f5844b0d42 0x10ea2d5c0370fc6 0xcc3d9443b8c36))))))) (q (q (q (q (q (q (w 0x1f043e487b70b63 0x148c22a87d70f7a 0xa5414b82690356 0x1cec4c689110142) (w 0xb3c0b48aa5095e 0x16ac2dec573094a 0x19e43228037088e 0x111e35080dd01be)) (q (w 0x1cc43ec869b1ba1 0x12bc241873b0e5e 0x112c36686a10f62 0x1f8c3fe87f90fd6) (w 0x201406988988b57 0x2dfc02b81231ac6 0x2a94257873b131a 0x16ac22384a516c2))) (q (q (w 0x37406f86790c8a 0x16ac25482c3006e 0x19e432280dd006e 0x112c08b42c381be) (w 0x1fe43f586130bc6 0x16f43fe87fb0fee 0x111c16186a1006e 0x37406f86790c8a)) (q (w 0x25fc5758ab6822f 0x1e1450c86210a12 0x178c309896b0d8a 0x1fd40f3820f0ff6) (w 0x1fc43f187fd0ff2 0xb0e26d821b0fd2 0x147c319874b1455 0x2a4c1348094888f)))) (q (q (q (w 0x22a45ac86af1032 0x36d440245ab927e 0x286422e87b31026 0x16f66e186c5169a) (w 0x34402b86130d7d 0x22ac40d87d7127a 0x8dc12985ab0b7a 0x2d8425482cd0b57)) (q (w 0x12a42238b6109a6 0xdc06f84a50586 0x37608b80dd15b2 0x1ec4161c2e90fb1) (w 0x1fdc3fa87430672 0xd2c19cc7e30ffa 0x1a8401b811701ba 0x45e675847e81bb))) (q (q (w 0x16f60a48c0118f9 0x12941ff848111f1 0x1b7c2548b6109a6 0x314c06f86790c82) (w 0x21a240c0dd07f2 0x1f5440c88f901a2 0xffc2fdc93f1152 0x12a45b085ff954a)) (q (w 0x19e425286450dbe 0x3741fc8c5301be 0x52402b8dbc8c17 0x120c1b08bca8d2b) (w 0x286434d86950f62 0x184c4ce86c51442 0x1fe43fd87f503ce 0x314c01b87e30ffa))))) (q (q (q (q (w 0x182c24080dd07f2 0x1afe4b1836286c3 0x1b3635c89df1559 0x2d846e183ff0d7d) (w 0x314c240860b06c2 0x2e421b0c0dd07f2 0xdfc4ec448181be 0x1ec435080a100ae)) (q (w 0xba43fb821b1392 0x19143f5844b01ca 0x2b643fe87e30cf2 0x22400a81868c17) (w 0x48c54b822503ca 0x15c1bf823f0d2a 0x25ac3b084ef0292 0x1b1450c899d1442))) (q (q (w 0x37c240860a802b 0x2a2a044c03706c2 0x32841e282870b6e 0x1ac450f81050cae) (w 0x275c35c837306f2 0xa54050835b0242 0x344164803304d2 0x22418e87d908ba)) (q (w 0x1f9c3f187fd0fee 0xdc25287ef0fba 0xb32044c36101ba 0xe7c5ba41878892) (w 0x61c23f860f09fe 0x18cc240821b050f 0x129406f83f90c5e 0x2242b980dd06c2)))) (q (q (q (w 0x129432285fe86e7 0xf7c3ea45ff96c2 0x19e21efc9370d5e 0x37404480df0bfe) (w 0x226044857306e6 0x23cc3e287431131 0x2a9444283f111f6 0x2d843858373894a)) (q (w 0x1a8404483610672 0xd8419c8573006e 0xa1a1f8c0370112 0x18bc10d80df094a) (w 0xd8406e83f90c66 0xdc19c857307e2 0x1b7c143c08906c2 0x1504454433981ba))) (q (q (w 0xce45b083ff127e 0xa1c044836101ba 0x1fac30c8de08113 0x19e45c886450ff2) (w 0x1f8c3d887f30292 0x265206ec03701be 0x18b406282878b4e 0x94c0fb82890c5e)) (q (w 0x2cec4be82cd059e 0x11fa19cc61f1722 0x61c1b0ca9d1836 0x37419c848107e3) (w 0x37604480df0436 0x25f413480330585 0x1f8c3fe86a10f76 0x12943f787dd0fce)))))) (q (q (q (q (q (w 0xdc10d80dd0ae6 0x8fc2cf40dd8112 0x359a161c50b06fe 0x48c0708ca515ea) (w 0x25ac4ce872f1442 0x1fcc0a480570c2a 0x1f8c3fe87fb0f62 0x12943f787dd0fce)) (q (w 0x1dfc2fd40e1806e 0x26d45b084d3154a 0x129433c8b910c8a 0x22406e80e101be) (w 0x52601381c281c3 0x1f5440c80570399 0x73626983ff1152 0x1f640198c050bb5))) (q (q (w 0x1f9c3ee87ef063a 0x267451082e9063b 0x1ff43fd87f30c2a 0x37404480370fc6) (w 0x50c54940dd81c2 0x15cc06e41439032 0x16f422c40dd81c2 0x1fd43f180df0f62)) (q (w 0x386174803701ba 0x1f6418e80d10d99 0x1a5424187b0863b 0x36345108a190fee) (w 0x1864266899d0d8a 0x79c18e80e10ff2 0x1f8c3fe87f50fe6 0x38604480dd006e)))) (q (q (q (w 0x24ac49187430f99 0x307a18ec9251142 0x1f5c3e787d10ac2 0xb0c1d186948673) (w 0x120e5b080e088b3 0x234c48680331021 0x1506450892b10be 0x17441798489099d)) (q (w 0x18cc31785310bee 0xfe41a544898c82 0x7dc4bf83730912 0x37406f84a50c3e) (w 0x86c4be827501c2 0xd2e044848309a6 0x21644668033101d 0x217444f887509ba))) (q (q (w 0x25f413a897f04d2 0x22424184d30436 0x1f5c2d887bc8067 0xb0c4a389450f92) (w 0x2c5c01985230a16 0x18544b589ed0ec2 0x9a42a0834b1526 0x120c269821b12fa)) (q (w 0x15c19c40338112 0x2a4c4b58a970ec2 0x31413486330c3a 0xc7414b82930142) (w 0x8dc12c81d903aa 0xcc1a5c2cf059a 0x38404480dd09a6 0xce07085730906))))) (q (q (q (q (w 0x24d44968d331579 0x12262b08bda86e7 0xc7618e84590dc5 0x249c49185e315e5) (w 0xa5a22cc9251256 0xb3c062826114e6 0x68c317862d059a 0xd2c4be8bb30512)) (q (w 0x38406e80890436 0x137624184d30066 0xd2c16681cd0b55 0x288450c8755063a) (w 0x26743628b8d0ec2 0x13744da86bf12d6 0x38404480dd09a6 0x3842b984830066))) (q (q (w 0xdc5b087da8067 0x376c67b40898066 0xb643b140dd98a6 0x11743da80dd106e) (w 0xb2440f88350ae6 0x37641e88230ffe 0x20ac6bd8a310af5 0xb2406e86790c82)) (q (w 0x20d40f380890ffe 0xdc3ed80df103e 0x3760198823107a 0x16ec58289a31055) (w 0x1b143ca87270d36 0x20dc30d896b133a 0x20f41648839088e 0x3845b2883a81c3)))) (q (q (q (w 0x2243ff845d0592 0x1f6c06f80dd1072 0xcc411883d006e 0x9a4295897c81bb) (w 0x18745a68b3118fe 0x20d441988230436 0x12a426980df1722 0x1dfa070c0370fb6)) (q (w 0x134c070883b0c2a 0x20cc01b87db0952 0x1cbc60882ce81c3 0x20dc419861d12d6) (w 0x1ffc22e82c901c2 0x20f401b87db0112 0x38601980dd1046 0x134c2548b850a61))) (q (q (w 0xfe420984af027a 0x20ec2f0862f0c5a 0x11741648b650cae 0x1cbc3ca80890ffe) (w 0x20cc07088390e46 0x1f6c411883d01ba 0x1ec2019c0370066 0xb34174823712a2)) (q (w 0x1fd40f386c51432 0x20243fc8c8b0c26 0x37c3ed87e30ff6 0x2260198d5f006e) (w 0xb0a06ec70f0065 0x544b587f30ec2 0x18d431940158fce 0x115411283f90da6))))))))) (q (q (q (q (q (q (q (q (w 0xdfc02b847f0356 0x1fec309801481c3 0x112406e87f901c2 0xba409e82370f62) (w 0x1f6c10d82cf059a 0x2d8404487f70fc6 0x8fc01e4015806e 0x186c22688f68113)) (q (w 0x290c69080e18876 0x2d5c40541cd81be 0x218c479431d96da 0x9a45cd81e70697) (w 0xc74050811d052a 0x5433c863b1ac6 0xcc645899d1442 0x2262209c0dd01be))) (q (q (w 0x201445383b91486 0x104c421889d112a 0x5406e80df039a 0x294206ec6a10066) (w 0x18ec415844d1af6 0x186c4ce87270cf2 0x1ffc41188091072 0x37406f8033002a)) (q (w 0x347451a87de802b 0x31b4321827706f6 0xdfc30d86228067 0xb340b682370f62) (w 0x83c3fb87f9059e 0x129401987e90fe2 0x5463687f50436 0x37601b87fd01be)))) (q (q (q (w 0x186c5a686c71731 0x158406e87d908ba 0xcc3fc820f0fee 0x129410d8c6d0fea) (w 0x1fc43f4801501be 0x2bda019c0370ffa 0x73612a80dd8dce 0x86c3fd80330f96)) (q (w 0x2a5a019c015006e 0x1f5405080571b86 0x25fc22384a91aae 0x382107cb6f119e) (w 0x2d8469086790c92 0x23d2070c0df002a 0x245449a88150772 0x23ea1bdc8db10ce))) (q (q (w 0x247c49e881b0772 0xdec42d887311ce 0x2d341fc862f0bc2 0x19e43248aa50696) (w 0x31b42528b6101c2 0xf7a070c0df002a 0x3846e18b610ae6 0x540198b6f041e)) (q (w 0x18cc39e40e181be 0xa540eb82d3018a 0x30e469f8c7b1a56 0xcc070821b04ee) (w 0x86c0e641d7802a 0x23e2107c015039b 0x24ec40c83b91042 0x238c437891b136a))))) (q (q (q (q (w 0x37c5b081d7041e 0x1a840708033002a 0x1fe4309845a8067 0x8dc3d8805716de) (w 0x38616782cd02da 0x347451a85d90fbd 0x1fda0ebc64304ee 0x178c309885b01f6)) (q (w 0x1f6422e81d70ff2 0x86c63687f501c2 0x187c00a80df094a 0x38601b87fd0066) (w 0x382075c3ab01d5 0x187c18940e18d42 0x3ee06f80150066 0x1924552877f0065))) (q (q (w 0x540708b61094a 0x140a019c65b01f6 0x1c4a070c1b903b2 0x1c2439c873f08ba) (w 0x88a07dc9d30e5a 0x203c70041b9937a 0x2bf41bf871483af 0x25ac3c28b4d12e6)) (q (w 0x187c1ff820f936a 0xb340f98d508627 0xdee4bb8b148697 0x5460486a10065) (w 0x8f61ff823c8067 0x534223883b1462 0x8f441d43b9907a 0xee441982550c32)))) (q (q (q (w 0x53441c883d0436 0xcc00a80370fb6 0x134c3ff845d0bde 0x1f6c0a6883d16c2) (w 0x33540198015006e 0x5401b87db0ae6 0xebc00ac03301be 0x31cc2fb84148067)) (q (w 0xde5c88c5319ee 0x2a941a38ca517f5 0x2a946528b4d094a 0xcc2ef814d894a) (w 0xdc5c886790c82 0x248a11ec4a501be 0x25fc0fb43478c3a 0x200c13a861f0773))) (q (q (w 0x8f600a823d0436 0x8f40a6c8010299 0x37c5c883af0bbe 0x15aa11ecad1002a) (w 0xca41928af90a8a 0x314c67b83d1082a 0x10ee1708c888827 0x1c240c282d50119)) (q (w 0x3294322853710a6 0x19145528ab509de 0x5406f86790826 0x8f41d785df094a) (w 0x31cc557408d802a 0x32220c2cc5319ee 0xb5621d836705be 0x370c652897306e2)))))) (q (q (q (q (q (w 0x541d785df156a 0x8f406f808d030a 0x184c4cf408d894a 0x2dc16a44138d5e) (w 0x18b42d382d5932a 0x2ecc166828901be 0x5410d880315a2 0x1a2c22e8bca8877)) (q (w 0xb541b88a2712e6 0xebc21d89b50bbe 0x8f400a80df0436 0x15845fe408d811a) (w 0x167c6b4834e847b 0x1f3c40982c9047e 0xb564518933125a 0x79c5258b15130d))) (q (q (w 0x10ee20087f6869f 0x24b43e7837f05a9 0x1ecc1bf881485ab 0xb2458288f488ab) (w 0xdfc452445b8f2e 0x120e22a845b0f7a 0x116c3d9823f1029 0x229222dc69b069e)) (q (w 0x120c22d87bd1b4e 0x9fc370445b8d36 0xabc11085630396 0x16742cf83a90562) (w 0x1acc06d823f06fe 0x2b0c47d881b1272 0x116c48f88ab0fae 0x1c8434b8a1f05aa)))) (q (q (q (w 0x1cd43988a190d36 0x16cc37d873b0e5e 0x32da0e5c4a5154a 0x1cc434b8a1f08b6) (w 0x2acc258873b0e6a 0xa54149812d09fe 0x1e9c664862f0b96 0x190455281cb07f2)) (q (w 0x5425282cf0cb6 0x177c04680df1722 0x2e440a641cb8066 0xcc2ef81cb01be) (w 0x72e30e8924829b 0x1f8a1d4c61d1021 0x18745a6445b8802 0x120e4bb845508ba))) (q (q (w 0x72c1d485611395 0x120c4b984a9868e 0x24e430e831e8907 0x2292269c7d71256) (w 0x120c3de88a30d86 0x312c1a3448389a6 0x1e843ca869b12d6 0x129c22a82c90cae)) (q (w 0x137620087d8894f 0x129c2548a2708ba 0x1e9c22d862f0bc2 0x2342ef848307f2) (w 0x86c019880304d2 0x129e2408015029a 0x177c2528ca50905 0x205411f834e8907))))) (q (q (q (q (w 0x8f21a7c7b31026 0x228c45288a9047e 0x120a11ec7e30f7a 0x534019808d094e) (w 0x2cac044414d8902 0x195c49a87d30bc2 0x287c69082c90c36 0x2a945a684af0e62)) (q (w 0x186c49e4481894a 0x12945528b4d0902 0x12945528b4d1bfe 0x213420087ea8903) (w 0x2acc096829504d2 0x1e7c34d89d50962 0x177c16486570f42 0x11fc27f84dd08b6))) (q (q (w 0x332431785e1030e 0x37c24083f90f4e 0x53416785df002a 0x1294552821b011a) (w 0x370c4b544818066 0x3294241c4af0e5e 0x19e43228aa50902 0x177c0a680df094a)) (q (w 0xb0c3d844818066 0x255c4ac8697080a 0x26d4107867507be 0x129410d848107e2) (w 0xcc2ef814d011a 0xb0e0c38d58841f 0xf7e3d980891029 0x312c58285b71269)))) (q (q (q (w 0x1a5c50f82d50cae 0x1cec39a87310d36 0x11741648b4d095e 0x1f5c044893885ab) (w 0x1ef404488a4880b 0x2261ef840505aa 0x12c41bf84010f61 0xb2432b879f13aa)) (q (w 0x1e9c21d84dd08ba 0xfe431785e108b6 0x86c16185090112 0x234019820f0bbe) (w 0x117422a4089829a 0xd3a16acb4d12e6 0x122432c434f88aa 0xd3c1648657096a))) (q (q (w 0x1cd43988697143e 0x2d0420984af0e76 0x8f62ef823d05aa 0x24e41bf86131af1) (w 0x8f43eb893f127a 0x12940448ca50bbe 0x2340a68033041e 0x25cc1f687d68067)) (q (w 0x7044f3408985aa 0x2dc02e408d9912 0x5362f18c0280bb 0x32f400a8cfd0065) (w 0x2dc56d4033802a 0x8f60c78506841f 0xd3e12a8c6d0309 0x284384871910a5))))))) (q (q (q (q (q (q (w 0xd3c65280b707bf 0x19240ab8aa502ba 0xcc5b7813d0cf2 0x5410d84a501be) (w 0x34b41348dc487db 0x355c14a891911de 0x1dbc6e1897f07da 0xd3c65284af0e5e)) (q (w 0x4f410d8b6f02ba 0x37c33c8649154a 0x540ab84a50066 0xa6415a813a8827) (w 0x10ba22ec1c10042 0x122c007442f86a6 0x120631b877c801f 0x276a253c4a319f5))) (q (q (w 0x2cc64b44a98436 0xbde17b8c2a8167 0x2c4a25ac49f15b9 0x128c3a844dd921e) (w 0xe7624e839c8a47 0x176a2a0c48d0d65 0x125407144918922 0x15166af83be81c7)) (q (w 0x2e7a2b9c2ef10e1 0x186c3a0459d85de 0xbae30d82ea8b57 0x307a173c19f05cd) (w 0xbbc5cb45b18d02 0x16f62468d8e8b6f 0x2cea268c63909a1 0x18f46a345d19abe)))) (q (q (q (w 0x176e17a8d9a8bb3 0x33122c0c1a50b01 0x13b430445df8c36 0xf6342803c8bdf) (w 0x1bc22fdcda50de1 0x123c55c45ff9b2e 0x12362468718891f 0x353a304c61b15f5)) (q (w 0x133410e460b8c7a 0x186654e8db0843b 0xdca1a6c1a50699 0x12545e443738c2a) (w 0x176e17685da8c2b 0x177a1ddc19f0775 0x19dc22e44938926 0x125624a8bbe88bb))) (q (q (w 0x9561a7844704a9 0x21721a7c413059d 0x2a6c2ab82b909d6 0x161c12c81c28827) (w 0xa5415a813b059a 0xfb432d8447852e 0x86c06f8033069e 0xf7a1a7c2cf002a)) (q (w 0xf7e05b80b30802 0x249209dc0630275 0x2bf21b9c93706e6 0x329404443ed86fe) (w 0x4f406e8e03094a 0x2dbc0ae816102ae 0x86c06f8015069e 0x3ec39e40898066))))) (q (q (q (q (w 0xb340708c250382 0x32942578731143e 0x2dbc26d815d027a 0x55c3248aa50c8e) (w 0x15843e740dd894a 0x3ee2cf859b06fe 0x1924552813d07bd 0x37c0198b6f02ae)) (q (w 0xf7e00a865b094a 0x1cd434b80fb0e59 0x26ea07dc4af080a 0x18bc30782f9073e) (w 0xb3411b80fb07f2 0xa5c22e827309fe 0xb0c28483df052a 0x136c0b0813d01ba))) (q (q (w 0x37c1a78b6f0c8e 0x196c3248aa50436 0x129400a81570066 0x3024019c2cf0112) (w 0x7e40bf82b88113 0x18f468e85d9042a 0x3ee1bf8cf281bb 0x2d344b9899b08aa)) (q (w 0x75c308889e869f 0x160a1efc375168e 0x120c5e886f303ce 0x6ac0ea8bb309de) (w 0x129410d844908fe 0xdb2202c2371b86 0xa5414984ff025a 0x2d342228b7b12fa)))) (q (q (q (w 0x96404883df0b4e 0x196c31d840512fe 0x370c04480df0436 0x32940b08157027a) (w 0xb34252801502ba 0xcc06f8c8b0066 0xd3e521834e87bf 0x11b43348c17199d)) (q (w 0xb3a202c1a70c76 0x32ec20a43df87be 0x2f4c5db81b70c02 0x12940cf8ad908fe) (w 0xdba22acd5f02ba 0x105222ec36d1542 0x120e31686330c02 0x12bc25980fb1335))) (q (q (w 0x13c11286db13aa 0x290c24184ff08ba 0x12941a78d210412 0x136c0ae8161075e) (w 0x8dc23f81ab1abe 0x22422a8bb3059a 0xf7c00a821b01be 0x186c3e940fb8066)) (q (w 0x1b4c3b0859f06fe 0x32dc0f386f30442 0x116c21d8cc90a12 0x6ac166823701f6) (w 0x5740b084a508fe 0xcc04483df1abe 0x5840c38c8b002a 0x357c00a80df0436)))))) (q (q (q (q (q (w 0xb3c09e803307be 0x3ee30b87d48113 0xcc06f88090111 0xf7e2b089028113) (w 0x195222ac16514dd 0x287c22f86210da2 0x2e345b2829b12ba 0x178c1648b4b13da)) (q (w 0x182434b8d2488b7 0x2a9438987950f3a 0x240c33c864911d6 0x242c10d894118da) (w 0x116c44d81611212 0x2894652890b120e 0x24240ae87ed10aa 0x2240ab880d1192))) (q (q (w 0x594044890502ca 0x17ac14e8d288907 0x189c2cd859f0bda 0x190447545838c42) (w 0xb242b087970ad2 0x215a2b4c6c50d36 0x13544af8503004e 0x14244aa85691206)) (q (w 0x27b434b895d0b06 0x120c5b7889b029e 0x203410d89051282 0x23240b087c702ae) (w 0x289442a87ed1212 0x594485815d194a 0x111c33c44838112 0x111e044821b08aa)))) (q (q (q (w 0x29c413482050555 0x188432a8ad112fa 0xa6c34d846108be 0x1b145b287850f2a) (w 0x226c16487231696 0x203410d8901088e 0x5743f688c902ae 0x242c48385e310aa)) (q (w 0x278a102c08902ca 0x355a223ca47158a 0x1c5c68980a112fe 0x23ac55283a7088e) (w 0x23fc63686491206 0x19e448589070bc6 0x8dc4bf8ab6888f 0x1884525850908ab))) (q (q (w 0x79c65586c50f0a 0x22448585e31206 0x191460e88ea89ab 0x111c44d82c909aa) (w 0x55c40682050cf2 0x59448589070bc6 0x329451289090112 0x120c044816502ba)) (q (w 0x36c40088ea840b 0x226c0f382c90af6 0x8145c88b6f1206 0x28940ab880d1216) (w 0x65a102c08902ca 0x322c38089030ac6 0xdf414d829d0bca 0x167c558862106ee))))) (q (q (q (q (w 0x23f442a88c90b36 0x19d434b89ed12ba 0x1bcc0d58502888f 0x322c48184db03ce) (w 0x226c223850912aa 0x86c482894119aa 0x1fb448481610f8e 0x594483815d194a)) (q (w 0x2b446b944838112 0x18f41df8d1d09ab 0x28458682b0877f 0x290c4758d1301b6) (w 0x1b144f6869b141a 0x240c1df889b03ce 0x203410d84831916 0x5746528a2502ae))) (q (q (w 0x20240448165040a 0x15c2054205840a 0x102e10d87c71282 0x2eea241c13d02e6) (w 0xfd402d80590756 0x2a428a812507e6 0x32943f68c030c42 0x1e1442a89091192)) (q (w 0x2834362898d12d6 0x1b644c6848313da 0x178c09e86750d8a 0x49202dc0891212) (w 0x9bc05086e516c6 0xeac134827d052a 0x1b144c68c610b86 0x344a137c9ed0ee6)))) (q (q (q (w 0x19e46ab86490142 0x25fc13784cd1202 0x215447f88c90546 0x27b45068089120e) (w 0xe941358a7084fb 0x31842e185650ace 0x1d5c2f184cd18de 0xe964f687730cea)) (q (w 0x6ac55b82370de5 0xe94480850312fe 0x142413e889b03ce 0x32ac4b687850c42) (w 0x2154464890309b6 0x22448589070bc6 0x1fb418387c684fb 0x13ec406816902da))) (q (q (w 0x226c32288eb074e 0x4f413e8c6d0cf2 0x22448589070bc6 0x2841f0862484fb) (w 0x15c4f68a970ee6 0x9f465281730f8e 0x241448485e3027a 0x20b4485890700b6)) (q (w 0x16e04482051b86 0x3443f689c11019 0x30c43fe427d8152 0x1dc45f285e300ae) (w 0x1f443c58836860f 0x117c16544838fee 0x1c4c14d865508c2 0x1f6c41e87ff0ac2)))))))) (q (q (q (q (q (w 0xb2e40e8827106a 0x1f6422fc0571861 0x40c32a44618f66 0x1fd2081c5610e26) (w 0x291227dc7cf08be 0x40c45588fb0c92 0x118406880d309f6 0x120c28a82cb1242)) (q (w 0xc1c4b6862103a2 0x1e143ca898d09c2 0x40e6e1896b0d8a 0x1ffc22d8c6d1045) (w 0x207441387db107a 0x1f3422f87f28597 0x31b4648889888b7 0x118406980d10a2b))) (q (q (w 0x263424182cb1242 0x40e6e181030d8a 0x20e43e9845f0ff1 0x40e6e181030597) (w 0x20ec3ea845f0ff5 0x40c2b2cdc308bf 0x9a415f8c8e8207 0x77406780d10fd6)) (q (w 0x88c49087a30b8a 0x1b644c6877307c2 0x19d436289ed152e 0x1ec42f18057047e) (w 0x1f6c3fc87fd0fee 0x159408184030fb2 0x29f433c41039b86 0x2a141d28c611046)))) (q (q (q (w 0x20d4413881d1066 0x2940558188857f 0x2adc1fa82370de6 0x14044bf81ab0602) (w 0x136c41a82bf0a06 0x142427089ed141a 0x25ac3c2862103a2 0x25b414d883d104e)) (q (w 0x19142dd882a8313 0x62463686791046 0x1b1434d896b0f2a 0x1ffc41e8b8d148e) (w 0x62c13741898fb6 0x1dcc63085c305b6 0x47411241d193da 0xc0455b83f5046e))) (q (q (w 0x140c280897f0356 0x136c27d84cd08b6 0x27b450686750db2 0x1454362898d1242) (w 0x248406980d103a2 0x1884284818908c2 0xc1c3c2898d12da 0x1fca08ec96b0d8a)) (q (w 0x23c449588110a76 0x370c08e4189952a 0x40e6e182cb0206 0x34464786490575) (w 0x248413487eb019e 0x1c9c3b985c50f0e 0x26744f683e11442 0x1ec402b85e3152e))))) (q (w 0x1f6c3fc87fd0806 0x370c08184030fb2 0x5c40bc817708be 0x81409e8dc300b6) (w 0xb7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(2,1026919682631073927),(4,9664774160),(6,11677712430),(7,123160269013145),(8,76473450479740094625972418),(9,9335178538109449797784),(10,7121154851568265969711),(13,8486475161390424465556),(16,127008760782983),(25,9298028278252951027759),(26,626472622208523650349191823532),(27,623997044398305783556949655704),(28,15571148935),(29,864776896872423515),(30,279805884528897659532103385105),(32,136123913954124955811270482328714163101705),(34,75566571647587284057178284),(36,4787228084062259559890915496788112),(45,5111781311527909805788096759578671),(46,999887088877969543),(59,7711639835105849180297),(61,864776896871931935),(64,9335174030110903369933),(66,309514329630138465305336471574),(67,1427417853829747061374971475163858286068056081),(68,869265103337013295),(69,1540294300586934294),(70,15503736991),(72,1139548710609158337),(73,8458049558437021455910275148619795),(74,30077393990493604079106654346311622685),(88,999886538719502471),(89,10671546392),(99,9335178538108107268248),(101,864774697848676383),(102,279807093454717274161278091281),(107,703177750965524787600633831443),(110,626472622208496606211439206574),(111,1004373092158128175),(112,127008761061545),(113,12765628834200420605963),(115,5111781311226121239412233716981960),(116,1338782645162543749576811622776838),(117,19109478061790490260702599091396362246),(125,136349106495504),(126,132507057856705),(133,6641548528797816651916),(135,801736402459148440),(139,8929061900173704495238),(140,94904624852840169098043423),(141,1026919682966642856),(143,103668857163972541377855502),(152,107213055254623),(157,999886538786652295),(161,623996740063539188497021026335),(164,1035937327380496551),(166,37783396492999085888618584),(167,1909594969401598046),(173,1121529913449103539),(175,1135041812513890484),(181,1094498417932353582),(191,42041866003513378390705030607846908076),(194,76171514199766513923915928),(195,1080970025589129360),(196,343042845583210642551431846169489984765983),(198,29922832695026112912244742),(199,13020487814),(200,13020520582),(201,138005152481459),(202,1859718),(203,14905419600110310195234),(204,13020536966),(205,13020602502),(212,107214464712872),(214,9335178530411660140717),(215,225322920576877649162462814225),(216,1540294300586934342),(217,1324114368224616454),(220,232747236229669978938445873166),(221,111225898316026437949849648),(225,1035923583082487942),(229,131956831346800),(230,76171514204267911977590831),(231,76473745596113478644990146),(233,130870057148278909912268808),(235,810742502202245148),(246,190773858320478),(251,810746350761476216),(252,128654538801323),(253,128655344107691),(254,1103505066894467201),(255,15571148995),(256,12802450232314786193422),(257,72846488287706254392131736),(258,614085361989705607680820494383),(260,136904701657289),(261,1589426),(263,10738720903),(268,124806650757288),(270,2535600816706752625042970483589167),(280,136354408104026),(284,343044507442723927354699666677722037739551),(286,1040455772025667718),(288,8633945489401927565418),(292,96218610016398),(298,5111783787408689492468575436759214),(301,136905372278929),(305,1080969475564880016),(306,1121528814205984976),(312,316948316947827720629382275097),(316,133053390684339),(318,67705786182388970160349207),(321,47524647472956074956047890093449797664),(322,10551960966121102974990),(323,4908939881611055290615175746797718),(325,9335151512112900833489),(338,34759975017676365386424334),(339,9298244509318241714379),(340,139104932790453),(353,623997044361407792357578227856),(355,139104060407925),(362,39880004286011067400335031400189853728),(363,4503011880327618661835269900328982),(364,8855148803289835233310),(366,1135044561695826115),(371,1135044011537260713),(372,12953297041),(373,4243165518151660650518),(379,9298244509318174744777),(390,2454463750953809599534918059819040),(392,8486502187386436911298),(393,343044839871526269324129324919635174998048),(394,16980467937),(396,76473745654671269990965456),(398,708167594684214036332414230550),(399,316948317538137043439995584529),(400,16980533473),(401,75566534722570091492491406),(404,16711819465),(405,936859786657513607),(411,1486237360156401674),(412,61149599567608196705190767746540240912),(415,9187505493132019638466),(417,128657491853515),(418,1801471740275482642),(419,128658296463466),(421,623997346519053198423362068653),(422,76473782548136324712734877),(423,344405636666944485330102493782424739840032),(427,1139543211977171160),(429,38689980082625488284237846),(432,76171514204273412018749620),(433,6369300612288459074867893543829551),(441,7505115550093248009750285254524978),(442,981883686357368922),(445,61149356153906950567452909233089814576),(450,13208620922791976034402),(458,68917073752787108832157841),(459,138554572284001),(460,8892357587952331268290),(461,96768768532615),(462,1085491220019667089),(463,1080987070167130256),(465,8855491099955487432747),(468,126454307151900),(471,12953313437),(473,708177872841491411418101317646),(474,16242155731),(475,12654997923100174729266),(476,8892199937224146747512),(477,1139547610426065065),(478,7545972485668620737230982064013362),(479,42041866003515495523689010586661011552),(480,139104932921525),(481,111834825765744304433283122),(483,626470506366924346622926667952),(484,1126033512673779925),(485,1080962878159519856),(491,4503209953756993634966922498138134),(492,125356406571176),(494,76473745654662473696542925),(495,8634085101539662078048),(499,316948316836989597764506853398),(502,511826555561595491127575596423879850655825),(504,5111783787408652625986082393407632),(509,136905507012789),(514,9335137989217176010933),(517,50184158164667881678613013147335000095),(519,9335174030106943537182),(521,75566534713545298575442088),(525,9298249016216605442267),(526,1116976278457802775),(527,316948316836935554568978350097),(532,111829992263927382047080498),(535,128657693171867),(539,1572959),(541,1080947480969617497),(544,76473708680108981215412381),(547,1551053124335824361627788121068346928629742760537272557585),(548,1080963428250927248),(551,1085496717578076284),(554,9298244509318241591345),(555,123314123386407213708361757),(556,63143441566239147381290725659529494588),(558,72543814318131854089257102),(560,25923029200631035869800830563298566172),(561,42041906575762947783960424717118472348),(566,9335079443522806939842),(567,626466576841461225469628711106),(570,8412728729037172129949),(572,616563056637872157411526312093),(574,9335079443521531822237),(575,133053390684326),(576,138005018714313),(577,5801363405621413057337050853138464),(578,106389641527148872540094481),(580,73148645725928042867335277),(582,316947410253454002462004609046),(583,871584749912737490003191660561),(584,10551974491763392094230),(585,4243192539750364233750),(586,4929100956766594824765854548615199),(595,132504641331335),(596,1080969473349263407),(602,129207314727054),(612,76473745672688417816322242),(615,619037123143232545580559614108),(616,76473450479738993033724076),(617,41875550215025670521077705399088119840),(618,8892339555959487955040),(619,9335137990867651600585),(620,16242229475),(621,16242262243),(622,8486371567602402451558),(624,13872528070710259392600),(626,127003861852295),(632,11879653526),(637,38883002159533965630667018436090265631),(646,9335178535360402374833),(648,8855274904080005603375),(649,10589300351865197027342),(651,122608499892383),(652,76473745654666871675953346),(653,8855504605810728960144),(654,11946672280),(656,41377109994087748048263459373711950018),(657,114362498277535),(663,1117024664621465768),(664,1080992019110232232),(665,1117020816129196200),(666,1117024664621220008),(668,9224471048770289459378),(672,12765583798204147130397),(674,9335178534260957520045),(678,14631510227),(684,1062978720112394410),(685,1126029113016328365),(686,619042563936641631817901113514),(692,2709845455892415398506968752828428327647043613),(693,1121528813870399686),(694,626472923923402159352547131552),(695,1139548160987594933),(697,126458535739597),(698,9224457533572756496557),(699,810742502202146832),(701,38689980082640883326205978),(704,626472924403008482675168485530),(705,281390219170923247352733849943014879452916979635265553),(706,9187573055923462873301),(707,1171591),(708,999887088878010513),(709,76171551088751611135492266),(712,12953395345),(716,13688060625574446301264),(718,1058472371169132749),(720,1630397080600928354),(725,4243165518152600174618),(728,13577348635934797389872),(730,37783322706010695080042525),(731,126458938482893),(733,63145348290971402350547985950191345693),(734,106390084321065885076029457),(742,104575551798932480008347677),(744,1121529364297031849),(746,122059079401547),(748,9335169527061367185588),(749,9187564041576979701936),(759,614092315121309640780722897090),(760,8265136760399987286172),(761,75264524628587072376348825),(765,75264044972703261656326239),(767,75264044972703261656227935),(773,626472622208523650349191823537),(774,1117027414004367540),(775,1135041812513849524),(778,86441553675605619815735313),(780,76171514204273412018692263),(814,15680781871742624333872),(817,9335174027911947329752),(825,111829918476951087208980562),(826,233105055989854),(835,14351864145614343323654),(836,1035949973643051142),(837,9298275989428407902297),(838,76473708765686722400313523),(839,129660319644891343849947155),(840,14942159955973048975366),(841,15089733908562725388294),(843,3481969),(844,134705208270944),(845,3547451),(846,623997044324487282064988283088),(847,1359895),(848,1581089),(849,3481873),(850,3514641),(851,3547409),(852,14315123789751604543522),(853,14499591230488700059682),(854,3449113),(855,9298275991627162722397),(858,3547421),(859,3023135),(864,38689980082658477660061722),(866,237503102500958),(868,139104933011672),(870,86745039725285669549088794),(871,114852675792881974466011165),(876,3481903),(878,316946806048744545341571121166),(880,34458075442046894512341010),(885,3350841),(886,86447493964104248681259039),(887,32340979549718945017839630),(888,1835103),(889,38689980082634285451132966),(891,1139547611231781084),(892,67404514305009850864844948),(894,2974049),(895,564568668182813988854263464093),(896,14942313105852063088706),(897,130307833077937),(898,15436136550),(899,15052993570294320398402),(900,16241442930),(902,9224430507026720178350),(910,3514711),(912,3383643),(913,1860057022566555742),(915,3514715),(917,12618253054838561243218),(918,16107225200),(921,1126020315916615837),(923,1013431976244936864),(924,10470080540),(926,16644096120),(927,15704572010),(930,36574286196931022469922886),(931,35063091988392191936053318),(932,1053944579131490446),(934,35666558620858101717475342),(935,616566986015765833424005963970),(937,1661887643309064234),(938,3416427),(939,3481963),(940,12953395367),(941,1058448728514674830),(943,1876102),(946,3088753),(947,1117015864567865390),(948,15705358563),(949,13023964328121953026096),(953,3449203),(960,16711983320),(961,136355079839911),(963,12765709898993713274909),(964,1458311),(967,8634076145473738555534),(968,129207382008018),(969,35666669382414827944198170),(971,94905289007702009469853725),(972,2213875024314985848857),(973,626472622171585122908373622984),(977,10551947455322220896270),(978,8929260061855977750662),(979,1134990677303369817),(980,9298240006267967594700),(982,1135039063264878779),(983,316941969976585272186514964511),(988,106664641618063),(993,15503999111),(997,133603213426840),(1007,810742502202212376),(1024,16309272795),(1025,1035934029114097823),(1028,16980533470),(1040,14899962043),(1055,1053944579131293831),(1056,15503581334),(1058,12483346490),(1060,1026944424327389378),(1061,8412584591307564245134),(1062,11585118278274758623261),(1063,13087662239),(1065,14630830170),(1067,15033483360),(1069,316950433342874388617702916188),(1070,1026919683100868776),(1072,10551947470165694996505),(1074,9261274451721691979819),(1076,132505111232617),(1077,9298140900131283918875),(1078,2089335797133173826439968242941962),(1082,1135006073687965820),(1083,4503209953756993634966922498138137),(1085,76473782561663619088154780),(1089,128108541304966),(1103,837768498281513018),(1127,1876088),(1130,108203214805083494590242854),(1131,1058468520529338522),(1142,75567051298966944991264936),(1161,1053941280395296874),(1168,708147646965468530584932573210),(1184,8264925050529462878257),(1185,864786795631353905),(1186,1612353544764842051),(1188,1026942225639678146),(1189,122059348320398),(1191,38689980082640883326271514),(1192,11142049619144025038865),(1193,3383583),(1194,9150621011627119288416),(1198,3449209),(1202,13872496542763753201752),(1203,711652313672720417),(1204,133056342990967),(1205,227057742037086),(1207,1085489020191482032),(1209,38689980096170375852458016),(1210,2892091),(1211,8855473062466563088465),(1212,3481959),(1213,38689869460746878073749542),(1214,126455783997608),(1215,16174817453),(1216,1121530463808970968),(1217,626473226154857061359633563802),(1218,68916963049800270660255886),(1220,202868486226014),(1221,1026937277300359313),(1222,3547423),(1223,567632530902230831973812924580925016522794),(1224,16308986006),(1225,11745304711),(1227,1661854653933240358),(1228,137451504222235),(1230,235304079245406),(1232,1292559484488859662),(1235,137454793089219),(1237,16644882551),(1238,127007552954503),(1239,10551947470165694996494),(1240,139104933011688),(1241,11142315338119512449038),(1242,136355684073591),(1243,13020586118),(1244,16980336735),(1245,8634076145474074149062),(1247,1013397337400262751),(1248,88521223381088),(1249,995401079087431770),(1250,1139543212648366288),(1251,127558852821167),(1254,132506252411040),(1255,1121530463808848073),(1256,999895335282401434),(1257,16912531580),(1258,3514721),(1263,3416379),(1264,2580767),(1266,1572998),(1267,13020479647),(1268,8412728729038447321282),(1269,9335079445721628819616),(1270,230906032734302),(1271,14056963983500848717912),(1272,9335079445720152416409),(1273,9335079445721964413122),(1275,139102919434394),(1276,11946606631),(1277,1117027412326547608),(1278,111063963394207),(1279,123709286916288),(1280,138549069316191),(1281,132506252296390),(1282,954875284611940486),(1283,1126021967399051459),(1284,1414228693312036890),(1285,139105000005852),(1286,3449175),(1287,1292596321081557014),(1288,292182262275052915202862563350),(1289,3383639),(1290,37783285803524145908793424),(1291,9298244509318241714380),(1292,3547439),(1293,127005539819670),(1294,2892119),(1295,3416445),(1296,3514655),(1297,1121529912374952103),(1298,136354475204704),(1299,38689980096170376120893472),(1300,9298028306845622304814),(1301,1135044011537268886),(1302,16980590821),(1303,136351925067834),(1304,136350046019614),(1305,123705863954527),(1306,1126006022265520301),(1309,1785951),(1310,96217939001494),(1311,16241918071),(1312,16174817455),(1313,16980361435),(1314,2048225),(1315,3416411),(1316,1008928377019531360),(1317,15975150616248928559146),(1318,1134993976173994014),(1319,136352327803005),(1321,9298028305192797995054),(1322,136352327802993),(1323,138555109933185),(1324,1117015863494451230),(1325,136354475286641),(1326,1089990967194968094),(1327,136354475802753),(1328,15101075609),(1329,95668115595310),(1330,67103057725954976705020038),(1331,126458401448070),(1332,15369224287),(1333,68917073707744515891708064),(1334,75566866745944070878543968),(1338,127558852591791),(1339,13087522911),(1340,127005338452110),(1341,1085489569477017735),(1342,1130506321411072030),(1343,15503745190),(1344,136350046027871),(1345,316948317316762584512461135910),(1346,8929278060856559296542),(1347,8634085096041432768608),(1348,8265123215508995563547),(1350,232747236229651964539936358414),(1351,1085495067505434797),(1352,114362766712991),(1354,8486340030308973068315),(1355,38689980082625488284205070),(1356,136355549806721),(1357,137451504312490),(1358,2040037),(1359,9187505490381696663647),(1361,72543814318141199938093198),(1362,1135030266030686301),(1364,309521584070648513799190675530),(1365,1040453573673074823),(1366,94905289007684416478355482),(1367,1103505068572344472),(1368,38690090871215908245405752),(1371,9298244509318241452204),(1373,8117346603139205382289),(1375,7626810005901326202649757012918300),(1377,9298212957725321977899),(1378,3416435),(1379,128655813886123),(1380,999913478230827143),(1381,14020628948305098670140),(1382,96218677100679),(1383,128657693294795),(1384,16174817449),(1385,9150639005139001606187),(1386,1085492868750647490),(1387,106114483224721),(1389,87971601760391),(1391,1139543212648317098),(1392,13651694061332678328370),(1393,16174817425),(1394,111225898279992692725645329),(1395,1117027414004408500),(1396,8264852992934283698191),(1398,1026926830463377553),(1399,96218677321870),(1400,16443654355),(1403,623997044361407791257663946920),(1404,1085497268072218825),(1407,1121528814205796553),(1408,132506252443864),(1409,10671480878),(1410,14020088508102268911676),(1411,12886204559),(1412,67103463612887336456732814),(1413,999913479774462087),(1415,2048095),(1416,1126029663980224636),(1418,13577366650333239574576),(1419,3449191),(1420,8412728729038447247554),(1421,1026942225639629000),(1422,1008911880251637793),(1423,74962293209726508034818248),(1424,68010268698597898235125790),(1425,9187505493132019597506),(1426,13490512064),(1427,8855274911783164182555),(1428,343045836833112708385837363800924930949208),(1430,108203214796074095909085222),(1431,76170628670473784838586524),(1432,316948317316762585062955171887),(1433,1089968428347703312),(1434,138553499058305),(1435,4929190102657770195420293478498458),(1436,139104060407995),(1438,139104597319899),(1439,136904701575337),(1441,41208988833448432568378565383573209119),(1442,1288047087694594073),(1443,1089970077414260850),(1444,2842911),(1446,38689980096170376120959008),(1447,16309379297),(1448,4612217496515839148106),(1449,8486502187386302218374),(1450,15503736999),(1451,10551947470165694996502),(1452,1116991675178483832),(1453,13356005721448725102666),(1454,1121528813870252208),(1455,132506252296327),(1456,12953297049),(1459,8929093425371431690354),(1460,68915929924028158407221423),(1461,316941969755170267668999782422),(1462,86441664356061815668711446),(1463,16309272763),(1464,1067475719784079514),(1465,12765709902292852490266),(1466,67103057725954977309114512),(1467,1026919682631073959),(1468,16779059419),(1470,316949224417041257691215495224),(1472,106664440488106),(1473,132506655146153),(1475,1035925232752582790),(1477,316948316837133727796056809494),(1478,228707009478750),(1479,316950433342788809778146836509),(1480,16309379294),(1481,126456790663342),(1482,139104932831445),(1485,38689980082640332966412314),(1486,11342651527),(1488,810742502202261534),(1489,105565197271208),(1490,1139543210835968173),(1491,139104932790485),(1492,97867676196999),(1493,13577744960948678787176),(1494,122059750981767),(1495,16309297371),(1496,316950433453550339013898362909),(1497,8929260061856380600488),(1498,1094503917571063974),(1502,1139531114798727325),(1504,129207314808974),(1505,579425459811522077639044563138),(1506,837765749569536142),(1507,13208413754460270772294),(1510,132504104468625),(1511,72846340947976033335263408),(1513,1121530463741853863),(1514,1135026963334570077),(1515,71032878431577794735046850),(1516,1126036812349587637),(1518,37783212016548400826384464),(1519,1080992019110232231),(1520,1126036812349456565),(1521,1004408832326475930),(1523,12765561280205473407007),(1524,9224471048769685373140),(1525,139104933011692),(1526,810743601982406702),(1527,59487861733902764436764260410608369694),(1528,76472970801328388687773851),(1529,9224430507025579335855),(1530,11946827945),(1531,1288079523287638041),(1532,8633787863964255625246),(1535,1139516821147582614),(1536,1581105),(1537,4464634545523806421080),(1539,106664440488102),(1541,139103993299117),(1542,4464481378051263963150),(1543,9335174031211019157681),(1545,1139548161390117077),(1546,1288046537603227665),(1548,626472924218563573681246240962),(1552,13355960682703672369226),(1554,9150666051479267508390),(1555,132506990485703),(1556,9335174029561080225960),(1558,1139543212648243401),(1559,596756016009306079611418329248),(1561,139100771664026),(1562,9298140877039728304144),(1563,9298244509318174605513),(1564,16308986022),(1569,9335174030111305801905),(1570,16712106073),(1571,70428415494721391773728902),(1572,1126032413766205645),(1573,11585037196439035723823),(1575,9187505488733100589209),(1576,1139548161054744811),(1577,136905372786904),(1578,136905372664009),(1579,2810159),(1580,136904701575369),(1582,75566792949966077096001738),(1584,38689980181750314315792466),(1586,136905372663977),(1587,1085495613905100830),(1588,7084346957107501006992),(1589,127006613569711),(1590,15772401851),(1591,13355929156955920621615),(1592,136905506881717),(1593,9298244509318174679241),(1595,137455262458010),(1596,1139548161054744749),(1598,264946673646399610962649014289),(1600,70730757630113133375357129),(1602,13020577926),(1604,1589382),(1605,16980467934),(1606,13208765037980051890274),(1607,1116994972370542650),(1608,15772401883),(1609,1359923),(1610,1035949974650224842),(1612,104576326571191325424050205),(1613,108203214805083494590242886),(1614,1117024664621293736),(1616,123155503849561),(1617,111230362982079011971014764),(1618,136354475475033),(1619,9187564044322335940742),(1620,106114617516192),(1621,227057742012510),(1623,132506722246832),(1624,16443154598),(1625,801736951543824535),(1626,97868280217752),(1628,12953444525),(1631,1080987064529297504),(1632,12953444521),(1633,8892199937224012447774),(1635,1080994218401956011),(1636,127558382452825),(1637,96218475913350),(1640,129205167038618),(1642,16980361403),(1643,1925339),(1644,136905372827849),(1645,15033810990),(1646,67103426606785008896229518),(1648,16175112368),(1649,9187491977931131117702),(1650,9261364536917104468146),(1651,137449557458974),(1652,1121530463741403303),(1653,810742502202335366),(1654,1121530463741403286),(1655,7121168378859754864656),(1658,1010195646379969729036085166146),(1659,136905574195431),(1660,15101075615),(1662,12953313425),(1664,13020553383),(1665,1433759),(1666,873794545648853134),(1667,1013416029634879622),(1668,13020479622),(1669,136904768397462),(1670,114852565094406981989916701),(1673,103372086810108639601950742),(1674,1135012665723953243),(1676,9261351016222147936459),(1677,977369640429871238),(1678,1126028562253914286),(1680,133051376918556),(1683,109412011409559),(1685,1094501165839032494),(1686,1135043461781430389),(1688,1026923531391565992),(1690,1035951623917617313),(1693,8412584595155989176465),(1694,13356023943),(1695,16308985991),(1697,1026923530921762951),(1698,50477375866870073987031082),(1700,12618117945200270843926),(1701,1135041810500378803),(1702,136903694753961),(1706,15503605935),(1707,1040456870798917782),(1708,1135044011537268916),(1709,9298280542513910939817),(1711,139104932995265),(1713,708167594684214036332414230542),(1714,70727990267133884027461647),(1718,136901278662824),(1719,8633778846316015902747),(1721,1008905284121591904),(1723,66498447125093785481150608),(1725,711654509138894875),(1726,6862891406993494630427),(1727,837756402310529047),(1728,1008885483583037465),(1729,11141324935),(1730,1035926881885814886),(1731,15503401095),(1733,1040453573673099399),(1736,1085496717913841799),(1737,136905574064281),(1740,1121528813870391472),(1745,111225898334040836727963696),(1749,1139543212648169648),(1751,114857139918467957982568508),(1753,38689869460746878073782314),(1755,1089973376486072489),(1756,124826203070194478018420783),(1761,16644980855),(1763,11812593799),(1766,96218677297287),(1769,123160268374106),(1771,122605210910736),(1772,8227896424701978992655),(1777,9298280541963484094643),(1778,91270069551238),(1779,75264524628593670654361794),(1780,16980418747),(1789,9298280528218313679027),(1793,16242229367),(1797,1126029112546640046),(1799,626468692683038006251968020667),(1800,626468692609237508162258895016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1428847 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3443208c771135 0x20341ad80cf1512 0x15c0b687c68207 0x1fb40548a970206) (w 0x8144168a25027a 0x226a081c08900b6 0xa54091827701a2 0x2a5c4ce80a11442)) (q (w 0x27043e3880d00ae 0x2894416810302e6 0x16c102813d0112 0x208c3cb882a8207) (w 0x291408ec6430c82 0x7445a7883483a3 0x1ffc41e86c50d36 0x1ef43208c7683a3))) (q (q (w 0x288409280570f8a 0x26446bf426f933a 0x34c068826f0142 0x11845108921019e) (w 0x5e40bb81d1133a 0x81402d810302e2 0x100c3fe41d1827a 0xd8c3218a4484df)) (q (w 0x107409286b913be 0x3ec02b8b910c2e 0x5e40bb81d11462 0x4f402d810302e2) (w 0x374166405b840a 0x2e6c2df854281bb 0xcc406e882303ce 0x11a421e8439019e)))) (q (q (q (w 0xfcc41583a10c76 0x224416821b0116 0x19d43ab899d0e3a 0xb6206ec839106a) (w 0x33d207dc2370406 0xe9c0d88c610606 0x14c3498711066e 0x157c1a480fb0446)) (q (w 0x20745428db318de 0x100c3da882f104e 0x28644ce871d0fb6 0x20e433a87570d8a) (w 0x339a029c83503ce 0x74610281038112 0xc6c11d829d03a5 0x1c1c0cb85090356))) (q (q (w 0x140428386910d26 0xccc22882c50582 0x15ec1808833066a 0x79c02984270b9a) (w 0x208c1d38d7b0362 0x74431d863d1056 0x1c9c06e80a50156 0x20d44ce86c50e3a)) (q (w 0x209c40e805b09b6 0x1ed40b887ff105e 0x5dc3ed840302f2 0x20e441d8089105a) (w 0x14e02d8c8b040a 0x16c02986370205 0x182c1664053840a 0x18ec44d83bf1a3a))))) (q (q (q (q (w 0x27044068a8901a2 0x2a5c09180a90fda 0x2ae4ce8a21027a 0x34746198cc70bb1) (w 0x226c31d89f7077e 0x2d140688d13019e 0x32943f6880d0152 0x15c3e3817302da)) (q (w 0x2674510871d0156 0x2ae09e80890436 0xaec108817f0599 0x3762ec863d1866) (w 0x33c4ce8a211241 0x86c31e8d1d01ba 0x2ac0bb8179027a 0x1ef206ec05b00a6))) (q (q (w 0x11840688d7f083e 0x40e4ce8a211242 0x5c40bc817701ba 0x16c102813d0156) (w 0x335402d40ab80a6 0xfd418084b481bb 0xd6c38e804f1512 0x1fb4054899d152e)) (q (w 0x5fe0b9816d194a 0x4f454b827d0245 0x1f1a0e8c99d1442 0x226c0e8805702fe) (w 0x14c09e808901ba 0x31b405540dd8156 0x5c40bc81770206 0x14c102813d01ba)))) (q (q (q (w 0x370a029c05b1012 0x16c0298a250642 0x26242cd40538112 0xb0c2b089410a12) (w 0x86c4858255120a 0x241202dc0891206 0x9a44a08803030a 0x79c3628b311496)) (q (w 0x203402d889b0592 0x14c0ab816102ba 0x224481821b1216 0x74412a889a80b7) (w 0x1f1c2058057120a 0x19d436c813d0436 0x2ae044899d1442 0x2db454488211135))) (q (q (w 0x1fb440680a9168a 0x2884055817302da 0x4f402d882d133a 0x173202dc08900a6) (w 0x23ac55283a703da 0x55c40686790c8a 0x224636889b120e 0x374055882c81bb)) (q (w 0x2d242e640ab8112 0x2a9444d83a716ae 0x2a466b8c6d11d6 0x5b441687ed101a) (w 0x16c055816102e6 0x2244838053027a 0x11fc0f38d4480b7 0x61c4818cd51136)))))) (q (q (q (q (q (w 0x16c6af89051282 0x322c044821b00a6 0x34ec15d40ab80b6 0x2a2444d863b059a) (w 0x203454e80cf01a2 0x20b43f680a906b6 0x2ac0b0817302da 0x224029813d00b6)) (q (w 0x9a401b880280b7 0x86c2b48b31120a 0x226c485880d0592 0x2ae0ab815d0112) (w 0x2ac416805703a1 0x226c3e38b911206 0x224029805b16de 0x3760548b6c8157))) (q (q (w 0x5b441687ed101a 0x2884055816102e6 0x4f45b7889b133a 0x16c404808900b6) (w 0x2c143208aa480b7 0x250452587a10cf2 0x203401b82c9120a 0x79c0ab816102ba)) (q (w 0x2dbc44d8b911206 0x2682055c90b0436 0x2a448281251282 0x240c0f387ed006e) (w 0x86c5b7889b1722 0x48a01bc7c700ae 0x270440680d10d9a 0x4f43e38057006e)))) (q (q (q (w 0x2dbc44d8b911206 0xb243cc40379216 0x5b43f6880d02ff 0x2ac416803702e6) (w 0x2e4448181e71216 0x24044048b6f1136 0x16c30d861d120e 0x14a01bc0530112)) (q (w 0x157c07d405b839a 0x2a140f38c6f1496 0x16ec4158c91106a 0x1c9c34d87950592) (w 0x208c41987ff0eae 0x1b144b5883d1072 0x16c0818675133a 0x29840bc8171027a))) (q (q (w 0x368a02dc03702ca 0xb0c16c88370a12 0x1caa055c83d0436 0x314c6ab8a7d07f2) (w 0x20d4055897f0cf2 0x1c7433a8697153a 0x1f1207dcc6d133a 0x23ea0c2c23f1042)) (q (w 0x6146d141cd9042 0x86c16184830a12 0x130405083d6830b 0x25fc6298d5707f2) (w 0x248406981cd030a 0x288407d846109f6 0x31b433a899d0d2e 0x5e40b88a9d027a))))) (q (q (q (q (w 0xdc0b2805314c2 0x147c22a40fb80b6 0x20d40f380ab1496 0xb242dd882b1922) (w 0x1a5c393869b0f2a 0x20f441c88230ffe 0x19d44ce86c512d6 0x4f402d80fb0206)) (q (w 0x14c530817902e2 0x21a02dc03702ca 0x335402d408788a6 0x3ee31e8a448157) (w 0xb6441a8a831045 0x2ac23f81ab0206 0x29840b8813d1916 0x14c6af818702ca))) (q (q (w 0x86c02d803702f2 0x20d408e867880b7 0x40c34d883d0ffe 0x5c409e8b910d8a) (w 0x59402d87cb02f2 0x21a055c03714c2 0xb8c2eb408781a2 0x16c40480aa8207)) (q (w 0x2ae30d883880b7 0x8fc09286b70b35 0x24d405480570ac2 0x1fe449e87d3125e) (w 0x86c16185090c36 0x4746f1810e823b 0x5e409e821b18da 0xdc0b280ab14c2)))) (q (q (q (w 0x14c02d8e0305ce 0x15ac6938a2a830b 0x4f426d811d0a3e 0x380c0298a6102f2) (w 0xdc0b2805b0156 0x229c04388f6823b 0x191430d893d0fa6 0x187c0c2811d0cf2)) (q (w 0x5c4690817900a6 0xdc0b2805b0156 0x15c11f8a8c810f 0x1fe43e989350152) (w 0x3ec23f81ab0c36 0x2ac0438d5f030e 0x29840bc813d0436 0x16c01b816500a6))) (q (q (w 0x1e846d7859a810f 0xb642b08a4b0eda 0x330a08ec1e7106e 0x33dc2c28bcf0bf2) (w 0x2e4441a811d18ce 0x208c30e82c91066 0x2a74414883d0ffe 0x1bba08eca610f96)) (q (w 0x2a5402b823f0592 0x187449587cd1142 0x6161a381cb0752 0xdc405c85871555) (w 0x6ac34b8297162a 0x15c0928a8d0d7a 0x35fc45188ab0f7a 0xa143ec41cb8f96))))))) (q (q (q (q (q (q (w 0x6e436d80d11442 0x1ec20e6c1e71366 0x73402b87b302fe 0x282414941d183ce) (w 0x2a3435c81ab13be 0x344164805716da 0x1fd440987cf0152 0x15c0e641d183a2)) (q (w 0x72c0e887d71266 0x1f3a0e5c7cb0472 0x7360f383a3047e 0x1f2c0c28c010395) (w 0x25f413a83b8830b 0x43a0e5c61f0436 0x72c33c8cf70b96 0x86c09e818515a2))) (q (q (w 0x5e40b8811d1722 0x29840b2808700b6 0x21c4048053006e 0x16ec47a4037859e) (w 0x16e34b85b080a7 0x131420b82f10335 0x20f437688fa810f 0x20e45fb8816821f)) (q (w 0x5043d1411d8ff2 0x1f4c47b881700ae 0x7646ac41859072 0x15842d841cb833e) (w 0x32844aa8ab083a3 0x100c3fa41d39356 0x80e23484c683db 0x2e2102c2470019)))) (q (q (q (w 0x81416642118b0e 0x1d944b24205806e 0x34c08f42398b62 0x123c1bf876a823f) (w 0x24fc49b89310faa 0x178c11c423b9212 0x240c48082558ac2 0x9f64858907120a)) (q (w 0xc4a142cb291969 0xa6e11b827d027a 0xfb441b88770fed 0x25ac4b9878506e2) (w 0x329413e829b02ae 0x93411b813d1b86 0x24043b081d084fb 0x25ac48589051206))) (q (q (w 0x370c13e8b610626 0xb341268237027a 0x329213ec03719b6 0x158435780cd02d2) (w 0x24dc49887d50476 0x93413e8909127e 0x336c09e82cd046e 0x6fc61240cd806e)) (q (w 0x81426d80cd0477 0x104a066c03719b6 0x23d20fac64703ea 0x25cc3c2844b07da) (w 0x370c4b58b4d09a6 0x240213ecca5027a 0x242c4838905029a 0x226a0a6cca504fa))))) (q (q (q (q (w 0x2ec4406427d87fe 0x242c48388eb1136 0x4f40a68b610626 0x1aba0a6c4d90836) (w 0x25cc5138ca516c2 0x242449b87d506fe 0x90c12681f5029a 0x136409e8dc3059a)) (q (w 0x33401b8cdb040a 0x29e42c38194829b 0x6fc33c8c250a9e 0xdc66d80cd029a) (w 0x8dc02d40cd840a 0x100c4b282cd0f1a 0x221c3f085e30ac2 0x222c44788891122))) (q (q (w 0xc1a2405b911a 0x15843a985b08007 0x1fcc3fc87fd099a 0x100c3fb414d8806) (w 0xdcc0e8890e8537 0x32d408782691a62 0x74426e42bf846e 0x5340ee8a9b1452)) (q (w 0xafc324829b046e 0xdc121828503da 0x2e34562896b0ec2 0x5366e1899d1442) (w 0x23da0e8c4030fe5 0x43e08785e3023a 0x5c4102814d0599 0x3340bb816500b6)))) (q (q (q (w 0x34c465a411d806e 0x16c08e891d1972 0x5940bb8205006e 0x100c12a405b819a) (w 0x22ac45388a51142 0x2d1208ec8a30fc6 0x20f43fe814d81a2 0xa162d8856104ab)) (q (w 0xafe49582c908b1 0x300c14284891265 0xa1655f82bf0b62 0x7442d8856104dd) (w 0x20da137c28503da 0xa163fb8b27168a 0x1e143ca8a2104de 0x4744b5899d0ec2))) (q (q (w 0xf9a08ecdc31802 0x20ec40c826f8152 0x4743fd88a9057f 0x5c409e8dc300b6) (w 0x16e066816502ee 0x476323834b04c1 0xb3408e8cb903e9 0x22c20d8898823b)) (q (w 0x178c4b287851426 0x22944508d7f0806 0x22a43f188ab114e 0x106c08741f589b2) (w 0x1364601899d1442 0x20cc20d8188821f 0x43e26c810f124e 0x291c50f841b00a5)))))) (q (q (q (q (q (w 0x205460a86b913be 0x1f443fb8b27106e 0x136408789351272 0x1fe468687fc80a7) (w 0x130c22284030fb2 0x1d843ca859f06e2 0xfe46e1850b12d6 0x370c02981d10536)) (q (w 0x1fea029cc0103ea 0x4740fa8053057e 0x4f46e184d900b6 0x5940bb8171040a) (w 0x32029c0cd02f2 0x210202dc4db0476 0x8ec2a78a790422 0x14c02d800d0cf2))) (q (q (w 0xdc066817702ca 0x2a416b4053840a 0x13341f28bc680b7 0x1f643ed87f916da) (w 0x37440a40cd8806 0x31aa087c7f7106e 0x3208ec1bf14fe 0xdc02981899482)) (q (w 0x62601b818880a7 0x35ca029c053059d 0x9341238a2905aa 0x160a0e8c00d0486) (w 0x1fb43b0878512aa 0x215448589050f8e 0x2a945a6896b1192 0x3412689ab1002)))) (q (q (q (w 0x8dc01b8053194a 0x1f7c02d8ba083eb 0x90c12382059ae6 0x84609e8ca51356) (w 0x84414dc2751969 0x3409e81f502ae 0x1f520fac03700a6 0x7d44848937063e)) (q (w 0x34126813d194a 0x2e820fac9ab006e 0x227c3ef81d704de 0x5c40b289ab0536) (w 0x90c123813d03ea 0xdc0298b6f001a 0x35cc1ff81d083eb 0x344d58243048e))) (q (q (w 0xc04197845c83a3 0x142c2cf84f706e2 0x205404a88368423 0x248a137c939114a) (w 0x9bc108892b10b6 0x25ac4f68761162e 0x2e441468aa50bc2 0x30c06280c11002)) (q (w 0xa4c14a81ab045a 0x8dc09e81d104ea 0x91c29789ab049a 0xdc0298b6f001a) (w 0x7d40bb816902ba 0x20ec13a80948183 0x22a45ac86af1032 0x5dc0608909127e))))) (q (q (q (q (w 0x4f40fa815d02d2 0x2dbc0068243048e 0xa4a04ac03700a6 0x19e411d81bf0ba6) (w 0x14c0068247012a 0x3744194053806e 0x25645087f31022 0x20ea060c10f1149)) (q (w 0x1fec454881901ba 0x14e02982cc8187 0x1c0206ec1b5180d 0x21dc3d8410f86fa) (w 0x25cc24283710f6a 0xb3a0e8c96b0e5e 0xa4a029c18900a6 0x2fbc41941f5870a))) (q (q (w 0xdfc61a4211906e 0x43e1bb810e84df 0x67c6db428d832e 0xb2406882ac8537) (w 0xb0e11b8c7c857f 0xbfa165c16516e9 0x1914232846705ee 0xb5e4f0861485ab)) (q (w 0x1b8436580010365 0x31ba000c18b0d56 0x71400084df09c6 0xabc113820704fe) (w 0x1b640f389b30232 0x1ae435e89df0eaa 0x3354029400181ca 0xb84034836e8233)))) (q (q (q (w 0x255446a418b85be 0x241448389011206 0x2fd44be41b3936a 0xde01b800c838b) (w 0xb344aa8237088d 0x241c48487ed0f8e 0x574652834f120a 0x26ac09e816502c2)) (q (w 0x20241678053075e 0x25e40fa420780a6 0x3524249871b04d2 0x229c2668a431132) (w 0x7d6452850b1146 0x1794146c5630519 0x300c2d8829d0b3e 0x1fb40e987c712aa))) (q (q (w 0x23f446488551206 0x74448389011212 0x32944d586750d2e 0x20dc02d87f683a3) (w 0xb3411b81d1120a 0xa6c652820504f6 0x26ac103813d1972 0xb3202dc119006e)) (q (w 0x16e01b805b049a 0xa7c1bc86eb08ad 0x179c4a284f5038e 0x142c5be8973095e) (w 0x35cc26684e112ca 0x244c1e58b591b0a 0x26744ea81d7168e 0x7464f68b1712ba)))))))) (q (q (q (q (q (q (q (w 0x167c2f281c70519 0x25546018b7d0b62 0x242448086750d2e 0x241442a88c911fa) (w 0x241c48181b30f8e 0x9ec1668237069e 0x26ac4f68b1703a2 0xdc0298cb90536)) (q (w 0xffc6b941b38232 0x14434941c796b2 0x48c05780ad08ae 0xff40688491091e) (w 0x22a440c883b0faa 0xffc43788e31236 0x2db41f284f2815f 0x20344168955099a))) (q (q (w 0x241448389011206 0x5a40d980af1136 0x81c02d80bb02e6 0x26744ea8a21027a) (w 0x4644d589ed162e 0x2be6bf81f480b7 0x288418e8a5d07e5 0x6ac10841b38e3a)) (q (w 0x6cc05080a9052e 0x2be5108095015e 0x1f8c3fc8c990fd5 0x19b422280af0fb2) (w 0x8dc2d88b3d0abe 0x5c406080950e4e 0x178409e81771442 0x27b458b895d12ca)))) (q (q (q (w 0x19d434b80c1059a 0x4f40bb8171012a 0x7b2057c99d1442 0x2540578c8f019a) (w 0x5c40bb80c10186 0x4f4103805300b6 0x27b458b899d1442 0x14c64589ab0232)) (q (w 0x25608f8d4880b7 0x16a057c27d1151 0x62416780531012 0xb44381866a80b7) (w 0x8ea060c47b098e 0x202466a84db0536 0x14c02d8c8b006e 0x288430a40378312))) (q (q (w 0xa4c11482b880a7 0x9cc5b4405b9a62 0x30e0df829318d6 0x3362858ae50671) (w 0x334495837b1245 0x5840b980b8819b 0x47e06588248233 0x22c203dc07b1049)) (q (w 0xe9c214403b8076 0x6263cd82fe82e7 0xbcc17d8355163d 0x6220d9c9bb06ce) (w 0x34120c4c2f90706 0xa2433441d1825a 0x75e56a836683a7 0xd0a0f6c975055d))))) (q (q (q (q (w 0x743a441898312 0x19e43248645052e 0x816245882083eb 0x1c53485fb086d) (w 0x7d60de81f4840f 0x26fa07ac20701e9 0x81e37880b700c6 0x28ec245882101ea)) (q (w 0x122c05b813a81eb 0x125c41a40f581ea 0x9f619d8b228423 0x29a421b85ff07e1) (w 0xa3468c8b5e851b 0x29a400385b71646 0x122c37880f503ea 0x1f0c587863b0c82))) (q (q (w 0x2c3c320864509b6 0x3d651d848b1042 0xe3453d8a4301cd 0xa36378848b16be) (w 0x87214ec48b1001 0x1ffc4dc8a010592 0x20e44118cd70422 0x8760b882ce8423)) (q (w 0x2a0441b88330422 0x125c10386f101ea 0x298c07a8a69051a 0xa74103843719ae) (w 0x335c14e84db0f86 0x3d624581f50b0e 0x1d1a060c1710181 0x3d20fac3db07c6)))) (q (q (q (w 0x3c408840f5840a 0x3d607a8a3a8223 0x81607a8a771911 0x2eaa103c29d1475) (w 0xcc43c68c950d2e 0x122c1fc8aa912ca 0x84628585610ce2 0xa3616f82e106cd)) (q (w 0x19c42b085990ce5 0x68c5738b3c853f 0x1c242f1821085b3 0x1cb439e873f0e0a) (w 0xfa414f421193a6 0x130c0fa874506e2 0x8442f1850b099a 0x1cf439f87050e12))) (q (q (w 0x1bc424589d30e5a 0x13644dc841b01ea 0x7d44f74211840e 0x1584329850b099a) (w 0x1cfc38287090bc6 0x19c44e9872d0e7a 0x13644dc841b01ea 0x7d61088445040e)) (q (w 0x1bc40988a33153d 0xa5a108c0f50ebe 0x192410887a51996 0x81410380f5161e) (w 0x36e43ca41f583ea 0x211434486cf1606 0x13345878649085a 0x1c1438487390ac2)))))) (q (q (q (q (q (w 0x122c4e9872d0e7e 0x11ac2228cd70ce2 0x81c07a81f50de2 0x7d651d89b9040a) (w 0x39e07384e9054d 0xd04073832d054d 0x10b45808b23192a 0x13a4441836705c2)) (q (w 0x26e45878645142e 0xe3407a848b0b6e 0x131a073c1f50de2 0x28ea0fac48b1466) (w 0x13ac2d440e781ce 0x271c034420789d2 0xb8413e421189b6 0x8140fa86f084fb))) (q (q (w 0xb7c1848a0483eb 0x122c522842d06ce 0x119423380e701ea 0x7d651d81f50de2) (w 0x321214fc9971629 0x1024203808704f2 0xe041c380f5140a 0x1bc40fa84c10c92)) (q (w 0x79c14f40878916 0x225c00481ab047e 0x23a4396887d11b2 0x3d40438a7f109e) (w 0x1bc41c7838d06e2 0x39c10289b903ea 0x1312043c6450c92 0x81424580871466)))) (q (q (q (w 0x21e3788a450de2 0x10c409a81311409 0x21c25f84650cf2 0xe1c10280f50916) (w 0x28ec37881f50702 0x132043ca3b053a 0x19ec49c404d8426 0x19f449b40e78d02)) (q (w 0x39421140f58cf6 0x4c65ab8b49010e 0x259c3f68d811059 0x7d61ac896e826b) (w 0x20da102c67d1179 0x224416429d97f2 0x39c49f429f810e 0xb6e1ef890481cf))) (q (q (w 0x22ca171ca551179 0xbcc2f8407b80f6 0xc0e34288bc85ef 0xc1e49886811259) (w 0xc4e47c868111e9 0xc6e41d8681106d 0x79c56986831205 0xc7604382a3001a)) (q (w 0xc7e49486811249 0x230a190cd7b0559 0x8043c3432f949e 0x39e07a80e68403) (w 0x230a199c2db1215 0x32fc4854205840a 0x21c3604337872e 0xd1629585a88673))))) (q (q (q (q (w 0x492090c0870241 0x21c1f74125810e 0xd2604384b2868f 0x48a1a5c087095d) (w 0x21c0934123810e 0xd3e0438424824f 0x10821acc0870845 0x21c2584377810e)) (q (w 0xdee04384ac86f3 0xfda1bec0870955 0x21c1f94385810e 0xe5e0438426870f) (w 0x2a321d2c087152d 0x21c5a643a9810e 0xf5e0438484877f 0x25aa1edc08716d9))) (q (q (w 0x21c36243df810e 0xf9604389ec87c7 0x26721f3c0871719 0x21c33a43e9810e) (w 0xfbe0438b9a87db 0x1c8a1adc08706b5 0x21c00643f1810e 0xfce0438972801b)) (q (w 0x28521fac0870b99 0x21c4bd43f7810e 0x100e0438c6087fb 0x32aa186c0870619) (w 0x21c5134409810e 0x104e0438d628817 0x253a01ec0870079 0x21c0a7441b810e)))) (q (q (q (w 0x10760438db2829f 0x1eba20fc0870de5 0x21c1384421810e 0x37e04380de84e3) (w 0x6e2141c0870505 0x21c04441b9810e 0xce04380328113 0x2e3a00ac0870029)) (q (w 0x21c01b4423810e 0x2560438094806f 0x2e2a212c0871421 0x745664087810e) (w 0x24d46af893c884f 0xd3a214c6850cfe 0xc445fb83311692 0x20e41a7c0d311c2))) (q (q (w 0x27340bb81650ff2 0x11141c6849b18a6 0x2c6447b8475102e 0x10b648c88e1117e) (w 0x10b4218c5211645 0xe3424d88e11232 0x1d340b28838885b 0xdac180804f117e)) (q (w 0x126c337835506ce 0xd3a21bc13d071a 0x24f441c881708a6 0x23dc6af816502e2) (w 0x1fe421b82650ae6 0x126c26383f90822 0x238448c8b011646 0xd3e45f838d085a))))))) (q (q (q (q (q (q (w 0xd3c216c40d18a9 0x19bc0548424869f 0x40e1728102884b 0x1bdc2fa857d05fe) (w 0x19e221bc6371416 0x2f5c3b44439893a 0x40c67b84e7081a 0x63e187818e888f)) (q (w 0x114628f85030a02 0xe3464a820704f9 0x56440344558932 0x2fa4228845488af) (w 0x7da223c103088e 0x15342ee445184ea 0x14ac4bf845108b3 0x1da4320861f0c5a))) (q (q (w 0x116e67b84470c7e 0xdb422ec0271a79 0x11644db858708bf 0x22dc45783990ed2) (w 0x97c548882488b3 0xc0402780730e9a 0x4f4337836706d6 0x19dc67b845888c3)) (q (w 0x111c22d86410c7e 0xe641538c94888f 0x6bc5d04459915e 0x240f3813d02ca) (w 0x244c44f816b185e 0x93c0d4800506ea 0x8dc22c825d04b2 0x2a3c5914009956e)))) (q (q (q (w 0x5ae4bf88af0732 0x140c1c6828d031d 0x17240b580090ad6 0x19dc320863f0c86) (w 0x17e4276840d086e 0x2c0452284470c52 0x17d44e784368013 0x242038b0082d7)) (q (w 0x2b3c1884009869e 0xd3c522863f0d3a 0x126c45b88af0012 0x1034218418f98aa) (w 0x22dc4578009031e 0x2c620c7c38d0936 0x22bc45b818f085a 0x2c8c62a418f8012))) (q (q (w 0x11a45f484e713e6 0x17d4081847308ee 0x1e041ec41038c6e 0x6a61a78c7118ca) (w 0x7d41698171090d 0x18bc2fb81a904a6 0xd3c0048103031e 0x19e20d4c34f175e)) (q (w 0x6be00481a9096e 0x81c34e8b1b1929 0xd3c08181af0c7e 0x6a425d84b7081a) (w 0x13a46ac40098012 0x242d98d5f034e 0x25f41448bb28207 0x8420d4cc530c5e))))) (q (q (q (q (w 0x97426381af82ca 0x140c16a81c106d6 0x9f46cc828d0a3e 0x357c0d4838d08aa) (w 0x136c2e886490932 0x242d98b790c8a 0x2c6458041f58206 0xe346cc828d08aa)) (q (w 0x7d412785db0932 0xc1434941038206 0xc5c62987071066 0x2841c3838507f2) (w 0x10c04c8269052a 0x35c08282ad007e 0x1ad434d8a0d020e 0xb241fa87290e4a))) (q (q (w 0x208c1d38d7b08a6 0x209c3ed882f103a 0x20ac3da87ff107a 0x6a201fcd5f0cde) (w 0x2b4400485b31482 0x13d412788688087 0x26633788f112fa 0x147c33c874f0c95)) (q (w 0x12e41c385bf0132 0x6ac02183f90982 0xafc1348ad10526 0x1aec4ef8a0d162e) (w 0x1fac0a680a90d72 0x231c477880b11f6 0xfc2d98d5f0cde 0x5c40bb81790012)))) (q (q (q (w 0x10e081813d02ca 0x2660908b571af9 0x280c222833106ed 0xe141fc83011602) (w 0x1aec5238a0d0116 0x19bc1d380990d72 0x5e40048103007e 0x4f40b2817102ee)) (q (w 0x40c02188988133 0x1ca434d884c8087 0x1ff414a878704d2 0x2846bf80a90fb2) (w 0xfc02183a70132 0x5dc0b88165027a 0x40c6af800902f2 0xa4c6a180b8807f))) (q (q (w 0x2a746988043852a 0x80204cc97f0ba2 0x23d440a8837074e 0x19bc4c740d78cfa) (w 0x1cc0d7825e8207 0x2d7c24d836b098e 0xa9c4e38b83042a 0x136c5e782650d3a)) (q (w 0x2c8c3a784070726 0x147c470891918a6 0x2061c98080820b 0x2d1c1cc857f04c9) (w 0x2c8c4c08c650c02 0x147c08283c10102 0x20670188e11232 0x22fa082cc6b0019)))))) (q (q (q (q (q (w 0x8fc0824107859e 0x6ac6f24105846e 0x1f4c082888d044a 0x13c47089351c06) (w 0x6fc684414d8b0e 0x49435e86d9029a 0x1fe4054804f0b0e 0x5364708e031072)) (q (w 0x29e445381dd02fd 0x380c47089190186 0x166c2b0892e82ff 0x142423f82b519a2) (w 0x19bc13084491ab2 0xb34149893d126a 0x4940d586bd0d2e 0x5fc44680570752))) (q (q (w 0x2a449e82e7029a 0x1f4c08288390ff2 0x5fe47089351c06 0x31f400681bf0e91) (w 0x23dc453892f029a 0x5fc5218cd5062a 0x5e452287d3020a 0x20449a88e114c2)) (q (w 0x380c083813d0936 0x20640b88bf1072 0x41c0408171117d 0x416658862e8103) (w 0x20470188e10119 0x11c0be40819b86 0x41423f404780fe 0x1fe70181bf0186)))) (q (q (q (w 0x4f431685090079 0x2ccc23f82cf0512 0x31ac0618293046e 0x344708919037e) (w 0x204483866f0112 0x2361fc8e03117e 0x34470891900fd 0x204483866f0112)) (q (w 0x1fe6e1808d117e 0x24d41278c6b1c05 0x22fc044800d00fe 0x204483866f11c2) (w 0x206068812280ff 0x15c046c9a10249 0x141c2a884da8187 0x11c041410786d2))) (q (q (w 0x20e3008980808f 0x536132821516b9 0xda0bfc98d07c5 0x79c1f741af8c66) (w 0x9941c1801083eb 0x1a1413842018ae2 0x98611f89508423 0x1fc00782710ff1)) (q (w 0x8a4083427d920e 0x10a449d41078456 0x6f43ad42b58d06 0xc160a287e485cf) (w 0xdba18bc4270171 0x133445c434f8f1e 0x22cc2298456870b 0xcc41cb43998896))))) (q (q (q (q (w 0xfd61c6814c87df 0xce2216c0df1165 0x9145d94339874e 0x16a429584319746) (w 0x132430185ad04ca 0x22dc59a8a5f0cce 0x22cc1818677115e 0x10de52f8b3517d6)) (q (w 0x180445788b715a9 0x3842223c6770cce 0x111c132834509b2 0x19dc333860317d6) (w 0x1c9c1d38358868b 0x33c13485c30eee 0x22c410685810572 0x14ac23684cd1746))) (q (q (w 0x9942d48aff1172 0x22bc45b866f0b5a 0x180c2f08beb117e 0x19dc33584450cce) (w 0xc0c21b83451176 0x2b5452f8b351166 0x22cc18188af116e 0x2cd433b86670c02)) (q (w 0x3c20a42b994be 0xe841d38a6c868b 0x14ac31644378cee 0x18bc6278012888f) (w 0x13ac52f867703fa 0xae418188af0afa 0x26c222cc8b3166a 0x15fc22c8ba30a56)))) (q (q (q (w 0x297c18182b9166a 0xf4c6bb445b9166 0xdec3178807088a 0x47c0c0860117ee) (w 0x128c12d8ad5104a 0x15f42758a5f06e2 0x15fc22c8ba3115e 0x2ec15c8b350606)) (q (w 0x284c397871f131a 0x100422d88bf0362 0x140c1c2437b9166 0x16bc2f081d50b82) (w 0x1c5c562837b088e 0x14ac45d866f0362 0x297c2bf84591746 0xc0c2b884db0802))) (q (q (w 0x22fc1d38b350572 0x2bba1bdc8b308b6 0x1c6c43c87570b42 0xa94045804f00ae) (w 0x209408f87bf0152 0x22e4251825b099a 0x136c1bd83010a02 0x127c458845b117e)) (q (w 0x22ec2af80bb0802 0x11645d1852b0ae2 0xc0c15c8b350afe 0x17cc3f288b314be) (w 0x15f445784591746 0x13ac45983030afe 0xae652f8b350572 0x2d121bdc40f1075))))))))) (q (q (q (q (q (q (q (q (w 0xae21c2c0a9141e 0xe6426342b98936 0x2f5a1ccc2b9088a 0x101c206874f0a3e) (w 0x81445b832f115e 0x75412f43d3966a 0x147c1fa8b5d0a06 0x58c1988d351522)) (q (w 0x18c65389e6881f 0x148c501836d054e 0x19bc1a383010726 0x22bc59183f90572) (w 0x63c1d383d3116e 0x111e59a832f040a 0x103c617869d0621 0x1c5c52383770662))) (q (q (w 0x103415c8399088e 0x22bc5918393080e 0xf4c26d88c3116e 0x8140c783a70b66) (w 0x22e21cccb35065e 0xc04284851f1936 0x13c1b5836d054e 0x201c23c813d054a)) (q (w 0x1c6c4c6897917ee 0x2094054808b0e3e 0x63c15c866f0732 0xe4c20887e507f2) (w 0x22dc19788af1646 0xf4c45d8b35040a 0x140c0ea84608733 0x115428f83f516ba)))) (q (q (q (w 0x22c458c84c70676 0xe4c1e984db0732 0x1044591840d0fca 0x22dc45782b907f2) (w 0xcbc102818f0b66 0xcbc3198393966a 0xc0405482ea8733 0x5d4412836d0fca)) (q (w 0x63c15c816300e6 0x22c4222838d139a 0xcbc1cc85291632 0x2cd458088b7115e) (w 0x220a1e9c393040a 0xe641c98c5308ba 0x97a1fac205065e 0x22bc03380630332))) (q (q (w 0x1e8c636880484bf 0x97c412840f8826 0xf4c1fa836d009e 0x1bfc29589cd027a) (w 0x1ca44c683530686 0xe34188833106ee 0xe9c2228c530572 0x14a458c88b1031e)) (q (w 0x22dc457832f0732 0xe4c1028b351602 0x22c415c840e84bf 0xf4c21c882487a7) (w 0x1bfc4e6813d009e 0x14a458c82b9071a 0x22dc457832f0732 0xe4c1028b351602))))) (q (q (q (q (w 0xf4c1fa836c87a7 0x263412f85ad0a92 0xe9c1bb83430e52 0xc44458833106a6) (w 0x314c1cc85291632 0xae41c68b01088a 0x8140c788b7115e 0x63e1c98b35065e)) (q (w 0x1f1c4818c7d1059 0x97e18188b2840b 0x69c0d081a51745 0x2be418a81b28607) (w 0xae414689f3184e 0x2c04234838d040e 0x6ce0c78a5f05c6 0x24c449d8c211251))) (q (q (w 0x15c459289ba865f 0x27cc23b84690366 0xae4146818f1602 0xb8c52f838d040e) (w 0xe4e66a81fa8367 0xe66106818f0572 0x2e9c1e9c9ff04bd 0x2e540c743f5831e)) (q (w 0xe6467088af15aa 0x19b2207c1b307ea 0x180420783930afe 0xfd467088af15aa) (w 0xe640d9818f0572 0x15f42948bc28727 0x16b42d7828d07eb 0xe9c47a440f96ba)))) (q (q (q (w 0xd0c5d681908827 0x97c2618477051a 0x6cc1cc8393081e 0x63a1c9c18f0572) (w 0xe6612f8393062a 0x2b5417f82650b39 0x22dc457862f0c02 0x63c2b88cd90572)) (q (w 0xe4e1c983990366 0x73a1ccc2b90cf1 0xe240c788af0706 0x14620e7c1b30606) (w 0x16ba1c4c8af0606 0x36ac2d68b5d07ea 0x168c31943f5851a 0x10e6335818e881f))) (q (q (w 0x18f431786030861 0x2b7c1a183530872 0x16a418884d90a56 0x1b242078cd904ca) (w 0xae40e7828d07ea 0x73e1c981b3031e 0x26ec4f983270c65 0x97c2618477051a)) (q (w 0x6cc0d281cf0572 0x316426c4353831e 0x15e4146855713e6 0xe4c0d283530c72) (w 0xae40e7825f0986 0xd4e0c781b30d92 0x22bc4f9852d0c65 0x6cc1a98ba30342)))))) (q (q (q (q (q (w 0xae412f84c3031e 0x63c0d982a9039e 0x63c5d381b286a7 0x73e0e7835307a6) (w 0x198a1a9cba7031d 0x1e042368cd90a52 0x317419d8de68727 0xae4457839302d6)) (q (w 0xd4c3c0818f0c76 0x130c503884882d7 0xd4c0b5825f08d2 0x63c31d82b90f02) (w 0x97a0b5c1b3039e 0x63a0d9c2e3081a 0x135c0e7c2b91486 0x5ac0c782b90366))) (q (q (w 0xe4e21287e486a7 0x103e52f8b5f13c9 0x33da218c2690561 0x15f417f843987a2) (w 0x103c457831104ca 0x63c0b583530606 0x10e456a43118572 0x10e60b588af0606)) (q (w 0x25240c7828b0c59 0xc444578ad507a2 0xa2e207816b0606 0xc4645b88af05fd) (w 0x22fc4d98c570361 0x22ec31e86371126 0x344a18c8b148a 0x13c3a688251522)))) (q (q (q (w 0x1f941b3836b0602 0x73c1fc866f1162 0xbec2b6813d0822 0xbbc15c818f07a6) (w 0xb8c0b584070622 0x22f4145825f06a6 0x87c037428b8516 0x5c074810109ea)) (q (w 0x79c0f480a9014a 0xe5c1bb85950b1e 0x14f42a1808b0362 0x25e43ab871d0e4e) (w 0x1de43ba87770d4e 0x5e26683a70cde 0x133400b82c70b81 0x4f437b88bf074e))) (q (q (w 0x2c8c26387e506aa 0x22f42548411067e 0x63c15c866f04be 0x211c170833107f2) (w 0x73c45887bf115a 0x5ac14588b71636 0xe0c1ee401786a6 0x5c1a1816b031e)) (q (w 0x22dc58d88b9039e 0x14dc1a9816b0516 0x2960c482e2802f 0xd4c0c78537002e) (w 0x22dc14582e1039e 0xb8c203825e802f 0x63c19e80110622 0xa2c170835302d6))))) (q (q (q (q (w 0x940678a3c81d3 0x148c1808a670f26 0x14f2080c3f90cde 0x1d5c18084f30b1e) (w 0x13c38d834f12f2 0x209405482a5070e 0x22fc1d384cd0202 0x1f941aa813d0dee)) (q (w 0x104419f8b23098e 0xae4337825f117a 0xb8419883f9031e 0x2c6c45c81cf1162) (w 0x341a9816b0516 0x22dc07488bb002e 0xe341ee8b228203 0xa2c58d82e1031e))) (q (q (w 0x40445b835302d6 0x15f40fe866c8313 0x91412583431746 0x73c0c782b907ea) (w 0xd4c0b5828b1636 0x3a445d8017001a 0x5e0c48101116e 0x40400b83830685)) (q (w 0x22dc074828b039e 0x63c45b80e9014a 0xa2c17081cf06a6 0x2961c683d2802f) (w 0x804132857d0685 0x297c12f83030872 0xb840e7816b031e 0x2092080c0170516)))) (q (q (q (w 0x62606d80e508ae 0xbf417c80e90685 0x8f2074c28b039e 0x18e426d83650042) (w 0x5c14582e10c6e 0x36c3c94017831e 0x2c82010c66f074e 0x843c9880701ca)) (q (w 0x261418088b1074e 0x19bc45f8893002e 0xcc40e7816b07f2 0x18dc074828b05c2) (w 0x40415c818f0c7a 0x29408040178606 0x11dc188402181d2 0x5c52240a5831e))) (q (q (w 0x4040748021014a 0x27dc458401786a6 0x860c780cf01a6 0x22c437b82a5117d) (w 0x261419d8355009e 0x84212830106ce 0x2c8c40388250fca 0x130c1fc818f080e)) (q (w 0x5d40b78163027a 0xae41468017098e 0xbcc17c84168043 0x34e1808392814b) (w 0x5c1c8838f04bd 0xbec23b802081d3 0x63c0d984070622 0x40612f82e301d2))))))) (q (q (q (q (q (q (w 0x11dc4f98c810c55 0x40426187810cbe 0x18ec31c82e304be 0x3a41cc828d031e) (w 0x310c1fa41018572 0xae4074857f1746 0x96c0c783990c76 0xc64080801714be)) (q (w 0x404074818f14be 0x624069416f82d6 0x209445888931376 0xe7409e8021014a) (w 0x5c0b78395098e 0x63c31d86390c7a 0xae40748399051a 0x5ac1fc81010606))) (q (q (w 0x297c28f8882802f 0x27cc2d481d7175a 0x5c33083cf1636 0x404181816b09ae) (w 0x3a41cc863b051a 0x7fa00bc18f0572 0x82450240218a3e 0x99410c80050afa)) (q (w 0x13b43018ad5029a 0x20c28f81ff167e 0x15fc5d140839302 0x2e8a052c6330a56) (w 0x48a069c6330a56 0x9140e240e980ae 0x128c07b41018b5a 0x19ac33c842b08fa)))) (q (q (q (w 0x40413c863d057a 0x16b4069820d17d6 0x18cc2948207014a 0xe2445780830552) (w 0x29605b82968107 0xf92069c40107e5 0x8ca080c5c30ee6 0x16c166414d9096)) (q (w 0x16e65c86771982 0xe442d6416b834e 0x5d6225834a82df 0xde20c4c2431701) (w 0x293441d418f86fe 0x39c0608a988363 0x73428840c1802e 0xd220d9c225044e))) (q (q (w 0x287404541cd8802 0x2c6a045c4010692 0x73e1b5836d064a 0x1fda0ebc2cf002d) (w 0x6f439641fd8152 0x87e26684028403 0xdc54c80fb01cd 0x89e100829681f7)) (q (w 0x89e113801d0e59 0xa4c1398b691179 0x89c46e89170466 0x5c1f342278402) (w 0x32e06588b2847b 0x2a62122c2db0b61 0x96e00b8a570a8a 0xfa212fc9e1057d))))) (q (q (q (q (w 0x4404142658cfa 0x20e1d2829e8023 0x9e631d86390685 0x18b40cf832d0a61) (w 0x2449d428b86c2 0x2633e867b126a 0x271214fcac70579 0x6e215ccdab03b2)) (q (w 0x15c1d442c780ae 0xbe66728bd885c7 0x1a217dcd930171 0xb3465c82fd9a76) (w 0x9cc6a6830390ba 0xc0a188ca9d003a 0xc0e54e801d04e6 0x7454e82fd0599))) (q (q (w 0xbf468d8ca885fb 0xbf600e83110606 0x14c417a832d1bf5 0xc0e13982771ab2) (w 0x124a17ec2fd13c9 0x18f44298d4b188a 0x28413486791042 0x26dc17882770e12)) (q (w 0xa3c53f8705099a 0x4cc13b8709136e 0xc44636873e8623 0x133408041338266) (w 0x4ce09982fc8203 0x8f217ecce30689 0xe9c53085c5158a 0x1c2424c88530172)))) (q (q (q (w 0xc666af88dc8623 0x1784188800f0171 0xbb413482fd0c5e 0x9dc382861d05e2) (w 0xbf614789b714fe 0x7643b98ae10c59 0x5c08d84cd07ca 0x8d40a682330e7e)) (q (w 0x1c1430e82fd17e6 0x9cc134867714fe 0x9dc3848195051e 0x4cc4db82e10ebe) (w 0x1a1418c88e8832b 0x341c42b80890cfe 0xb8416f836e85fb 0x65409989b70623))) (q (q (w 0x17841db8386832b 0x215c31783a70802 0x128424e834510a6 0x9a41b787090c36) (w 0xb7c17682770142 0x4cc4db82e105e2 0x652099c1950166 0x1052099c1331a06)) (q (w 0x127c17b41958936 0x6040858b3905bf 0xbcc206804b198e 0x18b46ac83d1032a) (w 0x9240ec824b0c66 0x109c08d82b303de 0x9dc3ad8dc7029a 0x161c05b828f04e6)))))) (q (q (q (q (q (w 0x12e54e8133016a 0x13423880f10219 0x11c4088404d80fa 0x95c026817d00ea) (w 0xd6c0fc8998809b 0x5c131837b185a 0x2ba404140758c3e 0x8443e840838112)) (q (w 0x15c6ec87b10f8e 0x104c2e2410b826a 0x2ef468984290d0a 0x1aec0ee8ac5141a) (w 0x42c092808d0d72 0x20b2046cd5f026a 0x20c04688370d0a 0x357c09a8e03001a))) (q (q (w 0x1d4046c2cf02f6 0x380c1fc8677026a 0x344a03ac2370bc2 0x34506810d81be) (w 0x95c026801707ca 0x161c0ce81db00ea 0x18b41fc832905e6 0x5f2026ce03065a)) (q (w 0xaf459c807d0212 0x11c08d82150426 0x2ce2023c27315da 0xb3c28d817b0212) (w 0x1d66af8be3059a 0xb7a03ec42f0655 0x3da03ec07d0df2 0x85c5b88113093e)))) (q (q (q (w 0x1d40c0807d1672 0x14023c1ad008e 0x14146ac84d9009a 0x28413b8269065a) (w 0x642c380b7051e 0x12c54e8677004a 0x2d417a809d0652 0x11a026c2730266)) (q (w 0x14b4292800509b2 0x13431786331a96 0x642c380b704ee 0xca40258a9d0cee) (w 0x4cc05a82f5013a 0xb4a00cc49b04e6 0x32c41640479a76 0x4d4023804d823e))) (q (q (w 0x2840864047827a 0x380c1f28a0d0936 0x2a1c480407d84ee 0x17842e180df013b) (w 0x1dcc03e83f90c5e 0x380c24d826907ca 0x146a03ec49f04ee 0x23459c8cc903b2)) (q (w 0x143407b85e10212 0xa7c16782371a76 0x5c04c8337059a 0x2d405b80a104d2) (w 0x12c54e86770266 0x23da046c2770936 0x23403e883904fa 0x11c0258277093e))))) (q (q (q (q (w 0x2dc05a8a9d0936 0x3ac1c3407d8266 0xe941ad8a0d00b2 0x16633f842307ca) (w 0x2367078b951825 0x232075ca9d11f6 0x23626c8a9d0cee 0x9c449c8099002d)) (q (w 0x242c41e87fd0422 0x19dc00380eb011a 0x2d454e80470032 0x9dc03e8e0309b2) (w 0x126c09980b7093e 0x14ac2ba8004811b 0x23ac20080588133 0x10b202cc7eb1056))) (q (q (w 0xcdc18181d9059a 0x2343268d590132 0x126c33b827300fa 0x9dc09984d9153a) (w 0x235a03ec04b001a 0x23aa046cc0b17e2 0x16204cc9070926 0x231442888fb0c36)) (q (w 0x37c04c405991ee 0x37e13b833704d2 0xf7c055c1210155 0x2ac11e40eb92a6) (w 0x2dcc3948a47131a 0xde41b883690662 0x112c4cc80eb0e5e 0x100a055c7a70112)))) (q (q (q (w 0x2ac483861b074e 0x37c1fc862f0bc2 0x28413b82a300b2 0x19dc01285870016) (w 0x2d40068a9d008e 0x23424f8337016e 0x136c10c851f03e6 0x141c28285270996)) (q (w 0x12c00c849b00fa 0xa3c1398277153a 0x4cc01280b7000e 0x1fa025c8210033) (w 0x31b41a740598c36 0x12c00c80250b0e 0x2b141e140198266 0x49415286b907f2))) (q (q (w 0x1f1c1d3805900ae 0x20b448387ed11d6 0x114c14e8bdc8097 0x20ac41b883d0ffe) (w 0x27ac19f856c80fb 0xdb42608aa280ff 0x241c04e8098811b 0x27600b83e88133)) (q (w 0x222055c43b1209 0x18741ad40df8d0a 0x3de2038ba681d7 0x3ae41680eb1201) (w 0x356c14b8d570c31 0x64139827710ba 0x4460958be2821b 0xcdc0e0803310ad)))))))) (q (q (q (q (q (w 0x25fc57b8297001a 0x32e40ce82770032 0x42c15288ea8227 0x20b448387ed0e66) (w 0x46c69d803302f6 0xb34167804719b6 0x674139867712fe 0x32e40078ca5034a)) (q (w 0x44c52b82771b86 0x34ec03a85d88217 0x9cc13b82cd042a 0x32e400781a5033a) (w 0xb3c095810a80eb 0x444167410b97c6 0x221a03ac10b00ea 0x20c447888b0472))) (q (q (w 0x946648dc30a0a 0x178430682f1136e 0x42e54c80a1001e 0x223443f87670919) (w 0x3844da80831102 0x11140848c330a8e 0x11042af810b0cd2 0x5ec34680351532)) (q (w 0x76469d80a10032 0xb345ff823703aa 0x2b440078047059e 0x37a442e8cc10a2e) (w 0x1d413982770cee 0x15c05083a4806b 0x7543e3882d052e 0x35cc3098d3b0a2e)))) (q (q (q (w 0xcc484890711fe 0x295c03a827304ee 0xb3c09e82cd006a 0x142c0e3830c8067) (w 0x8ec309837f121e 0x247469688ff0aee 0x934123822709ce 0xcc66d805b16ce)) (q (w 0xd403a827304ee 0xce16682cf027a 0x93c6b9808917d9 0x9cc166803315a2) (w 0xce01a8a5700ea 0xcc30f88cf0219 0xf62019c075006a 0x1eb201ac16b036a))) (q (q (w 0x70c68e819b0042 0x233c01a867707b2 0x4bc05c40478c3e 0xa543c482cf00b7) (w 0x19dc51a8035001e 0x82a01ac0330526 0xce019803511a2 0x35544b483ff077d)) (q (w 0x17f41678289027a 0x19ac22286670d06 0x32e41ec40358cee 0x19dc5168cc1006a) (w 0x1d612380dc806b 0x8bc60389a703f5 0x20e33b8247036a 0x2d46528dc3077d))))) (q (q (q (q (w 0xb3c14b813d0d06 0xa4c0e9844504ea 0x1d8206ecc890cee 0x237447085b107e2) (w 0x3740038a7f0e0a 0x157c341829304ea 0xb3411b80351482 0xb84177855c81bb)) (q (w 0x8a4644867705ca 0xb3452080dd037a 0xd466084eb07b2 0x218447c40359972) (w 0x2634251849f1076 0x20ea06ec34b0e76 0x4f4050812f0242 0x24a41f8893a8217))) (q (q (w 0x42c14a884108a2 0x63c39d872f131a 0x93454c89370faa 0xb3c166813d1482) (w 0x44665c80351982 0x17f408589b502fd 0x74c33482951aaa 0xb3c33b8111088a)) (q (w 0x33045ac8a411532 0x2062085c0351972 0x39406d883b075e 0xd401988a90216) (w 0x37201ac0350462 0x4f40b487fb194a 0x22a4118844b059e 0xd449f8a570066)))) (w 0x1bb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5821333838919515698717910129434638),(1,163425616528745694349412614150),(2,1026919682631073927),(4,1089994813539852402),(6,1425454),(7,123160269013145),(8,626472924403062544563535626432),(9,9335178538109449797784),(10,869281598091829295),(11,1572993),(12,136901748482199),(13,8486475161390424465556),(16,136905372786883),(25,123160269168827),(26,76473708684614780268699745),(27,136354341593216),(28,15571148935),(29,981890282352812125),(30,34155991763778151360233489),(31,75264524615070225643348097),(32,136123913954124955811270482328714163101705),(33,8412557568609952710808),(34,75566571647587284057178284),(35,5111783781664520795207335058661510),(36,4787228084062259559890915496788112),(37,2776772207771047888060066885443922208038846486),(38,1008911880251703329),(41,129660651726828612811481105),(44,1982583),(45,1004391237791441030),(46,999887088877969543),(58,106665581338793),(59,7711639835105849180297),(61,1008911880251736097),(62,41875550224951557069972388294693617694),(63,76473745596118427655225504),(64,10551803340134145040398),(65,71334851474416990177034409),(66,309514329630138465305336471574),(67,38689980069129532876251158),(68,106111462809647),(69,316947410253449492811305132054),(70,72543740508636459119542414),(72,1139548710609158337),(73,8458049558437021455910275148619795),(74,2454456315755130886241908385038350),(76,4908922549543589551587588256972822),(78,28724166774),(82,11141374087),(85,1080987066072694873),(87,1117015865373171770),(88,999886538719502471),(89,10671546392),(96,75567014391967451685560449),(97,14508844018487257410486289),(99,9335178538108107268248),(101,1008911879848075295),(102,500937519657846373401418218439640974368816),(105,4722897960957357850649),(107,4868318094491855167509125233115150),(110,614085967559564183404096192609),(111,106110456176687),(112,127008761061545),(113,12765628834200420605963),(115,138555110064257),(116,10551749296938616569873),(117,569520123746920986510608252950),(122,136355549028477),(123,139104932864213),(125,1117024663882965179),(126,132507057856705),(128,38689980181750314919845938),(129,567632530902230831974218752950546626658346),(130,136903694655654),(131,73148535419304704906485931),(134,9298280534813705658540),(135,122407908650548009959440401),(139,8929061900173704495238),(140,869283248903168134),(142,15503589551),(145,1288047087694594062),(146,1288047087694561294),(147,1288046537603203086),(152,27808651527885493341773846),(154,1008893188151312417),(157,999886538786652295),(161,623996740063539188497021026335),(164,1035937327380496551),(167,233104854663281),(173,1121529913449103539),(175,1135041812513890484),(183,132506990280849),(185,111829992263927382047154226),(186,106390195055573522862243872),(191,19261292662),(194,708174850526816272957429399599),(195,1080970025589129360),(196,873804442327425194),(197,8191232666322494161030),(198,29922832695026112912244742),(200,13020520582),(201,138005152481459),(203,14905419600110310195234),(204,13020536966),(205,13020602502),(212,75264561580628611484205224),(215,1044957173837734016),(216,1135043456143466526),(217,747788327911460538984306098190),(220,14508844018487257410519054),(221,111225898316026437949849648),(225,1035923583082487942),(226,126455784022190),(229,1135044011536818345),(230,12987084341975510679577),(231,8412715218239430983822),(232,873794545783136407),(235,1310849),(246,1589803657770385434),(250,38689980141187128122269722),(251,810746350761476216),(254,1080947480969076759),(255,15571148995),(256,131953140752496),(257,9335065933273680707744),(258,38884462527692584542482336373040078880),(259,16175112400),(260,136904701657289),(261,1589426),(263,10738720903),(270,15101075613),(271,38689980181750314919845970),(285,9150666051479267565736),(288,8633945489401927565418),(290,61149356163834649398164276111397879856),(298,708177870627728981489564778525),(301,9224489062618304454785),(303,10588994080701652656157),(304,11142342353119804121105),(306,235303877918833),(311,76170370064718250629636177),(312,38689980096168722826518553),(316,139105066909899),(321,5801348568476083368658189708288032),(322,708174244883314844925967597600),(323,4908939881611055290615175746797718),(325,623997044435203780252201066682),(326,14899871939),(333,133053390643369),(338,34759975017676365386424334),(339,9298244509318241714379),(340,139104932790453),(346,1089977221353717857),(348,1139543212648169641),(351,11585118260681968443421),(353,438263116030272468278537609233),(355,14508844018487257410519057),(357,4564091869070516954134489620291728),(362,5111788738866246262220593204781250),(363,95206265867811681332355089),(364,76473708765680674818171053),(365,8855491120847081283680),(366,1135044561695826115),(369,14508844000472858901004305),(371,1058448728514478215),(372,12953297041),(373,4243165518151660650518),(380,75264635376617605215723698),(381,9187577550722097668230),(382,75262827370481012486225967),(385,76171514195260712320131240),(386,864774693553692689),(387,1117024664687747178),(392,14899765390),(393,1117024663614005338),(394,16980467937),(395,788223403882643607),(397,1117024659587473438),(398,74962034901235487602073643),(399,1117024664419311718),(400,94906506713487256108621874),(401,75566534722570091492491406),(405,936859786657513607),(407,896343550772709526475916542026),(409,9298240005718076661856),(411,138554573062273),(412,4722897970853768290330),(415,9187505493132019638466),(417,128657491853515),(419,1540295949653000262),(420,12987084341976047943712),(421,12987084341976316444704),(422,76473782548136324712734877),(427,1139543211977171160),(428,1558296054712647706),(429,4722897925219941564438),(432,76171514204273412018749620),(433,6369300612288459074867893543829551),(441,7505115550093248009750285254524978),(442,981883686357368922),(443,1558296054712647754),(444,12987084341976316379168),(446,12987084341976316444752),(450,34759975017676365386432537),(459,1558295504352788506),(461,96768768532615),(463,1080987070167130256),(465,8855491099955487432747),(466,4722897925219941531662),(468,14508844000472858901004302),(471,12953313437),(473,708177872841491411418101317646),(474,16242155731),(476,8892199937224146747512),(477,1139547610426065065),(478,7545972485668620737230982064013362),(479,4722897960958163615776),(480,139104932921525),(483,626470506366924346622926667952),(484,1126033512673779925),(485,1080962878159519856),(491,12987016787981636993041),(492,125356406571176),(493,10551803340134145040406),(495,27717009526),(497,28992077942),(498,28186771574),(499,27918336118),(500,28723642486),(502,28455207030),(503,1558357077607989274),(505,4722897960957895114784),(507,4612217505313006092368),(509,136905507012789),(510,4722884455657577693222),(513,4722897971405067665490),(514,9335137989217176010933),(516,27717009523),(517,4722897960958163550240),(525,4722897940614983598106),(526,4722884455657577725994),(527,4722897934017108459558),(528,38689205310399630700445727),(534,1008928924963438639),(536,1414228693244788762),(539,73752740142237981417889875),(548,1080963428250927248),(551,1085496717578076284),(552,1094473127285817464),(558,1630343),(559,122059750490247),(561,42041906575762947783960424717118472348),(567,626466576841461225469628711106),(575,133053390684326),(576,138005018714313),(586,4929100956766594824765854548615199),(595,132504641331335),(596,1080969473349263407),(602,129207314727054),(615,619037123143232545580559614108),(616,76473450479738993033724076),(618,8892339555959487955040),(619,9335137990867651600585),(620,16242229475),(621,16242262243),(626,127003861852295),(632,11879653526),(646,9335178535360402374833),(648,8855274904080005603375),(649,10589300351865197027342),(651,122608499892383),(653,8855504605810728960144),(654,11946672280),(664,1080992019110232232),(665,1117020816129196200),(666,1117024664621220008),(668,9224471048770289459378),(672,12765583798204147130397),(678,14631510227),(684,1062978720112394410),(685,1126029113016328365),(695,1139548160987594933),(707,1171591),(708,999887088878010513),(709,76171551088751611135492266),(712,12953395345),(725,4243165518152600174618),(728,13577348635934797389872),(730,37783322706010695080042525),(731,126458938482893),(734,106390084321065885076029457),(744,1121529364297031849),(746,122059079401547),(759,614092315121309640780722897090),(775,1135041812513849524),(778,86441553675605619815735313),(780,76171514204273412018692263),(814,15680781871742624333872),(835,14351864145614343323654),(836,1035949973643051142),(837,9298275989428407902297),(839,129660319644891343849947155),(843,3481969),(844,134705208270944),(845,3547451),(847,1359895),(848,1581089),(849,3481873),(850,3514641),(852,14315123789751604543522),(853,14499591230488700059682),(854,3449113),(876,3481903),(878,316946806048744545341571121166),(894,2974049),(902,9224430507026720178350),(912,3383643),(915,3514715),(923,1013431976244936864),(932,1053944579131490446),(938,3416427),(939,3481963),(940,12953395367),(948,15705358563),(953,3449203),(961,136355079839911),(963,12765709898993713274909),(964,1458311),(968,129207382008018),(979,1134990677303369817),(980,9298240006267967594700),(988,106664641618063),(993,15503999111),(1024,16309272795),(1028,16980533470),(1040,14899962043),(1055,1053944579131293831),(1056,15503581334),(1060,1026944424327389378),(1061,8412584591307564245134),(1062,11585118278274758623261),(1067,15033483360),(1070,1026919683100868776),(1072,10551947470165694996505),(1074,9261274451721691979819),(1077,9298140900131283918875),(1078,2089335797133173826439968242941962),(1082,1135006073687965820),(1085,76473782561663619088154780),(1127,1876088),(1142,75567051298966944991264936),(1184,8264925050529462878257),(1188,1026942225639678146),(1189,122059348320398),(1211,8855473062466563088465),(1212,3481959),(1214,126455783997608),(1215,16174817453),(1217,626473226154857061359633563802),(1218,68916963049800270660255886),(1221,1026937277300359313),(1222,3547423),(1225,11745304711),(1238,127007552954503),(1239,10551947470165694996494),(1241,11142315338119512449038),(1242,136355684073591),(1243,13020586118),(1245,8634076145474074149062),(1249,995401079087431770),(1250,1139543212648366288),(1254,132506252411040),(1256,999895335282401434),(1258,3514721),(1263,3416379),(1266,1572998),(1268,8412728729038447321282),(1269,9335079445721628819616),(1272,9335079445720152416409),(1273,9335079445721964413122),(1276,11946606631),(1277,1117027412326547608),(1278,111063963394207),(1286,3449175),(1292,3547439),(1293,127005539819670),(1296,3514655),(1297,1121529912374952103),(1298,136354475204704),(1300,9298028306845622304814),(1301,1135044011537268886),(1303,136351925067834),(1306,1126006022265520301),(1310,96217939001494),(1311,16241918071),(1312,16174817455),(1313,16980361435),(1314,2048225),(1315,3416411),(1316,1008928377019531360),(1317,15975150616248928559146),(1321,9298028305192797995054),(1323,138555109933185),(1324,1117015863494451230),(1325,136354475286641),(1328,15101075609),(1330,67103057725954976705020038),(1331,126458401448070),(1333,68917073707744515891708064),(1338,127558852591791),(1343,15503745190),(1352,114362766712991),(1356,136355549806721),(1358,2040037),(1362,1135030266030686301),(1365,1040453573673074823),(1366,94905289007684416478355482),(1367,1103505068572344472),(1373,8117346603139205382289),(1377,9298212957725321977899),(1378,3416435),(1380,999913478230827143),(1381,14020628948305098670140),(1384,16174817449),(1385,9150639005139001606187),(1386,1085492868750647490),(1387,106114483224721),(1389,87971601760391),(1391,1139543212648317098),(1393,16174817425),(1399,96218677321870),(1400,16443654355),(1403,623997044361407791257663946920),(1408,132506252443864),(1411,12886204559),(1412,67103463612887336456732814),(1413,999913479774462087),(1416,1126029663980224636),(1418,13577366650333239574576),(1419,3449191),(1421,1026942225639629000),(1422,1008911880251637793),(1423,74962293209726508034818248),(1425,9187505493132019597506),(1427,8855274911783164182555),(1430,108203214796074095909085222),(1431,76170628670473784838586524),(1435,4929190102657770195420293478498458),(1438,139104597319899),(1441,41208988833448432568378565383573209119),(1442,1288047087694594073),(1448,4612217496515839148106),(1449,8486502187386302218374),(1450,15503736999),(1451,10551947470165694996502),(1452,1116991675178483832),(1453,13356005721448725102666),(1455,132506252296327),(1456,12953297049),(1461,316941969755170267668999782422),(1463,16309272763),(1465,12765709902292852490266),(1466,67103057725954977309114512),(1467,1026919682631073959),(1475,1035925232752582790),(1480,16309379294),(1481,126456790663342),(1482,139104932831445),(1486,11342651527),(1490,1139543210835968173),(1492,97867676196999),(1494,122059750981767),(1497,8929260061856380600488),(1498,1094503917571063974),(1504,129207314808974),(1506,837765749569536142),(1510,132504104468625),(1513,1121530463741853863),(1514,1135026963334570077),(1519,1080992019110232231),(1520,1126036812349456565),(1523,12765561280205473407007),(1525,139104933011692),(1531,1288079523287638041),(1536,1581105),(1539,106664440488102),(1542,4464481378051263963150),(1543,9335174031211019157681),(1546,1288046537603227665),(1548,626472924218563573681246240962),(1556,9335174029561080225960),(1563,9298244509318174605513),(1564,16308986022),(1571,70428415494721391773728902),(1572,1126032413766205645),(1573,11585037196439035723823),(1576,1139548161054744811),(1577,136905372786904),(1588,7084346957107501006992),(1589,127006613569711),(1590,15772401851),(1591,13355929156955920621615),(1592,136905506881717),(1593,9298244509318174679241),(1596,1139548161054744749),(1598,264946673646399610962649014289),(1604,1589382),(1605,16980467934),(1606,13208765037980051890274),(1609,1359923),(1614,1117024664621293736),(1617,111230362982079011971014764),(1618,136354475475033),(1623,132506722246832),(1625,801736951543824535),(1628,12953444525),(1632,12953444521),(1636,127558382452825),(1642,16980361403),(1643,1925339),(1646,67103426606785008896229518),(1649,9187491977931131117702),(1652,1121530463741403303),(1653,810742502202335366),(1654,1121530463741403286),(1655,7121168378859754864656),(1659,136905574195431),(1660,15101075615),(1662,12953313425),(1664,13020553383),(1669,136904768397462),(1674,1135012665723953243),(1677,977369640429871238),(1685,1094501165839032494),(1688,1026923531391565992),(1695,16308985991),(1697,1026923530921762951),(1700,12618117945200270843926),(1706,15503605935),(1708,1135044011537268916),(1711,139104932995265),(1714,70727990267133884027461647),(1718,136901278662824),(1719,8633778846316015902747),(1721,1008905284121591904),(1725,711654509138894875),(1727,837756402310529047),(1729,11141324935),(1731,15503401095),(1733,1040453573673099399),(1736,1085496717913841799),(1749,1139543212648169648),(1766,96218677297287),(1769,123160268374106),(1771,122605210910736),(1793,16242229367),(1797,1126029112546640046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1428847 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23940a182690415 0x376019803501ba 0x37606e84a31075 0x6d414d82dd180d) (w 0xefa085c677048e 0x37435083ff0c2e 0x446006803514ae 0x39413780a916d5)) (q (w 0x1ff4345883d14a6 0x2d841d7816d059a 0x4442258aa5059e 0xd452b86a10832) (w 0x28bc1324111801a 0xd2c4ea8a41114a 0x295c08888ab0896 0xcc00680350d42))) (q (q (w 0x2be0198111015e 0x22ac40d80811079 0x44e05481248223 0x31e208dc57f078d) (w 0x96c1a6857f08c6 0x20b208fc67714ae 0x187404341218946 0x15bc19b41259ba6)) (q (w 0x284097882d024a 0x9d46aa82951202 0x20b2095c13d0cee 0x496050812f024a) (w 0x180c1448a5b052a 0x4ce09e86770cce 0x2422092c13d0249 0x8a430c858b048a)))) (q (q (q (w 0x1a5c0928297052a 0x4cc4858337029e 0x19dc48084d90c3a 0x4ae11b812b120a) (w 0xc5a099cb571ba5 0x23ac07282b103ba 0xafc4068b61093e 0x242c09986b913be)) (q (w 0x2840978667105a 0x355442082690512 0xb34167813d0256 0x19dc0418d731482) (w 0x20e019889b1972 0x10c2095c99310ad 0x6f46e6878903ba 0x50c095805a8287))) (q (q (w 0x1ae44ef88eb01ca 0x4bc41680a10266 0x127c019889b027a 0xf7c3b085b080b7) (w 0x18744848a5b046e 0x24044828ced059a 0xa544208a410512 0x1d46b982cf00b6)) (q (w 0x32e446580830abe 0x1dcc066837280b7 0x26d41f683e50d2e 0x8dc12682290b16) (w 0x136401a80dd1532 0xa2413a8ced059a 0xa5442082691482 0x16c65c8677052e))))) (q (q (q (q (w 0x167c1bf8dd680eb 0x127c47a40838a16 0x185c1f686970106 0x33624f88f08107) (w 0x3740578a990106 0x93c11b805b0436 0x19740a74083849a 0xcdc3d380ab1992)) (q (w 0x2d843c388048157 0x22c39787e30e42 0x208c1d3837f0b7a 0x229c45588990f7a) (w 0x2d84055408b914a 0xcdc20583f317aa 0x1f1421087b48157 0xcdc055837f04de))) (q (q (w 0xe9c22581308157 0x294c47a8837126a 0x8dc30e808b0156 0x1534638408b866e) (w 0xcc33b808b17c2 0x4bc050805b0436 0x4f403a824d049e 0x4a045c083093e)) (q (w 0x19dc1548603018a 0x20cc04280cc8027 0x22c450892b12ee 0x93c12680830026) (w 0x4bc050805b0066 0x4e166813d00ea 0x6fc53f89930335 0x327419540838026)))) (q (q (q (w 0xe7c08340858a6a 0x2143178525082a 0x1d2453a85070aa2 0x2e418b8587004a) (w 0xa24127819f0066 0x4bc0418d5504ea 0x29fc635824d00ea 0x4e1678013037e)) (q (w 0x1d60098cb91ad9 0x2bc085849f06e9 0x32e410d8033006a 0x1d2009c01300b6) (w 0x2402009c0131982 0x54070889b024a 0xa5c31683370b9e 0x72c12c85170526))) (q (q (w 0x3416681d503b2 0x233c1ec80130066 0x11fa00ac2cf0c3e 0xb341dd81d5181e) (w 0xcc1ec80151abe 0x203200ac61f119e 0x2b5c09a403585d2 0x1bd45108861027a)) (q (w 0x1fb408a80e5055a 0x3c24f88eb0242 0x16e01980131136 0xcdc2e786511945) (w 0x19ac149847f1216 0x2f9c11284450356 0xcc452386970db2 0x156c2ab86b90d7a)))))) (q (q (q (q (q (w 0x1fb433b820510c2 0x85411b813d001e 0x128c4168057041a 0x3444d8905059e) (w 0x9443e380330026 0x1d66e98015059a 0x1f1c4a0813505c5 0x9441664083822a)) (q (w 0x3c0068083010b 0xa4c0d58013120a 0x16c13482950142 0xb3a041c01500ea) (w 0xa54041882d025e 0x5403a805b04d2 0x5202dc01512fe 0x14c36d407592fe))) (q (q (w 0x11c40d5822511ea 0x1f440bd847f00ae 0x8541288beb0cd6 0xcdc45282cd046e) (w 0x3c33b811500ea 0x2240eb813d01be 0xcc009800d00b6 0x128c41b4015802a)) (q (w 0x1d4009800d01be 0x22200ac05b002a 0xd2029c82d14b2 0x2a40438135027e) (w 0x226c24f88eb144a 0x224029800f0fda 0xcc00680151532 0x218201ac0130946)))) (q (q (q (w 0x2f3409a405b82fe 0x3c01a84a3027a 0x135401a40758026 0x94c08f83e88107) (w 0x23ac4308a210106 0x542518053093e 0x226c4658035001a 0x4c00787ed0066)) (q (w 0x1d600a8a2500ea 0x295c129811b023d 0x20c56883d88107 0x22434188e5123a) (w 0x3400a803500ea 0x2b4c5a140158026 0x22434188a911f2 0x8144754035801a))) (q (q (w 0x97402980351136 0xb346af813d046e 0x16a01ac00d059e 0x14e52b8a250d42) (w 0xfe413482750131 0x14c67b862f12fa 0x20b434c88eb0152 0x67c007889b0fda)) (q (w 0x4c00a84a3006a 0x2b8c3eb40538066 0x51c5a2851300ae 0x20f445587fd10d6) (w 0x224341867f0482 0x34251803500a6 0xcc2c68013001e 0xa4c27e85ee80a7))))) (q (q (q (q (w 0x17f4144860709b2 0x68c6af84d118a2 0x19dc0098e0b002a 0x19dc47640758066) (w 0xfe41c24083833e 0x21ac04181a9127a 0x1ff447d883d028e 0x34044867f14ae)) (q (w 0x1d400a819f001e 0x1d6019801300a6 0x18b426c80fd0089 0x68c33b808319ee) (w 0x15c65282a4808b 0xb3c12e813d0f8e 0x3c3f6800d059a 0x23ac41689070026))) (q (q (w 0x5403a8699008a 0x11602980330026 0x11413a853912f9 0x4c33b80750d32) (w 0x128c0298015033e 0xc74341889a808b 0x127c022405395a6 0x2a640638336808b)) (q (w 0x54009800f0cee 0x40914075808a 0x6fc61c400181ca 0x8601088dc8107) (w 0x6ba043c72706b1 0x6fc1168d1b188e 0x4c33c408b8046 0x6d46984099948a)))) (q (q (q (w 0x2ae14b82951972 0x3562057c49b0065 0x18f45ba8af709fe 0x7da063c19d0cf2) (w 0x33b40da82891972 0xdc30f8297052a 0x6bc5338984819b 0x2a743448c4705c2)) (q (w 0x8b41b08605006e 0x8c0df8ce90452 0x940c840dd806e 0x1ee4046c235011a) (w 0x414144828b14fe 0x374149847f059e 0x2e206ec24d006e 0x141c046802500ce))) (q (q (w 0x314196853114fe 0x11fc16781050782 0x26431c84db006e 0x8b4301884a8133) (w 0x2a7406e809919d2 0x266123824d006e 0x33a411685f91095 0x90c04c84510526)) (q (w 0x187c06682cd048e 0x66204cc037153a 0xd441b640cd8046 0xc4406640dd86de) (w 0x28842cf8284819b 0x37e1ef83e90ec2 0x8c0ea80cd19d5 0xbe402c40cd859a))))))) (q (q (q (q (q (q (w 0x386317862d09fa 0xd6c07085f900b1 0x33bc44d880d01a2 0xdc09e817902da) (w 0x224167816100d6 0x3340cf81c3030e 0xa3c01180a1001a 0x3860b28ce2819b)) (q (w 0x8c167812d00d1 0xb3403982ce80d3 0x336066806900e7 0x18407ec2fd136d) (w 0x3f41494061803a 0x1e455580ea81fb 0x226c40680d1059a 0x4f40bc816d19de))) (q (q (w 0x18467e80fd059e 0xa4c050808900d6 0x17d42864061806e 0x2b2c651406b8c6e) (w 0xb24525876d0f42 0x55c406890b0666 0x240c0f380c3105a 0x22444d87c7120a)) (q (w 0x3ae1668237027a 0x20f2083c25f07b5 0x42e56187d70186 0x1c2c380251309) (w 0x64c31782fb080e 0x3ac0b28679000f 0x112423f8b9100d6 0xa4c0508a9d059a)))) (q (q (q (w 0x340668061006e 0xdc54e800680c3 0x3360ec815a800f 0x6ca030c061059d) (w 0x20d2075c2211aca 0x277c62582ad1ade 0xea208dc0eb0daa 0x1ef441180571afe)) (q (w 0x1f6402b8112823f 0x952089c7ff0f66 0x2884089811b0592 0x59408f80eb0db6) (w 0x8dc09e817902e2 0x3453082cd059e 0xa5413482970356 0x1641f6411b80c2))) (q (q (w 0x8dc03580eb0db2 0xa5c0d5800d059a 0x1ae01b811b00c2 0x47a08dc179059d) (w 0x59403581218a22 0x3408d82cf027a 0x18453082970356 0xdc402c80de80d7)) (q (w 0x300428484ff14ca 0x2984167813d02e2 0x2e4430c8a2b0382 0xa5c0358315052a) (w 0x29aa06fc03700c2 0x4960bc838f0e6e 0x494167816501bd 0x1864515852509fe))))) (q (q (q (q (w 0x2a7403583151722 0xdc0308295052e 0x1bd42da808680d7 0xb2406d884d0836) (w 0x242c55288eb120e 0x20346458cd71722 0x36c52488ea810f 0x277c15582b10592)) (q (w 0x240c0f382210daa 0x21e044880d010e 0x6ac167894102ae 0x18414a8269052e) (w 0x22403589051136 0x5842c440df801a 0x21a06fc06101be 0xb3c0b682cd046e))) (q (q (w 0xa5413482970356 0x224035889b00c2 0x2a43f64087801a 0x2884040880d02d2) (w 0x15c1d482250db6 0xb3c3e38941027a 0x241406f882d010e 0xa5c0d5806b1136)) (q (w 0x264006808900c2 0x8c08c82ce80c3 0x2a62035c293052a 0x3f414b40878236) (w 0x5846c5836d09fe 0x340308087059e 0xcb412680790a62 0xf0416682a900e6)))) (q (q (q (w 0x21c1678179066e 0x21454e885d00c2 0x1644030808700d6 0x11fc06682cc80d7) (w 0x1ce3ac8293033e 0x2160068ad304c1 0xb1a043c8090535 0x21c0068ad3047e)) (q (w 0x206441d80d11916 0xb3c09e817102ca 0x2a6434088a90faa 0x30040dc409981ce) (w 0xb3c066c171164e 0x33e418d814500ae 0x21c183800d03ce 0x1f444f887f71916))) (q (q (w 0x39c04c88a511ba 0x1840d080731532 0x454066407380d6 0x51402b8c8b0746) (w 0x2a6446e89f10fee 0x260a043c91701ce 0xc4c06782d90c82 0xb4411b8c7d0372)) (q (w 0x1fdc0a2808713d6 0x1f441d189f100ae 0x245c45283cb11ba 0x3464583071532) (w 0x302043c0e7030e 0x20418988190c76 0x1fec51081450c2a 0x21402b89f10db6)))))) (q (q (q (q (q (w 0x22a448e87d511ca 0x2a6400680870d02 0x102042c0e71916 0x1c403784f50392) (w 0x9b42cb85950b1e 0xabc158853f04fe 0x622020c4cd0cde 0x43a037c68111ca)) (q (w 0x1c405f80bd078a 0x1ba4053802b0542 0x1aa40cb86ab0d0e 0xcc41974087828a) (w 0xdc42ca830106ce 0xb4287807109e6 0x21a038c6810cde 0xb3411b80710126))) (q (q (w 0x1bc0f18b5904f6 0x1a8c02081dd03d6 0x277c3aa86ad162e 0x26bc35c86bb0d7a) (w 0x394471886f1236 0x2024340893b099a 0x1a3c3bb4041828a 0xeb405180970b8e)) (q (w 0x1be072866f04da 0x19bc1de82c10641 0xdba038cac513be 0x14fc198858f191a) (w 0x1ae43aa866f0a86 0x2cb2043c6bb162e 0x78c11a86a90356 0x1c4135808703ba)))) (q (q (q (w 0x19bc35c86bb162e 0x2fdc3bd84cd0d02 0x14402a806f0d0e 0x1fec40c8041009e) (w 0x239449d89f1099a 0x246c43788e30faa 0x3d434088a9123a 0x8ec18f8313060e)) (q (w 0x202410e8c8b09b6 0x39c0428a431532 0x28346a44041822a 0x1fdc34f83db0d76) (w 0x80449a814113e2 0x229449b88dd0fa2 0x8740208815122e 0x21452188090626))) (q (q (w 0x2a62020c0e71532 0x184020831b19f2 0x32020c07300d6 0x14665c82cd0586) (w 0x33b402acac901c1 0xf2c0c386030552 0x594424883700a2 0x2a7403f80f7027a)) (q (w 0x322c49687d111ba 0x19c115831680df 0x33b467480c5011a 0xb3c30182cd0552) (w 0xe9c2a04071830e 0x55c36a8815148e 0x1441d188370442 0xb3409e800d046e))))) (q (q (q (q (w 0x11fc0eb8cb90356 0x1bc48280710796 0x202449688f5126a 0x23744528c8b1486) (w 0x13fc2ea40518fa2 0x23d46ac845317ce 0xa5466b8b9100d2 0x9a4496829312fa)) (q (w 0x277c52382bf155a 0x3402b81230d72 0x2c9c65c89390fa2 0x5c40b28815106e) (w 0x22940d181d7027a 0x41a037c051066e 0xa4c14b82690142 0x1fc100818680ff))) (q (q (w 0x20540a58939106e 0x29843fb87d1043a 0xcdc03783cb19f2 0x1ac03088a500a2) (w 0x2522028c04100e6 0x2c6c25e83671196 0x10c2037c6290cda 0x1b5406d829513be)) (q (w 0x374110880d00d2 0x81417f81e702ae 0x226c465890311d6 0x6ac09e800d153a) (w 0x130c0c5884880d3 0x197c300806902ca 0x2a7427f806f0c5e 0x11fc0e08a430cf2)))) (q (q (q (w 0x202426d8209030e 0x1a616682371916 0x1be15885bf068d 0x1bc6bd80d11055) (w 0x61408981e70a86 0x1d545068a210506 0x1b5c36d833113be 0x484075835f0daa)) (q (w 0x298410e8165067e 0x1be1fc813d153a 0x23ac20a815d0409 0xc0417f806f1136) (w 0x14040ff865f0c02 0x84c034862d0c66 0x33ac16682370a36 0x136c0d581c10412))) (q (q (w 0x290c404847f1766 0x3454e8c8b0cf2 0x19bc167813d030e 0x1a14020807300d6) (w 0x11fa034c06100a2 0x20240df8a7f00e2 0x30a4002811680df 0x1a465c880900de)) (q (w 0x10454e807300d6 0x28a46808c06800b 0x2f7a034c21b11d2 0x31c41fd8293065a) (w 0xcf4591406f84ea 0x133428489330c66 0x1aec58b84f909ee 0xdac41e830107b6)))))))) (q (q (q (q (q (q (q (w 0x284116816506da 0xa5416682cf1092 0x6ac5e986190c0a 0x206c49588e9153a) (w 0x1c6037893d043a 0xa4c08282890515 0x206c0a5806f00e2 0x22ac3378069043a)) (q (w 0x1a619b8a610ffa 0xb3c082833f00a9 0x6fc420811d1452 0xcdc54e821b00d2) (w 0x61c23f405591d2 0x2e4436c82250356 0x6e40888ac30d7a 0x206c41e80d100ae))) (q (q (w 0x8fc09e817102ca 0x1f5c02a800d059e 0x19f400283371156 0x184035804100a2) (w 0x2940968b52800b 0x291c1d683ee8083 0x21ac35c886d0ab2 0x7740ef81e511f6)) (q (w 0x30c66b83b30752 0x24f441e810b00ae 0x247c45587d71256 0x2194025405191ce) (w 0x19fc3e3882d0186 0xfc062804100a2 0x9742d185a7027a 0x9d416682cf046e)))) (q (q (q (w 0x33dc050826904f6 0x64c31685290c5e 0x141498679052e 0x1430f82930772) (w 0x13bc2998cae807f 0x15c63e8001046e 0x22ac3eb893311f6 0xd8c16b88f88003)) (q (w 0x433d88a90faa 0x16cc2408b910c82 0xafa000c1b114ae 0x20435c89df1926) (w 0x22a43ea881900ae 0x5c40bc813d0cf6 0x12e52b81650362 0x23ec14b80a10129))) (q (q (w 0x1ff449e893f19ae 0x1f5c02b881b02ee 0x14609e817102f2 0x157c63785bf1819) (w 0x26cc15882370b5a 0x1b6402889331586 0x1ae435e89df0eaa 0x206c02b80d10222)) (q (w 0x22ac3eb893d0ffa 0x6c4000804b127e 0x5e40bb817102ca 0x295c1c68679027a) (w 0x2d6433d88748003 0xfc00082ce8097 0x15c1d24001800a 0x24043e3882d0c3a))))) (q (q (q (q (w 0x9742d38041000e 0x14a4167813d059a 0x2840c98cf70c5a 0xdc0448293052e) (w 0x600286790002 0xa246858cf7050d 0xa9a003c28f04ea 0x322201fc36b0a92)) (q (w 0xa540e280230042 0x1e166858d000e 0x2a74166825316ed 0x13fc2d44007800e) (w 0x2cbc2438a6b06ba 0x7c5c382d5043a 0x273439b84c7039e 0x44a010c38d040e))) (q (q (w 0x89436d8a210102 0x104027803e8083 0x2dd43c185a9023e 0x5dc0b881650362) (w 0x8dc12e8021027a 0xe340d58679001a 0x86003803714ae 0xb5409282cb098d)) (q (w 0x15240e189bb186e 0xdb41b3801f06aa 0x8465785ad0f06 0x295c1c6828d040e) (w 0x19e40008007006e 0x2c2a000c005001a 0x24f2003c1c30292 0x295c01b40098012)))) (q (q (q (w 0x145688000803f 0x322c52180348003 0x2b4a010c2cf02ae 0xb1a01acd5f1916) (w 0x169c1b6403f81a2 0xa4c048812d0f06 0x357c1678679052a 0x6340814041859a)) (q (w 0x23e4015802d0c76 0x36c06a80d900da 0xac416280ff019e 0x1a9402082691896) (w 0x88c36a86db13be 0x29640ae87fb1262 0x8dc12e87d5007e 0xdc167813d059a))) (q (q (w 0x284175402b9abe 0xc043c18331052e 0x169c226836d06d6 0x19e431d809111f2) (w 0xb3413d802b009e 0x202415a868316b2 0xd45688d5f006e 0x3434188a91032)) (q (w 0x357c01b80211916 0xb656880048057 0x337201ac8cb0335 0x18c25380b7080a) (w 0x1f1c01f8a59006a 0x35cc166823704ba 0x226c465880d005a 0x4f4010800d0056)))))) (q (q (q (q (q (w 0xdc6458053059e 0xae00280011abe 0x2e940b783830091 0x8401582530afe) (w 0x8600280011916 0x80c26384d713e5 0xae1c6820713d6 0x2442d189fb0cd9)) (q (w 0x2c041668d5f0cf2 0xe3410389f113e6 0x19a457884ce805b 0x59425e84d70c76) (w 0x2e44db8290806b 0xc2418585af170e 0xd41ab89bb064e 0xac0b2802d05e6))) (q (q (w 0x874146820713e2 0x20246458021071a 0x1452080050002 0x424d80448003) (w 0x4c41348436800b 0x2034552813f020e 0x8648580a911d6 0xae167816d030d)) (q (w 0x21ec3348b951449 0x2034010813f00b6 0x127c41688eb0056 0x226c3f686990946) (w 0x54006800f0112 0x1424d801300ea 0x3352000c0010cee 0xc0a002c0010066)))) (q (q (q (w 0xb345c98d2b0396 0x4e0198678801f 0x3e0078b550525 0x14242cd84090ec1) (w 0x8dc00780191456 0x4c3218907059a 0x232c4858c6d05b6 0xcdc0068089120a)) (q (w 0x40198005003e 0xadc094808a801f 0x43414982cd0452 0xb3c0078cb90156) (w 0x1400f8337153a 0x32ca002c0010066 0x298405581650032 0x407d8a9d059e))) (q (q (w 0x3ea007c0050936 0x4e00080050936 0x35c1d480a90ff9 0x1f5c1fb87ce802b) (w 0x1f400a80570fa2 0x130411b862f0bc2 0xb3428481ab06e2 0x4345158297018e)) (q (w 0x3428e801904e6 0x5e409e8a61153a 0x2084167816502e2 0x3354004866f18da) (w 0x126c0008013001e 0x1641fb4009800a 0x15c3e887d70f9e 0x1b740fe83a8802b))))) (q (q (q (q (w 0xb3403e8237002a 0xf5428484c306e2 0x61c3078d5902be 0x4f4530800d0bc2) (w 0xb3c0b2817102f2 0x13045ba40158356 0x2f4c317862d09fe 0xb3c0b28179002a)) (q (w 0x3c636882119aa 0x1424d80130012 0x6414b40098002 0x4c004800f8526) (w 0x38451140098002 0x9dc69f8a35052a 0xb3c00780090c86 0x1600080050026))) (q (q (w 0x288c5b784b90065 0x144bf800f059e 0x31455740098002 0x314c67b8c7301c2) (w 0xb346368a41038a 0xa5400485d1008e 0x3c4bf810d1a86 0x454e82cf1abe)) (q (w 0x335400f4009800a 0x10a007c0090002 0x25fc02581a704e6 0x19e431e8ad1006e) (w 0x3c0b281770012 0x2bc16780050002 0x2cc56d40018002 0x4f43df8b1d02a2)))) (q (q (q (w 0x34fc00089e4800b 0x22fc0b988b08013 0x3e70188bb1172 0x22fa009c3e50ee6) (w 0x5c45d88b90202 0x20940a087be802b 0x1d400b4019900e 0x8625189d0803f)) (q (w 0x5d2015c0bb0195 0x7c216402d8cfe 0xce251813a803f 0x4201ac61b0671) (w 0x51c13840119abe 0xfe322870c806f 0x1f92020c0170929 0x34544584043839a))) (q (q (w 0x11e0aa805c808b 0x12621f83b50885 0xdb40088327163d 0xae4634822b1892) (w 0x27146d585710c72 0x4645b88af15be 0x128c1b58ac91611 0x744010404b80ce)) (q (w 0x20fa010c8af147a 0x13e01080f300ce 0xb240ee81ed06f1 0x27a446182351166) (w 0x11bc1b88027088a 0x2f0425a87911296 0x5c09e804f0682 0x19c25188b7115e))))))) (q (q (q (q (q (q (w 0x201c0798893019e 0x1d22027c02101de 0x8e0118025096a 0x84079804f15b6) (w 0x28f2010c9e500ce 0x1ea2027c8af03a2 0xec41e684d9167a 0x22bc6c888490702)) (q (w 0xfe41f94051916e 0x99c0cf809f0036 0x18741b88017073e 0x136200dc8b31172) (w 0x169456a85550762 0x1e402881830036 0x9c1198749178a 0x12c4a5836f061e))) (q (q (w 0x27940108433086a 0x22dc45780f301de 0x13c09e80670946 0x3cc01189e48037) (w 0x128c00d81370272 0x144f2401b80ce 0x264c64440059166 0x156410a82668043)) (q (w 0x99a011c06715de 0x1e401181f109e2 0x403384a30272 0x22e40dd88c08047) (w 0xc8a013c017117a 0x126c00f404b8c8a 0x12e02588b0809f 0x11632086370089)))) (q (q (q (w 0x26b46c380770051 0x458380b7041e 0x32028c30f0382 0x19433c8a45003e) (w 0x414c80290ba6 0x14e18781c10a0e 0x10041cd82370079 0x126c00f88b3001a)) (q (w 0xe428f88bd0a12 0x185c4608d870fca 0xf6000861d1172 0xdbc06e88010685) (w 0x514029801d007a 0x2ed46c387e50062 0x149c292830f0382 0x230430e88b90072))) (q (q (w 0x7600087bf0c2e 0x150c20086fd0691 0xcc40f388b3009a 0x1d240068371071e) (w 0x246c5836f1126 0x17c28384cb002e 0x2ed445d84e50fca 0xc6000830f0382)) (q (w 0x7c00680830e91 0x7402f80310936 0x14942938051104a 0x7041878039176a) (w 0x28fc30e88c11172 0x7600089e50c2e 0x3401080370fc9 0x7c41288b31162))))) (q (q (q (q (w 0x5c251849b093e 0x1cba00fc001115e 0x13420083490812 0x45400b80b50fca) (w 0x34a010c0011166 0x9a015c0170056 0x230c2af85931832 0x6ac5ad853d09ea)) (q (w 0xbc45c8029099a 0x1d5c01587e509ca 0xd0c1f6876112f2 0x22dc00b85370812) (w 0x844598331115e 0x9e02f8001117a 0x59c55d8d310575 0x111401d81b71126))) (q (q (w 0xddc01480cf01ca 0x1c9c13c802f072e 0xdc1f488c30fca 0xd0445883a716a2) (w 0x22dc00b80271176 0x22fc01088b30662 0xe2c1c7805f0002 0xdbc1b683710722)) (q (w 0x279400f805f01ba 0x279400e845d0002 0xcc420e40218002 0x22ec1b881e7175a) (w 0x34449803f07e6 0x22fc00b801b01e6 0x22c401d85aa804f 0xc3c45c84d9004e)))) (q (q (q (w 0x100406788bf0602 0xfca013c0b10fca 0x1004013836d06e2 0x4f40b187e51166) (w 0x83c02380b10066 0x5c0108825016e 0x279400e801f00be 0x16dc59b40218002)) (q (w 0xcc41280411162 0x1da400681f5019e 0x22dc00b85370e92 0x40048893115e) (w 0x22ea013c29904d2 0x9401380299722 0xe3c555836d0616 0x400f805f1166))) (q (q (w 0x6f40db8006804f 0x22cc1c78aab004e 0x9e000801f00be 0x7d201bcd830fc9) (w 0xcc14c80cf04d2 0x4f40214039816e 0x400b820f0162 0x23042fb8630807b)) (q (w 0xfe00083f907fe 0x11404d83c90191 0xd241be813d00f6 0xbc5ce8531007e) (w 0xac3b487e5016a 0x1cbc01e88250062 0x7c00b853707be 0x262c1c58371094a)))))) (q (q (q (q (q (w 0x41c888af116e 0x44f2801f0052 0x74013801f08be 0x8400089e500be) (w 0x86000804e803f 0x9e45e84a91629 0x22cc00280450815 0x19e44618027071a)) (q (w 0x5c1ef87611012 0x9e1b880210002 0x2e7431786051765 0x10041ff87e51182) (w 0x22cc00283f307f2 0x22dc00b838d15aa 0xa61b88001115e 0xe2015c065107d))) (q (q (w 0xe92017c001002e 0x5c05080b5060a 0x209402b82970002 0x445d8893005e) (w 0x12a40138028805f 0x7040db841f000e 0x79c010802f0356 0x224c3df80170436)) (q (w 0x32003c0011176 0x44f280070056 0x9e05b8032800f 0x406780e5104a) (w 0xae5b98b108053 0x22f41b88a1b0021 0xf5c1a482691186 0x1a6c39782b1005a)))) (q (q (q (w 0x100401587290e42 0x56408487e51166 0x28f409e80f902a6 0x5c25180b7041e) (w 0x154419881dd0f7e 0x6f46e6854b0aa6 0x224c1a088b10052 0x2ea2008c00113ca)) (q (w 0x305415887e504d2 0x774000898d0d36 0x44412802b87c6 0x5c1a088b10052) (w 0x6f46e688930f7e 0x46003800113ca 0x1bd45108c15006d 0x224c3df82690562))) (q (q (w 0x27940de8dcd03ba 0x112c227402d8002 0x5c015402f888a 0x6f46e688930f7e) (w 0x22fa015c00113ca 0x2e44200802f0b56 0x54c0ac87e51166 0xc0418780f90046)) (q (w 0x83c4fe8a91147a 0x6f411984a3016e 0x445889e500ca 0x8c01588248047) (w 0x4600880070002 0x2094012802d0531 0x6f4008801b096a 0x1c00089e500ca))))) (q (q (q (q (w 0x33c014804a8023 0x4400088af116e 0x444989e500ca 0x845c84011800e) (w 0xcc422e836e8037 0x6c45f83a7072e 0x8400b83e90e4e 0x444988b10052)) (q (w 0x4466b8587001a 0x1e00089e5000e 0x1c006802118d9 0xb9a008c01d003e) (w 0x1c4f2801100ca 0x46000801d003e 0x3cc00c80e91049 0x6e3df80cf01e2))) (q (q (w 0xd2c43685e91385 0xe941f583e107fa 0x102439788ad116a 0x8e22283ab002e) (w 0x8c002846b0031 0x15c20c8001104a 0x7a421e8027104a 0x5420e83a103c2)) (q (w 0x12413483310b8e 0x1efc324801b0576 0xf9c562809d1442 0x1f0c45c84cd002e) (w 0x2445f89e509b6 0x7c003800d0042 0x400888bb003a 0x230c31e8668800b)))) (q (q (q (w 0xd4403844508a6 0x209401380cf01da 0x22fc458801700ae 0x89200ac0010012) (w 0x22cc5af84a913f2 0xd41cb803b0662 0x2dc01380cf01da 0x22fc45883a7002e)) (q (w 0x49a00cc0010012 0x38c001808f015a 0xa0400a8019104a 0x9a41d384030bc2) (w 0x1334002800f1162 0x286456287c31172 0xf8c1f38a210e4e 0x2445f84db013a))) (q (q (w 0x211c4568017001a 0xa8c3df89e50016 0x22ec00e801f000e 0x1992002c0010022) (w 0x111432788c30c7a 0x14fc047855f006a 0xfb419a87570006 0x16e43e188b9083a)) (q (w 0x22b400b88bf09b6 0x22ec151800b108e 0xa042f080011162 0x6f46e681dd0012) (w 0x136c3e180128007 0x400b80030012 0x1f0c10f88b88007 0x22ec00b88bf09b6))))))))) (q (q (w 0x22fc1d380030002 0xe00088b11a7e 0xdbc15980250521 0x22e420e83310092) (w 0x2445f84db0f86 0x774001849f0c92 0x1403281bd1b9a 0x7c00380111176)) (w 0x400b89e5003a 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  intro h31 h32 h43 h55 h61 h69 h73 h91 h92 h94 h95 h103 h107 h119 h123 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1428847 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3942,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1077 18),(R u43 Z2230 43),Z3003⟩,⟨⟨Z403,Z4025,Z403,Z403⟩,(R u18 Z1297 18),Z2377,(R u63 Z3269 63)⟩,⟨⟨Z680,Z4135,Z680,Z680⟩,Z1746,(R (R Z2641 u119 119) u123 123),Z3635⟩,⟨Z828,(R u103 Z2039 103),Z2795,Z3849⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3963,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1151 u31 31) u55 55),(R Z2297 u61 61),Z3092⟩,⟨⟨Z512,Z4059,Z512,Z512⟩,(R (R Z1416 u27 27) u32 32),(R u127 Z2424 127),Z3392⟩,⟨⟨(R Z747 u31 31),Z4152,(R Z747 u31 31),(R Z747 u31 31)⟩,(R u34 Z1813 34),Z2679,Z3733⟩,⟨(R u82 Z909 82),Z2064,Z2897,Z3879⟩⟩,⟨⟨⟨Z261,Z3982,Z261,Z261⟩,(R Z1208 u32 32),Z2327,(R u127 Z3162 127)⟩,⟨⟨Z592,(R Z4077 u32 32),Z592,Z592⟩,Z1506,Z2479,Z3467⟩,⟨Z779,(R u103 Z1892 103),(R (R Z2724 u55 55) u61 61),Z3773⟩,⟨(R u91 Z963 91),(R u34 Z2128 34),(R Z2933 u61 61),Z3904⟩⟩,⟨⟨⟨(R u103 Z335 103),Z4006,(R u103 Z335 103),(R u103 Z335 103)⟩,Z1231,Z2349,Z3211⟩,⟨⟨Z632,Z4098,Z632,Z632⟩,(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2557 18) 34),Z3553⟩,⟨Z811,(R u103 Z1986 103),Z2755,Z3826⟩,⟨Z1027,(R u43 Z2174 43),Z2965,Z3922⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),Z3948,(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,(R u18 Z1089 18),Z2262,Z3012⟩,⟨⟨(R u1 Z417 1),Z4029,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1323 82),Z2381,Z3318⟩,⟨⟨Z701,Z4139,Z701,Z701⟩,(R u103 Z1778 103),Z2647,Z3642⟩,⟨(R u18 (R u1 Z836 1) 18),(R u103 Z2043 103),Z2804,Z3860⟩⟩,⟨⟨⟨Z139,Z3968,Z139,Z139⟩,Z1156,Z2303,Z3111⟩,⟨⟨(R u43 Z519 43),Z4063,(R u43 Z519 43),(R u43 Z519 43)⟩,Z1464,Z2454,Z3403⟩,⟨⟨Z751,Z4156,Z751,Z751⟩,(R u98 Z1836 98),Z2690,Z3741⟩,⟨(R u82 (R Z916 u66 66) 82),(R u43 Z2077 43),(R (R Z2906 u119 119) u128 128),Z3883⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),(R Z3988 u32 32),(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1214,Z2331,(R u127 Z3166 127)⟩,⟨⟨Z613,Z4085,Z613,Z613⟩,Z1510,(R Z2486 u128 128),Z3496⟩,⟨Z786,(R u34 Z1911 34),Z2734,Z3787⟩,⟨(R u18 Z973 18),(R u98 Z2145 98),Z2943,Z3910⟩⟩,⟨⟨⟨(R Z347 u69 69),Z4010,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1235,Z2358,(R (R Z3226 u94 94) u128 128)⟩,⟨⟨Z639,Z4102,Z639,Z639⟩,(R u34 Z1720 34),(R u98 (R u82 Z2583 82) 98),Z3582⟩,⟨Z815,(R (R u103 Z2007 103) u119 119),Z2767,Z3830⟩,⟨Z1039,(R u43 Z2181 43),Z2972,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3955,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1109 82),Z2268,Z3017⟩,⟨⟨(R u1 Z424 1),Z4033,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R (R u91 Z1388 91) u92 92) u95 95),(R u63 Z2392 63),Z3325⟩,⟨⟨(R Z722 u94 94),Z4143,(R Z722 u94 94),(R Z722 u94 94)⟩,(R Z1796 u107 107),Z2655,Z3670⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z2047 103),Z2871,Z3866⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3974,(R Z193 u66 66),(R Z193 u66 66)⟩,(R (R Z1179 u95 95) u119 119),Z2312,(R (R Z3121 u92 92) u123 123)⟩,⟨⟨Z543,(R Z4069 u32 32),Z543,Z543⟩,(R (R Z1473 u31 31) u61 61),Z2459,Z3452⟩,⟨⟨Z761,Z4160,Z761,Z761⟩,Z1852,Z2696,Z3759⟩,⟨(R Z938 u27 27),Z2096,(R Z2911 u128 128),Z3895⟩⟩,⟨⟨⟨Z302,Z3997,Z302,Z302⟩,Z1222,Z2336,Z3197⟩,⟨⟨Z621,Z4090,Z621,Z621⟩,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2512,Z3524⟩,⟨Z795,(R u98 Z1932 98),Z2745,Z3800⟩,⟨(R u18 Z985 18),(R u98 Z2157 98),Z2948,Z3914⟩⟩,⟨⟨⟨Z378,Z4014,Z378,Z378⟩,(R Z1259 u27 27),Z2365,(R u63 Z3235 63)⟩,⟨⟨Z654,Z4127,Z654,Z654⟩,(R u98 Z1732 98),Z2597,Z3593⟩,⟨Z819,Z2011,Z2781,Z3835⟩,⟨Z1053,(R u43 Z2192 43),Z2990,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3959,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1126 u94 94),Z2276,(R u63 Z3029 63)⟩,⟨⟨Z472,Z4055,Z472,Z472⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R u127 Z2411 127),Z3337⟩,⟨⟨Z726,Z4148,Z726,Z726⟩,(R u34 Z1802 34),Z2670,Z3719⟩,⟨(R u82 Z902 82),Z2054,(R Z2880 u55 55),Z3875⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3978,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1186,Z2323,(R u127 Z3152 127)⟩,⟨⟨(R (R Z560 u73 73) u107 107),(R Z4073 u32 32),(R (R Z560 u73 73) u107 107),(R (R Z560 u73 73) u107 107)⟩,(R (R Z1495 u94 94) u95 95),Z2468,Z3462⟩,⟨⟨(R Z775 u95 95),Z4164,(R Z775 u95 95),(R Z775 u95 95)⟩,(R Z1875 u39 39),Z2706,Z3763⟩,⟨(R u91 Z952 91),(R u34 Z2119 34),Z2921,Z3899⟩⟩,⟨⟨⟨Z314,Z4002,Z314,Z314⟩,Z1226,Z2343,(R Z3201 u61 61)⟩,⟨⟨Z626,Z4094,Z626,Z626⟩,(R u34 (R u1 Z1666 1) 34),Z2538,Z3540⟩,⟨Z807,(R u98 Z1942 98),(R Z2749 u119 119),Z3808⟩,⟨(R u82 Z1009 82),(R u98 Z2163 98),(R Z2960 u123 123),Z3918⟩⟩,⟨⟨⟨Z399,(R Z4019 u32 32),Z399,Z399⟩,(R Z1286 u73 73),Z2370,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4131,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,(R u98 Z1739 98),(R Z2620 u55 55),Z3613⟩,⟨Z823,Z2028,Z2788,Z3841⟩,⟨(R Z1072 u69 69),Z2223,Z2995,Z3937⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3943,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1082 18),(R u43 Z2233 43),Z3004⟩,⟨⟨Z404,Z4026,Z404,Z404⟩,(R u18 Z1303 18),Z2378,(R u63 Z3270 63)⟩,⟨⟨Z681,Z4136,Z681,Z681⟩,(R u43 Z1754 43),(R (R Z2642 u119 119) u123 123),Z3637⟩,⟨Z829,(R u103 Z2040 103),Z2799,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3965,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1153 u31 31) u55 55),(R Z2299 u61 61),Z3093⟩,⟨⟨Z513,Z4060,Z513,Z513⟩,Z1447,(R u127 (R u103 Z2428 103) 127),Z3395⟩,⟨⟨(R Z748 u31 31),Z4153,(R Z748 u31 31),(R Z748 u31 31)⟩,(R u98 Z1826 98),Z2680,Z3735⟩,⟨(R u82 Z910 82),(R u43 Z2065 43),Z2898,Z3880⟩⟩,⟨⟨⟨Z262,Z3985,Z262,Z262⟩,Z1210,Z2328,(R u127 Z3163 127)⟩,⟨⟨Z596,(R Z4078 u32 32),Z596,Z596⟩,Z1507,(R Z2482 u128 128),Z3488⟩,⟨Z781,(R Z1903 u69 69),(R (R Z2726 u55 55) u61 61),Z3774⟩,⟨Z966,(R u34 Z2131 34),(R Z2934 u61 61),Z3905⟩⟩,⟨⟨⟨(R u103 Z344 103),Z4007,(R u103 Z344 103),(R u103 Z344 103)⟩,Z1232,Z2354,Z3220⟩,⟨⟨Z633,Z4099,Z633,Z633⟩,(R u98 (R u65 Z1694 65) 98),(R u34 (R u18 Z2560 18) 34),Z3559⟩,⟨Z812,(R u103 Z1995 103),Z2757,Z3827⟩,⟨Z1032,(R u43 Z2175 43),Z2966,Z3924⟩⟩⟩,⟨⟨⟨⟨Z88,Z3951,Z88,Z88⟩,(R u18 Z1094 18),Z2265,Z3013⟩,⟨⟨(R u1 Z420 1),Z4030,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1334 82),Z2382,Z3319⟩,⟨⟨(R Z718 u94 94),Z4140,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u103 Z1779 103),Z2652,Z3644⟩,⟨(R u18 (R u1 Z838 1) 18),(R u103 Z2044 103),Z2805,Z3861⟩⟩,⟨⟨⟨Z146,Z3971,Z146,Z146⟩,Z1158,Z2306,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u43 Z521 43),Z4064,(R u43 Z521 43),(R u43 Z521 43)⟩,(R (R Z1469 u31 31) u61 61),Z2456,Z3408⟩,⟨⟨Z754,Z4157,Z754,Z754⟩,(R u98 Z1837 98),Z2691,Z3745⟩,⟨Z917,(R u43 Z2080 43),(R (R Z2907 u119 119) u128 128),Z3884⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3990,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1215,Z2332,Z3175⟩,⟨⟨(R Z614 u92 92),Z4086,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1520,Z2488,Z3500⟩,⟨Z788,(R u34 Z1916 34),Z2736,Z3789⟩,⟨(R u18 Z974 18),(R u98 Z2148 98),Z2945,Z3911⟩⟩,⟨⟨⟨Z353,Z4011,Z353,Z353⟩,Z1242,Z2359,(R (R Z3227 u94 94) u128 128)⟩,⟨⟨Z643,Z4124,Z643,Z643⟩,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2586 82) 98),Z3587⟩,⟨Z816,(R (R u103 Z2008 103) u119 119),Z2768,Z3831⟩,⟨Z1043,(R u43 Z2185 43),Z2977,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3956,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1114 82),Z2269,(R u63 Z3019 63)⟩,⟨⟨Z429,(R Z4050 u32 32),Z429,Z429⟩,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R u63 (R u43 Z2394 43) 63),Z3327⟩,⟨⟨(R Z723 u94 94),Z4144,(R Z723 u94 94),(R Z723 u94 94)⟩,Z1799,Z2656,Z3703⟩,⟨(R u82 (R u65 Z864 65) 82),Z2051,Z2872,Z3868⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3975,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1180 u95 95) u119 119),Z2320,(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨(R u91 Z544 91),(R Z4070 u32 32),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1490,Z2460,Z3456⟩,⟨⟨Z768,Z4161,Z768,Z768⟩,Z1860,Z2697,Z3760⟩,⟨(R Z941 u27 27),(R (R Z2112 u73 73) u107 107),Z2912,Z3896⟩⟩,⟨⟨⟨Z303,Z3998,Z303,Z303⟩,Z1223,Z2339,(R Z3198 u61 61)⟩,⟨⟨Z622,Z4091,Z622,Z622⟩,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2513,Z3536⟩,⟨Z804,(R u98 Z1936 98),Z2746,Z3801⟩,⟨Z995,(R u98 Z2158 98),Z2956,Z3915⟩⟩,⟨⟨⟨Z387,Z4015,Z387,Z387⟩,(R u91 Z1262 91),Z2367,(R u63 Z3242 63)⟩,⟨⟨Z660,Z4128,Z660,Z660⟩,(R u98 Z1735 98),(R Z2615 u55 55),Z3594⟩,⟨Z820,Z2025,Z2782,Z3837⟩,⟨Z1058,(R u43 Z2193 43),Z2991,Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3960,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1129,Z2281,(R u63 (R u43 Z3030 43) 63)⟩,⟨⟨Z498,Z4056,Z498,Z498⟩,Z1410,(R u127 (R u103 Z2416 103) 127),Z3339⟩,⟨⟨Z729,Z4149,Z729,Z729⟩,(R u34 Z1803 34),Z2671,Z3721⟩,⟨(R u82 Z903 82),Z2055,(R Z2881 u55 55),Z3876⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3979,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1188,Z2324,(R u127 Z3153 127)⟩,⟨⟨Z565,(R Z4074 u32 32),Z565,Z565⟩,(R (R Z1496 u94 94) u95 95),Z2472,Z3463⟩,⟨⟨(R Z776 u95 95),Z4165,(R Z776 u95 95),(R Z776 u95 95)⟩,(R u103 Z1880 103),Z2710,Z3764⟩,⟨Z953,(R u34 Z2122 34),Z2922,Z3900⟩⟩,⟨⟨⟨Z317,Z4003,Z317,Z317⟩,Z1227,Z2344,(R Z3202 u61 61)⟩,⟨⟨Z628,Z4095,Z628,Z628⟩,(R u34 (R u1 Z1668 1) 34),Z2539,Z3542⟩,⟨Z808,(R u98 Z1943 98),(R Z2750 u119 119),Z3813⟩,⟨(R Z1021 u92 92),(R u43 Z2171 43),(R Z2961 u123 123),Z3919⟩⟩,⟨⟨⟨Z400,Z4020,Z400,Z400⟩,Z1288,Z2371,(R u63 Z3265 63)⟩,⟨⟨Z671,Z4132,Z671,Z671⟩,(R u98 Z1740 98),Z2623,Z3620⟩,⟨Z825,Z2029,Z2789,Z3842⟩,⟨(R Z1074 u69 69),(R u43 Z2224 43),Z2997,Z3938⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3945,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1083 18),Z2242,Z3007⟩,⟨⟨(R u1 Z408 1),Z4027,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u18 Z1306 18),Z2379,(R u63 Z3272 63)⟩,⟨⟨Z694,Z4137,Z694,Z694⟩,(R u43 Z1766 43),(R (R Z2645 u119 119) u123 123),Z3639⟩,⟨Z830,(R u103 Z2041 103),Z2800,Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3966 u32 32),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1154 u31 31) u55 55),(R Z2300 u61 61),Z3094⟩,⟨⟨(R u43 Z516 43),Z4061,(R u43 Z516 43),(R u43 Z516 43)⟩,Z1453,Z2435,Z3397⟩,⟨⟨(R Z749 u31 31),Z4154,(R Z749 u31 31),(R Z749 u31 31)⟩,(R u98 Z1827 98),Z2681,Z3737⟩,⟨(R u82 Z912 82),(R u43 Z2067 43),Z2901,Z3881⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3986,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1212,Z2329,(R u127 Z3164 127)⟩,⟨⟨Z598,Z4083,Z598,Z598⟩,Z1508,(R Z2484 u128 128),Z3489⟩,⟨Z782,Z1905,Z2731,Z3784⟩,⟨(R u18 Z971 18),(R u34 Z2132 34),(R Z2935 u61 61),Z3908⟩⟩,⟨⟨⟨(R u103 Z345 103),Z4008,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1233,Z2356,(R Z3224 u128 128)⟩,⟨⟨Z634,Z4100,Z634,Z634⟩,(R u98 (R u65 Z1695 65) 98),(R u34 (R u18 Z2561 18) 34),Z3560⟩,⟨Z813,(R u103 Z1997 103),Z2761,Z3828⟩,⟨Z1037,(R u43 Z2179 43),Z2968,(R Z3925 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3952,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1103 82),Z2266,Z3015⟩,⟨⟨(R u1 Z421 1),Z4031,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1337 u92 92) u94 94),(R u63 Z2385 63),Z3321⟩,⟨⟨(R Z720 u94 94),Z4141,(R Z720 u94 94),(R Z720 u94 94)⟩,Z1782,Z2653,Z3651⟩,⟨(R u18 (R u1 Z840 1) 18),(R u103 Z2045 103),Z2859,Z3862⟩⟩,⟨⟨⟨Z158,Z3972,Z158,Z158⟩,Z1161,Z2310,(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R u43 Z525 43),(R Z4065 u32 32),(R u43 Z525 43),(R u43 Z525 43)⟩,(R (R Z1470 u31 31) u61 61),Z2457,Z3434⟩,⟨⟨Z755,Z4158,Z755,Z755⟩,(R u98 Z1839 98),Z2693,Z3756⟩,⟨Z924,Z2083,(R (R Z2909 u119 119) u128 128),Z3885⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3991,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1216,Z2333,Z3177⟩,⟨⟨(R Z615 u92 92),Z4088,(R Z615 u92 92),(R Z615 u92 92)⟩,(R (R (R (R Z1654 u92 92) u94 94) u95 95) u128 128),Z2499,Z3506⟩,⟨Z790,(R u34 Z1918 34),Z2743,Z3794⟩,⟨(R u18 Z981 18),(R u98 Z2151 98),Z2946,Z3912⟩⟩,⟨⟨⟨Z374,Z4012,Z374,Z374⟩,Z1254,Z2361,(R (R Z3229 u94 94) u128 128)⟩,⟨⟨Z647,Z4125,Z647,Z647⟩,(R u98 Z1730 98),(R u98 (R u82 Z2587 82) 98),Z3589⟩,⟨Z817,(R (R u103 Z2009 103) u119 119),Z2776,Z3832⟩,⟨Z1044,(R u43 Z2186 43),Z2978,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3957,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1115 82),(R Z2271 u107 107),(R u63 Z3023 63)⟩,⟨⟨Z459,Z4051,Z459,Z459⟩,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R u63 Z2398 63),Z3328⟩,⟨⟨Z724,Z4145,Z724,Z724⟩,(R u34 Z1800 34),Z2664,Z3716⟩,⟨(R u82 (R u65 Z866 65) 82),Z2052,Z2873,Z3873⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3976,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1181 u95 95) u119 119),Z2321,(R (R Z3123 u92 92) u128 128)⟩,⟨⟨(R u91 Z546 91),(R Z4071 u32 32),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1492,Z2461,Z3458⟩,⟨⟨(R Z773 u95 95),Z4162,(R Z773 u95 95),(R Z773 u95 95)⟩,Z1872,Z2699,Z3761⟩,⟨(R u91 Z948 91),(R (R Z2114 u73 73) u107 107),Z2915,Z3897⟩⟩,⟨⟨⟨Z305,Z3999,Z305,Z305⟩,Z1224,Z2341,(R Z3199 u61 61)⟩,⟨⟨Z624,Z4092,Z624,Z624⟩,Z1659,Z2525,Z3538⟩,⟨Z805,(R u98 Z1937 98),(R Z2747 u119 119),Z3803⟩,⟨(R u82 Z997 82),(R u98 Z2160 98),Z2958,Z3916⟩⟩,⟨⟨⟨Z393,Z4016,Z393,Z393⟩,(R u91 Z1265 91),Z2368,(R u63 (R (R (R Z3247 u31 31) u55 55) u61 61) 63)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4129,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,(R u98 Z1736 98),(R Z2616 u55 55),Z3595⟩,⟨Z821,Z2026,Z2783,Z3839⟩,⟨Z1064,(R u43 Z2195 43),Z2992,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3961,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1130,Z2283,(R u63 (R u43 Z3035 43) 63)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4057,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1414,(R u127 Z2418 127),Z3341⟩,⟨⟨Z735,Z4150,Z735,Z735⟩,(R u34 Z1810 34),Z2673,Z3722⟩,⟨(R u82 Z906 82),Z2057,(R Z2883 u55 55),Z3877⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3980,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1189,Z2325,(R u127 Z3154 127)⟩,⟨⟨Z586,(R Z4075 u32 32),Z586,Z586⟩,(R (R Z1497 u94 94) u95 95),Z2474,Z3464⟩,⟨⟨Z777,Z4166,Z777,Z777⟩,(R u103 Z1881 103),(R (R Z2721 u55 55) u61 61),Z3765⟩,⟨(R u91 Z960 91),(R u34 Z2125 34),Z2928,Z3902⟩⟩,⟨⟨⟨Z331,Z4004,Z331,Z331⟩,Z1228,Z2345,Z3208⟩,⟨⟨Z630,Z4096,Z630,Z630⟩,(R u34 (R u1 Z1669 1) 34),Z2541,Z3543⟩,⟨Z809,(R u98 Z1948 98),(R Z2752 u119 119),Z3816⟩,⟨Z1023,(R u43 Z2172 43),(R Z2962 u123 123),Z3920⟩⟩,⟨⟨⟨Z401,Z4021,Z401,Z401⟩,(R u18 Z1290 18),Z2374,(R u63 Z3266 63)⟩,⟨⟨Z674,Z4133,Z674,Z674⟩,(R u98 Z1742 98),Z2624,Z3632⟩,⟨Z826,Z2030,Z2793,Z3847⟩,⟨(R Z1075 u69 69),(R u43 Z2228 43),Z2998,Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R Z3946 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1087 18),Z2261,Z3010⟩,⟨⟨(R u1 Z414 1),Z4028,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1308 18),Z2380,Z3317⟩,⟨⟨Z695,Z4138,Z695,Z695⟩,(R Z1769 u39 39),(R (R Z2646 u119 119) u123 123),Z3641⟩,⟨(R u18 (R u1 Z833 1) 18),(R u103 Z2042 103),Z2802,Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3967,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1155 u31 31) u55 55),(R Z2302 u61 61),Z3096⟩,⟨⟨Z517,Z4062,Z517,Z517⟩,Z1455,Z2446,Z3399⟩,⟨⟨(R Z750 u31 31),Z4155,(R Z750 u31 31),(R Z750 u31 31)⟩,(R u98 Z1828 98),Z2682,Z3739⟩,⟨(R u82 Z914 82),(R u43 Z2076 43),Z2904,Z3882⟩⟩,⟨⟨⟨Z287,(R Z3987 u32 32),Z287,Z287⟩,Z1213,Z2330,(R u127 Z3165 127)⟩,⟨⟨Z604,Z4084,Z604,Z604⟩,Z1509,(R Z2485 u128 128),Z3495⟩,⟨Z784,(R u34 Z1906 34),Z2733,Z3786⟩,⟨(R u18 Z972 18),(R u34 Z2137 34),(R Z2938 u61 61),Z3909⟩⟩,⟨⟨⟨(R u103 Z346 103),Z4009,(R u103 Z346 103),(R u103 Z346 103)⟩,Z1234,Z2357,(R (R Z3225 u94 94) u128 128)⟩,⟨⟨Z638,Z4101,Z638,Z638⟩,(R u34 Z1719 34),(R u98 (R u82 Z2577 82) 98),Z3561⟩,⟨Z814,(R (R u103 Z2005 103) u119 119),Z2762,Z3829⟩,⟨Z1038,(R u43 Z2180 43),Z2969,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3954,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1108 82),Z2267,Z3016⟩,⟨⟨(R u1 Z423 1),Z4032,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u91 Z1381 91),(R u63 (R u43 Z2388 43) 63),Z3323⟩,⟨⟨(R Z721 u94 94),Z4142,(R Z721 u94 94),(R Z721 u94 94)⟩,(R u103 Z1791 103),Z2654,Z3661⟩,⟨(R u82 (R u65 Z859 65) 82),(R u103 Z2046 103),Z2870,Z3863⟩⟩,⟨⟨⟨Z172,Z3973,Z172,Z172⟩,(R (R Z1177 u95 95) u119 119),Z2311,(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R u43 Z530 43),(R Z4066 u32 32),(R u43 Z530 43),(R u43 Z530 43)⟩,(R (R Z1471 u31 31) u61 61),Z2458,Z3445⟩,⟨⟨Z757,Z4159,Z757,Z757⟩,Z1850,Z2695,Z3758⟩,⟨Z936,Z2089,(R (R Z2910 u119 119) u128 128),Z3886⟩⟩,⟨⟨⟨Z300,Z3992,Z300,Z300⟩,Z1217,Z2335,Z3194⟩,⟨⟨Z618,Z4089,Z618,Z618⟩,(R (R (R (R Z1655 u92 92) u94 94) u95 95) u128 128),Z2511,Z3515⟩,⟨Z792,(R u34 Z1922 34),Z2744,Z3799⟩,⟨(R u18 Z983 18),(R u98 Z2154 98),Z2947,Z3913⟩⟩,⟨⟨⟨Z377,Z4013,Z377,Z377⟩,(R Z1256 u27 27),Z2363,(R u63 Z3233 63)⟩,⟨⟨Z648,Z4126,Z648,Z648⟩,(R u98 Z1731 98),Z2594,Z3591⟩,⟨Z818,(R (R u103 Z2010 103) u119 119),Z2778,Z3833⟩,⟨Z1051,(R u43 Z2191 43),Z2989,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3958,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1121 82),(R Z2273 u107 107),(R u63 (R u43 Z3024 43) 63)⟩,⟨⟨Z460,Z4052,Z460,Z460⟩,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R u63 (R u43 Z2401 43) 63),Z3335⟩,⟨⟨Z725,Z4146,Z725,Z725⟩,(R u34 Z1801 34),Z2665,Z3718⟩,⟨(R u18 (R Z900 u2 2) 18),Z2053,Z2874,Z3874⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3977,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1182,Z2322,(R u127 Z3151 127)⟩,⟨⟨(R u91 Z555 91),(R Z4072 u32 32),(R u91 Z555 91),(R u91 Z555 91)⟩,(R (R Z1494 u94 94) u95 95),Z2462,Z3460⟩,⟨⟨(R Z774 u95 95),Z4163,(R Z774 u95 95),(R Z774 u95 95)⟩,(R Z1874 u39 39),Z2700,Z3762⟩,⟨(R u91 Z951 91),Z2117,Z2916,Z3898⟩⟩,⟨⟨⟨Z308,Z4000,Z308,Z308⟩,Z1225,Z2342,(R Z3200 u61 61)⟩,⟨⟨Z625,Z4093,Z625,Z625⟩,(R u34 (R u1 Z1663 1) 34),Z2537,Z3539⟩,⟨Z806,(R u98 Z1938 98),(R Z2748 u119 119),Z3806⟩,⟨(R u82 Z1000 82),(R u98 Z2161 98),(R Z2959 u123 123),Z3917⟩⟩,⟨⟨⟨Z397,Z4018,Z397,Z397⟩,(R u91 Z1274 91),Z2369,(R u127 Z3255 127)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4130,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,(R u98 Z1737 98),(R Z2619 u55 55),Z3596⟩,⟨Z822,Z2027,Z2787,Z3840⟩,⟨(R Z1070 u69 69),(R u43 Z2196 43),Z2994,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3962,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1141,Z2294,Z3071⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4058,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,(R (R Z1415 u27 27) u32 32),(R u127 (R u103 Z2422 103) 127),Z3380⟩,⟨⟨Z746,Z4151,Z746,Z746⟩,(R u34 Z1811 34),Z2678,Z3724⟩,⟨(R u82 Z907 82),Z2063,(R Z2884 u55 55),Z3878⟩⟩,⟨⟨⟨Z249,Z3981,Z249,Z249⟩,Z1192,Z2326,(R u127 Z3161 127)⟩,⟨⟨Z590,(R Z4076 u32 32),Z590,Z590⟩,(R Z1499 u95 95),Z2476,Z3465⟩,⟨⟨Z778,Z4167,Z778,Z778⟩,Z1886,(R (R Z2722 u55 55) u61 61),Z3767⟩,⟨(R u91 Z961 91),(R u34 Z2126 34),Z2932,(R Z3903 u32 32)⟩⟩,⟨⟨⟨(R u103 Z333 103),Z4005,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1229,Z2348,Z3209⟩,⟨⟨Z631,Z4097,Z631,Z631⟩,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2551 18) 34),Z3550⟩,⟨Z810,Z1955,Z2753,Z3823⟩,⟨Z1025,(R u43 Z2173 43),(R Z2964 u123 123),Z3921⟩⟩,⟨⟨⟨Z402,Z4024,Z402,Z402⟩,(R u18 Z1293 18),Z2375,(R u63 Z3267 63)⟩,⟨⟨Z679,Z4134,Z679,Z679⟩,(R u98 (R Z1745 u66 66) 98),Z2630,Z3633⟩,⟨Z827,Z2031,Z2794,Z3848⟩,⟨Z1076,(R u43 Z2229 43),Z3001,Z3940⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
