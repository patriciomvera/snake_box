import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2577741 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 14630469667) (lf 548871) (lf 548871)) (lf 32439284441139) (lf 120410953375891) (lf 139104664527037)) (node (node (lf 43432789794823) (lf 15033983072) (lf 43432789794823) (lf 43432789794823)) (lf 101717107974297) (lf 1810525) (lf 3506491)) (node (node (lf 6789122479188201341064) (lf 136355683172466) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1597507) (lf 8929260084949279064226) (lf 3506539)) (node (lf 123156108116120) (lf 120410416439435) (lf 1695919) (lf 102264782405656))) (node (node (node (lf 4764852231) (lf 12483674170) (lf 4764852231) (lf 4764852231)) (lf 133602945163411) (lf 16443416725) (lf 3285391)) (node (node (lf 3422740499) (lf 13825253454) (lf 3422740499) (lf 3422740499)) (lf 32439015923739) (lf 105181121531399715324264476) (lf 3424585)) (node (lf 102814874558603) (lf 1876169) (lf 1612345298024710182) (lf 3309941)) (node (lf 1482925) (lf 15906611405) (lf 133605898215603) (lf 10940022812))) (node (node (node (lf 84122371432583) (lf 13087719478) (lf 84122371432583) (lf 84122371432583)) (lf 12685058227) (lf 15101255833) (lf 3293467)) (node (node (lf 117108525703317) (lf 123159932829786) (lf 117108525703317) (lf 117108525703317)) (lf 4094124061) (lf 139103053652125) (lf 3490135)) (node (lf 121508719730843) (lf 113812943986823) (lf 1117020815994978472) (lf 3539325)) (node (lf 8486322021408760414342) (lf 53331750412365) (lf 112434676543674628493180980) (lf 138548935098396))) (node (node (node (lf 13624254603) (lf 119859250413626) (lf 13624254603) (lf 13624254603)) (lf 100617327796375) (lf 51133398278219) (lf 3326247)) (node (node (lf 47832446984199) (lf 15436914790) (lf 47832446984199) (lf 47832446984199)) (lf 1135011022429913260) (lf 6375989279) (lf 3490145)) (node (lf 1318945) (lf 1646729) (lf 8389501035) (lf 13825605710)) (node (lf 129205167055019) (lf 1728595) (lf 206716307144808) (lf 16241279006)))) (node (node (node (node (lf 1204359) (lf 1876003) (lf 1204359) (lf 1204359)) (lf 63225878470707) (lf 8929188018558074372242) (lf 139104597409980)) (node (node (lf 96216999387271) (lf 15436636262) (lf 96216999387271) (lf 96216999387271)) (lf 136901614297241) (lf 53332555816989) (lf 3375425)) (node (lf 32437673631771) (lf 811075) (lf 860261) (lf 3285391)) (node (lf 811043) (lf 8634058123378647646346) (lf 893009) (lf 117657945423896))) (node (node (node (lf 9597689991) (lf 14362722390) (lf 9597689991) (lf 9597689991)) (lf 8929043885775664726162) (lf 1540282755446358086) (lf 3449251)) (node (node (lf 5570453523) (lf 133054732320846) (lf 5570453523) (lf 5570453523)) (lf 11584834533905444192282) (lf 123709890977949) (lf 3342667)) (node (lf 120409073868939) (lf 1026937276964864194) (lf 1044962122311188646) (lf 3408249)) (node (lf 1368103) (lf 44535523139655) (lf 1099011914909499570) (lf 10469531676))) (node (node (node (lf 92919001391241) (lf 123157516910646) (lf 92919001391241) (lf 92919001391241)) (lf 16443187381) (lf 16711950549) (lf 3440927)) (node (node (lf 47830433718291) (lf 128657491050586) (lf 47830433718291) (lf 47830433718291)) (lf 4094074909) (lf 9298167940976811278492) (lf 3440987)) (node (lf 8117414157133615939724) (lf 8486430125394151096454) (lf 1630362445917470762) (lf 3441023)) (node (lf 12416524425) (lf 6510223439) (lf 136905641320629) (lf 12214255646))) (node (node (node (lf 13624369291) (lf 126456320278586) (lf 13624369291) (lf 13624369291)) (lf 101167352037526) (lf 12765570287955625001034) (lf 3326251)) (node (node (lf 100615582834823) (lf 16242221170) (lf 100615582834823) (lf 100615582834823)) (lf 516127) (lf 12986944728738600452128) (lf 3309923)) (node (lf 2214846489) (lf 58829174317131) (lf 139104127639757) (lf 1179749)) (node (lf 8633913990596238000266) (lf 63228026216531) (lf 1693419988130267192) (lf 1425571)))) (node (node (node (node (lf 1335435) (lf 15704809578) (lf 1335435) (lf 1335435)) (lf 92487031319405306755432466) (lf 7852499029) (lf 1139544861982818492)) (node (node (lf 720655664502898824) (lf 16241942642) (lf 720655664502898824) (lf 720655664502898824)) (lf 1116994424628740264) (lf 68725987057749) (lf 3522881)) (node (lf 50029859659795) (lf 1859779) (lf 1908965) (lf 3457393)) (node (lf 1859747) (lf 6241787981) (lf 64329148555315) (lf 15369175064))) (node (node (node (lf 10134610055) (lf 1876142) (lf 10134610055) (lf 10134610055)) (lf 3825639475) (lf 14430134471) (lf 3383707)) (node (node (lf 12013723795) (lf 123159664394326) (lf 12013723795) (lf 12013723795)) (lf 102816351084699) (lf 121510733389981) (lf 3490127)) (node (lf 51129505521691) (lf 56630687899719) (lf 66527500755017) (lf 3506553)) (node (lf 100617059377319) (lf 43435743043599) (lf 66528306159701) (lf 119857237147676))) (node (node (node (lf 1006739467) (lf 128655075131446) (lf 1006739467) (lf 1006739467)) (lf 31339772796951) (lf 15101141145) (lf 3195173)) (node (node (lf 47830433718279) (lf 15033213024) (lf 47830433718279) (lf 47830433718279)) (lf 103916399665309) (lf 6510338135) (lf 3178845)) (node (lf 34636831121435) (lf 7047028807) (lf 15906726091) (lf 10201727000)) (node (lf 1400875) (lf 114912858316945) (lf 139104933028021) (lf 13825064990))) (node (node (node (lf 112709673787531) (lf 138550948364346) (lf 112709673787531) (lf 112709673787531)) (lf 31339772813337) (lf 121510733439131) (lf 3391797)) (node (node (lf 118209782145159) (lf 16913309820) (lf 118209782145159) (lf 118209782145159)) (lf 516157) (lf 123709823778976) (lf 3424615)) (node (lf 53328528777241) (lf 58829174300683) (lf 1135037413930598604) (lf 16644178040)) (node (lf 12684992653) (lf 102157552558725185994768402) (lf 136905574121656) (lf 12483584058)))) (node (node (node (node (lf 873787397950750854) (lf 16644333688) (lf 873787397950750854) (lf 873787397950750854)) (lf 102816485367955) (lf 1810645) (lf 3187075)) (node (node (lf 936836693155233928) (lf 16913031292) (lf 936836693155233928) (lf 936836693155233928)) (lf 1531963) (lf 68725987057693) (lf 3227973)) (node (lf 85232590831888008332066826) (lf 1679555) (lf 57731273482311) (lf 3391859)) (node (lf 1482915) (lf 15906480331) (lf 1666395641519685682) (lf 136349643374616))) (node (node (node (lf 13355901063) (lf 16644423800) (lf 13355901063) (lf 13355901063)) (lf 7852204085) (lf 16711868629) (lf 3326223)) (node (node (lf 14161436819) (lf 128657222615126) (lf 14161436819) (lf 14161436819)) (lf 103366643761306) (lf 139103322218701) (lf 3342675)) (node (lf 103914386186389) (lf 56630151012359) (lf 136904835915945) (lf 3391869)) (node (lf 100617059360903) (lf 12322848423038629232654) (lf 68727597867093) (lf 126454307012636))) (node (node (node (lf 2885902347) (lf 12482797626) (lf 2885902347) (lf 2885902347)) (lf 11437260579666835849238) (lf 1008923978503880856) (lf 3326245)) (node (node (lf 47832446984211) (lf 133055940280416) (lf 47832446984211) (lf 47832446984211)) (lf 139100906021021) (lf 6376087631) (lf 3375457)) (node (lf 86441664369572614550798358) (lf 1712329) (lf 15772442827) (lf 12214992950)) (node (lf 102816082665643) (lf 123709085556881) (lf 9150688575524852891828) (lf 827422))) (node (node (node (lf 918828891648401546) (lf 14362894422) (lf 918828891648401546) (lf 918828891648401546)) (lf 3825639449) (lf 120960977617050) (lf 3522871)) (node (node (lf 10805780631) (lf 138553901154406) (lf 10805780631) (lf 10805780631)) (lf 4094107681) (lf 106994141352965631956762658) (lf 3359083)) (node (lf 123705863938201) (lf 120410416455883) (lf 1925327) (lf 10200834072)) (node (lf 11745452199) (lf 133605092925651) (lf 1711436585663037500) (lf 13825064995))))) (node (node (node (node (node (lf 548883) (lf 14631067738) (lf 548883) (lf 548883)) (lf 32439150206995) (lf 133605092909203) (lf 139104664395965)) (node (node (lf 1216014781350232070) (lf 1597541) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 136901614297269) (lf 53332555817045) (lf 3522875)) (node (node (lf 1269787) (lf 138554706460786) (lf 1269787) (lf 1269787)) (lf 581699) (lf 8929278099347788546210) (lf 3539307)) (node (lf 319523) (lf 129207314768011) (lf 128658297176238) (lf 10201096216))) (node (node (node (lf 2617434119) (lf 1425475) (lf 2617434119) (lf 2617434119)) (lf 133603213598867) (lf 1761367) (lf 3293443)) (node (node (lf 5570224147) (lf 15369617486) (lf 5570224147) (lf 5570224147)) (lf 11584834534455804051498) (lf 123709890978005) (lf 3162443)) (node (lf 120407060603019) (lf 1745101) (lf 15504007367) (lf 3342709)) (node (lf 1876141) (lf 14832738445) (lf 134156727894226) (lf 11678220316))) (node (node (node (lf 92918464454791) (lf 113261912113206) (lf 92918464454791) (lf 92918464454791)) (lf 12148170901) (lf 16711868617) (lf 3490077)) (node (node (lf 954862087250813074) (lf 14630559834) (lf 954862087250813074) (lf 954862087250813074)) (lf 8389107771) (lf 9298167940976811344076) (lf 3539287)) (node (lf 6936696433977169445004) (lf 118210990497927) (lf 1925227) (lf 3359103)) (node (lf 12416524455) (lf 5436465229) (lf 112434676557187076642734132) (lf 286750))) (node (node (node (lf 10403045515) (lf 123157785346106) (lf 10403045515) (lf 10403045515)) (lf 828762948696850582) (lf 51133398278171) (lf 3162411)) (node (node (lf 84023517546404981246148614) (lf 15704342629) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1135011022027194524) (lf 1843297) (lf 3514795)) (node (lf 18144022470681) (lf 15638012041) (lf 7315742797) (lf 14362476630)) (node (lf 129205167022219) (lf 50033618231379) (lf 1693419988130267192) (lf 16643981342)))) (node (node (node (node (lf 1335431) (lf 15435874339) (lf 1335431) (lf 1335431)) (lf 63225878437907) (lf 8929206032956583854226) (lf 139104597278908)) (node (node (lf 113809185431687) (lf 15704342595) (lf 113809185431687) (lf 113809185431687)) (lf 136901614280857) (lf 68725718605909) (lf 3408193)) (node (lf 50029859676187) (lf 1630403) (lf 893029) (lf 3375473)) (node (lf 1368227) (lf 1679437) (lf 860241) (lf 119856968712216))) (node (node (node (lf 10134560903) (lf 14631157850) (lf 10134560903) (lf 10134560903)) (lf 8929061900174174208146) (lf 1540282755446358038) (lf 3482023)) (node (node (lf 12013707411) (lf 136353267253326) (lf 12013707411) (lf 12013707411)) (lf 103916399648939) (lf 139103053766869) (lf 3359055)) (node (lf 837755303000948874) (lf 1630279) (lf 1908841) (lf 3424633)) (node (lf 56628540137479) (lf 44535523139599) (lf 133605831098546) (lf 13087506460))) (node (node (node (lf 110511187435657) (lf 12214640694) (lf 110511187435657) (lf 110511187435657)) (lf 16443220149) (lf 15101239449) (lf 3490079)) (node (node (lf 17044108140551) (lf 133055537627226) (lf 17044108140551) (lf 17044108140551)) (lf 8389107765) (lf 9298154428528259072156) (lf 3473755)) (node (lf 8117414155484147122316) (lf 8486466154191170060422) (lf 1630362445917274154) (lf 3473791)) (node (lf 15637881001) (lf 6510223437) (lf 139104664576213) (lf 12482723870))) (node (node (node (lf 13624500363) (lf 128655343566906) (lf 13624500363) (lf 13624500363)) (lf 100617260679318) (lf 12765570287955625000986) (lf 3162419)) (node (node (lf 118207768879239) (lf 16643981413) (lf 118207768879239) (lf 118207768879239)) (lf 4228341815) (lf 1585320401457250336) (lf 3342691)) (node (lf 53328528793625) (lf 58829979623499) (lf 139104127639725) (lf 15436218470)) (node (lf 12684992683) (lf 50033618214931) (lf 16712114409) (lf 12214255651)))) (node (node (node (node (lf 1597579) (lf 16241279011) (lf 1597579) (lf 1597579)) (lf 102816619602099) (lf 1745107) (lf 778303)) (node (node (lf 7674566190327676371080) (lf 16643981379) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1116994424628740248) (lf 53332555767837) (lf 3547567)) (node (lf 32437673615371) (lf 630857) (lf 1941733) (lf 3482023)) (node (lf 160535408967714) (lf 7315628109) (lf 64329148424243) (lf 126454038577176))) (node (node (node (lf 11208351879) (lf 15436464230) (lf 11208351879) (lf 11208351879)) (lf 4094074931) (lf 14430134423) (lf 3178761)) (node (node (lf 14161207443) (lf 14362124374) (lf 14161207443) (lf 14161207443)) (lf 846779546229620890) (lf 139103053766813) (lf 3539279)) (node (lf 85837127663781805736280076) (lf 56629748359175) (lf 8121032777) (lf 3187075)) (node (lf 96218610196615) (lf 12322848423588720623686) (lf 66528306159669) (lf 123155772080156))) (node (node (node (lf 1812062219) (lf 133053121708086) (lf 1812062219) (lf 1812062219)) (lf 30239992635415) (lf 16711950489) (lf 3227941)) (node (node (lf 47832447000599) (lf 15369764960) (lf 47832447000599) (lf 47832447000599)) (lf 139100906021045) (lf 6510338127) (lf 3244381)) (node (lf 18144022421519) (lf 7047094345) (lf 15906726059) (lf 10470162460)) (node (lf 58827831861259) (lf 123709085573321) (lf 139104664330421) (lf 14362001438))) (node (node (node (lf 95118293049483) (lf 13825065027) (lf 95118293049483) (lf 95118293049483)) (lf 3825655833) (lf 121510733373595) (lf 3359031)) (node (node (lf 819738705199775878) (lf 128658296356966) (lf 819738705199775878) (lf 819738705199775878)) (lf 516153) (lf 1859683) (lf 3457383)) (node (lf 6509830173) (lf 58829979607051) (lf 1135037413930598572) (lf 16912613500)) (node (lf 15906349229) (lf 102158438002440724053245970) (lf 2072701) (lf 1597475)))) (node (node (node (node (lf 1105927) (lf 16912449571) (lf 1105927) (lf 1105927)) (lf 133603213615283) (lf 2007253) (lf 3195139)) (node (node (lf 936836693155217544) (lf 117661569302606) (lf 936836693155217544) (lf 936836693155217544)) (lf 33539064487979) (lf 68725718556701) (lf 3293509)) (node (lf 85232590957988797898440714) (lf 1745091) (lf 1612345848116297798) (lf 3424627)) (node (lf 1417385) (lf 14832771277) (lf 1666395090623021106) (lf 138548666662936))) (node (node (node (lf 13356032135) (lf 16912859260) (lf 13356032135) (lf 13356032135)) (lf 7852236853) (lf 14430150809) (lf 3211543)) (node (node (lf 46732801122323) (lf 133055269191766) (lf 46732801122323) (lf 46732801122323)) (lf 102816283967642) (lf 123709890863261) (lf 3359063)) (node (lf 121506572230805) (lf 56630687883271) (lf 136904835670185) (lf 3416479)) (node (lf 127005875364007) (lf 14027448523) (lf 68727597867061) (lf 128653330300956))) (node (node (node (lf 5033385995) (lf 13087752250) (lf 5033385995) (lf 5033385995)) (lf 11437260579116744491030) (lf 1117010369560772760) (lf 3162407)) (node (node (lf 30238650327047) (lf 136354475212896) (lf 30238650327047) (lf 30238650327047)) (lf 139100905971869) (lf 6376087583) (lf 3408225)) (node (lf 86441664369572614550798350) (lf 15638077641) (lf 15772442795) (lf 12483428410)) (node (lf 102815948431499) (lf 123709085524113) (lf 9298262528114529304756) (lf 1875998))) (node (node (node (lf 918828892453707914) (lf 14630469699) (lf 918828892453707914) (lf 918828892453707914)) (lf 8120639541) (lf 120960977551514) (lf 3211577)) (node (node (lf 10268893321) (lf 133056611369066) (lf 10268893321) (lf 10268893321)) (lf 499745) (lf 106994141370980030466244642) (lf 3391851)) (node (lf 123705863938193) (lf 129207314784459) (lf 1925295) (lf 10939990040)) (node (lf 11745419407) (lf 118211795902611) (lf 1711436585662906428) (lf 13825761358))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15033172003) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 63225878454323) (lf 133605361344659) (lf 139104127525053)) (node (node (lf 96216999387275) (lf 1876163) (lf 96216999387275) (lf 96216999387275)) (lf 101717107875993) (lf 53332555817037) (lf 3277117)) (node (node (lf 17044376608787) (lf 138555109113976) (lf 17044376608787) (lf 17044376608787)) (lf 614467) (lf 1876069) (lf 3178861)) (node (lf 352291) (lf 8043708269824413548682) (lf 7315726417) (lf 13087473688))) (node (node (node (lf 4764917767) (lf 1597614) (lf 4764917767) (lf 4764917767)) (lf 6863008549520194945170) (lf 52232641470535) (lf 3326211)) (node (node (lf 3422773267) (lf 126457662455886) (lf 3422773267) (lf 3422773267)) (lf 11584834534455804051482) (lf 123709890977997) (lf 3244363)) (node (lf 120409073885339) (lf 1876173) (lf 15504007335) (lf 3252619)) (node (lf 1876149) (lf 15906480269) (lf 134156727894194) (lf 100066027552796))) (node (node (node (lf 110510650499207) (lf 117659958689846) (lf 110510650499207) (lf 110510650499207)) (lf 16443154611) (lf 14430052505) (lf 3359007)) (node (node (lf 1237015) (lf 15369715802) (lf 1237015) (lf 1237015)) (lf 68723570860085) (lf 8265136760400524181660) (lf 3359067)) (node (lf 8117288054694580748428) (lf 118211393151111) (lf 58830516477995) (lf 3383707)) (node (lf 11342766217) (lf 53331750412361) (lf 139104933028083) (lf 1335326))) (node (node (node (lf 13624270987) (lf 12483076154) (lf 13624270987) (lf 13624270987)) (lf 101167352135846) (lf 51133398212635) (lf 3244331)) (node (node (lf 100615582834835) (lf 15705350250) (lf 100615582834835) (lf 100615582834835)) (lf 516155) (lf 1585320401457348688) (lf 3539297)) (node (lf 2214846493) (lf 1663051) (lf 8389501005) (lf 14630912090)) (node (lf 6862972516324592599178) (lf 63227757764691) (lf 206716307144760) (lf 16912449566)))) (node (node (node (node (lf 1597575) (lf 15436374118) (lf 1597575) (lf 1597575)) (lf 92484965266054652776169490) (lf 6241820755) (lf 139104060407996)) (node (node (lf 113811198713999) (lf 15705071722) (lf 113811198713999) (lf 113811198713999)) (lf 136901614182553) (lf 68725718605901) (lf 3440961)) (node (lf 50031738724379) (lf 1663171) (lf 958565) (lf 3408241)) (node (lf 1400995) (lf 5436448843) (lf 202317388120144) (lf 123155503644696))) (node (node (node (lf 11208302727) (lf 15033811040) (lf 11208302727) (lf 11208302727)) (lf 8929061901273685835922) (lf 1540282755446259734) (lf 3514795)) (node (node (lf 14161191059) (lf 138552290541646) (lf 14161191059) (lf 14161191059)) (lf 103916399648923) (lf 121510733455517) (lf 3440975)) (node (lf 981870491076804746) (lf 47834058006599) (lf 8121032807) (lf 3449251)) (node (lf 1324087979878400006) (lf 44535523106831) (lf 2007157) (lf 113260167282716))) (node (node (node (lf 900812294652502150) (lf 15369420854) (lf 900812294652502150) (lf 900812294652502150)) (lf 1499191) (lf 16711852185) (lf 3522847)) (node (node (lf 30238650343447) (lf 136354072559706) (lf 30238650343447) (lf 30238650343447)) (lf 8389107741) (lf 9298167940976408625308) (lf 3490139)) (node (lf 8117414157133615890572) (lf 1646665) (lf 1630361895557480490) (lf 3506559)) (node (lf 15637749897) (lf 6510223433) (lf 139104664576181) (lf 548894))) (node (node (node (lf 86321394720907) (lf 133053390143546) (lf 86321394720907) (lf 86321394720907)) (lf 1515577) (lf 12765570287955624935450) (lf 3277107)) (node (node (lf 118209782161559) (lf 16644874360) (lf 118209782161559) (lf 118209782161559)) (lf 4228341791) (lf 15101304993) (lf 3359079)) (node (lf 6509830175) (lf 58829979639883) (lf 130307900154029) (lf 15704653930)) (node (lf 11611234445) (lf 63227757748243) (lf 16712114361) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 16241680498) (lf 1335443) (lf 1335443)) (lf 100617462112403) (lf 14832804051) (lf 25636356158)) (node (node (lf 936828446616682632) (lf 16644595832) (lf 936828446616682632) (lf 936828446616682632)) (lf 1116994424628641944) (lf 68725987057741) (lf 3178821)) (node (lf 50029859659787) (lf 11953940565911115726914) (lf 2007269) (lf 3506545)) (node (lf 1384611) (lf 14027432139) (lf 1666395641519816786) (lf 128653061865496))) (node (node (node (lf 13355835527) (lf 15704899690) (lf 13355835527) (lf 13355835527)) (lf 7852171315) (lf 118211594469526) (lf 3162383)) (node (node (lf 12013756563) (lf 15369683030) (lf 12013756563) (lf 12013756563)) (lf 103366643826858) (lf 139103322218709) (lf 3162451)) (node (lf 103914654638235) (lf 56630687948871) (lf 13282196222757368004680) (lf 3219847)) (node (lf 100616656707719) (lf 12322848423588720623630) (lf 68727329415253) (lf 10469810204))) (node (node (node (lf 2885804043) (lf 136351656640566) (lf 2885804043) (lf 2885804043)) (lf 11437260579666835947558) (lf 16711753881) (lf 3260709)) (node (node (lf 30238650327059) (lf 126458870415456) (lf 30238650327059) (lf 30238650327059)) (lf 103916399599773) (lf 6510338079) (lf 3342685)) (node (lf 17044242358287) (lf 12101532530700077023240) (lf 130307900334283) (lf 1179678)) (node (lf 1342104577679573002) (lf 114912858284177) (lf 9298276040563618513108) (lf 14630469662))) (node (node (node (lf 95118293082253) (lf 13826023502) (lf 95118293082253) (lf 95118293082253)) (lf 8120639543) (lf 120960977617098) (lf 3424567)) (node (node (lf 963853893275631750) (lf 133056342933606) (lf 963853893275631750) (lf 963853893275631750)) (lf 4228325409) (lf 63229100089443) (lf 3506535)) (node (lf 6509830169) (lf 99739700883462732043010058) (lf 1067481769849749676) (lf 85772107743256)) (node (lf 15906218125) (lf 102158438020455122562727954) (lf 68727329366109) (lf 1335363)))) (node (node (node (node (lf 1543626759) (lf 16912769148) (lf 1543626759) (lf 1543626759)) (lf 102816619585683) (lf 1745045) (lf 3227907)) (node (node (lf 1204243) (lf 119860592590926) (lf 1204243) (lf 1204243)) (lf 33539064487963) (lf 105180088500219139439820828) (lf 3342661)) (node (lf 102814874558611) (lf 1679561) (lf 1612345848116297766) (lf 3473779)) (node (lf 1482921) (lf 15906513101) (lf 134706483716275) (lf 10469228572))) (node (node (node (lf 7305658333200028598407) (lf 102266795671606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 93091568025198314593337364) (lf 15101255881) (lf 3244315)) (node (node (lf 86321931657363) (lf 136353804124246) (lf 86321931657363) (lf 86321931657363)) (lf 1548349) (lf 139103322218653) (lf 3424599)) (node (lf 103914386186381) (lf 98530627489893313900199942) (lf 1117020816129425608) (lf 3441021)) (node (lf 127005875298439) (lf 936862535504150670) (lf 66528305913909) (lf 133051376877596))) (node (node (node (lf 5033517067) (lf 113262180548666) (lf 5033517067) (lf 5033517067)) (lf 101717107957927) (lf 1117015867118911640) (lf 3211559)) (node (node (lf 47830836371463) (lf 138553498501216) (lf 47830836371463) (lf 47830836371463)) (lf 139100905906333) (lf 6376054863) (lf 3440993)) (node (lf 86441664369572614550765582) (lf 14027399305) (lf 1062978719843958954) (lf 1179715)) (node (lf 129205167038635) (lf 1008921229322191048) (lf 9298276040562678857908) (lf 15435874334))) (node (node (node (lf 1171471) (lf 14631329882) (lf 1171471) (lf 1171471)) (lf 8120639513) (lf 990912328639266970) (lf 3359035)) (node (node (lf 10268876937) (lf 136355146301546) (lf 10268876937) (lf 10268876937)) (lf 466977) (lf 133606435250403) (lf 3441003)) (node (lf 123705863905425) (lf 120410282221707) (lf 1892559) (lf 11678187544)) (node (lf 96218677297294) (lf 133605361361107) (lf 1711436585126035516) (lf 14362001443))))) (node (node (node (node (node (lf 1138823) (lf 15033720928) (lf 1138823) (lf 1138823)) (lf 32439284424723) (lf 8043744303020015894674) (lf 139104597410012)) (node (node (lf 113809185431691) (lf 15435874371) (lf 113809185431691) (lf 113809185431691)) (lf 136901614297257) (lf 68725987057755) (lf 3350935)) (node (lf 17044376608779) (lf 680003) (lf 827491) (lf 3244397)) (node (lf 417827) (lf 8634004080183119200394) (lf 893033) (lf 113259898847256))) (node (node (node (lf 4765048839) (lf 13825851470) (lf 4765048839) (lf 4765048839)) (lf 8929061901273753084066) (lf 47834326425623) (lf 3350935)) (node (node (lf 5570256915) (lf 128656685744206) (lf 5570256915) (lf 5570256915)) (lf 11584834534455803985946) (lf 139103322218715) (lf 3293515)) (node (lf 120409073868947) (lf 1876181) (lf 127008828350631) (lf 3375481)) (node (lf 1026919682631073954) (lf 1695823) (lf 134156727763122) (lf 102265050841116))) (node (node (node (lf 92919001325703) (lf 119858981978166) (lf 92919001325703) (lf 92919001325703)) (lf 12685090997) (lf 16711868569) (lf 3408159)) (node (node (lf 17044108140563) (lf 126458467762266) (lf 17044108140563) (lf 17044108140563)) (lf 68723570860061) (lf 9298167940976811344028) (lf 3391835)) (node (lf 8117414157133615939732) (lf 127008023044231) (lf 1630362445917470794) (lf 3408255)) (node (lf 15637749927) (lf 5436465225) (lf 136905641320661) (lf 1425438))) (node (node (node (lf 11476885643) (lf 15369453626) (lf 11476885643) (lf 11476885643)) (lf 101167352135830) (lf 50033349713947) (lf 3309867)) (node (node (lf 118207768879251) (lf 16241279077) (lf 118207768879251) (lf 118207768879251)) (lf 516151) (lf 1585320401457348640) (lf 3162467)) (node (lf 53328528793629) (lf 50033081294923) (lf 13429788191944845590604) (lf 15033565280)) (node (lf 8633859947400709554314) (lf 63228026200147) (lf 206716307046456) (lf 1425443)))) (node (node (node (node (lf 1204363) (lf 15704342563) (lf 1204363) (lf 1204363)) (lf 92487031301390908245950482) (lf 7852433491) (lf 1139544861982818492)) (node (node (lf 114908697059469) (lf 16241279043) (lf 114908697059469) (lf 114908697059469)) (lf 833265998702641304) (lf 68725718605853) (lf 3506497)) (node (lf 32437673615379) (lf 1728707) (lf 1876195) (lf 3441009)) (node (lf 1466531) (lf 6241755211) (lf 1990771) (lf 10201374744))) (node (node (node (lf 13355786375) (lf 1425509) (lf 13355786375) (lf 13355786375)) (lf 1482805) (lf 12617996332616565440534) (lf 3547567)) (node (node (lf 10403111059) (lf 119861129461846) (lf 10403111059) (lf 10403111059)) (lf 103916399583387) (lf 139103053766861) (lf 3457359)) (node (lf 1286173) (lf 56630151028807) (lf 7047274569) (lf 3473785)) (node (lf 1324114368157466630) (lf 52232104534087) (lf 68727597867123) (lf 117658213859356))) (node (node (node (lf 1138699) (lf 126456051843126) (lf 1138699) (lf 1138699)) (lf 31339772796967) (lf 16711950537) (lf 3178789)) (node (node (lf 47830836387863) (lf 138553095848026) (lf 47830836387863) (lf 47830836387863)) (lf 11658900734477227950108) (lf 6510338139) (lf 3539291)) (node (lf 18144022454295) (lf 5436416071) (lf 15906726115) (lf 3539327)) (node (lf 1044936279962468488) (lf 123709085573325) (lf 139104933028053) (lf 1597470))) (node (node (node (lf 95117487743115) (lf 136351925076026) (lf 95117487743115) (lf 95117487743115)) (lf 3825655861) (lf 12765570287405265141786) (lf 3309875)) (node (node (lf 118209782145171) (lf 16912449637) (lf 118209782145171) (lf 118209782145171)) (lf 4228309023) (lf 15101206689) (lf 3408231)) (node (lf 2214830105) (lf 50033081278475) (lf 139104127393965) (lf 16241524850)) (node (lf 15906218155) (lf 63228026183699) (lf 16712016057) (lf 12482723875)))) (node (node (node (node (lf 1597587) (lf 16643981347) (lf 1597587) (lf 1597587)) (lf 133602945179827) (lf 16443416787) (lf 3162371)) (node (node (lf 936836693155233932) (lf 16912449603) (lf 936836693155233932) (lf 936836693155233932)) (lf 1116994424494424216) (lf 53332555702301) (lf 3195205)) (node (lf 50031738740763) (lf 1646787) (lf 1892455) (lf 3359091)) (node (lf 1417379) (lf 14832738507) (lf 1666395641519816754) (lf 133051108442136))) (node (node (node (lf 11208417415) (lf 16241770610) (lf 11208417415) (lf 11208417415)) (lf 4094107701) (lf 15101255893) (lf 3244303)) (node (node (lf 14161240211) (lf 126458199326806) (lf 14161240211) (lf 14161240211)) (lf 103366643826842) (lf 123709890928797) (lf 3277139)) (node (lf 86322065875085) (lf 47834057990151) (lf 136904835915977) (lf 3375485)) (node (lf 127005875314855) (lf 12322848423588720590862) (lf 68727329415221) (lf 15369207836))) (node (node (node (lf 5033287691) (lf 138550679928886) (lf 5033287691) (lf 5033287691)) (lf 11437260579666835947542) (lf 1117015867253227720) (lf 3309861)) (node (node (lf 47830836371475) (lf 128657893703776) (lf 47830836371475) (lf 47830836371475)) (lf 139100906021037) (lf 6376087639) (lf 3318163)) (node (lf 52228882915351) (lf 1646791) (lf 130307900137643) (lf 1425552)) (node (lf 1342130965958639626) (lf 123709085573265) (lf 9298276040563618513076) (lf 15033171998))) (node (node (node (lf 112710479126669) (lf 14362001475) (lf 112710479126669) (lf 112710479126669)) (lf 66524279136281) (lf 990912328639266970) (lf 3506487)) (node (node (lf 1253401) (lf 136354877866086) (lf 1253401) (lf 1253401)) (lf 499769) (lf 106993846205060452603936802) (lf 3342697)) (node (lf 88521223381137) (lf 99740291233316286277107722) (lf 1925351) (lf 10200793112)) (node (lf 1062952877763674252) (lf 120410953392339) (lf 1711436585663037532) (lf 1597603)))) (node (node (node (node (lf 2617368583) (lf 12215238710) (lf 2617368583) (lf 2617368583)) (lf 133603213631667) (lf 16443482325) (lf 3260675)) (node (node (lf 1812127763) (lf 123159127523406) (lf 1812127763) (lf 1812127763)) (lf 33539064422427) (lf 105181121517887267174711324) (lf 3211591)) (node (lf 120407060603027) (lf 1745097) (lf 1612345848116068390) (lf 3506547)) (node (lf 1876137) (lf 14027432077) (lf 134706483585203) (lf 10469269532))) (node (node (node (lf 145137145552902) (lf 12214362166) (lf 145137145552902) (lf 145137145552902)) (lf 12416622771) (lf 16711950551) (lf 3277083)) (node (node (lf 99516339658901) (lf 138552827412566) (lf 99516339658901) (lf 99516339658901)) (lf 4094124085) (lf 139103053717661) (lf 3473751)) (node (lf 121506572230797) (lf 118211393167559) (lf 1049465172316979368) (lf 3506557)) (node (lf 8486285992611741450374) (lf 1712209) (lf 112434528969722038816768052) (lf 136349911810076))) (node (node (node (lf 10403029131) (lf 117660227125306) (lf 10403029131) (lf 10403029131)) (lf 101717107957911) (lf 1794139) (lf 3260711)) (node (node (lf 47832447049751) (lf 15435874405) (lf 47832447049751) (lf 47832447049751)) (lf 851282596235411612) (lf 6376054815) (lf 3473761)) (node (lf 86441664369572064459407374) (lf 1908937) (lf 1941613) (lf 1597584)) (node (lf 102816082649227) (lf 941365585509941392) (lf 2039929) (lf 15704342558))) (node (node (node (lf 43432789794827) (lf 15033172035) (lf 43432789794827) (lf 43432789794827)) (lf 11511308765289750364184) (lf 120410617757850) (lf 3391803)) (node (node (lf 12416458905) (lf 138554169589866) (lf 12416458905) (lf 12416458905)) (lf 1441185969646010400) (lf 8634112179769926238370) (lf 3457387)) (node (lf 88521156264080) (lf 129207314800843) (lf 1892527) (lf 100065759117336)) (node (lf 1466419) (lf 133605361377491) (lf 139104664527069) (lf 14362632278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x241e1e484d30765 0x242618183090a35 0x242e0c181890a39 0x1bb2486c3590651) (w 0x1d14322490f8e8a 0x236a488c6890c8b 0x562489c8d50a5a 0x5b448ac2e9022e)) (q (w 0x23343f1886f099e 0x1a463178690922f 0x1caa48cc103056d 0x2476346891b8e5a) (w 0x1c3e395872d0e1d 0xca248fc11710c5 0xb9c40f4921888a 0x1cac39686dc9247))) (q (q (w 0x13aa493c4eb124b 0x1782494c16d09aa 0x45c434492b8a5a 0x191436c492d918e) (w 0x24c63a68614925f 0x574499c64b0c5a 0x24de3a18614926b 0x24ee39389398c62)) (q (w 0x24f6314872b0bc9 0x1d0a49fc7450db1 0x185436c89418e8a 0x1c9a4a2c4eb1287) (w 0x24ac28d8947921e 0x1d1433e49498a5a 0x252e49d85e48cfb 0x14844a6c62b0de5)))) (q (q (q (w 0x25064a08726929f 0x11d24a8c93b1255 0x24ec2f1495386fe 0x255e136826692ab) (w 0x24324acc3ff08e9 0x1d14385495b872a 0xca24afc74312bb 0x99a1e8c3d107aa)) (q (w 0x24da1eac0e50442 0x193249bc63105ca 0x1c94383464d8c5e 0x1c1e18a85670d32) (w 0x258607481b904d1 0x1f724b1c21f0569 0x16b44a8496582da 0x1854317874e92cf))) (q (q (w 0x25ae062826692d3 0x25b629081a904d5 0x25be17282e71079 0x1d9a4b8c11702b5) (w 0xb94410497382da 0x63c111801892eb 0x19ae399866a92ef 0x25e60c9820f0c9e)) (q (w 0x17724bdc27504a9 0xb142fc497d8492 0xb4026497f8b76 0x16344ae86ec805b) (w 0x246615e891892bb 0x26060f581ef0c11 0x256a4c1c67d0d11 0x11ec23c84f10826))))) (q (q (q (q (w 0x1b4c3928698930b 0x169a4c3c49d062a 0x1cec36d49898b8a 0xb6415b498b8e72) (w 0x21e43ff8018931b 0x26461428100931f 0x1aba4c9c6e30dc1 0x1b8c35849958e26)) (q (w 0x265e31486748d63 0x1f524ccc92f09d1 0x48c00c499b89ae 0x1d14362499d823e) (w 0x1a024d0c6d9133f 0x1cec33f49a38c5a 0x268e4d186cc934b 0x269e43182d911b9))) (q (q (w 0x200e43e88030031 0x624d4c99f0e6d 0x624d5c81d1132 0x62403c8071102) (w 0x1a723f8c85b0fe2 0x196418a89ad8c4e 0x26c63a48614935f 0xf3c27849b38c52)) (q (w 0x114422583290972 0x25a64b48678936b 0x26de25c84b50651 0x26e6257837908f5) (w 0x22ba490c43b1241 0x18224ddc4d909ba 0x694289851505be 0xf3c19449bd8346)))) (q (q (q (w 0x1f9426f88be937f 0x1f4426f889a9383 0x4c00b812a9387 0x138426e87d2938b) (w 0xc3c23a49c39386 0x1d1433949c7861a 0x247648e85e49393 0xa924e5c9c90d11)) (q (w 0x18b433b49cd83fe 0x144c28a86068cef 0x13c423a895b139f 0x1cb435e49d1894e) (w 0x1aea4eac64913a7 0x276639389d78e8a 0x1fb642087ed0031 0x22f24edc9d30d59))) (q (q (w 0x9aa4eec84504ea 0x12bc19449df8376 0x278e4eb86d893c3 0x192a4f2c73b0e71) (w 0x9d446d462d8c5a 0x1cd4328464b9092 0x19b233dc1930cf6 0x188632a82110c42)) (q (w 0x1ffe45a87ff034d 0x18224f3c6950629 0x69a4f4c5130a2a 0x1f1a40ec8f1103a) (w 0x189c32c49eb85de 0xb9c3e446278326 0x27b628a85a48cb3 0x63c13549ef8a1e)))))) (q (q (q (q (q (w 0xc3c21a49f18316 0x17142d249f38616 0x27de3a286aa93eb 0x1cec36349f98db2) (w 0x1f1c26f882893f7 0xd2e185834a93fb 0x27fe3ed84df1169 0x280641384e10f8d)) (q (w 0x22ba4cdc99b0fa5 0x266e4cd84df09b6 0x231a501c38108e9 0x1f02502c8f507d2) (w 0x1ee2503c2c30582 0x21b2504c8690582 0x20ea436c7bd0582 0x1f1a505c7a3059a))) (q (q (w 0x14b428f4a0d85d2 0x1f8c27088aa941f 0x1f8c26f88bc9423 0x23ac33d827e9427) (w 0x1fa4412801884ff 0x27cc4f880188cf7 0x21d43fd801893e3 0x285627a87de8ff7)) (q (w 0x13d446b4a178fc2 0x1ecc08588c09433 0x143c28a85a29437 0x287e0c581be943b) (w 0x21a43ee81090f71 0x288e371874c9443 0x289628885150be1 0x289e190832708ad)))) (q (q (q (w 0x28a6072821d04cd 0x2302315c62b0e21 0x28ae3d988dd091e 0x1c9c37cc7450df1) (w 0x163438785e6945b 0xa540ce8292945f 0xa56396871a8527 0x17f238dc7450e2d)) (q (w 0x91c15b4a318ac2 0x27943944a33847e 0x260e4c182a4946b 0x1ccc30b4a3785fe) (w 0x64c002864f1473 0x28f62d885e49477 0x1c6251fc5af0fc5 0x1c6c39347198e76))) (q (q (w 0x165a521c5971483 0x23f238bc6310e2e 0x28fc3f24a4584ea 0x186430b8004947f) (w 0x18664f2870c8c2f 0x1662386c5ad0bf1 0x15842fc4a478b5e 0x1cdc5184a498586)) (q (w 0x9cc13a87989497 0x293e13a881e949b 0x151a528c5610bed 0x18bc3414a538ac2) (w 0x29562d785fa8c5f 0x140252bc2751155 0x1cda280c1910a1e 0x14b42f34a598cfa))))) (q (q (q (q (w 0x134c26a87d094b7 0x227c27087d694bb 0xb0451b4a5d94ba 0xaf43054a378c26) (w 0x9d444a4a5f8b5a 0x278625589e094c3 0x106c2ec4a6388ea 0x272e4e5825694cb)) (q (w 0x299e3e384d51059 0x1bfa534c5ad0c15 0x92c2ec46ff8e26 0xa92535c60d0c0e) (w 0x1cec37d4a6d8412 0x29be20b84088df7 0x952538c62f0545 0x1832314c6290cea))) (q (q (w 0xc3c23f4675883e 0x1ccc35a4a73861a 0x29d62d685e48d6b 0xdd434a87330d45) (w 0x16bc45646a3862a 0x29e64eb870a94ef 0x10d419f84370651 0x29ee1ff847e867f)) (q (w 0xca253ec72d0de1 0xec21a4a7f894a 0x10641944a81806e 0x2a1620d83289507) (w 0x2a1e21b843d0651 0xca2544c3450869 0x66c14b4a8b889e 0x2a3e12082de951b)))) (q (q (q (w 0x152a53fc4a314fd 0xf4c4df4a918dfe 0x99c0e18a1e87a7 0x62549c26b137f) (w 0x17f23bdc7850ef6 0x1a52318c6310e6e 0x1a5618a80051472 0x28e62bf857b09fd)) (q (w 0x81e10082071475 0x2a56301824b0bb9 0xca20cac1950031 0x87c135435b86b6) (w 0x227426b889a952f 0x87c15d4a999376 0x26be4d781929537 0xd642784a9d8b72))) (q (q (w 0x2a8620d8606953f 0x2a8e41384dd1051 0x2a96457810d0f5d 0x2a9e41484d71055) (w 0x20b227fc50f09fd 0x1322554c82709a6 0x1c52263c4c70646 0xdec23d44c98dc6)) (q (w 0x107c2d14715895e 0x2ab61fe84791557 0x10d2557c4a70c15 0x182c41d4ab186ae) (w 0x188631081929567 0x2ad61cd83a30129 0x2ade07780f10031 0x11e255cc92f09cd))))))) (q (q (q (q (q (q (w 0x4aa55dc47f072e 0x56255ec0b5055a 0x16aa55fc4df019e 0x8541334ac1843e) (w 0x2b1639d86469587 0x139a563c5af1295 0x27ec3a34ac99286 0x2b3630a84691597)) (q (w 0x2b3e1b3836f0d29 0x11e423a8069070d 0x2b4e16682fe95a3 0x2b56122859f0bb1) (w 0x185248ec91d05fd 0xa842cd4ad79246 0x18c436242a18a9a 0x278c275463188d2))) (q (q (w 0x2b1436349e3885a 0x2b661f18694958b 0x2b6e216842901ae 0x2b6a56cc3eb15b1) (w 0xdbc19a84e101ba 0x14bc56c842f06ce 0x148428d83b7003e 0x1c4c35e86f10d5e)) (q (w 0x13843a4874b0e5a 0x2b761b3836f066a 0x2b7e228844b0651 0x11b2545c4491515) (w 0xad2570c36d0216 0x13aa571c2450496 0x4240ac4ae5925e 0x249c2f34ae785da)))) (q (q (q (w 0xa402649278a5a 0x11b2014c09b012e 0x26842734ae9890e 0x9f42f34aeb88d6) (w 0x2bbe506861495db 0x2bc6395872d0e92 0x64a264c4c90dc1 0x87c2d24af38cae)) (q (w 0x2bde491897515eb 0x2be629783cd0b19 0x169a57dc16d0f8d 0x25a412b4afd83fe) (w 0x13ac4fc83b292d3 0x95c33b86c095ff 0x2bf62d68afc8cef 0x1d5a580c93302b1))) (q (q (w 0x1c9c52d4b0382fa 0x10b435d8745160b 0x2c26296851a960f 0x562585c2e704ad) (w 0xf242c64ae595ca 0x2c3e0f18a9a961b 0x13aa588c3c509d5 0x1d0c3a286d90792)) (q (w 0x25d430a4b138c2a 0x1ba427d851a962b 0x1cb43788b08962f 0x2c6e30a87491633) (w 0x288e30a8a230d81 0x24cc48a4b1d885a 0x2c8636d84e6963f 0x2b22591c7470c29))))) (q (q (q (q (w 0x25d458f4b258932 0x1e8a593c7c71042 0x122441d8b2985b2 0x121c5598b2b890e) (w 0x2cb639d8b229567 0x2cc62fb8b2f8e72 0x2cce0da828504d1 0x2aca59ac4871591)) (q (w 0x1cec3a34ab38902 0xf242744b378e72 0x1a7634e83149673 0x20e4560897512cd) (w 0x2c9a4b3c5a30b8e 0x2c9e3e384db02d6 0x14b428d89470bcd 0x19ca59ec8331677))) (q (q (w 0x5ac12b84e7127e 0x146a339c2ef019a 0xb0c410495d92ba 0x14b41e48a2e967f) (w 0x1df42af881f04ee 0x28bc10f8b26945f 0x20b42d3877d1072 0x2a1c20d843b0872)) (q (w 0x20944188435018a 0x1392517c8330646 0x168a49fc743127e 0x2d062e38b278a9e) (w 0x257629683c912b9 0x17f25a1c6e30d81 0x25725a2c615166e 0xbbc58e495d89e6)))) (q (q (q (w 0x2d1e3e38b1d81be 0x2d26413833509b2 0x1c4c3a582f30c29 0x2cf4296851b0de6) (w 0x168c2798b4b9066 0x20e419a84d90836 0xd2451788291682 0x20ac2bc8827104a)) (q (w 0x18bc3a74a2f9066 0x17f25a0c6150552 0x25d416382a514b2 0x2d400c81291042) (w 0x26743d1810303fe 0x20ec2d387e9104a 0x11d424084ab083e 0x26762af8a2f08fe))) (q (q (w 0x1554517c41b0b45 0x16324cec99d169b 0x14b4387c92b0e1e 0x1a445694b4f9066) (w 0x19e25a9c6e516a3 0xefc2c646798d26 0x2d5e08587c696ab 0x20b42d1895d1071)) (q (w 0x2a1c20d8439104e 0x3c421a8a890656 0xc8c2af88251062 0x9dc33987c692bb) (w 0x1df4419895d103e 0x121c21c88390876 0xc8c4188a87105a 0x106c2d381ff104a)))))) (q (q (q (q (q (w 0x20c4543882d099e 0x209a339c323104a 0x16744b3495d8af2 0x153c2d549679066) (w 0x2b224b3c96716b3 0x2d764ba8b5b82ea 0x2c9a5afc335104d 0x20ac3398aa712ce)) (q (w 0x15e45a44967933a 0x20a44b3881f1066 0x19ce4ce882b0ce6 0x19cc41d85cb164d) (w 0x185459b85f88ce7 0x267616382a492cf 0x19cc23a841f164d 0x2cde1e48b4e8ce7))) (q (q (w 0x1392339cb4d0ce5 0x18525a4c58d0992 0xad44104b4d8e96 0x2d8615e82c7169f) (w 0x1d5a339c5770ce5 0x2d8e03e8161012e 0x1d1c56b821f1629 0x16b42fb87390e76)) (q (w 0x2c5641d85a30b56 0x248c5b2c93f0c29 0x2b925b3c8270792 0x1f1c4ba816b022e) (w 0x10d422380c50efa 0x2c525b4c821099e 0x121c267855f0a9e 0x19cc19485691076)))) (q (q (q (w 0x2b5a58ac831104a 0x2d225b5c6e30e9a 0x2db614385f10a56 0x1b025b7c4db0f8d) (w 0x207c069842d16d6 0x2dc606787c696d7 0x1d2439686bd085a 0x2dac10f89750c2a)) (q (w 0x20a422983350efa 0x20c412285dd087e 0x45c3e34b7389b2 0x20cc5b98b2696eb) (w 0x2c544168579104e 0x20c441283290ad2 0xdc50f4b158ce6 0x2c5658a8b58964f))) (q (q (w 0x994133819d164d 0x2c5423a882a964f 0x19cc19483a10732 0x19ce2bb8831104a) (w 0x69a58ac57916cd 0x2d662cf821716da 0x1ce439d86db09c9 0x2d642d285ad0bee)) (q (w 0x153c2bc88270792 0x19cc2af88310fd2 0xaf41618b4e8e73 0x121c39c8b14969f) (w 0x133c2b4856d1076 0x1ce620983288adb 0x19cc41288310ada 0x13a40a887c68adb))))) (q (q (q (q (w 0x1b2c36f861508d6 0x163438887130e96 0x133c2bc88270792 0x157c2b4883b090e) (w 0x20e4296867307c2 0x546419882d0ada 0xcd42c68a790851 0xfe4414895d0792)) (q (w 0x20e429681510652 0x157c41288310ada 0x133c419867307c2 0x87c4ba4151905a) (w 0x13ac5b183b68adb 0x1d1439686d90d5a 0x134421486bb0d7a 0x15e441383350792))) (q (q (w 0x1ab6419867307c2 0x1ab236fc0df02b1 0xca4416839d074a 0x20a4418882507fa) (w 0x19cc0a8882b07fe 0x2dc54d897482a3 0x117c2038b6b0c2a 0x1b04371874d104a)) (q (w 0x1ab61f088290852 0x1e8c2d28b610e19 0x18544ba8125043e 0x1ab4415847b16d6) (w 0x1d1437187370e9a 0x10a43be86bb0d82 0x15a41d0883b08a6 0x20a41f0855f0646)))) (q (q (q (w 0x2a8c2a985510a9e 0x20a42bc8b5f0af2 0x19cc0a8843f1516 0x15464198831104a) (w 0x2b8c39589751365 0x20c42d685dd1256 0x1d2456b46ad9072 0x9dc2f3872b0e5a)) (q (w 0x1c9c576470d903e 0x1c4630a87430e8a 0x1c36386821f12ea 0x1df426c86ad0b4a) (w 0x14b41ff84411056 0x116a356c3231072 0x209c356872b9606 0x153c2bc855309e2))) (q (q (w 0xe842b483230ce6 0x257c30a454f873a 0x9f40be877c8aa7 0x1c9c2f386ad8eae) (w 0x15442a7815092bf 0x209439c41519066 0x54633981511062 0x16922a7c0b304cd)) (q (w 0xc522a8c5c9042e 0x18642fb46738d32 0x2cb433f46198b1a 0xada34cc2a70cff) (w 0x15dc0a847398496 0x2b5c10f8b3e82a3 0x1b8c3a6873f0bf6 0x16b42d584cf0dc2)))))))) (q (q (q (q (q (q (q (w 0x168c2e2883b090e 0x15e441383c909ca 0x171441d8487099e 0x87c5b449b38b46) (w 0x1b84371874d15ae 0x133c2438a7989ca 0x16b45a785fa95db 0x1b8c39f8aed0b4e)) (q (w 0x133c24384e50dc2 0x169c2408a788e7f 0x1cfc41d85c50c0e 0x156c26781510692) (w 0x209c1e488251366 0x133c56b473f8af2 0x3c454b8b5c9367 0x1b84371874d1366))) (q (q (w 0xf24267848709ca 0x87c5ae49b39502 0x1b84371874d15ae 0x181c2d3848109ca) (w 0x1cfc4d9883b0b8a 0x209c1e484cf02a2 0x1cfe2bc84470efa 0x2bba4d9c5c50c0d)) (q (w 0x185253cc6e30e9a 0x2ada576c4e31552 0xd2421a89750252 0x3c454b8974956f) (w 0x27ac40f8ab71502 0x1d3441287e915da 0xf2427286e10dc6 0x12042bc88271552)))) (q (q (q (w 0x20ac55d837b08ea 0x209419484e30e7e 0x10fc416473f9062 0x45c154473f8e7e) (w 0xf24268893e8e9b 0x2ade0208092927f 0x2d1a576ca0b0bf5 0x207c4148833066a)) (q (w 0x1cfc2bc8aa3104e 0xdec2528474962b 0x2c5a59fc82b165b 0x2b64311852f0dae) (w 0xdbc1f5801d000a 0x241c1db8429085a 0x1d1437a86ab0d76 0x139437086d90dc6))) (q (q (w 0x2c5e1e4833509a2 0x2bba5a7c1c70a7d 0x13442bc8827127e 0x2bba5acc4871052) (w 0x209c49f882909a2 0xdec23a84810af2 0x20941948b591056 0x24fe39f88291062)) (q (w 0x2b6c567811508d9 0x10b41f583e301ba 0x1d1c39d86c70852 0xf1c3a4872d0d7a) (w 0xe2c41787e71046 0x1d3256dc833066a 0x15740ff882103a2 0x2b7427985ab1582))))) (q (q (q (q (w 0x208c56d83b306ca 0x1a0c19a882f0fce 0x1c4c357874f0d26 0x54441986150e96) (w 0x5ec3ab46838f8e 0x1d361df84f10d27 0x10a256dc3d90ead 0x1e8c3a683b308c2)) (q (w 0x1abc3418481091e 0x1d2c39687130d7a 0x20cc19a86150e92 0x2a8c58a8329141a) (w 0x24fc4168579104e 0x1cfc4148831104a 0xca449f882d167e 0x209a341c831104a))) (q (q (w 0x15e4415882d162e 0x26cc24089e10972 0x1f9c41186831076 0x20cc2a1858f105e) (w 0x20c441283290716 0x1a0e0a8873f1052 0x1172357c11708d9 0xc5235ec43501da)) (q (w 0x1b5c197869b8d36 0x64c27986570a36 0x16b42dc85bb0b46 0x1b8c39886f51256) (w 0xf2429684e50dc2 0x20ac1bd84748caf 0x2aa432b8481090e 0x208c4168579104e)))) (q (q (q (w 0xe2c419882f0fce 0x20e441888250652 0x136c30a46e18d06 0x1cc44a085e68e63) (w 0x168a39fc2ef04ee 0x146c2d6893f89e6 0x1cb439386f11256 0x14b43a187490e8a)) (q (w 0x16ac12285dc9283 0x9f459e4add8b46 0x17cc56e84f31072 0x26b43304b159062) (w 0x14742dc81ad062a 0x1cb439386f11256 0x1cc43a187490e8a 0x208c3e38a0d0e7e))) (q (q (w 0x20e4296882f0fce 0x20c42f98add09e6 0x20cc58a832f0672 0x209c220877d167e) (w 0xca41c586e10af2 0x1b863418831104a 0x1bcc389874b15dd 0x15e441383350a36)) (q (w 0x20cc41c852d09ae 0x1a0c2f98add09e6 0x1bc637088291062 0x20b44138aa30cad) (w 0x11d424084a50af2 0x1b84378882b06f6 0x20cc41787e71046 0x20c441283290716)))))) (q (q (q (q (q (w 0x159a370c6831072 0x16b43998b370e0a 0x13cc27d85a30dce 0x163c41787e71046) (w 0xbd427545678a86 0x1bb43a286150db2 0x14b44a0851b167a 0xbd61e484cf1066)) (q (w 0x1bb649c86d91251 0x1af440f87c705de 0xf242b382f50656 0x20b42678579104e) (w 0x20c441283290716 0x1bc637086831072 0x1c1613e816f05fd 0x209c26c8af10bc1))) (q (q (w 0x26dc30385ad0af2 0x20c441281510de2 0x20cc34188390a5a 0x298a378c6e11076) (w 0x159c17a473186f6 0x20cc2bc8827066a 0x20a441588390716 0x20c4412883b0e62)) (q (w 0x13cc560897485eb 0x25044a4861515ae 0x181c19a85ad1072 0x20b42bc89b7104e) (w 0x1bc44148aa705ea 0x1b8441d87311056 0x2094194883302a2 0x178217ac6831062)))) (q (q (q (w 0x2ca44104567924a 0x241a341c1170216 0x1b641b387450d56 0x20ec24384e5162e) (w 0xcd41e484191366 0x1f9c4118579104e 0x5442a1858f105e 0x1b8c36646ab9066)) (q (w 0x1b862b689228d9b 0x117c55386ab1059 0x20c421c8a8b1052 0x1aae17a8323104a) (w 0x1bc62ac841908e9 0x20aa398c12908fd 0x171c2d186ab0de2 0x37c12b45c785ea))) (q (q (w 0x1bc658d88328d57 0xbd239fc9511065 0x15945a447498836 0x14b441584870cae) (w 0x208c2ac84750792 0x209c2acc82f0fce 0x20e421b882d0af2 0x20ec2d188330b8e)) (q (w 0x1d2417a84190c0e 0x15b440f465782a2 0x112c30a877d04ee 0x156459e8941105a) (w 0x20cc2bc8827066a 0x10642d184f30b4e 0x181c41d86571052 0x20e417a81510832))))) (q (q (q (q (w 0x1bc22acc7490b8e 0x10dc551456d866a 0xbd42ac85791552 0x15665a984e685eb) (w 0x20ca2e3c67f0549 0x2dbc41546579612 0x1d2625a86068cff 0x1cfa3a5c3351695)) (q (w 0x2b2c2354941941a 0x2aa608689ad8c2a 0x181a565c41909e1 0xcd41d94ad7936e) (w 0x2bc619a890695df 0x20a217ac57705e9 0xff41fc89bb0e96 0x13cc2bc88271066))) (q (q (w 0xaec4ba474b85ea 0x101c19a80b70de2 0x136441988251052 0x26ee2bc88271056) (w 0x1cec3638b5708d5 0x207a363c6150e8e 0x9b413b874784ce 0x1d0c3a287270bce)) (q (w 0x11043be8a0d0c2a 0x20ac26c89bb0866 0x16842798579104e 0x20cc29682f50ab6) (w 0x1afc21445a18e96 0xcd432b86f30e26 0x16841ff88291546 0x15e4413883307c2)))) (q (q (q (w 0x1b022d0c2f509e6 0x2a8c19a842914f2 0x168441c843f1052 0x209c41982f507c2) (w 0x104c17a45a18af2 0x9ac0e181be8caf 0x2d1c40f41bf84ce 0x2405980b9037e)) (q (w 0x20943f48657080e 0xcd441584d905ea 0x20cc2bc88271052 0x195e4ec8428837f) (w 0x1b143a2873715d9 0x1e8c26c810b08d6 0x1c343be46c19076 0x10fc41c852d0882))) (q (q (w 0x1b1641584d91066 0x16b421f89411071 0x13640df86c50b4a 0x16842bc88271056) (w 0x20843708b40837f 0x40c0e881ff0562 0x99c01b82648d8b 0x24ac41c85ed0de7)) (q (w 0x10a435d87450e4e 0x16b419a89eb103e 0x1aec51184288d77 0x19c00c86c50b4a) (w 0xdec252855d08f6 0x20a45518329066a 0x6fc1ff83fd080a 0x54441288310fd2))))))) (q (q (q (q (q (q (w 0x209c41982f507c2 0x14020a8c5a10af2 0x71401641bf8622 0xbd60c884fe805b) (w 0x1752115c18f0455 0xc3c20344ff8a2a 0x140628a85d8880f 0x140a2d0c5150bb5)) (q (w 0x63c11445038322 0x102e187840a8453 0x7a20f2c18d03c9 0x6340f341e9831a) (w 0xe16186838483cf 0x702204c30f0811 0x63c11641c18316 0xd261858348845b))) (q (q (w 0x89a2eac5150bad 0x63c1124227831e 0x175e28a897c844b 0xe222ecc5150bb9) (w 0x144c2ba4389861a 0xe1e18683868aeb 0x14f22edc30d12b5 0x144429f453d8a22)) (q (w 0x150628885408a7f 0x15ca2b8c5130ae1 0xc3c53745738a26 0x1aee28a8a648bbb) (w 0x2b52362c1911471 0x107c54a470d8a2a 0x75e0c281d68e27 0xdda2e0c50d0b81)))) (q (q (q (w 0xc141ba4377860a 0x14d6284853486eb 0x16fa2e1c50d0b85 0x61c10845bf8a1a) (w 0x83e0c3820e8423 0x6b2106c1870419 0xc1c1fa41ad8306 0xfc618383f087eb)) (q (w 0x7521f9c30707e5 0x60c0d741d5830a 0xcf6181833c835f 0x13da27cc18909f1) (w 0x62427d44f78312 0x1d0e26d891489f7 0x2ba23a2c0e91665 0xb9c4bd474b899e))) (q (q (w 0x1b7e17786de8fd3 0x9fa48ac18712f1 0x27cc19f427f902e 0x134626889e2867f) (w 0x2bfa4a0c305159d 0x133c59a495b89a6 0x25ee1838ad892f3 0x2baa4bec4d515c9)) (q (w 0x188c00249bb899e 0x189631280048c47 0x1230dc61b0009 0x187c002461d8c3a) (w 0x187e3278192800b 0x64a327c6510325 0x19540c946518ca6 0x8f6338823c8327))))) (q (q (q (q (w 0xd5218ac6970629 0x1d3c30a43558d42 0x8f639d823c8c2b 0x190a1aac72d06a9) (w 0x1ccc37346438dc6 0x18d639986348ca7 0x198a32ac7330cb5 0x1cd430d465b8e66)) (q (w 0x193e39a864e8c37 0x187218ac7350629 0x1c94328461d8e4a 0x198e39286728ca3) (w 0x1232fc7090cbd 0x1c240c940058e12 0x190636b86408327 0x188a338c6d70d4d))) (q (q (w 0x1b5c34d46238dae 0x18e634386388ce7 0x19a2330c6870cc1 0x1a1c31246698d0e) (w 0x62e0c580188c4b 0x620ccc1990031 0x63400c41918322 0x63e0c78018831b)) (q (w 0x620cbc1970031 0x1f1400c46878fea 0x1a6e40680188d2f 0x62350c8150031) (w 0x206400c46a78f42 0x6640880188daf 0x69a005c00b034d 0x540d340118022)))) (q (q (q (w 0x69e3fb81a6802b 0x13da27cc30909f1 0xc2427d44f78612 0x13e628384f889f7) (w 0x13ea27bc50709ed 0xc4417a44fb8a0e 0x140e28785028dc7 0x1c32362c50f0d89)) (q (w 0x145438946e7882e 0x64618881908e13 0x69a343c3010d0d 0x1f3c34b41a7910a) (w 0x1a6e444869a8d2f 0x1a9a350c8910d41 0x225436b46a78f56 0x6644680188daf))) (q (q (w 0x2c7236fc4df0dbd 0x27ec591470d89be 0x10bc0aa83b88e27 0x27ec4e9899508de) (w 0x1c9659189b1169a 0x54232bc6571255 0xdb457741518aee 0x209417a8a2e8e5b)) (q (w 0x2b5c41d473382a2 0x14b42c6855f0ac2 0x54441a8831104a 0xca420987328e6b) (w 0xa92399c8251062 0x1cb4413473b934a 0x1e86086899c8e9f 0x54441282f50b45)))))) (q (q (q (q (q (w 0x1fd617b85e28f8b 0x24e44f287270bf2 0x29642fc47f79646 0x209417a8af6901b) (w 0x2c0c7481182a2 0x45c55f48158022 0x5840bc877d0f8e 0x1cd61df87349033)) (q (w 0x1e843d184bb09e2 0x2d34591862b134a 0x267634987a2910b 0x9dc4f1c9391609) (w 0x13c24f5c21f103e 0x12e456b8a39873a 0x27ac41088851076 0x2094220877d0cfe))) (q (q (w 0x101c0ff882b1062 0x1f1a442c3230172 0x207c5278969019a 0xdb41de882693d7) (w 0x56c237807d06ca 0xb0417f4a65822e 0x208453287c694df 0x18b436689eb043e)) (q (w 0x2dbc0b081ff1262 0x10c422084ef0efa 0x169405c8407110a 0x54441a882505ea) (w 0x204441587330646 0x13be3e283e11066 0x20e2408c27d15a5 0xf3c3a744ef89de)))) (q (q (q (w 0x12ec40c84f1077e 0x18b44d287a10f46 0x2d344988b23132a 0x101c05c85a48e9f) (w 0x13bc3e2843f0f43 0x1ccc191882505ea 0x2dbc39f44ef82a2 0x16ac37087c59056)) (q (w 0x16b40a8882505ea 0x26ba40cc4ef1072 0x10b41f182710662 0x207c069842b12d2) (w 0x24c44108b43043e 0x20a4553877d0e9e 0x7fc370843f08a6 0x1f9c411882f0b56))) (q (q (w 0xe2c419882505ea 0x54441a882b0e66 0x13bc40c85c51076 0x1d3e03381e684e3) (w 0x206600480b31525 0x1a22442c1eb05c5 0x246423549eb9272 0xa7c2a549198bf6)) (q (w 0x28343e2883894cb 0x207a3e2c4ef0b5a 0x2d0c21580d31032 0x2a9c203877d1262) (w 0x1f1421f84531052 0x9c41f0859f141a 0x9c627787330646 0x4aa277c6230cdd))))) (q (q (q (q (w 0x2b7430682ad026a 0x1f162d580b51062 0x24c43168abf0f8d 0x114c4148aa30efa) (w 0x13c40b087c5087e 0xdf41bc8399072a 0x16ac23a81030dc2 0xc8c41282f51576)) (q (w 0x19dc21546e1894a 0x207c52787c701be 0x20a41f081ff043e 0x20e4506827107fe) (w 0x209c19a86568cef 0x10aa32bc833079e 0x293c06f85e513b2 0x3e43e38267103e))) (q (q (w 0x195c278845b01fe 0xbd433b85a50b5a 0xf842528323104a 0x1ccc37083ff1052) (w 0x27f441c827102a2 0x54439986e107fe 0x42415240ff84e2 0x5e43e387a30582)) (q (w 0x1cd40ff84f108b6 0xc8c41282f50b4a 0x24e43858839094a 0x20845068b23134a) (w 0x1ccc37083ff01fe 0x3fe419827102a2 0x283407f85ad0e7d 0x1b841ff89fd1072)))) (q (q (q (w 0x3fe13881510e66 0x195e5118b710855 0x3fc229877d13fa 0xf841ff8829141a) (w 0x1ccc13881510dc2 0x9c639d864681ff 0x2aaa33bc10b0dbd 0x105c2d546e1882a)) (q (w 0x2b843e347338b4a 0x294a39ac9310d9a 0x1f1a39dcb4d0dfe 0x15f441347c582b6) (w 0x1d24529883a9033 0x2d3437f85470abe 0x283420d836d09e6 0x20d41d38ad11056))) (q (q (w 0x209441883290832 0x7cc2ba49d982a2 0x1d2453cc60b149f 0x1cee39d88348e93) (w 0x28bc07f89d91031 0x104c41288310652 0x276641288310652 0x13641fc8ad11055)) (q (w 0x15f441288271546 0x3fc0a8841913b2 0x276641288310652 0x57406e80d70c49) (w 0x292e4cf8a4a945f 0x26a42364a9388da 0xb1c247810d0bfa 0xcdc1968694952b))))))))) (q (q (q (q (q (q (q (q (w 0x154e2a9858c9547 0x24fa553c48f15c1 0x11bc2a3893f87c2 0x2b3e3898ae09557) (w 0x2cc2034ad5891e 0x2b9627985aa95b3 0x20403f809d0c45 0x2b7437483b5080e)) (q (w 0x13cc27c84bb0e9a 0x24c439d87a30d62 0x1f9c411883115aa 0x17cc22f83230b1e) (w 0x1baa3a6c83506da 0x1fc06384f90c4a 0x56c0ac8a530102 0x1b3c365864d0dfe))) (q (q (w 0x123c0858ae102c6 0x5ec2784ad586da 0x1d5c574c4bb07b2 0x1df456a87a315d7) (w 0x208c3a6844115ab 0x1d3641a858f0fce 0x208c3a6845315a9 0x1f1c41a858f0fce)) (q (w 0x3fc28b89d9141a 0x1d3607f881902a2 0x25ea56ac36d1031 0x2bbe03f8081078e) (w 0x7fc57bc3e10b4d 0x2b6c58184f095ff 0x276425c832308b6 0x2c02581c74d1076)))) (q (q (q (w 0x1f1c0b080cf0d06 0xe7427884530efa 0x2c0c2e289b30c16 0x20ec25c8829141a) (w 0x1d3a581c9d90e9a 0x183415b82b50ade 0x9dc4a5474f8972 0x2c5656d89d8960b)) (q (w 0x31c20685330d29 0x11bc2f4807f003a 0x246c0ad815908da 0x1a243468645133e) (w 0x16b415e868305fe 0x20c44128ad70c1a 0xe2c3f38823105e 0x27643a6883b0972))) (q (q (w 0x1be455545e984fa 0x180417f8689133e 0x1d3a555c55f057a 0xf84572474f843e) (w 0xa94237854703fe 0x1a2433e899f0df2 0x1d3c41082c105fe 0x182c2d68b05103e)) (q (w 0x1a4c3d1810b1556 0x15f441385e90abe 0x9f4278816115aa 0x20e441a80ff141a) (w 0x12e458a84410efa 0x2c0c3a6883b13b2 0x2c0c21f87c702a2 0x20d42b08b4481ff))))) (q (q (q (q (w 0x1d360ff89568bd3 0x13c4395c3230e55 0x3fc4158b15094a 0x2d443d1474f93b2) (w 0x58452986930e06 0x20c441d8add09e6 0xaf448e4aab906a 0x2b5c3068ad58b5a)) (q (w 0x9f41b283991556 0x11041ff877d08ea 0x209427881610e9e 0x129419181511062) (w 0x276407f882b141a 0x20820a8cb151072 0xbfc3d182c3024a 0x5a43e3474f95a6))) (q (q (w 0x1d3e13e874f1557 0x10ac08183e108f1 0x1f1c0678abf15af 0x584498862d1686) (w 0x2c0e20889ae95cb 0x1df42528ae509e1 0x11d2572cadb08a6 0x24cc55f4b05872a)) (q (w 0x10fc5728828962b 0x3fc4158a0d02a2 0x100c21a40ff93b2 0x2b961a3843482a3) (w 0xffc23a83791401 0x3fc33f84a513fa 0x1a4417f40ff93b2 0x17dc4d4846893b3)))) (q (q (q (w 0x20d4413856106da 0x18c22fbc5770afa 0x2a0a318c56106da 0x1bd258bc8251062) (w 0xcd428d84690d9a 0x27ac17f4b1b86da 0x56c1d88428963b 0x11bc4988b430c5a)) (q (w 0x182a594cb2313f6 0x2b4c4ce4b3385b2 0x1a44408877c966b 0x17ec3ab874102fa) (w 0x5842d7848f059a 0x7fc4b54811933a 0x2cde13e8ac6933b 0x112c3be8a0d0cad))) (q (q (w 0xca421b882907d2 0x3fc41b88251062 0xbfc52f85e4967b 0x1b0c4eb86910e4e) (w 0x151c37f86be8d87 0xdb419a84f50852 0x28b45294b3f87d2 0x28b62d784f51256)) (q (w 0x259a3a7c9eb0e9d 0x2aac58e49678ac2 0x1d3c41d8aaf057a 0xefc278474f84fa) (w 0x1d3e3a784789557 0x104c225841b0efa 0xca459e882b141a 0x20e458b88251062)))))) (q (q (q (q (q (w 0x2c5c21b89fc962f 0x2c5e41288310652 0x17e259ec565135d 0x15842c64b4593ca) (w 0x29e653c8606968f 0x112458b4b498b9e 0x2c5e41888250652 0x42c5a5c48f08d5)) (q (w 0x2b6e56d8b1696a3 0x17cc2d7848f0d81 0x42c59446c18f46 0x2d4e12585009653) (w 0xfa43498b290f45 0x7fc15b4b298f8e 0x10d25acc10316af 0x17dc39f4b5d806a))) (q (q (w 0x1df22fbc4810b5e 0x20a459bc441166e 0x13c22fbc5f707d2 0x3fc41b85f715b6) (w 0x2d4c30645f79072 0x12e451c4adb8c0e 0x3fc1918adb162e 0x17dc41d8b170972)) (q (w 0x18322fbc82b141a 0x2b3251cc4811656 0x16cc5794acd86da 0x2d4e23085949657) (w 0xca25afc3c916c9 0x2a825b0c4bf0982 0x11ba550cadb0832 0x5d417f4b638542)))) (q (q (q (w 0x179c11c85c096cb 0x264c57d84ea8b83 0x168a5b3c3c91262 0x17825b4c5cb07f2) (w 0x17342d245c18b82 0x5dc3be4b6b842e 0xe441c783b296db 0x10b405183f496df)) (q (w 0xe641c343f58852 0x198c369849e96e3 0x7fc1288746893f 0x1b4e13680c50b32) (w 0xedc1d9805706ed 0x2dce0788ae48e8f 0x14b42c683930e0d 0xe4c1c785468e0f))) (q (q (w 0x1b4e369842a8727 0x139a37bc6270ded 0x16bc528498b9316 0x2de60918a7a96ef) (w 0x2dee305859f056d 0x2c9a5bec3c912b5 0xada593c5d90bae 0x92c2ec4b7f824a)) (q (w 0x2e0e12082289703 0x95a5c2c2bb0572 0x86c2d24b8783fe 0x48415c45cd8b9a) (w 0x10225c5c1e31713 0x2cb45c6c47b016e 0x2e3e19184a506f6 0x20e42d785770e7d))))) (q (q (q (q (w 0x29225c8c83b106e 0x279441c88370b5e 0x20ec5c888351646 0x1ab417f4a499042) (w 0x20b441c81610586 0x161c2f146ad96ce 0x1a443568a9e9723 0x2d9c41680ff0c2a)) (q (w 0x15b62b688328d5b 0x2e4e2dd85b91679 0x27945cac5fd0bf6 0x12a43d182c71646) (w 0x208c41786ad0902 0x208441d88390fce 0x20b452480ff069a 0xf8421446ad96ce))) (q (q (w 0x15b419a84f315ba 0x20e441885771066 0x292407f831f1052 0x26c44e98b67105a) (w 0x1584532846c972f 0x2e5c41a85e906da 0x1ab441588211076 0x17a659186fb13f6)) (q (w 0x20d42b0897f15e5 0x208441c87e7172e 0x122c3398b2313ca 0x17a42468823105e) (w 0xd34356882b1076 0x2d9c4168a4901fe 0x20e434986c08bd3 0x20a41f48b67105a)))) (q (q (q (w 0x1ab619a84288d27 0x13c422d81791415 0x11ec09384088d83 0x17e4360839508ea) (w 0x12945c788350ac2 0x20e441d88370b5e 0x1f1a1cacb170646 0xe5441585f70d26)) (q (w 0x17a441d8b67105a 0xe5641b8b2313ca 0x17de24084a915d9 0x1df436983e10e9d) (w 0xa544e98451158e 0x27942fb85af1362 0x20a441d85af1646 0x204441c45f7906e))) (q (q (w 0x2462349cb67105a 0x7fc3498a9f0902 0x17dc41583e90b32 0x20b41ca831f09fe) (w 0xa542f4882916ce 0x2c8c4f289fb1362 0x20e441d88370b5e 0x20e413e8b34872b)) (q (w 0x18543488b67105a 0x20b4228877d02c2 0x3fc41d8a9f16ce 0x13fe5b3882d072a) (w 0x1df43d18a0b0e09 0x1854348883908a2 0x13fc254839501fe 0x13e227fcb67105a))))))) (q (q (q (q (q (q (w 0xdb430f873b0ca6 0x16ec4198577106a 0x9f42f3894b0a5a 0x1f9c41784510efa) (w 0x26c448d883b1072 0x2d9c41680ff0b1e 0xe5627f882b072a 0x13fe1e185650b19)) (q (w 0x2d9c4168b370729 0x159641c883b106e 0xe542b2843d01fd 0x2b6a1cacb67105a) (w 0x2c5c2b2c39d0646 0x1b1a2f4ca9f09e2 0x10f441445f787d2 0x129c3d1882b0bee))) (q (q (w 0x17a424089b7097a 0x20b41ca8831104a 0x2caa2f4c83716ce 0x28f44a585f78ce6) (w 0x20bc4af827d0a66 0x246c49c87e71046 0x1a4e220877d1362 0x2d9c416872b162d)) (q (w 0x20b458b838b0d26 0x17a441c883716ce 0x1b061c3847a8d27 0x2b44204800f016e) (w 0x16b415e8aae8d8f 0x33c56b8b148da7 0x58413e86c30f8e 0x1a4c228877d072a)))) (q (q (q (w 0x20e42f48b67105a 0x2ca441546c39052 0x2d9c41688290d86 0x10f42f48161106e) (w 0x1a4e5b3882d0d26 0xf9c1f780cb1281 0x42c235846d02b2 0x20bc0be87c70efa)) (q (w 0x1b343ab81610fce 0x1e8c41589310c5a 0x26dc25e84a7069a 0x20942f486930902) (w 0x2d9c41683951062 0x19840d645e9906e 0x10b4375827701a2 0xcd427d85e70a3e))) (q (q (w 0x15dc419856d0a5a 0x17a42c788390a86 0x26c448d8a7d13a6 0x34439a883481a3) (w 0x10f422888290efa 0x20ac25e87a30902 0x17a407f8a9f094e 0x3461ca8b67105a)) (q (w 0xbfa2b6c21f04c9 0x9f4330c94b14be 0x11443be86150d22 0x2d9c41680ff1072) (w 0x3440b083950bd2 0x2d9c41680d109da 0xe56313872281a3 0xca2276c26d05fd))))) (q (q (q (q (w 0x75a2f4c4b1095a 0x13a2349c6510cca 0x1c161e486c39286 0x264c1e4817309d1) (w 0x8fc115472b9262 0x10ba39ac26b04d2 0xca23a7c3ed01ae 0x792408c4430872)) (q (w 0x113419441e580ce 0xe6c486444d88aa 0x2e3423a49198832 0x20b41e486ec9287) (w 0xb0c17f46ed8f8e 0x25fe08f847892bf 0x282e2e882830be1 0x28f62b582d70c19))) (q (q (w 0x29262e882d30c15 0x15a430682af0ab9 0x8a252fc37b0e2a 0x299615a82b9016a) (w 0x17f2576c577037d 0x18943544b158b12 0xedc3a3807f0102 0x7523a7c3350e9e)) (q (w 0x1652594c61f0cb6 0x2aea595c9b1052a 0x564215810307c2 0x13c40b087c7019e) (w 0x129422489430bb6 0x2d0c31684530efa 0x20944188a8b1262 0x34421f88291056)))) (q (q (q (w 0x8741354b358dda 0x15ac16e860c966f 0xc7c1918b1696cf 0x74c1f78624971b) (w 0x28e434e882116c6 0x208c41784850906 0x151c2af854d0fce 0x2d8e10e867a9473)) (q (w 0x268627389a108d9 0x1df2356c3e90d59 0x20a41f484530cae 0x3443768657887e) (w 0x1ab259acb35106e 0x77415a4a239446 0x13b41334b97843e 0x2e6e20285aa9733))) (q (q (w 0x5625cec1f30c15 0xe6423a4b9f819a 0x12bc4d94ba18742 0xffc5d088109747) (w 0x2e9e10f82b6974b 0x2e8a5d4c3c9168d 0x189a5d1c811174a 0x1d40484ba58596)) (q (w 0x1e863d085a29757 0x1bb45d6c44f01fd 0x250a068c0d1166a 0x2b22376c9530826) (w 0x174351495395f6 0x254e4a9882c966b 0x250a3e2c07d0f89 0x21c33d4baf86f2)))))) (q (q (q (q (q (w 0x8d42e140878116 0x20625d8c5950b36 0x2d24194481981a2 0x2ece1918bae9693) (w 0x1f125dac0b1056d 0x17a423d47c58206 0x2ee6373860e976f 0x139a4aec0d112b9)) (q (w 0x16c42fb4925924a 0x20bc39f83cd0796 0x1a7a2fbc7e71046 0xc7c262469f862a) (w 0x2ef606f815c9777 0x24525dfc58b0bcd 0xe5c5414bc18462 0x2f0e2d687a0872f))) (q (q (w 0x2f161e583cd135d 0x11fa1cac3950b7d 0x1d0a5e3c405024e 0x9041124bc981be) (w 0x2f3611182ba9797 0x166a49dc93b0bcd 0x19cc3904bcf83fe 0x163426484ea97a3)) (q (w 0x152457c8b348993 0x2d3439d86fb0c56 0x208c41784f51646 0x2cd641a856101a2) (w 0x20ca5e9c3530a35 0x209c4ae8b350afa 0x121c24a849101a2 0x20ec41b882d12a6)))) (q (q (q (w 0x2f560e9854c966b 0x19ec54480c51601 0x11e4081811f0f8e 0x1e8c24083ff1406) (w 0x2cd406888270932 0x254c41d84871056 0x10144bf4bd7905a 0x33c5b6809892ff)) (q (w 0xf84194842b008a 0x20c44128479155a 0x56c02a8082808b 0x19ec3e380450206) (w 0xd941c083790a96 0xfd4195833b077a 0x279c04386390d6a 0x15841e687570d3a))) (q (q (w 0x12542488823105e 0x344413897f0b1e 0xbd424084990f46 0x24c45a1862d104a) (w 0x13ac1df8b230df6 0x257441a89390db2 0x254c243882b166a 0x20a440c88331076)) (q (w 0x102a022c82d17ae 0x9c28d433b8826 0x151c51c85850a3a 0x13d42fb8bb108c2) (w 0x24c436688330be6 0x29f459187190df6 0xf3433987211362 0x12142418823105e))))) (q (q (q (q (w 0x20d231cc953105a 0x1b6427586390af2 0x209c41680451272 0x20ac41b881901a2) (w 0x1b345ba846e8c73 0x1c9c2f0467b9262 0x159e2b384ea8e43 0x151a3d1cb430e3d)) (q (w 0x11d44bfc3650b12 0x28e627a848107c2 0x16542088bd11761 0xe4c2fb83cd1472) (w 0x1b6437d871909d6 0x20d427a89391646 0x20b4411882f0af2 0x18e402285f312a6))) (q (q (w 0x206441980d1104e 0xe7419445f7906e 0x181c1ce8a4e8c73 0x6b42904a398c16) (w 0x171439f8838949f 0x11941524b358b5a 0x7fc591867b134a 0x169415e882107c2)) (q (w 0x12043058ab30b46 0x20b44a980450bee 0x11233dc82505ea 0x15d2559c5f7166a) (w 0x2acc33d4b6d8646 0x34441385790afa 0x2efc275467b9056 0x24c44d889931236)))) (q (q (q (w 0x1f1649987c49567 0x40c15685c71041 0x7cc0ff85751372 0x181c30585a5057a) (w 0xbd459a80d1104e 0x19ec40c895d1267 0x120441280450bee 0xfa4215404592a6)) (q (w 0x20b457d80448bef 0x19ee1f48428808b 0xada40cc5af0e7d 0x206441c482d92ee) (w 0x16d406486949033 0x165421580250662 0x20a43be83e90cf6 0x208c417843f08a6))) (q (q (w 0xa541b9836b0fce 0x24c44d8873b1686 0x20cc022883709ea 0x209c2bc88350afa) (w 0x1145d6883b01a2 0x2d4c39d40259056 0x20ac27a85af16ee 0x2c8c4f289b1052a)) (q (w 0x15f441980251072 0x3444138579106a 0x2f0c39f40c99076 0x15f417a8b8d087a) (w 0x3444138579104a 0x20dc07f80251072 0x250a012c0450192 0x326545843f094a)))))))) (q (q (q (q (q (q (q (w 0x2e3441888251032 0x1cec1b28025008a 0x15f4419883709ea 0x209c41d8579106a) (w 0x14b4388402581a2 0x114441c877d06d7 0x209c2be8833089e 0x11401280ff01a2)) (q (w 0x195e32b8044804b 0x1a0c0ad807d0779 0x182c3e381610732 0x2c5c4db84f114d6) (w 0x3444138b8d07a6 0x11401288251062 0x992341c6150c9a 0x9dc2cd881f03fe))) (q (q (w 0x1144414877d07d2 0x6a41368683087a 0x1bc428e85e70656 0x246c27a852d0b5a) (w 0x20cc39f8a7d052a 0x15e42be89b1106a 0x34441386571072 0x195e4158837008a)) (q (w 0x15f417a8b350f41 0x209c412843d0af2 0x3fc0128b8d01a2 0x2aba17ac0450cae) (w 0x15d40d081f30a02 0x195e2538a8b15b6 0x11d421887c50779 0x195c1bc89b91286)))) (q (q (q (w 0x129c2bc84f102c2 0x2e341e9802505ea 0x209c02288251062 0x15f4499465781a2) (w 0xbd425385790cae 0x3444138045004a 0xf3c5454025904a 0x34620d85a0808b)) (q (w 0x13cc28e42f58be2 0x43423545a18352 0xdc059818a8caf 0x215c16c87a48d07) (w 0xae2378c4870912 0xf24421471183be 0x1cfe0b687c88e77 0x21522acc4990ab1))) (q (q (w 0x14cc59e47c584fa 0x43c08986248f8f 0x9ec16582fe8fcf 0xbfc11c85fa9033) (w 0x45431148318596 0x12dc19449338222 0x90415d49538976 0x443f6495d8572)) (q (w 0xae2535c84d002a 0x12244dd4afb824a 0x29ae0058a6a966b 0x2d4e20d84130b45) (w 0x182a5bac413080d 0x2a448a4b8d8482 0x2ec61bf86ec975b 0x2efe23d80b708e9))))) (q (q (q (q (w 0x170256cc41315b1 0x213453545c197a2 0x2f0e1eb84f094d7 0x51a5e8c223056d) (w 0x24c25ebc2d9023a 0x251c28f4bd985d2 0xd8c01449478bce 0x2e6a014c09b039a)) (q (w 0x73642087ed12ee 0xd8e10d85c90b49 0xad22e4c93f14a5 0x56a49fc2b9016a) (w 0x299a5edc10b09b6 0xef252eca5d0b02 0x11e2533c3450116 0x8242cb4bdd93c2))) (q (q (w 0x2f86122822897bf 0xb8a5f1ca5311b9 0x2c40c74be58482 0x168c122822497cf) (w 0xd5c1a44be98b56 0x10045f5c4350693 0x2fbe1ff85aa97db 0xffc2d182450b55)) (q (w 0x2fc411285aa97e3 0x7440fe4bf387fe 0x2fde0ef8b8497eb 0x9a25fcc1df03f9) (w 0x5d43c54bfb8376 0x2ffe2098a8897fb 0x6740e1822b04cd 0x236a600c735143e)))) (q (q (q (w 0xe842624c039256 0x1652602c60b0c12 0x28944764c0789ea 0xc0c34f833c9813) (w 0x1a7e38c8598867b 0x2382605c20904a9 0x141c51d4c0d8afa 0xd41a44a3b8612)) (q (w 0xcc39a4035886a 0x16bc2f143499802 0x28d651a85f8981f 0xa8a608c4150811) (w 0xb161758201058a 0x165a175c56f0c19 0x171457a4c1389ea 0x305e5008024982b))) (q (q (w 0x306652e843f1385 0x305a60dc3c90ec1 0xf242644c1d941a 0x307e2bd8c1c8993) (w 0x37c2154c218af2 0x309616687b29847 0x15ec613c9230049 0x1f4408487ac9853)) (q (w 0x12642734c2b90ba 0x30be1e483b4985b 0x29c61618a710c29 0x30c60ea86230ccd) (w 0x23a4008800b0d41 0x7f42bf81c09867 0x30d62c08ad08383 0x102a32cc2e90cb1)))))) (q (q (q (q (q (w 0x1a5a238c471082a 0x543ed800b0022 0xdb45494c378fb6 0x290c2f14a938c26) (w 0x1f8450b8a3f1487 0x30e63f181ff043e 0x1f8251aca350bc5 0x28d42d68a3f0b4a)) (q (w 0x158461c82b5057a 0x1f8c29687df0fca 0x1a5c0448754946b 0x9740fe80631877) (w 0x30f615a893f0572 0x1b143ee8a3505ae 0x30dc0ec857b0afe 0xb9413687cb0f9e))) (q (q (w 0xa141448281141a 0x3a41354c3f8cb2 0x1ccc2eb4c418372 0xba461f45d78b4a) (w 0x249649285e4987f 0x29d2621c2470569 0xb5c5324a759236 0x19d633a8500988b)) (q (w 0x182c30483a10ae9 0x15d2624c981188f 0x107c3068c4b83de 0x181a20fcc490646) (w 0x8fc6214b9d973a 0x31360e181fc9887 0x1f022eac6750ba9 0x169233ac4870912)))) (q (q (q (w 0x15fc5f54c4f8d8a 0x189c37584f898a3 0x31561b683b298a7 0xe1a62bc40317d5) (w 0x9aa62cc47f1576 0xfec1944c5b8372 0x1ec424c88ce87f7 0x29dc45446758cea)) (q (w 0x1b2414a859898bb 0x317e2e286088d93 0x213a630c3351085 0xe7c03d4c6389ea) (w 0x25ea03dc0910132 0xad21b3c36f06ce 0x16b457b4c6585a6 0x319e173884695ef))) (q (q (w 0x132e18e831f0995 0x1f7a33ac6751455 0x21434b4a2b8ac2 0x2240fe4c698112) (w 0xca2636c1b318d7 0x2d3a1edc3d907b6 0x3445a7c5f106be 0x10a44ed83b298df)) (q (w 0x2bee16c8afa93b7 0xed2638c4351385 0x13641b689310d62 0x31d6034812a98e7) (w 0x138c52e82e716b5 0x31e61b687d498ef 0x11b263dca170fb9 0x49423c4c7d86da))))) (q (q (q (q (w 0x154e2b0855298ff 0x17bc0e5835f0a81 0x150624387d48397 0x2d322f7c66b0c3d) (w 0x8aa335c4f5129e 0x253e122859f0172 0x263a640c36d11fd 0x1c2c2c649f193e2)) (q (w 0x321607786969907 0x15ec3e88a930fbd 0x2c41154c878b02 0x1842644c26904ca) (w 0x322e19184b50aea 0x2e7a03cc3a500f1 0x86415b4b9f82c6 0xae40ef8be6991b))) (q (q (w 0xb9c4224c8f856e 0x25ce4b987549923 0x29fa4c2c4a91309 0xc8c22c4c93887a) (w 0xc442814c95863a 0x1b1618886c48a07 0x2b62341c30f0d05 0x2dc2384ad98866)) (q (w 0x21e046808688e3 0x1aba1cbc30d072d 0x5440a46af89b6 0x308e26f8c22902b) (w 0x316a2fbc4d70bed 0x13645704c5b81e2 0x1cb626c872c95c3 0x2a9a5a8c4db16a1)))) (q (q (q (w 0x136c4b84aa789b2 0x1ab626c86ac92e3 0x2f625dec4df1779 0x134c2644bd989aa) (w 0x28ee0c48a3a8993 0x2b4264bc00d1241 0x287456e4c99938e 0x288e26c8a2295bb)) (q (w 0x2d3a618c1851861 0x15ec61a4b4f944a 0x2cf62858b3c986b 0x2e4a3e3c5090f8d) (w 0xb945384b938a16 0x276e26e89da94e3 0x1b1a517c4df145d 0x112406446c7938e))) (q (q (w 0x2c6e26e8b1a8193 0x1d3a392c4e10e49 0x69c40a474f89c2 0xbb61768970902b) (w 0x2ef233dc4d70cf5 0x134c617497185de 0x30be2c08c50977b 0x297a59cc4d31671)) (q (w 0x3c5fb4a5f895e 0x2d7e2698b5e97ef 0x2cfa566c4d91599 0x18dc0414b3f89ba) (w 0x17642d246378c3a 0xc45ae4c518e66 0x326e0dc873496bb 0x327600380090255))))))) (q (q (q (q (q (q (w 0x11e259ac3e91669 0x13d428e4c9f8902 0x328e01381ac9943 0x2faa652c6eb09f5) (w 0xcd447c4ca787c2 0x6ec5a74ca9915a 0x2c1a656c2691957 0x2aaa583c613066a)) (q (w 0x14b44824aab8902 0x19740d64caf91f2 0x14d637b85349963 0x1692210c4210185) (w 0x12244d046f78a4a 0x32ce29687e29343 0x32d647a852d1201 0x32de479852d11f9))) (q (q (w 0x2c00880150dad 0x16bc45f4cb991da 0xdb42a64cbb9176 0x268630989a0997b) (w 0x4b265fc0850ea9 0x26a42fd4cc1815e 0x3b413349a996a2 0x331610f85d69987)) (q (w 0x15b462881b70dc5 0xfa42ca4cc7843e 0x332e253860c9993 0x23c2666c4bb150d) (w 0x333e47688e90b5e 0x1b5c4d585af1865 0x333c0058011002a 0x7f412e82b499a3)))) (q (q (q (w 0x64266ac06319a7 0x143c0058011002a 0x3366109881499af 0x4466dc0150315) (w 0x64c3424cdd834e 0x337e2d788548d0b 0x24fc15c80690259 0x338e29685e299c3)) (q (w 0x33962b0857b10a1 0x1892673c3ff0b45 0x1892082c107020a 0x49423d40cb8196) (w 0x33a61668a30820f 0x33ae34b81b91419 0x258651489610d2d 0xaec15c82d519b1))) (q (q (w 0x2bb6576855c99db 0x87c2b6803704cd 0x6d466c826699df 0x3dc14b4cf1806e) (w 0x334c66a8c3a99e7 0x336414182649877 0x1a5a66ac7db186e 0x31a43aa4cf58112)) (q (w 0x33de17287cb043a 0xc405780630d2d 0x33ee13582bb19f3 0x33de0ec81fd19ee) (w 0x33ee1728cfb0f95 0x33de1728cf70f95 0x1bf467ec91b0bc1 0x158450b852d0a92))))) (q (q (q (q (w 0xa1c66a4cff8fbe 0x147266ac2e50f96 0x17543044d018a5a 0x1b9c238860a8bab) (w 0x27cc1ab8a829a07 0x28fc67f4a83886a 0x33542eb87e30fc2 0x7440ec81f919b2)) (q (w 0x17cc17287cb0fb6 0x15fc3ee86c50af6 0x33ec0fe4cd5941a 0x4a45a587d499f7) (w 0x267c67d81b90d2e 0x2dc2fc879d0e6e 0xaf416a810307c2 0x87c4b18a9b1582))) (q (q (w 0x1b1417287cb0c26 0x2d2e2bd87df0ac2 0x28341728c3d0f95 0x283412e8cf6987b) (w 0x2a4e2478a9299ef 0x1f5409481270d2d 0x33ec08181b91526 0xb543ce8cf70576)) (q (w 0x310c61b8c3d057a 0x16043ef87d119aa 0x283417287cb0af6 0x30f616b8c369527) (w 0x30ec15c4c43848e 0x1f6c10e8cd903b2 0x2a4c3f28c43141a 0x312261dc2e50f96)))) (q (q (q (w 0x7640f08c370492 0x1f946218c3b056a 0xb943e58a0d1526 0x2c1e58387d29527) (w 0x2bc062869718b6 0xb943e582b704d6 0xa1c3f181c304da 0x16043e8857f0fba)) (q (w 0x290a61dca93141a 0x1f8450b8c490b5a 0x30ec0ff821f1872 0x9b417287cb03be) (w 0x15fc3ee852d0af6 0x2a4c50682870fc6 0x290c1d08a689873 0x1f8450b81ff0aea))) (q (q (w 0x28d44b182b50baa 0x9b417287cb1872 0x1b142bd819b033a 0x1f8c2bf87dd0a5a) (w 0x30e65498a0d050e 0x11ec205803508b5 0x181418e83230732 0xcd459d46058aea)) (q (w 0x264c59c87d69677 0x166c205871f094e 0x1f4c01a83e1082a 0x181430384811676) (w 0x285c0b78a430b5a 0x97c156879d0fc2 0xb640ff821f043a 0x1f2c51a8cfb03fa)))))) (q (q (q (q (q (w 0x30fc3bb826d05ca 0x1b142bd81c30336 0x1f7429685810fa2 0x283414387e30afe) (w 0x321201acc391526 0x9ac0628b0718b6 0x30e401a81df0556 0x15fc2c087dd0fa2)) (q (w 0x70c1438a0d0fc6 0x9b417287cb1526 0x17545b68500806b 0xd432c45d5988e) (w 0x11ce2398ce0806b 0x181600680130d2d 0x165a51ac57f1419 0x1f4438d857d18f6))) (q (q (w 0x2684273836d0db2 0x18242d68aed0fbe 0x11cc3ea83a102e6 0x2d844f083290f3a) (w 0x7fc3f086130fb6 0x24fc3028103056a 0x1f2c15c89630902 0x268632c841905ca)) (q (w 0x2bb436c8a170e2d 0x4bc0b9847309ce 0x258c3f082b90c26 0x1f2c15a81ff0cb2) (w 0x26ea38bc48105ca 0x12cc3ea83e902ea 0x16b42ff87170f3a 0x11542f887d30eee)))) (q (q (q (w 0x1f8401a835f0886 0xae4081865912c6 0x268424082e50f96 0x26da38bca350fba) (w 0x1f6c38b87d7089e 0xb943e5893f0c0a 0x181461a8a0c8e2f 0x1f5417287cb127e)) (q (w 0x110c3e985dd166a 0x258c3f0893f063a 0x182c15c81030cb2 0x1f2c3ce81730e2e) (w 0x124c35145dd85ca 0x139c02e83c90912 0x2be42a3854909d6 0x1c7c31586ff1326))) (q (q (w 0x1f7c50b85970e3a 0x1774194838b0ad2 0x1f643e687db02e6 0xad40ff87e10c26) (w 0x173c2d6893f0c0a 0x1c5c306855f0c16 0x1f2c32c89630fba 0xef22eec79d05ca)) (q (w 0x1c03187d10696 0x1f7c3ea812d167e 0x15a41ce87d30192 0x2a2c21f844f0732) (w 0xae43ed85dd0fae 0x181432c89630fc2 0x1c5c306855f127e 0xd2e3ee82e50f96))))) (q (w 0xfa43e88335085d 0x1c7c3e983bd1686 0x31401880f10072 0x33c450b82690b2e) (w 0xe642b78569073a 0xb943e586130fb6 0x113e3f08659006a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(18,11677712446),(20,8597119575042276073612),(22,109962371203209),(26,12415655966),(34,9187505493131482751170),(60,1067447679351627914),(61,51989713904173907562283144),(67,113809252556943),(100,75264561522086766345535682),(101,1012654900665982928595003260938),(104,138554908754100),(127,133605763907758),(130,123615100178952994481725446),(131,990912328102273181),(168,1094492920239800467),(197,873790146729820294),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(201,220458792681506),(202,873791246241448070),(203,873793445264703622),(204,873797843311214726),(211,107214464712872),(214,161631833481222),(215,161635054706694),(223,16242229475),(224,6715403066234830438534),(229,1908921),(230,601707171482019217629267410998),(234,163831125205002),(235,163834346430474),(242,837765199746654363),(243,1053937981860438154),(244,1053944578930204810),(259,247607957310063223078268256262),(262,11289668611578937106450),(263,11289920813158069854226),(264,11289920815357093109778),(274,837769598330101906),(275,1089973376620331187),(276,1089971177462849682),(277,1089973376486105234),(278,1089973376620322962),(286,126034796609696959604080660),(312,10588710354475488264218),(319,9150125523854927757336),(329,136351858475160),(330,3449203),(336,7505387856700126030729720984199195),(354,11585118260682304167978),(373,1139531665762648237),(374,10551947470165694996494),(378,9298280542513306992820),(394,14499591248083033849922),(413,133055538421906),(414,247614002861602096447494873094),(415,68917073721256414755258518),(420,599232499111764944048062873743),(421,626472923997022473870379573278),(426,15532626928410053623816),(429,8597209675625951494338),(433,1121529913046163637),(435,2028466291749516073564784185065478),(437,544992186069401625),(442,12175256455500821782538),(443,12175328519691929477130),(450,981897982156300426),(451,1053955576194228362),(452,1053962173263995018),(457,1630361895557636173),(458,36272091640017462015459362),(459,125359158288584),(488,8412670175645416308881),(489,8412728724089973891266),(490,1094475876802961555),(493,8412728724089973784721),(504,12470404365078758055954),(505,12470512451469814947858),(506,846853145309238580850876645446),(509,68916704768357243050016915),(515,981902380739747986),(516,1089988771796639890),(517,1089990970819895442),(527,1139539362880913579),(528,1103480874954039442),(550,1121521665232617625),(551,344405969278300891017169859812358994935838),(568,133055739748507),(569,66800641758581733673107611),(591,2515266406971510306941989988876316),(611,1135030266232520860),(612,486445940870864928),(613,1135028616763613340),(616,3579060207452397240342),(630,1441253589745369120),(631,11326598117525976858630),(635,194620672491619),(636,194621209362531),(637,194621209395299),(639,1657393389329047629),(640,1117027414004367540),(641,16242262243),(666,36271648864116496652468258),(670,136355080093896),(671,128108541313192),(672,981853444753825822),(679,950360688727310483),(680,1121529913046130869),(681,4612167960768430080062),(684,37782510954679914954227741),(690,9335169527060293624013),(691,36574286156395327020204064),(694,1094477526137757862),(696,138554371817676),(697,138554371817644),(698,130307833036972),(720,1612413472376422503),(735,13724918087124272185396),(736,62476231120297846563905718228315865154),(737,13724936103172250435636),(739,3468267142023601340442),(740,109416789780675346681192522),(742,1139544311555645621),(746,76473708765685620539818156),(747,9298276039463032791218),(748,1135043461982617780),(749,125358554357963),(756,8412710713539151020189),(759,168781746176034),(763,1540294300586926102),(770,13087424542),(778,28991799358),(779,14351864145614343323654),(780,4612208495364770857040),(781,14499438098204019736582),(782,14647012050793696149510),(783,213311967100962),(784,34458075469069042502090770),(785,14942159955973048975366),(786,15089733908562725388294),(787,224856839192610),(788,15532437764030356406310),(789,3481969),(790,3514655),(791,3547451),(792,309517352055422027111600873532),(794,3186959),(795,23576488605835282509545478),(796,8744783628215627874498),(800,3318043),(801,3514653),(802,3383583),(805,1117015865104793657),(806,3547423),(807,216060746170402),(808,218259769425954),(809,3187043),(810,3186983),(811,104575551798932480008347677),(812,1491007),(813,3186987),(815,3285287),(816,792358097817846380899061923872),(817,14647165200672710262850),(820,3350827),(821,34760565381074805980643366),(824,3318091),(825,14942313105852063088706),(826,1135030266030686301),(827,86441553801710807428620317),(828,3547447),(829,1540294300586926150),(830,3383611),(831,14631157855),(833,116009685147786),(834,174279304314914),(835,80273610948675),(840,3547457),(841,3911160132179350274058),(842,2028448957264014187361744988487686),(843,80273610948638),(844,3468267142023601274906),(845,1035908187906162790),(846,15052993570294320398402),(847,1878064824006098994),(848,1089951383434608754),(851,702641815480746012),(853,93694961032856553415655455),(854,12618090917005437362255),(855,12765561280205473407007),(856,3514703),(858,3187027),(861,136355885498548),(862,614085967264501865862003212471),(864,70730278001249820706291850),(865,3579091739247529934880),(866,1859759),(867,599233709292125307270466224332),(868,1562812850090164274),(870,3514715),(873,1139534415480660029),(875,1116972981198831736),(879,10551929453568162258970),(880,133605831188693),(881,15705358563),(883,136355885244595),(886,73148683047312037466726602),(888,57128644878783260614418486),(889,101167352135815),(891,1099011915244781735),(892,3383659),(893,3416427),(895,3481963),(898,3579091739247462826016),(899,500916249595990120877827675837286534676546),(900,136355885326525),(902,47833453879327),(903,4464634542775094534224),(904,846779546028163211),(905,23287545918),(906,1139539913039519898),(907,76473745564572885807783966),(908,3416435),(909,3383667),(912,226507516444776),(914,225331384312137681361747558431),(917,3579091739247462826013),(918,100949254004974105169363023),(920,986403780672577675),(921,133605831123122),(922,8929061901822569136274),(924,1103484725191131290),(925,927841585306673206),(927,100062068129825),(929,10551947470165694996502),(930,100616656593031),(931,6775141880085588885621298107613254),(932,76473561155699288189870284),(933,12765709902292852490266),(934,100615380738099),(935,31243321878943707634555287773012210295862385197087),(957,684627416971264024),(976,9003105606939157643476),(977,3039575),(994,1116992766971658265),(995,309521583849251543470790049826),(1011,123615100291544634567647238),(1012,1396182408629731366),(1014,819735405792378934),(1016,837749804301860922),(1018,1693419988130267197),(1019,37783396497499936804028478),(1021,927821796849270862),(1023,963869287847886934),(1025,981864992377716826),(1027,1008886590141939808),(1030,1418702609883955260),(1032,1121521665970897090),(1034,1026919683100868776),(1036,11806479223652149010464),(1038,1135006073687965820),(1046,73449401725068866288173190),(1048,114859759342597480827494432),(1078,1089973374874959933),(1090,1135011022027186332),(1155,1504255607157899334),(1156,196819561537603),(1157,196819561537571),(1158,1026937277300441282),(1159,3383655),(1160,2629919),(1161,1117019166458323040),(1162,4206308038458818846738),(1163,86447346669393527331102742),(1164,125359158337730),(1165,3449209),(1166,4464634517483373920288),(1167,8264979067335235330075),(1168,1026938926232256665),(1169,12215238719),(1170,36574286124868480226754592),(1171,36573806509522562973106208),(1172,193520556703775),(1173,206716307144807),(1174,8486484160886587252763),(1175,2892063),(1176,28723363902),(1177,122407096840658888262115334),(1178,3468267126628559273998),(1179,27716730939),(1180,27716730942),(1181,544992735825215544),(1182,231455318769720),(1183,103366643761299),(1184,2028466290842674116885172300431366),(1185,8929215044004330766538),(1186,436900846270660640),(1187,4464580496828504932390),(1188,544999333499256902),(1189,544999332894982200),(1190,3481959),(1191,134704335896755),(1192,544999333499224126),(1193,8412728729037172129949),(1194,4464634540575399854136),(1195,100617260548153),(1196,1094495670428688586),(1197,3579028681705518579744),(1198,102816485294234),(1199,11806479191216354689056),(1200,56524071293057988377526302),(1201,1094478076094898346),(1202,126450683093025),(1203,4612208494814343708732),(1204,3468267139824309649430),(1205,101167352135703),(1206,108205613165563492789141574),(1207,12483739711),(1208,10551929453568162258958),(1209,15033565217),(1210,12483674175),(1211,8965991420966902775942),(1212,563003285842673696),(1213,2028466291749516060052333485178886),(1214,29319402883947322178486294),(1215,1630414672719790161),(1216,139104596893867),(1217,11843088951487737774106),(1218,68917073739262014017216666),(1219,2028478672963555933725056765018140),(1220,1139547611231568050),(1221,1715924790651093024),(1222,1139513522008596634),(1223,963850593868234838),(1224,55314591967526261657600136),(1225,3514721),(1226,3481935),(1227,3449143),(1228,10588867999156358742048),(1229,14631485535),(1230,101167351095319),(1231,3383643),(1233,2842939),(1234,3416379),(1235,8264992611671437213754),(1236,309520072064724675183499272221),(1237,1134987379708313724),(1238,3468402267056396288026),(1239,30226244885683271100694562),(1240,28186492990),(1241,1139547611231781084),(1242,76472970819346635487969433),(1243,9335079445721964413122),(1244,1139531116141191322),(1246,139103590367388),(1247,69519986937908557633470598),(1248,138552827412575),(1249,14362984543),(1250,107214867234971),(1251,14765744323),(1252,3383607),(1253,11843088949288446083094),(1254,11585361456711785209882),(1255,16980418780),(1256,76472860111863345319526560),(1257,3449175),(1258,2810143),(1259,3383639),(1260,1950092727538876448),(1261,3210102807980673679430),(1262,1117010367546572857),(1263,1040432131183337622),(1264,9335079443522806939842),(1265,544992186069401656),(1266,3416445),(1267,14315123807345938333762),(1268,16980418748),(1269,21542715454),(1270,133606032556210),(1271,16309330098),(1272,6752183951195412414550),(1273,14430003350),(1274,1139547611231699122),(1275,3383631),(1276,2892111),(1277,3416411),(1278,14362722399),(1279,15369683039),(1280,13825851487),(1281,990912328639307915),(1282,8929260079443331440723),(1283,138548934582331),(1284,1035930179346415677),(1285,1139547610493149365),(1286,1425471),(1287,1612355193964904486),(1288,136353267253343),(1289,136353804124255),(1290,1053905541636317214),(1291,1089999759597133854),(1292,8634085096041432768608),(1293,8265123215508995563547),(1294,16309330130),(1295,1035923583082487942),(1296,1035930179346415643),(1297,4243215057748434214974),(1298,16711983288),(1299,136354811609302),(1300,842274297670213779),(1301,128651249950750),(1302,4612231017211399823434),(1303,67962582269071984779177599206112215050),(1304,1711436585058926652),(1305,102816753819802),(1306,1892415),(1307,28714165183877209697525786),(1308,1139544861848600785),(1309,445884951620042758),(1310,1139539913106481325),(1311,1135043453391888414),(1312,3088755),(1313,36574286205938771480215602),(1314,1117021357562339383),(1315,13651153631026661179442),(1316,1139547609687875765),(1317,1562817797355700284),(1318,136349642858551),(1319,108209708004949294739537926),(1320,1711436585663029340),(1321,1630371791766306890),(1322,14020088512500852293692),(1323,1117005962520502327),(1324,3121467),(1325,206716307038264),(1326,1835103),(1327,9335110971468977643707),(1328,136352528539703),(1329,76472970792326687528386754),(1330,8929070911221921120426),(1331,7933036814230610911367),(1332,139102986403957),(1333,819754099772031030),(1334,94904919870141509616984090),(1335,11806195462790361382941),(1336,563001634427650090),(1337,14698438810),(1338,231463640309816),(1339,9298086821201158496334),(1340,1139544861848600780),(1341,1094495120404332698),(1342,3449191),(1343,8412728729038447247554),(1344,118211594215559),(1345,8412710711340798935190),(1346,1103507266723184834),(1347,1026944424528675010),(1348,968389382498336903),(1349,1121521666641985730),(1350,1116994424494465176),(1351,851282596168302748),(1352,1914089222441615402),(1354,37782916783065480691146781),(1355,1094477526070509718),(1356,119861130412127),(1357,1094477526070542490),(1358,2535600817310735779875735797661730),(1359,123709823721632),(1360,1139547061408858332),(1361,16617114724944771795730637837180223498),(1362,8043744272225300602907),(1363,104576695564619044209549341),(1364,28413151371725998391779357),(1365,123705796304977),(1366,1094498968963555482),(1367,1139544861244612796),(1368,118211594494102),(1369,4464548966682774143008),(1370,995408227322675336),(1371,62870046267194771252543623),(1372,1292586425678266400),(1373,120410617782426),(1374,851278746333962378),(1375,86441406115155582617075737),(1376,1094498968359362743),(1377,828762948898046099),(1378,2842911),(1379,4612231017210527072312),(1380,436900847075967008),(1381,123709354016928),(1382,3948017612972844769342),(1383,264947581558443103177536692253),(1384,70730278001252019864174786),(1385,11806479191216153165853),(1386,9039755842971868004384),(1387,103371275130783227919425558),(1388,14631461015),(1389,9335169527061367455956),(1390,9298276039463033012434),(1391,1026944423790395545),(1392,104576031414278396255133725),(1393,134702725243050),(1394,1040449725516660871),(1395,86441664356061815668711446),(1396,123708816728209),(1397,123708816867485),(1398,1090000867967975594),(1399,16617195862012035748447704936427544591),(1400,12322888965331752706122),(1401,222108060123170),(1402,1099011914909311159),(1403,133602609111123),(1404,1657384043413250121),(1405,1139531114798727325),(1406,133604756594739),(1407,134156726722611),(1408,3468267126628559306774),(1409,289708195769706060924267692066),(1410,990912328639324365),(1412,1612355193965133894),(1413,1396146674501828630),(1414,1657384043480358991),(1415,8966176068551893532811),(1416,12986944728737727979552),(1417,436900846203551776),(1418,1711436584052203580),(1419,123708749971630),(1420,1896081970489475142),(1421,2170475350252355925755882562535503),(1422,423372453860278304),(1423,28413114347620815381717014),(1424,1873550777609060384),(1425,27918057534),(1426,4612122919272450359325),(1427,623996742240588306150480822446),(1428,3689610052110486093834),(1429,4280162592940142247998),(1430,1058469622188753101),(1431,25569247294),(1432,4612208495364099768382),(1433,1139544860908806301),(1435,842273746773524627),(1436,1585320401323024416),(1437,4464575990481239531576),(1438,37782953631507185939152930),(1440,3468267141473241481242),(1441,3514711),(1442,1878069771875745852),(1443,1657393389530579024),(1444,626472924144776597936163848386),(1445,4929078672638622309469988955086878),(1446,28454928446),(1447,1121530463070388391),(1448,12765709898993713274909),(1449,16309305557),(1450,202324166148200),(1451,103366643630131),(1452,103366642786331),(1453,436900847075967001),(1454,118211594018951),(1455,53332488609854),(1456,9335079443521531822237),(1457,6899906540717149864070),(1458,11806353090426855424025),(1459,1139539913106366621),(1460,1139544311555875029),(1461,1139544311555612853),(1463,12322848430735546228806),(1464,1067481768373346442),(1465,1040449725516931207),(1466,119861130453138),(1467,14020088512500852416604),(1468,8966104026352293486731),(1469,76473524199153047258488986),(1470,436892599530864672),(1471,986391685037965469),(1472,1135043461982617789),(1473,1089975025887764626),(1474,8929066404872709161106),(1475,11437787504121840328726),(1476,846779545692643467),(1477,1058449279075721355),(1478,1139544860908757171),(1479,8929282601297611768013),(1480,1693419988130308152),(1481,37783396502004084039499810),(1482,7707625170971151912696707281289250),(1483,8966176069101918019757),(1484,96720817879224512877658144),(1485,1094498968963268755),(1486,139104597278893),(1487,708130114515642441191771029529),(1488,130306826453197),(1489,76473745663674071132070082),(1490,1842040973782655010),(1491,1094478076094898330),(1492,13577366647034503503951),(1493,6383294111765278867592),(1494,4206308054401871675443),(1495,73148129640483477639520461),(1496,8929282598548832698575),(1497,8929215044004330725581),(1498,846779544618852499),(1499,68916852301775236653883546),(1500,76473708738656327737770163),(1501,8265136760399987286172),(1502,1504255607157899278),(1503,120960977551507),(1504,4206308040108220506130),(1505,1013430876330262673),(1506,30226724537062932370325538),(1507,1094495119531794579),(1508,86441553801713007995387935),(1509,851282596369686674),(1510,1094477525197996179),(1511,1666430276136091730),(1512,1094478076094660755),(1513,13208332681419164295238),(1514,13355924648406880313355),(1515,76472675500278829288685715),(1516,28723388447),(1517,86441553689108172293513230),(1518,76472970792326687394119834),(1519,13651113095330338922551),(1520,1103514961828012178),(1521,109417084843002236905455690),(1522,1135011021960085660),(1523,873796744135131270),(1524,8966135548799832473746),(1525,8486470663288824971398),(1526,69521315270132641979064454),(1527,1094498968963571890),(1528,1094498968963571893),(1529,73450582456316567458594962),(1530,96218408665131),(1531,8929066404873044705419),(1532,842269348726947979),(1533,1040432681274695830),(1534,981868288160776225),(1535,968391031765778567),(1536,599232499111764944048062873734),(1537,13873068559290258481248),(1538,76473561110659443088392348),(1539,13651113095330943262802),(1540,15369437304),(1541,93695994050526330485137446),(1542,15369625702),(1543,13872514559911175979064),(1544,1089992620221554834),(1545,13651113095330943262770),(1546,9335174031210079281335),(1547,13825851454),(1548,16711794783),(1549,113259362132049),(1550,1687726),(1551,1925326),(1552,235),(1553,1540278906819895327),(1554,1008892086827352125),(1555,12215238750),(1556,15772074078),(1557,927843788289327131),(1558,12987070831177568092189),(1559,968389380350853254),(1560,2435231450148756340742),(1561,8929034874177625145458),(1563,98967590600734),(1566,9334903784443024310302),(1568,824256600088977543),(1570,76473487157030168680571050),(1571,1139544861848338604),(1572,1139544861848338603),(1573,130307833036971),(1574,833262149740863630),(1575,1099011912761753775),(1576,9298276039463032750258),(1577,4206317070949995151394),(1578,100949253964441708053258310),(1579,73450730012249808406995078),(1580,8634062630277010899082),(1581,968374537145409671),(1582,9298248997517256466510),(1583,1139547611231781052),(1584,7600878270131204579382),(1585,8486321992267675230262),(1586,1139513522210095274),(1587,119858981978175),(1588,788210208870621214),(1589,788223404419457159),(1590,788223404620783751),(1591,623997044361362754161677336743),(1592,945869184734249055),(1593,3948013103325701980174),(1594,914332989407846546),(1595,53332488413209),(1596,981843547941068830),(1598,104576031423286146071388186),(1599,990912328639144093),(1600,9298212923638247186507),(1601,226506643931216),(1603,433316796076356825143694311450),(1604,8929061902373466046630),(1605,76473561155699287719903404),(1606,846779546430816403),(1607,58639839069350577686372486),(1608,117659958689855),(1609,8412728729038447370434),(1610,123159665287320),(1611,1026938926231920775),(1612,8634067138824709456076),(1613,73146875099735434166681735),(1614,102265051635847),(1615,120410617364573),(1616,13208386729564038815782),(1617,161632974454823),(1618,224308023345251),(1619,8486470661086043488339),(1620,9298194954321929101383),(1621,9187577528183787217063),(1622,9187577528183787217046),(1623,1135043460975263849),(1624,215507903242246),(1625,136346489118750),(1626,1117025763930816617),(1627,1117021365884239977),(1628,1116991675178483832),(1629,9298249001915302977622),(1630,13355924648408021327914),(1631,96216865136670),(1632,981870491076845706),(1633,968375087236792473),(1634,76171477315281164759933111),(1635,5111781311830583955540573393682601),(1636,13651113095330339184727),(1637,1139540463198101692),(1638,8412728729038178762909),(1639,1135043461781430389),(1640,76171477310752275358351477),(1641,56826413437437686706421902),(1643,124806650757288),(1644,8412557571359201657000),(1645,564559297457987292910505246854),(1646,8412526040113757872262),(1647,9150404784419448447030),(1649,1693419988130259000),(1650,819751347838361654),(1651,1099011914909573335),(1652,1711436585058926621),(1653,6752260512389077131294),(1654,68915671624569631903293594),(1655,1094477526137757831),(1656,68915671629080378624761991),(1657,1116994424494424089),(1658,6457018031068129869854),(1660,85222285762590),(1662,231455318769768),(1664,1612355193965133862),(1665,76473708765672976156090523)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577741,get4 s2577741 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577741 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1776019803104d1 0x16621a0c3410779 0x1f4c1f486ad0f46 0x18143f087db1022) (w 0xae40908697089e 0xd2c57d87d5127e 0x183430585ad0fba 0x258c15a81ff0e2e)) (q (w 0x1a8e32c82e50f96 0xd941f486c908dd 0x1f4422183410fa6 0xca42ee83590d46) (w 0x4843ea8697089e 0x1f6c3ee834b15f6 0x258c3f080350c26 0x40c15a81ff0cb2))) (q (q (w 0x183449f86050572 0x1c5c30585cf0b5a 0xd0651a82e50f96 0x7f40188cbf0d2d) (w 0x6c413282690162 0xb4c16b8c37141a 0x196417287cb0682 0x32fc0fe4341806a)) (q (w 0x99410982f48697 0xd417287cb0ada 0x30da227c3410cb2 0x16b43f280d11696) (w 0x17c457186590682 0x19642278a0d0362 0x34617287cb006a 0x28321a0c1bd169d)))) (q (q (q (w 0xd42ee834103fa 0xd0606885eb0cb2 0x28341a0834b0d2d 0xd046558a0c8683) (w 0x196401a80d10bd6 0xd0605782ba81a3 0x34410e844f84ce 0x196401a82e50f96)) (q (w 0x1f941698c3c81a3 0x87401a844e8d47 0x113e17287cb0cb2 0xb943e5812119d5) (w 0x123c64346ad8cb2 0x1ab43ce8103057a 0xdc34b81290faa 0x1f2c15d844f04ce))) (q (q (w 0x19641328a0d05ca 0x28340d886a3006a 0xd417287cb04ca 0x3b43bb46a38cb2) (w 0x19640d8834a8d5b 0x1f4450b8b3a8d93 0x16042bd87d304fa 0x1a5c4b080f10eee)) (q (w 0x3443f187dd0d92 0x9a417287cb089e 0x15fc32c81b1006a 0x87c3ed82d719b2) (w 0xb943e586a30cb2 0x1c5e2ee86968d93 0x196422780350696 0x2534680434b83fa))))) (q (q (q (q (w 0x15ec50b85970e3a 0xd2c0d481bb0fba 0x3443f186c9147e 0x1a8c10f87e103fe) (w 0x283417287cb0cb2 0x1a8e38c85968697 0xad2364c0d11965 0x1c7617287cb0696)) (q (w 0x32c238fc57b1419 0xbcc52147a38c9e 0x1c740ff871f142e 0x1f8406887e30d92) (w 0x1f2c32c834b12c6 0x18c38b42f385ca 0x1f72364c659006a 0x2c6a179c2f3146a))) (q (q (w 0x4a43e987d507d2 0x6e4130869717d6 0x340c3e881fd0902 0x113c2c086c90c16) (w 0x1f7c3f1852d0b5a 0x1f7415a871f142e 0x28fc15c8a0d0afe 0x19644b187e105e6)) (q (w 0xd2c17287cb01a2 0xdc057869681a3 0x19c158826504ce 0x196401a82e50f96) (w 0x7e450642f381a2 0x196401a82650697 0x11fc3ea444f81a2 0x15341f083e906ca)))) (q (q (q (w 0x1bbc5a186fb085e 0xcd4295851b0dea 0xac50b87d3039e 0x1f7c3ee87d101e2) (w 0x15fc2c08c8f19b2 0x31450681d903c2 0x1f84302834b04d2 0x113c10f821d0556)) (q (w 0x1f2c30987db05e6 0x74432c803505ca 0xd9423f403581a2 0xbce077826681a3) (w 0x327a1a5c1bb04c9 0x2cbc52a444f87c2 0x11ac57b85fa8c0b 0x24e436687370d93))) (q (q (w 0xcd43e846f59262 0x1c763e385e08e2f 0x335a38fc20904ad 0xada4b0c283050e) (w 0x1ce457a49a185a6 0x24c435883b88e73 0x19c0358a7a9377 0x1e1c2708776941b)) (q (w 0x4400a877a946b 0x290e3c8800b0f22 0x54008800b0031 0x76449f4a9391ca) (w 0x54005818c95ef 0x4400587fa960f 0x99258dc8a3002a 0x25d40124b35842a)))))) (q (q (q (q (q (w 0x2cee08487b092eb 0x231a59fc5c50be1 0xdb44604b4b89ea 0x45c59d4b6d913e) (w 0x37c06687889677 0x540058806986b 0xb946054c398022 0x43408b879c9817)) (q (w 0x136426d87d09877 0x30fe08587a6987b 0x1e043e580cf10bd 0x1dfc06788449887) (w 0x234c61c4c7b986a 0x54005869a9873 0x30ca642c8e10022 0x2a0c23c4c33802a))) (q (q (w 0xe5a643c3ff1576 0xffc23c8a7b06be 0x327e1728b4c872f 0x2e7a659c0df04b1) (w 0xb942e34cbf8212 0x335615f86268b8f 0x3386139816905fd 0xa8c152805903ad)) (q (w 0x8e45794ceb85ca 0xba401a4cf78a1a 0x270c08485c699f7 0xdb44794cff8fa6) (w 0x34061db83b5066a 0x34163c981690fb9 0xc44187831b15b9 0xb3424789a89a0f)))) (q (q (q (w 0x297c2bd81e49353 0x87c2d341e58aba 0x1b142ad81e68abb 0x156e19a83b683cf) (w 0x25a52fc1a11519 0x1a445b24a8d83ea 0x342e24886729a13 0x1b0a686c16d0fa5)) (q (w 0x2c5649c8737162a 0x343e24a84910d39 0x342a1cac2390729 0x163c6444d0b892a) (w 0x16bc2dd8c529a23 0x344e299869c98a7 0x263a011c023035d 0x1b40a14d15823a))) (q (q (w 0x17be2f7820c8287 0x14b45848ca30a39 0x2e465c885f89947 0x6be30f8655035d) (w 0x185a68bc6ff0a91 0xd7c29f4d198226 0x277465d85e48a7f 0x22e265dc5f3117a)) (q (w 0x345c64f4d1b8af6 0x270c4b34d1d8ac2 0x5b458e49678b02 0x55c1524d1f89aa) (w 0xdfc4cd41578e3e 0x19946754d219386 0x297430a862f0ca2 0xb0c17287fd1166))))) (q (q (q (q (w 0x348e2c089c28ca3 0x1ebc692cae915bd 0x16b44b34d278ec6 0xb0c17286e30b4a) (w 0x1c8c2df49678a86 0x2c5431385f90922 0x22cc49c87370ac2 0x163c16182e50ffa)) (q (w 0x2c56458816d14ba 0x259e68d857f12cd 0x64c2da86b707e1 0x43c08b85970b36) (w 0xb9459185c70e32 0x5f43b141938586 0x1a240a782fe8d6f 0xb9449c85c712d2))) (q (q (w 0x272433e81569a53 0x1e220abc20905ca 0x1c9c6708cbb08a6 0x22c469481570d12) (w 0x1f4c16182e51a3e 0x55e42288bb0412 0x36c12d801f1269 0x19e40e9810f1476)) (q (w 0x29c42e3819302da 0x22cc52e88b10c2a 0x82416182e50ffa 0x9cc3c484530327) (w 0x22ec0ab89dd04de 0x217c4228d1b12ce 0x349c45849678fa6 0x21e445a816d02ca)))) (q (q (q (w 0x2ce24e4c1690f12 0x1ccc2034cbb9326 0x27ec3644d278b56 0x1b6459c46c993ca) (w 0xc8c2528bae9a57 0x34b60d481fc975f 0x34c612d8d2f80fa 0x31ec13989cb19c1)) (q (w 0x1d8a4e5c8450f12 0x21e445a8d339a4a 0x34de06d86169a6b 0x34e616182e51395) (w 0x9d41378b150ca1 0xb0c42282e51a3e 0xf3c56f4b1589c6 0x259c0ff8b149a77))) (q (q (w 0x277258ac85f0fa6 0x19f434482ff08a6 0x34d43d78109054a 0x7fc1728b151162) (w 0x217c3e982c312ce 0x217c69c87d31392 0x2c563e9896703fe 0x9bc22981930ca1)) (q (w 0x22ec0ab89cb13ba 0x211417287d3162a 0x217c161896703fe 0x1a044c984e682af) (w 0x42424c8193854a 0x135626a82e5058e 0x194616d82dd0ffd 0x14b44b3c57f116d))))))) (q (q (q (q (q (q (w 0xbfc346891b0bc6 0x26cc2d688bd13ba 0x22fc42f82e50c0e 0x180462749cb82ae) (w 0x22fc15e88791396 0x180c627460182ae 0x55c45f88790c02 0x270c29689548c03)) (q (w 0x27742bf8581116e 0x182c2d685c5117a 0x55c45f885f05ca 0x27742d6894a8c07) (w 0xb9462f8609117a 0x25542ff8c4e92ab 0x180430184b31336 0x55c45f885f10f2))) (q (q (w 0x22f44ee891c8c03 0x1b1462789f50b5a 0x55c45f82e510f2 0x217c30087af0582) (w 0x180e2b486e28c03 0x187a4aac40f0b85 0x5e44da49cb8caa 0x21e445a8a5d1386)) (q (w 0x6ac06d825a962b 0x15fc30f88b70c2e 0x19e4137810f0226 0x21dc30a8d290b8e) (w 0x82417287fd1166 0x22fc58a87d31176 0x317e42f884502ae 0x346c4b3c4f512cd)))) (q (q (q (w 0xb9459187190b2e 0x22ec104860b0b5a 0x55c45f82bd108a 0x22fc58a8c5f10be) (w 0x26d269cc60102ae 0x2c8c67f8a5d0d6e 0xa944d28879116a 0x82417287d30212)) (q (w 0x1ade16088451176 0x55c45f8d390f5e 0x34a269cc85f0c02 0x7fc422885f13ba) (w 0x168c29c86029a53 0xa3405c8b3f089a 0x182c16d8651044a 0x317c69485c51366))) (q (q (w 0x22fc43c88b5162a 0x180e0ab8d390fa6 0x4244ee8a370b8d 0x182c0f98a8e8ca3) (w 0x1adc32885c51366 0x1f4c45f86030f5e 0x217c0ab8d3903fe 0x18440bb80788c07)) (q (w 0x68412281470296 0x89c00780b50156 0x7d403c4227845a 0x2ac0a3814b02ee) (w 0x253c5f4800f016a 0x89c305860d0b3a 0x180c15e82c10f5e 0x55c45f885f1a72))))) (q (q (q (q (w 0x82430088ba80f3 0x7d6422885f03fe 0x31ec1398d2312d1 0x217c17280790f12) (w 0x1e60fa87d3108a 0x22bc45881170325 0xb9458a84b3097a 0x260a0c9c4810fa6)) (q (w 0x185a113c10905ca 0x56c06a80db00a2 0x14608482e515ce 0x8b652e84a71335) (w 0x18b409980510c3d 0x9bc15286810c86 0x1ff4459887705fe 0x424240884505ca))) (q (q (w 0x1f4c0c987af044e 0x268c3574051845a 0x185c02a80570552 0x5640ad80d501b6) (w 0x21dc30f811705ca 0x22c455c87fd1166 0x1ebc25984bd115e 0x211402882c1057e)) (q (w 0x14611684810fa6 0x22bc4588ab90e85 0x4ce24084b3097a 0xb040848271197d) (w 0x1e2463d81330f5e 0x7d403c822d00a2 0x22fc422885f05ca 0x1f4c4e487d302ae)))) (q (q (q (w 0x1e620e814c80a3 0x29b2099c41b0c15 0x112c1ed415785ca 0x1714305419389e2) (w 0x89e54c893883eb 0x34da116c10f1a31 0x1294545427181aa 0x107627d851c8553)) (q (w 0x13ee27884bb1515 0x166a028c0511051 0x165a2cec59712aa 0x1ba457984f70b66) (w 0xc8c3708b488b67 0x2e41124601863e 0x180e63d87d2844b 0x18462bb85030a51))) (q (q (w 0x190e24381170d91 0x190a2ebc5d704cd 0x190e1728117139a 0xa9c15180a51781) (w 0x814675465185ca 0x2b22334c6690c4e 0x91463746b785ca 0x13d42cd494f969e)) (q (w 0x260e29f8a0a92ab 0x13d459186fb0a99 0x268e2bd88289337 0x20a42c08b131135) (w 0x2974458885f05ca 0x9924e6c8b11a1a 0x2eb2505c241048e 0xb941528a378462)))))) (q (q (q (q (q (w 0x2a3e1108b9a94db 0x1e823fac52d0fe9 0x171443c88b50c02 0x2a660d88c888c03) (w 0x2e6255cc5811051 0x2c0434481ff018a 0x2e662bf8828962b 0x28c42a9817d1555)) (q (w 0x15ec13e88b90f12 0x1cdc414876305fe 0x22dc29689390d12 0xb0c4e682e51732) (w 0x270a555c8bd10be 0x22fc5558b999572 0x2e6e5748a8a9557 0x158454a87af0ec6))) (q (q (w 0x15ec44d88b906da 0x20a443c88b50b02 0x217c45f89cd115e 0xaa42784a959556) (w 0xaa41ec8a8a8553 0x2eb617289ea8553 0x1b5457384ff0939 0x17c431380c50a56)) (q (w 0x10442d68239195a 0x1cdc3268a310bf2 0xb9449c86150e16 0xbfc13685610586) (w 0xb943fe88b3175a 0x117c16184e300a2 0x268c45c8ab91136 0x2a5441488bf10be)))) (q (q (q (w 0x2e643e989cd1556 0x13d4536846e89ff 0x19546928ca3154a 0x9f413d87890c3e) (w 0x1ff445a88b305fe 0x2734028824d10f2 0x1b3430a862f0ec6 0x22bc4d88a7d1262)) (q (w 0x29a22f8c85f05ca 0xbdc3d785e3097a 0x1c9c2f882bd0582 0x22e4296836d0d12) (w 0x15ec45b889b044e 0x2734172857f0b02 0x22f442f88af09fe 0x34bc28e42279052))) (q (q (w 0x151c2c48587076a 0x1ac437d8a7d03a2 0x24c459189b11336 0x22e445d836d12ce) (w 0x15ec30088b71136 0x22bc362857f0b02 0x217c17282271052 0x5f40c9422789fe)) (q (w 0xbfc36985e28327 0x1c9c0c9878904fa 0x14b449c87630d12 0x21e445a857f116e) (w 0x20a445e84a705ca 0x13fc4e6822710be 0x24e458a8cfe89ff 0x424160805105ca))))) (q (q (q (q (w 0x5ec3d7885f0fa6 0x1d8c41482a90b02 0x21e445a822709fe 0x1f4a113cb99139a) (w 0x89e11382a99392 0x1e9227fc27505fd 0x13bc10845f184ea 0x13be0ef8b888423)) (q (w 0xaea300cb5904ad 0x46a32ac2b7110a 0x1c7231ec61d0c7a 0x10ba24dc5f90936) (w 0x842369c303060e 0x1d62108c187014a 0x1a14167485f81be 0x1a1667d8024859f))) (q (q (w 0x18f2442c26f0c3d 0x134231ec07f0102 0x1dfa4b3c32d078a 0x1dda3e2ca4d0f8a) (w 0x268e2118c7b01a6 0x27260d38011160d 0x4b24e6c5c50f41 0x10aa534c0150022)) (q (w 0x2b245808b4308c6 0x23a46194a6d9262 0x1dc413a8758952b 0x1ac2ab8b70954b) (w 0x2aae0c582648aaf 0x1a722a0c5410fc9 0x222a24bc4970926 0x2ae6183887b159a)))) (q (q (q (w 0x171a583c2c90c4d 0x14242f04b1583fe 0x9d458e4b718a1a 0x211a58ec7e30f92) (w 0x1a525c4c8af01be 0x18b45ed4b998222 0x27ec1c6846c975b 0x30ce2428b230d86)) (q (w 0x52262fc1211a29 0x240964c6f80ea 0x33644d04c89800e 0x49c3fd4ca38022) (w 0x2e946874cbf8252 0x33fe08b883c99d7 0x31ba686c0770289 0x47c3fd4c6f85ba))) (q (q (w 0x63c5554d158246 0x38e31d80e29557 0x85e14082171985 0x2d8231dc23104fd) (w 0x17e268cc10106c2 0x8242e34d238472 0x1b8c0de81909a53 0x34de19a85209a5f)) (q (w 0x30da69cc0550c45 0x229a69ec2d505a2 0x24640a24d3f8ac2 0x350e16887fe9a83) (w 0x210a2f8c5f10f7d 0x9d465c4a5794ae 0x5cc3d64a6b94d6 0x8241f4859a9a8b)))))))) (q (q (q (q (q (q (q (w 0x23fc24388c89a8f 0xb840f881449a93 0x1134038809083e3 0x120423e407181f6) (w 0xf9434a40fb86ca 0x2b862448ae088fb 0xdce08a837308dd 0x352e4348ce310dd)) (q (w 0x2666244899917b5 0x2f6e3ad81090ea5 0x26663a989990ec9 0x35360b681750eed) (w 0x200a536c0cf14d9 0x353e00a80110016 0x35460b581670ee9 0x35443bb81710f39))) (q (q (w 0x233408b886e9aa3 0x353e4628d4e9aa7 0x35563c38c2b157d 0x355e48284990f7d) (w 0x17f26accd3f1159 0x2b5a6adc8ad1a7e 0x33c4d88b0113a6 0x2b5e0b58ac90902)) (q (w 0x2a5a6aec4110b81 0xec5f54d5f8062 0x2b7201dc269086a 0x149c21a4d6196a6) (w 0x21c408b88ce8a4f 0xd861b0804c9ac7 0x359607780f10321 0x21bc48284d50f7d)))) (q (q (q (w 0x359e15e814689ab 0x440d3800b19b5 0x171456c85a299b7 0x10d41ab845c9ad3) (w 0x35b62e28b4e9ad7 0x14042b784171931 0x320a20bc60b0c1a 0x25445af89390bea)) (q (w 0x3572280c3c90a5a 0x254439383cb079a 0x14b449c89451592 0x35765a185f69907) (w 0x35be3d3810b10c1 0x1ec2561c0e51585 0x2cc26b8cae70e86 0xe045554d738ac2))) (q (q (w 0xe745464d75861a 0x25422b9c5730ae2 0xd740264a8d8b5e 0xe5a026c091012e) (w 0x60c67b435d8a22 0x268e12689a2872f 0xa9a152c2e50549 0xb9415142a785ca)) (q (w 0x137626e855a8547 0xdca2adc4d918a9 0xbbc5cf437389b6 0x1ce61098738973f) (w 0x2c4262ac2e719c1 0x12d43a444d389a6 0x14d628485348e93 0x314a588c1851651))))) (q (q (q (q (w 0x29cc5db4b298312 0x2d061728b40976f 0x81a26bc4d71a01 0xb9434c4207830e) (w 0x11ce23982b88d33 0x26ea629c19d198d 0x28944a749bb89b2 0x1c60098070929f)) (q (w 0x170258ec0351639 0x133c32145c196e2 0x190e1778cb2899f 0x1aaa38fc2e50e3d) (w 0x136463e46ab85de 0x1d262e5874889b3 0x347a594c50d1651 0x5cc2ac4c7d85d2))) (q (q (w 0x7962b481e48ab3 0x24aa038c0f900e1 0x1b02659c8a518ba 0x316420484150646) (w 0x1b0619d8b5c882b 0x235a5aec4f50d35 0x1c5c3ee4cc78ac2 0x338625387a08e2f)) (q (w 0x11e423a822118e9 0x33c5734cf78b56 0x347e18785a29a03 0xe12565cacb08b5) (w 0x1f021c2caed0af2 0x35744984d77821a 0x24ec5638cae9abb 0x1e625b80789af3)))) (q (q (q (w 0x12de27885db1285 0x231a2edc16315cd 0x10b42fb8d7b866a 0x35fe36988769afb) (w 0x273a6c0c4a709e1 0x338628a832719c2 0x32d26c1c21d031d 0x1f7265ac93b1af2)) (q (w 0x21a43c987b91a02 0x320c47c4d01916e 0x58e0b187b29af3 0x3616185831b0d79) (w 0xcf26c3c08503f9 0x13d447f4d898b62 0x1196232854a9b17 0x195a26ac4d511b5))) (q (q (w 0x19f44cf82a515fe 0x19f60ce8a988caf 0xb1c54cc1090549 0xf644f98a8695ff) (w 0x33dc3708adc9b1b 0x129c67b4d8f87fe 0x35543e84cf787fe 0x30ec59d87d49aab)) (q (w 0x364e08684d89b23 0x2c426cac21d05e5 0x165c2a4805d0466 0x158427a8a2d0bf2) (w 0x1c6c37c882f106a 0x24ac39489e50e4e 0x20e441b85af1066 0xc5c1878d848e53)))))) (q (q (q (q (q (w 0x169c20d8d6a905f 0x20ce201822101de 0x20d615d826103f9 0x31442b681f915c5) (w 0x87c3628c4f198a 0x1ce46284d859a0e 0x1ce610f8b0f0dc6 0x26fe10f89bf152d)) (q (w 0x2172587cd850d09 0x15ec4ba4d978b02 0x1f8454687e49b33 0x16046594a8d8fba) (w 0x33ec49c8b130e4e 0x5b45464cb38d0a 0x2cf2546ccfb1966 0x27c259ec80f1116))) (q (q (w 0x2e9434e4cb381da 0x6446628aaa9b37 0x2c3c5464d9d9a0e 0x89a6cfc975161f) (w 0x368606280ed085a 0x368e13580b90e69 0x369643485011b2d 0x160431388731a1d)) (q (w 0xbfc5b88651030a 0x1c9c31783cd1032 0x2c4c56489450d12 0x163c12689390c2a) (w 0x278a6d2cda50586 0x369e0b687dd05fa 0x369444b88ef1af1 0x33ec2c78d9f1b4e)))) (q (q (q (w 0x328a546cb0f151a 0x15b2587c2b905ae 0x18c53481b1189a 0xaec16982d70252) (w 0x313610f81df12c6 0x2c3e58781db1945 0x1f843e98d5d0fa9 0xadc10e818c9947)) (q (w 0x2d846374d5d8572 0x2f40bb81009af3 0x51c16d80149b3f 0x279a6d2cb6118de) (w 0x9ec58146358c6a 0x242448589e312a2 0x2dc44d88a7d0a5a 0x35aa581c9390e4e))) (q (q (w 0x18d40414d6b81ee 0xf345814083879a 0x18d64a28ac90796 0x25141e485811149) (w 0x18d63428cfb0c6a 0x1dea581c0ef166d 0x87415d4b379966 0x6646794cb383c2)) (q (w 0x20bc59b8aab032a 0x1224564482f8846 0x5cc0b6879c966f 0x369e0b6869699e7) (w 0x36a667982d909de 0x90c0b0814319e5 0x328a0a1c22b0482 0x5b43e84ca382da))))) (q (q (q (q (w 0x36b625984789b57 0x3142158ca307c2 0x138c4b9814304ce 0x1c1a6d7c22719e6) (w 0xf2c27984e50726 0xf8420785c10b46 0x3146d0842b0662 0x163c2d68b710a5a)) (q (w 0x17065ba85a28797 0x11ec63783811635 0x13cc2e08b6b0966 0x6c428f851d066a) (w 0x36bc1e582690352 0x33cc4b98d4d0be6 0x1c9c38586d902c2 0x1bec4988b431272))) (q (q (w 0x26c453e89091646 0x278c136852d09c6 0x1c1e11389510b5a 0x99c637c26d13c5) (w 0x30da0a1c1431b43 0x11140b687db1af2 0x138c4b981610362 0x9a2222cd4d19e6)) (q (w 0x50c10b844518de 0x4c6d4870701da 0x259427189731a9a 0xb646ae41439b4e) (w 0x12c5138da4842f 0x278c1368d9f0092 0x1c1e05e801709c6 0x5c561844504d1)))) (q (q (q (w 0x1c1c6378d4d01ca 0x39467984e312e6 0x50c4b281611a9a 0x18d43428cfb151a) (w 0x11160908cf28287 0x17cc06283cb1945 0x1c9c38586d91a9a 0x1bec4988b431272)) (q (w 0x26c453e89091646 0xf2e11389510a5a 0x9041218d190299 0x584133822b034a) (w 0x33cc6a6800f0026 0x9a42d085c08487 0x9b42d683cb0486 0x14b400789e312a2))) (q (q (w 0x1f2a121c9b114fa 0x7fc0b682f90b8e 0x278c6a6826d1986 0x33cc09189650486) (w 0x90e081805f088a 0x2d40578da112c9 0x2a340a182431b4e 0x34e20a1c63519f6)) (q (w 0x20e2121caf3003a 0xba43f143cb8286 0x2c3c6768d56888b 0x21459c81fd0362) (w 0x1b642c087711156 0x50c47684451272 0x22aa2d0c3cb03be 0x12242e0cb390b02))))))) (q (q (q (q (q (q (w 0x1702383c9390db2 0x1efc10b8905090e 0x24e436c88950e0e 0x98c0d88014842f) (w 0x1e6413f80e5045e 0x36543f188bd15ae 0xaf40ec82ff04da 0x85c4668d5d0576)) (q (w 0x23b412689390d12 0x111436b821d112a 0x85e1e581430b42 0xf2c2c08b131155) (w 0x50c10b886f05ca 0x98e69182fe842f 0x1dc2026c1810099 0x12cc3df4445810a))) (q (q (w 0x15466a86988b43 0x25141e680830d3a 0xbb400e8ac90906 0x24c458f8c330c5a) (w 0xb944758893102e 0xba459b4083822e 0x17063f187bf119a 0x85c0a181210252)) (q (w 0x24261e689448e0f 0x37406b84830d29 0x30cc3f189171592 0x23ac4498817119a) (w 0x24c4316804f0206 0x289e43782e51212 0xb042e3863b18f9 0x48c3f187bf157e)))) (q (q (q (w 0x22f4498862d144e 0x18ee43782e50206 0x50c38386b710dd 0x25141a7833c8d6f) (w 0x1cd40d485211626 0x108c47588fd09ea 0x3144d88a7d1202 0x24c431682ed003a)) (q (w 0x289e43782e5163e 0x314513857b1801 0xb9400788f7163e 0x934383863b10de) (w 0x1adc3f184850906 0x289e0a18217119a 0x25c04a817706c1 0x7dc2b7832906b2))) (q (q (w 0x7f40d88cb905ba 0x2dac5b483cb0ee2 0x17c44a88ed0dc6 0x1c1c31d806700c6) (w 0x85c24487bf049a 0x1adc2438905144e 0x20e21b0c143119a 0xd860a183610af6)) (q (w 0x31f42e380c50e99 0xb043f182e51602 0x48c1e5c86f0f7e 0x40c0a1870706c2) (w 0x49c2e04361842e 0x50c1b086d7023a 0xafc10745c1842e 0x11bc34c8b4107d2))))) (q (q (q (q (w 0x19bc312805700aa 0x37424186730d3a 0x1f8c48b8ac905da 0x30cc484862d0d9a) (w 0x224c40b88bd1262 0xb9404e810311d6 0x1f8a107c8cd10de 0x83c5f583a70106)) (q (w 0x2dc057824d119a 0x21bc10b83610dae 0xf2a041c1430b82 0x1b5c2e08083023e) (w 0x85c081814306c2 0x83e0b687e28107 0x166a041c1430106 0x25520a1c1870312))) (q (q (w 0xcec5f5421787d2 0xf2e0e982a686c3 0x170649c86890cc1 0x153a31dc7111ab9) (w 0x9145c6454f8172 0x19be39c8d9c8cc3 0x263a339c26d18f9 0x2dc2d546b7905e)) (q (w 0x13643e84707816a 0x5cc35347118fbe 0x20be0b687da8e73 0x133a23ec3ed08f9) (w 0x321a267c9a50586 0x1d34152490981de 0x1a06347868105fe 0x1a3e4e1858113f9)))) (q (q (q (w 0x22e23a6ca5d087e 0x2a2a4aac7df09be 0x138444e49fd86f2 0x33ba513cc3d0faa) (w 0x4d464e4a8d998a 0x31645d0860d13a2 0x10f45438a7f0bb2 0x2a245608a1d086e)) (q (w 0x29741ff8bf119ce 0x3c43a6800d000e 0xd241de41358d1e 0x2c5c52e434986f2) (w 0x17641e783488bb3 0x10f437181350012 0x1a3c078834514ba 0x138445143498b02))) (q (q (w 0x2a1c52e49d18fb6 0x229256bc00d1587 0x1e1a587c7dd09c2 0x326c5004b1782d2) (w 0x1a3c07880090692 0x5fa1a4c6e3026a 0xab46814a6794ce 0x494533858318b6)) (q (w 0xe6422084f108f6 0xc8c56d8ba1073a 0x297425389cf15ae 0x1b8c09a868f0e9a) (w 0x1ca441d4a678692 0x1b8c09a874d0e53 0x160453383490532 0x1f7c51f8c128693)))))) (q (q (q (q (q (w 0x3174609483b8fc2 0x20ec27088a71152 0x9b452d87270e36 0x6e462d826903fe) (w 0x1d3450880f11402 0x1a3c5338349161e 0x9a209ac6e3026a 0xffc28185290396)) (q (w 0x4d40de8b73068e 0x280209ac68f01e2 0x4d42bd81350af2 0x2b5c18e80fe826b) (w 0x102c2c0868f14ba 0x289c5ff80091512 0x72e34780f1026a 0x72c3ed84db1189))) (q (q (w 0x243604135826a 0x26ac52880188397 0xd260ef82ba868f 0x271426dc4430651) (w 0x129425184a915ba 0x35d453d8475094e 0x287409a8a5d04be 0xffc56085ab151e)) (q (w 0x63c2528a028d83 0x297436089f3067e 0x16ac5478a1d026a 0x13843fd46c187fe) (w 0x2aec543483b8d2e 0x280e1ff8a1d14ba 0x129425184db1b1d 0x1a4091847519ee)))) (q (q (q (w 0x1b0441d80131406 0x4d452e8a8f1582 0x22b2251c3ff143a 0x305a26dc7e509c2) (w 0x2a1a360c6130af6 0xc443718a03965a 0xffc50e8a5d0946 0x160433f44a38d1e)) (q (w 0x128e2518a27944e 0x52a33fc57b0cfd 0x15e43714a518186 0x88420185aa94cf) (w 0x1f7451687e08443 0x2b5e51688ba9513 0x2a2654484df116e 0x2cde45b84df0fb9))) (q (q (w 0x1c9c212871b180d 0x285c51f892b1292 0x255450984df0fc2 0x25262c08c00884b) (w 0x66407682971555 0x108c4f88135032a 0x297425389c70d1e 0x2974347843f026a)) (q (w 0x2fac1bc833e852f 0xa5c0778401177e 0x1a3c09a84a7139e 0xfec19f429794ba) (w 0x289a19fc43d002e 0x10cc23a4297852e 0x14b467e873c87f7 0xfec1b28a2c8e7b))))) (q (q (q (q (w 0x1cf41a3848113e2 0x644d584230b5e 0x10fc36b4347826a 0x2974350869b068e) (w 0xa5c34784a3026a 0x23c451688ec868f 0xcfc47088e911ca 0x176219fc36506f2)) (q (w 0x2efc2528b738b02 0x2fac21f843d067e 0x29741a380ef0802 0xa5c34784a3026a) (w 0x15e441d4297944e 0x10042bc8bea867f 0x1a3c09a833f01de 0xa5e14b867f052e))) (q (q (w 0xfec23d81291291 0x3c09a8381067f 0x2a821a3ca5d094e 0x273c2198a871742) (w 0x105a1fdca5d094e 0x2b6c2ba81a103e6 0x29742538ad107ee 0x4c60c83fa882f)) (q (w 0x128c3478297068e 0xb404a817e8cff 0x297425384f11b46 0x110409480630246) (w 0xdf41d2839d08f6 0x4c20b8adb063a 0x2fac1fb8a5d094e 0xa5c1a381350cfe)))) (q (q (q (w 0xd1c60c868f0946 0xb614b868f0946 0x1a3c2518135067d 0xcfe14b8381001e) (w 0x1a3c14b80131585 0xe0639e8b76868f 0x23944788ccf11da 0xd1c20bc8e111d2)) (q (w 0xb421f84810946 0x1a3c52e833f094a 0x2a1c1be8474867f 0xd1e0098a5d0866) (w 0x13d433fc4e11151 0x1c2c37c8a53142e 0x229a39ec5610b1a 0x1f824a4c7df09c2))) (q (q (w 0xf84603467f8cfe 0xd9438584750e36 0x14b42d7873d0b1a 0x1cf633f89490ac2) (w 0x274414b83470d1d 0x29044954347867e 0x10fc50885af180e 0x2fac1f08a4194ba)) (q (w 0x136c3478135068e 0x2524251867f005a 0xe02016c33f161e 0x4c64941358b5e) (w 0xb44e88a5d052e 0x1b02016c33f0d1e 0xb6513802d0af2 0x23c466785610e1d))))))))) (q (q (q (q (q (q (q (q (w 0x1d5214bc52d11ca 0x1aec557433f89be 0x129c55081a103e6 0xd1c5d88574868f) (w 0x29745d784a71542 0xc8c1cc8942868f 0x128e0778bec8703 0x137e1be812908f5)) (q (w 0x542387c30d13f9 0x54628181911aca 0x2802281c57d0059 0x140c01689fd8afe) (w 0x4c00b883a805b 0x10fc2b28a868a07 0x1f2427088428acb 0x3428144e1805a))) (q (q (w 0x1034450833c8a07 0x2904516834f0752 0xe2c211873d026a 0x9c4e88503150e) (w 0x1c9c487851d1612 0x110451a827714b6 0x14b427089c314ba 0x4d633f894909ea)) (q (w 0xebc1a7850d1b11 0xf842a3858d180e 0xfec56d8c710abe 0xcac013813509b6) (w 0x1c6c3158b090a3a 0x1c9c397890f0df2 0x252427a852d14b6 0xe2c21b84230cfe)))) (q (q (q (w 0x9dc4e88503150e 0x10fc5088441146a 0x2c3c27089c314ba 0x2b4209ac6c113fa) (w 0x9d4270433d960a 0xc341bc8a86875f 0xa5e14b88e087f7 0x297421e837916e5)) (q (w 0xa64575812a8cff 0x1764394812b94ba 0x10c41de858100c6 0x19fc5df847508f6) (w 0x297421f857d087a 0x4940bf45d9826a 0x18c0958821010e 0x11ec21883bd0b02))) (q (q (w 0xfec5438bbf08ea 0x271c2ec89cf09e2 0x15e409a8a5d0882 0x109456b4087826a) (w 0x2a2c509857d166e 0x27044ff8baf138e 0x4d452e808712aa 0x2a22095c47506ca)) (q (w 0x104c4a183650afa 0x271c5458a130256 0x27fc52e8135175e 0x4ae04389551382) (w 0x109609a8d210dd9 0x2a2c21283470255 0x21c5d789ff138e 0xa5a043ca5d026a))))) (q (q (q (q (w 0x2a1c47685790afa 0x11d2095ca5d087e 0xf3c09542978776 0x4d44e38087077e) (w 0xfdc14b412b94ba 0x21c09589cf07a6 0x4ae4e3813514ba 0xf5c095833f0ec5)) (q (w 0x289c09a8a5d010e 0x20ec0628ae4810f 0x169c0ff80b504ae 0x19e448d85e50b5a) (w 0x9dc30987030dfa 0x138452e8441146a 0x11d4034836514a6 0x1b8c04383ff08f2))) (q (q (w 0x32641918add09e6 0xffc4a48a1109b6 0x287452e83fb010e 0x1a3c04383ff08ea) (w 0x5841d78ad480d3 0x2e8427886070c1a 0x184c5088c99067a 0xffc52e8069138e)) (q (w 0xffc23a83fb010e 0x29740348087139e 0x4ae4d1860280d3 0x1a63a680690d1d) (w 0x29741ff8a1d1405 0x21e0348087138e 0x1a404385791385 0x27445434069944e)))) (q (q (q (w 0x1a452e84a50a06 0x5c07989f2810f 0xb420b8a87001a 0x1a425284a70902) (w 0x15e452e8441087e 0x2a1a016c0870afa 0x341a043c3ff143a 0x129c0168087087e)) (q (w 0x1a3c52e8069094a 0x158459e402d944e 0x67c1478a2480d3 0x15842a54087834a) (w 0x21ac6748870826b 0x33a445f428f8f4e 0x2fa214bc7af1172 0xcf6188830f002e))) (q (q (w 0x233a061c0ad0185 0xcfe47f88ad09b2 0x23221a3cd77119d 0xcfc23583af9462) (w 0xeee01689e513f6 0x1d4a1e7c02d1639 0x3343c843d382ca 0x2b343ef43fb909a)) (q (w 0x11aa20bc7d50fa2 0x227a212c02d022e 0x5b446b44319b56 0x13860b4878c89b7) (w 0x257a281c0a11229 0x5b43ea45a785ca 0x136e26d87de8bb3 0x1ec2301ca4b09b1)))))) (q (q (q (q (q (w 0x1dd2309c7d502ca 0xa7c518467f82d2 0x1b3439b854b09b2 0x327c49889390dfe) (w 0xa7e016856105ca 0xb41728b150de9 0x1b061f08acc8d1f 0x2302376c02d1591)) (q (w 0xb0c6ad47038bb2 0xa7e1b6829e8e37 0x2ce2318c02d0c61 0x43434747298db6) (w 0x30ec34742c7858e 0xcbc3a3472f8586 0x15dc57988c70ce2 0x17ec18983c70b76))) (q (q (w 0x24c44f286b1172a 0x150c17284811646 0x227440088c310f6 0x19c6466802d0586) (w 0x25d2347c1170d1d 0x330a39ec2990afe 0xb439e47478512 0x1d3614c8d988e7b)) (q (w 0x59433f4821805a 0x5bc4f585a68cff 0x23343c587b104fa 0x110417284810e5e) (w 0x1e42397c02d087e 0x333447688e106d6 0x10fc172873d0e5e 0x1c6a1b5c02d0882)))) (q (q (q (w 0x5b4590472f965e 0x20ee46d87e3099e 0x1e1c38d81751315 0x331a38dc02d113e) (w 0x2c8c4f285fd16be 0xb943974949805a 0xa7c46b472f805a 0xb428088f2853f)) (q (w 0x257e161863092ab 0xa7e172829f12aa 0xa7e14f895f11f9 0xa7c46085d91591) (w 0x1b8c56e83e10e5e 0x2c8214fc02d05ca 0x227c3e88431099e 0x2d7a267c02d0902))) (q (q (w 0x1a3c3eb472f85ca 0x255617289788d1f 0x1a3a41dc02d1075 0x14044b2468f8586) (w 0x20ec172868f12aa 0x19c424084cf005a 0xdac20c8481053e 0xb0c4a4429f8e7a)) (q (w 0x111c38d82e50902 0x2084240836b053e 0xdae1e4889c853f 0x195a267c36d14a5) (w 0xbfc344868d14ea 0x1204503827d02de 0xd1c3e088cf05ca 0x3334482879b005a))))) (q (q (q (q (w 0xa7c478843f0882 0x1b8c3608adc868f 0x1cbc456465791fe 0xd1c14f848111ba) (w 0x264c27388d6853f 0xd1e0168931159a 0x19c60168ac91181 0x1eca347cb5b0f0d)) (q (w 0x2ff4338471b9b26 0x1cbe4cf8d2a8ce3 0x33cc3d981650fad 0x2db435787d68e7b) (w 0xb4172871311ae 0x1c4e18e8bba8d5f 0x1eca410c3c90fa1 0x20ee01682e51552))) (q (q (w 0x252601688210d85 0xa924aacb090fb9 0x10f44db495f9876 0x210c63b87869317) (w 0x287436088e49383 0x1c6c44f46c19146 0x2c8c4c589fb11ae 0xb417284810d82)) (q (w 0x26f64de898a8e37 0x351238dc71b053d 0x270e0168ac916be 0x1c6e240871b05ca) (w 0xf844a88afd0b8d 0x20ec46a810d0582 0xb417288db0f66 0x120438d85771386)))) (q (q (q (w 0xa6414f89bd05ca 0x3b45fd8634821b 0xbfc1368275108e 0x139c37289750d22) (w 0x23043d881730582 0x1c4c22e810d119a 0xa641728481137a 0x4360168419053e)) (q (w 0x235222ec4810d5d 0x9f422e857713c6 0x234c46d89210f1a 0x43426084bd05ca) (w 0x1a3a22ec02d053e 0x228a31ac02d16be 0x117431a892116be 0x43426082e50902))) (q (q (w 0x2484338445d853e 0x130422e88c51182 0xb94240810d097a 0xf246a2410d853e) (w 0x117601684e709ca 0x15fc3718d691959 0x9b4139884712ea 0x139c372869116ca)) (q (w 0xaf414c82e50902 0xa7c2e28419180a 0x111c3c587b102e2 0x43421f871b1182) (w 0x34243674635805a 0x9b41b682bd08d2 0x23943c889e907c2 0x23144518a1d144a))))))) (q (q (q (q (q (q (w 0x120431a8b6111a6 0x111c21f829f05ca 0x1d34016810d0886 0xb04152410d805a) (w 0x1e142ed8647134a 0x1a9c4f98441018a 0x4c18c831b098a 0x45c0ff8017001a)) (q (w 0xa7e016887d0f9e 0xc6c683843f0985 0x12f435e44698632 0x168c14f84690b8a) (w 0xc2c18d833d0b56 0x4341888317061e 0x87c593410d8532 0x13cc267429f95ea))) (q (q (w 0x1cdc1f086f915ba 0x1e9c166828f0c62 0xa3e42e886b10e2 0x132c263857f01fd) (w 0x1ddc0b7879c8617 0x2b343dd45db8cfe 0x27ec235810b0f5a 0xb432c84171646)) (q (w 0x18d46c2829e8c6b 0xc2c3718add07c2 0xa3e240810d051e 0xc2e0168b2f1ab5) (w 0x2b3437d85ad0b91 0x17261b68b231ae6 0xa3e2638437051d 0x3fa21bc1650f95)))) (q (q (q (w 0x131c14780ff8af6 0x5943e0428f8996 0x279467d8b228c6b 0x1ec41668481075e) (w 0x3fc016828f119e 0x172207fc4c70996 0x42c5cf428f805a 0x1e643df87e310aa)) (q (w 0x2d443e844cb805a 0xb459145c98f5a 0x131c21f80fe8ce3 0x86c0ec881481ff) (w 0x1a3e277882c898f 0x1d9a357c9c1113d 0xada35ec65912f2 0x1dca263c2b9098e))) (q (q (w 0xb434246bd8d7a 0x6f40788a968d9f 0x19c08e818c8df3 0x2b32389c963174e) (w 0x1d3646b871b99f6 0x20b6431816d0f95 0x20ee016857f0d09 0x1af24bac11d0321)) (q (w 0x34fc2a446bd92e6 0x7da4e0c8ad114e 0x63415a49c383b2 0x13bc3478977023a) (w 0x25d609089748d1f 0x9924e8ccc711b9 0x6de10f8961036e 0x27ae090811d0ff5))))) (q (q (q (q (w 0x20aa4fec02d0049 0xbc456649ff8afe 0x217443588710c62 0x228c66642f18902) (w 0x24cc1658af29403 0x27941a6846b172a 0x238c47e895313f6 0x2c8c32b8ab9101e)) (q (w 0x196420b8acd0d82 0x1a3c00d8a8d1402 0x2b741f082f10902 0x3fc41d86e30dc2) (w 0x23f2235c02d021a 0x17f42fd880f1726 0x254c4f28acd069a 0x2c8c18586571572))) (q (q (w 0x1c2457a86590d82 0x2b741f08481057a 0x280601686e30dc2 0xbc4500846b0d09) (w 0x1b8c3708add07c2 0xb407f810d1076 0x5dc0448ab688d7 0x35341a346bd8d7a)) (q (w 0x1af435786590e9a 0x25e21a3c6e3151a 0xc2c32b874d02da 0x5043378659082e) (w 0x12041a3868f057a 0x2b741f082f10806 0xe8c1cd810d01fe 0x1b8c370846b0986)))) (q (q (q (w 0xa7c613430b9076 0x2b741f082f10616 0x43441d86e30dc2 0x366c1d7429f805a) (w 0x154c4f285b90786 0x21ec67d8b231662 0x233c2b088011186 0xd34466852d1192)) (q (w 0x23142408953005a 0x2bd463342f1918e 0x2d7c1e486190b5a 0x158429682f11182) (w 0x218446488cd118e 0x120414f889d119e 0x20ec37180ff021a 0x120467d828e853f))) (q (q (w 0xbc6438885d10d6 0x632185c9fb0ce1 0x10fc14f434783be 0xb9c2188ac8853f) (w 0xd36016889f1086 0x235a147c659051d 0x2d7c46e43af96be 0xd3432c83af051e)) (q (w 0xaea147c481053e 0x316c3898141068e 0x8843428141843e 0x43407f82f1051e) (w 0xa3e016883b0dc6 0x502178cc6716bd 0xa7c46082f10442 0x218444e80ff0902)))))) (q (q (q (q (q (w 0x20ec371810d051e 0x1b3c2bd828f1056 0x2f640b68cba81ff 0x262a0a0c8630f96) (w 0xa3e08680ff10ce 0x1b643e5816d09cd 0x25bc43184811272 0x1cbc570429f805a)) (q (w 0xa3c14f42f18f96 0x15fc012428f821a 0xd3636088c4853f 0x16ac33c80c5170d) (w 0x2b341f086151506 0x23f41d7c02d0902 0xd344c5446b919a 0xd3632c80ff0902))) (q (q (w 0x1f5a261c6ed113d 0xb43d988d7159e 0x186401687048c33 0x130c4ff86198e7a) (w 0x195e1a684810e7a 0x130e44f8d450985 0x1b74337c91b0bcd 0x230429682751672)) (q (w 0x1cf430c88cd118e 0x12041a686570986 0x1e9439588488c33 0xd3424084c30c32) (w 0x921a6c659005a 0xb41a684c38af6 0xd361a6857b1246 0x235a14fc02d053d)))) (q (q (q (w 0x1a3a30cc8c1075e 0x195e3578827192e 0x1a16016892711e5 0x1a141d78927118d) (w 0x293423586190792 0x92235c02d0dc6 0x195c2358c970d1e 0x27a425e84c10902)) (q (w 0x3fc1a6828f05b2 0x2122235c02d053e 0x12f4240846b1592 0x130c01680ff069a) (w 0x83c46d446b805a 0x195e39f8848841f 0x5b42ec83af0fbd 0x130414f86e30c32))) (q (q (w 0x195c13a843113d2 0x11ac14782d9041e 0x130c07f834d097a 0x13843eb434d805a) (w 0x19641a643af9a9a 0x11ae01689ac869b 0x2662261cc790fbd 0xb46b681fd00fa)) (q (w 0x105c372869109da 0x1cf43b38c1b08ba 0xa40e48b3e88bb 0x20540c0845d0136) (w 0xc941cd83a3088e 0x131415e82d70556 0xd8c2d183e1180a 0x15fc3718c4f16d2))))) (q (q (q (q (w 0x10fc2e2828f0902 0xb401280ff069a 0x960168c290cb2 0x130416c89e91021) (w 0x3fc147834d004a 0x2174178886a804b 0x26f443187a702e6 0x43443080ff0902)) (q (w 0xa425e81408053 0x3fc086848110ba 0x2bd428a898a8053 0x5043628c1c8283) (w 0x506014802501fe 0x19e5d3806712c5 0x1ada0c0c57f1839 0x2bd462d870900ce))) (q (q (w 0x108c0c086e30b06 0x940148141043e 0x5442918bea8303 0x20cc20180e50442) (w 0x5040c08009001e 0x2e5a072cc1f004a 0x33ec17f414185ae 0xb46cc802882a3)) (q (w 0xb5c0db8cd68053 0x1be40c8806705a6 0x17142ae8403182a 0x258456c82668303) (w 0x15740c086e30282 0xa42e28c15043e 0x9607f802501ca 0xb9c014c02d1295)))) (q (q (q (w 0x5c56087ed14c2 0x168c2d6800d0026 0x171444a8311061e 0xc3c42d84690b46) (w 0x9608680250622 0x2492072c3d30ea9 0x3bc0c640ff805a 0x1f8a086c26b18b6)) (q (w 0xb40ac414189aa 0x576016815c82b3 0x13aa0c0c02d0851 0xb427341b7805a) (w 0x56e016815a8393 0x11b20afc02d02bd 0xb4274428f805a 0xd3601684e485e3))) (q (q (w 0x10ba214c02d0859 0xb4215442d805a 0x10be016846e8857 0xeda1dac02d0769) (w 0xb41d943b7805a 0xee601683b88767 0x2b1a22ec02d1269 0xb45734469805a)) (q (w 0x11be016896888db 0x1fda262c02d1271 0xb430a44d5805a 0x139601689b089c3) (w 0x2d32273c02d1261 0xb45a044e9805a 0xfd601683f489d7 0x2dba276c02d1601)))))))) (q (q (q (q (q (q (q (w 0xb449b4523805a 0x176601689448abb 0x154a30ac02d14e1 0xb43354553805a) (w 0x19ae0168b2a8c33 0x2d6a2b3c02d0acd 0xb43614685805a 0x1ade01689508d5f)) (q (w 0x2cc235ec02d173d 0xb430246c1805a 0x171e01685c68c0b 0x327a361c02d0de9) (w 0xb468e46f5805a 0x1b2601686c88e0b 0x1562395c02d1335 0xb46194559805a))) (q (q (w 0x1a6601686988e5f 0x29b2369c02d0da5 0xb4694473f805a 0x1fde0168c828e9b) (w 0x278a413c02d1969 0xb46b94833805a 0x140601685009247 0x35c2492c02d1af9)) (q (w 0xb46804927805a 0x24d60168c2c9263 0x2c9249bc02d1275 0xb46bf4939805a) (w 0x20e01680829277 0x2aca4a2c02d1625 0xb458f494b805a 0xb601685c092a3)))) (q (q (q (w 0x139a2e0c103085d 0xc4468f4961975a 0x25a65a184288623 0x4ae63d812b0f91) (w 0x17224b7c9c514e5 0x226c456889d07d2 0xdb426b88b88b93 0x5643a18c3e89af)) (q (w 0x266e0ec87fe9333 0xbca4d6c17b0edd 0x12141784215842a 0x1d44e149b18782) (w 0x174462349bd85aa 0x77c09488348ba3 0x278e2408a30906b 0x27fe48182cd0f79))) (q (q (w 0x33b2500c10902b5 0xe840a64a03824a 0x116419480f9074a 0x1034053869481f3) (w 0x189c5d28262829b 0xa1c54a42639a1e 0x1a564fc82f088b3 0x57a4fcc16d0fc1)) (q (w 0x19342704a118206 0x1ef250ec15f1427 0x23a43f081651a4a 0x1dbc4fc88d91122) (w 0x289e4f2867093f3 0x1dc0a280fd0135 0x1e5c0b487e081fb 0x1b5424e414593f2))))) (q (q (q (q (w 0x28b61e481b693f3 0xd02239c47315d9 0x2cc62c4341843a 0x49c6598a35824e) (w 0x278e15e89e29483 0x99c0dc821d0315 0x25345844a4b84d2 0x2f940cd81c0949b)) (q (w 0x29761f4846a8383 0x10ba536cb430cf5 0x13d447e4a7187d2 0x2a26562842e94eb) (w 0x1ace359864d02b5 0xa2e146828b1391 0xed24eac9d50855 0x278430546b38d66))) (q (q (w 0x2ace1f4842c9553 0x249e493899910c1 0xbc24ccc29509c9 0x7fc3554ab78902) (w 0x2b0e31584e89573 0x10aa562c3310a35 0x123c1634ac7819e 0x26664cc859a858f)) (q (w 0x11ba564c16909d9 0x123c3644acf8412 0x2b460b48abe8d93 0x10b456acb4309cd) (w 0x2b665a1842c95af 0x1eb2570ca270bf1 0xaf416a82ff02ca 0x2b9e67d867095cb)))) (q (q (q (w 0x136445c8a5d11f5 0x135e26b83b495d7 0xfa434fc69f0ce1 0x2bf643c889115db) (w 0x122c21783731731 0xcdc19689fb091a 0xdb43928671159a 0x1434283866a865b)) (q (w 0x6140c4854c9603 0x2c04181832c960b 0x1bec58283e90e4a 0x10b2196c36d0ce2) (w 0x2c06217815f0762 0x2624ecc9d909c1 0x3232582c0890082 0x13a2587c98f18be))) (q (q (w 0x12ec6864a919522 0x11c07489908977 0x40413689d89323 0x7f43ab4b138552) (w 0x2c4c01b80310122 0x4f467d87ff008e 0xb541688139055e 0x72201bcc5f057a)) (q (w 0x314276413d890e 0x196408187d30552 0x4f469988b08eaf 0x1b6415488b510f2) (w 0x49445786451627 0x160444d4b15844e 0x188c4188af2963b 0x1b6c02b869113ca)))))) (q (q (q (q (q (w 0x4f4243874b0dca 0x2c4c4cf8d351162 0x2c540ad815901aa 0xaa443b87fd1166) (w 0x211400d81030fa6 0x4944578c5f0cb2 0x4cc22b474b844e 0x1d8c692835716c2)) (q (w 0x21e40ad807d007a 0x40c3e982a9116a 0x89c62f8047006e 0x20a2099c28d0386) (w 0x115e3b183578112 0xbfc167823b0bc9 0x1924322891b0d12 0x9b414688bd0266))) (q (q (w 0x4bc15487fd1166 0x22fc3ab86590532 0x317a099c2270e96 0x18e222bc22708ae) (w 0x115c3b1809306b2 0x30409b813b0c1a 0x1d2c45f81330202 0x22d443c80470eae)) (q (w 0x11e113803718be 0x4ce2f682490521 0x1ffc2b7890d0135 0x22d443c80bf026e) (w 0x22f44ee893c8277 0x3e40ac84550c92 0x4cc09d8101018a 0x22d443c85ad0836)))) (q (q (q (w 0x26a07cc1030552 0x3e43058919027e 0x10432c88b510f2 0x9c430f40f998be) (w 0x1a444f280571062 0x1b6c0ad8159051e 0x4f4322899f0dca 0x4ee45f84871626)) (q (w 0x21dc3fe88b301f2 0x22bc08187d30552 0x19644228037024a 0x34944588227008e) (w 0x56207cc8b510f2 0x4fc306413d9222 0xefc5898093117e 0xc40ac897d0c8a))) (q (q (w 0x40c3e982a9018a 0x196401b8125115e 0x22c41138c5f0082 0x3e445a88791a4a) (w 0x1ffc4e188288127 0x4ea09bc0bf026e 0x24c08081330c12 0xaa443b87fd1166)) (q (w 0x49445781030fa6 0x317c0208659108a 0x22d443c8d251162 0xdc02380f9026e) (w 0xb546a14037844e 0x22d443c8d24808f 0x3e60bb80368127 0x20a2047c08f1a81))))) (q (q (q (q (w 0x6da099c195010a 0x246c36c85e70b16 0x252a09bc6490c8a 0x4ee45e89dd0552) (w 0x22d443c8077089a 0x4fe04988b10cb2 0x26c04780bd0265 0x5dc45a8879027e)) (q (w 0x23e1ab80f90092 0x27740608d6705fd 0x24641ac844d0652 0x1dc49486e50d22) (w 0x21e404c8091077e 0x5dc32c82a9116a 0x3e402480931162 0xd6a047c08f0fa6))) (q (q (w 0x26e04881cf00ee 0x51c060c4810dd9 0x14402386590552 0xadc2638229017e) (w 0x5dc04988b1116a 0x24028808f008e 0x266a049c177006e 0x24c27782b9161e)) (q (w 0x23c0238177006e 0x13a201bc82900a2 0x158457040478dfe 0x24e08184ec811f) (w 0x3e615e85ad188d 0x4ce28e894d09d1 0x26da09fc0b90451 0x1882148c19308a2)))) (q (q (q (w 0x95412c82330142 0x1384348867905fe 0xd6e119862086af 0xaa42298a2d1161) (w 0x147664884c488af 0x115e41484571639 0x9cc3c4851d0db2 0x18a228ec9dd108a)) (q (w 0xbfc16784e50466 0x22cc09784c50d12 0x17cc14c82a90ffa 0x9c403f8b1c8bdb) (w 0x21dc3fe87d302b6 0x7fc15b81030552 0x265c316825504b2 0xb2430f84e509ce))) (q (q (w 0x22cc34482ff057a 0x17b43d782a90ffa 0x21144148c910a3a 0x17b664884c500a2) (w 0x1d8c12c80370255 0x138456986790f5e 0x17b445f84c50d12 0x21141548c910a3a)) (q (w 0x17b624081928a3b 0x22d443c8291052e 0x22fc24c82968c43 0x115c3c446298f5e) (w 0xaf417f89dd04e6 0x1b6434488450552 0x6842e846399922 0x4ee648813a8ba3))))))) (q (q (q (q (w 0x125c324c3cd036d 0xbfc16486270d0a 0x4ec22b878904e6 0xaa443b87fd1166) (w 0x1b643448c91108a 0x115e095846e8277 0xbfc119c2cf0466 0x1ebc01b878904e6)) (q (w 0xaa43fe88b30276 0x32440288299108a 0x4ee3b185f30d12 0x1e24342864904c5) (w 0x18a42b08763006e 0x1ff4459813b117e 0x150c64882a910ee 0x4ee39b86d90d12))) (q (q (w 0x29449980530235 0x57412b84ed003e 0x2bcc32087d30256 0x9cc17f8ad30596) (w 0x21dc3fe88b30f12 0x14414c88450552 0x19e4273862d0a3a 0x17b208dcc9109c2)) (q (w 0xdc14b88b510f2 0x1cdc34485430236 0x1d8c45f813b1162 0x1e2401b86208237) (w 0xa4201bc84504e6 0x1af2131c8b510f2 0x21143e9812b0c02 0x98c3c480511922)))) (q (q (q (w 0xdc17f82630466 0x22c408d85f30ec6 0x18b433c86390276 0x1ff445984e709c2) (w 0x14414c88450552 0x1cdc34485431922 0x1462d687f4806f 0x346c64884c5006d)) (q (w 0x2b8c30440379052 0x1ac4273411b85a6 0x8ce1b68a908277 0x56c0ae80db0209) (w 0xa5e1b6842e84c7 0x210c42882cf87d2 0xb3c3f0451d908e 0xb3e3e887d50fbe))) (q (q (w 0xa9a2f6ca270bf9 0x18b4276815b0486 0xb9433889a509ce 0x215452d884e8487) (w 0x17f609d872c854f 0x18061e383c30d39 0x182620083ff0451 0x139a24cc4990d5d)) (w 0x18a619a862192d2 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(17,161635054706711),(18,1094496220117393614),(20,66528238616632),(22,9335043359739669315616),(26,516126),(27,14362787926),(29,69521167673662056447795350),(34,9187505493131482751170),(35,2973758),(38,554647918240342955445009350790),(40,1693488158186725437),(51,1094478076094898315),(52,8633639236378512916532),(56,75264044675442043528528011),(60,8301994203254759858316),(61,51989713904173907562283144),(65,1117019163707097185),(67,136904567079064),(71,563013732276879420),(73,698092029250625558),(77,2542573546809656626909142126361574546552766600),(96,121502544936992),(97,954879131560116373),(100,75264561522086766345535682),(101,1012654900665982928595003260938),(104,120410617364555),(113,118477903405421912725274630),(114,10470162465),(124,1139539360128868413),(125,986403777450582091),(126,544756488992073014155993620625),(127,4464634536726974890016),(130,123615100178952994481725446),(131,990912328102273181),(134,532372856547274895651708911754),(141,1139540460647653546),(149,117659959230487),(153,468430992672538662),(154,1630371791766110250),(155,1292599620018831392),(157,2744382),(158,11843088936092695740438),(159,1089987120515678387),(160,623996741465626865880520867872),(161,203417369329699),(162,16241279009),(166,16617236416925606785221221818539524102),(168,175925887434784),(171,11585073225236054728730),(172,10551816850933027127318),(173,10551816850933027127310),(174,10551816850933027094542),(175,10551816850382935736334),(177,8264843959342521901081),(192,188022327492678),(197,873790146729820294),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(201,8412728728487013326993),(202,873791246241448070),(203,873793445264703622),(204,873797843311214726),(211,107214464712872),(214,161631833481222),(215,3763586179589405425670),(219,193520556703776),(223,16242229475),(224,5111635216467800335646038409986182),(228,193520556802080),(229,1089990971020664967),(230,601707171482019217629267410998),(234,163831125205002),(235,163834346430474),(242,626468692609219500911581560987),(243,124806113878154),(244,1053944578930204810),(248,5111711970866114490478215791067284),(250,1139547611231649980),(259,30225580726326077035724806),(262,11289668611578937106450),(263,136354475212833),(264,282270278373146871828672757766),(266,968375087236817043),(267,111829881547431942942285874),(272,1094498968694874259),(274,950361788171845811),(275,14362820694),(276,1089971177462849682),(277,1089973376486105234),(278,117570471193471488694116358),(281,3984978655114472964138),(286,126034796609696959604080660),(289,16616688734915927710245041187701604370),(305,67962582217077293945117595999240691726),(312,117570471175457090184601610),(319,9150125523854927757336),(325,9187505471138766872729),(327,1558296054712582170),(328,9335079445720152088721),(329,136351858475160),(330,3449203),(331,12765628834200420999194),(335,1892414),(336,7505387856700126030729720984199195),(337,1414163272303001642),(338,1414163272303001626),(339,13873068562593222164534),(340,14362001441),(354,11585118260682304167978),(355,1094443435035156509),(359,856727655831627959765636988954),(373,1139531665762648237),(374,10551947470165694996494),(376,1585320401323032608),(377,968375087236792467),(378,9298280542513306992820),(389,2842686),(392,16376553667),(394,14499591248083033849922),(406,309519770386672096487546535967),(413,133055538421906),(414,133603750527158),(415,856730678146176996341057290266),(416,842273747041968275),(419,7158178969948368552070),(420,842270998598467723),(421,1040432681274720431),(422,193520556802128),(426,15532626928410053623816),(427,2312442301564637782956087240310816),(429,34458075482583139919085586),(430,1094502817254269082),(432,599232500292500697545736077446),(433,1121529913046163637),(435,2028466291749516073564784185065478),(437,981897974974726225),(441,12765628834200420605963),(442,12175256455500821782538),(443,12175328519691929477130),(448,8929291605748087439565),(450,73148720008353628869181578),(451,1053955576194228362),(452,1053962173263995018),(457,1630361895557636173),(458,36272091640017462015500322),(459,222109201014823),(471,15033630753),(473,1504246261309063238),(474,1504246261309063182),(475,1504246261309030414),(476,1504245711217672206),(477,8458388797232750554108603306311706),(485,11585037196439035527179),(487,1116992767172804638),(488,8412670175645416308881),(489,85771570913311),(490,1094475876802961555),(493,8412728724089973784721),(504,12470404365078758055954),(505,12470512451469814947858),(506,103375628089504463476916294),(509,1031424380426772503),(515,981902380739747986),(516,1089988771796639890),(517,1089990970819895442),(522,599233709255209296722970951818),(523,70730204155664050361450526),(526,108211921663782136115421222),(527,1139539362880913579),(528,1103480874954039442),(530,12765561280206010277919),(532,188022327394326),(533,188022327492630),(534,1540278906820018198),(535,1558295504352788506),(536,123159127375905),(539,102258473967645),(546,1116988924453019768),(550,1121521665232617625),(551,120406858768467),(555,64684246648806723102892082),(556,75264561328408890006929522),(558,279240771163570190),(562,109411771653780155100643355),(564,563016481592819768),(565,414381199000584218),(566,10551803340134145040406),(567,279253966913945622),(568,133055739748507),(569,599234314308446429700265689244),(574,19109680895795185690677187267669344262),(587,123314123386407213708361757),(588,4612122911575868964893),(589,517291673971229172518601907740573144727581),(591,2515266406971510306941989988876316),(593,69521315270132644193656966),(603,599231896087867832412340388000),(605,68009641239055374371422353),(609,1053962164874338334),(610,3383358),(611,73450656103665879947215002),(612,486445940870864928),(613,86447346507247450219020379),(615,13356005718149586182223),(616,3579060207452397240342),(617,1585320400450560032),(618,4612231017761222754366),(619,827014676889547573699134742542),(620,12765628834750780792858),(621,128657893703713),(622,12322888959833724805134),(623,990912328303599755),(624,3539006),(626,3440702),(627,3506238),(628,3473470),(629,32438948806682),(630,279240771163602966),(631,846779546028187787),(635,194620672491619),(636,194621209362531),(637,75264044999732556069077149),(639,11806461176817912307744),(640,4612231010613658771518),(641,4206308038458818846743),(654,7018293144695921571928420030791706),(657,1504253408134668358),(659,8523418197380820164758),(666,4427691511731091570722),(670,136355080093896),(671,15638249640),(672,1135026959375114270),(679,116010826260627),(680,1121529913046130869),(681,563008784273375294),(683,130305953980587),(684,563003283896467485),(685,12322906976431257542726),(686,3383355),(690,626470808303217832652449652930),(691,4464634540575601328160),(694,1094477526137757862),(696,138554371817676),(697,9298226494914899878030),(698,130307833036972),(718,921139219441970303187357696050),(720,9335169515515353694236),(723,1441220604195176480),(729,8195009592078595304595242908794914),(735,13724918087124272185396),(736,1558330689328922698),(737,13724936103172250435636),(739,32989308665882),(740,856730677555863171585989828686),(742,1139544311555645621),(744,1139547610627408053),(746,76473708765685620539818156),(747,76171477315281164491440278),(748,53331683164192),(749,10470228001),(750,101167351849095),(756,8412710713539151020189),(758,563009333223735356),(759,30225285555901250278801426),(760,1116992773615460380),(763,1540294300586926102),(766,32342566113845914806902846),(768,15052993570294656000066),(769,37782879880570134352855066),(770,4612231017210392854588),(772,8080642294215360282803),(776,1089998668676251814),(777,119857237147681),(778,68723436568618),(779,14351864145614343323654),(780,4243233078742872473638),(781,14499438098204019736582),(782,14647012050793696149510),(783,213311967100962),(784,47833453936662),(785,14942159955973048975366),(786,15089733908562725388294),(787,224856839192610),(788,463918595677077526),(789,3481969),(790,3514655),(791,3547451),(792,37782879880570134554337340),(794,1134992876326101023),(795,23576488605835282509545478),(797,58639839069354977142194310),(798,14955417426364607916704153666395979791),(801,11437373169657520111647),(802,3383583),(805,1117015865104793657),(806,3547423),(807,216060746170402),(808,777460802746696892727100358698),(809,3187043),(810,9298001285247925452954),(811,123157516566561),(812,1491007),(813,3186987),(815,3285287),(816,139102986346675),(817,14647165200672710262850),(820,1012729857055509386751004598306),(821,522480785270915134),(823,231455318671416),(824,3407934),(825,101711335620639),(826,1135030266030686301),(827,86441553801710807428620317),(828,3547447),(829,1540294300586926150),(830,8929061902373466005673),(831,85772107784223),(832,1059731987518835362877464117274),(833,116009685147786),(835,80273610948675),(839,73449401725068867697614982),(840,3547457),(841,3911160132179350274058),(842,1508759207657734176),(843,80273610948638),(844,32989308600346),(845,1035908187906162790),(846,15052993570294320398402),(847,522480784197009458),(848,1089951383434608754),(849,1878064824006230066),(851,702641815480746012),(853,11437373169657520209951),(854,968374535332282392),(855,436899746759032864),(856,3514703),(857,198094285300995596590237564942),(858,3187027),(859,66528238952510),(861,136355885498548),(864,563013732344234046),(865,601692660903768064224295092250),(866,1859759),(867,599233709292125307270466224332),(868,1032515441575152628214060523546),(870,3514715),(871,174),(873,188022327369750),(875,1116972981198831736),(879,10551929453568162258970),(880,133605831188693),(881,15705358563),(883,136355885244595),(886,53332488470560),(888,57128644878783260614418486),(889,101167352135815),(890,3473467),(891,1099011915244781735),(892,8966158069546815512711),(893,3416427),(895,3481963),(897,123159932780577),(898,563008783870550058),(899,133605830647955),(900,136355885326525),(902,47833453879327),(903,9187505493132153839819),(904,104580717400684026562592794),(905,73449401725068868234485894),(906,1139539913039519898),(907,1035941169831927838),(908,3416435),(909,481935743771099215),(910,7626495532557135603379067716796450),(911,11437499272096421175318),(912,226507516444776),(914,225331384312137681361747558431),(916,1873550777474736160),(917,4243233078743140909098),(919,3579078220201102409754),(920,986403780672577675),(921,133605831123122),(922,8929061901822569136274),(924,5756041752418271895585),(925,927841585306673206),(926,15033663521),(927,29319808824923427214450713),(929,10551947470165694996502),(930,100616656593031),(931,1121514516997619865),(932,9335147004664445837516),(934,517946946456313882),(935,31243321878943707634555287773012210295862385197087),(957,684627416971264024),(976,9003105606939157643476),(977,3689592037711708176390),(994,136351656902713),(995,309521583849251543470790049826),(1011,123615100291544634567647238),(1012,1396182408629731366),(1014,819735405792378934),(1016,837749804301860922),(1019,2515318406800500533305393874976800),(1021,927821796849270862),(1023,963869287847886934),(1025,981864992377716826),(1027,1008886590141939808),(1030,1418702609883955260),(1032,1121521665970897090),(1034,1026919683100868776),(1036,11806479223652149010464),(1038,1135006073687965820),(1040,113256207884318),(1043,76171477310779759725625400),(1046,123157785034785),(1047,15368724513),(1048,114859759342597480827494432),(1049,66527366201400),(1050,66195588530439463898300555),(1053,231),(1071,819734302857355287),(1078,1089973374874959933),(1090,1747451634826797090),(1155,1504255607157899334),(1156,73450656243292862095245459),(1157,196819561537571),(1159,3383655),(1160,2629919),(1161,1117019166458323040),(1162,4206308038458818846738),(1163,86447346669393527331102742),(1164,125359158337730),(1165,3449209),(1166,4464634517483373920288),(1167,8264979067335235330075),(1168,1026938926232256665),(1169,563013732277125182),(1170,103371644061172647355605014),(1171,708167595791297905581151739926),(1172,193520556703775),(1173,206716307144807),(1174,8486484160886587252763),(1175,2892063),(1176,708171223601909577270332014624),(1177,122407096840658888262115334),(1178,1585335794820972573),(1179,66527433310264),(1180,563003283896270877),(1181,188030850195478),(1183,103366643761299),(1184,2028466290842674116885172300431366),(1185,8929215044004330766538),(1186,53331616055328),(1187,4464580496828504932390),(1188,7600495458113886093342),(1189,544988885386985504),(1190,3481959),(1191,76171514204267911373545639),(1192,3357586677029776121878),(1193,8412728729037172129949),(1194,13208904651217364893726),(1195,100617260548153),(1196,1094495670428688586),(1197,3579028681705518579744),(1198,102816485294234),(1199,11585257889863274291250),(1200,3357586662186302021646),(1201,1094478076094898346),(1202,126450683093025),(1203,3579060206902842753046),(1205,101167352135703),(1206,108205613165563492789141574),(1207,120409610993820),(1208,10551929453568162258958),(1209,15033565217),(1210,1022419930287661190),(1211,8965991420966902775942),(1212,563003285842673696),(1213,2028466291749516060052333485178886),(1214,29319402883947322178486294),(1215,1630414672719790161),(1216,139104596893867),(1217,9335174024060367970472),(1218,68917073739262014017216666),(1219,2028478672963555933725056765018140),(1220,1139547611231568050),(1221,9335079445721964536002),(1222,1139513522008596634),(1223,963850593868234838),(1224,6752269527285920596103),(1225,3514721),(1226,3481935),(1227,3449143),(1228,517967838720802866),(1230,101167351095319),(1231,3383643),(1232,1139513522210095258),(1233,83568722632727),(1234,3416379),(1235,8264992611671437213754),(1236,4612208486017445126173),(1237,1134987379708313724),(1238,1089994815687598194),(1239,30226244885683271100694562),(1240,12986944727088460570656),(1241,1139547611231781084),(1242,76472970819346635487969433),(1243,9335079445721964413122),(1244,1139531116141191322),(1245,3357663246472329019406),(1246,8707705472140105195665),(1247,73450729886136376067539078),(1248,109417084888092659004588074),(1250,107214867234971),(1251,14765744323),(1252,1026919682631098536),(1253,162184676409378),(1254,76473745663672971553325268),(1255,16980418780),(1256,1135035763991093344),(1257,3449175),(1258,157785757728790),(1259,3383639),(1260,34088887451680),(1261,3210102807980673679430),(1263,1040432131183337622),(1264,9335079443522806939842),(1265,1711489367120257131),(1266,3416445),(1267,14315123807345938333762),(1268,16980418748),(1269,7600900817820719300686),(1270,133606032556210),(1271,16309330098),(1272,6752183951195412414550),(1273,14430003350),(1274,1139547611231699122),(1275,3383631),(1276,123313975794438577060413468),(1277,3416411),(1278,1425470),(1279,1135040157474242621),(1280,86440483764441098257408014),(1281,68916852234211894783967389),(1282,8929260079443331440723),(1283,138548934582331),(1284,1035930179346415677),(1285,103916131229862),(1286,1094495120404078731),(1287,1612355193964904486),(1288,10552235702191046967310),(1289,2351166),(1290,1053905541636317214),(1291,1089999759597133854),(1292,8634085096041432768608),(1293,8265123215508995563547),(1294,279240221072211982),(1295,1035923583082487942),(1296,1035930179346415643),(1297,4243215057748434214974),(1298,16711983288),(1299,3121214),(1300,842274297670213779),(1301,128651249950750),(1302,193520556695584),(1303,67962582269071984779177599206112215050),(1304,1711436585058926652),(1305,102816753819802),(1306,70730241049204429214081162),(1307,4206308054402073018419),(1308,1139544861848600785),(1309,445884951620042758),(1310,1139539913106481325),(1311,1135043453391888414),(1312,542280003786613252324896956554),(1313,810742502202212376),(1314,1117021357562339383),(1315,13651153631026661179442),(1316,1139547609687875765),(1317,58639802162356030840946826),(1318,1914096368998957126),(1319,108209708004949294739537926),(1320,4462655056206179551408873255616652),(1321,1630371791766306890),(1322,14020088512500852293692),(1323,1117005969499996217),(1324,3121467),(1326,4243165518152533000218),(1327,136351858401432),(1328,136352528539703),(1329,76472970792326687528386754),(1330,8929070911221921120426),(1331,15436898511),(1332,68916815309192502525001883),(1333,9150404814659709632569),(1334,1932107468168159302),(1335,11806195462790361382941),(1336,12765664862997775466522),(1337,14698438810),(1338,9150638968851158327395),(1339,9298086821201158496334),(1340,1139544861848600780),(1341,1094495120404332698),(1342,3449191),(1343,8412728729038447247554),(1344,118211594215559),(1345,8412710711340798935190),(1346,1103507266723184834),(1347,1026944424528675010),(1348,1292583126337929242),(1349,1121521666641985730),(1350,76171477315281164759916679),(1351,1094498968963309715),(1353,1053941280395296874),(1354,1089970077414260850),(1355,1094477526070509718),(1356,11584825526706189361181),(1357,1094477526070542490),(1358,2535600817310735779875735797661730),(1359,123709823721632),(1360,1139547061408858332),(1361,16617114724944771795730637837180223498),(1362,136351656837177),(1363,104576695564619044209549341),(1364,76473561128674390548431036),(1365,7158165463545855164550),(1366,1094498968963555482),(1367,1139544861244612796),(1368,118211594494102),(1369,12618090910408099020822),(1370,995408227322675336),(1371,1585388571379499040),(1372,11437787517865735675935),(1373,120410617782426),(1374,851278746333962378),(1375,86441406115155582617075737),(1376,1094498968359362743),(1377,3022910),(1378,13208337187768711700553),(1379,1540278906819698713),(1380,279240221072236566),(1381,74961702814824861019668632),(1382,3948017612972844769342),(1383,4243030392569445408790),(1384,10551929457416385806361),(1385,11806479191216153165853),(1386,2809918),(1387,391858252256100374),(1388,1932092074401251350),(1389,9335169527061367455956),(1390,9298276039463033012434),(1391,1026944423790395545),(1393,134702725243050),(1394,6490881161593364950576795377664031),(1395,416),(1396,123708816728209),(1397,7018312956572548159039353328746522),(1398,4280162589091381624882),(1399,16617195862012035748447704936427544591),(1400,12322888965331752706122),(1401,222108060123170),(1402,1099011914909311159),(1403,846779546028318867),(1404,1657384043413250121),(1405,1139531114798727325),(1406,73147908171414317876887602),(1407,11585118260681968443421),(1408,471007626116393116615566973361070117437462),(1409,968376736504135827),(1410,7674633752569162375303),(1411,1842027227269840925),(1412,1612355193965133894),(1413,1396146674501828630),(1414,1657384043480358991),(1416,450391852064268298),(1419,927825091356794911),(1420,1896081970489475142),(1421,927840490828922958),(1428,563016481727365219),(1430,1058469622188753101),(1433,1139544860908806301),(1434,828762948898177171),(1436,1585320401323024416),(1437,981870484633411611),(1441,3514711),(1442,1878069771875745852),(1443,1657393389530579024),(1444,626472924144776597936163848386),(1445,8486484121854260568154),(1447,1121530463070388391),(1448,12765709898993713274909),(1449,16309305557),(1450,202324166148200),(1451,103366643630131),(1452,103366642786331),(1454,69518621698681124309262435),(1457,6899906540717149864070),(1459,1139539913106366621),(1460,1139544311555875029),(1461,1139544311555612853),(1462,8265123242997524987979),(1464,25233924197),(1466,119861130453138),(1467,14020088512500852416604),(1468,8966104026352293486731),(1469,76473524199153047258488986),(1470,436892599530864672),(1471,986391685037965469),(1472,1135043461982617789),(1473,1089975025887764626),(1474,8929066404872709161106),(1476,8043744286519219970071),(1477,1058449279075721355),(1479,8929282601297611768013),(1480,114861825377949682839814200),(1482,7707625170971151912696707281289250),(1485,9187505493130475708561),(1486,139104597278893),(1488,130306826453197),(1489,76473745663674071132070082),(1490,1842040973782655010),(1491,1094478076094898330),(1492,13577366647034503503951),(1493,6383294111765278867592),(1497,8929215044004330725581),(1498,846779544618852499),(1499,8412701696994047139994),(1500,76473708738656327737770163),(1502,1504255607157899278),(1504,4206308040108220506130),(1505,1013430876330262673),(1506,30226724537062932370325538),(1507,1094495119531794579),(1508,86441553801713007995387935),(1509,851282596369686674),(1510,1094477525197996179),(1511,1666430276136091730),(1512,1094478076094660755),(1513,13208332681419164295238),(1514,13355924648406880313355),(1515,76472675500278829288685715),(1516,28723388447),(1517,837755302261809179),(1518,76472970792326687394119834),(1519,13651113095330338922551),(1520,1103514961828012178),(1521,109417084843002236905455690),(1523,873796744135131270),(1524,8966135548799832473746),(1525,8486470663288824971398),(1527,1094498968963571890),(1529,73450582456316567458594962),(1530,96218408665131),(1531,8929066404873044705419),(1532,842269348726947979),(1537,13873068559290258481248),(1540,15369437304),(1541,11437499272096421175334),(1542,15369625702),(1543,13872514559911175979064),(1544,1089992620221554834),(1545,13651113095330943262770),(1546,9335174031210079281335),(1549,113259362132049),(1552,235),(1553,1540278906819895327),(1554,1008892086827352125),(1557,927843788289327131),(1559,968389380350853254),(1560,2435231450148756340742),(1562,963853886832238615),(1563,98967590600734),(1564,1008905284121591904),(1565,85768014356507),(1568,824256600088977543),(1569,963872585039691799),(1570,76473487157030168680571050),(1571,1139544861848338604),(1572,1139544861848338603),(1573,130307833036971),(1574,626471110534501579180253347979),(1575,1099011912761753775),(1576,9298276039463032750258),(1577,623996742166819330510323900585),(1578,1441184869798633497),(1579,73450730012249808406995078),(1580,8634062630277010899082),(1581,968374537145409671),(1584,7600878270131204579382),(1585,8486321992267675230262),(1586,1139513522210095274),(1588,788210208870621214),(1589,788223404419457159),(1590,788223404620783751),(1593,3948013103325701980174),(1594,914332989407846546),(1596,981843547941068830),(1597,963870386016215063),(1599,990912328639144093),(1600,9298212923638247186507),(1602,1035926881885814886),(1603,8966144560948835467414),(1604,119857237680263),(1605,76473561155699287719903404),(1607,58639839069350577686372486),(1609,8412728729038447370434),(1610,123159665287320),(1611,1026938926231920775),(1612,8634067138824709456076),(1613,73146875099735434166681735),(1614,102265051635847),(1616,13208386729564038815782),(1618,224308023345251),(1619,8486470661086043488339),(1620,9298194954321929101383),(1621,9187577528183787217063),(1623,1135043460975263849),(1624,215507903242246),(1627,1117021365884239977),(1628,1116991675178483832),(1630,13355924648408021327914),(1631,8080601748622762098766),(1632,981870491076845706),(1633,968375087236792473),(1634,76171477315281164759933111),(1636,13651113095330339184727),(1637,1139540463198101692),(1640,76171477310752275358351477),(1641,56826413437437686706421902),(1643,124806650757288),(1644,8412557571359201657000),(1645,1026919682631073959),(1646,8412526040113757872262),(1647,9150404784419448447030),(1648,9335147001915733975254),(1649,1693419988130259000),(1650,819751347838361654),(1651,1099011914909573335),(1652,1711436585058926621),(1653,309515236545922659105995464738),(1654,68915671624569631903293594),(1655,1094477526137757831),(1656,68915671629080378624761991),(1658,6457018031068129869854),(1660,85222285762590),(1661,63),(1663,6863008500583537827867),(1666,126454038577185),(1667,138555110088899),(1669,122408351372412926619615298),(1671,123315045737123898500644930),(1672,6863017558368784269427),(1673,123314898185690955624579138),(1674,8080601732130087682126),(1675,1914089222441812010),(1682,8412728714190879137937),(1683,8966135553199758000274),(1686,96218677100583),(1687,8634098644228005576842),(1688,767575721133716148941920321551),(1691,13208332681419566997542),(1693,8412728722440572125337),(1694,851283145185796126),(1695,1053955570891857998),(1699,111829881506892948957519927),(1700,9298212975316300472413),(1701,113648177664765879021682744),(1702,10201341985),(1703,981883686357368922),(1704,85772108308513),(1705,9150566947541339070491),(1706,5801279234161369998748403662045216),(1708,1135035762783133774),(1710,58639839069354975732777094),(1711,8965959893569615552647),(1712,1135043461848514770),(1713,9298140900131283918875),(1717,74961665925842512922198041),(1718,9335174031210347692199),(1719,8043618171433854951451),(1725,8486484108109022879815),(1728,1139534415481405600),(1729,7158178974346951868550),(1730,9298276039460415529135),(1731,788223404419457163),(1733,9298212923639857995875),(1734,8412728725739240865937),(1736,119857236893723),(1738,968376736571383955),(1739,102266326073402),(1742,623996742166607659126263726214),(1743,55616380669045303061651592),(1745,8929174493463661822102),(1747,657601420891791393),(1750,1139531116342124698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577741 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17b231cc2e50bb1 0x16bc36045ed8586 0x11d463a84788c83 0x1a162bf80828c93) (w 0x1af667d816514dd 0x9845f3806303f9 0x4f417f46c181d2 0x1a0c3718ac0827b)) (q (w 0x77c0f0856d0376 0x23fc24787ba8d07 0x11e023854c8db7 0x1f52372c1650f75) (w 0x1cb633d84291712 0x1efa3a5c27510dd 0x1c2423c475782ca 0x1fd610484ea8f13))) (q (q (w 0xc1418485471115 0x21161f0842e8ffb 0x17e42dfc4110b7d 0x131439b82c30bda) (w 0xa9415f861e921b 0x221249ec15504e2 0x24f4276846f045a 0x2216270862f040e)) (q (w 0x2ed249ec2ef0069 0x12cc0834969815e 0x270e1e4885c9337 0x12f44eec17909e1) (w 0x24be497815894b7 0xc45f380850ee5 0x6c413481fd1132 0x3d2548ca25102a)))) (q (q (q (w 0x1f5a570c43f08a6 0x117451587d10992 0x2512264ccfb12e6 0x1fec34b880702da) (w 0x33ec57084c9010a 0x14ac018807d018a 0xbd40e382690af6 0x71e22e86968063)) (q (w 0x77c2c080311521 0x84c12f819b043a 0x14fc17a4031843e 0x15fc12f8213043e) (w 0x114c3bd40318062 0x1a5c6d381691102 0x63c0628cfb038e 0x620e3c07d043a))) (q (q (w 0x13262bd857f16ba 0x200c67d836d008d 0x63c0e882b114e6 0x643fd84c903fa) (w 0x9845b1857b0b02 0x71c10e821f0d42 0x1f4c31487dc838f 0x85c44d44c999f6)) (q (w 0x227445488a7114a 0x286650c88d48a7f 0x22dc46a873f0f25 0x1f92548c8c70fba) (w 0x2b863ef87d11752 0x1f42587c4130811 0x113c21544c98992 0x113e27289d30dda))))) (q (q (q (q (w 0x15fc20a80930991 0x87410f83af0b02 0x15ec07880e9018a 0x24e0e38cfb13fa) (w 0x14fc4a286291161 0x15fc54884e5052a 0xebc4fe857b0b02 0x3a406281ff19f6)) (q (w 0x87c04981c701e2 0x316408588ae8127 0x27f40bd85810f5e 0x2a4608187630132) (w 0x10b447d83e91191 0x14fc1d583ad0a96 0x15fc0fe8c5903a2 0x40c54889fd0b02))) (q (q (w 0x1c6437d84ed08ba 0x33ec27289d315ce 0x13ec2ed43ab877e 0x16341df83ab02c2) (w 0x2a4619a8ab28757 0x34fc62c88f31192 0x27f408185810afe 0x23ec45c879515a2)) (q (w 0x19344e983ab0ac2 0x2b0c51284e109ca 0x18a447c43ab99f6 0x27f42c0857f115a) (w 0x3140ff83ab117e 0x3a42ee800d04c2 0x3c45878cfb0056 0xbd4295821d038e)))) (q (q (q (w 0x84c12f8093043e 0x16042bf84c885eb 0x3c406282f513fa 0xe2217ac1c719f6) (w 0x20521c4c4a70972 0x181c16b85eb039e 0xe2454583990c1a 0x28942c18045077a)) (q (w 0xbae16b82ea808b 0x14dc00589b71692 0xe2600686110a72 0x73a175c4b905d5) (w 0xeae1758c470bd6 0x20541d582ab03f9 0xe240228a8b05d6 0x984109821f05ea))) (q (q (w 0xe401585dd001a 0x71c12f8093144a 0x304c464402b9842 0x1162cc83e91196) (w 0x24e015826117f1 0xac03284330e61 0x1aba0e3c02b106a 0x1f541e4825f8912)) (q (w 0x11743e887d70f3a 0xc467d863b05b2 0x314049807d00c6 0x71c0158013000e) (w 0xac00380f5075e 0x1c07a843f043a 0x24e367821d0056 0x4c00386c10c75)))))) (q (q (q (q (q (w 0x27f401581df0126 0xc40fe40f599f6 0xc601581df04c2 0x13240fe807d08b9) (w 0x3d416c873d0afe 0x24c0768261018a 0x27f4018802b03be 0xc6049845319f6)) (q (w 0x7da049c1e308e5 0x15043eb40f583b6 0x76e41788d2838f 0x19d217acc1b0ecd) (w 0x1f5a1c4c1290242 0x16044fe43ab89da 0x285c3518ae6877b 0xef2239c7e10fba))) (q (q (w 0xc601884c999f6 0xbb2295c91b09c9 0x20c430f45379426 0x70c51989c88a73) (w 0x16661b28a528a83 0x13ee0bd83d709f5 0x16361a783510b19 0x171a2f5c93d1439)) (q (w 0x9a2308c4ed133a 0xf840c046a38062 0xce0198d5e8d83 0x1cc61a081eb12d1) (w 0x27b2417cb170fa1 0x2a6c0f5854119ae 0x20c612381c3043e 0x6340c8830f1581)))) (q (q (q (w 0x25a64b18969106b 0x2cc39881e71581 0x2e9a398c00f0682 0x87c133826b1062) (w 0x1b1429289be9063 0x1cc413588310e0e 0x27f2398c21f0012 0x1f424dfccfb0d8a)) (q (w 0xb5c44e88ad1352 0x33744f58cbf0f5a 0x7e40dc858112c6 0x16b428a82490d9e) (w 0x26fc56085a507c2 0x9ac13388310386 0x9b467749a9843e 0x1a2444e8ae5197e))) (q (q (w 0x56432386450d92 0x1eb445687d102ca 0x195408182bd19f6 0x68416b821f05aa) (w 0x19560628cfb077a 0xc4462786f7143d 0xc460ce824b1416 0x2a6c41a81df13f9)) (q (w 0x1bde1de87fa8d93 0x169428a8c4d13f9 0x33ec09082e3137e 0x26a410f83110caa) (w 0x1b243988cfb0dee 0x22aa188c73119f6 0x16b41438169123a 0x313c58d87d10f0e))))) (q (q (q (q (w 0x9b412386cf0b02 0xc440068cef01d2 0x87c67d82bd0caa 0x2b243c342479352) (w 0x31467d85810fa2 0x25a40748ba70206 0x27f44d4824700ce 0x684622424799f6)) (q (w 0x195662585750623 0x1ac53c86e70575 0x129c23c847b09be 0x1b9c53c46c98252) (w 0xc7c2e78aa88def 0x1a8e35182648b9f 0x247618f83f717b9 0x562360c3350d81))) (q (q (w 0xa1c3514137826e 0x12da0dac1b51353 0x12de6c0841b0aca 0x1b8a2b2c06712d1) (w 0x149e5f783ff0a4e 0x2dfa4b4c6d91459 0x17142d149eb85b2 0x1d26191874893db)) (q (w 0x2b42251c0090945 0x5ec25d42e985d2 0x28061728a008977 0x33822e7c3270b9d) (w 0xe841c04a0b8a1e 0xe8618e8c968703 0x29ba50ec00f1469 0xc9c48e4a1f85ca)))) (q (q (q (w 0x7961bd81e4923b 0x1a4a4a8c2e512a1 0x3c5204693830a 0x28d667d84e09467) (w 0x15c22f6c2e50bd9 0xb9437645718caa 0x5ae0b5873e8cab 0x53220bc035082d)) (q (w 0x5dc07e414d860e 0x98e177826281fb 0x11f2396c4230e59 0x2e2c049447d860e) (w 0x1a0617286808127 0x20a18dc31b0b9d 0xc841d045cf8bbe 0x1cfe67d8d548743))) (q (q (w 0x335a413c5df104d 0xd22520c2d705a6 0x192c67143498252 0x9d43e44a6f91aa) (w 0x14c00f82109553 0x190c35582c91587 0x19e417f89710dbe 0x242564c6910c9a)) (q (w 0x35ec4574ad182ee 0x291a26bc4d7076e 0x28640994ae587d2 0x2812099c8d511b2) (w 0x11634f8719008a 0x58e6a881630f19 0x1bb2502c4c50db1 0x358c19f4b0f99f6))))))) (q (q (q (q (q (q (w 0x7c40a3433f8fca 0x1e0413e886e828f 0x2c4e13b802883e3 0x217258ac2d90d1d) (w 0x2c5e3e8889d022e 0x284a14bc117052d 0x88c2d54a1399f6 0x6c43674b1d8806)) (q (w 0x2c8608587a4963f 0x13b2591cc81119d 0x27441194b25819a 0x2c9e460889f11ae) (w 0x23a595c2310421 0x7cc40a4b2f8586 0x2cc64fa81f51366 0x1f8a537ca6f11b5))) (q (q (w 0x1d2c41e4b379552 0x1f7467187e28e97 0x229467188aa967b 0x14ac59e4b3f94ae) (w 0x22ac4a288da9683 0x7d40f989b2969b 0x2d6e13a85a683e7 0x71c4a44b5d919a)) (q (w 0x25260738d9e838f 0x21c25afc4871159 0x281e50387a7059a 0x22720e3ccfb038d) (w 0xcd40c04b5f96be 0x11ec608847e96c3 0x213c06f87dc96c7 0x2dbe2bd89fc96cb)))) (q (q (q (w 0x26225b9c38316f1 0x1afa4c4c0b7016a 0x31845b246bf949a 0x1c5c21581811846) (w 0xf146874a4d8302 0x1a4a5bcc1c9036e 0x2dfe15282a300b2 0x2e1e3bb827d0fc5)) (q (w 0x257a5c5c26d1986 0x176a4afc79d0582 0x4944c24b8d85b2 0x183457485749727) (w 0x15ec1d785db097a 0x1f6c1484b97971a 0x23420b4b998f9e 0x1f5404c87d307d2))) (q (q (w 0x12cc26089191242 0x2c545eb87e10902 0x15ec3ed8009017a 0xa345a040bd8f9e) (w 0x107c04d85ad04da 0x31b40d98b05188e 0x2f434b857f0112 0x1cf416c84ef0af6)) (q (w 0x1243e787db006a 0x5840cd8b971732 0x189c68989368137 0x16e44f28a31092a) (w 0x1f7c0478ae70b76 0x1f643e187cd006a 0x9b414687e30af6 0x15fc3ee40bd8fca))))) (q (q (q (q (w 0x252406287d30c52 0x12401a80bd1b3e 0x2343e8873d0fae 0x224042869705f6) (w 0x16041ac83dc817b 0x2f404c8091073e 0x2f60b080490136 0x1e740cdca2719d1)) (q (w 0x64c69287df0902 0x1f3c3ed80350af6 0x26e05e809b0fca 0x12ec1398a8708ad) (w 0x35740ff80ab0f92 0x1ddc3ed8035056e 0x1f3c2ed811d001e 0x363404c400f8012))) (q (q (w 0x964062812b03f6 0x1f2413984e5132e 0xd40d481b1038a 0x2ae3bb8d3d0fb6) (w 0x285c04289770b49 0x7442678c6d03fa 0x23c11986fb0b5a 0x1f7c3e780350ce2)) (q (w 0x28ac3e887dd0faa 0x1b142c0857f1726 0x18a205ec7cf0fb6 0x1f520e2c7d30256) (w 0x2ac05e41fb8466 0xebc2ed8d3d0af6 0x58415e8b8d0fca 0x1f3c3ed8b9a8157)))) (q (q (q (w 0x1f2413b8832817b 0x1f42146c0350372 0x7445c98a2b03f6 0x1f8c14681fd0b02) (w 0x3c34b8089017a 0x1f3c3ed803502c2 0x13bc3ee87df0eee 0x3e1d787e50156)) (q (w 0x16b43f1827d0051 0xebc25e8b33017a 0x15fc3bb8035001e 0x28c2007c5db0af6) (w 0x1f7c24080ab944e 0x1f6c01a857b0326 0xa443f282cd0f9e 0x1cf43ce87cf0fb6))) (q (q (w 0x26c00740bd801e 0x114453f84f08137 0x31417e825683f7 0x139402089970202) (w 0x86411f87c90d2e 0xd40b081ff0426 0x16043e840bf817e 0x1f543ef80350466)) (q (w 0xad415b81d1024a 0x15ec3f28a2b017e 0x2f404d8d3d09de 0x33d42b940bf801e) (w 0x76403a81f715ee 0x58427780bf186e 0x2f404d8d3d0af6 0x74463c8046817f)))))) (q (q (q (q (q (w 0x9145718a1713d6 0x311c2e687d10fba 0xd436285810afe 0x34f42bd87df0342) (w 0x2240208baa8203 0x30dc57b869703ef 0x34f405f84ef0202 0x584007809b017a)) (q (w 0x26e01a81c4801f 0x2fe25e8a9f1509 0x1f7a080cae9150d 0x1e7424080350336) (w 0x1f3c4db87e512a6 0xb34302419b8fb6 0xd45b7819a838b 0x2f605e89fc8337))) (q (q (w 0x8fe3ed81650f6d 0xed2146c30b09b1 0x13d4584430b86da 0x33ec2624359866a) (w 0x1edc3d589b6873f 0x282c47443dd897a 0x66c0b283dc882f 0x115e59d8d6e883f)) (q (w 0xa5a25dc2c10f59 0x9b430844c187d2 0x233419a8b088ae7 0x5943d545cd918e) (w 0x252667d84e69233 0x25ea505c85f09d9 0x13dc3354a178102 0x2a16139878a944f)))) (q (q (q (w 0x211a26bc13b09ad 0x157c5aa4b0599fe 0x1f8438b8ab2962b 0x7843674ab38faa) (w 0x17345a588c883c3 0x22a22e6c8af1196 0x2bb644d889d15da 0x25563f1871712a9)) (q (w 0x2d2417484550f15 0x2a2a22ac8af10fa 0x18b40ff845515fa 0xb3c3e9445589ce) (w 0x33ec57389fb08aa 0xef45764455874e 0x10fc67d81ff08aa 0x2e742d682eb0346))) (q (q (w 0xad415c8103147a 0x115616b860d03de 0x68c22a89c71515 0x2e740d086bb05d6) (w 0x774049838488ab 0x129c16b82eb0ad6 0x17c07a409388aa 0x76415c812d05ae)) (q (w 0x12f416b858315ee 0x13240498455094e 0xae449f812c80bf 0x22bc1ac88c681eb) (w 0x17321c2c8cd1192 0x13944fd8a7d15d6 0x98401d8cab15ce 0x12042c181fd19a6))))) (q (q (q (q (w 0xae40318103056a 0x24fc20580f519f6 0x17c2ff81ef096a 0x12f425380930992) (w 0x2a0a031c2d708aa 0x2974276889b018a 0x1eb444e88a902ca 0x40c67d80630fa2)) (q (w 0x7bc49f82b90816 0xb5c17581a300be 0x129c25a84bd0902 0x1a7a02fc4c908aa) (w 0x33ec1f48a5d16b2 0x11542d6848105ae 0x18e02f857f1052 0x20a4049ccfb14b9))) (q (q (w 0x18c4c082b90206 0x17c2bf848105ae 0x17c2bf883708aa 0x17c2bf84a71056) (w 0x2094543406388aa 0x68c02f857f00c6 0x129c096405f85d6 0x1cc40f7860d097a)) (q (w 0x17c4b18067174e 0x2462b405f85ae 0x3d613e877480c7 0x7cc0fa8c1505bd) (w 0x13d443441f396d6 0x318c42842eb90d6 0x115635883b88817 0x10ba25ac45114fd)))) (q (q (q (w 0x160e1f4856b822e 0x20ca2e6c56111f1 0x300c46a45ff84fa 0x1aee26287270bb2) (w 0x20a646b8a1917c5 0x22e43ef82e90f29 0x23e416687b89057 0x239c66488b2915f)) (q (w 0x22ce28685071186 0x1d943b88ae50ee5 0x28f651f8b3c9303 0x1f7a022c0450ce1) (w 0x29fe3ee87d5042e 0x2b963cc81690fc5 0x1d0a575cb430855 0x326a488c5a71222))) (q (q (w 0x358c55f4aed8012 0xb7a57ec79b0fca 0x20c216fc60b173a 0x2b0469380b70166) (w 0x2343674b3b843e 0x64c1d18ade811b 0x1abc2c485ec9683 0x2d6667d802896ab)) (q (w 0x25345cbccfb09d1 0xd342c286409733 0x189a1a6c4c50db2 0x16ca5cec5f9046e) (w 0x2e742b087c70462 0x17842998d0f1a16 0x1ea43cf87b50d6e 0x1cdc39384910b5e)))))))) (q (q (q (q (q (q (q (w 0x16ce2728295098a 0x1efc2d984690f7d 0xd3439045b38f66 0x16bc3d985b3098a) (w 0x2cb4490434d8f7e 0xf9c1f287b10f5e 0x1bac27b866b07c2 0x190411b87c70c4e)) (q (w 0x1ed43d587b70c0a 0x248c3dd87a90f3e 0x17942f080f50b5e 0xd3429585af0d6e) (w 0x64c3a942378f7e 0x8dc24087ab0f6e 0x3d42344237869a 0x1aaa07ac7bf046e))) (q (q (w 0x34ec278423784ea 0x339c38482b8869b 0x14ae1ff847917d2 0x27b42d284031795) (w 0x169c3b944038b8a 0x100e20181f48b67 0x250437485b5144d 0x19061b7836d0c46)) (q (w 0x6140c48cbd101d 0x235c146889e8e13 0x1ebe391890c8e43 0x152430a86270b22) (w 0x1bd437f8561058a 0xb0c04784e10c5e 0x189c3d742c585ca 0x53c12b459185ca)))) (q (q (q (w 0x9bc10085a70b8e 0xb9427086790d22 0x45c24e47af8586 0x8240ab83cd15fe) (w 0x189c2c886d50d3a 0xb0c17284e10c5e 0x1f1e3d785ed0722 0x15141d9857d1155)) (q (w 0x7421445458d62 0xdd41f88623076e 0x166c5298461014e 0xd4429788f70a8a) (w 0x23ac44988170d3a 0x1bfc2738b430d62 0x104433887190dea 0x17b417282c3011e))) (q (q (w 0x1aa443781d30ac2 0x13d429a40a78d72 0x162c05383130726 0x189c2f686f50dfe) (w 0x2bcc43785610b22 0x1f8a053c8eb102e 0x55c05385530f8e 0x205c16285910412)) (q (w 0x138431788eb1126 0xb94161808f0822 0x21bc47e85610bda 0x29c3d787e2814f) (w 0xb644b140a790de 0x88422286d6858b 0x1dc2110c9010dc6 0x88611083138112))))) (q (q (q (q (w 0x64c56881610281 0x10455a80910c1a 0xe8421d83290ee2 0x7ac0f781ed14be) (w 0x2a5c0ff81fd03d2 0x6e40788c5b04d2 0x2464768895000e 0x22ac0a0c2971199)) (q (w 0x24542c08bef0152 0xbfc41c81ff0462 0x26944fd8689054a 0x240447586470c8a) (w 0x33ec3f186e3049a 0xffc0a041ed91fa 0x1a045f586cd07c2 0x1f8c45589fd0122))) (q (q (w 0x50603e88fd19f6 0x5040f7c5811071 0x7b40ad8159018a 0x50667d87e30b1e) (w 0x171c102820b0485 0x224c40b81411202 0x1dc20a0c7e311d6 0x1efc34288db0202)) (q (w 0x7b647688950582 0xffc5568dad15b9 0x42408b87bf119a 0x88404843758206) (w 0xdd40a0858f03da 0x159a048c7e30dc6 0x322a0a0c5870b12 0xf6c05f807900ea)))) (q (q (q (w 0x1d625e84f115d2 0x33ec24583e31599 0x2fe067862880f3 0x176424183c50d39) (w 0x139c4c989b10dda 0x13b4051842e83db 0x88627386cd0222 0xd9424086950769)) (q (w 0x11d21bac47f08f2 0x19141b286d9156e 0xdd4081815b0d66 0xe8667d894486eb) (w 0x20da1dbc57b106d 0xa7412b43e38afe 0x138433c80cd09da 0x13144b488a887e3))) (q (q (w 0x51441b8cfb0b02 0x40c27687e0888b 0x14d6062814519f6 0xaec1308d870edd) (w 0x14d441b81df17ee 0x151613989d88a6b 0x2bc4488be70575 0x28c22b3c5350d42)) (q (w 0xb64481856108ca 0x1cdc15e810b0f7a 0x33ec27486ff098a 0x129c518890288cb) (w 0x119446584790902 0x18b439b87e102b2 0x51467d84e7098a 0x2cc1db88fb018a)))))) (q (q (q (q (q (w 0x323c15e856703a2 0x224429a86a1015e 0x2ce41b844511b2 0x223c0ae8ac302b1) (w 0xac2ea446599f6 0x7646248be1048a 0x2402122c2b70572 0x2a5413e8853036a)) (q (w 0xb4c16b89d918aa 0xa443cb8245057a 0x20dc44888e90ede 0x13143448009000e) (w 0x1f8406284ed0206 0x111446c80b319f6 0x1e5a122c145076e 0x9d413e885301d2))) (q (q (w 0x232c1b280c88a6b 0x224447482330a96 0x240c2b088a919f6 0xac15d456791f6) (w 0x1c2b381d1170a 0x40c57386fb0012 0x2cc3f080c509da 0xedc67d844511b2)) (q (w 0x20dc2c08245028a 0x240429a88268057 0x2cc122857f0056 0x1262015c83719f6) (w 0x24545bf40b38792 0x14d61448266848b 0x224447489ad00e9 0x76402f83108acf)))) (q (q (q (w 0x17540d889a88d2b 0x311c15a8ae319b2 0x20dc4488a4a8d43 0x92422c85d48d53) (w 0x23a435081df0d52 0x95a124cc47106e 0x214c1ab80cd08ca 0xac3f086950492)) (q (w 0x1ef443682c10592 0x1dbc14885670f2e 0x139427389970c5a 0x23a44738813076e) (w 0xaf441b8cfb1122 0xfac06b8b008057 0x97e0b9825e8493 0x2e94047823913b1))) (q (q (w 0x33ec2ec42c98c4e 0x9a40dc85ce88b3 0x6ec2e744658afe 0x4ec2ad41bb8372) (w 0x151667d85448277 0x13b44ec829d08dd 0x26dc4a989fe8ab7 0x111446c889111d2)) (q (w 0x24042ff87968acf 0x22444748a8b15be 0x23d422288d919f6 0x160441b45ff87c6) (w 0xae01589d88d43 0xaa354c27d0059 0x111446c814519f6 0x1dbc14887968057))))) (q (q (q (q (w 0x236444888e904fa 0x2fc3f046b3888a 0x24043cb843f1176 0xac3b786b30522) (w 0x111446c889111d2 0x23d435088a919f6 0x64c3cb402b87c6 0x2404413827d0ede)) (q (w 0x111446c889111d2 0x2fe67d83e30056 0x1c8c51885bf011d 0x239c40982c905ee) (w 0x1cdc0158903028a 0x177c13c8cfb098a 0x2b4c4d687bc87c7 0x2fc229879707c6))) (q (q (w 0x13141db868911f6 0x111446c814519f6 0x2364278802b1206 0x15ec47d40bf888a) (w 0xc7439b85671462 0x2fc24085ff098a 0xac481883719f6 0x17fc1ec876e8057)) (q (w 0xae015844511b2 0xf8423d83650541 0xae205fcdad0966 0xd940e8847b13c6) (w 0x5162b08a530a92 0x1df21dbc4c90f0d 0x15fc3be43d98af6 0x11162d7808e87c7)))) (q (q (q (w 0x1adc1e382391539 0x1e0c3bc8553126e 0x1e14543838b0f1e 0xf641db87950f22) (w 0x1e4c21f87990a5a 0xab4306455387c6 0x1d4457482de8acf 0x1f142d68af516d6)) (q (w 0x1e6c4db89370d6e 0x1e14543843d0aa6 0x14b41ec86e30f22 0xf8c3c9843f0f32) (w 0xcbc4d742df99f6 0x29f411c85b11612 0x33ec27289370d6e 0xe2c3c787830ef2))) (q (q (w 0xedc3c88785150e 0x13d421f87990a5a 0xf8c3c982df0056 0x178a16fc3d90f2a) (w 0x13d426743b785fa 0x120c24289e687b3 0x12166a6878c87c7 0x1f5a2a9cbef0055)) (q (w 0xb7a01ac0350bb2 0x17fe09585bf819a 0xaa350c4a708f1 0x129c4e345ab8b56) (w 0x81e10382a28d67 0x1c523b7c0df006d 0x16fc61a41e583ca 0x1c5669287708b7f))))))) (q (q (q (q (q (q (w 0x1df647e8c731199 0x182667386090f11 0x3cc2d684410d75 0x1aee3628c2f0b46) (w 0x42c46d81010f7d 0xf84566842f07c6 0x20419786170d76 0x224c3be813b0ee2)) (q (w 0x2254476881711d6 0x23f41b6822111ee 0x139c36688cd1156 0x1aee42a82ef0af6) (w 0x1dc40c981010995 0x18b435d83c911b6 0x1824466802509ce 0x1b14455889511da))) (q (q (w 0x285a265c85505de 0x1174304c3c70786 0x23341b685fd0e4a 0xcd447e881711d6) (w 0x139c1f08ad88d77 0xf24268477d95ba 0x2ab43be86c911b6 0x22f406f83350d76)) (q (w 0x23dc45582ef0996 0x257415d8bcd0b02 0x1c15c8a9b10aa 0x1f8c2bd86c5009e) (w 0x1d5c38a820e85df 0x2b943f1889511da 0x5a44ec42ef85de 0xaf43cc87c50997)))) (q (q (q (w 0x134642a893d0fc6 0x138433c8d3108b9 0xc4e18981fc8d77 0x37c45e84411699) (w 0x24f43f185810d76 0xaec0ff84d110aa 0x32e2268ca9b0572 0x1d5c16a877118da)) (q (w 0x1f8c15c895d09a2 0x225415d82ef12ee 0x2e0c0dc831285df 0xc4e15c800905de) (w 0xf62268c58117d5 0x22f235dc4e90dfe 0x22545f3821709a2 0x23dc18986d70172))) (q (q (w 0x139414a82ef0056 0x316446644d183fe 0x1b5c05c88fd09a2 0xb9c2bd85810626) (w 0xc4c36b821d10aa 0x1aec2bd88fc8173 0x23342c088ab120a 0x1d5c040896089a3)) (q (w 0x166c1f78c310fc6 0x15ec47e84f5197a 0x1bfc26882d90f7e 0x233427284e9052a) (w 0x13c45582991126 0xac0ff8cfb0572 0x2e417788f70b02 0x1a8434288da89a3))))) (q (q (q (q (w 0x28c407d8a528d77 0x166c1f086bb120a 0x13a414a87370dfe 0x23f427a84e5098a) (w 0x2fdc15e84d10af6 0xc4c05c8cfb0572 0xbbc01588f703fe 0x2b342fa866a8173)) (q (w 0x33ec27486ff0a8e 0x2f4c09d40fb86da 0x30c433283390cc6 0x29f41b6804703aa) (w 0x2e415d42ef89ca 0xc4e5e6802a8173 0x176a031c0630055 0x17d639e84d188a6))) (q (q (w 0x1f2a331c2fd126d 0x7ec30982c7017a 0x1f3c14883db0fca 0x8fc0b08cfb0f3a) (w 0x176c39e844b01ca 0xb1e2998662817b 0xbf431385bb0051 0xbec5ca848b0d3a)) (q (w 0x1ed42628737058e 0x184c0b2879f0f52 0xf6c31a838b03f6 0x1d5c48c829115be) (w 0x58467d844b017a 0x1cf42ed80e5047e 0x33ec27640298bea 0x7ee2b989d8817b)))) (q (q (q (w 0x25ca0bac1750909 0x5a43a8423f801e 0x7fc34f42fb8eaa 0xfa42d7866a8897) (w 0x45c16182a4890b 0x92608882488beb 0x2dfa309c2d119ad 0xaa331c20904de)) (q (w 0x163c11543ff87fe 0x86e10d802a8457 0xaa2d2c5a50055 0x16a401545a38b46) (w 0x13f627e802a8b53 0x8a2332c9770055 0x171401542298b1e 0x172e2e5802a8b8b))) (q (q (w 0xaa1fcc3f90055 0x163c20443fd87fa 0x1016202802a8813 0xaa2cfc59f0055) (w 0x88c015421f843e 0x1aee53d802a8447 0xaa0dfc58f037d 0x2ab401546c99582)) (q (w 0x1df656e802a8e2b 0xaa3c4c9b30055 0x1d240154797952e 0x1ea62c78ada8e93) (w 0xaa3d7cb690055 0x1ccc01546e18dc2 0x1b1e2c786c68e67 0x250a3decba30055)))))) (q (q (q (q (q (w 0x1e8401547c78b1e 0x1f865e3802a8f43 0x2e3a409cb7b0055 0x163c55048378b1e) (w 0x214e5a9802a9073 0xaa064c58f0191 0x163c39a486d97e6 0x223e60a802a8e6b)) (q (w 0x2fda1b1c3630055 0x73401548918b1e 0x11c62c78470839b 0xaa454cbd10055) (w 0x313c01548bb93ea 0x2366662802a9197 0xaa473cc510055 0x33bc01548e999ce))) (q (q (w 0x23ee2c78cd091eb 0xaa480caf50055 0x15b4015490392c6 0x2436629802a8adb) (w 0x175249ecd070055 0x283401545d58b1e 0x1b0e361802a9283 0xaa1aec35d0055)) (q (w 0x15440154943990e 0x7d60fa802a8aa3 0xaa4b0cb6b0055 0x163c4a749639a4e) (w 0x175e2eb802a929f 0x29921eac3d50055 0x163c41349698b1e 0x25de6b6802a904f)))) (q (q (q (w 0xaa33ec58f0cf9 0x2a3c01549a99b0a 0xe062c78380935b 0x368a0e5c58f0395) (w 0x163c1b049b18b1e 0x26ce546802a86c3 0xaa4f1cd9d0055 0x242401549f5989a)) (q (w 0x1c1e383802a9213 0xaa012c0250055 0x1a3c01546f98df2 0x25664ac802a8d1f) (w 0xaa033c0670055 0x131c01547138e26 0x27fe2c78b82898f 0xaa19ec33d0055))) (q (q (w 0x163c20a4a0d9536 0x27364e6802a882b 0x2f824f6c9ed0055 0x1a0c0154a178b1e) (w 0x289e5d3802a8d07 0x2eca167c58f059d 0x163c2b84a5f8b1e 0x91e123802a8ae3)) (q (w 0xaa29fc58f0a7d 0x20c40154835906a 0x15962b2802a9063 0xcea532c58f1709) (w 0x163c25b433b8b1e 0x4ce2c78132896f 0x11ca293c5270055 0x1cc401544738b1e))))) (q (q (q (q (w 0xce019802a8e63 0xc424f7c9ef0055 0x163c5b143118b1e 0x26264c4802a94f7) (w 0xaa546cb310055 0x2c740154a8f96e6 0x2a5e2c78ab2952b 0xaa201c4030055)) (q (w 0x24401542c5858a 0x1162c780448123 0x2bb2459c58f1165 0x163c09f4a9b8b1e) (w 0x2a766b0802a827f 0xaa0f9c1f30055 0x14ac0154aa19676 0x163e2c786948a57))) (q (q (w 0x64a014c0290055 0x10c0e7402b896a 0x1a5627a8cbc896b 0x22a645483470571) (w 0xa3667d848f0519 0x345a556c3ff18b1 0x229c559c4e909ea 0x152255accfb114a)) (q (w 0x13a437f82331696 0x21441198842956f 0x21ac30c88689583 0x2b462968ca09587) (w 0x21720cec19d1305 0x1bb24c1c863128a 0x5c43764ad982e6 0x111c21f877f1092)))) (q (q (q (w 0x21220b8c7a50902 0x2104426898b0182 0x21344c5884902e6 0x71442b40c19082) (w 0x12040b888550182 0x110442440c18f4a 0x1e9423489390f8a 0x210a0b8c8550cb2)) (q (w 0x21240e2c9450b02 0x1f240b286590882 0x1f14016498b8f4a 0x5940b888571316) (w 0x196406087a510aa 0x19640e240c18f92 0x21243e4844702c6 0x19644fe80c1087e))) (q (q (w 0x58e0b989388183 0x15f43e3840b12fd 0x21044268b49063e 0x13a437f885114be) (w 0x252c13d8bc482e3 0x210c2bc817110aa 0x1fac42581b7145a 0x12040608659107e)) (q (w 0x1e9424488470926 0x1e940b98659140a 0x5c63d2865915b2 0x21340e2c2910eb1) (w 0x4ac0b888491082 0xdc2738b430bee 0x124e32c80c1108e 0x25fe23a84130f8d))))))))) (q (q (q (q (q (q (q (q (w 0x1aa41c08adf0efd 0x210442688551072 0x212425380c10cb2 0x4aa354c49302e2) (w 0x5c4424898b88a6 0x5bc3544a058182 0xe0456f877f0f4a 0x124c06084a71072)) (q (w 0x210442681711092 0x213a502ca050d53 0x1c3c4218629053e 0x129c4bf8a050d52) (w 0x21340b888490926 0x5c606080370cb2 0x11e408184ed0f91 0x1dfc0b7842b07c2))) (q (q (w 0x210454584a508a6 0x2d0c2fb8847109a 0x30401b865909ce 0x58c42444938f4a) (w 0x215c3d2849302c7 0x1e92249c65902e2 0x124c4c5885702c6 0x30632c80c102e2)) (q (w 0xb3413d849b14a9 0x1cdc3d2883f0fd6 0x11a466f84c50e4e 0x5c442b80c110aa) (w 0xf2c27b40c18cb2 0x187c3298617045a 0x19ac28c85ef0586 0x1fac4258427148e)))) (q (q (q (w 0x18bc2728295107e 0x131439385e109c2 0x374234827b0b5e 0x2cbc41e416381ae) (w 0x20dc1f08c7f10a2 0xdc32c872d0302 0x261c5d286048797 0x17dc21583e50d3a)) (q (w 0xe2c1e5835102c6 0x114456f803712a6 0x20fc3f5884b0882 0x3040978841109a) (w 0x139c5a187c909c6 0x16bc26287270bc2 0x177c23487c50cb2 0x2e6c3ac41638cb2))) (q (q (w 0x2104426816310aa 0x40c17441638182 0x17dc1f0884708f2 0x139c3168b43158e) (w 0x1f2401b8c7b19f6 0x58c42b877f097a 0x4043ac43518182 0x304420884d06a2)) (q (w 0x21340b18857038a 0x2b542fb40c19082 0x56c02b8a7082c7 0xd3c1f18617022a) (w 0x35c06e85d90dda 0x139c366862d02c6 0x1dfc0b487c8838b 0x1e940b287c886a3))))) (q (q (q (q (w 0xf2c69286568797 0x2b7a1e5c84d1082 0xf2c3ac43e380ee 0xf842d1435186a2) (w 0xa9e3e282a68797 0xa7c32c84c50e4e 0x21045cd8d250cb2 0x4ac4a84427909a)) (q (w 0x1d62234c3510f92 0xdec4ac4427884e 0x126e5a2868a8927 0xb6452d839d0c19) (w 0x13b624386ae89c3 0x95227bc3dd0c1d 0x2202011c2570046 0x95600680131b4e))) (q (q (w 0x59e40381670d4d 0x14662ed84bd075d 0x1cf428c8451083d 0x14664ea815c883f) (w 0x12bc2bb8921054d 0x1b7448d8841109a 0xa9e1a884810392 0x154c38380b11285)) (q (w 0x1f1407f40b190da 0x204454388551092 0x16b442083511242 0x2aec371884d11d2) (w 0x3fe1ff84790902 0x12945d085671575 0xffc21f8a870efa 0x4da252c8530aa6)))) (q (q (q (w 0x1f241a887c519f6 0x212406289ed10aa 0x3ac0818841094a 0x2c423c8129039a) (w 0x4de1ff8435109a 0x215c67d892f1269 0x1e9408187c9026e 0x3141a88c7f08f2)) (q (w 0x129442483ff086a 0x4de420884d0162 0xffc4208abb1021 0x2543ac4567909a) (w 0x31403e8435005e 0x1f241a8815902b6 0x72436c864519f6 0x13340e6839b0746))) (q (q (w 0x159c08181250252 0x2c41ff83510efa 0x1b8424084e3109a 0x14a4495884e805f) (w 0xd7c1a188551236 0x7244f089ed0dba 0x2a042528849005e 0x21041a88129039a)) (q (w 0x16b442680b107fe 0x3fa017c48111d2 0x2a0401c8529054e 0x2124426894306ba) (w 0x1b842b3877d094e 0x2504295403987fe 0x88c2b380390fda 0xbc42680b10aa6)))))) (q (q (q (q (q (w 0x210c5be8848805f 0xcac0e68345094a 0x11e409b83650252 0xd44058802f12b2) (w 0xbe1ff884d1082 0xbe01786c5103d 0x2134420802b0eb1 0x20f41a886388073)) (q (w 0xe442440958792 0xe6017812b012a 0x2561f284110cd5 0x251207fc3531589) (w 0x21242c0884306a2 0x30632c881f0182 0x212209bccfb164d 0x7361a88843128a))) (q (q (w 0x2312153c36d1199 0x129c4e7434382c6 0xd4e2b08ab2868b 0x16042408acd1145) (w 0xd762bd88e5139e 0xb0c16084f711e1 0x144c28a8321057a 0x17dc48088668643)) (q (w 0x143c32289d70e86 0xd0c480435f8a2a 0x1a2417f832110ce 0x1ffc0b480cf06be) (w 0x289421f879104da 0x33ec28a850f08a6 0x68c0cf8c37118a 0x13d42424343834a)))) (q (q (q (w 0x15ec1ae88e5103a 0xfa40d1819f034a 0x27f428785151202 0xd0c47688c519f6) (w 0x6940d187ff190a 0x273c478435d833e 0x15ec47284f5090a 0x33ec52e848113fa)) (q (w 0x1ffc4338117190a 0xd7e0cf81a50346 0x1edc2408179028d 0x2b45a8846b016e) (w 0x20743c883e1080e 0x7fc20b82e90b52 0x171c1af89fb0c5a 0xc8408b867109ce))) (q (q (w 0x143c3ff835d10ce 0x231467d83270a2a 0x68c1a188ed186e 0x1692056c1a5033e) (w 0x111447240b783fe 0x179c13e8790828f 0xd0c476852d0882 0x3214272891b015a)) (q (w 0x33ec0d2819f0346 0xfea056ccfb053e 0x29ac12c829f8882 0x68c0d2819f087e) (w 0x29aa12cc84d19f6 0x67c0d2826d144a 0x114c04343438346 0xd7633c8a34810f))))) (q (q (q (q (w 0x22d21afc83b11c1 0xd0c1ae864304b2 0x228a12cc0ad109a 0x14a46428335077a) (w 0x6941f4842d0656 0x14440d1819f0a1e 0x143c3d089d30352 0x37c46283270a2a)) (q (w 0x67c0d281a30ffe 0x2b44268cfb09ca 0x966056829f04b2 0x143c12c80b704ad) (w 0x2b442683430a2a 0x338c1af40b799f6 0x67c1a180b711f6 0x139448d81a3034a))) (q (q (w 0x2b404388ed19f6 0xaf420f89d8816f 0x33ec4e789e9097a 0x265c05b80ad0686) (w 0x2b63ed8cfb09ca 0x33ec433832113b1 0x10fc4768275016f 0x330c200822a84af)) (q (w 0x9f4240879108f2 0x33ec4ec860504da 0x1454474843f11da 0x207443383210a1e) (w 0x68c0cf80ad068a 0x40c2b94259834a 0x30dc67d825913b2 0x6940cf88670642)))) (q (q (q (w 0x15ec0a342598346 0x33ec21f88ed13fa 0x14544748345103a 0x67c0d2850f015a) (w 0xf8422541478346 0x12a40928c7f056e 0x51c15e82cd0f6e 0x9641a2881d11f6)) (q (w 0x33ec0d181a5033e 0x2b428a88e9087e 0xe1c08341478a1e 0x15ec2778c0d0952) (w 0x246c4fe8ce30f6e 0x276427282bd059a 0xd0c4768cfb064a 0xd1421f88fb103a))) (q (q (w 0x23a40a3884d04ae 0x69428780ad0a2a 0x2da0a3c1a3033e 0x276205bc24d0686) (w 0x2d5c237425799f6 0x1edc0928c3701be 0x207412b82bd059a 0x9341a180b7068a)) (q (w 0x51c3ff80ad19f6 0x2de0cf81a50346 0x1bec3db81250289 0x27643388737059a) (w 0x321447284f5098a 0x207467d857f0af6 0x145448080ad068a 0x69405b884d0a1e))))))) (q (q (q (q (q (q (w 0x33ec4fe81a3033e 0xc9c2a7840884b3 0xd762548c7e853f 0xc942648b6f0d8d) (w 0x143c28a8901064e 0x15ec05588e486bf 0xb341af848113fa 0x9b414f835d0f6e)) (q (w 0x24041a2881d04b2 0x2b467d85150a1e 0x67c0d281a3028e 0x228a12cc0b7109a) (w 0x283c19a829f8b02 0x29f468881a91812 0x32144ec84e504da 0x2dc4268cfb0afe))) (q (q (w 0x51c3ff88670642 0x9640cf81a50346 0x127205bccfb13fa 0x23c36a83910b72) (w 0x2bfc3138b470156 0x30dc13d852d11ca 0x26943158c090af6 0x276433884e904da)) (q (w 0x7fc4fe857f190a 0x2dc20b89ef103a 0x51c12c88670642 0x6940cf88090a0a) (w 0x117c2718cfb0346 0x16041c340b7815a 0x11ec3db814900c2 0x58419284810262)))) (q (q (q (w 0xc842f685c70206 0x27bc43382e103fe 0x2dc28a850f1202 0xd1440e88e50ac2) (w 0x2b40d281a3033e 0x12a467487b680c3 0x239403086c70902 0xc9c19285810af6)) (q (w 0x207467d867113ca 0x6940d1819f068a 0x16bc35b4061815a 0x1aac3ed413199f6) (w 0x13944cb89ef03fe 0x21c4768131109a 0x207467d80610686 0x68c3ff80ad068a))) (q (q (w 0x2382030c19f034a 0xeda030c0610afe 0x23b42bf8c850a5a 0x184474843f11f6) (w 0x145428784e51236 0x33ec0d181a5033e 0x27f40568345016e 0x9d44a5406199f6)) (q (w 0x2b603081da810f 0x20c05bc0f11535 0x1844a288d2828f 0x27f4056829f19f6) (w 0x30c0a5406199f6 0x271425489c6815b 0x1843598290833f 0x3145088cf88347))))) (q (q (q (q (w 0x369c40341a580fa 0x1d0c08b8a8883b7 0xa7e67d8ad684b3 0x2aa459e42e187c2) (w 0x9b413243218fc6 0xc9e0308328864b 0x26da194c0611369 0x184490434380c2)) (q (w 0xd7e03089e0868b 0x2a2a1cdc061150d 0x18456f43a380c2 0x560308014877b) (w 0x2a008c0610021 0x184408400b80c2 0x101e0308b4887f7 0x17a2204c0610f79))) (q (q (w 0x184226441780c2 0x32603080c88897 0x298a226c0611029 0x1841ed449d80c2) (w 0x12960308cd887b7 0x33c2262c06119d9 0x18454144ef80c2 0x1416030894289ef)) (q (w 0x34920c9c0610325 0x184534450f80c2 0x144e03089c88a23 0x2eda038c06100e1) (w 0x184484451580c2 0x131e03084c68a53 0xa2a295c06112a5 0x184501428b80c2)))) (q (q (q (w 0xa4603082908acf 0x13ea1e8c06107a1 0x1845cd44fb80c2 0x15de0308cda8ae7) (w 0x26122a0c0610a81 0x18425b45a980c2 0x16e60308a8c896f 0x4022f4c0611725)) (q (w 0x1841a6410180c2 0x1d60308074869b 0xaa2f7c0611681 0x1844fa402b80c2) (w 0xf8e03083e28c73 0x324a058c0610161 0x2ae415b406180c2 0xe52329c2bd05f2))) (q (q (w 0x23c05589d90822 0xa0c27786a2872b 0xc142b546578342 0x208a2b5c7cd060e) (w 0x1b342b546598b02 0x1ff22b5ccfb09ce 0x146c1d985850af6 0x13a453e89950dfe)) (q (w 0xc24182830309ca 0x196443988871046 0x15fc41142e785ce 0x1e0a173c2e709d3) (w 0x1d742f3829104fa 0x1bec3938a53112e 0x2c2429686ef121e 0xc2418083050606)))))) (q (q (q (q (q (w 0x1e242af87fc8603 0xc145298897094e 0x146a2c2c88b0612 0xecc18483030b16) (w 0x1bf43808a7d0d62 0x224c2c088730b0a 0xc14181888b0602 0x208c2bd84e9110e)) (q (w 0xc0c1e489da8603 0x161643b8307060a 0x1f32203c4ab080d 0x27dc36c83c91252) (w 0xc14180887f120e 0x196443943018606 0x1b1446c43018602 0xf240ba895a8957))) (q (q (w 0xc0c3a3843f10fe 0x20fc123821f060a 0x1b14411417585ce 0x20fc18081751542) (w 0x1704418417585ce 0x2b5c33880c513f6 0x20fc18383050606 0xc0443d8cfb05ce)) (q (w 0x221c27e888a8b17 0x253437f8b0914a6 0x175c081842f0d96 0xc2418283031062) (w 0xb9c41f821f060e 0x21ec44b81751126 0x9f426545c18602 0x15943c187cd057a)))) (q (q (q (w 0x21dc2e080ed01e2 0xb9c41f8cfb0b16 0x208a265c1751126 0x159434382d90c72) (w 0xb9c41f80f101de 0x1afc36945658996 0x224c1848303110e 0x3142b284e910ee)) (q (w 0x14943cb456582ea 0x15dc16b80668a4b 0x149454a89610d0e 0x99c0e184cb037a) (w 0x20fc2b28797043e 0x14b44a341bd85ce 0x224c18181bd110e 0x9b43cb81a902ea))) (q (q (w 0x20fc10f856504ce 0x17c0f3417585ce 0x1614481806710fe 0xc040ba8aa11482) (w 0x87c13381c30996 0xb9c41f85650f2e 0x5d6173883f048e 0x21ec0ba856b10b1)) (q (w 0xc244cc41758602 0x2a620dec175060e 0x11c44541c38582 0x208c0fe857b03a2) (w 0x29f403e85210352 0xc1418184e508ba 0x1f340b68cfb0612 0x79e062888710fe))))) (q (q (q (q (w 0x13940ff8a7d12d9 0xc0c44381e7037a 0xb9c41f8cfb0612 0x2c6427241e789d2) (w 0x221c67d83090606 0x24ea180c4e91126 0x6a413580c5087e 0x2d0c0ff8a7d0a42)) (q (w 0x221c27381bd09ca 0xc0c42c82e509d2 0x20fc18081e70612 0xc0c52741e785ce) (w 0x617380010612 0x197c000857f110d 0x8d453e820d0cda 0xc240de866b09ca))) (q (q (w 0x5d417383070006 0x33ec0f382991046 0x195c0da85128003 0x13841ef84f08007) (w 0x12f454f82910652 0x52c0bc842082eb 0x4540ad41498292 0x31c06541bd80fe)) (q (w 0x184c26340c78002 0x106c25f860e8197 0x1e3459287d683cf 0x6d60da800a841b) (w 0x23d40da84ab13f9 0xc94062813c846b 0x1dec0c589f102d2 0x258c3a3830f0846)))) (q (q (q (w 0x25d434b89e30b56 0x484092811d0206 0xb5411a821f19f6 0x240c16282bd05a2) (w 0xba444d423599f6 0x13bc0c642c58f0e 0x11e20f1c1e303ba 0x2092172c3f70832)) (q (w 0x198411442e78af6 0xba61bf86ba8453 0xc062ed810105f5 0x96c32180531655) (w 0x193433c86df12e2 0x5a43c243038002 0x5c12a43058f9e 0x23743478c2484ab))) (q (q (w 0x2732183c2bd1102 0x33ec4bc430990a6 0xf7e0b687e486ff 0xdaa0b7c16f143d) (w 0x106637685d90912 0x1e5c08e84fd1a5d 0x3a40338a271542 0x108629885e08837)) (q (w 0x1ea20dac6570369 0xb5c15c44898aae 0x62469b880a8957 0x33ec0fd44bf8306) (w 0x2a8a265c10903f7 0x299c03144e18002 0x2be05a80af0aa6 0x1a44317865105fd)))))))) (q (q (q (q (q (q (q (w 0xeb42ec42ff99f6 0x188a1d6ccfb0c42 0x1aac12d83970356 0xe5e67d800101be) (w 0x139e67d83ad08b9 0x25a274c4510a55 0xd321f1c3d707c6 0x13c2274c17909d2)) (q (w 0x5621cdc39b0972 0x33ec0ae415999f6 0x56e67d815a82bb 0x96a0afccfb02bd) (w 0x33ec22e425b99f6 0x12e667d8abe88bb 0x11ba277ccfb15a5 0x33ec4be446f99f6))) (q (q (w 0x148667d872489e3 0x139226accfb09a9 0x430e44e599f6 0x1600080048a4b) (w 0x1892295c0010c45 0x451745318002 0x424f456599f6 0x15ae00089e6893f)) (q (w 0xc522bfc0010d39 0x430b43158002 0x162e000861a8b0b 0x261a2e0c0010e9d) (w 0x33ec51145d78002 0x184e00089328bb3 0x1f9a30bccfb1031 0x4618461b8002)))) (q (q (q (w 0x186667d86188c3b 0x1aba311ccfb0cd5 0x4082462599f6 0x1946000871c820b) (w 0x181232bc0011a15 0x33ec361460599f6 0x197e0008d0e8cb3 0x9c2335ccfb1375)) (q (w 0x411642718002 0x19b667d872a845b 0x156224bc001092d 0x33ec397455999f6) (w 0x84600082108ce3 0x5aa31ec0010c79 0x33ec3fb416b99f6 0x33ec41346878002))) (q (q (w 0x1a3e67d88328d17 0x140234eccfb1245 0x33ec49b450199f6 0x1aa667d89388d4f) (w 0xb2357ccfb1295 0x33ec235402d99f6 0x1ade67d892688d7 0xd5a121c0010485)) (q (w 0x4442435799f6 0x413146bf99f6 0x18a667d862884c7 0x23a196ccfb0659) (w 0x4300408f99f6 0x11e67d80468c03 0x1262119ccfb0465 0x33ec2fe449999f6))))) (q (q (q (q (w 0x113e67d844e8bfb 0x18821d5ccfb0755 0x431b462199f6 0x467d8ac88c6f) (w 0x184667d86108d87 0x1a7a099ccfb0265 0x33ec26b469f99f6 0x1b1667d8b4c89af)) (q (w 0x2c4a365ccfb1415 0x33ec29b46d399f6 0x1b560008b788a6f 0x2bf229cccfb0a71) (w 0x33ec39046dd99f6 0x1bb667d8b548dc3 0x7b2022ccfb0089 0x3d20f6c00119f6))) (q (q (w 0x33ec32040f599f6 0x33ec1f846418002 0xdd667d837487e3 0x2ca110ccfb0441) (w 0x33ec12f40b399f6 0x467d82ee84bf 0xb2667d82c885df 0x81a377c00119d5)) (q (w 0x44d742078002 0x156e67d855a8dfb 0x121209dccfb0275 0x33ec124448599f6) (w 0x111667d84448493 0x21a163ccfb058d 0x33ec27f408799f6 0xd4e67d835289ff)))) (q (q (q (w 0x2b3a0d2ccfb0349 0x33ec0b1470199f6 0x1c3e67d898282c7 0x2aa276ccfb09d9) (w 0x33ec55940ab99f6 0x1c8667d8ab68e3b 0x2b02392ccfb1585 0x33ec011472b99f6)) (q (w 0x73667d81cc8047 0x60008cfb0389 0x2520e2ccfb0a31 0x33ec1ca409599f6) (w 0x6f667d81bc872b 0x4f2106ccfb0419 0x33ec181413d99f6 0x106667d84188607))) (q (q (w 0x1a6211ac2351419 0x2a940a845198212 0x1e7424c87e48e5b 0xf7c46e44998fae) (w 0x1cbe1ff847887bf 0x32823a7c61d1979 0x15cc486475d9732 0x78c16a82d1103a)) (q (w 0x15b447a8a290e26 0x106a0f1c2351132 0x289c38981250df2 0x20740ee81eb0dc6) (w 0xa24140828511ce 0x237411a877303c6 0x5a40b680290f36 0x1b3a0eec21f1132)))))) (q (q (q (q (q (w 0x26a436741e38372 0x16aa142c8710503 0x15ec3718b23108a 0xd2432388cf13f6) (w 0xd0408189ab02b2 0xd2c0628683141a 0x1b3c10f88f504ce 0x233c59188448683)) (q (w 0x22fc0dc852717d6 0x33c4cf879713be 0x54409e8689018a 0xad450682bd0206) (w 0x20743cd81d91842 0xa141418289050e 0xa641d3834104da 0x4f612386cf043e))) (q (q (w 0x1f920dcc1df0d9d 0x7743f2413d827a 0x164c575413d827a 0x34c369846f1292) (w 0xe440a640d384ee 0x164c58541dd869e 0x18f213bc2750bca 0x564040822d020a)) (q (w 0x15fc2b58a1302ba 0x23741c5816d12ce 0x226447784530896 0xfa41f683e51036) (w 0x188403f84e0820b 0x206c477838b08ba 0xa1645683ed07ca 0xd060b484e71159)))) (q (q (q (w 0x10ac1a5cb431291 0x23741d182850717 0x22643cd81690682 0x5b41d681c4850b) (w 0xa14229810511ba 0x2a5c3e94105915a 0x2d842d683ca838b 0xdc45ea42859256)) (q (w 0x2ec101823c8683 0x193c15f827b0b7a 0x6b432e858b062a 0xa8c02c82a48177) (w 0x171c12880bc8407 0x94602a8692847b 0xdd218ac5850c3d 0x158411943718792))) (q (q (w 0x110407943758ff6 0xdd400c40f393e6 0x200c367857b0b02 0x29842f1437594e6) (w 0x16b41cf852d0e4e 0x22644f688950b46 0x1fb42d582b106ea 0x74441d869b106a)) (q (w 0xdd60c68191061e 0x107c2408b39100d 0x29cc4e381250d66 0x264c44c836d10fa) (w 0x13d44a48353008e 0x15ec2c080190ff6 0x6340e883750d9e 0x2ce21bac83b0d36))))) (q (q (q (q (w 0x129c25988070e72 0xdb4306887d0902 0xd4c36c80471132 0x1a6c0e8855d09ea) (w 0x16043fd87f11076 0x63418c8c4b0032 0xdd42bd81e903d6 0x1a141ee88808033)) (q (w 0xa8c4f6860d0582 0x28d430a862f1132 0xc3c2d581ff062e 0x312c0f58019067a) (w 0x6440e8857b03d2 0xdd43f8818d0632 0x119c5e740198d9e 0x6460cf8a72831b))) (q (q (w 0x67e4e384b312dd 0x7ae19a84551291 0x43462d80170031 0xa8e15e84fe821b) (w 0x2f404081110a61 0x212c0f680c708ba 0x252431681bd0fd6 0x14242858b0c818f)) (q (w 0x9e411d8150862f 0xce41dc42798b86 0x162c07143198102 0xbb43a1808101c7) (w 0xb7c3c64375837a 0x181424780f4875b 0x3d43e043cb8bbe 0xf7604286ce81eb)))) (q (q (q (w 0x124a1bec37d0a29 0x1b8c3be43e5882e 0x11564b288d48837 0x1152233c2fd0d1d) (w 0x123e10784671076 0x124e4f98ab1064d 0x1e9a270c6350fc9 0x29c4824437886e)) (q (w 0x1d3417c8700814f 0xb7416d801085f3 0x83c233845485b7 0x14260fe86ce85bb) (w 0xc061d783050601 0xb76180844105b9 0xb7421f8447075d 0x24643e742dd9076))) (q (q (w 0x149e14880e48603 0x1b3a2dec8910d9d 0x15a43c4400f801e 0x149435283768ad3) (w 0x14961d088a686ef 0x197c214834f036d 0x170e040861a836f 0x178e00f80210c31)) (q (w 0x16602c805b008d 0x1b3a2f2c20904b5 0x9b412b41d983b2 0x1a0e31488c68c6b) (w 0x2332342c2c30a89 0x208401a45f78bee 0x1a6e25987b2806b 0x32e06582d5098d))))))) (q (q (q (q (q (w 0x131e41786291a09 0x109c4238b210179 0x14c465280fe8d4b 0x9dc21540ff86ce) (w 0x9de48d899713a6 0x65ec800114d9 0x116445087f903b9 0x14c01084e7161e)) (q (w 0x2d0c21580bd08ba 0x2d0c44f84291292 0x23520eec9490c52 0x7760ee88a509ce) (w 0x1f743e885d90fa9 0x1ad42b543678fa6 0x148c24883c507ea 0x2c3c22c89d3132a))) (q (q (w 0x18821fac4e5172e 0x18860ee84e78e2e 0x58e0b189251139 0x1fc0ad805b03d5) (w 0x148c1e28b6108fa 0x37432689d3132a 0x13945cb8b0f08b2 0xf1619a8629146a)) (q (w 0x198a23ec91f1181 0x9dc2fb466385ee 0x37c2f2427793a6 0xcd429185c08bcb) (w 0x1aba291cb390792 0x2e22e0c7e3166e 0x77e36b81df0252 0x37c3f583c51085)))) (q (q (q (w 0x22922fbc0df1096 0x7fc02246af8742 0xf3422c40458b5a 0x18842fb86ae8d6b) (w 0x1f7c1f480fa8bef 0x1f4c50a87d50fca 0x1a2433185a681f7 0x188657389a5073e)) (q (w 0x233c42b8bc910e1 0x1c0621387a48df3 0x215228ec6df0a39 0x1c4e427884b0d0e) (w 0x235c39cc2c30729 0x2014468877b91ba 0x1e0e1e485fc8eff 0x22ac46688f711fa))) (q (q (w 0x1e4606f80bc8f13 0x210a24cc8210931 0x8a01cc0df0072 0x14c430040239396) (w 0x1ede5b888ea8c03 0x5ba3dec11512f5 0x281c12b416f84fa 0x1dc414885be8f9b)) (q (w 0x1af23edc89510aa 0x1d643d282910f8a 0x1fb6148875a8fcf 0x1fd406d81d30d7d) (w 0x229c42189510a6e 0x22843fc885d162e 0x1fc61bf884883a7 0x1afa3fbc2710c3d))))) (q (q (q (q (w 0x36c29b87fd80fe 0x1f9e21387e68fff 0xbe2401c29110ad 0x2341f1480981be) (w 0x23642d875b0f02 0x1dc21f1c2910ec1 0x204644a8ae50a1e 0xbc240ac4bd1785)) (q (w 0x199a178c3c1092a 0x8a0ebc1d70a56 0x1afa1e0c4ff057e 0x125622e807f0102) (w 0x176a333c27504ad 0x1942072c0e50056 0x2c1c24b4651840a 0xb0411e86bc9033))) (q (q (w 0x1af61cf86890212 0x113a40fc0db02b9 0x24f2411c0bd0206 0x170c05e4825833e) (w 0x28e46c045c388ba 0x12de25386b3096e 0x13fc413c44510ad 0x8c405082429063)) (q (w 0x70c236884b0fd6 0x95c2f881090d7a 0x18bc4a4862d140e 0x13e42cc4833946a) (w 0x170c08186eb08f6 0x9d40534599817a 0x14c0528636814f 0x13a45e182fa80a7)))) (w 0x5c382c2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,284756435760206054652947726367),(1,9187320822454533054599),(2,1805962143481282566),(5,98967590600839),(7,102814068252702),(8,98967590600843),(10,98967590600851),(12,94018043199622),(17,767553655654936990042514931746),(18,995415378846400626),(20,10469916705),(21,1013430325701976209),(22,1139531660124422176),(23,986406528108871734),(24,1121499123834839191),(25,842273745229897842),(26,1008919572738474014),(27,14362787926),(28,542280003749715227038449917975),(29,69521167673662056447795350),(34,74055340563570306096980055),(35,58830449360938),(38,554647918240342955445009350790),(40,1693488158186725437),(41,2877921777773195681798),(44,58830448975883),(47,1139534413333717165),(48,1013431426891833538),(49,8486470661086043594866),(51,846779546564911218),(52,8633639236378512916532),(56,9187167682473204236427),(58,626468390340758509767516987537),(60,4612167953621134778447),(61,51989713904173907562283144),(65,1117019163707097185),(67,66526963490848),(70,68009715143126908989292568),(71,68727262240828),(72,41210814522697051137272962188063498272),(73,517964540790104090),(74,517967839459205205),(77,7896026202249666093086),(83,9298276034512545062967),(85,68726658138172),(86,4462655063157798265682611194232972),(87,8486488680432690946162),(88,8338914727845095194738),(89,563003285037121565),(91,7932937721842857205875),(92,74961887160650264221007992),(93,567611094625990752923466647554331420737542),(94,17594266632214),(95,503678055741790088286143465109240276279323),(96,12214755382),(97,954879131560116373),(99,450639494108667310295430193177),(100,9187491979033595887731),(101,68613440133636077340803186),(104,120410617364555),(105,544998782669348889),(113,212942008510136900825406062598),(114,1013430325702000673),(121,8302003214303781601414),(122,1135043456009134108),(124,1139539360128868413),(125,623992510004023364042332168222),(126,66498594847663513392062609),(127,2194618929131117547133707317349356692469336431889643290630),(128,1013428126678753425),(130,623997043032719737165170597910),(131,990912328102273181),(134,64986515114354248252702858),(141,1139540460647653546),(149,117659959230487),(152,68727597850727),(153,70730646958599258543751206),(154,1630371791766110250),(155,76170960720874311200276522),(157,481935193277063238),(158,1135009922716500082),(159,950359589014364275),(160,544999333901901856),(161,203417369329699),(162,940943845724080294949532033122),(163,614087780653114179370368262241),(164,4969747492410194540301355496652940),(166,2028471242300489109506482273075206),(168,175925887434784),(171,11585073225236054728730),(172,1288047087694594070),(173,1288047087694594062),(174,1288047087694561294),(175,1288046537603203086),(177,103371644061222677013782550),(179,67705601940171652054917151),(181,436899197472727065),(183,1441218405171699737),(184,1139510771752788022),(186,76472859999259607384170649),(192,188022327492678),(197,873790146729820294),(198,111832242766699426004688923),(199,873796743799586950),(200,123709756563642),(201,1013430875457790097),(202,873791246241448070),(203,873793445264703622),(204,873797843311214726),(205,123709890822174),(206,1139547610358931637),(207,139102919352506),(209,1139534415480955025),(210,157240565883023),(211,107214464712872),(214,161631833481222),(215,3763586179589405425670),(218,1121499123834781831),(219,67797768039999964398932169738355474454),(220,12550758539),(221,824254950284402785),(222,10551947481160811274251),(223,15436898419),(224,5111635216467800335646038409986182),(225,1414162721943052317),(226,846820508149572248923583791126),(227,76170591758964634859864094),(228,193520556802080),(229,981902925864427635),(230,123159128227894),(233,38884340952089903297910337349481660447),(234,163831125205002),(235,3910903417103307587590),(236,12550774955),(237,1008886590141939745),(238,69521499696975553566597142),(239,614087780800692631159679533176),(240,15772115115),(241,12282290311),(242,9335110971468977643692),(243,1139540462392541341),(244,1053944578930204810),(245,463918595677175822),(246,15052993577442152669216),(247,16644694136),(248,1116994972370288697),(249,76473745587108477003858034),(250,1139547609687883890),(251,52896887902251792209158279),(253,6751778579393078878234),(257,1414163272303001611),(259,777456570030584209828567138310),(262,8264825944945488822298),(263,136354475212833),(264,34456525915544701768908806),(266,968375087236817043),(267,111829881547431942942285874),(269,102816485367922),(271,102816619585650),(272,409868250168680467),(273,102816350888050),(274,950361788171845811),(275,14362820694),(276,9335043393282626437235),(277,837768498751094899),(278,14351832620417824284678),(281,486447589735653418),(282,842273747042017394),(283,11437526309087281037343),(286,18136064266755552825303066),(287,1008909132612509726),(289,2028389531003455741867140741021714),(290,6368958897915805418672945803722770),(291,102816619053134),(292,856757880895007686586643243027),(296,477436539572674575),(298,15033983009),(299,4026990624),(300,27506087995559712257204246),(301,1396146124410372118),(303,53332421509149),(305,1012721392360838498943123038222),(312,14351814606019314769930),(315,127248593081348227099713558),(316,921124107869225121421245808665),(319,9150125523854927757336),(320,1135043458090066034),(322,931034281038656337069283663951),(325,1121498023584948377),(326,4612167953620597448730),(327,1558296054712582170),(328,1139534413803233425),(329,136351858475160),(330,3449203),(331,104576031409769848825667615),(335,47834259308566),(336,7505387856700126030729720984199195),(337,1441255792728006688),(338,1414163272303001626),(339,9150566911256583331915),(340,14362001441),(354,86446092236734625036361754),(355,8120770593),(356,15089999661078417784864),(359,856725237389638826925274415130),(365,1139514620849135755),(366,1761313),(367,123709487775768),(368,116004315774998),(370,120410953392282),(371,1925315),(372,8670956121173276180594),(373,8634112156672665083962),(374,10551947470165694996494),(375,145657968881091017273216750488656086712330),(376,12987070831176561827872),(377,968375087236792467),(378,123159127916625),(380,4243016879569996300310),(381,10201727009),(383,1072090532096617398152890499104),(384,13087506465),(385,71946777681972486200700469567958466566),(386,13087473697),(387,623989486545600564960034553917),(388,9335174021863693795442),(389,12322906976431257542670),(392,9334894774494520754291),(393,842266599142613106),(394,3689583020615439302662),(395,202316918300751),(396,12322888955435275247623),(397,1139547609620979900),(400,13873068562593222656030),(402,100617260679225),(403,116561924391106),(404,9335065925025665384601),(406,37783175096029308653264927),(413,119860928594035),(414,107214867447922),(415,856730678146176996345218302044),(416,13355924648407215857675),(417,1139534415615557826),(418,118211191783577),(419,7158178969948368552070),(420,986391134678147211),(421,343),(422,8302025738899793641625),(424,12214255649),(425,563013182521401386),(426,15532626928410053623816),(427,282280554242631612774928891936),(428,108203325485547936780312655),(429,34458075482583139919085586),(430,1013430326775996573),(431,1139532216458084546),(432,569518312461471699435135221875),(433,1121520564580032626),(435,8486484176286730051614),(437,981897974974726225),(440,66196436693304502038814734),(441,12765628834200420605963),(442,389298149470488493894053819065873750753298),(443,262470491963684835303855570950),(446,8080597252170094690443),(447,68725987041312),(448,1067473522573025395),(450,7261716727097430492021553269260367),(451,1053955576194228362),(452,9298167922280885215325),(453,5839142934),(457,1630361895557636173),(458,309521281802273096545536852000),(459,51509958133631061579194127011230662666),(461,9335065929424651698336),(463,413),(464,6510207008),(465,136904298823874),(469,1008859095236821014),(470,118207701319704),(471,15033630753),(473,1504246261309063238),(474,1504246261309063182),(475,1693419988130267169),(476,1504245711217672206),(477,8458388797232750554108603306311706),(478,123708749922457),(480,435612939698062030758383317308192153944096),(482,2332732150294759437663192710643743),(485,5755947167478973161532),(487,1116992767172804638),(488,954878033860771985),(489,85771570913311),(490,828762947018973298),(492,109412398879115155631464527),(493,1013426478418247825),(494,9731956875),(495,138553498501153),(497,9335065924475909513294),(498,581898015085775929732804878450),(504,18438295717155610491609113),(505,12470512451469814947858),(506,2535583481012140433783912953069600),(508,118211795902578),(509,136903627735234),(510,120410819158130),(511,120410953375858),(513,626472923849592661209804882034),(514,120410684416114),(515,626472924144736061691226816706),(516,9335174018015201607794),(517,8634112154473641828406),(522,579422134970316159343226077299),(523,995415927595483293),(524,981897974974251037),(525,76171477274750968814780530),(526,108211921663782136115421222),(527,139103053250593),(528,1693419988130259017),(530,12765561280206010277919),(531,123707273224246),(532,188022327394326),(533,188022327492630),(534,1540278906820018198),(535,1558295504352788506),(536,123159127375905),(539,102265050841121),(546,563016481593188412),(549,136902889455769),(550,98968060395688),(551,8080367511959551344662),(554,126458870415393),(555,981886983817388059),(556,6510215200),(558,17594266599438),(562,6789226074074258546785),(563,8121016353),(564,7896026202248860622902),(565,50583642456090),(566,10551803340134145040406),(567,30790016974870),(568,121510196109427),(569,8634112118189757710366),(574,8265123232001669980187),(578,4612231017210795745367),(580,626472621396740794924316057715),(583,16644833313),(585,968390482211733654),(586,247611886318976961277103169558),(587,15052993577442286829597),(588,76170591704893951540723742),(589,1445724207648178236),(590,9335038905077705801922),(591,307039356319764441765379637276),(593,8486488680436113793171),(594,842273747646120104),(597,1139513521673158810),(602,8560118005452541927559),(603,9335106467319594090611),(604,10551929440923711389721),(605,927827290380279867),(607,1612415116274950179),(608,856689267750810177992959418399),(609,1053962164874338334),(610,6899906535768945041562),(611,8486430098998354518038),(612,207),(613,6751778579393078878237),(615,13356005718149586182223),(616,136904298430497),(617,1585320400450560032),(618,563016481660305512),(619,70730646931632084994351118),(620,12765628834750780792858),(621,128657893703713),(622,12322888959833724805134),(623,990912328303599755),(624,138548935098401),(626,420),(627,1035941169831591958),(628,1013423728632242329),(629,32438948806682),(630,563003285842821152),(631,1441220603993653277),(632,3579028655864109285398),(635,995413729243398294),(636,194621209362531),(637,9187491972435988947089),(638,129208120270962),(639,1441218405239021600),(640,563016480787800143),(641,4206308038458818846743),(642,986406526230118514),(644,11409866894),(647,1013416579323601041),(648,8043591158639566749851),(649,98967590625448),(650,986399382491603098),(652,270248416054075421),(654,470998320466051795553780915749505871372314),(656,27506272499040244306853919),(657,32156849903345164946041927235266101777245533372447),(658,1053955569616691232),(659,9335065917876289609761),(660,8080642278820318175346),(661,1823976541990764550),(664,1841990940500246534),(666,1121496924475826326),(667,409860003831472142),(668,960756330244797695202607513632),(670,136355080093896),(671,7505070978810781986970028349177906),(672,6899915544067912818842),(674,32989040082969),(679,116010826260627),(680,1121520564311597170),(681,1017933926738837618),(683,130305953980587),(684,68725986754589),(685,2176968032515577339926),(686,3383355),(690,1012721393541430119660534218762),(691,8080516178031825715357),(692,9335174026811630264434),(693,1747451636638908488),(694,842274297670320242),(696,8744810645413869043827),(697,1121520015293784209),(698,130307833036972),(699,98967590600871),(703,1837523629186318408),(705,104576326557677776622018591),(706,1751918947952836614),(709,1769933346462318598),(710,202317387866183),(711,9335065914029274144883),(712,309521281802277600145097261090),(716,33068927924691641815539816388866923911603948871702),(718,921139219441970303187357696050),(719,134704335839346),(720,9335169515515353694236),(721,134155586912370),(722,134155586650226),(723,1441220604195176480),(724,8302021228151058964634),(725,124258908258418),(729,11807051193449007480864),(732,76473745587108476802629746),(734,842273196212314227),(735,1013393482733314071),(736,1116992769655832606),(737,8302025738899793616929),(738,139104933027954),(739,32989308665882),(740,856730677555863171585989828686),(741,139104664330354),(742,1135033557250302054),(743,1035928528602734689),(744,1139547610627408053),(746,76473708729631534216478835),(747,247617025508246573941046968348),(748,517970588104056911),(749,10470228001),(750,101167351849095),(753,517972787932028935),(754,93695994163116321102151711),(756,8302021228152870928541),(757,247715023680618510),(758,68726725247035),(759,1013416579055100045),(760,1116992773615460380),(762,11585118278274758623263),(763,4665508868243878890834544677879839),(766,3948067152569081397327),(767,8301854571868054609943),(768,247613398288016305196909019142),(769,37782879880570134352855066),(770,563016481593065532),(772,16617195862012035748447681846481903626),(776,55617339480852335115362330),(777,14942272545964605792262),(778,68723436568618),(779,1441220608355901472),(780,517972787932479526),(781,15089702383366206349318),(782,261232419095527430),(783,213311967100962),(784,37783175091530654948974624),(785,63779392733266),(786,53332488618016),(787,224856839192610),(788,56630687948822),(789,3481969),(790,3514655),(791,3547451),(792,37782879880570134554337340),(794,12415631392),(795,2877845207782632013830),(796,76471457997163812218822770),(797,58639839069354977142194310),(798,1825612476385536330874805383479311),(800,1393953121746632990587091135090559083788517382),(801,11437373169657520111647),(802,3383583),(804,8117553796211801292946),(805,1117015865104793657),(806,3547423),(807,216060746170402),(808,62476251402708055084354851507269951522),(809,767579347320991775760293568543),(810,53332488445984),(811,14942425704640249831496),(812,53801811172330366824841242),(813,3186987),(815,15053106169082507141192),(816,139102986346675),(817,94904920068321883453857847),(818,7158178972145177116786),(819,66524480462880),(820,1012729857055509386751004598306),(821,409871001766641678),(822,517972787932512298),(823,231455318671416),(824,436899196801646618),(825,101711335620639),(826,1135030266030686301),(827,86441553801710807428620317),(828,3547447),(829,1540294300586926150),(830,6863017558368448749683),(831,85772107784223),(832,129361814882669232803545114),(833,8486484108109022879766),(834,562982392705581081),(835,37481165033586331208130592),(837,1135033558055673912),(839,8121016376),(840,3547457),(841,477436539572674570),(842,109412029908202684592807978),(843,80273610948638),(844,32989308600346),(845,9335061429124296605724),(846,68727262240860),(847,63779392602162),(848,1139534415481421978),(849,1121499123901980838),(850,68010120953423849584844822),(851,8121024568),(852,68725986557981),(853,11437373169657520209951),(854,968374535332282392),(855,1035941170838773792),(856,3514703),(857,139103322202307),(858,6510157856),(859,86446239720617418101612566),(861,986406529451376754),(862,265742616732360733),(863,2028387053913787259697558139781126),(864,1540347077950365775),(865,8782565635006407011434389515264029),(866,1117015866715602976),(867,579422437386274564424498511987),(868,1017928977057505394),(869,6715263409007521685530),(870,3514715),(871,174),(873,66528238559257),(874,123323420671525002857275424),(875,1116972981198831736),(877,9298212941231439978587),(878,708177872841491408119566884896),(879,10551929453568162258970),(880,70730425516595134570651674),(881,15705358563),(882,1053928081825472543),(883,136355885244595),(886,563003285909757984),(887,37782621648672199597858850),(888,57128644878783260614418486),(889,101167352135815),(890,3473467),(891,76473708729649128483160243),(892,5801393134317497750423480742182943),(893,3416427),(894,3689727158896883564578),(895,3481963),(896,123707272380444),(897,123159932780577),(898,563008783870550058),(899,124255217016946),(900,1630431714076123171),(902,47833453879327),(903,1008919578711375904),(904,104580717400684026562592794),(905,614087779435349809390254735392),(906,1017933926604423282),(907,1035941169831927838),(908,3416435),(909,481935743771099215),(910,517973337956999210),(911,11437499272096421175318),(912,69521277926230652866912298),(914,70730646787462470421659686),(916,1873550777474736160),(917,70729761325728686972256298),(918,11807033199946923212832),(919,990912328974418034),(920,102816619323506),(921,124259109585010),(922,6863013045421294633075),(924,309521281802273096545469743136),(925,927841585306673206),(926,15033663521),(927,708163969013839111175342243872),(929,10551947470165694996502),(930,100616656593031),(931,1121514516997619865),(932,1139539363686424690),(933,1116994974383554617),(934,517946946456313882),(935,7342497225312352008643820904333318),(939,1116978477548183583),(942,517972787999858726),(951,963870379506655255),(957,41875428505705514068095989634713272352),(958,9298276030116244635762),(959,623992510224960954011648221216),(961,3948067155867884773455),(964,614088990132480244039597957207),(968,391843406298734618),(971,842273746773524594),(976,9003029041347177382002),(977,3689592037711708176390),(980,9335169523761758765171),(983,1139534964968824946),(987,25234964581),(990,16617195862012035563948715911994892294),(994,136351656902713),(995,8117553798412569755763),(998,1135009371148189728),(1005,76473708689095835007574039),(1008,986399381619105906),(1011,6490997545790115662820784726261791),(1012,1396182408629731366),(1014,9335065917878302875706),(1016,8264961068879644639264),(1018,517946396431958042),(1019,30225174866419711819833354),(1021,927821796849270862),(1022,2028436572725059266782029164961798),(1023,2028466289330778882511054047535127),(1025,68009235509762744936005686),(1027,1008886590141939808),(1028,34759827313132031034253338),(1030,1418702609883955260),(1032,1117016413183082529),(1033,76472675608380615521681522),(1034,9335065925023383658641),(1036,30226724577590380878643229),(1038,1135006073687965820),(1039,10551785325735635435527),(1040,113256207884318),(1041,8080110801279542091798),(1042,1117013117198876786),(1043,76169041795563252294844470),(1044,896344759403363218228358414410),(1045,10552591570132613808154),(1046,123157785034785),(1047,113259898847265),(1048,792357794184438939187734347808),(1049,623996740063656301875991674911),(1050,56524034345510701504708722),(1052,1139547061006073971),(1053,231),(1071,819734302857355287),(1095,9335174021861613166706),(1108,58639839069350577686233202),(1111,1135033560404377661),(1113,1666451723256750181),(1117,1139547610090455154),(1125,1098984973653106802),(1140,1099002568590942322),(1152,1099002566443196530),(1153,846779546565165170),(1157,196819561537571),(1160,37782289436121743336136726),(1161,1117019166458323040),(1162,4206308038458818846738),(1163,86447346669393527331102742),(1166,9335038907827223019674),(1170,103371644061172647355605014),(1173,206716307144807),(1174,8486484160886587252763),(1176,708171223601909577270332014624),(1183,103366643761299),(1188,428),(1190,3481959),(1191,76171514150199426742018163),(1192,409860003831472150),(1194,108208011476511041644060702),(1195,100617260548153),(1196,990912328974811250),(1198,102816485294234),(1199,11585257889863207108638),(1200,1139534962821079154),(1201,8338910223695174844530),(1204,6936818044912748806259),(1205,101167352135703),(1208,10551929453568162258958),(1209,15033565217),(1210,1022419930287661190),(1211,9335174024060434964594),(1213,2028466291749516060052333485178886),(1216,916151800548384049514618216498),(1220,1139547605325471858),(1221,1121520016636166167),(1222,1139513522008596634),(1223,963850593868234838),(1224,6752269527285920596103),(1225,3514721),(1226,3481935),(1227,3449143),(1229,1139531115805499549),(1230,101167351095319),(1232,1139513522210095258),(1233,83568722632727),(1234,3416379),(1235,8264992611671437213754),(1238,1017933924591100018),(1240,7785363769252576936051),(1241,76171477238698530349047922),(1244,1139531116141191322),(1246,8707705472140105195665),(1247,227),(1248,109417084888092659004588074),(1249,927843784329928762),(1251,14765744323),(1254,76473745587107379573063794),(1256,1135035763991093344),(1262,1013430876397346969),(1265,623996740100554288130782445682),(1266,3416445),(1269,1139531114798792861),(1270,1139547610090717298),(1273,14430003350),(1276,123313975794438577060413468),(1277,3416411),(1279,851280397144834163),(1280,10551803340134145040398),(1283,138550948626493),(1284,1035930179346415677),(1286,842273747041992818),(1287,1612355193964904486),(1290,1053905541636317214),(1291,1103481976277581939),(1292,8634112177563386011744),(1293,8265123215508995563547),(1294,8634062628076712550547),(1296,1035930179346415643),(1299,846779546565034098),(1300,842274297670213779),(1301,128651249950750),(1302,193520556695584),(1304,1711436585058926652),(1305,66196289524733063027941523),(1306,432),(1307,4206308054402073018419),(1309,445884951620042758),(1310,113648325319807451179450398),(1311,1135043453391888414),(1313,810742502202212376),(1314,1117021357562339383),(1315,13651153631026661179442),(1316,1139547609687875765),(1317,58639802162356030840946826),(1318,12618608887593540706386),(1320,4462655056206179551408873255616652),(1321,1630371791766306890),(1323,1117005969499996217),(1324,3121467),(1325,1139534414742790297),(1330,6899902032168378056819),(1335,113648177664786774172270688),(1336,12765664862997775466522),(1337,14698438810),(1338,9150638968851158327395),(1339,9298086821201158496334),(1340,1139544861848600780),(1341,8080637785666051260531),(1342,3449191),(1343,916146359718112981084990226462),(1346,981868287690743863),(1351,8670956121169920614514),(1352,103367400792108542871592982),(1353,1053941280395296874),(1354,1017931725836279922),(1357,6863013050369096867955),(1358,1135043460707532914),(1359,123709823721632),(1360,8338910223695779127410),(1363,104576695564619044209549341),(1364,100063678767134),(1365,7158165463545855164550),(1366,70730241089747271422132338),(1367,1139544861244612796),(1368,118211594494102),(1370,70730646877534465519370282),(1373,120410617782426),(1374,851278746333962378),(1379,1540278906819698713),(1381,74961702814824861019668632),(1384,13208413755560050876454),(1392,111230473617514603169456158),(1394,136349643374625),(1395,416),(1396,123708816728209),(1399,16617195862012035748447704936427544591),(1400,12322888965331752706122),(1401,222108060123170),(1403,846779546028318867),(1404,1657384043413250121),(1405,1139531114798727325),(1409,968376736504135827),(1410,8043618185727237677083),(1412,1612355193965133894),(1413,1396146674501828630),(1414,1657384043480358991),(1415,6510313504),(1416,450391852064268298),(1418,202326046023784),(1419,981897980947316763),(1421,927840490828922958),(1423,12282306727),(1425,9298212975317508284491),(1428,563016481727365219),(1433,1139544860908806301),(1434,828762948898177171),(1435,136351656124446),(1436,1585320401323024416),(1438,13873068562588792979486),(1439,113648177664776878567620686),(1441,3514711),(1447,1121530463070388391),(1452,8121122872),(1453,11806479223651947700256),(1454,792356586586802898517040226336),(1455,9298140911124588765262),(1456,1540287703248683087),(1458,1035927976699158551),(1459,1139539913106366621),(1462,8265123242997524987979),(1466,119861130453138),(1467,14020088512500852416604),(1471,94904587999884968685109298),(1472,1135043461982617789),(1475,136349642858526),(1476,8043744286519219970071),(1477,9150553435097082044446),(1478,1139514622124163105),(1480,114861825377949682839814200),(1483,424),(1488,130306826453197),(1490,1842040973782655010),(1500,76473708738656327737770163),(1502,1504255607157899278),(1504,4206308040108220506130),(1505,1013430876330262673),(1517,837755302261809179),(1519,13651113095330338922551),(1523,873796744135131270),(1525,8486470663288824971398),(1530,96218408665131),(1541,11437499272096421175334),(1543,13872514559911175979064),(1545,13651113095330943262770),(1552,235),(1557,927843788289327131),(1559,968389380350853254),(1563,98967590600734),(1564,1008905284121591904),(1565,85768014356507),(1568,824256600088977543),(1569,963872585039691799),(1571,1139544861848338604),(1572,1139544861848338603),(1573,130307833036971),(1578,1441184869798633497),(1580,8634062630277010899082),(1581,968374537145409671),(1586,1139513522210095274),(1588,788210208870621214),(1589,788223404419457159),(1590,788223404620783751),(1597,963870386016215063),(1602,1035926881885814886),(1604,119857237680263),(1610,123159665287320),(1612,8634067138824709456076),(1614,102265051635847),(1619,8486470661086043488339),(1620,9298194954321929101383),(1621,9187577528183787217063),(1623,1135043460975263849),(1624,215507903242246),(1627,1117021365884239977),(1628,1116991675178483832),(1632,981870491076845706),(1633,968375087236792473),(1637,1139540463198101692),(1650,819751347838361654),(1652,1711436585058926621),(1666,126454038577185),(1674,8080601732130087682126),(1686,96218677100583),(1695,1053955570891857998),(1699,111829881506892948957519927),(1700,9298212975316300472413),(1701,113648177664765879021682744),(1703,981883686357368922),(1705,9150566947541339070491),(1708,1135035762783133774),(1713,9298140900131283918875),(1717,74961665925842512922198041),(1729,7158178974346951868550),(1733,9298212923639857995875),(1736,119857236893723),(1738,968376736571383955),(1739,102266326073402),(1750,1139531116342124698)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577741 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29c2370c6e11181 0x2ad241bc8c116da 0xb0428c483f8e42 0x74e0e9889c8a33) (w 0x11ea422cbf50d9d 0x168608181090b42 0x40c08480bf0f65 0x213669686ce817f)) (q (w 0x1b3c0628a9b0105 0x2524316891710aa 0xe843fc800090a7 0x89c459845906d6) (w 0x173a42cc4e5052a 0x9b43474867816e 0x2fac1b0854f10db 0x230c30f4873816e))) (q (q (w 0x56a43bc117045a 0x187c138822d00fe 0x198c06d8257057e 0x89c0a38855092a) (w 0x23ac45585230d9e 0x1b6443788f7102e 0x2d0c358862d073e 0x51e51a862f1292)) (q (w 0x1fa406d82bf035d 0x213c104849509fe 0x1a2445288df1016 0x6be27289970aba) (w 0x9c625180b7100d 0xd9414f815503d5 0x12cc6d6847b07c2 0xcd408181090f66)))) (q (q (q (w 0x216443386ce8a47 0x1fa641d824d10a6 0x30843f483a103a5 0xf9c2b541d38992) (w 0xcbc1c982210b0a 0x1b845b68341052e 0x23044a486cd113e 0x1324468880511ae)) (q (w 0x23545848ad1004e 0x11f446b886311b6 0x139453e81d31432 0x20ec6108ae70df6) (w 0x4bc2d8849e83a7 0xf3435787b71256 0x72422c8c9d0722 0x1b143678867082a))) (q (q (w 0x17cc04180070012 0x30841cf87270db2 0xcbe0e9845f1076 0xd041c980270175) (w 0x2b442698b391612 0x2144421884b0816 0x242c37d839f0db2 0x21c2728a7d0a5a)) (q (w 0xcbc38786c5035e 0x2ee41d8c2115ce 0x213c10482750781 0xe7c34488df1016) (w 0x2ea0d7c4e5132e 0x2fd42a640bb8992 0x1f444f83b10d9e 0x56c0d484c9065f))))) (q (q (q (q (w 0x235405f8b0915a2 0x286446b886311b6 0xa5437d81d30176 0x1394573862d14fa) (w 0x2ee41d8c211292 0x21a20e9c22d0c3d 0x21bc43883c18262 0xe842bc88ac87cf)) (q (w 0x1b3c2c081468a9b 0x11620a3c6ed090e 0x1cdc2fc85818b12 0x51c2d782c3073e) (w 0x150c41d83e70a9a 0x4c446e41478176 0x20ec0a388db11aa 0x3a401e41478176))) (q (q (w 0x22b43cd808b0082 0x173c2f383a104fa 0x215a01eccaf120a 0x6a4195803d010e) (w 0x13d45688b090ee6 0x1c9c47c890511fe 0xf62728a7d073e 0xb242b08af90cbd)) (q (w 0x23dc47e8a310117 0x1cdc38588eb102e 0x5042fc454d873e 0xf4161854d0b5e) (w 0x20ec1f3839f0e6e 0x1bf201ec1470176 0x185c2108393081a 0x1a2439386fb0c0a)))) (q (q (q (w 0x157457382c30c46 0x236c46a88dd0b5e 0x235c431880511a2 0x2ec0a3803d1432) (w 0x1a84466403d9076 0x8141218103022e 0x188c2cb83e10416 0x139414a881711d6)) (q (w 0x7402b852a8177 0xa6c05e815b008e 0x1c8c2ce820b053a 0x18b415f862715e6) (w 0x50627282951292 0x10941b285a11199 0x164c20882430542 0x1e642ce82790416))) (q (q (w 0x1dc431382910e46 0x23ac0a080bb0472 0x1a244828895102e 0xa544a486cd073e) (w 0x95a05dc4f509ca 0x23f427a80bb0282 0x21bc57386fb1842 0x20ec475881711ee)) (q (w 0x16fc38f40bb807a 0x9e61488752828f 0x1a3a14dc3e10d41 0x20ec43480bb05ee) (w 0x95c3f681f08543 0xf415083e790b6 0x1086028860a8543 0x280213cc7ab04f1)))))) (q (q (q (q (q (w 0x2524316851904a2 0x7410581d684a3 0x28040e1818500aa 0x2524316851908da) (w 0x1daa0ebca350c5e 0x11b644484258522 0x193c28d80271961 0x15362968ad109ea)) (q (w 0x28243dd879f0f6a 0x1d60bd80748b27 0x164c34788890ed6 0x139453e8997028e) (w 0xbdc15f82c1057a 0x51c347846c828f 0x15343c9414785ee 0x15363ca878f0ef2))) (q (q (w 0x90c0d48ad111bd 0x1f410586cf03fa 0x70c0eb818503a2 0x9e408485191402) (w 0x139453e89490c5a 0x95c13d8a350c5e 0x14b458a883883af 0x75c25e8a5b08da)) (q (w 0x13fc13d827d0a9a 0xa84610814704ae 0x1c2c34480bb007a 0x20ec2728a7d073e) (w 0x51e17b868a807b 0x95c27f827b0f45 0x2c24013814703af 0x308447f84f515a2)))) (q (q (q (w 0xf447c88ef1036 0xe7c272868914fa 0x1a3201ec0bb1076 0x2ee29681510cde) (w 0x89a0a3c49b02a1 0x163428d42a18882 0xe4c2da857f0a5e 0x13d4055808f0592)) (q (w 0x1bfc61088fd0ac2 0xb0c37a862b129a 0x23ac40b88f710de 0x1c9c2c385e08593) (w 0xb0c1cf87370bf2 0xb241e082c90b5e 0x90a01ec03d1076 0x2f42e380a1040a))) (q (q (w 0x21bc4328686840b 0x20ec01e88690487 0xbde15e84208593 0xb2443184bd07ce) (w 0x21bc434839f0e4e 0xb266b184571076 0x233446388c30d0d 0x2a7c56543c1822e)) (q (w 0xa44080817b07b6 0x1d243b28421897a 0x21f41e0847d1842 0x358c22b82c9022e) (w 0x2aba164c03d1076 0x218c1f382bd00a2 0x21a41cf87270486 0xf441d886f10e2))))) (q (q (q (q (w 0x90e26488aa80a3 0x2524358836515e2 0x236c21087708783 0x1cbc1fe82270782) (w 0x16843df84b31b5a 0x40c53988f7120a 0x36b43d943c18212 0x129c34d446d8d42)) (q (w 0x12f606f855a8937 0x212228cc5f10f4a 0x2c3a2a6c64b097a 0x1636397855b8902) (w 0x9b436784650e25 0xd3c24f841116b2 0x37c23c83e10302 0x113c2408391018a))) (q (q (w 0x89c22c81c90f6e 0x1b64084845f0b1a 0x25245a1839f0e4e 0xb2408180510782) (w 0x1dd21c8c83b007a 0x127e08487b304f2 0x235429184c9113d 0x10840bc87508b1b)) (q (w 0x20ec24f858d0b52 0x89c56383fd14e6 0x11b41f0803d07fe 0x25245a181030212) (w 0xe4616480510722 0x11b6477868711f1 0x127e0f581550c51 0x22b41bc8451064d)))) (q (q (q (w 0x89c563879b093e 0x1cbc1f083fd06ca 0x2374254847908f6 0xe4447c87c108da) (w 0x4241e089491686 0x20ec1648a7300a2 0x1d6a028c103007a 0xde642d82c98202)) (q (w 0x29e21c8c0f10b9d 0xe4428243c18732 0x1194074878688db 0xbda2c6c26d04fa) (w 0x218c1f3843d0686 0x21a4432885b0d0e 0x21bc1cf872710e2 0x1a1c3f688628687))) (q (q (w 0x219442d83431886 0x21bc05e887110d2 0xf9e3a5868e8687 0x20ec028803d0685) (w 0x1b3c2bd80908687 0x1dc414886c48123 0x33c3cc81ef112a 0x7be0488227017a)) (q (w 0x14dc06d87fd0485 0x23340f78855017a 0x20ec4758817120a 0x7be1a18051007a) (w 0x109646a84250f25 0x8841f08d6b01c5 0x7fc5fa84ea887b 0x13ae2e781bb18b6))))))) (q (q (q (q (q (q (w 0xbdc05d826d0c21 0xe7c393876b0b27 0xdb421e82968b3b 0x108c46b88c1100a) (w 0x10f606289490d9a 0xa441d6827d0059 0x9403f859d087a 0x1b8c3d7801d13e6)) (q (w 0x18b40ad807d09d6 0x1b3c05e80c51292 0x10f641d803d049a 0x1c9c21e85931149) (w 0x20ec0128c21073e 0xf4028834303de 0x1204136802c887b 0xe7c36c81c908ca))) (q (q (w 0x2354142889e805b 0x6b450744eb8dc6 0x222421241ad866a 0x1fc2c5865d035a) (w 0x29f4126883b097e 0x35c06e80cf09ca 0x2524316815b017a 0x21d41f182c48b27)) (q (w 0x1b3c01684eb0b26 0x18b45a180c51842 0xe7c4a480bd0e4e 0xf441d843d044e) (w 0x1a1a1f1c05103de 0x10f61d088a51142 0x1092275c7e71091 0x2f4066872705ee)))) (q (q (q (w 0x13ac1cf868909fe 0xe7c344802513e6 0x13aa2c9c0bd018a 0x164c11386df1082) (w 0x2524316839f0d12 0xf441d83e3087a 0x1324028834303de 0x213c066842487c7)) (q (w 0xa443e2443d817a 0xfcc29886b889d7 0xa5c110840d07e7 0x15ec47f833f1646) (w 0x206c45686cf00fe 0x1b344678537003a 0x132421180bd1292 0xf8c01e80510686))) (q (q (w 0x162c32e81ac867f 0x206c45681ad80fe 0x25a2c5c24d11f2 0x5f42c583d70bde) (w 0x35c34388dd0ee6 0xf419f82270dba 0x7403e889911de 0x18b41a188cf0a6e)) (q (w 0x2f42728a7d1292 0x7bc41d83e311f2 0x1ff445641ef80a2 0x233c29b881b11de) (w 0x1dc0258326867f 0xcfc1e880970132 0x1e6c3b9843b02ee 0x1af406682270f82))))) (q (q (q (q (w 0x18b40f788570df2 0x252405e807d003a 0xf8c44c88cf0a6e 0xea025c34300a2) (w 0x218a03bc3ff10da 0x1dc621802d0346 0x21a443786cf0eb6 0x21c405e84c9018a)) (q (w 0xf402580511076 0xec1368b58805b 0x1b8c47485ad0122 0x2f406283ff1842) (w 0x68c36240918992 0x1d8204bc7710f32 0x1a1a04cc2c50346 0xe7c39386af0f6e))) (q (q (w 0x235440281ac82ef 0x10920d6c24d113e 0x26437180cf050a 0x308404b8177035a) (w 0x29f45a1839f0e4e 0x18b40ad801d09ca 0x89c06b80cf1292 0x132405e88250122)) (q (w 0x1e6c01588dc8123 0x1dc11380cf0d0e 0x31447c88ef0ee6 0x24448280bd0992) (w 0xf441d8825005a 0x21a2016c04b00a2 0x24641d886f07ce 0x2564249837b0dc5)))) (q (q (q (w 0x12cc21d83ff0162 0x3343df82270f32 0x31442a86bd01be 0x15540f38492812f) (w 0x127415e864906f6 0x2bc27f86e306be 0xbc05885051562 0x1d6204cc19f07fe)) (q (w 0x212c34388490346 0x89c09586df16ca 0x12c04880970132 0x3141cf8689007a) (w 0xb405e89490c5a 0xd12048c0511076 0x2c455886e307ca 0x1f04113879b07fe))) (q (q (w 0x215c35e80df019a 0x31404888711132 0xf441d802d017a 0x95a016c04b00a2) (w 0x2f02025c855047a 0x17d42d380518142 0x191c32289a50d12 0x1b5400d85308123)) (q (w 0x22436740978b9e 0x4540d582108113 0x1d2c36f86430d56 0x20ec4348861107a) (w 0xb2423e4099807a 0x218442d845706fe 0x10bc24583f2815f 0x1fc1b684d90442)))))) (q (q (q (q (q (w 0x18b40ad801d0d9a 0x21720bbc0bd1292 0x2bc0bb81ad8992 0xb43f7886110d6) (w 0x2be211803d1842 0x110423e84650d9d 0x9b413e878b01da 0xb0c08b88cd04ae)) (q (w 0xb405782c303f6 0x7ac040860082ef 0x21942fe836d00f2 0x44608881150fde) (w 0x44408ac4c9162d 0x1e4300411190c2 0x1fbc43285fd037a 0x2f406b80dd035a))) (q (q (w 0x21a4430886b0222 0x1e64a4862d044e 0x231c31480dd10ed 0xe7c34486171002) (w 0x45c4668115022e 0x89c03c82c303f6 0x3084016883b02ee 0x2c1408b8b5c80f3)) (q (w 0x18dc1ba88468223 0x61c0508055003a 0x171c34c815b047a 0x1f1407b8111017a) (w 0x108c05782c30b4e 0xe7c34489490c5a 0x262057c079005a 0x1fc204cc86f0c2e)))) (q (q (q (w 0x44436f8847084e 0x2bc11380991066 0x1394344862d132e 0x17cc03c839f1292) (w 0x12a43e64079805a 0x11b4076886303e2 0x266437872f0a0a 0x11ec2c284810a71)) (q (w 0xd9402d809f01ba 0x1cdc344849f0c52 0x6b4057c103073e 0x17cc0818099044e) (w 0x219401e8079005a 0x26641d88690fde 0x1b3c088c57b0dc5 0x5de1ff8115953a))) (q (q (w 0x21946cb807f012d 0xac3ad40978fde 0x35c367809710c6 0x56c0bb82271886) (w 0x1b643168099017a 0xb42f9839f1292 0x21bc03c803d104a 0x16c1bb40979076)) (q (w 0x26626e83b9071a 0x1b5c25683830835 0x9f412b41778f7e 0x3c40bb846d075a) (w 0x141435d872f01da 0x5de08183ff0a52 0xcd40aa80dd0131 0x252435888ab03ba))))) (q (q (q (q (w 0x150c2bc88f7102e 0x22aa04cc10f08be 0x23dc4a48b4316c2 0x1c543be83e10992) (w 0x89c08180990dc6 0x17cc161810902ee 0xd9424f82428133 0x1efc04c84a908f6)) (q (w 0x5dc113810311ee 0x2662f982c30212 0x227c2e7858d0d9d 0x2bcc23288d0830f) (w 0x31406e852b0d9e 0x139453e84bf03ba 0xb0c12b827b04da 0x13241618257030e))) (q (q (w 0x264113810f0226 0xb0c2f9810902ee 0x18a446f8244830f 0x17e20d6ca350c5e) (w 0x2dfa0f3c50d0a16 0x18bc12681ad133a 0x6b612b826d146a 0x18a451084a90b31)) (q (w 0x7be2728a7d097e 0x6b40f780dd03a5 0x139453e810f097e 0x95c13d8ae70df6) (w 0xb0c1cf873703ce 0xf6c07e83bc835b 0x12a423c83fd0ec2 0x6b426487ad0f0e)))) (q (q (q (w 0x95c04c827d030e 0x40c0848177044e 0xf441285f31076 0xb404b82c300f2) (w 0xffc2f981148133 0x8c40f3891481fb 0x2f42e3873701ae 0x3f4113839f04ae)) (q (w 0x93404b82c30132 0x1e4016803d1076 0x1174052863c812f 0x1334097809988de) (w 0x31441e87ef0be6 0xba4172806110ba 0x14143978abb0dc6 0xb441d83ff0162))) (q (q (w 0x216c01e807908be 0x3f608180970e96 0x95c23780a506b5 0xf407e822701be) (w 0x1d2c41e87ef10ca 0x3f605e80a5812e 0x15644ac84b10f4d 0x11041a2886306f6)) (q (w 0x1b8c07e80cd0f02 0xb401e883b0162 0x1d2c41e885b00f2 0x1e4411340fd812e) (w 0x25c41e80a501fa 0x3ac07386d6814b 0x17c40818a8f0a0a 0x1af45ad823d0dc6)))))))) (q (q (q (q (q (q (q (w 0xb0c12b802f0162 0x29a073c39f0d12 0x37c31488ab0af2 0x89c2f988f710aa) (w 0xb0c12b87c501ce 0x20ec0168097014a 0x602075c03d00f2 0x15941f0865f069e)) (q (w 0x113c240815508f2 0x109c2a681c908b2 0x14640758b5b0fd6 0x1a2408181090226) (w 0x25245a1862d0db2 0x89c1cf873703ce 0xb0c12b87c501ce 0xb403c8097014a))) (q (q (w 0x140a03cc83b007a 0x8f42e380bd04f6 0x1cdc0f380790096 0x294161839f04ae) (w 0xb601e802d012e 0x16142f180dd02bd 0x25410584a10da2 0x286410b8373090a)) (q (w 0x1764218857911ae 0x1b3414a8a71071e 0x252427280930c5a 0x218c41d845502ca) (w 0xfa40b68805041e 0x11f401682dd0552 0xf6016816d0e06 0xaa40a78925162d)))) (q (q (q (w 0x12e16e89491686 0x23dc46685d91155 0x341203cc2dd0552 0x22243dc80978a1e) (w 0xf4052c1650ed6 0x233a073c83b005a 0x1d943c582910262 0xaa407385d910fa)) (q (w 0xf403c82dd02d2 0x1352073c83b005a 0x291c245852d0ca2 0xfa40498a77115a) (w 0x227445287f90522 0x20bc3b0887510ba 0xaa4025807901ce 0xa541cf8727007a))) (q (q (w 0x20ec01682dd09ca 0x5a40b0808c8097 0x16bc1db408d88ae 0xa442968d6301cf) (w 0x45c43e87650f16 0x5a44968d53011a 0x20ec1cf8727007a 0x2b92046c04b005a)) (q (w 0x3ae44a875709d2 0x5841a685c30cfd 0x3f45e1875e81fb 0xaa40b080930902) (w 0x39c46740fd85ba 0x1d943c582910a5a 0x3ac05280fd10fa 0xe7c393804b011a))))) (q (q (q (q (w 0xf401681691076 0x7ac0a98628807b 0x2d82025c2dd0552 0x25245a1804b08c2) (w 0x12a046c2dd0552 0x123c016404b86da 0x9ec2dd8b90814b 0x39c16386fc81cf)) (q (w 0x7fc32c848d0916 0x1cdc31782c30bea 0xe7c51a88f90e4e 0x22244638425125a) (w 0x21a447b88df1016 0xf40b681691076 0x2bbc1d940eb805a 0x3f619a842f03d6))) (q (q (w 0x29401e88110051 0x3fc26e403d805a 0x18a41b7815301ba 0x252435884bf0096) (w 0xaa41f584e514fa 0x1b34147846b05ba 0x119c01e404b9292 0x10c201ec02d01d6)) (q (w 0xc0407240eb8992 0x1dac444809681ff 0xb4052809781fe 0x10aa08ac83b007a) (w 0x40c0a7847907c2 0x4c625482dd0552 0x7ac1b286c108e9 0xaa419a842902a6)))) (q (q (q (w 0x12a44a48b4305ba 0x1d8428782c482bf 0x64408a813102be 0xb744a48b430c5a) (w 0xf401680a501fe 0x4540c885c2822b 0xb405280ff0952 0x1ffc24a402d807a)) (q (w 0x234444f88c11092 0x21c201ec863100a 0x20440f40a589da 0x2a6c6538226822b) (w 0x57e14182148263 0x1162031c0ef00c5 0x238c0f640ef9386 0x2741f08531052e))) (q (q (w 0x1fc384836117d6 0x1b3437d80c5003a 0x252457389510a6e 0x13d40a0417781de) (w 0x1fe4453837f03f6 0x2dc0bb88a51142 0xb407781170bbe 0x5de41d8c210d9e)) (q (w 0x15fc35783310cf5 0x15c00e80d70a62 0x254429b86710906 0x3bc08b86550b06) (w 0x1b3414a88b30286 0xfa44a484e51686 0x35e41d8177044e 0x35c0bbc36b08b1)))))) (q (q (q (q (q (w 0x6062b483fa81af 0xa1c0d8843304d1 0x2940c3c5b913da 0x17f43678227004a) (w 0x21a442e89c310d6 0x17d2052c6e30aa2 0x18bc2d3874300a2 0x28c43a086910c9a)) (q (w 0x22844568b5f0586 0x61c3674051914e 0x93401283a100a2 0x14605286e30aa2) (w 0xc24052c3a11159 0x3084371805106fe 0x5dc06b802d1076 0x20dc098829680a3))) (q (q (w 0xeac36680c50d9e 0x230444f88631292 0x17d206bc8d708fa 0x96432389a5146e) (w 0x4c612687431222 0x20414b80a307e5 0x1a0417681bd0d9a 0x122c09880c50122)) (q (w 0x61c46e82c30c06 0x108c4688805049a 0x2db4460889f004a 0xf0c4bd40918aa2) (w 0x1fc3044131878e 0xcd40f585fd0a42 0x35c3678091044e 0x308437188d716da)))) (q (q (q (w 0x234444f88c108fa 0x14443188d5100a 0xc52028c83b005a 0x1fd406a82bf00aa) (w 0x22843fc884302ae 0x14dc08b801d0742 0x5dc51a862f12a2 0x22b2048c0510e1e)) (q (w 0x206c3fe40d786fe 0xdfc00e885711de 0x55e06b89510a6e 0x7320c0c0250302) (w 0x604113895101be 0x2440bb80ef067a 0x1be20c0c051005a 0xdfc4a4862d0612))) (q (q (w 0x100c0ab4187844e 0x61c07786e3004a 0x100c46741578dc6 0x125439c84811712) (w 0x227442388c90c4a 0x55c40088c306d6 0x604371809101de 0x14441d802d0bbe)) (q (w 0x2c6a01ec051007a 0x1462e8860d0ade 0xdf2048c19f0811 0x6c40fe40ef8246) (w 0x11ec0a5806b05b6 0x19f2035c12300da 0x30c035406d850e 0xa7431a826680d7))))) (q (q (q (q (w 0x2fac1f0859b03fe 0x18b422e815b018a 0x30e27282951292 0x12cc16d80730159) (w 0x40c6158dad123a 0x1cc52840ad9636 0x12ec18d8d150966 0x1d1c05681fb057a)) (q (w 0x21740ce822b1636 0x2dc3fd802d00da 0x43c31b40738946 0x1cc45682c303f6) (w 0x229c27a80c30bc6 0x2dc3fd804f0af6 0x128c3fc885d114a 0x8aa039c03d0d9e))) (q (q (w 0x2b60ce8dad0a9e 0xcc429783cd06a9 0x22b4376865f007e 0x18cc1448535015a) (w 0x30ac116861b0f0e 0x31406e80cf0206 0x2284452845d02b6 0x18b427287f910ba)) (q (w 0x5540ee403f9292 0x12cc02886c6815b 0x7ec15e84bb0636 0x1b442e857b015a) (w 0xe840398227007e 0x146016803d1076 0x18dc0db85e30cd1 0x7ec089810f02aa)))) (q (q (q (w 0x14445682c30dda 0x1fe4450803d007e 0x2174452855d0db2 0x28d431789491686) (w 0xe840398227005a 0x21d201fc6cf1076 0x27b201fc03f0742 0x110c20b40518222)) (q (w 0x10e423c8abb099a 0xa92039c3ff00a2 0x7fc2d68103101a 0x43e2d585a308f2) (w 0x21d408180730d9d 0x17ec52c82a480e7 0x43c2d681ff0902 0x1b8c69f88e90b56))) (q (q (w 0x21d420488ad07fe 0x22b416180731842 0x217443a802d0812 0x3bc3a28aaa80e7) (w 0x16e418e8c95050e 0x70c3d684b314f2 0x101437188cb03fe 0x171443a80510af6)) (q (w 0x217401686cf033a 0x1ce461088a680a3 0x28d43178051115a 0x228442e87f900e6) (w 0x177c41d803f0742 0x1aa01fc02d007a 0x1345f5831b0936 0x1d1c06282bd0582))))))) (q (q (q (q (q (q (w 0x8ac1d581fb00de 0xa540ce80bf1872 0x235c03684a309ca 0x2864061876700fa) (w 0x1b3c05b82710af6 0x218c01e8ae70df6 0x13601f802d1076 0x7442d68cab03f9)) (q (w 0x169c1a985f904da 0x13446e89d10586 0x235c50c80c300fa 0x1a2436780b70af6) (w 0x2354431855d0e6e 0x136016803f1076 0x235c50c814103f5 0x177c2f9857b0a46))) (q (q (w 0x201446a88d10d9e 0x25429785d680a3 0x20a4518851b06d2 0x4242bd88d71432) (w 0x14446e82c303f6 0x13411383350d9e 0x13945738a7d0df6 0x20ec46a855d0e6e)) (q (w 0x218c016803d08be 0x13601f889f11a2 0x2f9c130808517e9 0xec3b382ff01e2) (w 0x17e40a3874104da 0x274447485530b5a 0x2344126857b0dc6 0x102446e82c307fe)))) (q (q (q (w 0x20ec36788631102 0x25dc2bd877a8077 0x1b3c3c6828904d2 0x89c31480c5019e) (w 0x13441d88d50076 0x218c40288d1113e 0xf401685df007e 0xfe04c80bc8077)) (q (w 0x136471862111fd 0x4543fe861b02b5 0xfea028c9490c5a 0x1eb42598b6703ca) (w 0x2e84303406b8d7a 0x166c2d683e114f2 0x229c27a806d8b2e 0x22943d684b300d6))) (q (q (w 0x1c3c35e82090742 0x139414a819f0182 0x20ec0df803b007a 0xe84421406b805a) (w 0x25c405686de80df 0x18b4035822700de 0x1ae01d883b1292 0x62440787051035)) (q (w 0x22c376406f830a 0x21743fc88ad0c42 0x3041d088a51142 0x20ec039c39f0e16) (w 0x13c2035c03b00d6 0x1e0455d80cd0206 0xcf44e1844707f6 0x1ff2042c02f07fe))))) (q (q (q (q (w 0x4541b8806f062e 0xe7c4a4870b0c5a 0x22e27e809107fe 0x1fe44568739114d) (w 0x13f4042808b1142 0x177c01780b10122 0xb4035803b007a 0x22e06f8822810b)) (q (w 0xf40428227039a 0xe431440858076 0x213c421802f044e 0x246259841e8073) (w 0x23e204ac0d30f01 0x283a04cc8c706fe 0x36c0d5845d0042 0x2ef2010c4e514fa))) (q (q (w 0x2b603f815b00b6 0x21a44308a9110b9 0x2f205fc34b016f 0x37c15040c397b6) (w 0x12a423b40d38b7e 0x45c084887d0f56 0x36e186830f0206 0x216c06d80d30179)) (q (w 0x3be410845881a7 0x43e0e483a116bd 0x22944558a771825 0x1ba427c80468223) (w 0xfd432b83a9066a 0x264c26984590392 0x8944f641239292 0x34402341479176)))) (q (q (q (w 0x139414a859b07c2 0x285451f8bde81a3 0x21ba0a5c7cb0fba 0x6cc3674095812a) (w 0x6060fc86ce82af 0x1b3a0c3cc2f0d9d 0x3104367419f98da 0x6c646586ce835b)) (q (w 0x1b3a0d9cc5b0d9d 0x2bdc36741b799ca 0x70e31d86ce837f 0x1b3a086c10d0d9d) (w 0x70436741c99496 0x79651986ce8383 0x1b3a0f5c3490d9d 0x7dc36741ed98d2))) (q (q (w 0x7c62c786ce83df 0x1b3a05cc0b90d9d 0x6ec36741f78c72 0x7e61a386ce8377) (w 0x1b3a0fec8a90d9d 0x8fc367420b937a 0x32e06586ce8423 0x1b3a10acc6b0d9d)) (q (w 0x77c3674225860e 0x8ae43986ce83bf 0x1a9a116c2dd0551 0xb0c12b423f84ea) (w 0x10843aa42438fca 0xb04557879d0b96 0x9163e780bb057a 0x352a12cc68f0fb9)))))) (q (q (q (q (q (w 0x14a130c8710b5e 0x1b7c4b886ab0356 0x19e432687cb10d2 0x21941ab8183146a) (w 0x141c2cb40538fde 0x40c14d42718a1a 0x37c36f80bf053e 0x217419a8a350c9a)) (q (w 0xa444d1428f90d2 0x19e425e871f0eaa 0x60c0e94297946a 0x25c42f286df003e) (w 0x18bc3318296803f 0xa541048271146a 0x2ba42ed41d389ca 0xa5e22983a305f6))) (q (q (w 0xa6e14b84530609 0x216c21b85730eb5 0x1f946b18808853b 0x37c31442a1845a) (w 0xaa63f288f9054b 0x1e6c13983f118a9 0xb1e1cf86890fca 0x38408c80050c7d)) (q (w 0x11bc2e3820301b2 0x1f5a002ca350c5e 0x60c01140d98b82 0x19e412b8c0b057e) (w 0x139414a8271146a 0x1ac3e540238412 0x16aa070c82d10c6 0xc7c2034119880a)))) (q (q (q (w 0xb2607787d6857f 0x1afa16dc26f1621 0x19344b886df0226 0xa541048271146a) (w 0x286403642e989ca 0xb2403586bd0936 0x38410484e5052a 0x10344fc42ed9842)) (q (w 0x17b4028859b06d2 0x237444f8a191052 0x1cc35e880513a2 0x117c57386fb049a) (w 0x139414a820904e2 0x38417682c91842 0x132407082ed009a 0x111c54240519842))) (q (q (w 0x5041028257022e 0x82413885df09ea 0x1ce2f984e5052a 0x144264803d0591) (w 0xe5c08982f880a3 0x19e406f85e50306 0x386104822d146a 0x1f0c16182fd0009)) (q (w 0xfb42cb8d4701c2 0x139414a84f50b36 0x1b2070c22d0412 0x1c0c07083df0122) (w 0x13d4104812f1a8e 0x136c22a882d0e7a 0x139414a8051045a 0x149446b40519842))))) (q (q (q (q (w 0x45e0d788f68123 0xa3c097c43f006d 0x132412687cb005a 0xb2c588414180a2) (w 0x60c16d82568307 0x21c41a98a5300ba 0x21a4175886b0282 0x308457386fb10ca)) (q (w 0xb40e9812e8283 0x144610824d0fbe 0x10f42748a20835f 0x8c3ee82730f26) (w 0x138c12681af09ea 0x143c2df41d380a2 0x1af424a87bb0eda 0x1e4a147c7df114e))) (q (q (w 0x10f4510827302f2 0xa3c27a80230fba 0x82413884e3049a 0x30840c484e5052a) (w 0x1acc253806d03a6 0x30842728295096e 0x74e0a0820900a2 0x1af43c984e90f71)) (q (w 0x222401187dd04e6 0x34e06987ce8047 0xb7c00fc01f006d 0xb1c34285b70eee) (w 0x28d433c864d049a 0x139414a859704e2 0x111c00f428f8412 0x95c396875504de)))) (q (q (q (w 0x934274802b140e 0x9c451a86790c9a 0x34c27282950412 0x28fa00fc39f0d12) (w 0x7c14742c9805a 0x134028802309ea 0x7e0a08c2103a6 0x45c24a843f0edd)) (q (w 0x62427a87dd114a 0xa541048271049a 0x178c174418989ca 0xb6e51a864d12e2) (w 0x1340c48453051d 0x1340c485970592 0x14461084e5052a 0x7c0e981410412))) (q (q (w 0x4be10b812e803f 0xbbc02a85890769 0x166c2cb840f07de 0x139414a89490d62) (w 0xdb42a385630d2a 0x6ba0c4cae70df6 0x6be028814101a6 0x1f544af817b1029)) (q (w 0xda0bdc02d0eaa 0x1f5412682db00e6 0x6bc0bd812f1002 0x28d4317824d0046) (w 0x7c02884e5052a 0x1ec2039c1410412 0x1f543b286bd09f6 0x13d42cb82c9025e))))))))) (q (q (q (q (q (q (q (q (w 0x139414a80d30046 0x14400f8209009a 0x5046108073049a 0x13659b868e8047) (w 0x1ce126802d0fc6 0x29fc06f84bf0929 0x29f412680370a7e 0x139414a820904e2)) (q (w 0x934039811681a7 0x1cc21f80d280e7 0x14400f81410046 0x1a543fc401f9842) (w 0x252011c1851002 0x58442d829d0652 0xa6c0164073845a 0x8b4039820914fe))) (q (q (w 0x139414a8161096e 0x94c39240739842 0x2fc42e8335042e 0x3084434886b10c2) (w 0x8b40168a7e812b 0x82461084e5052a 0x1cc04a829b017f 0x30842728295096e)) (q (w 0x7c116816100a2 0x21bc3a5826080e7 0xe7c393824d053a 0x256039801f00a2) (w 0x139414a802d0295 0x1db2069cc2100e6 0x1f7c44686e50ae6 0x37c0708104822f)))) (q (q (q (w 0x532082c22d02ca 0x28c41b481ab0a5e 0x294c30c851b0e9a 0x1f9438b83410586) (w 0x13d42cd81050fa2 0x1bec53e839f0e6e 0x824138822d15ce 0x45c04b84e5052a)) (q (w 0x14426480d300de 0x308400f8073012a 0xcb407088c6812f 0xa8453f811702ca) (w 0x82429f80bf045a 0xa5402880730992 0x25c16e809509ca 0x7e41d8c21003e))) (q (q (w 0x1e02028c43f0059 0xb2039c27308a6 0x25641687cb053a 0x226427085730ee5) (w 0x2fe01687ca812f 0x22ec0a382410ba1 0x34e00f8c21049a 0x41605f80e1937e)) (q (w 0xe5458786b50ddd 0x1fbc43180bf0bbe 0x1cc029412f90ca 0x281c1bc8037074e) (w 0x21943f785df072a 0x21ac438812f017e 0x934082801f1842 0x14c314885c80a7))))) (q (q (q (q (w 0x21a41bc803701be 0xe54503824d025e 0x21943f780bf0bbe 0x21c4610886b003e) (w 0x60a029c7cb020a 0x294c2a486df00b6 0x145c02884f9006e 0x18b42b087cb00a6)) (q (w 0x4bc57386fb1292 0xe545d286eb049a 0x21ac00f80bf0bbe 0x21c461087ef10ca) (w 0x8fa028c095020a 0xb43ee87e30a5a 0x1f74026820e80a7 0x20ec029404d849a))) (q (q (w 0x169c3f2405381c2 0x1441cf8689014e 0x16e0168c2100a6 0x13641d802d009a) (w 0x22b405882a9006d 0x7c12684c9007a 0x1ce61086e300a6 0x23cc0d583330a3d)) (q (w 0x1a4c10380690b0e 0x1bb42c887390922 0x29f451a862f00de 0x1cdc16181e709ca) (w 0xe7c34485a704de 0x169c11e811300d3 0x14400f80730586 0xe7c344804d0bbe)))) (q (q (q (w 0x1f92039cc2100a6 0x1072039c07300a6 0x161c37588f3049e 0x164431387390406) (w 0x28d4317806f00d2 0xb0c0f384e514fa 0x1a242d3826f0e6e 0x14400f8073073e)) (q (w 0x1342ef8c2100a6 0x1a42be808480d3 0x1642034c0530fca 0x79c2ef806f0b02) (w 0x9bc161839f0e6e 0x3084029801f04ae 0x14403482c3009a 0x14c028801f0efe))) (q (q (w 0x1a602685df1842 0xbf42c882010009 0x1bc2b080ab090e 0xb0c0f3817302da) (w 0xf7c116839f0e6e 0x1aac3eb400589b6 0x23742c8826f0402 0x1440288d113a2)) (q (w 0x1a41168a350cf2 0x3084029804d0bbe 0x1e72002c051003e 0xf3c3e784210582) (w 0x1d24028802d0eaa 0x141268c21003e 0x34c41d86e2809b 0x12026cc21009a)))))) (q (q (q (q (q (w 0x1ce2034c05b08a6 0x1f943ef87c30fb2 0x1e543bc873880e7 0xb1c161868503ce) (w 0x177c1cf873700d2 0x7c028804d00b6 0x1ce43e0404d9842 0x1a9a02dc7bb0f6a)) (q (w 0x2ca41c9857f0a66 0x145c04786270822 0x96416180e71462 0x1f7c3e187d90fca) (w 0x9340168b370fc6 0x2b9c4f286fb00a2 0x1a6610839f0e4e 0x8e4100898b08dd))) (q (q (w 0x15840f3808f0b22 0x1bc04b81170586 0x2b9c4f280690bbe 0x14028801f049a) (w 0x3084029804d05ba 0x7e19182be800b 0x171c12b823104a1 0x2122026c1090582)) (q (w 0x132400287c900d6 0xf4042803880a3 0x132400287c91092 0x1f5c26480ee8073) (w 0x144264803b007b 0xe4264803a80a3 0x1f2201cc03d00a2 0x1cd201dc02d000a)))) (q (q (q (w 0x1d7411381a90946 0x1f4461087df06b2 0xb43ee87e30a5a 0x132401d8b97129a) (w 0xf41158366807b 0x13243ee87e30076 0x126c17b403d805a 0x9f40b78a3d04ae)) (q (w 0x1f7c1ac82270d5a 0x1f8c01c84e31842 0x157439386890fa2 0x253401687cb0fba) (w 0xf4264803b172e 0x5bc080879c80a3 0x31402881c50d5a 0x1a245a18755007a))) (q (q (w 0x1f2c3e7855d1292 0xb426480390fc6 0x13243b0403b8076 0x4241608204807b) (w 0x212c3e484270f4a 0x146002883d0fd6 0x14e01c843f0075 0x238c3ef804d0f75)) (q (w 0x1ae21f803880d3 0xac042cc430c51 0x132442d885d0eb6 0x12e43c24095844e) (w 0x15cc22987cf01b6 0x21d4015873e812f 0x1a8450340a78992 0x9ac13680b504ae))))) (q (q (q (q (w 0x2c639a82691362 0x2c405ac0c50c51 0x29c19a86190352 0x28d4326809700d2) (w 0x16ca034c0511842 0x26c408f826d1b5a 0x18640d4873504d2 0x13243b083350eda)) (q (w 0x1d8405a8a350d22 0x31406140bf8992 0x18640d480bf0162 0x1d543b083350eda) (w 0x14c113809500d2 0xec26480511842 0xac49840698072 0x21a44448227012e))) (q (q (w 0xe403480958ed6 0xec0298a350c9a 0x14d44a7826880d3 0x310c3ad82890522) (w 0x89c42d80b7018a 0x25e26489491686 0x36c25c84530f09 0xb0414887748163)) (q (w 0x364406781fb140e 0xe405885730d6e 0xb3a058ca350c9a 0x1f542b98c3b1842) (w 0xe402880b10f9e 0x14c4a486cd044e 0x2de034803b0992 0x1d843b284c10ed9)))) (q (q (q (w 0x252436684c91842 0x14404b80b70eaa 0xec02982270072 0xac63d403b80d2) (w 0x89c08486290d96 0x109c421802f0f4a 0x1324002883d0f92 0x91412140518322)) (q (w 0x1f8c03b80ed170e 0x2554279828480a7 0x1c9c5a18053044e 0x2e5c1cf8949129a) (w 0xb43f187cb0fa2 0xec01c84c900a2 0x1a6042822680a7 0x16a03bc4a703e5))) (q (q (w 0x1dc50380730996 0xac05384bf00d2 0x177c02881910ae6 0x19345cb8227129a) (w 0x1d42028c039146a 0x1d5431480cf08a6 0x89c01c8051007a 0x14c61089bf087e)) (q (w 0x25201ec0390076 0x1f740168a350c9a 0xf43ee802d087e 0xa34401403d8072) (w 0x1d6421f8469009a 0x211c0168b050f4a 0x21043e484271086 0xe4002883d1096))))))) (q (q (q (q (q (q (w 0x1a3a026c03d0992 0x64a028c7e3170e 0x1443e784510336 0xe401680518eaa) (w 0x115c1e180fc80a7 0x21ac2b9836d0bfa 0x216c3e5885d10c2 0x265426487ef10ca)) (q (w 0x16e4a486cd172e 0x136026803d0161 0x1ca034c7491399 0x89c2ef805b009a) (w 0x3084371806b00d2 0xe401d803d00a6 0x1dcc3b48738809b 0x1343ad876d00de))) (q (q (w 0x177c01e806b00d2 0xe40298c210dc6 0x1ce447c404d8076 0x308437188f300d2) (w 0x237c016806b0bbe 0x1343ee88691016 0x20ec01d8039007a 0x30840f485088073)) (q (w 0x1c0f681bb03de 0x58400283510012 0xebc39e89730106 0xe400283510fae) (w 0x1f7201dc02d0fc6 0x20ec01d802d00a2 0x6a405a82688077 0xa2461084db0c32)))) (q (q (q (w 0x11542188335075e 0xd4401d84c9045a 0x9a201ec0050072 0x9a2026c0e903c6) (w 0xd44144897700e2 0x1852028c0050072 0xf7413281ff108a 0xb0c04785ad169e)) (q (w 0x76c1ee805107be 0xebc144804d105a 0x141a88c2109b6 0xa2401e83d50072) (w 0x1401c8351075e 0x15cc26840058076 0x1601c803b000a 0xec4b9845305f5))) (q (q (w 0x20ec002403b8072 0x114c01640058076 0xe412a87cf060a 0x173c4034005800a) (w 0x1e2c5488792805b 0x1aa445640398f0e 0x186201dc89f0f5a 0xf647c88ff1952)) (q (w 0x1752028c2990009 0xb644f584b30cc2 0x15c43074053800a 0x12cc6d689b90dce) (w 0x1409282d913d6 0xec4131849680b7 0x295c12b406b9672 0xadc24082bd1672))))) (q (q (q (q (w 0x3442af81ff0f52 0xe7c36c84f50e3a 0x206459c406f800a 0x229427f84d300e3) (w 0x213c47b88df0f72 0x24741f0814300de 0xe7c36c868918b2 0x1ea2037c4e5052a)) (q (w 0x74438e855f0ab6 0x2f405687f680e7 0x1f7440588df114a 0x174c1178073109e) (w 0x40c1578c470baa 0x265451a864d00de 0x140e88053172e 0x29bc07c84fe80a7))) (q (q (w 0x1c9c344884911b6 0xdc2fb80d880df 0x2441cf806f00a6 0x36b42ab8bb880a7) (w 0xb644cd89eb0966 0x14a039c005024a 0x6e40ec8c210992 0x16c0394053800a)) (q (w 0x14e61080530e7a 0x46c4b482bd03ad 0xe7c344855f0a16 0x295c353405b800a) (w 0x242c013805b161a 0x1c2c2968ad11612 0x13d45cb894d073e 0x8a46328cb880b7)))) (q (q (q (w 0x77c3b88481033e 0x2e445581271672 0x13fa03bc0050622 0x237c3dc88a500e2) (w 0x1ad402d884f1016 0xe7c36c868900ee 0xe7c037800515f6 0x2bec39e80910622)) (q (w 0x308402984c9000a 0x23dc1a9890480a7 0x32dc5228c0e80b7 0x1c9c42888fd11fe) (w 0x206c035406f873e 0x2c2428588570fca 0x1c741a989c1008e 0x19341cf86d909ea))) (q (q (w 0x2e5c37f894d146a 0x2cc452406b8d6a 0x342038c06b11f2 0x13d4568803f04a6) (w 0x1f9445688f904ea 0x2e5c4a6845f10ae 0x237c377403f80a2 0xfc1a98b77088a)) (q (w 0x50c1cf87370d6a 0x3d40928c5907c2 0x16c272829500e2 0x1c7201fc00500de) (w 0x1152038c8d513a2 0x1de116843106b2 0x1bc02d8071007e 0x25340e881b90992)))))) (q (q (q (q (q (w 0x2c4201fc005172e 0x1f9446e806b015a 0x9c408882cd115e 0x4940ff822f01ea) (w 0xaf415c82b512d2 0x19341cf86891062 0xa545cb8995146a 0x144037803f09ca)) (q (w 0x2e5c4a68077000a 0x2cc07a406b80de 0x22ac46d8905024a 0xfc03580b9041e) (w 0x308402984c9000a 0x229405987b8807f 0x3162029c0a506a6 0x257415d85bd027e))) (q (q (w 0xd4c3f2406b800a 0x21627a88f880ef 0x12038c07111ad 0x864002408f8426) (w 0x25e10d8004812b 0x12053c2d30009 0x78400240b185a2 0x2de3328004816b)) (q (w 0x1205fc1290009 0x49400240c3824e 0x34e1588004819f 0x1206dc2ad0009) (w 0x47400240e18242 0x3a615a800481cf 0x1207cc2b90009 0xb6400240fd856e)))) (q (q (q (w 0x42615d8004820b 0x752088c2b30009 0x87c002411380a2 0x4760ec8004822f) (w 0x1208fc1b90009 0x87400241218446 0x49e1558004824b 0x12094c2d70009)) (q (w 0xabc002412f85aa 0x50602889a6827f 0x120a1ca290009 0x1e5c00241478d92) (w 0x5363f080048297 0x120b7ca490009 0x1bc400241739026 0x616189800482f7))) (q (q (w 0x120c8c88f0009 0xd8c0024193927e 0x6ae2de80048337 0x120d7c0510c39) (w 0x129400241b995f6 0x71626280048377 0x2c420e9c9010009 0x240c00241d580a2)) (q (w 0x7662b6800483af 0x120edc9a10009 0x365400241bf837e 0x7864d9800483bf) (w 0x120f3c9e30009 0x137c00241c38386 0x7b64ba800483d3 0x12033c0670009))))) (q (q (q (q (w 0x2c0c0024107820e 0x7ce506800483df 0x120e4c1c90009 0x287400241fb92d2) (w 0x80e2b380048403 0x120f2c1e50009 0x289c002411b8236 0x81e2b88004840b)) (q (w 0x12104c2470009 0x27ac00241eb83d6 0x85e02886c28427 0x1210cc6a30009) (w 0x150400240318062 0x87641a80048437 0x1210fca650009 0xcc00242238712))) (q (q (w 0x89e18880048067 0x12007c00f0009 0x17a4002405f80be 0x8be5c680048457) (w 0x12118ca950009 0x2a8400242399666 0x7c60f88004847b 0x120a2c1450009)) (q (w 0xa0400240b98172 0x7de0fb8004847f 0x120fcc1f90009 0xd7400241fd83fa) (w 0x90e32980048483 0x12105c20b0009 0x360c00242118422 0xe0018004848b)))) (q (q (q (w 0x120bac1750009 0x6d400240cb8196 0x8d611a8004836b 0xc0a123c99b0009) (w 0x894002424f80a2 0x9462558004844b 0x1212ac7310009 0x1443a7413d827a)) (q (w 0x164c6800484b3 0x6220c1c0510305 0x3084048405180a2 0x12bc1fd41898992) (w 0x11c427b426188f6 0x2f430680c5095e 0x9861308103027e 0x1f1c24085890c49))) (q (q (w 0x11c2af836504c2 0x1abc0e884f50e3a 0xfc610801f0312 0x4fc23d401f8992) (w 0x11c2af83650c1a 0x2ce427a871d0902 0x1b6400f87d10fba 0x62426481d1073e)) (q (w 0x10b41f08c58803f 0x1b7c06f83350206 0x157c1b28261006e 0x227c50c871d008e) (w 0x7c42487d711aa 0x25245a18a350c9a 0x47c0e8803f1842 0x41a00fc1890992)))))))) (q (q (q (q (q (w 0x152c59c83650902 0x14c0528561156a 0x2e5c37f839f0db2 0x62400f807100a7) (w 0x7e26481d11842 0xd4c1b2824707bd 0x136c39e84550cda 0x7e61081d1003e)) (q (w 0x1c646b84c90a49 0x1b2052c7f90c6d 0xec4240861904a6 0x11c02b80a51672) (w 0xa541cf86d909ea 0x19340ad801d09ca 0x40c05e80d5146a 0x111c3c9405780d6))) (q (q (w 0x40c05e80cd00ae 0x15e0dc817100d6 0x284051840b0b35 0x1540d7406d81aa) (w 0x17dc01b805700ab 0x19340ad801d00e2 0x40c05e806d146a 0x6e439e84c900d6)) (q (w 0xda02bc4e5052a 0x212410686df088e 0x15c038ca350c9a 0x1cf4264806b0206) (w 0x67c3aa40578372 0x2ce4240816f0016 0x15c3e887d70d2e 0x132403580bf0186)))) (q (q (q (w 0x1b640dc82270e7a 0x2cc453400b873e 0x14a02bc8ff0f76 0x2c038805700aa) (w 0x19340ad801d019e 0x40c05e806d146a 0x14e272829500d6 0x14c02bc4990fad)) (q (w 0x2c264806b019e 0x14e610803f003e 0xf7c06784f50289 0x14c26d873d08aa) (w 0x1bfc01f801f0016 0x30841cf8b970e6e 0x85c47480368017 0x192c53787b30b5a))) (q (q (w 0x2dc08c401f9092 0x4d4482403f83f2 0x34c556405391fa 0x208c00f40718aa6) (w 0x73406c872701be 0x7e01b839f146a 0x47c264807100e6 0x1ce61086e30016)) (q (w 0x1f443f281230fbd 0x74422f808b0fb2 0x237405786de8117 0x23544688805113e) (w 0x193404580a18fae 0x1c401b8a35039a 0x132403986e3023e 0x311a039cc210016))))) (q (q (q (w 0x22e2e288bb024e 0x1bba051c0df03b9 0x2b841ca8b390a5e 0x1f443ee87e50fbe) (w 0x73405187c30fb2 0x28e1cf870b0db2 0x193405180a11091 0x47c0388037146a)) (q (w 0x1b8c08e808b0bbe 0x2c61084c900e6 0x2861ff8a9c80e7 0x1c9c59f83a114dd) (w 0x23a420485ad073e 0xf8452640a38dc6 0x25244f680a59686 0x1b8c0518037003e))) (q (q (w 0x6e4264800b1842 0x28b459f401f80e6 0x2132051c6d90e4e 0x2aec1fd40af80fa) (w 0xe8401d40b387fe 0x40c0678447041a 0x1b8c01780a10166 0x7c264800b1842)) (q (w 0x2e415180f8805f 0x15a01dc39f0d12 0xec08180cf0dbe 0xdc51a81cd0c9a) (w 0x25c4057825a8077 0x15e33c864d01be 0x1f643f283950fbd 0xaf8f86)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,284756435760206054652947726367),(1,1121496924073320583),(2,139100167577754),(5,8486511200632468586611),(7,9731055646),(8,98967590600843),(10,98967590600851),(12,94018043199622),(15,76473044601825927768752160),(16,4464575966838048153607),(17,109415830383344830013825059),(18,995415378846400626),(20,10469916705),(21,1013430325701976209),(22,69521499593425204844478585),(23,69521499755592728339464224),(24,136901480046743),(25,100614911615090),(26,1008919572738474014),(27,14362787926),(28,6937153602761000472082443011293206),(29,41875712474326681608546194871484235808),(30,623992510446709197962950139942),(31,68312389355923178370678898),(34,74055340563570306096980055),(35,58830449360938),(37,38217617328557022269302265889866113050),(38,101167351931015),(40,284758551601791847586303959090),(41,109417084951158448426926122),(42,23640708079622),(43,130872492258112076916195359),(44,58830448975883),(45,76171477256676090655367210),(47,139103321907373),(48,1013431426891833538),(49,8486470661088258187378),(51,103366375071858),(52,626472924144767593486627815538),(53,70730241049201681710137459),(54,916146359717950851494646571027),(55,76171477274750966800736362),(56,579424250775008486667003707506),(57,69521499755581182661976096),(58,76473192180268372774330513),(59,9297676985937546264606),(60,74961887300278891743961121),(61,51989713904173907562283144),(65,1117019163707097185),(66,9298194909241348546659),(67,66526963490848),(68,9731956871),(69,76473745623140571819630706),(70,3800448163982594023455),(71,12282405043),(72,1053965471932301344),(73,517964540790104090),(74,12148170899),(75,12148170866),(76,9298194960917522554912),(77,7896026202249666093086),(80,9298276030116714438770),(81,1020137554258399569018685759520),(82,15828342359169393147991),(83,16980091061),(85,68726658138172),(86,100955857912324294663462923),(87,76170960252442765550682142),(88,12685058205),(90,1925291),(91,873796743262683250),(92,1117019162834845816),(93,544992183787651104),(94,17594266632214),(95,14698111115),(96,12214755382),(97,14698111123),(99,450639494108667310295430193177),(100,9187491979033595887731),(101,1022409484927189106),(103,14698127515),(104,66194370739048437453832234),(105,12013887643),(107,9298086808005273829408),(109,12685041819),(112,10537361547),(113,212942008510136900825406062598),(114,1013430325702000673),(115,10537361555),(116,12617924778),(117,15033024545),(119,113256207482910),(121,8302003214303781601414),(122,1135043456009134108),(124,12617859226),(125,623992510004023364042332168222),(126,12617924762),(127,123709756244001),(128,1013428126678753425),(130,16980091037),(132,11946770586),(134,7932924208294927843466),(135,12987642854858214350880),(136,103366039781530),(137,19998793738),(138,10551893424771143294983),(139,12282388594),(141,139104060088490),(142,1417387),(143,1400971),(144,12013690994),(146,12282388627),(147,12685041835),(148,16980091053),(149,117659959230487),(151,12684992669),(152,2028466291749516082574179912728582),(153,70730646958599258543751206),(155,76170960720874311200276522),(157,481935193277063238),(158,138550747037810),(159,12684976283),(160,1008910230916923488),(161,101167351931027),(162,114861309292472126491418722),(163,124258908299378),(164,4969747492410194540301355496652940),(165,100616455241842),(166,120410080436338),(168,175925887434784),(171,11342766215),(172,1288047087694594070),(173,1288047087694594062),(174,1288047087694561294),(175,1121514516997644435),(177,103371644061222677013782550),(179,67705601940171652054917151),(181,436899197472727065),(185,9335043409226149085298),(186,9335065917876558078105),(187,981897974974726176),(189,6973688968326947758134),(192,1400999),(193,563004933096693770),(194,93468824330354),(195,118211594076294),(197,873790146729820294),(198,111832242766699426004688923),(199,873796743799586950),(200,1139547610090496114),(201,12617859219),(202,873791246241448070),(203,873793445264703622),(204,873797843311214726),(205,136904365744242),(206,1139547610358931637),(207,93469830946951),(209,1139534415480955025),(210,157240565883023),(211,107214464712872),(213,100065894031475),(214,100617260572807),(215,23640708038662),(216,134153439166578),(217,118209782366343),(218,136901479989383),(219,100063947628598),(220,139102919147677),(221,100617327837352),(222,10551947481160811274251),(223,12617883795),(224,623978908260229530410198089862),(225,873801694085070982),(226,824252201572737178),(227,76170591758964634859864094),(228,873799495061782666),(229,981902925864427635),(230,123159128227894),(233,134155586691186),(234,54979071401994),(235,103366375325810),(236,101167352037490),(237,139100369076378),(239,118209849516179),(240,9298276030114297864306),(241,12282290311),(242,986401580373958803),(243,76171477045021203363840114),(244,120960977576075),(245,14698299531),(246,124805107114118),(247,118209782268051),(248,139103321825395),(249,100616723710066),(250,1139547609687883890),(251,1139511321508798578),(252,106664104706182),(253,846776797584769139),(254,873801692138750066),(256,1053962723153600659),(257,986388935117963421),(258,103366375194738),(259,1067481768238956659),(260,12281856078),(261,129753983197329),(263,136354475212833),(264,15032655902),(265,139102919213213),(266,93469629620359),(268,136901547188390),(269,833260500540514458),(270,6752278526787587194994),(271,819748601005752435),(272,409868250168680467),(273,1135030261802688605),(274,9298167893141075263549),(276,9335043393282626437235),(277,1013430325702033565),(278,704545),(279,139100905734177),(280,124259243548786),(281,486447589735653418),(282,100616723734642),(283,11437526309087281037343),(284,139104597278877),(286,1017933376915955826),(287,138555109597298),(288,123709756686493),(289,93697433009155169958764575),(290,873798945037435014),(292,856757880895007686586643243027),(295,8782565635006296249892509514383366),(296,139099832139930),(298,12282126450),(299,4026990624),(300,896300930824261719802469498886),(303,53332421509149),(312,203417369485362),(315,127248593081348227099713558),(316,1139534411253096476),(319,9150125523854927757336),(325,1121498023584948377),(326,4612167953620597448730),(328,1139534413803233425),(329,136351858475160),(330,3449203),(331,136904298741793),(333,16711950369),(335,47834259308566),(338,463918595677020191),(339,9150566911256583331915),(354,86446092236734625036361754),(359,856725237389638826925274415130),(366,1761313),(367,123709487775768),(368,116004315774998),(370,120410953392282),(371,1925315),(376,12987070831176561827872),(377,968375087236792467),(378,123159127916625),(379,13873091075089707622461),(381,10201727009),(389,12322906976431257542670),(395,202316918300751),(396,12322888955435275247623),(400,13873068562593222656030),(402,100617260679225),(406,37783175096029308653264927),(407,7342786935925309054956976483131407),(413,119860928594035),(421,343),(424,12214255649),(425,563013182521401386),(428,108203325485547936780312655),(432,569518312461471699435135221875),(448,1067473522573025395),(450,7261716727097430492021553269260367),(451,1053955576194228362),(453,5839142934),(456,8486470648441726771297),(458,309521281802273096545536852000),(461,9335065929424651698336),(463,413),(464,6510207008),(465,136904298823874),(470,118207701319704),(471,15033630753),(476,1504245711217672206),(477,8458388797232750554108603306311706),(480,9335151509913944686795),(482,2332732150294759437663192710643743),(485,5755947167478973161532),(487,1116992767172804638),(489,85771570913311),(492,109412398879115155631464527),(494,9731956875),(495,138553498501153),(508,118211795902578),(511,120410953375858),(522,579422134970316159343226077299),(524,981897974974251037),(531,123707273224246),(532,188022327394326),(535,1558295504352788506),(536,123159127375905),(546,563016481593188412),(549,136902889455769),(550,98968060395688),(554,126458870415393),(556,6510215200),(558,17594266599438),(567,30790016974870),(569,8634112118189757710366),(580,626472621396740794924316057715),(588,76170591704893951540723742),(602,8560118005452541927559),(603,9335106467319594090611),(609,1053962164874338334),(611,8486430098998354518038),(612,207),(615,13356005718149586182223),(616,136904298430497),(619,70730646931632084994351118),(621,128657893703713),(626,420),(627,1035941169831591958),(629,76473708689102436239024185),(630,563003285842821152),(631,1441220603993653277),(639,1441218405239021600),(640,563016480787800143),(644,11409866894),(647,1013416579323601041),(648,8043591158639566749851),(649,98967590625448),(650,986399382491603098),(654,470998320466051795553780915749505871372314),(656,27506272499040244306853919),(658,1053955569616691232),(659,9335065917876289609761),(670,136355080093896),(671,7505070978810781986970028349177906),(674,32989040082969),(679,116010826260627),(680,1121520564311597170),(681,1017933926738837618),(683,130305953980587),(693,1747451636638908488),(697,1121520015293784209),(698,130307833036972),(699,98967590600871),(719,134704335839346),(721,134155586912370),(722,134155586650226),(725,124258908258418),(735,1013393482733314071),(738,139104933027954),(740,856730677555863171585989828686),(742,1135033557250302054),(746,76473708729631534216478835),(748,517970588104056911),(750,101167351849095),(753,517972787932028935),(757,247715023680618510),(763,4665508868243878890834544677879839),(766,3948067152569081397327),(767,8301854571868054609943),(777,14942272545964605792262),(786,53332488618016),(788,56630687948822),(790,3514655),(792,37782879880570134554337340),(794,12415631392),(800,1393953121746632990587091135090559083788517382),(801,11437373169657520111647),(805,1117015865104793657),(806,3547423),(813,3186987),(819,66524480462880),(821,409871001766641678),(825,101711335620639),(826,1135030266030686301),(827,86441553801710807428620317),(828,3547447),(833,8486484108109022879766),(837,1135033558055673912),(839,8121016376),(840,3547457),(842,109412029908202684592807978),(843,80273610948638),(846,68727262240860),(847,63779392602162),(848,1139534415481421978),(850,68010120953423849584844822),(852,68725986557981),(853,11437373169657520209951),(855,1035941170838773792),(856,3514703),(857,139103322202307),(866,1117015866715602976),(869,6715263409007521685530),(870,3514715),(873,66528238559257),(875,1116972981198831736),(877,9298212941231439978587),(879,10551929453568162258970),(881,15705358563),(883,136355885244595),(889,101167352135815),(891,76473708729649128483160243),(893,3416427),(895,3481963),(896,123707272380444),(897,123159932780577),(899,124255217016946),(900,1630431714076123171),(902,47833453879327),(904,104580717400684026562592794),(907,1035941169831927838),(908,3416435),(909,481935743771099215),(912,69521277926230652866912298),(916,1873550777474736160),(917,70729761325728686972256298),(918,11807033199946923212832),(919,990912328974418034),(921,124259109585010),(925,927841585306673206),(926,15033663521),(930,100616656593031),(961,3948067155867884773455),(964,614088990132480244039597957207),(976,9003029041347177382002),(990,16617195862012035563948715911994892294),(994,136351656902713),(1005,76473708689095835007574039),(1027,1008886590141939808),(1038,1135006073687965820),(1040,113256207884318),(1043,76169041795563252294844470),(1045,10552591570132613808154),(1048,792357794184438939187734347808),(1052,1139547061006073971),(1053,231),(1055,579425459663894030720105799722),(1071,819734302857355287),(1113,1666451723256750181),(1117,1139547610090455154),(1161,1117019166458323040),(1188,428),(1190,3481959),(1191,76171514150199426742018163),(1195,100617260548153),(1196,990912328974811250),(1200,1139534962821079154),(1201,8338910223695174844530),(1205,101167352135703),(1208,10551929453568162258958),(1209,15033565217),(1216,916151800548384049514618216498),(1220,1139547605325471858),(1223,963850593868234838),(1224,6752269527285920596103),(1238,1017933924591100018),(1247,227),(1251,14765744323),(1262,1013430876397346969),(1266,3416445),(1270,1139547610090717298),(1277,3416411),(1279,851280397144834163),(1290,1053905541636317214),(1291,1103481976277581939),(1292,8634112177563386011744),(1293,8265123215508995563547),(1301,128651249950750),(1306,432),(1309,445884951620042758),(1310,113648325319807451179450398),(1311,1135043453391888414),(1313,810742502202212376),(1315,13651153631026661179442),(1318,12618608887593540706386),(1321,1630371791766306890),(1323,1117005969499996217),(1335,113648177664786774172270688),(1336,12765664862997775466522),(1338,9150638968851158327395),(1341,8080637785666051260531),(1342,3449191),(1343,916146359718112981084990226462),(1352,103367400792108542871592982),(1353,1053941280395296874),(1358,1135043460707532914),(1363,104576695564619044209549341),(1364,100063678767134),(1365,7158165463545855164550),(1367,1139544861244612796),(1370,70730646877534465519370282),(1373,120410617782426),(1374,851278746333962378),(1379,1540278906819698713),(1384,13208413755560050876454),(1395,416),(1401,222108060123170),(1404,1657384043413250121),(1412,1612355193965133894),(1413,1396146674501828630),(1415,6510313504),(1421,927840490828922958),(1423,12282306727),(1425,9298212975317508284491),(1434,828762948898177171),(1436,1585320401323024416),(1438,13873068562588792979486),(1441,3514711),(1447,1121530463070388391),(1456,1540287703248683087),(1462,8265123242997524987979),(1466,119861130453138),(1472,1135043461982617789),(1475,136349642858526),(1476,8043744286519219970071),(1477,9150553435097082044446),(1483,424),(1488,130306826453197),(1502,1504255607157899278),(1523,873796744135131270),(1552,235),(1563,98967590600734),(1564,1008905284121591904),(1571,1139544861848338604),(1572,1139544861848338603),(1573,130307833036971),(1580,8634062630277010899082),(1602,1035926881885814886),(1604,119857237680263),(1612,8634067138824709456076),(1620,9298194954321929101383),(1632,981870491076845706),(1633,968375087236792473),(1637,1139540463198101692),(1652,1711436585058926621),(1700,9298212975316300472413),(1703,981883686357368922),(1708,1135035762783133774),(1733,9298212923639857995875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577741 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x212c42b839510a1 0x7fc05780570fd6 0x177c07c8109057a 0x215c35487a4815f) (w 0x2cc36f84988167 0xdc0578103019e 0x227a057ca350c9a 0x21243eb88d5054a)) (q (w 0xbc01d8037015e 0x308403984c9003e 0x7fc02b401f8016 0x316406f82e0805f) (w 0x10c4067800f066a 0x47c014897308aa 0x30841a8822d0016 0x11ba01dc4c9003e))) (q (q (w 0x42406f81ff04ea 0xa44b980cf001e 0x8b4005803b041e 0x73a01dc01f06a2) (w 0x145400c853b02ae 0x1bfc2a58365029a 0xa2c0248561172e 0xa41d78973019e)) (q (w 0x47c289808b07be 0x66c26d81d1023a 0x2dc0f4844a8093 0x1134055819f0902) (w 0x3e408482bd025e 0x25cc06781b907be 0x66c0248029075e 0x2c00f84db0076)))) (q (q (q (w 0x1aba005cc210dc6 0xf840ff859b09ea 0x47c20a8c590366 0x139414a80830012) (w 0x31405e8034803f 0x7c08180d304d6 0x7e04181e30122 0x7e00f83a10411)) (q (w 0x4340ff80d301a1 0x4cc1ac81a91162 0x235408f81d11432 0xd65cb894d11ae) (w 0xf844588ac70f19 0x51c10e8071035a 0x2d0c01a8117135a 0x236c44f89131292))) (q (q (w 0x1b8c264801f0fae 0x7e08f800b1842 0xaf41c8863504d1 0xd605c80f9082a) (w 0x1f4044815b0ea9 0xee2848a350c9a 0x240f180350206 0x1a3a01ac083000e)) (q (w 0x27c02c80e304fa 0x9c197815b08ba 0x2b441ac8b090352 0x201444f88d71432) (w 0xd43eb88db11aa 0x2e5c326894d0dfe 0x22c2013c24d146a 0x2d0c1d088d516c2))))) (q (q (q (q (w 0x51c2a983e11292 0x13240138209022e 0x308400586e3003e 0xa1c58f8218803f) (w 0x2cd41258b4e804f 0x30c0e185130506 0x9c08e800303f2 0x2aaa01ac00b003e)) (q (w 0x1162024c6970ce6 0x1240f1821505ea 0x4240f580c3057a 0x2c01a84c901d2) (w 0x1664a782188093 0x94415e825704da 0x1ce01381bb01f2 0x914045c1e30075))) (q (q (w 0xd40398103017e 0x126005801f0092 0x1ce3b381e30429 0x4240f580c3100e) (w 0x9440a288dc813f 0x2fc03982448157 0x1bfc04f81bb0156 0x28641cf8b970e6e)) (q (w 0x9c610804911ae 0x126005801f006a 0x65c0f180330a11 0x15440f582e30067) (w 0x45c0c889ad03ae 0x9c01a82030092 0x2c61086e3003e 0xaf4222823e803f)))) (q (q (q (w 0x33c10980fd07be 0x3aa01ac20f0e7a 0x83c01a811706b2 0x8b45cb894d09b6) (w 0x3084005801f08aa 0x13408f8018806b 0x9c14482030286 0x7c1d7873d006a)) (q (w 0x192c12b400b8016 0xd653a88f6803f 0xd42d78d8b11f1 0x7bc10d81de8093) (w 0xb601686d680e7 0x25609380950ba9 0x27e427835310ad 0x20c4055c2bd01f1))) (q (q (w 0x211c0bd8b0e815f 0x28d434882bd09fe 0x31242d680a28167 0x2c1cf80b50166) (w 0x28e26486c50992 0x10c422a87830e05 0x2c051822d09b6 0x28ea051c0b50992)) (q (w 0x840de82210476 0x235446d8849003e 0x312206aca350c9a 0x16b406a873d020a) (w 0x11c1cf872714de 0x227c46b88c116da 0x74405a80a30fae 0x2e2051c4c90016)))))) (q (q (q (q (q (w 0x2c082873d0166 0x1cf400f80a301f2 0x28c07c82bd020a 0x49c5c081b0803f) (w 0x2ce18b88a08147 0x1cec42384ed10ad 0x22ac15388fc81b3 0x74406c808700a6)) (q (w 0x7c05a8b970dfe 0x10c2029c4c90016 0x38e1ef84550a02 0x2d4029822d0f12) (w 0x14e264801f0016 0x7c005866701b1 0x3e415e80b90992 0x14c05c80e300a6))) (q (q (w 0x4da029c4c9003e 0x212206cc1d1016a 0x3e415e88db09fe 0x38c152822c81c7) (w 0x227c51a869101b2 0x14c42487d711aa 0x7e005801f0992 0x213c42386951085)) (q (w 0x36650b8c4680a7 0x732071c19301d2 0x21e26486c5010e 0x25cc19a870d001d) (w 0x3ae11684550862 0x3084083c3851139 0x3ac1a8411987d2 0x962043c4c9010e)))) (q (q (q (w 0x1bfc0de8a6f01aa 0x84110864d0e4e 0x2db451a839f172e 0x235446d884911ae) (w 0x86610889f1182 0x8b404685d90095 0x2304264889f0042 0x21c3eb88d511a2)) (q (w 0x7e005801f0206 0x11a010c85f08b9 0x1eb427a8005031a 0x7442728295114e) (w 0x1eb408280f9114a 0x30840bb810b0742 0xe8422387868097 0x3340638842810f))) (q (q (w 0x564043c177010e 0x12e51a864d0096 0x132402585f7006d 0x10641d087ac8097) (w 0x4845ba80250472 0x12c45d85c513da 0x3bc2648c210dc6 0x12e005801f0992)) (q (w 0x56428e8087006d 0x1b3451a864d0206 0x2a402a40879292 0x10bc02380510bc6) (w 0x1f7c3ea8a15177a 0x1f643e884c30fba 0x252435886cd010e 0x11e08184c91842))))) (q (q (q (q (w 0x36c5ba802503e9 0x11c45d89ed1312 0x132461086e30096 0x962023c01f0016) (w 0x196c089404b8442 0x15842488af90ad6 0xbc459c80ad06a6 0x227446188c71192)) (q (w 0x1c2c36c8a350c9a 0x21e4a486b1073e 0x43a046cd591569 0x2272054c39f0db2) (w 0x132405440c78d06 0x842023c00b008e 0x5ca023c04702da 0x40c50d84810282))) (q (q (w 0x27b41f0842f0e36 0xe52054c8c10be6 0x2a446e81370306 0x45411082591432) (w 0x132444f8b6d037a 0x2e5c32686cd0dfe 0x1b8c46b8a351292 0x212400f85df1842)) (q (w 0x230440288d10fae 0x227a00fc00b008e 0x8b406f84c90c52 0x21243eb88d5003e) (w 0x13d4025401f808e 0x1bfc47c88ff1646 0x28d432681bd172e 0xe4419d8434808f)))) (q (q (q (w 0x6000889a8153 0x1a540568221035d 0xcac054800106da 0x193427a80231612) (w 0x25344a486b1146a 0x1c2c0598b970dfe 0x20c00d8009073e 0x2b402540018d5e)) (q (w 0x4455803506da 0x25243588a350c9a 0x20c00d8b970dfe 0x7fc0d9400182ee) (w 0x28541ac80510fa6 0x43ee87e30fa2 0x2e5c4a6809102ee 0xe7c38580b30106))) (q (q (w 0x229c6a48b388003 0x10c41ac820e8047 0x411684db08aa 0x7c0058b97129a) (w 0x19aa000c4c91842 0x6f412c80810672 0x227c2ec822d0442 0x230446b8a1916da)) (q (w 0x1bfc00087d711aa 0x132451a8b970c9a 0x2e02000c00b1842 0x7e4033823503ee) (w 0x1ccc0d98063005a 0x45c11e81d3074e 0x308437180010412 0x290a000c01f0016))))))) (q (q (q (q (q (q (w 0x6640cb828902d6 0x9c34b8aab131e 0x12e6108524805b 0xe08e800303f1) (w 0xc405e81030211 0x72c2844031818a 0xc41b081e300cf 0x4a40df40838006)) (q (w 0x157c1054015802a 0x97c2a387550f3a 0x208450a84c3186e 0x20c37f87dd0fa2) (w 0x30845cb804b02ee 0x12e013819d002a 0x23cc45383c51171 0xe7c38580b3101e))) (q (q (w 0x7fc028853e8107 0xa54008812901d2 0xb12008c4f509ca 0x9ac08181ff00a2) (w 0x6d40f1828904a2 0x13d4008802d0392 0x1c2c0598a350c9a 0x540018031073e)) (q (w 0x1abc6108083004e 0x46025819d02ee 0x1f4441085fd0fa5 0x443ee87df0faa) (w 0x233a008cc210096 0xce40234015810e 0x35c1e484cf0276 0x545cb86ff09ea)))) (q (q (q (w 0x2641cf86d90046 0x13240058011038e 0x4600f80011842 0xdb427a831904b1) (w 0xfa41b68520802b 0x1c0c2188211066a 0x8e11684db08aa 0x1bfc00ac1bd0029)) (q (w 0x8845cb862d0d62 0x235c5b6889f1292 0x443eb88d51182 0x2c61084c90046) (w 0x19d41dd87288023 0x75c11a8103057a 0x18c1f0800303e6 0x1b8c45d823d028e))) (q (q (w 0xe9c08b800b1842 0x7c00080110412 0x7cc11186308047 0xf8408e8197044a) (w 0x30e409e80630366 0x66c45d823d028e 0x230461086e311ae 0x45c013800b0046)) (q (w 0x40088209074e 0x7b40654023803e 0xebc39e823d035a 0x4408b802305ba) (w 0x2c00f8001004e 0x2e5548a3c8003 0x2d40fc840118b1 0x7e610806a8023))))) (q (q (q (q (w 0x2932011c1ab0022 0x2944a4402d9686 0xdc0d580b518b2 0x132400f84c90046) (w 0x129c244847a803f 0x34452380848047 0x20c415e80fd03fe 0x1a240e8806f00b6)) (q (w 0x41fb8023073e 0x3164272829507c2 0x6ac10f80b5082a 0x7e00f80090992) (w 0x12e00080610e5d 0x1bda01fc11f007d 0x14625386a103d2 0x5e43e2812b08dd))) (q (q (w 0x12c0e084270456 0x6140c7805103fe 0x3084371803f0212 0x146000801f03fa) (w 0x1f41ee80210ea9 0x63c025803700a2 0x1b8c01f8109030a 0x2522010c01f1842)) (q (w 0x2e042d2402d805a 0xf84016803680a3 0x84025800718b2 0x1e00f84c91842) (w 0x129c30383c108f5 0x8609385d4803f 0xb639684eb02a1 0xe7c34480fd057a)))) (q (q (q (w 0x30840fc809500c3 0x362031c11d0002 0x18c004806113fe 0x18608e80011842) (w 0x18e3ee80770fbd 0x231c46783531191 0x20fc34a85cc80ef 0x744046807700de)) (q (w 0x13245cb86ff00c2 0x1f52030c0071842 0x1f743ef87d10d2a 0xe7c344802c8107) (w 0x3e4042c2bd005b 0x1ba043c00100c2 0xe7c3448087015e 0x18603080b91842))) (q (q (w 0x7f2043c1b70e55 0x25c0ed4091810a 0xa4c25a817e812b 0x110429e839b0292) (w 0x312c18e839d074a 0x940428c490c1a 0x8dc3b840998012 0xdc51a86790eb2)) (q (w 0x4ac35586a4814b 0x7fc05282910f8a 0x132404c803712c6 0x55c0048a350cf2) (w 0x1c05a86e30122 0x18404a85130002 0x9404d4091823a 0x1f4412b82f70522)))))) (q (q (q (q (q (w 0x1f743f187551552 0x24404ac39f0e4e 0x18426480070002 0x93c08a8a568123) (w 0x26606f86790c86 0x215a051c7330145 0x28a043c847010e 0x28e08f81fd016e)) (q (w 0x11ba054c12700a1 0x422087c50b7e 0x2a407e81ff010e 0x13240e88a9d07f2) (w 0x18405a86e30122 0x114429e40ad800e 0x10c13687c5039e 0x25c05286ab0a26))) (q (q (w 0x2640d4896303fe 0x252431686e3023a 0x2405a8a350cf2 0x28c0568087006e) (w 0x1b8c0e880610002 0x2d400384c90122 0x1f5451582328087 0x1863ef87e50fa2)) (q (w 0x1c04884c90086 0x1c02021c0b503a2 0x56c4b88b890216 0x2524316803708ba) (w 0x215c5538842810f 0x211c21388510f4a 0x132400084ff0123 0x2524366839f0d12)))) (q (q (q (w 0x2141e780f9057a 0x2e400380011842 0x1e02180f9057a 0xd2021c09f10a1) (w 0x11042ca82df0da6 0xe045d083e10182 0x311c30685ad040e 0xd62728295094e)) (q (w 0x1dcc3b683530ed5 0x26622085be812f 0x28e01b809f817a 0xd402180630dbe) (w 0x401ac9490c5a 0x4fc08e81d10206 0x2142052c0b5000e 0x110401b405380a6))) (q (q (w 0x2524366862d0a3a 0x40c05e80530b7e 0x2945cb86ff0106 0x40e880b50992) (w 0xb400040a5800e 0x8a4074802d857a 0x2940618001094e 0x13fc3b840ad800e)) (q (w 0x2be2df802b057a 0x2bc42a882710a1 0x15401a40af857a 0x7405781fb0342) (w 0x40ad80bd00da 0x18b41cf86890206 0x308427282951292 0xd600380ad014a))))) (q (q (q (q (w 0xd4005c00b0fc5 0xd61cf8727015a 0x40f8802d01c5 0x242016cc21014a) (w 0x40c000851d0146 0x2524366862d000e 0xb401a84c91842 0xe7c393802d0016)) (q (w 0x2f40d1812a8017 0x1d62016c0370d96 0x16b419040358dbe 0x1c9c557802d00ab) (w 0x10403d406d873e 0x564044812b02fa 0x1e7201ac037006a 0x1f8c55487e509de))) (q (q (w 0x18b4348806d006a 0x1c40fc8949146a 0x40c000811d027e 0x132461086e30016) (w 0x1c06180bf019e 0x25641cc8c98806b 0x28455e84a70c1a 0x2fc06783ff0aa6)) (q (w 0x167c5d08c988083 0x33c55e8aaf0c1a 0x2ea036c4a7017e 0xaf43ee87e31552) (w 0x40c03680e9005a 0x2f4015812a805b 0xdc081806d8d96 0x1b6036803680e3)))) (q (q (q (w 0x3084371804100e1 0x4003800b0992 0x1e74166825680f7 0x1ec3f18aa90fca) (w 0x1040678035005a 0x2c2648c210dc6 0x10ba016c001000e 0x27c3e887d50986)) (q (w 0x16ac09683e1084e 0x40c4a486cd0462 0x24201ac0d3023e 0x2f436f812b0522) (w 0x2524366862d0d96 0x2540304041806e 0x1b8c01a804103a2 0x1324610802d0016))) (q (q (w 0xd600080070206 0xb7a030c08501d1 0x322422084270da6 0x182c2d6859f030e) (w 0x943ed806101b6 0x9608180bd018a 0x242028c05101d1 0x405e80250132)) (q (w 0x1c08189490d9a 0x3084264802d006a 0x1542d140258016 0x1f54261842f07c2) (w 0x1b8c00580250fa2 0xe7c39389490d9a 0x30840038103005a 0x2c04a40258992)))))))) (q (q (q (q (q (q (q (w 0x40c264802d0082 0x946108001000e 0xa344ee879c8017 0x12041df800b0fca) (w 0x1f5438885fd0136 0x1043ee87df0fa2 0x25243668025006e 0x40c2648c21005a)) (q (w 0x1d52003c001000e 0x90c222400b801e 0x3e116806300b6 0x23e2012c23714fd) (w 0x234007805b06b2 0x1ac25b81d100de 0xd4411681610002 0x253451a8679000e))) (q (q (w 0x3e61084c9172e 0x9da016c32d11f1 0xd44116808301be 0x2e5c37f84e5000e) (w 0xd60078c210992 0x9202ac527045d 0x74405c810903fe 0xd44116800f006a)) (q (w 0xa5451a8679000e 0x3fa007cc2109ca 0x4645264025819e 0x2d0c4a6800f004a) (w 0xb740008949172e 0x3e2648007045a 0x5d4082807505f5 0x143c263403582c2)))) (q (q (q (w 0x18a43b54061845a 0x8b406f80610ec2 0x4005802906a2 0x1e00784c9000e) (w 0x3e3ee80fb0fa1 0xda030c43f0255 0xf84035c43f149a 0x25245a184c918b2)) (q (w 0x6ac00080071842 0x1d62ab80c880df 0x18c021809f00d9 0x74409f80751996) (w 0x1bc2648c210206 0x1c2021c001000e 0x1c0378071887e 0x67c34b40758002))) (q (q (w 0x29c03a8c370eaa 0x2fc06181f101c6 0x10c000806f1842 0x9bc02e81d48087) (w 0x1e7450a84ef14a6 0x1f243ef80630fca 0x10c03887d90fba 0x2b9c51a86fb0d22)) (q (w 0x33c00380011842 0x114623404380de 0x19dc3b2404581fa 0x151401c82790522) (w 0x37c02282bd020a 0x14c041843f006e 0x2b9c37d800703a2 0x30844a48b430c5a))))) (q (q (q (q (w 0x40f884c90086 0x55402b86a48073 0xdc53f8041010e 0xe408481ff087e) (w 0x1c6451a8001000e 0x13240218c2115ce 0x2a4401688f28073 0x422016c077011a)) (q (w 0xb40e88a35005e 0x2d0c4fd809101be 0xe421f80371292 0x2b9c00080070992) (w 0x10fc00780431842 0x1c00084c90072 0xb3a017c0431842 0x132421f80370082))) (q (q (w 0x2b9c4fd80070002 0xbc08180431842 0xf841a5806a805f 0x1c26483a31576) (w 0x1b427340398002 0x10fc229803700c2 0x426480390206 0x9cc3ca4039800e)) (q (w 0x7fc2318b0b0d3a 0x16ac02086a5018e 0x10a41f087171952 0x16b45a1867900d6) (w 0x1e840958949146a 0x1124229803700d2 0x30844df8039087e 0x4003802f0992)))) (q (q (q (w 0x58411584d0805f 0x1c14b802e806f 0xf6440e40078002 0x353c6428a931636) (w 0x29c41b686da805f 0x330c1d640398126 0xaf412b826d04fa 0x9744a740418222)) (q (w 0x166c024869e8087 0x31640d983e103fe 0x408f80110046 0x12c272829505ca) (w 0x11041d64011800e 0x3e415e825704fa 0x138c16e80110172 0x6b422d40118002))) (q (q (w 0xc74093803f0047 0xe1c209860d1072 0x4253847b0aae 0x316400886e3000e) (w 0x11143b6403f823e 0x3dc015827f0ee6 0x11611580e48057 0x8042a7821b04d5)) (q (w 0x47400381f9048a 0x1324610811f18b2 0x2420a81e08093 0x1c08f803f0092) (w 0x308426480110dc6 0x1a84373801e8013 0x1e6c22287948023 0x95c13e827b0056)))))) (q (q (q (q (q (w 0x7c0b08044803f 0x3e408482bd0022 0x400481f30172 0x260038c21049a) (w 0x460478021022d 0xf4a00fc32504ad 0x20c00f822f0522 0x43411e8b970dfe)) (q (w 0x1415e8513163e 0x400880fd03b6 0x308426480070dc6 0x47c08e81d10012) (w 0x3d40808096800b 0x11c0e4826d09de 0xb74000801b01e2 0x28d4348806300ee))) (q (q (w 0x7e2008c0071842 0x1324046801100e6 0x4740e880091842 0x460038005023e) (w 0x45c10287330151 0x308437180070022 0x17643204011800a 0x135c21783c71646)) (q (w 0xfa40a9814f01ba 0x1b345a1822d005a 0x2e5c37f87091292 0xa544598077011a) (w 0x60400f402189ca 0x1b8c11e81d10042 0x78c00f402b857a 0x27412481f9045a)))) (q (q (q (w 0x1dc07e82bd0056 0x1b345a1862d011a 0x1c11e81d11292 0x26043b1402b8dc6) (w 0x22e422288bc807f 0x9b40e480c502c6 0x2d0c371823d04ae 0x1c82022c0071292)) (q (w 0x2bcc309882b0ac2 0x3c02380450596 0x1bfc38489490c5a 0x139414a88b3172e) (w 0x30843718007047a 0x8b41248020808b 0x2d0c316808d00ee 0x62a010c9490d9a))) (q (q (w 0xac007404983c6 0x1400886e3047a 0x308400384c90012 0x6c3a280448057) (w 0x8401581bb048a 0x8f40078077011a 0x47408f80050022 0x308426486e303a2)) (q (w 0x1422002c009000e 0x6e0ae801180fa 0x3b400d8b8704ad 0xae16e82bd018a) (w 0x2c7c015806706c1 0x31400d80828057 0x9b413d826903aa 0x1bfc51a864d04ae))))) (q (q (q (q (w 0x200dc2bd172e 0x2f9a022c10500aa 0x6c13485dd009e 0x11412b826d0a12) (w 0x7fc0dd8271163e 0x17c07c8109057a 0xa5405c80090002 0x1c00281f309ca)) (q (w 0xd8200dcc210992 0x9f41d6804d01da 0x2ac12b404b84da 0x104092804b009b) (w 0x1060f980b905ba 0x7141e5803d117d 0xaf40f981a9163e 0xf74122403d81f2))) (q (q (w 0xfc01e85090112 0x104083810903fe 0x13944a682950036 0x140f980b9172e) (w 0x132400084e30012 0x22da002c0071842 0x1dc11688b9002a 0x1ac45a186ff005a)) (q (w 0x2e5c06281e50c5a 0x99c031808d1292 0x954141819d02be 0xc28981bb013a) (w 0x9c61081d1023a 0x10c2844003800e 0x10fc53d841500ca 0x42409281bb00be)))) (q (q (q (w 0x422004c1f3004e 0x1dd200ac05f0376 0x59422987510ae6 0x13200dc00102d2) (w 0x6c084805904da 0x2400a843f001e 0x14013800303e6 0x308426480070002)) (q (w 0xc741918022800b 0x332c0fc85750366 0x47461080070186 0x4002813f01a6) (w 0x6cc1798aaa8013 0x330401a80bc802b 0x2f2011c103018a 0x2524316815b003a))) (q (q (w 0x8c0c0826a803b 0x2e5c37f84c90106 0x1c069811f03a2 0x2400080051842) (w 0x8f40c0810c8047 0x1b8c00380090046 0x14069811f1842 0x2f4062826a8013)) (q (w 0x30c0fc81e3004a 0x1406981030002 0x1c0e8800900c6 0x16c47e40239842) (w 0x54136868a805b 0x14069811f000e 0x3d416683ca802b 0x7e40f1826a806b))))))) (q (q (q (q (q (w 0x314023803501ce 0x23401080bd003a 0x1dc01680150992 0x74408180630046) (w 0x3084003800501a6 0x1c1c0f340158012 0x1c004801503c2 0x1408f8c210dc6)) (q (w 0x9b43798aaa8013 0x2407482bd02a2 0x30c0038a350d22 0x175200ac005017e) (w 0x52010c08f01b6 0x17c01084b702c2 0x1c61080050002 0x2c7c022801e8047))) (q (q (w 0x29c08280230a22 0x1401080e9057a 0x1c02f8c210012 0x2f459e40218002) (w 0x7640a5826d018a 0x15da011c39f0e4e 0x16b40148023163e 0x45c2d2823512c2)) (q (w 0x1b8c000805f0042 0x1c00480050206 0x9400a40219842 0x3a00ac0050002) (w 0x25ac05e40239716 0x1a440a8826d0046 0xaf40744023946a 0x2400281030046)))) (q (q (q (w 0x308401080150992 0x264417d4023800e 0x4bc0178195033e 0x308400381390162) (w 0x1407080e702c2 0x2c0b280f501d2 0x2400a84c90046 0x2e5cb86ff0042)) (q (w 0x56a00aca3f08e5 0x464a4862d0022 0x11c01c828d1171 0x3d41b081070b92) (w 0x22c12280bf01c2 0x40c05e801d018a 0x25344a486cd0012 0x13240028125172e))) (q (q (w 0x8400581ff002a 0x2c8a00ac0071842 0x4645388079148e 0x8b401281070a7e) (w 0x7fc264801505ba 0x1b344a682950016 0x44a48b9709ca 0x8461080050206)) (q (w 0x45c39980508017 0x1b8c00380210016 0x7a004c0091842 0x3a415e80a70aee) (w 0x1324001400b80be 0xa6c00540038012 0x694284400b804e 0x30c05f804904d6))))) (q (q (q (q (w 0x95c0188956802b 0xaf400a843f001e 0x24001800b000a 0x1c4a4862d0002) (w 0xc07484c91842 0xdc00d800e802b 0x2c00a82dd0992 0x2461080070002)) (q (w 0x10fc11e400b8006 0x1c1c171803303d6 0x75c0cd88bb046a 0x1461086e30016) (w 0xc00380090002 0xdc01d82448017 0x140018103017e 0x6ec02f805904ba))) (q (q (w 0x40048117004e 0x4200ac00b000e 0x5421f800f0036 0x132402f805904ba) (w 0xc00581170376 0x400281031842 0x20ec0038009004e 0x2001c00d0003)) (q (w 0x4c0004005861e 0x2600b8000800f 0x2005c30d0001 0x220c000400d8fe6) (w 0xc0048018801f 0x1ef41c54011800e 0xee41e383c3066e 0x37c1b685eb0616)))) (q (q (q (w 0x3c00689490d62 0x12040b386248027 0x220423f89c7019e 0x400380090006) (w 0xe82003c0050016 0x1c43e85fd045a 0x222443a88810792 0xb9c44687cf1076)) (q (w 0x120467440078002 0x1acc4e387ab1132 0x4173888d0482 0x11042ff400b800a) (w 0x4c116887908ba 0x21e2009c001049a 0x4001800901e6 0x17f4098829e8007))) (q (q (w 0x20400180df066a 0x2234126801300fe 0x2794005887d05ce 0x3400787cf15ce) (w 0xac43c40038002 0x9c44a85d506b2 0x17c2af811b034e 0xf6427a88990a8e)) (q (w 0xdb40018841028e 0x1bec4f2800b10fa 0x1394573862d14fa 0xb9c44680071292) (w 0x441d888910ea 0x144df80110012 0x992 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h55 h56 h59 h61 h79 h95 h108 h119 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577741 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3997,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1236,Z2103,Z3221⟩,⟨⟨Z318,Z4086,Z318,Z318⟩,Z1423,Z2329,Z3595⟩,⟨⟨Z612,Z4165,Z612,Z612⟩,Z1659,Z2538,Z3808⟩,⟨(R (R Z826 u79 79) u96 96),Z1893,(R u127 (R u119 Z2852 119) 127),Z3924⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4018 u23 23),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1277,(R u98 Z2163 98),Z3324⟩,⟨⟨(R u1 Z420 1),Z4106,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1464,Z2355,Z3654⟩,⟨Z652,(R u98 Z1737 98),(R (R Z2620 u55 55) u59 59),Z3848⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z2958,Z3942⟩⟩,⟨⟨⟨Z172,Z4037,Z172,Z172⟩,(R u82 Z1319 82),(R u108 Z2256 108),Z3447⟩,⟨⟨Z498,Z4124,Z498,Z498⟩,(R u32 Z1503 32),Z2375,Z3722⟩,⟨Z707,Z1779,(R Z2699 u120 120),Z3879⟩,⟨Z967,Z2013,Z2990,Z3960⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4055,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1381,Z2281,Z3506⟩,⟨⟨Z532,Z4142,Z532,Z532⟩,(R Z1548 u96 96),(R u63 Z2402 63),Z3762⟩,⟨Z777,(R u108 (R u98 Z1840 98) 108),(R u56 Z2755 56),(R Z3906 u8 8)⟩,⟨Z1064,Z2064,(R (R (R Z3092 u44 44) u59 59) u64 64),(R Z3978 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4002,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1248,Z2114,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z332,Z4092,Z332,Z332⟩,Z1430,Z2333,Z3614⟩,⟨Z621,(R u34 (R u1 Z1669 1) 34),(R u34 (R u18 Z2557 18) 34),Z3823⟩,⟨(R u18 (R u1 Z840 1) 18),Z1903,(R u56 (R u24 Z2875 24) 56),Z3929⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4023 u23 23),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1285,(R (R Z2191 u44 44) u59 59),Z3333⟩,⟨⟨(R u1 Z426 1),Z4111,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1473 u61 61),Z2359,Z3670⟩,⟨Z664,(R u98 (R Z1745 u66 66) 98),(R Z2644 u123 123),Z3859⟩,⟨Z917,Z1959,(R Z2963 u125 125),Z3947⟩⟩,⟨⟨⟨Z184,Z4041,Z184,Z184⟩,(R u82 Z1329 82),(R u108 Z2261 108),Z3463⟩,⟨⟨Z516,Z4128,Z516,Z516⟩,(R u32 Z1512 32),Z2379,Z3737⟩,⟨Z721,Z1795,(R (R Z2722 u55 55) u61 61),Z3883⟩,⟨(R u82 Z1010 82),(R u56 Z2019 56),Z2995,(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4059,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1392 u95 95) u123 123),(R Z2297 u61 61),Z3525⟩,⟨⟨Z546,Z4148,Z546,Z546⟩,(R u63 (R u32 Z1563 32) 63),(R Z2459 u64 64),Z3773⟩,⟨(R u32 Z783 32),Z1855,Z2787,(R Z3910 u8 8)⟩,⟨Z1074,Z2076,(R (R Z3097 u44 44) u64 64),(R Z3982 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4008,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1260,(R u34 Z2134 34),(R Z3229 u128 128)⟩,⟨⟨(R Z400 u88 88),Z4098,(R Z400 u88 88),(R Z400 u88 88)⟩,(R Z1442 u96 96),Z2341,Z3619⟩,⟨Z631,(R u98 (R u65 Z1695 65) 98),(R u98 (R u82 Z2583 82) 98),Z3829⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1916 34),Z2921,Z3933⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4027 u23 23),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1290 18),(R u108 Z2198 108),Z3341⟩,⟨⟨(R u65 Z446 65),Z4115,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1490,Z2364,Z3686⟩,⟨Z675,Z1754,Z2655,Z3863⟩,⟨Z948,Z1971,Z2968,Z3951⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4045,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1344,(R u108 Z2267 108),Z3489⟩,⟨⟨Z521,Z4133,Z521,Z521⟩,Z1532,(R u63 Z2388 63),Z3742⟩,⟨Z727,(R u34 Z1802 34),(R u119 Z2729 119),(R Z3895 u8 8)⟩,⟨Z1023,Z2041,Z3004,(R Z3969 u79 79)⟩⟩,⟨⟨⟨Z277,Z4064,Z277,Z277⟩,Z1397,Z2309,Z3564⟩,⟨⟨Z558,Z4152,Z558,Z558⟩,(R u32 (R u24 Z1608 24) 32),(R (R Z2485 u111 111) u128 128),Z3787⟩,⟨Z790,Z1868,(R Z2800 u120 120),(R Z3916 u8 8)⟩,⟨(R u82 Z1119 82),Z2086,(R (R Z3119 u123 123) u128 128),Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4014,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1267,(R u108 (R u98 Z2154 98) 108),Z3318⟩,⟨⟨(R Z404 u88 88),Z4102,(R Z404 u88 88),(R Z404 u88 88)⟩,Z1447,Z2345,Z3635⟩,⟨Z640,(R u98 Z1731 98),Z2597,Z3835⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),(R (R Z2935 u59 59) u61 61),Z3938⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4032 u23 23),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1303 18),(R u108 Z2252 108),Z3390⟩,⟨⟨(R u65 Z452 65),Z4119,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1497 u95 95) u125 125),Z2369,Z3706⟩,⟨Z703,Z1765,Z2682,Z3874⟩,⟨Z960,(R Z1984 u55 55),Z2977,Z3955⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4051,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1366 u59 59),(R u108 Z2271 108),Z3496⟩,⟨⟨Z528,Z4138,Z528,Z528⟩,Z1536,(R u63 Z2396 63),Z3758⟩,⟨Z747,(R u108 (R u98 Z1836 98) 108),(R u119 Z2738 119),(R Z3901 u8 8)⟩,⟨Z1051,Z2052,Z3015,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4082,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 Z1406 32),(R (R Z2325 u111 111) u125 125),Z3579⟩,⟨⟨(R u108 Z598 108),Z4157,(R u108 Z598 108),(R u108 Z598 108)⟩,(R u32 Z1618 32),Z2512,Z3801⟩,⟨Z816,Z1880,(R u127 (R u119 Z2846 119) 127),Z3920⟩,⟨(R u119 Z1168 119),Z2093,(R (R Z3199 u61 61) u64 64),Z3993⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3998,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1241,Z2106,Z3222⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4089,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,Z1424,Z2330,Z3596⟩,⟨⟨Z618,Z4166,Z618,Z618⟩,(R u34 (R u1 Z1663 1) 34),Z2539,Z3809⟩,⟨(R u18 (R u1 Z833 1) 18),Z1898,(R (R u119 Z2855 119) u120 120),Z3926⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4020 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1280,Z2170,Z3325⟩,⟨⟨(R u1 Z421 1),Z4107,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1469 u61 61),Z2356,Z3661⟩,⟨Z653,(R u98 Z1739 98),(R u119 Z2632 119),Z3849⟩,⟨(R u82 Z912 82),(R u98 Z1949 98),(R (R Z2959 u123 123) u125 125),(R Z3943 u23 23)⟩⟩,⟨⟨⟨Z173,Z4038,Z173,Z173⟩,(R u82 Z1322 82),(R u108 Z2257 108),Z3456⟩,⟨⟨(R Z509 u66 66),Z4125,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u32 Z1504 32),Z2376,Z3724⟩,⟨Z718,Z1781,Z2700,Z3880⟩,⟨(R u82 Z998 82),(R u56 Z2014 56),Z2991,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4056,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1388 u95 95),Z2283,Z3517⟩,⟨⟨Z536,Z4143,Z536,Z536⟩,(R Z1552 u96 96),Z2435,Z3763⟩,⟨Z778,(R u98 Z1841 98),(R u56 Z2756 56),(R Z3907 u8 8)⟩,⟨Z1069,Z2065,(R (R Z3093 u59 59) u64 64),(R Z3979 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4005,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1254,Z2115,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z333,Z4093,Z333,Z333⟩,Z1436,Z2335,Z3615⟩,⟨Z622,(R u98 (R u65 Z1689 65) 98),(R u34 (R u18 Z2560 18) 34),Z3826⟩,⟨(R u82 (R u65 Z859 65) 82),Z1905,(R u56 (R u24 Z2878 24) 56),Z3930⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4024 u23 23),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1286,(R (R Z2193 u44 44) u59 59),Z3335⟩,⟨⟨(R u65 Z440 65),Z4112,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1478,Z2361,Z3680⟩,⟨(R Z665 u79 79),Z1746,Z2647,Z3860⟩,⟨Z937,Z1962,(R (R Z2964 u123 123) u125 125),Z3948⟩⟩,⟨⟨⟨Z185,Z4042,Z185,Z185⟩,(R u82 Z1332 82),(R u108 Z2262 108),Z3465⟩,⟨⟨Z517,Z4130,Z517,Z517⟩,(R u32 Z1513 32),Z2380,Z3738⟩,⟨Z722,Z1796,(R (R Z2724 u55 55) u61 61),Z3884⟩,⟨(R u82 Z1011 82),(R u56 Z2025 56),Z2997,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4060,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1393 u95 95) u123 123),(R Z2299 u61 61),Z3553⟩,⟨⟨Z547,Z4149,Z547,Z547⟩,(R u63 Z1566 63),(R (R Z2460 u44 44) u64 64),Z3774⟩,⟨Z784,Z1860,Z2788,(R Z3912 u8 8)⟩,⟨(R u82 Z1107 82),Z2077,(R u108 Z3111 108),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4011,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1262,(R u108 (R u98 Z2145 98) 108),(R u63 Z3246 63)⟩,⟨⟨Z401,Z4099,Z401,Z401⟩,(R Z1443 u96 96),Z2342,Z3620⟩,⟨Z632,(R u34 Z1719 34),(R u98 (R u82 Z2586 82) 98),Z3830⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u34 Z1922 34),Z2922,Z3934⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4028 u23 23),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1293 18),(R u108 Z2200 108),Z3351⟩,⟨⟨(R u65 Z447 65),Z4116,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1494 u95 95),Z2365,Z3688⟩,⟨Z695,Z1756,(R u56 Z2664 56),Z3866⟩,⟨Z949,(R Z1979 u55 55),Z2969,Z3952⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4047,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1355,(R u108 Z2268 108),Z3491⟩,⟨⟨Z522,Z4134,Z522,Z522⟩,Z1533,(R u63 Z2390 63),Z3745⟩,⟨Z729,(R u34 Z1811 34),(R u119 Z2730 119),(R Z3896 u8 8)⟩,⟨Z1043,Z2042,Z3010,(R Z3970 u79 79)⟩⟩,⟨⟨⟨Z281,Z4079,Z281,Z281⟩,(R u32 Z1400 32),Z2311,Z3572⟩,⟨⟨(R Z559 u79 79),Z4153,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u32 (R u24 Z1611 24) 32),Z2488,Z3789⟩,⟨(R u32 Z793 32),Z1872,(R Z2801 u120 120),(R Z3917 u8 8)⟩,⟨(R u82 Z1120 82),Z2088,Z3177,Z3990⟩⟩⟩,⟨⟨⟨⟨Z88,Z4015,Z88,Z88⟩,Z1268,(R u108 (R u98 Z2157 98) 108),Z3319⟩,⟨⟨(R Z405 u88 88),Z4103,(R Z405 u88 88),(R Z405 u88 88)⟩,Z1452,Z2348,Z3639⟩,⟨Z643,(R u98 Z1732 98),(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),(R (R Z2938 u59 59) u61 61),Z3939⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4033 u23 23),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1306 18),(R u108 Z2253 108),Z3424⟩,⟨⟨Z469,Z4121,Z469,Z469⟩,(R (R Z1499 u95 95) u125 125),Z2370,Z3716⟩,⟨Z704,Z1766,Z2693,Z3875⟩,⟨Z961,(R u119 Z1987 119),Z2978,Z3956⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4052,(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1367 u59 59),(R u108 Z2273 108),Z3498⟩,⟨⟨Z529,Z4139,Z529,Z529⟩,Z1545,(R u63 Z2398 63),Z3759⟩,⟨Z748,(R u98 Z1837 98),(R u119 Z2739 119),(R Z3902 u8 8)⟩,⟨Z1057,Z2055,Z3016,(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4083,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u32 Z1407 32),(R (R Z2326 u111 111) u125 125),Z3582⟩,⟨⟨(R u108 Z600 108),Z4159,(R u108 Z600 108),(R u108 Z600 108)⟩,(R u32 (R u24 Z1620 24) 32),Z2513,Z3803⟩,⟨Z818,Z1886,(R u127 (R u119 Z2847 119) 127),Z3921⟩,⟨(R u119 Z1174 119),Z2094,(R (R Z3200 u61 61) u64 64),Z3994⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3999,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1242,Z2109,Z3223⟩,⟨⟨Z329,Z4090,Z329,Z329⟩,Z1428,Z2331,Z3602⟩,⟨⟨Z619,Z4167,Z619,Z619⟩,(R u34 (R u1 Z1666 1) 34),Z2541,Z3810⟩,⟨(R u18 (R u1 Z836 1) 18),Z1900,(R u56 Z2871 56),Z3927⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4021 u23 23),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1282,Z2181,Z3327⟩,⟨⟨(R u1 Z423 1),Z4108,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1470 u61 61),Z2357,Z3665⟩,⟨Z654,(R u98 Z1740 98),(R u119 Z2633 119),Z3854⟩,⟨(R u82 Z914 82),(R u98 Z1950 98),(R (R Z2960 u123 123) u125 125),Z3944⟩⟩,⟨⟨⟨Z174,Z4039,Z174,Z174⟩,(R u82 Z1323 82),(R u108 Z2258 108),Z3460⟩,⟨⟨Z512,Z4126,Z512,Z512⟩,Z1507,Z2377,Z3733⟩,⟨Z719,Z1790,Z2719,Z3881⟩,⟨(R u82 Z999 82),Z2016,Z2992,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4057,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1389 u95 95) u123 123),Z2285,Z3521⟩,⟨⟨Z541,Z4144,Z541,Z541⟩,(R u63 (R u32 Z1557 32) 63),(R (R Z2456 u44 44) u64 64),Z3764⟩,⟨(R u32 Z780 32),Z1852,(R u56 Z2767 56),(R Z3908 u8 8)⟩,⟨Z1070,Z2067,(R (R (R Z3094 u44 44) u59 59) u64 64),(R Z3980 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4006,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1256,(R u34 Z2122 34),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z336,Z4094,Z336,Z336⟩,Z1440,Z2337,Z3616⟩,⟨Z628,(R u98 (R u65 Z1692 65) 98),(R u34 (R u18 Z2561 18) 34),Z3827⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1906 34),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3931⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4025 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1287,(R (R Z2195 u44 44) u59 59),Z3337⟩,⟨⟨(R u65 Z441 65),Z4113,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1479,Z2362,Z3683⟩,⟨(R Z666 u79 79),Z1751,(R u56 Z2652 56),Z3861⟩,⟨(R (R Z938 u20 20) u23 23),Z1965,Z2965,Z3949⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4043,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1341,(R u108 Z2265 108),Z3467⟩,⟨⟨Z518,Z4131,Z518,Z518⟩,(R u32 Z1516 32),Z2381,Z3739⟩,⟨Z723,Z1799,(R (R Z2726 u55 55) u61 61),Z3885⟩,⟨(R u82 Z1012 82),(R u56 Z2028 56),Z2998,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z275,Z4062,Z275,Z275⟩,Z1394,(R Z2300 u61 61),Z3559⟩,⟨⟨Z548,Z4150,Z548,Z548⟩,(R u63 Z1569 63),(R u108 Z2474 108),Z3784⟩,⟨(R u32 Z787 32),Z1866,Z2789,(R Z3913 u8 8)⟩,⟨(R u82 Z1108 82),Z2080,(R u108 Z3113 108),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4012,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1264,(R u98 Z2148 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R Z402 u88 88),Z4100,(R Z402 u88 88),(R Z402 u88 88)⟩,(R Z1445 u96 96),Z2343,Z3632⟩,⟨Z633,(R u34 (R Z1729 u2 2) 34),(R u98 (R u82 Z2587 82) 98),Z3831⟩,⟨(R u82 Z901 82),(R u98 Z1932 98),(R (R Z2933 u59 59) u61 61),Z3935⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4029 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1297 18),(R (R Z2222 u111 111) u123 123),Z3382⟩,⟨⟨(R u65 Z449 65),Z4117,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1495 u95 95) u125 125),Z2367,Z3697⟩,⟨Z700,Z1763,(R Z2671 u20 20),Z3868⟩,⟨Z951,(R Z1982 u55 55),Z2971,Z3953⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4048,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1363 u59 59),(R u108 Z2269 108),Z3493⟩,⟨⟨Z524,Z4135,Z524,Z524⟩,Z1534,(R u63 Z2392 63),Z3749⟩,⟨Z735,(R Z1824 u44 44),Z2732,(R (R Z3897 u8 8) u79 79)⟩,⟨(R (R Z1044 u22 22) u23 23),Z2044,Z3012,(R Z3971 u79 79)⟩⟩,⟨⟨⟨Z287,Z4080,Z287,Z287⟩,(R u32 Z1401 32),(R (R Z2323 u111 111) u125 125),Z3575⟩,⟨⟨(R Z560 u79 79),Z4155,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u32 Z1612 32),Z2499,Z3791⟩,⟨(R u32 Z796 32),Z1874,(R Z2802 u120 120),Z3918⟩,⟨(R u82 Z1121 82),Z2089,Z3194,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4016,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1273,(R u108 (R u98 Z2158 98) 108),Z3321⟩,⟨⟨Z406,Z4104,Z406,Z406⟩,Z1453,Z2351,Z3641⟩,⟨Z650,(R u98 Z1735 98),(R (R Z2616 u55 55) u59 59),Z3839⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z2947,(R Z3940 u79 79)⟩⟩,⟨⟨⟨Z139,Z4034,Z139,Z139⟩,Z1311,(R u108 Z2254 108),Z3445⟩,⟨⟨Z486,Z4122,Z486,Z486⟩,Z1500,Z2371,Z3719⟩,⟨Z705,Z1768,(R Z2694 u120 120),Z3876⟩,⟨Z963,(R Z2006 u111 111),Z2981,Z3958⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4053,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1369,(R u108 Z2275 108),Z3500⟩,⟨⟨Z530,Z4140,Z530,Z530⟩,Z1546,(R u63 Z2399 63),Z3760⟩,⟨Z749,(R u98 Z1838 98),(R Z2751 u125 125),(R Z3904 u8 8)⟩,⟨Z1058,(R Z2058 u120 120),Z3017,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z300,Z4084,Z300,Z300⟩,(R u32 Z1413 32),(R Z2327 u125 125),Z3589⟩,⟨⟨(R u108 Z606 108),Z4160,(R u108 Z606 108),(R u108 Z606 108)⟩,(R u32 (R u24 Z1623 24) 32),Z2525,Z3805⟩,⟨Z821,Z1887,(R u127 (R u119 Z2849 119) 127),(R Z3922 u23 23)⟩,⟨(R (R Z1176 u88 88) u95 95),Z2096,(R (R Z3201 u61 61) u64 64),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4000,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1247,Z2112,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z330,Z4091,Z330,Z330⟩,Z1429,Z2332,Z3613⟩,⟨Z620,(R u34 (R u1 Z1668 1) 34),(R u34 (R u18 Z2551 18) 34),Z3813⟩,⟨(R u18 (R u1 Z838 1) 18),Z1901,(R u56 (R u24 Z2872 24) 56),Z3928⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4022 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1283,Z2185,Z3328⟩,⟨⟨(R u1 Z424 1),Z4109,(R u1 Z424 1),(R u1 Z424 1)⟩,(R Z1471 u61 61),Z2358,Z3668⟩,⟨Z663,(R u98 Z1742 98),Z2636,Z3858⟩,⟨(R u82 (R Z916 u66 66) 82),Z1958,(R (R Z2961 u123 123) u125 125),Z3945⟩⟩,⟨⟨⟨Z175,Z4040,Z175,Z175⟩,(R u82 Z1325 82),(R u108 Z2259 108),Z3462⟩,⟨⟨Z513,Z4127,Z513,Z513⟩,Z1510,Z2378,Z3735⟩,⟨Z720,Z1792,(R (R Z2721 u55 55) u61 61),Z3882⟩,⟨(R u82 Z1000 82),(R u56 Z2017 56),Z2994,(R (R Z3963 u23 23) u79 79)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4058,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1390 u95 95) u123 123),Z2294,Z3524⟩,⟨⟨Z542,Z4147,Z542,Z542⟩,(R u63 (R u32 Z1560 32) 63),(R (R Z2458 u44 44) u64 64),Z3765⟩,⟨Z781,Z1854,(R Z2778 u22 22),(R Z3909 u8 8)⟩,⟨Z1072,Z2070,(R (R (R Z3096 u44 44) u59 59) u64 64),(R Z3981 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4007,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1259,(R u34 Z2125 34),(R Z3228 u125 125)⟩,⟨⟨Z383,Z4097,Z383,Z383⟩,(R Z1441 u96 96),Z2339,Z3618⟩,⟨Z630,(R u98 (R u65 Z1694 65) 98),(R u98 (R u82 Z2577 82) 98),Z3828⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1910 34),Z2912,Z3932⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4026 u23 23),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1288,(R Z2196 u59 59),Z3339⟩,⟨⟨(R u65 Z443 65),Z4114,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1481,Z2363,Z3684⟩,⟨Z671,Z1752,(R u56 Z2653 56),Z3862⟩,⟨(R (R Z940 u20 20) u23 23),Z1969,Z2966,Z3950⟩⟩,⟨⟨⟨Z194,Z4044,Z194,Z194⟩,Z1343,(R u108 Z2266 108),Z3488⟩,⟨⟨Z519,Z4132,Z519,Z519⟩,(R Z1525 u22 22),(R u63 Z2385 63),Z3741⟩,⟨Z725,(R u34 Z1800 34),(R u119 Z2727 119),Z3886⟩,⟨(R Z1021 u88 88),Z2039,Z3003,(R Z3968 u79 79)⟩⟩,⟨⟨⟨Z276,Z4063,Z276,Z276⟩,(R u32 Z1395 32),(R Z2302 u61 61),Z3560⟩,⟨⟨Z554,Z4151,Z554,Z554⟩,(R u63 Z1572 63),(R u108 Z2479 108),Z3786⟩,⟨(R u32 Z789 32),Z1867,Z2799,(R Z3915 u8 8)⟩,⟨(R u82 Z1109 82),Z2083,(R u108 Z3117 108),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4013,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1265,(R u98 Z2151 98),Z3317⟩,⟨⟨(R Z403 u88 88),Z4101,(R Z403 u88 88),(R Z403 u88 88)⟩,(R Z1446 u96 96),Z2344,Z3633⟩,⟨Z634,(R u98 Z1730 98),Z2594,Z3833⟩,⟨(R u82 Z902 82),(R u98 Z1936 98),(R (R Z2934 u59 59) u61 61),Z3937⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4031 u23 23),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1299 18),(R u108 Z2250 108),Z3385⟩,⟨⟨(R u65 Z450 65),Z4118,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1496 u95 95) u125 125),Z2368,Z3703⟩,⟨Z702,Z1764,Z2681,Z3873⟩,⟨Z952,(R Z1983 u55 55),Z2972,Z3954⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4049,(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1364 u59 59),(R u108 Z2270 108),Z3495⟩,⟨⟨Z525,Z4136,Z525,Z525⟩,Z1535,(R u63 Z2394 63),Z3756⟩,⟨Z737,(R u108 (R u98 Z1827 98) 108),Z2736,(R (R Z3900 u8 8) u23 23)⟩,⟨(R (R Z1046 u22 22) u23 23),Z2046,Z3013,(R Z3972 u79 79)⟩⟩,⟨⟨⟨Z288,Z4081,Z288,Z288⟩,Z1404,(R Z2324 u111 111),Z3578⟩,⟨⟨Z565,Z4156,Z565,Z565⟩,(R u32 (R u24 Z1617 24) 32),Z2511,Z3800⟩,⟨Z814,Z1877,(R u127 (R u119 Z2843 119) 127),(R Z3919 u79 79)⟩,⟨(R Z1126 u88 88),Z2091,(R (R Z3198 u61 61) u64 64),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4017 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1274,(R u98 Z2160 98),Z3323⟩,⟨⟨(R u1 Z417 1),Z4105,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1455,Z2354,Z3644⟩,⟨Z651,(R u98 Z1736 98),(R (R Z2619 u55 55) u59 59),Z3840⟩,⟨(R u82 Z909 82),(R u98 Z1944 98),Z2948,Z3941⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u20 20),Z4036,(R (R (R Z162 u2 2) u8 8) u20 20),(R (R (R Z162 u2 2) u8 8) u20 20)⟩,(R u82 Z1316 82),(R u108 Z2255 108),Z3446⟩,⟨⟨Z497,Z4123,Z497,Z497⟩,(R u32 Z1501 32),Z2374,Z3721⟩,⟨Z706,Z1777,(R Z2696 u120 120),Z3878⟩,⟨Z966,Z2011,Z2989,Z3959⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4054,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1370,Z2276,Z3503⟩,⟨⟨Z531,Z4141,Z531,Z531⟩,(R Z1547 u96 96),(R u63 Z2401 63),Z3761⟩,⟨Z750,(R u108 (R u98 Z1839 98) 108),Z2753,(R Z3905 u8 8)⟩,⟨Z1063,(R Z2060 u120 120),Z3071,(R Z3976 u79 79)⟩⟩,⟨⟨⟨Z315,Z4085,Z315,Z315⟩,(R Z1418 u20 20),(R (R Z2328 u111 111) u125 125),Z3591⟩,⟨⟨(R u108 Z610 108),Z4161,(R u108 Z610 108),(R u108 Z610 108)⟩,(R (R u32 Z1629 32) u64 64),Z2537,Z3806⟩,⟨(R (R Z824 u79 79) u96 96),Z1892,(R u127 (R u119 Z2850 119) 127),Z3923⟩,⟨Z1235,Z2102,Z3220,Z3996⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
