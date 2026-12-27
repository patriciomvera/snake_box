import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2576148 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126454038577176) (lf 90119) (lf 90119)) (lf 1417385) (lf 1679555) (lf 15839543466)) (node (node (lf 17043571204103) (lf 136351119769646) (lf 17043571204103) (lf 17043571204103)) (lf 3288702989) (lf 5436448781) (lf 942139)) (node (node (lf 954862087519248530) (lf 136354475212896) (lf 954862087519248530) (lf 954862087519248530)) (lf 133603213631667) (lf 14564368595) (lf 3162419)) (node (lf 33537051025421) (lf 136901614182553) (lf 15101305045) (lf 3539303))) (node (node (node (lf 2617319431) (lf 95668115193886) (lf 2617319431) (lf 2617319431)) (lf 88859811084653856798556166) (lf 98531217785703672605851654) (lf 7852679219)) (node (node (lf 96216999387271) (lf 113262180548666) (lf 96216999387271) (lf 96216999387271)) (lf 1360113478899417102) (lf 114363102478478) (lf 3285391)) (node (lf 87421443301511) (lf 12685058227) (lf 14564384967) (lf 3473729)) (node (lf 1288046537603203086) (lf 102816351084699) (lf 193520556802136) (lf 3252619))) (node (node (node (lf 13356032135) (lf 12214255651) (lf 13356032135) (lf 13356032135)) (lf 3825541129) (lf 4899528713) (lf 2007157)) (node (node (lf 7600842271574581174406) (lf 133053792796736) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 4362477615) (lf 114912858284177) (lf 3293463)) (node (lf 7896026205551489900678) (lf 12416639155) (lf 103971162662587912732344344) (lf 3342667)) (node (lf 12953313425) (lf 12953559227) (lf 1908965) (lf 85771570872336))) (node (node (node (lf 2885902347) (lf 16241279011) (lf 2885902347) (lf 2885902347)) (lf 32438747488267) (lf 8560262142083443769480) (lf 1990871)) (node (node (lf 3422740499) (lf 123159127523406) (lf 3422740499) (lf 3422740499)) (lf 797232803100295312) (lf 14430150867) (lf 3260709)) (node (lf 10404224881745549475850) (lf 35737953443865) (lf 136903761928345) (lf 3318163)) (node (lf 1008911880251736208) (lf 12953559225) (lf 8121032807) (lf 136349106503696)))) (node (node (node (node (lf 1204359) (lf 95667980976156) (lf 1204359) (lf 1204359)) (lf 1876141) (lf 1745101) (lf 1941613)) (node (node (lf 43433863553039) (lf 13087719478) (lf 43433863553039) (lf 43433863553039)) (lf 7315234829) (lf 15906513101) (lf 16443482301)) (node (node (lf 47830836387863) (lf 16242221170) (lf 47830836387863) (lf 47830836387863)) (lf 8929061900174174208146) (lf 14832836821) (lf 3408183)) (node (lf 10478020865789331144716) (lf 1531963) (lf 1810645) (lf 3285391))) (node (node (node (lf 4764852231) (lf 10603749406) (lf 4764852231) (lf 4764852231)) (lf 127005338443943) (lf 113812943986823) (lf 7718199347)) (node (node (lf 113811198713999) (lf 15369453626) (lf 113811198713999) (lf 113811198713999)) (lf 97318524477583) (lf 5436465229) (lf 3449251)) (node (lf 118207768879239) (lf 16443187381) (lf 972895731106496662) (lf 3178821)) (node (lf 1288046537603203086) (lf 846779546229620890) (lf 15101305049) (lf 3473785))) (node (node (node (lf 92918464454791) (lf 12885426211) (lf 92918464454791) (lf 92918464454791)) (lf 12416524455) (lf 5973286921) (lf 16712114419)) (node (node (lf 10035389090457605750792) (lf 14362001475) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 3288702993) (lf 1008921229322191048) (lf 3244315)) (node (lf 48929945329673) (lf 1515577) (lf 119311441764505) (lf 3490127)) (node (lf 12953297049) (lf 12953559221) (lf 57731273252903) (lf 100065222246416))) (node (node (node (lf 13624270987) (lf 100067235512366) (lf 13624270987) (lf 13624270987)) (lf 102815948431499) (lf 13893214411) (lf 1761463)) (node (node (lf 82814444134824463330082835) (lf 133054732320846) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1466419) (lf 14430134419) (lf 3211559)) (node (lf 10537361547) (lf 101717107974297) (lf 14832787659) (lf 3490145)) (node (lf 417827) (lf 1597507) (lf 108807751456828358694338600) (lf 10939990040)))) (node (node (node (node (lf 1335435) (lf 113260167282716) (lf 1335435) (lf 1335435)) (lf 30239724216359) (lf 1630279) (lf 7047094321)) (node (node (lf 25840603750407) (lf 12214640694) (lf 25840603750407) (lf 25840603750407)) (lf 12685025453) (lf 44535523139655) (lf 16376365244)) (node (node (lf 47830836371475) (lf 136354877866086) (lf 47830836371475) (lf 47830836371475)) (lf 7852171315) (lf 16443416725) (lf 3522871)) (node (lf 12684861595) (lf 4094124059) (lf 123709890928797) (lf 3482023))) (node (node (node (lf 10134560903) (lf 123155906297886) (lf 10134560903) (lf 10134560903)) (lf 127005338427527) (lf 118211393151111) (lf 16443662515)) (node (node (lf 96217938911367) (lf 12885450816) (lf 96217938911367) (lf 96217938911367)) (lf 96768768688270) (lf 53331750412305) (lf 3383707)) (node (lf 118209782145171) (lf 9002857885867424759956) (lf 66526963769431) (lf 3293509)) (node (lf 87421577519247) (lf 35738222026797) (lf 13060808269526108487714) (lf 3187075))) (node (node (node (lf 92919001391241) (lf 13825064995) (lf 92919001391241) (lf 92919001391241)) (lf 11879653513) (lf 15638012103) (lf 16712114357)) (node (node (lf 14026940559) (lf 1876163) (lf 14026940559) (lf 14026940559)) (lf 106114751783085) (lf 1008921229322158224) (lf 3408159)) (node (lf 14564139161) (lf 35737953558569) (lf 119311441666201) (lf 3359063)) (node (lf 15101075613) (lf 12684992669) (lf 1612345298024710182) (lf 13087408144))) (node (node (node (lf 15944059559947) (lf 13087653934) (lf 15944059559947) (lf 15944059559947)) (lf 12550791339) (lf 13893197963) (lf 1693419988130267224)) (node (node (lf 10403111059) (lf 15369683030) (lf 10403111059) (lf 10403111059)) (lf 63225878470707) (lf 5973385299) (lf 3244331)) (node (lf 102815008776331) (lf 101717107875993) (lf 14765670602) (lf 3228003)) (node (lf 1466531) (lf 811075) (lf 1117020816129425576) (lf 105563317338136)))) (node (node (node (node (lf 873787397950750854) (lf 133051376877596) (lf 873787397950750854) (lf 873787397950750854)) (lf 56628540203047) (lf 47834057990151) (lf 202317119488048)) (node (node (lf 87420906365067) (lf 136351656640566) (lf 87420906365067) (lf 87420906365067)) (lf 1433647) (lf 1504245711217672206) (lf 3187075)) (node (lf 84023517438318590189256710) (lf 4094074901) (lf 1540279456911474710) (lf 3350935)) (node (lf 8117414155484147122316) (lf 11584825526706189451290) (lf 14832738461) (lf 3178869))) (node (node (node (lf 11208351879) (lf 133051511095326) (lf 11208351879) (lf 11208351879)) (lf 1384489) (lf 8486466154191170060422) (lf 16309313715)) (node (node (lf 6420178585566483398790) (lf 123158187999296) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 26941189365777) (lf 6510223377) (lf 3457297)) (node (lf 118209782145159) (lf 1396146674501828646) (lf 53332287332377) (lf 3293511)) (node (lf 15100797085) (lf 11658617006051033448476) (lf 860261) (lf 3342715))) (node (node (node (lf 1812045835) (lf 15033172003) (lf 1812045835) (lf 1812045835)) (lf 15637749897) (lf 14027399305) (lf 2040039)) (node (node (lf 1204243) (lf 16241942642) (lf 1204243) (lf 1204243)) (lf 106114751783057) (lf 47834460741651) (lf 3522847)) (node (lf 17044376608779) (lf 66524279136297) (lf 136903762026649) (lf 3539287)) (node (lf 15101075601) (lf 1441187618913452080) (lf 15504007335) (lf 9664503824))) (node (node (node (lf 918828892453707914) (lf 11677769774) (lf 918828892453707914) (lf 918828892453707914)) (lf 4094009387) (lf 6241755211) (lf 1693419987324829752)) (node (node (lf 14161240211) (lf 15033213024) (lf 14161240211) (lf 14161240211)) (lf 102816619602099) (lf 7852466261) (lf 3440943)) (node (lf 12550627467) (lf 136901614280857) (lf 1810525) (lf 3359079)) (node (lf 10773348927599370633250) (lf 1859779) (lf 15906660523) (lf 117657945423896))))) (node (node (node (node (node (lf 155659) (lf 133051108442136) (lf 155659) (lf 155659)) (lf 1482921) (lf 1745091) (lf 15839346858)) (node (node (lf 25839664226311) (lf 102266795671606) (lf 25839664226311) (lf 25839664226311)) (lf 7315267629) (lf 7315628109) (lf 25368084538)) (node (node (lf 1237015) (lf 15435874405) (lf 1237015) (lf 1237015)) (lf 133603213598867) (lf 14832804051) (lf 3277107)) (node (lf 51129237069837) (lf 9150449853405433594008) (lf 15101305037) (lf 3342697))) (node (node (node (lf 4764803079) (lf 100066161770526) (lf 4764803079) (lf 4764803079)) (lf 88859811120682653817520134) (lf 98531217821732469624815622) (lf 64329148424243)) (node (node (lf 113809185431687) (lf 117660227125306) (lf 113809185431687) (lf 113809185431687)) (lf 1360113478899384334) (lf 114363102445710) (lf 3293443)) (node (lf 100615985504407) (lf 12148170901) (lf 14430134471) (lf 3506497)) (node (lf 157232243359766) (lf 103366643826858) (lf 193520556802128) (lf 3375481))) (node (node (node (lf 7305658333200028598407) (lf 12215148598) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7046897705) (lf 5973352521) (lf 66528306159701)) (node (node (lf 7600842271574514024582) (lf 136352327729216) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 3288719377) (lf 123709085573265) (lf 3424537)) (node (lf 7896026205551422750854) (lf 100617327796375) (lf 103972048106303450790821912) (lf 3359055)) (node (lf 15100797073) (lf 12685107381) (lf 1941733) (lf 86871082516496))) (node (node (node (lf 5033517067) (lf 16241680498) (lf 5033517067) (lf 5033517067)) (lf 10994520700901422022666) (lf 1663051) (lf 1990839)) (node (node (lf 5570224147) (lf 13825253454) (lf 5570224147) (lf 5570224147)) (lf 864788446912544912) (lf 16309199059) (lf 3309861)) (node (lf 102815008792731) (lf 66524816023593) (lf 9150593986187843240136) (lf 3375457)) (node (lf 1008911880117485712) (lf 12953559217) (lf 7047274537) (lf 85772107743256)))) (node (node (node (node (lf 1335431) (lf 100066027552796) (lf 1335431) (lf 1335431)) (lf 1876149) (lf 1876173) (lf 1639370194458083372)) (node (node (lf 25840603750411) (lf 113261912113206) (lf 25840603750411) (lf 25840603750411)) (lf 11879686315) (lf 15906611405) (lf 15906611389)) (node (node (lf 47830433718279) (lf 16643981413) (lf 47830433718279) (lf 47830433718279)) (lf 1482805) (lf 16443449557) (lf 3424567)) (node (lf 10478164998020038606868) (lf 33539064487963) (lf 1810637) (lf 3375473))) (node (node (node (lf 2617434119) (lf 13087522846) (lf 2617434119) (lf 2617434119)) (lf 100616656707719) (lf 118210990497927) (lf 13651113095330339110962)) (node (node (lf 96217938911371) (lf 126456320278586) (lf 96217938911371) (lf 96217938911371)) (lf 792729753094504590) (lf 53331750412361) (lf 3482023)) (node (lf 118209782161559) (lf 12685058197) (lf 1777753) (lf 3195205)) (node (lf 10671579287) (lf 102816283967642) (lf 15101305041) (lf 3506553))) (node (node (node (lf 110510650499207) (lf 12886237248) (lf 110510650499207) (lf 110510650499207)) (lf 11342766217) (lf 7047028745) (lf 16443662549)) (node (node (lf 10035389090457605734408) (lf 14362894422) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 35737416572945) (lf 8265082710607389065360) (lf 3391773)) (node (lf 10330573028832560988180) (lf 35737953558581) (lf 123709622509769) (lf 3539279)) (node (lf 15100780697) (lf 12953559213) (lf 1612345848116297798) (lf 102264245534736))) (node (node (node (lf 11476885643) (lf 102266258800686) (lf 11476885643) (lf 11476885643)) (lf 12550774955) (lf 13893214411) (lf 1117025763931635894)) (node (node (lf 10403094675) (lf 136353267253326) (lf 10403094675) (lf 10403094675)) (lf 32439284441139) (lf 16309182611) (lf 3309863)) (node (lf 12550643867) (lf 106115288719529) (lf 14832787611) (lf 3514795)) (node (lf 811043) (lf 581699) (lf 136904835915977) (lf 95667712540696)))) (node (node (node (node (lf 1597579) (lf 117658213859356) (lf 1597579) (lf 1597579)) (lf 56628003282983) (lf 47834058006599) (lf 202317388120144)) (node (node (lf 43432789794823) (lf 15369420854) (lf 43432789794823) (lf 43432789794823)) (lf 15906250925) (lf 1504246261309063238) (lf 15839494332)) (node (node (lf 30238650327047) (lf 136355683172466) (lf 30238650327047) (lf 30238650327047)) (lf 4094107701) (lf 1761367) (lf 3391803)) (node (lf 14832345243) (lf 3959840811) (lf 15101305037) (lf 3506545))) (node (node (node (lf 11208302727) (lf 10604027934) (lf 11208302727) (lf 11208302727)) (lf 8486322024707362447522) (lf 127007486173319) (lf 134706483716307)) (node (node (lf 113810124955783) (lf 13087801408) (lf 113810124955783) (lf 113810124955783)) (lf 96768768655502) (lf 5436465169) (lf 3178761)) (node (lf 100615985488007) (lf 1499191) (lf 53332287348761) (lf 3342661)) (node (lf 87421510402190) (lf 35738222026781) (lf 16309346531) (lf 3219847))) (node (node (node (lf 110512261243017) (lf 13825761358) (lf 110512261243017) (lf 110512261243017)) (lf 15637815465) (lf 13490512009) (lf 16443416757)) (node (node (lf 11879456905) (lf 15435874371) (lf 11879456905) (lf 11879456905)) (lf 97318524526737) (lf 1008921229187940496) (lf 3440927)) (node (lf 7969822186296669536392) (lf 35737953558553) (lf 136903762043033) (lf 3424599)) (node (lf 12953264273) (lf 7084401006900703232156) (lf 15638257891) (lf 113259361976336))) (node (node (node (lf 24740957921293) (lf 113261375242286) (lf 24740957921293) (lf 24740957921293)) (lf 11745452171) (lf 13893197963) (lf 1693419988130267192)) (node (node (lf 12013723795) (lf 126458199326806) (lf 12013723795) (lf 12013723795)) (lf 63225610002451) (lf 6241820755) (lf 3309867)) (node (lf 10671579275) (lf 136901614297257) (lf 14765670554) (lf 3260771)) (node (lf 1859747) (lf 1630403) (lf 1049465172316979368) (lf 10201096216)))) (node (node (node (node (lf 1105927) (lf 136349911810076) (lf 1105927) (lf 1105927)) (lf 56628003266567) (lf 56630151012359) (lf 1990771)) (node (node (lf 96216999387275) (lf 105565599039546) (lf 96216999387275) (lf 96216999387275)) (lf 26941189316623) (lf 114912858300615) (lf 3195139)) (node (lf 87421443301523) (lf 7852236853) (lf 1540279456911376406) (lf 3375425)) (node (lf 1302559) (lf 103916399648939) (lf 1843297) (lf 3277173))) (node (node (node (lf 13355835527) (lf 136350046027806) (lf 13355835527) (lf 13355835527)) (lf 3825541159) (lf 1646665) (lf 16309182643)) (node (node (lf 7600770206283894702214) (lf 12885729344) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 3288719405) (lf 123709085573325) (lf 3490065)) (node (lf 7895918115861830975622) (lf 1396146674501828630) (lf 66526963769417) (lf 3162443)) (node (lf 10671562897) (lf 106115557187765) (lf 893029) (lf 3416479))) (node (node (node (lf 1812062219) (lf 15033720928) (lf 1812062219) (lf 1812062219)) (lf 8560118009301034123400) (lf 15638143177) (lf 2040023)) (node (node (lf 1812111379) (lf 16643981379) (lf 1812111379) (lf 1812111379)) (lf 106114751766673) (lf 63227757748243) (lf 3178789)) (node (lf 32437673631771) (lf 66524279136281) (lf 136904298930377) (lf 3211609)) (node (lf 864778000343957648) (lf 175926223011896) (lf 15503777959) (lf 15369109520))) (node (node (node (lf 1171471) (lf 15369355310) (lf 1171471) (lf 1171471)) (lf 3020251149) (lf 7315497035) (lf 16712114409)) (node (node (lf 14161436819) (lf 15369764960) (lf 14161436819) (lf 14161436819)) (lf 102816485367955) (lf 5973385237) (lf 3457327)) (node (lf 6862900449933387776138) (lf 106115288604825) (lf 53332555767837) (lf 3424615)) (node (lf 1384611) (lf 696397) (lf 15906463915) (lf 123155503644696))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 136349643374616) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876137) (lf 1679561) (lf 129757540335786)) (node (node (lf 25840603766799) (lf 105565330604086) (lf 25840603766799) (lf 25840603766799)) (lf 4094009357) (lf 15906480331) (lf 16443613405)) (node (node (lf 17044108140563) (lf 15436914790) (lf 17044108140563) (lf 17044108140563)) (lf 6863008549520194945170) (lf 16443416787) (lf 3309875)) (node (lf 51131384569883) (lf 9150418326558640242840) (lf 1843421) (lf 3244397))) (node (node (node (lf 1543626759) (lf 102265185058846) (lf 1543626759) (lf 1543626759)) (lf 100617059377319) (lf 118211393167559) (lf 7718330451)) (node (node (lf 96217938927759) (lf 123157785346106) (lf 96217938927759) (lf 96217938927759)) (lf 1360112928808026126) (lf 113813011087502) (lf 3326211)) (node (lf 118208171548823) (lf 16443154611) (lf 118211661586583) (lf 3522881)) (node (lf 157232243359758) (lf 103366643826842) (lf 193520556769360) (lf 3424633))) (node (node (node (lf 9740205152083657170950) (lf 12482723875) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7046766601) (lf 7047094345) (lf 66528306159669)) (node (node (lf 26939175854093) (lf 13825065027) (lf 26939175854093) (lf 26939175854093)) (lf 35737416605713) (lf 123709085556881) (lf 3490073)) (node (lf 1253401) (lf 12282388631) (lf 123709622509781) (lf 3440975)) (node (lf 15101075615) (lf 12685107373) (lf 2007269) (lf 10939924496))) (node (node (node (lf 10403045515) (lf 16643981347) (lf 10403045515) (lf 10403045515)) (lf 102816082665643) (lf 43435877294091) (lf 1892567)) (node (node (lf 3422773267) (lf 15369617486) (lf 3422773267) (lf 3422773267)) (lf 864788446912512144) (lf 14295916691) (lf 3326245)) (node (lf 10671595675) (lf 66524816023577) (lf 9150593986187843240088) (lf 3440993)) (node (lf 319523) (lf 12953526449) (lf 8121032777) (lf 86871619387416)))) (node (node (node (node (lf 1597575) (lf 102265050841116) (lf 1597575) (lf 1597575)) (lf 1026919682631073954) (lf 1876181) (lf 1941709)) (node (node (lf 43432789794827) (lf 117659958689846) (lf 43432789794827) (lf 43432789794827)) (lf 12684992683) (lf 15906480269) (lf 16376496348)) (node (node (lf 47832447000599) (lf 16644874360) (lf 47832447000599) (lf 47832447000599)) (lf 3825639475) (lf 16443482325) (lf 3473719)) (node (lf 10478164998020038606860) (lf 4094124083) (lf 1810589) (lf 3441009))) (node (node (node (lf 4764917767) (lf 113260301500446) (lf 4764917767) (lf 4764917767)) (lf 100617059360903) (lf 127007083520135) (lf 16443662563)) (node (node (lf 113810124955787) (lf 133053390143546) (lf 113810124955787) (lf 113810124955787)) (lf 96768768688294) (lf 5436465225) (lf 3514795)) (node (lf 100615985488019) (lf 16443220149) (lf 53332287348821) (lf 3227973)) (node (lf 10671579279) (lf 1548349) (lf 123709823844560) (lf 3539321))) (node (node (node (lf 92919001325703) (lf 1335363) (lf 92919001325703) (lf 92919001325703)) (lf 15637749927) (lf 14027399367) (lf 16443662517)) (node (node (lf 9731956873) (lf 15033172035) (lf 9731956873) (lf 9731956873)) (lf 4362477609) (lf 941365585509941392) (lf 3522845)) (node (lf 10330573028832560988168) (lf 31339772813337) (lf 136904298930391) (lf 3293523)) (node (lf 12953297041) (lf 12953559197) (lf 1612345848116297766) (lf 105562780467216))) (node (node (node (lf 13624369291) (lf 105564793733166) (lf 13624369291) (lf 13624369291)) (lf 11611234443) (lf 1679563) (lf 2039929)) (node (node (lf 12013707411) (lf 123159664394326) (lf 12013707411) (lf 12013707411)) (lf 63225610018867) (lf 8929188018558074372242) (lf 3326247)) (node (lf 102815008776339) (lf 106115288719513) (lf 14832722075) (lf 3539297)) (node (lf 1368227) (lf 614467) (lf 136904835670185) (lf 100065759117336)))) (node (node (node (node (lf 1335443) (lf 123155772080156) (lf 1335443) (lf 1335443)) (lf 56628540153895) (lf 56630151028807) (lf 202317388120112)) (node (node (lf 43433863536647) (lf 126456051843126) (lf 43433863536647) (lf 43433863536647)) (lf 15906349229) (lf 1504246261309063182) (lf 134156258083004)) (node (lf 47830836371463) (lf 3825639445) (lf 48934106587159) (lf 3522875)) (node (lf 12684861589) (lf 3959840795) (lf 15101304989) (lf 3539313))) (node (node (node (lf 13355786375) (lf 15369224222) (lf 13355786375) (lf 13355786375)) (lf 8486322021408760414342) (lf 7896134315035445444742) (lf 134706483585203)) (node (node (lf 113811198697607) (lf 113262583201856) (lf 113811198697607) (lf 113811198697607)) (lf 96218677297294) (lf 6510223437) (lf 3293449)) (node (lf 118208171532423) (lf 31339772796951) (lf 66526426882073) (lf 3162439)) (node (lf 10671595673) (lf 35738221977629) (lf 8929260084949279064226) (lf 3244411))) (node (node (node (lf 1138699) (lf 14362001443) (lf 1138699) (lf 1138699)) (lf 12416524425) (lf 14564335817) (lf 9150688575524852891828)) (node (node (lf 14027202705) (lf 15436636262) (lf 14027202705) (lf 14027202705)) (lf 106114751783081) (lf 1728595) (lf 3473695)) (node (lf 1269787) (lf 66524816023607) (lf 136904298930389) (lf 3473751)) (node (lf 15100747921) (lf 1581121) (lf 15638257831) (lf 117657408552976))) (node (node (node (lf 42333143965709) (lf 117659421818926) (lf 42333143965709) (lf 42333143965709)) (lf 12550758539) (lf 1663115) (lf 1693419988130136120)) (node (node (lf 14161207443) (lf 133055269191766) (lf 14161207443) (lf 14161207443)) (lf 92487031301390908245950482) (lf 7852433491) (lf 3359023)) (node (lf 12550660251) (lf 106115288703129) (lf 14765605018) (lf 3309923)) (node (lf 368681) (lf 1663171) (lf 1117020815994978472) (lf 13087473688)))) (node (node (node (node (lf 1006706695) (lf 10603487262) (lf 1006706695) (lf 1006706695)) (lf 56628540137479) (lf 56630687883271) (lf 7852679267)) (node (node (lf 113809185431691) (lf 12482797626) (lf 113809185431691) (lf 113809185431691)) (lf 25841409253391) (lf 114363102478534) (lf 3227907)) (node (lf 100615582834835) (lf 7852171285) (lf 1540278906820018198) (lf 3408193)) (node (lf 17044242358287) (lf 103916399648923) (lf 53332555800657) (lf 3309941))) (node (node (node (lf 11208417415) (lf 11677319203) (lf 11208417415) (lf 11208417415)) (lf 2751782921) (lf 5436416071) (lf 133605898215603)) (node (node (lf 7600842263877932630150) (lf 15369502784) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 3288719401) (lf 114912858316945) (lf 3522833)) (node (lf 7896026205551489900690) (lf 1396146674501730326) (lf 53332287234073) (lf 3244363)) (node (lf 12953313433) (lf 106115557187757) (lf 958565) (lf 3383707))) (node (node (node (lf 2885804043) (lf 15435874339) (lf 2885804043) (lf 2885804043)) (lf 1400875) (lf 14564270217) (lf 2039991)) (node (node (lf 5570207763) (lf 16644595832) (lf 5570207763) (lf 5570207763)) (lf 106114751733905) (lf 12470512451469814947906) (lf 3195173)) (node (lf 32437673615379) (lf 35737953542169) (lf 123709622395033) (lf 3277145)) (node (lf 1008893188419813520) (lf 175926223011888) (lf 1044962122311188646) (lf 126453501706256))) (node (node (node (lf 17043571204107) (lf 126455514972206) (lf 17043571204107) (lf 17043571204107)) (lf 7315234859) (lf 6241787981) (lf 16712114361)) (node (node (lf 954848893111279762) (lf 126458870415456) (lf 954848893111279762) (lf 954848893111279762)) (lf 133603213615283) (lf 7852499029) (lf 3506479)) (node (lf 1286173) (lf 136902151184553) (lf 53332555702301) (lf 3457383)) (node (lf 1417379) (lf 11953940565911115726914) (lf 15235375275) (lf 10201374744))))) (node (node (node (node (node (lf 1138823) (lf 86871887822876) (lf 1138823) (lf 1138823)) (lf 1482925) (lf 1745097) (lf 15168258218)) (node (node (lf 43432789811215) (lf 12214362166) (lf 43432789811215) (lf 43432789811215)) (lf 7315365933) (lf 14832771277) (lf 16443613373)) (node (node (lf 30238650343447) (lf 16241279077) (lf 30238650343447) (lf 30238650343447)) (lf 8929043885775664726162) (lf 14295916693) (lf 3359031)) (node (lf 51131384569869) (lf 9150449853405433495704) (lf 15101304989) (lf 3342701))) (node (node (node (lf 2617368583) (lf 105563719991326) (lf 2617368583) (lf 2617368583)) (lf 96218610196615) (lf 127007486189767) (lf 7718330419)) (node (node (lf 113810124972175) (lf 12483076154) (lf 113810124972175) (lf 113810124972175)) (lf 97318524510351) (lf 1712209) (lf 3350935)) (node (lf 100615582834823) (lf 12685090997) (lf 14430134423) (lf 3547567)) (node (lf 157232243326990) (lf 103366643761306) (lf 1585320401323098192) (lf 3449251))) (node (node (node (lf 84122371432583) (lf 12483584058) (lf 84122371432583) (lf 84122371432583)) (lf 11879653543) (lf 7047159881) (lf 13724904574675183108148)) (node (node (lf 10035389090457605750796) (lf 13826023502) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 4362477613) (lf 123709085524113) (lf 3522841)) (node (lf 48929945346057) (lf 828762948696850582) (lf 136903762043093) (lf 3457359)) (node (lf 10537345169) (lf 12685107357) (lf 1892455) (lf 95667175669776))) (node (node (node (lf 11476787339) (lf 16644333688) (lf 11476787339) (lf 11476787339)) (lf 11745468587) (lf 1486229663507824650) (lf 1892535)) (node (node (lf 5570453523) (lf 126457662455886) (lf 5570453523) (lf 5570453523)) (lf 864788446778294416) (lf 16309215443) (lf 3162407)) (node (lf 10537361555) (lf 106115288719541) (lf 9150593986187843141784) (lf 3473761)) (node (lf 352291) (lf 106115490054320) (lf 8121032745) (lf 10200834072)))) (node (node (node (node (lf 1204363) (lf 105563585773596) (lf 1204363) (lf 1204363)) (lf 1368103) (lf 1026937276964864194) (lf 1941677)) (node (node (lf 43433863536651) (lf 123157516910646) (lf 43433863536651) (lf 43433863536651)) (lf 15906218155) (lf 1695823) (lf 16376496316)) (node (node (lf 30238650327059) (lf 133056342933606) (lf 30238650327059) (lf 30238650327059)) (lf 4094074931) (lf 14832803989) (lf 3506487)) (node (lf 10537361557) (lf 4094124075) (lf 15101305045) (lf 3457393))) (node (node (node (lf 9597689991) (lf 117658348077086) (lf 9597689991) (lf 9597689991)) (lf 127005875364007) (lf 127008023109831) (lf 16443662547)) (node (node (lf 113811198697611) (lf 136351925076026) (lf 113811198697611) (lf 113811198697611)) (lf 792729753094504590) (lf 6510223439) (lf 3547567)) (node (lf 118208171532435) (lf 16443154581) (lf 53332287348809) (lf 3260741)) (node (lf 10671546511) (lf 35738222026805) (lf 1859683) (lf 3162491))) (node (node (node (lf 110511187370119) (lf 1597603) (lf 110511187370119) (lf 110511187370119)) (lf 12416589993) (lf 14564270279) (lf 16712114389)) (node (node (lf 11879456911) (lf 15033983072) (lf 11879456911) (lf 11879456911)) (lf 4362477585) (lf 1008921229322190992) (lf 3359007)) (node (lf 12416393367) (lf 66524279136309) (lf 136903762043081) (lf 3342675)) (node (lf 15100780689) (lf 12685058205) (lf 1612345848116068390) (lf 9664225296))) (node (node (node (lf 13624500363) (lf 11677491246) (lf 13624500363) (lf 13624500363)) (lf 102816082649227) (lf 1695947) (lf 66527500640313)) (node (node (lf 14161191059) (lf 14362124374) (lf 14161191059) (lf 14161191059)) (lf 32439284424723) (lf 1744981) (lf 3162411)) (node (lf 10671579283) (lf 136902151184567) (lf 14161633435) (lf 3162467)) (node (lf 1400995) (lf 680003) (lf 1117020816129425608) (lf 102264782405656)))) (node (node (node (node (lf 1597587) (lf 126454307012636) (lf 1597587) (lf 1597587)) (lf 30239724199943) (lf 56630687948871) (lf 202317387923504)) (node (node (lf 43433863667727) (lf 133053121708086) (lf 43433863667727) (lf 43433863667727)) (lf 15906218125) (lf 1504246261309030414) (lf 3162371)) (node (lf 47832447049751) (lf 7852204085) (lf 1540279456911474758) (lf 3277117)) (node (lf 121508719730837) (lf 3959775259) (lf 14832803997) (lf 3359091))) (node (node (node (lf 10134610055) (lf 126454441230366) (lf 10134610055) (lf 10134610055)) (lf 8486322024707295297670) (lf 8486430125394151096454) (lf 16309313747)) (node (node (lf 113811198828687) (lf 117660629778496) (lf 113811198828687) (lf 113811198828687)) (lf 1450033) (lf 6510223433) (lf 3326217)) (node (lf 118209782210711) (lf 30239992635415) (lf 66526963769429) (lf 3211591)) (node (lf 10671595665) (lf 35738221912093) (lf 827491) (lf 3277179))) (node (node (node (lf 1006739467) (lf 14362632278) (lf 1006739467) (lf 1006739467)) (lf 15637881001) (lf 15638077641) (lf 2040051)) (node (node (lf 7674638247921714299016) (lf 16241279043) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524493969) (lf 63227757764691) (lf 3490079)) (node (lf 17044376608787) (lf 31339772715033) (lf 123709622493337) (lf 3490135)) (node (lf 15101075609) (lf 35738222010417) (lf 15504007367) (lf 123154966773776))) (node (node (node (lf 918828891648401546) (lf 123156980039726) (lf 918828891648401546) (lf 918828891648401546)) (lf 6862972516324592599178) (lf 5436448843) (lf 13872496542763149099064)) (node (node (lf 12013756563) (lf 136353804124246) (lf 12013756563) (lf 12013756563)) (lf 92487031319405306755432466) (lf 6241853525) (lf 3408175)) (node (lf 12550627475) (lf 136902151184565) (lf 14094516378) (lf 3342691)) (node (lf 434221) (lf 1728707) (lf 15906660555) (lf 113259898847256)))) (node (node (node (node (lf 1543577607) (lf 10940039198) (lf 1543577607) (lf 1543577607)) (lf 88858040197222780681601030) (lf 98530627489893313900199942) (lf 7852679251)) (node (node (lf 87420906365063) (lf 13087752250) (lf 87420906365063) (lf 87420906365063)) (lf 1360113478899417126) (lf 936862535504150670) (lf 3260675)) (node (lf 118207768879251) (lf 12416622771) (lf 14564384979) (lf 3440961)) (node (lf 1288046537603203086) (lf 103916399583387) (lf 1585320401323098192) (lf 3342709))) (node (node (node (lf 13355901063) (lf 11678277678) (lf 13355901063) (lf 13355901063)) (lf 3825606697) (lf 5973286983) (lf 1099011914909499570)) (node (node (lf 7600842271574581174410) (lf 126456722931776) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 35737416622097) (lf 123709085573321) (lf 3391763)) (node (lf 7896026202252887867526) (lf 1396146124410372118) (lf 66526963769369) (lf 3293515)) (node (lf 15100797081) (lf 106115557187741) (lf 1876195) (lf 83572547584016))) (node (node (node (lf 5033287691) (lf 15436374118) (lf 5033287691) (lf 5033287691)) (lf 32438747504683) (lf 15638012041) (lf 1990887)) (node (node (lf 1812127763) (lf 117661569302606) (lf 1812127763) (lf 1812127763)) (lf 864788446912544936) (lf 12470512450370236071954) (lf 3227941)) (node (lf 32437673615371) (lf 66524816023605) (lf 136904298930329) (lf 3244381)) (node (lf 1008911880251736216) (lf 175926222979120) (lf 1908841) (lf 133050571571216))) (node (node (node (lf 25839664226315) (lf 133052584837166) (lf 25839664226315) (lf 25839664226315)) (lf 4094042157) (lf 7315529805) (lf 1121530463204868280)) (node (node (lf 954862087250813074) (lf 133055940280416) (lf 954862087250813074) (lf 954862087250813074)) (lf 102816619585683) (lf 6241820693) (lf 3522863)) (node (lf 33537051025429) (lf 136902151184537) (lf 1567303803253391388) (lf 3506535)) (node (lf 1482915) (lf 1646787) (lf 15839543498) (lf 15369175064))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24563eb82c310ed 0x21b248bc5bb0c15 0x1f3248cc2c3059e 0x246648c87c70582) (w 0x172a48dc4af0925 0x173248ec3eb07e2 0x103a48fc1e503d6 0x1134250492188aa)) (q (w 0x246430c4923894a 0x249e04282a0924b 0x1b3a494c7bd0ef1 0x24b638d892b8f7a) (w 0x1e9c37c492f8346 0x23f42f089009263 0x24d629f88009267 0x2e249bc7bd0e35))) (q (q (w 0x3c41d2493980ce 0x24f625e84a09277 0xf7c49fc6af0e49 0x1dec3d386d29283) (w 0x244449a88fc9287 0xf7c3568722926b 0x1e9c3d249458dae 0x19cc4a4c71f128f)) (q (w 0x1e943d3878c9297 0x253e2a8840e929b 0x1d924a8c7bd0de9 0x16944a9c7a50f4e) (w 0x19c24abc67512ab 0x24ac3b149598bc2 0x16944aec1a712b7 0x25863de87a292bf)))) (q (q (q (w 0x258e35487a50ce9 0x1d8a4b2c94712b1 0x256c2d249678f7a 0x25ae49487a292d3) (w 0x1f0a4b6c4b90fb9 0x1d84371496f8972 0xff44b8c1f90e62 0x19d44a483de92e7)) (q (w 0x25de355877c92eb 0x1bd24bcc9690345 0x258438346f5926e 0x25ee2378570926f) (w 0x25f61fa83f90bfd 0x1e2a4bfc4e70ae1 0x130420749818f7a 0x1abc36c44bd897a))) (q (q (w 0x260e3d087848db3 0x26160fc860b0dbe 0xff430589830e59 0x1aee3b586ba8c17) (w 0x9c415a49838f26 0x262610c829e930f 0x262e2b886330bfd 0xe8a4c6c9510f15)) (q (w 0xb041ef498f8602 0x1bec3c886d49323 0x265620884a49327 0x24924cbc4b90b49) (w 0x19bc30c49258bc2 0x1d8c3c583df0b4a 0xc0c00c49998e36 0x1ec4380499b83e2))))) (q (q (q (q (w 0xbd60fc82f50db6 0xce2380c1370365 0x26043bc499d86aa 0x18524cfc6130ef3) (w 0x6924d0c679129a 0x41c0d349a39326 0xa34147868e934b 0x26a62c288b8934f)) (q (w 0x26ae35586fb0545 0x26be0d389ad8daa 0x26c61ee892d034d 0x226a4d9c3750419) (w 0x624dac3cd078e 0x222a4dbc8cb10ae 0x624dcc869016e 0x21a444488430156))) (q (q (w 0x26f63b587689377 0xf742d189bf8e46 0x270e3c887469383 0x1bf43a4c76b0e91) (w 0x1aa6354870a938b 0x624e3c95b0b45 0x1c4a4e4c16702d2 0x211c4e447138f76)) (q (w 0x624e5c16b113e 0x62425c8b31096 0x6242dc85b119e 0x103a423c89f108e) (w 0x10bc24e49cd897e 0x27362c189cc939f 0x164c2c7c58f081d 0x26ce1bd89b28b27)))) (q (q (q (w 0x27462c584690ae9 0xf722a4c549129d 0x1aac37d494f937e 0x26ae4d587208df7) (w 0x274e47080b710ed 0x103a4eac3490679 0x22f445a89d78976 0x4c00b817a93b3)) (q (w 0x5bc0b9801893b7 0xfd41fb857093bb 0x27863de870693bf 0x19d24f1c9370679) (w 0x278438d49e59292 0x1caa4f4c33d13cf 0x15041fe875b0f66 0x27ae356870e8a83))) (q (q (w 0x1a324f6c6d7067a 0x1d4a4f7c5c30b8a 0x27c636987538f4e 0x1ef43a849f38a36) (w 0x1b3a4fac7a30ea3 0x1aa436946cf9302 0x1864357879493ef 0xcfa4fdc72513f3)) (q (w 0x50a4f5c6d713d6 0x1abc3ac49fd81e2 0x62392c7250a3a 0x1bfa421c8891086) (w 0x1d4c3a249ff8d5e 0x22341aa88f69403 0x162c2074a03916e 0x22342988898940b)))))) (q (q (q (q (q (w 0x1d443b14a07911e 0x1ab635686d69413 0x223c45c83551201 0xeec16a820c8daf) (w 0x228c478885710ea 0x27cc0d04a0b8522 0xbdc3508702941b 0x215c10646a18dc2)) (q (w 0x1ca41fe485791e2 0x7bc0f883a2941f 0x170c2e2868e9423 0x26ce50889b31427) (w 0x1a9e0fc86a70dc9 0xc561fe831512e1 0x15ca372c743092d 0xa2c1d1497181ea))) (q (q (w 0xe92508c3bd07ce 0x25443b14a158782 0x28660ba81b2942f 0xab250dc0ad1095) (w 0x2ac0d94a1d84e2 0x286c45a4a1f82e2 0x1b9635886e49437 0x1d8a510c2710c05)) (q (w 0x288e2d186e58dca 0x1f92512c0b70365 0x16cc3004a27838a 0x28ae4d583dc9453) (w 0x1d8c516c7bd0e85 0x28c64fb819e945f 0x125c519c9c30da9 0x28de4bb8754946b)))) (q (q (q (w 0x1c2a0cfc9ad033d 0x65c080470b9262 0x69a0cbc32b0a1e 0x24c64108873146a) (w 0x69a4d6c3f30871 0x208443a8a3593e6 0x28ee11782b49473 0x28f645583b3102d)) (q (w 0x28fe40c83b31159 0x69a520c5e10b9d 0x21c400c4a43928a 0x214c00c4a45907e) (w 0xc8c0804853918e 0x292613782b0948f 0x292e11282d50565 0x22ac41b815b102d))) (q (q (w 0xeec17c83a2949b 0x2946355878e949f 0x2202529c06d0c05 0x180a52ac8750a62) (w 0x134a52bc28d052a 0x128a52cc4070812 0x80c1c14a5b8866 0x81c1c24383870e)) (q (w 0xafc1ef43878402 0x118c26a857694bb 0x29864c6861494bf 0x8ca3cbc7bd0f2d) (w 0x138420747bd8492 0x299617483a294c7 0x10c42524a6784ba 0x29ae25384a294d3))))) (q (q (q (q (w 0x29b63328661121d 0x29be479865f11e9 0xc9c1d24a6d94da 0x1c2c1524a71863e) (w 0x29d63d8869694e7 0x29de0fc80050db6 0x19d253cc6430ce9 0xd6c3fd4a7b8a7e)) (q (w 0xccc48086d7037a 0x29fe0de87f894fb 0x2a06488866511ed 0x2a0e32c865b11e5) (w 0x196c47a4a819502 0x23da543c657150b 0x2a1c4898a898cc2 0x223433188f49517))) (q (q (w 0x19a43308896951b 0x1bd41ee4a8d951a 0x1a5c0024a8f8542 0x11344d646978d32) (w 0x129425086670d33 0x1c0078471027e 0x1ac4383833a9523 0x2a4654881b28d63)) (q (w 0x6ca549c03f0945 0x2a424b8c16f12e2 0x24dc33c4a9182e6 0x1a642504937867a) (w 0x7bc15a4699894a 0xd544024a9583da 0x7b41194a9786a6 0x2a661aa886c8467)))) (q (q (q (w 0x5d42b94a9b90d2 0x272405a8276953b 0x1c524e4c06702d6 0xd6c33a46af8d5e) (w 0x237c32d88ea8e2b 0x29ee1ad8a7a953f 0x1742550c1030365 0x16fc2da4aa38432)) (q (w 0x1aac3864aa583e6 0x1ac0368606954f 0x2aae30486009553 0x11bc2524aad84ba) (w 0x19c0348606955f 0xf7c4f3899c9563 0x2ad61aa83de9567 0x169e2d389530cf1))) (q (q (w 0x2ade25c82c30c31 0x1d0a55cc5e10cf1 0x1aac39049819302 0x2aee320868c8d57) (w 0xac255ec0410565 0x1aac3c74abf84e2 0x1a42560c3df0d57 0x1862561c641075a)) (q (w 0x209a562c5e10972 0x196c4464ac786aa 0x1a2c2ff4ac98cba 0x196432b85b49597) (w 0x198c33385b4959b 0x128421284d2959f 0x16245024ad1894a 0xa82569c571140b))))))) (q (q (q (q (q (q (w 0x13a42bb4ad594c2 0x6456cc17715af 0x19c05480a304ee 0x2b76285865495b7) (w 0xf6c56fc9e70675 0x41c518833a95c3 0x47c2944a3186b6 0x1a42571c0170a92)) (q (w 0x182455d4ae5864a 0x2b9e32086909577 0x2812574c1770ae5 0x12942b883f3084a) (w 0x1a4c196868c95d7 0xa3414882b095db 0x2bc612382b095df 0xad4123803d0469))) (q (q (w 0x148c5754af38562 0x1df6553877c95eb 0x2aea553c6090d19 0x149c2bb4af78af2) (w 0x1a3a57dc1b315f3 0x29fa57ec6090c82 0x29fe1998a0306b6 0x162457fc4e30ae1)) (q (w 0x2c0e317868c9603 0x1a4431f83210609 0x141427643058cc6 0x2c1e11485dc960b) (w 0x1a4a584c2d70565 0x2c361d68b0b8c12 0xa82587c1bb0fa9 0x5d41d54b11931a)))) (q (q (q (w 0x2c5628686929627 0x2c5e1fa83f70aed 0x169e25c85e10b4d 0x273239dc7b10e75) (w 0x2dc52249cd8b02 0x11bc2bb4b198166 0x2c761e086909637 0x2c7e1e0864f0d21)) (q (w 0x1e2a590c2b70c2d 0xd6c4614b238ea2 0x2c9e2b781b2964b 0x1dea594c4e70aed) (w 0x10bc252477b8f4e 0x22cc25f89d8885f 0x160c2ba49d9916a 0x2cb62c1840e9657))) (q (q (w 0x19ca597c5830ae1 0x2dc25049e393c6 0x22d40598a1a9663 0x1d0e4b087429437) (w 0x103a4b0c20705cd 0x103a599c50b08ba 0xf4a59ac5450a96 0x1c2c14f4b378522)) (q (w 0x156e2ad840e8e17 0xb8a59cc5350ce9 0x96a171c2e50402 0xba41d542e58bbe) (w 0x2cf64f0878a9677 0x2cfe2e7877d0679 0x15da5a0c2730569 0x12fc4eb4b4388ea))))) (q (q (q (q (w 0x2c46588861693af 0x1bfa5a2c0b70949 0x1fa400c46ff93f2 0x1aa419d47e98fea) (w 0x1453a872893f3 0xbbc53b472987fa 0x7ec00c4a7585d6 0x2d1e18083aa83f7)) (q (w 0x15c25a4c50b0d19 0x1c2c19f4b4b8a02 0x21a41a987ea8e17 0x253e4a785a0969b) (w 0x21d25a7c76b0f25 0x11b42ba4b518cc2 0x11bc24e4b538b16 0x2d5e29985a096ab))) (q (q (w 0x1f225acc5850d21 0x2d764348b5b810a 0x1884350c6a103f1 0x27c428c4b5f8622) (w 0xa244b94b618346 0x25ce4ad85a08513 0x68a5b1c5790346 0x19942da4b658212)) (q (w 0x27dc0d345b58cc2 0x18d432a4b678676 0x27941ed4b69864a 0x16b40e784cc93cb) (w 0xe925b5c409080e 0x17f41d54b6d82ea 0x167a5b7c1750aee 0x12bc24a8b71945e)))) (q (q (q (w 0x282650485a496e7 0x155c2074b758a36 0x15542ad4b778aba 0xc9419683a28ab7) (w 0x2dee4b481a496f3 0x68a5bec0870962 0x255433c4b7f82b6 0x298a4aac5e10a7e)) (q (w 0x2bc415a4a6387ea 0x1b403284a095e3 0x2e0e30685fe9703 0x2d3c3b44b8588d6) (w 0x169451784928ed3 0x2e1e51981a6969f 0x68c5c4c9f70675 0x14644f881a69717))) (q (q (w 0x2e3e2578612971b 0x45c4f9c9f30345 0x2e4e13a8b469723 0x184a5cac4ab0b49) (w 0xff25cbc5a10ed2 0x5540d147338e66 0x2e6e1b2886c9733 0x17842e5896b0cf1)) (q (w 0x259c383496b90fa 0x259e4cf85ca8e0f 0x20844cfc117034d 0x2e7e0868b74973b) (w 0x259a5d0c7630b45 0x1d5a5d1c5e1095e 0x45c49847578ed6 0x129c3e38821010e)))))) (q (q (q (q (q (w 0x21cc2d681d5037e 0x295408b8b62974b 0x21d4331865710d2 0x20842c088770cc2) (w 0x15dc4ee857102aa 0x1c424eec871107e 0x2e943f547118e4e 0x15cc07b863e96c7)) (q (w 0x11d400c85890c96 0x21c441f89dd0bee 0x128401d849c93bb 0x246c4c08612974f) (w 0x14d45b14ba9895e 0x5d41824b638a56 0x5545b18b911042 0x2ea443b85810ae6))) (q (q (w 0x21a4304883f0bc2 0x105c32b88810cc6 0x11bc330887510e6 0x192c58084630bee) (w 0x197c43e89dd0012 0x192e25785a2860b 0x10e624e8ba70871 0x15c241fc4af0c2d)) (q (w 0xc14207848b090a 0x168a182c87b10e2 0x1d9c2d149dd8972 0x2c06309878f0f22) (w 0x1692591cb230a2d 0x184c3c787910ece 0x2d8e08b81a28f1f 0x5d40aa8b651041)))) (q (q (q (w 0x2eb6271840e9757 0x191c39887610f39 0x17842e54baf87fa 0x1d943a985189763) (w 0x1cb639683fc9767 0x2a6c1ad81d70fd5 0x18345d64bb590d2 0xc16182887110f6)) (q (w 0x10e25dbc6490d19 0x11b45974bb988d6 0x146c08487ea965f 0x1cc639883fc9777) (w 0x2b4a5dec36507b5 0xa0c3054bbf88da 0x2f0e4a986709783 0x1a3c2bc86410b3e))) (q (q (w 0x28bc2d14bc58d26 0x21c5e4c495178f 0x2f362318bcb8962 0x1d1c3c886d50349) (w 0x2f3e04384970e8f 0x15da372c6e50b49 0x15e42d14bd182f2 0x2dc65b8891a97a7)) (q (w 0xcea5eac10916e9 0x1d0c4ac4bd7822e 0x162434647439236 0x2f6e1b2895497b3) (w 0xf6a5eecbb110f9 0xd945efc6791292 0x16062c0897a97c3 0x2dc21dfc3bf0749))))) (q (q (q (q (w 0x15e44398417095e 0x15dc2b9846308de 0x2f661828bd896e3 0x103a5f1c5930d19) (w 0x21ec5df4be5965e 0x21ec5ec840f10e2 0x105c2494bbf90e2 0x1e9c3a2897b10e6)) (q (w 0x129c5da86730f4a 0x1904285850d0b5a 0x21ec5f2887d0bc2 0x220443a866310e2) (w 0x18b42ff84630cae 0x2f661828661177e 0x21ca5f2c4171235 0x1e9c3a28be508de))) (q (q (w 0x118c32089590f4a 0x17fc5ec887714aa 0x21f41828bbf0c5a 0x198432b888110ea) (w 0xe6c14682768f4b 0x2efe25385a48737 0x17323d2c65f0f49 0x75c4924bd9841e)) (q (w 0x2fa64fa851697cf 0x6925f5c1550755 0xd4c1ef4bed810e 0x2a961fc8aa497df) (w 0xc22523c0ed148d 0x7b411b430983e2 0x19562e28654846f 0xc1a21ac3f30869)))) (q (q (q (w 0x7bc13b430783e2 0x13b61fb84ec84ef 0x10da11ac1ed0469 0x17042f8443787e6) (w 0x17be2e085ee8be3 0x17d22f9c5c10be5 0x2b458c45c18b82 0x1ef60f687bc8beb)) (q (w 0x2c1258cc5c51665 0x171456e4b0587ee 0x2b360f98acc95bb 0x2da2567c1f3159d) (w 0x7cc2da4b338b8a 0xe6e0f8839a8b6b 0x108a323c5bd0c8d 0xfb4233442387d6))) (q (q (w 0x98e0f3826288cf 0xbda2f4c5b90bd1 0x79410f42f783d2 0x137e1f784de843f) (w 0x88a26ec3ef09b9 0x794110422383ca 0x10861f584208443 0x16c220fc3eb083d)) (q (w 0x2ac5a045b183d6 0x26ce1e089b296d3 0x2bca53fca7f11ed 0x2b45484a95952a) (w 0xbd60f482f49523 0x2daa4e4c1ef1391 0x16f45af45918b22 0x2b6e0f78ada95e7)))))))) (q (q (q (q (q (q (q (w 0x125afc533173d 0x1a9400246a38d46 0x1a6e34d80048d4b 0x1234ec69d0009) (w 0x1afc07440058d3e 0x1a7e36d81f881d3 0x7e235fc6dd03f1 0x1b840fc46db8dbe)) (q (w 0x7e637181f88dbb 0xff236fc72b07f9 0x1ed434143fd8e5e 0x1b8e3db86828dc3) (w 0x1a0a395c7b90d05 0x1eec36546838f5e 0x3a63dd80e88d97 0x1ae2361c7a70d85))) (q (q (w 0x1dac36246b98f22 0x1af639386bc8d8b 0x1b32363c7270d8d 0x1ec43b746cd8e4e) (w 0x1cbe3d887348e4f 0x1bba373c7b10dcd 0x1ec434146ef8f62 0x1a6e3d9869a8d07)) (q (w 0x1b7a35fc7b30d7d 0x1e843b846df8f66 0x1a763d0869c8e6b 0x1cb236dc7a10db5) (w 0x1e243b9472d8f42 0x163c480048ed7 0xff236ec7890db9 0x1d8435a43fd8f12)))) (q (q (q (w 0x1b063b086c08d6b 0x1cfa39cc7610e71 0x1d843a6473f8ec2 0x1a8e3b086a28e9b) (w 0x1ada398c7610e61 0x1c6437646b78e32 0x1a9638c86a48ddb 0x620f6c1ed0031)) (q (w 0x7cc00c41ff83fe 0x7be0f7801883e7 0x620f8c1f10031 0x213400c41fd83fa) (w 0x1d8640f80188e33 0x623b7c85f0031 0x219c00c477190c6 0x663e280188ee7))) (q (q (w 0x832005c00b0419 0x5410640118022 0x836427820c802b 0x16c62db83f10b61) (w 0x2b3a3c4c3f91599 0x1414599479187f2 0x16d61fc85b48f43 0x1c620f9c3f903e5)) (q (w 0x2344106471987d2 0x1d864158760841b 0x1dc23b7c8d50edd 0x23743b9477191b2) (w 0x663e880188ee7 0x294a3d3c1e915e5 0x21c45d647af80d6 0x25623d8c7a510f6))))) (q (q (q (q (w 0x11b42ff47b397d2 0x1e9418287b10c6e 0x1e961eb8672860b 0x1ec6008800b03e1) (w 0x185a3dac3b307b5 0x1ee61ee87b78d56 0x14623ddc6a30e09 0x12623e2c67513ea)) (q (w 0x69441047d18e8e 0x21360b183a4903f 0x129c26189190c2d 0x217e5288616909f) (w 0x19e2431c6a50eed 0x2912433c3df1292 0x234600880150016 0x12cc3a3c7470929))) (q (q (w 0xf043494a53810e 0x2b3e26a8572959b 0x2cce28c8af382aa 0x4245b04b6b96ca) (w 0x21c443d858e975b 0x1f1608687c48b1f 0x21ec1bb837d11a1 0x2fc649683da97d3)) (q (w 0x2fce30989810925 0x17fa590c6091641 0x14143484bf58c12 0x2e2e1788b8a97ef) (w 0x184a5fcc10d0a31 0x2ff63468bfb8c12 0x105c28b875514a2 0xe40f64bff8bc2)))) (q (q (q (w 0x1f161ad87c49803 0x2e3629a81091719 0x300e434866710f9 0x30161ed8ac30ce9) (w 0x1d4449f8c078f46 0x41c4344c098eb2 0x303623785749817 0x2832607c1750ae9)) (q (w 0x213a506c417010e 0x18241ee872114a2 0x14145ac868d075a 0x21b448c84cd12f6) (w 0x14d43f581d703aa 0x163c438887b081e 0xcec3108672909f 0x1b4c608c6a9128e))) (q (q (w 0x178443481070346 0x20843f5887d0cd2 0x21fc26681c303aa 0x25ec2c785ad060a) (w 0x5543328669176a 0x21ec20784e10ae6 0x258a5dac58f10e2 0x2d945d686d30c3e)) (q (w 0x304e604851892c7 0x258c0aa857309aa 0x21b43f5810906ca 0x70c0ec81d51042) (w 0x213c182887f099a 0x163c2d68bb510ea 0x305e03d84a4982b 0x145c0aa8411034a)))))) (q (q (q (q (q (w 0x11bc49587510aea 0x2d641d683dd0e36 0x6fc43689191042 0x25ec26a84c303ae) (w 0x2d940aa8c0c9833 0x14643ac86d91837 0x10445574c1d8212 0xd946048517183f)) (q (w 0x20840e285f510da 0x139460c87eb183a 0x30544bd84d50a0a 0x16b45da8875109e) (w 0x163c438887b081e 0x2e045d38a44909f 0x213c4404bb58ade 0xcec3118674909f))) (q (q (w 0x20840438b8c982b 0x30660eb81c50fd6 0x5d460ec68110d5 0xf0460e4c219042) (w 0x258c6104c2396b2 0x21b2610c15506ca 0x14ac2b98c211846 0x155c28588750fd6)) (q (w 0x103c42785450a02 0x22042c7887110f6 0xf9a427c30510fe 0x4a45224c2185c2) (w 0x5bc5224c2395c6 0x5542b94c2582e6 0x30a60aa8574984f 0x15c2615c64f0d19)))) (q (q (q (w 0x1c92616c4d508c6 0x2d3457083db0c52 0x2c7c348886d075a 0x434340886b0c9e) (w 0x21cc20b8ba50fd6 0x21a432c887d0aaa 0x1c9632d88750cba 0x181c554839f04ed)) (q (w 0x1a3414a846f0aea 0x1e24392864f0d22 0x213c2c7830510fe 0x163e438887b081e) (w 0x1952392c9fb07bd 0xcb63468693065a 0x213e39189bd0b49 0x108a468c87b11a1))) (q (q (w 0x166420749fb8052 0x24fc3a545978b2e 0xcb42848b488b33 0x186411f86729693) (w 0x27ec2494b4d8bce 0xc5c32349fb892a 0x124a617c6710cf2 0x1a92618c47d08f2)) (q (w 0x125c249805f004a 0x146c07184de9867 0x30cc3a74c358a2e 0x145c28d80e309be) (w 0x1cb43af857e81c7 0x124c02f84668aff 0x12bc2d2475f892e 0x18642418bc0986f))))) (q (q (q (q (w 0x21e45e0c5e10c26 0x1e0a61cc88110de 0x26fc2d047838d4e 0x14a261ec3db1877) (w 0x18a428c4c239846 0x69404686a4987f 0x44420986d90e66 0x16944bc8b4f0eda)) (q (w 0x29142bd857d0036 0x5d40bb88091042 0x118c23a815502d6 0x21e42bc85710ae6) (w 0x2d0a620c83d10de 0x1a044358b4382f2 0x311623a85749887 0x187c4ac4c4782f2))) (q (q (w 0x1d444a385171893 0x1d02625c7630eca 0x1952626c75f1866 0x118c24a4c4f864a) (w 0x5d40d9857500f6 0x40c08b882118a3 0x5d45cc882098a7 0x314c28c84d50ae6)) (q (w 0x1d8c36c8a2d0ea2 0x2912629c5a50eda 0x1ec0d981210236 0x5d42bb846316e6) (w 0xcfc375822098ab 0x18a420c86a3169a 0x146c0ac81570c3e 0x21bc08b8b630a32)))) (q (q (q (w 0x310c62a4b4d907a 0x2f262ac68110d6 0x3c07a81b30376 0x123c62a84ed0012) (w 0x21fc340886b02ea 0x315e30f851898ab 0x31543f5810d14f6 0x29444a38b4d1042)) (q (w 0x1d9436c87110ea2 0x20243b687630ece 0x15e42c4858d0b3e 0x199c43484af18a6) (w 0x295443a88810b8e 0x2d3643f868110d6 0x1eca629c56d0749 0x310426a8bff0c82))) (q (q (w 0x29544408c4b0b3e 0x12bc43a887d082e 0x21fc340886b169a 0x15e4625859e8f67) (w 0x21f420b84af0f66 0x21d4440887f169a 0x282428c47b394aa 0x2d3636c81a29413)) (q (w 0xe925ffc3c1074d 0x1682620c6910c6a 0x197c3d94bb39766 0x315631686009897) (w 0x17843a18abb17e5 0x21f42b88463095e 0x2954625887d082e 0x253a3a1c88110ea))))))) (q (q (q (q (q (q (w 0x13d44ac4c598766 0x1d444a380e30a2e 0x167c3b18765145a 0xe9262dc417095e) (w 0x15e462d4c5d82d6 0x186c625887d0e86 0x220443a8a550f66 0x1d7a3a1c86f107a)) (q (w 0x16c461887750e7e 0x21bc5ee84af18b6 0x25dc4e1861b107a 0x105c26a85170eaa) (w 0x2fd43094c5b90fa 0x1ecc62d888098bf 0x21d46258a550e86 0x1ece32f887c8e87))) (q (q (w 0x15243348c0b0fd5 0x25e420881030a52 0x118c2368821169e 0x15cc2b8815502ea) (w 0x1e3a605c87b10e2 0x1784257832d0c12 0x1384332888110fa 0x1a0443584af1816)) (q (w 0x168a605c74310fe 0x28b43b3878b1872 0x14a420884931386 0x118c43e8a450252) (w 0x15cc2b8866502ee 0xc1a625cc47095e 0x31861d38c5b8642 0x31962fd8c638756)))) (q (q (q (w 0x15f43944c678aea 0x43c2d181a5011a 0x5540b58b991012 0x21a4628882118ce) (w 0x1b6451689bd0cd2 0x184c3ca878b0f26 0x20f443788790c12 0x311c522801b095e)) (q (w 0xcb443f868110d6 0x4a4332887d0bc2 0x312c27484e1148a 0x14ec29b853f0fd6) (w 0x21ac6238c0b0a56 0x1d0c440887f0d02 0x30ba605c7430cc2 0x1e1c3cf891707f6))) (q (q (w 0xa0c11f83170d4e 0x251c30c89590cf2 0x2e5c3b3876514a2 0x68a18bc5e10b3e) (w 0x198443f479f938e 0x2a6410f4c4b8d02 0x1a7c5e286e70782 0xa0c304823f0836)) (q (w 0x184c33c8bdd0b9a 0x178430e86450c32 0x21e4332887d12b2 0x29444a384af107a) (w 0x1d8c3b387651252 0x308a2cfc4af0b3e 0x2f1c48d4a9990f6 0x5dc2bb8463178b))))) (q (q (q (q (w 0x2a64208842b148a 0x167c295853f0fd6 0x317a2cfc4af1886 0x199443e8aa50bc2) (w 0x15e42d1876714a2 0x162c257859f0ad2 0x21ec438887f140a 0x302c625886b0af2)) (q (w 0x25522cfc8810e86 0x19842cf4a9986b6 0x3e4276459f8e86 0x11b459787438aea) (w 0x2eea5eec4090b06 0x145a5ddc52b0aba 0x135428b4c0b882e 0xcb2621c7511847))) (q (q (w 0x163c2048c4b8c1a 0x2fb2628c59f10ee 0x6fc1d2882102aa 0x2d643f58655064a) (w 0xf741ef83ad06ca 0x185c3ca893f0db2 0x21dc440886d1232 0x2de2633c7c70b3e)) (q (w 0x2d642b886550bf6 0x319c60c83c109aa 0x131c3e3868110d6 0x220443f85ad094e) (w 0x167c43b832d0c12 0x2d62634cc51080e 0x2ccc4b14c6b875a 0x12cc63349638212)))) (q (q (q (w 0x258c41081c30f8e 0x182443683651812 0x1a044358407065a 0x21dc628855d0fd6) (w 0x2204634852b0b3e 0x17ec2b8496390fe 0x195426a8b791667 0xf043e38b591832)) (q (w 0x1a04435896303b2 0x21fc2cf8877065a 0x21d462884071102 0x21fc6338c1c92c7) (w 0x80c1948c209833 0xf043078b590caa 0x182460c868110d6 0x129c203887f065a))) (q (q (w 0x258c2a585ad098e 0x16142cf887718a2 0x87a4b1c59f10ee 0x1bb4166810d0216) (w 0x1ddc1ef851b0b9e 0x16c449f87511252 0x19e44b587ad0f46 0x14d443e85e106ca)) (q (w 0x1bb656183da8217 0x7143f5810b10d9 0x1e2c5f3410b837e 0x125c0848a2d0fd6) (w 0x42c41080871262 0x123c32f887d082e 0x1f1c253861b1102 0x21dc4b18305098e)))))) (q (q (q (q (q (w 0x167c43b85ad0b3e 0x185a085c96316a2 0x251c52886751576 0xd941ef871f0e42) (w 0x1f1c43689190966 0x2e6a4b5c1c3038a 0x1e8c3e3867903b2 0x2eec51c8751010e)) (q (w 0x208408485e1082e 0x21d4440852b12d6 0x42c2ae87eb0a96 0x167c43b8963060a) (w 0x21dc2c289630f66 0x1cec507410b8b3e 0x61c06343058ebe 0x24640d983dd00f6))) (q (q (w 0x40c43688090f8e 0x168c0de81b50376 0x1d4c3b387eb0a3a 0x270c299893f0d7a) (w 0x2f945a7874b0e8a 0x12bc2ba846309aa 0x196443e84170ae6 0x5d432d88750216)) (q (w 0x308c5b841878216 0x1a2c1d3459f882e 0x6cc08d84ec8f67 0x14cc03d85770fd6) (w 0x2f942cf849708c6 0x1d445168875082e 0x196443e81750cb6 0x12bc2c4868110d6)))) (q (q (q (w 0x15e42578ba110fe 0x2084340886b030e 0x61e43b887f0216 0x167e26d81110a39) (w 0x151e2a78547081d 0x15842a7c559081d 0x13546138b628ab3 0x258e3a084669013)) (q (w 0x248628484871241 0x1a4a3a1c7430ae1 0x15ca4b5c60f14ae 0x11b45c14a3982ce) (w 0x183c1e2869294af 0x2d461e186909587 0x19640854b838ca2 0x1fac5af88689737))) (q (q (w 0x35a1b9c38106e6 0x1a4426483c700f2 0x2e8633d85ed04a6 0x1d4c5cc8acf0a39) (w 0x2f943a587450db2 0x19fc327874308c6 0x1f1c3f580511742 0x2dd403d80870a66)) (q (w 0x295c43481171262 0x66c247865d188e 0x105c55284af06e6 0x234443a8b9b10fa) (w 0x42c43b8ac31706 0x3dc183493190d6 0x24c2567c3a3074e 0x21fc340810b0cb6))))) (q (q (q (q (w 0x2e862ef86129263 0xdcc5cc8a7111a1 0x1a1430781170cfe 0x2e8432e85ff10d2) (w 0x1a943a0875f08f6 0x167c231808d0126 0x21bc20b8493092e 0x1b645cd887d107a)) (q (w 0x1d8c3a88a2d0eda 0x12bc2d1876714a2 0x21d21b9c5790216 0x2a9449883730cb6) (w 0x21ac0c388771736 0xdce085887f0d02 0x1fac2b08a570a9d 0x2a9420b84af17aa))) (q (q (w 0x21c443a8b9b10fa 0x196c295810b10f6 0x21dc0c383730216 0x101c2318742830f) (w 0x2f7420b858f0926 0x1a943a0437390ea 0x125c3af808d0126 0x15ca2a7c4170b3e)) (q (w 0x43428e84d51756 0x1d143f586d90ea6 0xdcc20b8ba50e96 0x196432e887d10d2) (w 0x1a04435848f10ea 0x21fc2c285ad094e 0x290a1b9c1870216 0x196c1b9459f810e)))) (q (q (q (w 0x15345ee43738216 0x21c40c383730ab6 0x2fd20c3c10b10f6 0xf44349437388c6) (w 0x10242c748d18c1e 0xa54348458f880e 0x2e6e08381a29263 0x103a5d0c609172d)) (q (w 0x15e46144ba5890e 0x2eee0ba83a69757 0x2c025e2c4af1789 0x195c0c34b018c12) (w 0x28b4182410b8216 0x12742278438830f 0x3066280897a97cf 0x307603d85f5103d))) (q (q (w 0x103a610c4690e85 0x309440f4c2388d6 0x145c26a857702aa 0x12845d3841100f6) (w 0xa3c13b481f893a 0x28c04e8a44984b 0x3146307868e984f 0x319e286850512f5)) (q (w 0x2fe24eac11713a9 0x10246104bf98a66 0x2814615840e98d3 0xfc01a81529857) (w 0x55460e4c6d935a 0x3ec34583a498df 0x9dc0bb857718e3 0x101c0338a450e86))))))))) (q (q (q (q (q (q (q (q (w 0x21c421c84a1174e 0x11bc30385ff051e 0x31ce3b486168873 0xf9c15b8c758b46) (w 0x1a425f4cbe90782 0x103c2ba864f073e 0x246463a4c77940a 0x21ac5f48c770982)) (q (w 0x182443f88710d02 0x12242538607051e 0x42c439846f0bfe 0x15d25f4c87b0f12) (w 0x2fa421c4c758b2e 0x196c32c810b10e6 0x10e643b887b0f12 0x12825f4cc4b081d))) (q (q (w 0x312e239860700ce 0x127260cc5091831 0x309c4ca4c77884e 0x135407c8a590a2e) (w 0x28144bd857517d2 0x31e6237887b10e2 0x31ba63dc7a10d29 0x11bc4bd857509d2)) (q (w 0x9dc56c8a4498df 0x181c1478c4b174e 0x2ed2625c46f0bfe 0x11bc4bd857501f2) (w 0x145c60e8994976b 0x15d426a815501f2 0x16824cac46f12f6 0xb34353495392a6)))) (q (q (q (w 0x129c5804c7d858e 0x17842378c4b0bfe 0x21ec2da810b10e6 0x220443b866510fa) (w 0xf041d14b018872 0x188e311833a9897 0x1c44086835b17f2 0x31fe3b187510eda)) (q (w 0x129403d81bd1739 0x11bc40f8c79084e 0x2204640ca9b173b 0x21b2641c66710d2) (w 0x42c43983df173a 0x2a6e0e98a9a973b 0x300e53d89591805 0x21f42ff8c7116e1))) (q (q (w 0x199c3c881750bea 0x31fc5c688691042 0x21ac43d8c030c3e 0x42c439846f0d02) (w 0x17d603d8765128e 0x21f43338c8110d1 0x1d944a3867512b2 0x1b643b187511102)) (q (w 0x208608588730eda 0x1cdc2f382c90d7d 0x10844348679173a 0x21e42e386671906) (w 0x1d944a3893f107a 0x31e426087c70876 0x1d8c3a8846f103e 0x42c439876d0db2))))) (q (q (q (q (w 0x220443f88210c8a 0x17845d085fe8593 0xb4164887d154a 0x208430f85170a32) (w 0x113425285f50fd6 0x207c4ca84a718f2 0x2c0452a88751102 0x21fc23788770872)) (q (w 0x1db436c810b10e6 0x29542d087630ea2 0xb2643b84391602 0x3072210c58d0d21) (w 0x127221cc15502ee 0x11cc25045f588a2 0x10a46138a450d7f 0x1cde61384c10946))) (q (q (w 0x207e27581770aed 0x103c410c46b1279 0x21ec4388737184e 0x21ae2028bb88e6f) (w 0x158a49ec9410ed9 0xeaa2b1c4050812 0x2a6c3f543038606 0x19e24a0c86906b6)) (q (w 0x12e43e3894112a6 0x17843308a550cc6 0x195c440865f10fa 0x186c41e8879062e) (w 0x198452a865f10fa 0x15ca18bc6571102 0xc5c16447c7873a 0x1cc43ce42c990ee)))) (q (q (q (w 0x20f629885a4862f 0x265243cc41114d5 0x1db43b186d90ea2 0x2ed425388770b4a) (w 0x42c43982c90af2 0x265627285729283 0x169251cc4eb1471 0x196452a4a459786)) (q (w 0x199443a88771282 0x2a6e2bc897a94d7 0x2c0608588730592 0x9dc25286d90871) (w 0x169455485230eda 0x129c2ba860710ea 0x2ed4237894112d6 0x21cc164857910ee))) (q (q (w 0x2c045358aa50216 0x30e43678c6e8873 0x1cdc32d843b15a2 0x1a446338b05081e) (w 0x2aa407c8277073e 0x295c4b585750c0e 0x21ec438897b08de 0x21f408588730af2)) (q (w 0x21dc2ce8a6b154a 0xb26164843909ee 0x1a5a21cc489081d 0x195c52a459d80fa) (w 0x1cde18d86728d9f 0x21d243ec6610591 0x18624a0c87d1282 0x12e44cb896b8ed2)))))) (q (q (q (q (q (w 0x21f4367894094ab 0x2ff2164c8770592 0x178430c46cf8c82 0x160e2c18c2090fb) (w 0x2d624a0c59317d1 0x16145da4a6b8c82 0x21c443d858f13ae 0x42e08588730592)) (q (w 0x13b2164c10716cd 0xadc1f3458f81f6 0x12e4639899690f7 0x2dc64b585a49603) (w 0x16c25cec5b10b95 0x13ec18a4ba18c3a 0x62c11f82810902 0x5d4441418b831a))) (q (q (w 0xc560df87ec8503 0xeaa240c3651131 0xecc1ee44fb84e2 0x2ee62d98606976b) (w 0x30f25e1c2750755 0xa825f4c53f06ca 0x57c3524bfd8dea 0x5d42bb4c0382ba)) (q (w 0x308619083aa983b 0x444214c27874e 0x1f2261cc893002a 0x5ac1d34c6f8962) (w 0x30e60058c3898e3 0xaca639c3c70d25 0x6745ba4c798142 0x320613883a698ff)))) (q (q (q (w 0x6ca641caa50c0d 0x1292642c16f0236 0x8d415a4c87815e 0x10415a4c8995e2) (w 0x2cb62848b2c9917 0x32362ba80f90ae1 0x15ca51ac1091469 0xe8a284c5090a02)) (q (w 0x5b44214c8f85fa 0x28bc24a4c9182e2 0x159420385669927 0xc5e18b8c2e8acb) (w 0x5ac1e38c410ae5 0x224c61c45678b1a 0x19643328a06985f 0x14cc56488989873))) (q (q (w 0x2a41594c418a7e 0xb042f08866992b 0x325e2ed823490cf 0x3266051809d1085) (w 0xe8a64dc2290559 0x31ba64ec3a701ee 0x26e643489b9014a 0x31be31785050ca9)) (q (w 0xc46188879d0c8d 0x12a4249847b0c25 0x24a43c5877f0e92 0x327e35e80c68f3b) (w 0x15ca650c0b90941 0xc941834ca3940a 0x329e3048616994b 0xa823bcc7790b99))))) (q (q (q (q (w 0xa8a654c25d13fe 0x5bc0d946ff8dfe 0xd4c5704cab825e 0x27a64f483de995b) (w 0x2e92657c0f303e1 0x11342bb85750a06 0x1e344a38672974b 0x32ce13c8a769963)) (q (w 0xad265ac26f18c5 0x2d1265bc1ef03da 0x27a265cc3f307ea 0xeec18349e986a6) (w 0x17fa65dc3a70756 0x1fa2612c607184a 0x204a65ec7f9025e 0x2e942504cbf8b1a))) (q (q (w 0x11bc3034ba5894a 0x86c1098a769983 0x330e16187ca8427 0x2cea662c6090c05) (w 0x2cee14f833f04ba 0x134a663c6ef0d3d 0xb045f74487890e 0x1bd637a829e97df)) (q (w 0x332638d89e10671 0x2a3a665c5df0c29 0xeb45474ccd8582 0x5bc07a81b2999f) (w 0x5942c6857499a3 0x335612e8cc499a7 0x15d266bc4a70c2d 0x2f465e884ed0a06)))) (q (q (q (w 0x4fe003800f027d 0x23f266cc50309d9 0x2fdc6514cdb8432 0x2fde58b84070b12) (w 0xc2266ec20f053d 0x1cc53b4cdf8642 0x1214303407180e2 0x12cc5e740738c02)) (q (w 0x22843e5882514ef 0x2b561608ad499c3 0x338e04480970f85 0x338c41680850fa5) (w 0x339620b849699c7 0x1e3a673c4b30c31 0x336c447478f895e 0x324e64985a499b7))) (q (q (w 0x45c28c4ce9895e 0x2cae2368b2a99d7 0x2284416815b1021 0x33be08b8b6699db) (w 0x22d2678c4af0929 0x25c4134cf38582 0x18942e54cf5916a 0x1d4449485170c4b)) (q (w 0xb644604cf7882e 0x2c3b84cf98fbe 0x2b3267dc9090022 0x2a67ec6090af2) (w 0x33ea67fc2d505a2 0x1ec2680c2d505a2 0x211a681c2d505a2 0x341645480110016))))))) (q (q (q (q (q (q (w 0x2c0f781ed0559 0x3002683c20d0022 0x300615882ad00ca 0xe9a682c0151a09) (w 0x32746004d0982e2 0x341e00a8d069a17 0x1d82685cd0b074d 0x5441a800b0022)) (q (w 0x143432a4835906a 0x3436349850d8d1e 0x2c00880151095 0x2c44254d0f917a) (w 0x344e27485289a23 0x345608d816d0365 0x345e05580b103fd 0x19d2688c0ab1a21))) (q (q (w 0x14c445b495392a6 0x5b40b8884a9a33 0x347607d85769a37 0xd0430082950745) (w 0x22da14ac26b0f22 0x19841a0c8bf082e 0xc9c1d14d1f8cbe 0x93c12482ac9a43)) (q (w 0x183c2868ac29a47 0x28bc2d2450d878a 0x349e1e28ace9a4b 0xa3c58acb150ca9) (w 0x24c43464d29934e 0x34ae13382b49263 0x99c696c60f0c01 0x99457783a69a5f)))) (q (q (q (w 0x348618f8d209a63 0x1252699c4b912a9 0x7043e54d35945a 0x29405580189a6f) (w 0x2c40d94d398162 0xdf40054d3b826a 0xec0d94d3d86ee 0x350618383a49a7f)) (q (w 0x350e65780bd0365 0x350269fc1351a7d 0x19243474d4194e2 0x351e20b888a9a8b) (w 0xe8a6a4c4171129 0x9c43034d4b8786 0x353e2b5863e9a9b 0x31e26a8c53f1601))) (q (q (w 0x2841554d53844e 0x355616b82ab844e 0x131626284c7081d 0x355e23a81690ae9) (w 0x8622480210089 0x9ec01086b503f1 0x134213dc0c70192 0x132a267c4cf080a)) (q (w 0x28c3b044cb8812 0x178430a44d1813a 0x31c26acc2c10d6b 0xf041f34c71878e) (w 0xf7458686169ab7 0x357e34088389abb 0x358632883c30d1d 0x15ca6b1c37d1ab5))))) (q (q (q (q (w 0x116c2e04d6582d6 0x359e4e282a288b7 0x1a4a3e2c5350f89 0x11bc2504d698af2) (w 0x35b61de83a69ad7 0x35be45785350fdd 0x35c63f686690ff1 0x35ce44c85350fd9)) (q (w 0x1dca6bac4570b81 0x1fea6bbc7e90a6a 0x24026bcc5310a6a 0x35ee6bc88050a66) (w 0x35f6476853f0ff1 0x13326bfc53f0fc9 0x7b26c0c4070812 0x23da6c1c16f02e6))) (q (q (w 0x237a6c2cd7b1afa 0x26da6c3c7f70a66 0x14cc47f4d898cd2 0xf2c1f34d8b9006) (w 0x19c1564d8d85a2 0x364625385ac9b1f 0x19743348d191185 0x20ec298882e9a33)) (q (w 0xaca6c9c65d0cd2 0x197c41c4d8f9b1e 0x94c12682b29b2b 0x5c40b68d889b2f) (w 0x1b640d34d998e02 0x367620b8b749b37 0xe941d3826f195d 0x36861388b789b3f)))) (q (q (q (w 0x222a6d1c4af1115 0x2e9c6504da5812e 0x27061d989c09943 0x210a596c54b1659) (w 0x1e226d3c11b0242 0x16fc3c847898b7e 0x16d62df85b48f23 0x30e264bc041192d)) (q (w 0x35e46be4c398cce 0x8611e80209af3 0x369a11ec0a709a1 0x543d844d18246) (w 0xc4631083108f63 0x143214ac2090529 0x14cc5ea450d840e 0x2fde2068bf697ab))) (q (q (w 0x302109c1e50425 0x50205fc0bf000e 0x1ec2060c13d0012 0x3c65a413d841a) (w 0x7040e980c08283 0x176431c8aa48183 0x313e3188c4e8f63 0x5ea65ac8a91a09)) (q (w 0x3232682c0070012 0x1ec5504d7d8b0a 0x369e2378ba49543 0xf9a6d4c38707cd) (w 0x198c66f4dab86ce 0x337e0048037068e 0x36b620b84af092d 0x12cc41881d90f85)))))) (q (q (q (q (q (w 0x13342d64daf895e 0x36c620384090a06 0x32da2f4c7830bd1 0x22e23c1c12d0266) (w 0x12cc4704db38386 0x2bc3b04db58fae 0x2d45494db7816a 0x243c2f089129527)) (q (w 0x36ee00a8cb69b73 0x2c00880150ee5 0x11cc34c4dbd921a 0x29446534dbf800e) (w 0x37062388ba4994f 0x1e26e1c56d0bfd 0x1614566448d891a 0x371e2c286929b8b))) (q (q (w 0x7ca4c1c9830191 0x16fc0058011002a 0x372e12e83a29b93 0x7b26e6c2f90279) (w 0x12cc4744dcf802a 0x1b7438b4dd18fbe 0x374e2ef867e8e2f 0x2af605a8abd0949)) (q (w 0x19fc2d684570be5 0x375e6b9888c9bab 0x17d62f984570be9 0x2f9e5f383f30939) (w 0xe926ecc5e10ce5 0x342a68ec1771a3a 0x55c3524ddb84e2 0x5ac2ba4ddd82b2)))) (q (q (q (w 0x378605082b49bbf 0x378e16d82dd1b99 0x14326f2cc7d0e65 0x379e1de826b131e) (w 0x255a6f4cc371061 0x2ac44c34deb8972 0x37be16187c29bdb 0x326a6f8c5e10b99)) (q (w 0x5dc6004df385aa 0x37de20b882c9beb 0x24da071c41701c5 0x24de1ad8535021a) (w 0xe926fcc2f10675 0x4d465e4dfb8786 0x543f44cbd8a26 0x1ffc00587ff0022))) (q (q (w 0x37fe1328c9c9bfb 0x380600a800b03dd 0x54008800b10a5 0x89c1564e0391ca) (w 0x239c10c888a9c0b 0x38263408cb49c0f 0x23a2705c3c10d1d 0x1a044874e0d8112)) (q (w 0x1a0444b4e0f9156 0x1fe2709c8831c23 0x2cfa70ac117020e 0x2c42d4b3f8432) (w 0x228a70bc011002a 0x38663f788250212 0x38543f681091119 0x387600880189c37))))) (q (q (q (q (w 0xa8270bc8fb1c2d 0x2c3b74a17942e 0x387e4828011002a 0x200a67dc01519f5) (w 0x8644d74e2183ae 0xa844e284949c47 0x226410c8910938b 0x228c08b88829c4b)) (q (w 0x2572713c6610cc6 0x12624aec64b012e 0x38ae20b8e29812e 0x32ca716c1170679) (w 0x38be151829f00ba 0x1732718c15b1735 0x38ce339861d8c3a 0x219a71acac119cd))) (q (q (w 0x9ac6964e3786ca 0x1df63be85cc9a5b 0xf6a71cc2c107b9 0xbbc19f4e3b86a6) (w 0x25c4704e3d81be 0x390604b89ae9c7f 0x23fa721c097034d 0x2145214e458d02)) (q (w 0x10844094e47857e 0xb7e12782de9c93 0x392e1bc83811c05 0x2b7e1a98adf17dd) (w 0x2e2e4468e1b1715 0x20ba726c0850349 0x25241ec4e4f810a 0x9c463849498cf2)))) (q (q (q (w 0x394e5e085a29ca3 0x395616181c10fa9 0x98a72bc1d50ff1 0xb5c42b4e5980ba) (w 0x11d43034e5b85a6 0xa7c72c82a29cbb 0x2e5629d8b949cb3 0x397e1ac834f0d4d)) (q (w 0x35aa730c16b1819 0x32344db4e6380f6 0x399e50189909ccb 0x1f54734c0a91ad5) (w 0x129c25784b911be 0x39b637382209cd7 0xac2305c4830c15 0x1a0447a4e6f84e6))) (q (q (w 0x292604d8a489ce3 0xac2739c231136d 0x11bc6464e75815e 0x1f540e0882e9cef) (w 0x33c273dc0891cf3 0x8b41594e7d88c6 0x11bc5d34e7f816a 0x3a0e38883389d03)) (q (w 0x15da742c0b1136d 0x3a1e275863f0bfa 0x2e92744c1cb11d9 0x11ac3014e8b82aa) (w 0x3a36236860288d7 0x339a747c5af1555 0x83c19f4e91859e 0x3a560eb88ec9d27)))))))) (q (q (q (q (q (q (q (w 0x1f5274bc1d11025 0x2b1615b82d9158a 0x192a74bc15b1d2d 0x21aa74cc92b0ec6) (w 0x10242c144bb8976 0x23b46c28dea8b07 0x3a7632b8a029d37 0x22343fc8e1b1959)) (q (w 0x3a7e0898696995b 0x3a861e783d110ad 0x3a8e45b8e9d07b5 0x13dc29d84830afd) (w 0x23dc2d189970c2e 0x195c52889bd0972 0xeb41ee87210e46 0xadc0be88ef1192))) (q (q (w 0x168c3048d689d4b 0x1c8c52889bd0c2e 0x3a741ef4d698e42 0x15fa753c4b91ad2) (w 0x168c241844709ee 0x12e44cb86170c32 0x1c8c52889bd059e 0x23241d68ea30e42)) (q (w 0x3aa645b817d11de 0x1f5475482cf1d4d 0x22dc0e581c711da 0x184c2f08a6c9d4f) (w 0xf6c3908a511cd6 0x22dc30d88f71406 0x3aae30d8a6c9d53 0x1ea45288e6b0c25)))) (q (q (q (w 0x182475585e10ce6 0x12d46f247a991da 0x3aae32f88f29bcb 0x195c7544ead8bc2) (w 0xecc3468ea98c12 0x3abe45b88a31026 0x28a47358e5311e5 0x1c843918a51137a)) (q (w 0xf6c146853b0a6e 0x23dc50183d313ca 0x1904324864d0d0e 0x204c1d988ef1192) (w 0x28a647688b71146 0x632729ce6b1381 0x1b3434b81a500ae 0x1db408781130db2))) (q (q (w 0x1a7c73585a30f3e 0x232472982cd058e 0x56c1d9885511de 0x237a02bc88d0616) (w 0x1ec05481a51d32 0x15e402b83d315de 0x23b40f08a291d5e 0x20bc45b881302b6)) (q (w 0x150202bcea71146 0x186427c847f0886 0x280c33989490c2a 0x23cc32b8a8b0bc2) (w 0x1c844a38a510cbe 0x1f5416783dd0e3e 0x232402b859b03aa 0xecc0a2861b11de))))) (q (q (q (q (w 0x228c45b8ea71026 0x23dc50187a880af 0x1a4434986410c92 0x23b4754868e8a83) (w 0x1ea645b88130766 0x26f44a4ce6b0b45 0x192450183db0e46 0x15042bc88ed0f52)) (q (w 0x150645b88130766 0x280c3398afd0c29 0x23cc32b8a8b0bc2 0x1c844a38a510cbe) (w 0x1f541678ea30e3e 0x186c02b854103aa 0x3a9c40988b70766 0x3a943ea40579146))) (q (q (w 0x15064768ea105ae 0x19043248a7b11ed 0x18522a0c5410d22 0x1ea62f086731576) (w 0x28a649583950345 0x386c1ed871b195a 0x22343fc8353105e 0x1b4c1c689f895fb)) (q (w 0x2bf41c889f98346 0x20bc70d888d06a6 0x228c45b80570ff2 0x24ac38d8e3a80af) (w 0x275c2d64afd9736 0x394e73888a2995b 0x15e45180571ce1 0x39c2572c32115c9)))) (q (q (q (w 0x6d402b4e998cae 0x6e42a088ec9d43 0xd4c1ed871f128e 0x361455c45418ff2) (w 0x23d432b8a6d1516 0xf6c38f89470372 0xbc475087f906a6 0x15c45b888d1146)) (q (w 0x3a842a0805685e3 0x228c73888b7111a 0x28e474282b28a83 0x223419c820f16d2) (w 0x1c6c4f085411ce2 0x3a843fc835307b6 0x22dc44688a305e2 0x39ac4ab42f180ae))) (q (q (w 0x23dc0dc88ed1b0a 0x39c434886410c92 0x223475087f906a6 0x22dc17883ad00ae) (w 0x12e430b42f19146 0x18642f08a8a8a83 0xb3c1ee872114a2 0x197c47983b30972)) (q (w 0x228c17888130c36 0x1f540df88ed116e 0x228c73880570376 0x39ac4aa8a8a9473) (w 0x23da742c61b11da 0xb3c3d48ea18cae 0x23cc74281c30faa 0x1c7c4a380570cbe)))))) (q (q (q (q (q (w 0xd4c1ed872114a2 0xecc4468a390ff2 0x22dc45182f11026 0x1a42178c8a31ce2) (w 0x12e458747a98c92 0x1fe439189bd0b46 0x23dc5018be907b6 0x1a045434a39916e)) (q (w 0x3a162c682f0961f 0x15e402b8a3911d9 0x3a1440983b305e2 0xbc42c288b71146) (w 0x39c202bc8a3161e 0x215c1e486910c9a 0x1282178c2d105aa 0x11bc243c923090e))) (q (q (w 0x2fb403d88df1473 0x1634409815b034a 0x15e42d1876d0db2 0x1f5447684b905e2) (w 0x75c5c542f185b2 0xf24348864d11ea 0xd6c0eb87f89d0b 0x204c0ad8e849d47)) (q (w 0x20bc1788ea303a2 0x23dc16882d510ae 0x20bc1788585111a 0x6f453f8e9a85e3) (w 0xf2447b86910c82 0x1a045374e858faa 0x1d9c5288ac514df 0x12e474285790b46)))) (q (q (q (w 0xb4416a885711da 0x71447b82d90faa 0x15c44688a305e2 0x2b16194869085e3) (w 0xd243ea8ae71d35 0xf340e483e7039a 0xf9a573c05711ee 0x1f52562c3c9158a)) (q (w 0x14ec0e98a0f0b3a 0x386c089857d0af6 0x6942d185a5021e 0x1e4c36c89bd0346) (w 0x215447788c90f2a 0x1f522cec8ed111a 0x118c46f81d314a6 0x29142b8897b1b0a))) (q (q (w 0x1824346864118de 0x39ac2f0859d0c26 0x56c562868114da 0x2b9c40988f711da) (w 0x2b16451805705e2 0x29b2573c60f10ad 0x1fe46998e858d02 0x7040de8a7f0faa)) (q (w 0x3a6e44688ed11ee 0x228a4aac4af12a9 0x15c562882f1d36 0x1a342538bfa958b) (w 0x2fee29586410b5a 0x23cc2f086790ce6 0x1b5432f894714a2 0x2e2c5cd88f50da6))))) (q (q (q (q (w 0xf3440988a302b6 0x2b140eb87f906b6 0x20bc44688f700ae 0x23cc3208dd89d37) (w 0x1b4c32f89470d22 0x3a8c5c58b9b11ea 0x75c3fc888d11ee 0x3a6c0e8881302b6)) (q (w 0x228c4178ac500ae 0x2b1602b8ac5038a 0x6940c680c50fa9 0x386c36c86cd03a6) (w 0x168c3cf86190eda 0x29b473585e10b3a 0x23dc476815b0d02 0x228c1d683cd1026))) (q (q (w 0x31602b8ac50af2 0x1db436c8e31197d 0x22343fc8d850b42 0x19ca2cec8ed0af2) (w 0x251c3208b151d5a 0x12e42d187650d1e 0xdec0e987d515ce 0xf9c1a4859d06ea)) (q (w 0xbc402b88a3018a 0x23dc4768ac50af2 0x19e42f08a6e818b 0x36142d08765128e) (w 0x31441781bd14fe 0x15c44688a311da 0x1614562857911ee 0x15e4518b0f158a)))) (q (q (q (w 0x30940b98ab11749 0x7643ea40c588de 0x43c74f42f1810a 0x29be2d885cc8b3b) (w 0x98410b821114e9 0xb0414f4ac584be 0x86438d895115cf 0x27841c9899c961f)) (q (w 0x280c1ed871b161e 0x223410c88b711ee 0x228c02b88751d32 0x2c3c74288a2961f) (w 0x356459e899c961f 0x1a4c3048a6d0432 0x23dc340838d0b1a 0xeb402b8875111a))) (q (q (w 0x228c58783b31026 0x192447a4b3d916e 0xecc59e86811c92 0x228c45b8b0f075a) (w 0x2cf60de882e961f 0x40c0ce81b3105d 0x39e25c5c07b02aa 0x29d265fc08b00fe)) (q (w 0x9415d8cbf057a 0x23bc46482a5053e 0x218a724c21910aa 0x17342e785b1005a) (w 0x1dac3cd864690c7 0x19cc33c85b10a6e 0x251c3bd876b8b9a 0x864724833c8f37))))))) (q (q (q (q (q (q (w 0x25dc3d1876a9c93 0x1be4724870d13c2 0xbac10c88f70f36 0x392653f882e8f37) (w 0x32fc15d8a750122 0x23bc46482a5053e 0x39ae47b835910aa 0x6a446f80c5105d)) (q (w 0x232c47880290836 0x32fc0d48e48818b 0x16c43ba80c50d46 0x1ab42e685cf0b5e) (w 0x39ac37c86fd0ef6 0xbbc10c88551192 0xe4c3cd8335072a 0x23b458786810bc2))) (q (q (w 0x23dc451805710ea 0x300c73d479b911a 0xe641528029083e 0x2cf2014c8551192) (w 0x2324431841f821e 0x21d4446821910aa 0x3a43514b3d80ae 0x9841cb8b3d018a)) (q (w 0x1ce43a684dd0052 0x14dc18e87750eee 0x16bc2d8853b1b0a 0x173c33986790ed6) (w 0x1ab438987a30b9a 0x1c244f086fb12ee 0x232419c870d0e1e 0x223410c88ed10aa)))) (q (q (q (w 0x1a042f0805710ea 0x1e6c58788f71146 0xcfc5c583988053 0x17343c087110d5e) (w 0xaec72f87770b62 0x215447782a5053e 0x1b0408c40c58432 0x16c4431877502be)) (q (w 0x17342e78e3d005a 0x1aa43bd8399067e 0x31437b86f90e26 0xd6c10c88551192) (w 0xcfc2ce8e48805b 0x16c42e687810e22 0x97c72f869f0eee 0xd3c1ac802d04c2))) (q (q (w 0x8642f0879b0052 0x223442a88ef1192 0x1a0447b805710ea 0x228c3408a6d1146) (w 0x24404586a28053 0x228c74c8028805b 0x9fc12f829e8053 0x186c2f08a6e818b)) (q (w 0xa1c53080c481d3 0x1cdc3b540c584fe 0x1c344f089770f46 0x9435141198672) (w 0xa9419f8cbf083e 0x3a43c089ff0e22 0x397c3fc81f90eee 0x4641ad834f06b2))))) (q (q (q (q (w 0x232410c85e1018a 0x23d4446885511de 0x23b402b887514da 0xa41c7838d161e) (w 0x23d475088a30d02 0x20ba014c8a30d02 0x71441740c59c36 0x714178882e81d3)) (q (w 0x1f540428a308233 0x97e0eb81d90ff2 0xa82130c59d0d3d 0xb0c718827f9326) (w 0x1f543fc8813010a 0xe4c0ec81d703a2 0x2c3c02b8875111a 0x223412f88a30052))) (q (q (w 0x3a5c47b805710ea 0x3a44518029161e 0x23d432b8029161e 0x2e92014c8a30d02) (w 0x15e3038ab100d6 0x3a636f875b0a85 0x97e14582930c05 0xbc619483270d1d)) (q (w 0x228c18ec6811519 0x13760148333083f 0x1252360c11d136d 0x13e432346df8112) (w 0x15ca27cc6730cf2 0x1e9435a46f78322 0x1a412f47098bc2 0xafc04482a084bf)))) (q (q (q (w 0x1c4e1aa83da8e1b 0xbda39bc3551015 0x267c44247398f76 0x1dae15f8ab48eb7) (w 0x38b23cdc07b1361 0x6943b047a593ee 0x1a7436481608f77 0x1b264c982a482c3)) (q (w 0x129c06b4863834e 0x2144d74993856e 0x28c649681a493ef 0x29861f583ef0a39) (w 0x42a537c2710215 0x83c14d8ab58566 0x1ce214dc2b700f6 0x267a072c1e901ca))) (q (q (w 0x3004085473984fe 0x2cf616583de961f 0x2e245b14b8b86a2 0x1c5c1dc4c03822e) (w 0x1c5e04287388773 0x26c239cc0af15e1 0x14ac0a94cbf810a 0x392602881529c7b)) (q (w 0x39ae046809302c1 0x2dd273cc2711bc1 0x12ae209852f0956 0x3a4a73dc0b50569) (w 0xafc65f4e858d52 0xab41748e92997f 0x3a143694e938756 0x12e425787d29d0b)))))) (q (q (q (q (q (w 0x2fae1388bea9d2f 0xcea4b9c53112e5 0x43457047078e0e 0xb4c1584e9986a6) (w 0x36944114e9b84ca 0x2a5c24087ec9b4b 0x2a5c59287f08903 0x386c08687e4964b)) (q (w 0x4247214e9f8a26 0xb5c11282b29d43 0x8340088e009d47 0x11ae306846a9c03) (w 0x144752c38102a5 0x17fc1fa8c229d4f 0x33ee4848cfa9847 0x3aa615f8089151d))) (q (q (w 0x3ab63f083550f91 0x20fa757c85f0da9 0x2243e6483f8582 0x1da43254eb1916a) (w 0x1da45c74eb3907e 0xb0467a4eb58c96 0x3ac28881009d6f 0x12bc4b5864a9d73)) (q (w 0x192c4df89909d77 0x192c2418466937f 0x1cca75ec83f19e2 0x339275fc57d0af6) (w 0x30f26b3c2191ace 0x1e9a61ec53106aa 0x16e43384ec181ce 0x90434f45bd8b7a)))) (q (q (q (w 0x279c71642418d2e 0x37ea762c3df1d87 0x214a763c0111b9a 0x3872764c17902ee) (w 0x23a270ec00b002a 0x197c4734ecb8d02 0x29ce539833e9d9b 0x38e516875101c5)) (q (w 0x3b3e1aa85310cf1 0x206a768c4170ba1 0xd5447547378e6e 0xd546de4ed39116) (w 0xf3c65a4ed5985e 0x18346114cb587a2 0x135c3944c23881e 0x3b5e340889a89af))) (q (q (w 0x20da76cc28b1c01 0x20e276dc82d19ca 0x56c0d24edd837a 0x22ac6ec88ae9dbf) (w 0x69476d882e9dc3 0x1db43b186d9145a 0x80c10382e09db7 0x228404b88249dc7)) (q (w 0x3b9e2318a529dcb 0x3ba612e86091621 0x7ea50bca170b49 0x2952775c3f508ea) (w 0x1f0c417883b0a62 0x12bc4b44eed9bde 0x17847664eef9d42 0x23a45ab857b062e))))) (q (q (q (q (w 0x12d434089470ec6 0x25e4369892b096e 0x20444758ced16fe 0x3bbc45088e3118a) (w 0x56c5bd4ecd8212 0x1fdc3f78097095e 0x1692766cecd0fc6 0x3bc604b84af1db6)) (q (w 0x3bce3fb853f11d5 0x22ba77acd5f1049 0x178452a4ef78a7e 0x3bee7008c4a9df3) (w 0x22fa70ec7db1c39 0x3bdc3f74efd8bc2 0x3bfe34088029def 0x39344174f018fde))) (q (q (w 0x34cc4734f038faa 0x3c163fb88eb0fa6 0x3c1e6718e9712bd 0x3c262998eef11d1) (w 0x2daa777c5331ddd 0x1eb43d186d90ea2 0x42434886411672 0x3c1c0e68ecc96d7)) (q (w 0x19740848533028a 0x3c1e5588dbe9d9b 0x199c3c8846f184a 0x3b3676685130532) (w 0x2eb4369861f12c9 0x37341d2815516ca 0xf04509850d11d6 0x199c77788e70cba)))) (q (q (q (w 0x3b343318f090a66 0x3bbe06a8d6a92cb 0x38046d582e1019e 0x19743c8850d0c0e) (w 0x3c261e08a1308de 0x3b34331829912ca 0xe945fb858e92cb 0x163e0b5858d1aca)) (q (w 0x198c6ad82dd03ba 0x25941b58ecd0782 0x25960a2859b0a26 0x273a5ccc6d91731) (w 0x12c43ef49cf894e 0x25c6744ecd91d2 0x19a432e88f69e17 0x257e257895e9e1b))) (q (q (w 0x12c469a4f0f812e 0x9d43034d358ec6 0x3c4e29f8f0c9e23 0x44106800b1b9d) (w 0x2c541e58c509b9f 0x33ea1e5c3cb0c1e 0x19a47294b159c12 0x3c56340891298a3)) (q (w 0x3146331896518a1 0x107e1998669083d 0x178478583730f1d 0x19a478688f311be) (w 0x25947898667154a 0xb747844f178cc6 0x356c15b8a550faa 0xdac42b4f198532)))))))))) (q (q (q (q (q (w 0x17842868f1906ce 0x19a432e8f0d11e6 0x198c78b8f130cce 0x357a4b2c96518a2) (w 0x2594628c8250cc6 0x169467b87629abf 0x3c244168cf7895e 0x1f0c16e8669105e)) (q (w 0x197441d85e114aa 0x198c41c8d5b056e 0x199c41b82991abe 0x364e4b28d9312ca) (w 0xdbc1b58de71069 0x25946af8d9306ce 0x357e14982e092cb 0x186255bc5e1156d))) (q (q (w 0x198c77f4d938f16 0x3bfe4b281c90fde 0x11bc3348dbf1849 0xb0c52a4f0d8cce) (w 0x23a404b8dac9e27 0x3b946d64f17921e 0x3c5c34088ab1142 0x3c5678a88ae9e2f)) (q (w 0x3bc278cc6630cba 0x23d4474815b0a62 0x3c5a778c6811032 0x228c25785311a4a) (w 0x3092778cef11142 0x3bc4786846f1562 0x3c6477f82990cd2 0x31443318667154a)))) (q (q (q (w 0x3bfe0f786069de3 0x34324d1c9a30541 0x198c7718d5f0cba 0x3bc41e08d5b0532) (w 0x3c5e2a087e09e1b 0x5542378ce30349 0x97478ccbff0c0e 0x1e544ff86d90542)) (q (w 0xadc3f08f17010a 0x3a5c42f4f179ab6 0x181c78c846f0daa 0x185a42fcd5b056e) (w 0x2c4278cc9510f16 0x1f52588ce9719c6 0xa842d280850a62 0x1e543c989ff137a))) (q (q (w 0x129c6504f1b8c2e 0x17ec13a8b111e36 0x182478b885f04ba 0x2a94334865d1a1a) (w 0x3c3410186630cce 0xf046ad82b70532 0x3c243fb485f9de2 0x9740aa89a3012e)) (q (w 0x378c3318c4b074a 0xadc42f81d305ba 0x284c4b282991ab6 0x37f242fcef10782) (w 0xdb41b7836b1bce 0x3bc44b2885f06ce 0x17843348eec90bf 0x199c41b865d1076))))) (w 0x259442f87e503a6 0x10bf 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(16,1188999232510689289),(20,117660227911766),(22,122406174417886809864421391),(43,8412733224940352323723),(56,16616688715103144019930474951534026758),(57,15168282794),(95,927837191354318991),(96,963876435344416913),(98,7896026205551489368087),(113,68623707732133345900019043124610875426),(114,282270278373146871828672757766),(116,2434136767347830231678982132613144),(133,1425454),(140,8301998709598199341071),(158,1026919683100868776),(159,963870386017198219),(160,8929066404873044705419),(176,163425615864559321056148537350),(195,8376882779706391007930357639594050),(197,25942769225122153660684405521167855167062856146970),(203,121508719665298),(207,14508844000472308809646094),(246,873790146729820294),(247,873792345753075846),(248,873796743799586950),(249,124804368777350),(252,14905419600110310195234),(253,873791246241448070),(254,873793445264703622),(255,873797843311214726),(262,107214464712872),(265,2089335797133173826439968242941962),(271,10846928735012546469894),(272,10847144907794660253702),(273,10847144912192706764806),(281,1035927981531660455),(282,1035927981128999046),(283,1035927981531652230),(286,932325396946477086),(288,16616688727486171559200521059907477510),(303,97318390063243),(304,16616688722534411402086030355577626634),(305,1342104577746755594),(315,837765199746654346),(317,24846642993039092099235815724867576662424989868046),(319,1292559484488859662),(320,819742553758187574),(324,18112759891526742782501742838389424141),(330,102816753836205),(333,3288653839),(341,6494042137350382952583),(356,2066283061724846432270),(367,864792845160399020),(369,105564995960976),(370,6789194545579405934697),(376,15839207605),(378,282280554095039643588122443794),(379,11289920815357093109778),(385,1094477525197996179),(386,6774572421017909044438524787998786),(387,1089971177462849682),(388,1089973376486105234),(392,222109201236019),(394,1013409982387240984),(395,62476170255734852596722090179832643650),(398,5771845686),(406,1117025764334338260),(416,8486466149785069477952),(441,15167496267),(449,1116998273120780440),(451,1116994424628682904),(461,851278747542053002),(476,247606446115881701997610811420),(479,869297544366366874),(485,1117025761448329389),(510,14794739153262386675778),(527,12483747926),(528,16376103069),(529,12027736550504451858438),(535,1040449725315760270),(538,963883583378350214),(539,1035941177416278150),(540,8744783628215627874498),(557,136355079987368),(563,181424519471114),(565,13893214378),(576,1116992773347090489),(579,8265136754352538648718),(582,1067447680156934282),(597,436896997912944662),(605,8486515701484189491394),(606,8412670175645416308881),(610,8412728724089973784721),(613,8265100726655300206736),(615,123159329751184),(616,716156463526002742),(619,156546505898354161178027518096747805097990),(622,14362820694),(623,1522279351851835410),(630,1089988771796639890),(636,113652751966364216383176756),(637,102816284008602),(644,14564368538),(646,136355683721389),(672,1657384043010195473),(675,9187505488733838868674),(676,8412692696941886718105),(679,465561775549399984620713495498123246845983),(684,9187505488733100589209),(685,9187505493132019597506),(689,1117015867454570701),(690,1117015867454570648),(691,16308986013),(703,30226576963107594317611036),(704,123709354033359),(705,1089994819244777677),(711,1089988770185830557),(712,1013428677710037149),(713,1026944424931295426),(715,1026942224498704541),(716,2744641),(718,117570471175457090184601610),(719,23878683266346477934526481),(723,36573806509521463998349329),(728,23757471843),(730,1859799),(734,206716307021912),(736,136355079848104),(756,2434149150677748454006948261855266),(759,136355080093896),(760,136355080093864),(761,128108541313192),(762,1049465170907709608),(773,32946918352194336587268140),(782,13208395741161340067878),(785,93696068076206599713513494),(786,13208386727914704101446),(803,1675403390463148084),(805,193520556802127),(810,1117027414004367540),(833,26106282042),(843,14351864145614343323654),(844,8486466158039661658246),(845,14499438098204019736582),(846,14647012050793696149510),(847,14315123789751604543522),(848,2312442300355490579888528234397714),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,3449143),(853,3023169),(854,3514655),(855,3547451),(856,1860017436120989718),(858,1657391190574424112),(859,3350793),(860,3481873),(861,3514641),(862,3547409),(863,114363101986955),(864,64684283546847403920375894),(865,3449113),(866,3514649),(867,3547417),(868,1292558934397468686),(869,3416349),(870,3547421),(871,1657445617003987024),(875,9150593972441799458873),(876,3547423),(877,14647165183078376472610),(878,14794739135668052885538),(879,12322785372643845857297),(880,26576044090),(881,26844479546),(882,3579064711052628901902),(883,3186983),(886,1441272834889883704),(887,3186987),(890,1445681871819456550),(891,120960373465245),(893,3481903),(895,3837283081693209870350),(896,968374535870169230),(899,1589801458478759958),(900,931042135182645055383241498685),(901,16624574910307145563291670),(902,11142189240628413808657),(904,3547447),(905,1441218405574606903),(906,13872496542762075086873),(907,26296165934664916056399889),(908,80273610948675),(914,468418346074177584),(915,3187043),(916,2028448957264014187361744988487686),(917,27381350458),(918,14647165200672710262850),(919,3187015),(920,14942313105852063088706),(921,15052993570294320398402),(922,3252579),(923,9150404801458388541468),(924,932341341543014539),(925,3187019),(927,3318091),(929,1089992070465749194),(931,2951834876848101343246),(932,3514703),(934,3318099),(936,3383639),(937,3449175),(939,3514711),(941,86445280471873255691771918),(943,12323911273100780077126),(944,711649014735487006),(948,3023201),(949,11806461178466844139537),(951,1035908187906162790),(952,1089951383434608754),(953,1116972981198831736),(956,1661885444017373222),(957,3449191),(958,1400676665629884454),(961,58639654547857848767987850),(964,2040035),(967,486445940870938703),(968,1859767),(971,3383667),(973,5276061572045281157142),(974,1616849446132883526),(975,3579082725447916797974),(976,136355885244595),(978,10588822942266880737311),(979,4316799350066922192914),(980,136905506914492),(983,15838961803),(984,15235178663),(985,1067474620272427162),(986,1441187618846343197),(987,176478864670768),(988,486432744583692336),(989,86444025931174699101011982),(990,1035929631336022183),(994,4464634531228745654297),(995,990907379427532979),(1000,2914918868503522131982),(1012,684627416971264024),(1028,10552528449914211328031),(1039,133604220297363),(1040,113813211979918),(1050,810742502202261534),(1054,1585333595798167632),(1055,13577290080341602082863),(1057,819735405792378934),(1059,837749804301860922),(1061,864771402066083904),(1062,846779546229530781),(1063,176478126538832),(1065,927821796849270862),(1067,963869287847886934),(1069,1008886590141939808),(1071,869295344000442415),(1073,1734183115005848895502),(1075,4464575984982204809263),(1077,8486466158589753532610),(1084,113808983597127),(1085,106115490054193),(1086,1657391190238691376),(1128,14765367453),(1162,1008901983707070513),(1163,200118431744044),(1164,105564794388529),(1165,1504255607157899334),(1166,196819561537603),(1167,196819561537571),(1168,1026942225639678146),(1169,113813011112078),(1170,111228259737975696661471312),(1171,11142049619144025038865),(1172,3383655),(1173,3383583),(1174,2629919),(1175,176473696845846),(1176,16376365229),(1177,1117019166458323040),(1178,9150621011629736509529),(1179,4464580488031405129753),(1180,6420237140058287759494),(1181,846779546229465235),(1182,194068164837424),(1183,3547457),(1184,74962330067183108582080706),(1185,2941215),(1186,157784281120816),(1187,3449209),(1188,12987471694425559367766),(1189,1445722008624889912),(1190,3088753),(1191,3579082729848245289008),(1192,3383599),(1193,4464634536726975152184),(1194,4464575989930946658329),(1195,4464634536726706651192),(1196,1693419988130259032),(1197,2892063),(1198,3579082724899234766870),(1199,3579064710499651469326),(1200,864790646137094288),(1201,224305472954378),(1203,3984965150913935835206),(1204,157786428866640),(1205,194070782279728),(1206,1035907085978312785),(1207,711647912471961630),(1208,120956950569102),(1209,1292599620019126359),(1210,4464634531777360625712),(1211,3481959),(1212,3579064711049407315990),(1213,14765670607),(1214,1933507),(1215,133605428486346),(1216,3023183),(1217,13614057440757258764296),(1218,32946918275615548856664098),(1219,102816082608270),(1220,11142297321521979711530),(1221,1103515515208040650),(1222,3023151),(1223,1094478076094898346),(1224,175926222979119),(1225,5350195369497797992497),(1226,120960574505107),(1227,193520556769297),(1228,15200662105623265550384),(1229,8965991420966902775942),(1230,11437526296992653131814),(1231,1288077325875011598),(1232,4464598511777978187824),(1233,1771099123350428139534),(1234,1288059732078305294),(1235,16375980203),(1236,121508920557632),(1237,1445681871819423758),(1238,1035945575462789254),(1239,1771099121151404851214),(1240,2398346971950243561486),(1241,869297544836251801),(1242,103914385440826),(1243,963850593868234838),(1244,55011991501149145550733358),(1245,55011991514685236757053486),(1246,3514721),(1247,3579082724900442931247),(1248,29319845686888028321480733),(1249,3481935),(1250,24181431311148993462222862),(1251,157786428899408),(1252,62569069276470813786333327),(1253,86322065752122),(1254,8412728729037776216258),(1255,1040449725315760209),(1256,13893214362),(1257,8264857495984155508782),(1258,11437814539463432650783),(1259,8412728724089973891266),(1260,8301989711202151415872),(1261,878304192523108507),(1262,193520556802065),(1263,1802435),(1264,3383607),(1265,36574286156372784414244886),(1266,4464634531777360658488),(1267,2629943),(1268,2398324453952576495638),(1269,1292563332980850710),(1270,1292563883072208918),(1271,1876188),(1272,2810143),(1273,3247018808625449877526),(1274,3088727),(1275,1771099121151404851217),(1276,18438295717155610424459286),(1277,827042477460455760500823244872),(1278,7896026205551691227270),(1279,3547439),(1280,2810191),(1281,9150548936445525671993),(1282,125359158264002),(1283,9150593984536427307062),(1284,3579064714901121007638),(1285,64684652643872754857623598),(1286,255042247670909128711262617617),(1287,14315123807345938333762),(1288,869297544769192109),(1289,1876156),(1290,106115422896282),(1291,29319698112926091990876174),(1292,102815008735374),(1293,7084265876919165763648),(1294,102816149790886),(1295,842269348257251467),(1296,129755929600175),(1297,3579082725451138383886),(1298,932341340804694166),(1299,1013416029231235096),(1300,1860019085119840278),(1301,2398346971951317434382),(1302,3383631),(1303,2892111),(1304,176473696845838),(1305,2744607),(1306,3247018808625449869326),(1307,2941271),(1308,1008927826458574990),(1309,1040432130981970062),(1310,8486340029205837258813),(1311,8929061886975671803965),(1312,1612355193964904486),(1313,2398328957551734079502),(1314,4464634540575601393744),(1315,116560246309013),(1316,842269899086766219),(1317,869295345141883022),(1318,8486340030308973068315),(1319,869297544702107818),(1320,3481969),(1321,355825054573084689),(1322,468427693466451985),(1323,1851597),(1324,123159598211216),(1325,1040445877024571527),(1326,1441187618644942865),(1327,10335445067),(1328,188022327369750),(1329,8412683687543608795336),(1330,103366643761203),(1331,103366642786347),(1332,968387732895285383),(1333,15101034613),(1334,7651246166),(1335,12550758446),(1336,102816753819802),(1337,16624574905800796888285198),(1338,16616688732438838669006218255830958086),(1339,355822855549829137),(1340,13872496542212319518776),(1341,13872496542762679066649),(1342,9150593954294085918775),(1343,9150548918297141125175),(1344,8053899350),(1345,16710942806),(1346,136905438937174),(1347,16711041110),(1348,136355750281302),(1349,8053997654),(1350,7651115062),(1351,2398346971951317467150),(1352,963884130382315659),(1353,936862533691826311),(1354,8486322025257252348046),(1355,1116976274834137143),(1356,4464575989931013759001),(1357,14094557277),(1358,120960373448863),(1359,113257751429198),(1360,87421509361679),(1361,13208332681418425950255),(1362,16242229475),(1363,16376365165),(1364,15167873163),(1365,15167996013),(1366,15167496235),(1367,13893157006),(1368,15167774859),(1369,36572404372303933834919974),(1370,96768164479022),(1371,13577348630436500594705),(1372,1693419987257720888),(1373,14764908653),(1374,932356185352691847),(1375,102816149790862),(1376,202864257859632),(1377,14765482157),(1378,2028404386284037923464322595741730),(1379,7084261359569871495198),(1380,16710811702),(1381,124259646652605),(1382,129757137608891),(1383,8929070911221921120426),(1384,67707778930728215499636878),(1385,1026936177319018690),(1386,3984965130019792044046),(1387,118211057238163),(1388,118211057508499),(1389,532376786257236973942259982479),(1390,1117027414004408500),(1391,2398324455052692103190),(1392,2398346976349900914710),(1393,68916704763853643288092819),(1394,14765433011),(1395,1360122824748253222),(1396,120960373448851),(1397,8412683686994054299790),(1398,15839494325),(1399,103915594293390),(1400,96218677321870),(1401,14764630043),(1402,8412683685344451289230),(1403,7852630109),(1404,118211057238167),(1405,968384981230633102),(1406,2398346975798534291481),(1407,133605428469962),(1408,486442091975933969),(1409,133606502269139),(1410,1103514963975757970),(1411,8560329705973257461929),(1412,788222854663643278),(1413,14765490285),(1414,14764843069),(1415,7158129427602614665262),(1417,102816283967647),(1418,1089973376486047912),(1419,1597594),(1420,1103501219409182857),(1421,14094557338),(1422,134155184119995),(1423,1121517267790078139),(1424,202326045761616),(1425,1661876646850478150),(1426,1116998270905163831),(1427,950371132476932238),(1428,133605092835482),(1429,15101173914),(1430,8412728729038313152706),(1431,15101214925),(1432,936862535503962271),(1433,130306893562027),(1434,8412728726839155589314),(1435,7084401006900703273116),(1436,13872496542762007986201),(1437,6288294749438710112992674367979542),(1438,1441187618644893713),(1439,31435871654542306642878486),(1440,96218408665227),(1441,14094393483),(1442,932356186829086879),(1443,1094477526070542490),(1444,1117025764334338265),(1445,120960843423946),(1446,238046348001302),(1447,3579064711052628934726),(1448,134155184070837),(1449,1679514),(1450,13960339654),(1451,1585320401323089945),(1452,16376406204),(1453,6715263390866586460175),(1454,6715398548333900587023),(1455,3579060207452397428761),(1456,3247018815222519644182),(1457,1288077325875011610),(1458,1288077324264357913),(1459,2066283061724846407694),(1460,96218408804491),(1461,544750441263597638964260102169),(1462,103366643826847),(1463,1022432576684834975),(1464,468427693466714160),(1465,3579082729849184927758),(1466,3579064714900986707990),(1467,8412728726838417309849),(1468,134702725243050),(1469,3579064711049407315982),(1470,3579064710499651502097),(1471,1288061931101593622),(1472,114363102093451),(1473,136903963140277),(1474,15168299213),(1475,184170278207502),(1476,1292563883072307222),(1477,1441187618577784849),(1478,4464503924087350042638),(1479,1657384043480358991),(1480,3247018808627060531226),(1481,1094477526070411403),(1482,1585333595798102089),(1483,3984965147614998364240),(1484,238054669541398),(1485,1288059732078313497),(1486,13209463093723271061574),(1487,29319698144468883112124441),(1488,23757496419),(1489,36573991003987097997140038),(1490,8412647653798116016270),(1491,114363102478471),(1492,3984965147614125834310),(1493,13556752411),(1494,3247018815222519644185),(1495,289712427268365160154757873716),(1496,1612355193965133894),(1497,3579082729849721864214),(1498,1441187618846277661),(1499,136905507045596),(1500,133606166577322),(1501,103366643761311),(1502,1441218405574606873),(1503,193528073035864),(1504,7464226346766851400811507423445058),(1505,102816283836555),(1506,436899746692022342),(1507,184174707966032),(1508,3579082725451138416654),(1509,3579082724901046706193),(1510,7489814993672769626129),(1511,2951834874649078087697),(1512,73147908202978552159813771),(1513,193528878342224),(1514,3579060207452397232153),(1515,11437373169657520209951),(1516,1612380482799722594),(1517,4464575989931013840921),(1518,133056008208589),(1519,4464580488581832212536),(1520,4464580488581832212505),(1521,9003074082841747325122),(1522,12322888965331752706122),(1523,8486479672687237652682),(1524,4464548965583463874585),(1525,102816284008475),(1526,1288072926217846801),(1527,1441187618577834009),(1528,157784281153592),(1529,3984965138268276998214),(1530,15168258157),(1531,14295728282),(1532,12618009843415447429145),(1533,13577817069120519995481),(1534,1445681871819456526),(1535,106115422830746),(1536,7158129430352400441490),(1537,3209985700644520189978),(1538,113650833950840760916516920),(1539,124531166327372423488872504),(1540,12655457293009133510712),(1541,12618036865563303231567),(1542,14765645978),(1543,120959836577951),(1544,127243907144476693860114454),(1545,544730190538629478712951111702),(1546,7626953570371634206016490371997718),(1547,113813011087375),(1548,14564368591),(1549,10552528515885177233433),(1550,115462278439071),(1551,13892698183),(1552,851283146058317978),(1553,8412733227689466986690),(1554,1017924578943811722),(1555,102816485294234),(1556,14765604891),(1557,9187541523577433555138),(1558,14764630091),(1559,819754099772031030),(1560,1504253408134668358),(1561,8296332496021207130562548075782162),(1562,103375628089503363965288518),(1563,193520556769359),(1564,127008626122806),(1565,176478126571608),(1566,36573585126071831024336951),(1567,12618090908758831423510),(1568,819708464468508697),(1569,1860102650487038022),(1570,14765211787),(1571,14765482123),(1572,13872496542213326176339),(1573,106115422896298),(1574,6774522901905032740218755923238930),(1575,136355885252787),(1576,102266863599646),(1577,995407130697097394),(1578,134706483789994),(1579,12618099930801560543254),(1580,29319845722916825340444701),(1581,1089975025887764626),(1582,103366643826845),(1583,1657448921243123792),(1584,73146911988722182323912850),(1585,8929066404872709161106),(1586,73148756757709544305672338),(1587,16443416783),(1588,1089992070465708237),(1589,16376406077),(1590,569517707961641409315949715604),(1591,136355885244596),(1592,12550750365),(1593,129757137559709),(1594,8412625134700467560602),(1595,1040445877025063113),(1596,792729752825897095),(1597,9150648031032437604531),(1598,15089887047994768236578),(1599,240186967199489090452912824335),(1600,103366643802266),(1601,133056343654570),(1602,87421443268750),(1603,932356186829086859),(1604,8486322025257252274310),(1605,896312544523829383),(1606,14765605011),(1607,1094478076094881962),(1608,6899902026121131114550),(1609,3579064711052628934670),(1610,932341891634348177),(1611,109413622153383),(1612,7637771781922016583734),(1613,1040428282691272873),(1614,103366643761299),(1615,15975240682192081371148),(1617,1026936177184751770),(1618,1103514961828012178),(1619,233662126358576),(1620,1950152650117210126),(1621,118208171499662),(1622,68917073743777711762563266),(1623,873796744135131270),(1624,1661894790738673720),(1625,16616688737389691836617105506075492358),(1626,851282595429982266),(1627,7158124910807975280774),(1628,113812541137055),(1629,73147133372170714242826386),(1630,7932816107608877383704),(1631,2398346971400487747601),(1632,15168299178),(1633,837748699420827695),(1634,13557383277),(1635,11031603344631304355874),(1636,1445686270402904102),(1637,202325776760880),(1638,292766964282376206),(1639,6973162020229423120398),(1640,116009148244110),(1641,13557293213),(1642,13556883499),(1643,202324166148144),(1644,1089992620221554834),(1645,8486511180284925698087),(1646,1360178899908419626),(1647,57128607994349596349423751),(1648,62266542610596733110403098),(1649,927828394320977935),(1650,12322888959833724805134),(1651,1657381842778980369),(1652,436897547668766734),(1653,12617969311018801094687),(1654,7600896314770914394139),(1655,3209985700644520189966),(1656,1504255607157899278),(1657,927847081589481519),(1658,7600923336362504347663),(1659,34760454700612014198939727),(1660,8929021365024385925136),(1661,1089970077414260850),(1662,106115422330973),(1663,8412584591307564245127),(1664,73147133340642768407642226),(1665,564559297937638673671957897362),(1666,837756402579759239),(1667,8412526042313250930856),(1668,846779545692659851),(1669,7158183480145401471146),(1670,1117025764334076084),(1671,864790096045736000),(1672,7084337941660231131200),(1673,972895730300797075),(1674,842260551761551502),(1675,7158151948349799022735),(1676,864791740279365696),(1677,7084391984856363483200),(1678,111063292403859),(1679,1094480267869478976),(1680,102816753819818),(1681,101716571013289),(1682,184174707933264),(1683,8929066404873380405418),(1684,9150675035035935285419),(1685,96218878623886),(1686,15168135341),(1687,15168037037),(1688,842269349196808334),(1689,4464575989929402900497),(1690,13023838208638473871374),(1691,869296993334673424),(1692,788217355763310608),(1693,968370137823658119),(1694,9187505475537685807239),(1695,968383331963191431),(1696,73146948904731627220058258),(1697,4178656753193337445729113929236614),(1698,136905507045564),(1699,7600878270131204579382),(1700,8486321976872633163830),(1701,102816485359786),(1702,124258371461295),(1703,9003105606939358675099),(1704,4464598507927002882065),(1705,792729753027223687),(1706,788223404620783751),(1707,14765236363),(1708,13577348633185682464815),(1709,106115422945456),(1710,13578244911082636845104),(1711,1067450430144184464),(1712,136905036882101),(1713,1121502422638133417),(1714,120960373448861),(1715,255041945181199821217651351566),(1716,1445758840989155376),(1717,13960339598),(1718,869297544030929050),(1719,9150422813659485626426),(1720,83568655515672),(1721,9150404799260976144438),(1722,136355079921832),(1723,74959009283906837427200087),(1724,1008923974476701785),(1725,1117015863091470423),(1726,15101149331),(1727,5829855740962542395422),(1728,117112015798416),(1729,873790147602374790),(1730,1117015867252736089),(1731,7896134288640320413774),(1732,824239005419749462),(1733,8929233021562488823895),(1734,106115221545133),(1735,96768768655499),(1736,123709823844433),(1737,226506375299120),(1738,127004197142558),(1739,128104850071694),(1740,64986662710816038026526806),(1741,238046347968526),(1742,31133418919791602235465750),(1743,58639839069350577686372486),(1744,134702725243055),(1745,927841585306673206),(1746,7600878300365559554063),(1747,1026934527514329230),(1748,74960522106096258035064984),(1749,869298094457921712),(1750,12322888965331752706062),(1751,869281594937565214),(1752,8302007727800960270480),(1753,864778549361115200),(1754,1008919575893114961),(1755,7637740263321761865758),(1756,1117025763930816617),(1757,4624869764775942602002249773301894),(1758,1116991675178483832),(1759,1035945575932084363),(1760,8412647649397385052299),(1761,129757540491419),(1762,129757473153211),(1763,15839535292),(1764,124806650757288),(1765,103366643826731),(1766,8412557571359201657000),(1767,1026919682631073959),(1768,1089984369185931345),(1769,1121530462130864233),(1770,616567892525631574062749122728),(1771,9150548930945954291766),(1772,1693419988130259000),(1773,873801694353686703),(1774,123615100178952994481725446),(1775,120959836577949),(1776,788223404419457159),(1778,16617317549041412627748213487919570978),(1780,12987516721075380150302),(1781,4464634536726706454545),(1782,1017916331868340363),(1783,711647909250457630),(1784,1612355193965133862),(1785,1040437628540108969),(1786,7158178970498392998043),(1787,7600770183740147687454),(1788,11437499272096421175318),(1789,102816485359770),(1790,810742502202212376),(1791,846779546028318867),(1792,1026919682631098536),(1793,927840490828922958),(1794,792729753094529159),(1795,8486430115490425069607),(1796,837768498281513075),(1797,134156257861819),(1798,8929151935873978343439),(1799,133056343523430),(1800,133053121257526),(1801,133053390700598),(1802,963853886832238615),(1803,1008905284121591904),(1804,7896044219949998620695),(1805,963870386016215063),(1806,810742502202146832),(1807,1035926881885814886),(1808,1089994817834729496),(1809,31131869213123432016953358),(1810,9150620988537844391975),(1811,1094476967924981783),(1812,12322780866295170981919),(1813,100949106358957323512569887),(1814,11437373169657520111647),(1815,3367548648892260790728930442054176270729756678),(1816,10551803352778528759833),(1817,931039112868091513011654033446),(1818,3837278587440035397649),(1819,4464575984982204735513),(1820,175926223011887),(1821,1441187618913443865),(1822,6789090952341407989849),(1823,8265069139324829949967),(1824,2914801762269296582678),(1825,1288072927291629590),(1826,133055940132923),(1827,2398328957001978265617),(1828,65288783422201560281809041),(1829,9187406391946964574286),(1830,1288055334031802385),(1831,7895918079570966880271),(1832,12550791325),(1833,133055269781590),(1834,7896075745692716769327),(1835,1013427573634023448),(1836,91284893901607603404111910),(1837,7896017208799139078230),(1838,15167996043),(1839,123617129618052973334986786),(1840,120960172122269),(1841,13960339471),(1842,8117531273812396523606),(1843,792356586439530737681744535599),(1844,114363102257297),(1845,1602473784304346536324238242103311),(1846,14352026281799475060742),(1847,96768768458891),(1848,133055268962363),(1849,69823362077430136337154134),(1850,932341891634380939),(1851,14765645971),(1852,842269348726972551),(1853,932341341542989959),(1854,1504313882482171918),(1855,932345739992227975),(1856,13960339591),(1857,1950089428668399654),(1858,1292624905967648790),(1859,9003105580547723968659),(1860,963856642188509270),(1861,8412647653798115917851),(1862,15839371434),(1863,11409399907),(1864,1657381842779119633),(1865,767579348133044891700750114838),(1866,963876433397809238),(1867,113259362132049),(1868,3210026235790281293849),(1869,842269349196734606),(1870,8966081495708430155833),(1871,6715326495140123959319),(1872,10551929466763308425241),(1873,824254950418817166),(1874,75263602025642968384438408),(1875,75263602025642968384438417),(1876,2914878330610391531537),(1877,133605024907350),(1878,9150404794861318774800),(1879,157787166998576),(1880,7600923328665922953231),(1881,3984933619667955097647),(1882,486445940870971471),(1883,7600923336361497714703),(1884,1103480875222524053),(1885,468427693735141424),(1886,61151628041330301743340755152374185994),(1887,123314123386407213708361757),(1888,4316911943906366947368),(1889,11843201539279130247199),(1890,26296534905579585715617823),(1891,68915671624570731414896779),(1892,927844337978490958),(1893,133054732025915),(1894,8929151952371149709393),(1895,113643491624268673533354039),(1896,13208332681419566997542),(1897,9150512902143969075257),(1898,74960116241692341310070841),(1899,105565599457344),(1900,1026919682966642856),(1901,874055188866240607194041237518),(1902,1089977222964330526),(1903,1288061931101593614),(1904,113648177664765879021682744),(1905,99517682008208),(1906,7600896314764337471503),(1907,914274157146095633),(1908,8744526850458294542350),(1909,111611772813446),(1911,113811332931726),(1913,9150512885652569923662),(1914,133053390503966),(1915,9150422813660022513722),(1916,4464575989931550572561),(1917,68915893003518413156745384),(1918,1035933475532513344),(1919,8338838155103873089670),(1920,133053390454808),(1921,86446092020557445413068826),(1922,614087780320919642210554200120),(1923,1035952173472145547),(1925,3579064710502537355295),(1927,3579064710500725284886),(1928,124258371461259),(1929,468427693466443793),(1930,136355683713144),(1932,166583260020784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576148,get4 s2576148 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576148 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25963f785331145 0x6ca588ce0d0fbd 0xa5c2464ca1815a 0x12361978eb8852f) (w 0x24626dbc0b71b6d 0x49465e4de38532 0x379e1998e9e997b 0x366265ac3c71969)) (q (w 0x81c1e54d998a26 0x21ae200886a8797 0x24ea66fc03919bd 0x100425d493b81e6) (w 0x17a62dc85e88977 0x182a6d8c5011b61 0x7a4562460b8b76 0x31d658b8c74958b))) (q (q (w 0x163a53ac1e914e9 0x15b41d3458f878e 0xc5e2de83169c1b 0x125213dc1e704f5) (w 0x1a45e845bd8962 0xe8c2e1813c9d3f 0x132a527ca4f0c02 0x4b40f744cb880e)) (q (w 0x35443b94eb98266 0x285a776c7e90032 0x1ec77680b31d2e 0x9d430483450366) (w 0x97417c82ff1a1a 0x7041e08bff074a 0x217c0de8d85056e 0x356c42f81750b36)))) (q (q (q (w 0xa3c7004a178cba 0xdbc6868bbb1ddb 0x217c50b836b06ce 0x3bea1b7c3c11426) (w 0xb0c77c4a17827a 0x3bc645588af0f96 0x1f7c4898ab7121d 0x3bee3b3868114a2)) (q (w 0x3bec2d24f098b42 0x15e42ba846f1d2e 0xdbc3338ef11e12 0x217c0de8d850382) (w 0x3bac3034ef18b36 0xc241a3822b1df7 0x2c52784c2030f22 0x3c2417083e70792))) (q (q (w 0xa640b9816f04ee 0x3bc40d581c106de 0x2c5213bc3cb10be 0x9dc1b583670796) (w 0x3b8c6d5427786de 0x197413b436f8792 0x3a7a13bc6690cc6 0x2f0c42d485f801e)) (q (w 0x6ac099812d068a 0x36ae34088a4868b 0x2eec27685fb0aed 0xd1c17f817517ee) (w 0x356c6af8247068a 0x343430489a10692 0x6f46bd89010782 0x70448a836f11da))))) (q (q (q (q (w 0x36ac33381c51266 0x9dc14c81c511fe 0x18644c08ce4868b 0xd163318344922b) (w 0x20da1dfc16b077d 0x14d43df49a19bee 0x343430486b49bef 0x20ec14c836f1bde)) (q (w 0x29ac4ac4e9f8782 0x20dc74f878d128e 0x76441d83c10cce 0x209274fc2771062) (w 0x14d474f8ef18d02 0x9dc41881d70fca 0xd1441c882f1076 0x163c0ee4e9f8cc6))) (q (q (w 0x9740aa8bfe9e13 0x27fc36c82a1034a 0x24cc30486150f2a 0x356c15b8ee31a1a) (w 0x1f5c0428f0906da 0xf041a282770532 0x2d540688aae868b 0x3c26208841711c2)) (q (w 0x1b642378e8b16c9 0x1ec04b875911c2 0x4247848a350a36 0xd140e98d850ff6) (w 0x23ec74f866711fa 0x36ac13b88ed119e 0x16b21a2c27711fe 0x3c262538e8b8b0a)))) (q (q (q (w 0x16b4786cc671b01 0x16145ac8add0caa 0xa641e0836f1e2f 0x1f2a1b7c34503b2) (w 0x3c763ef8f1b8d02 0x22bc4558c490a31 0x23a2624c6811ade 0x3c8626a8f1f92f6)) (q (w 0x36e45c682c319ce 0x1d4c5288c491226 0x69c36986d5128e 0x1a043f74f238212) (w 0x3c040428f229e4b 0x199c72985851e3a 0xd140ec81d706de 0xd1632e86631d3e))) (q (q (w 0x36f21b7cd6f1145 0x339274fc3bd0776 0x29844644f238966 0x1ad44a689589e4f) (w 0x3ca61128a1c929b 0xd1a795c2ff03e1 0x9c45274127824e 0x228c29888a4949f)) (q (w 0x23cc29a88009e5b 0xacc0d783469e5f 0x3cc66468770835f 0x1f72799c0871469) (w 0x12e43df4f358586 0x2144d14f378a7e 0x3cee0ad8a769e73 0xd1633483450215)))))) (q (q (q (q (q (w 0xf2c52782d51e51 0x198c1a28aa50782 0x391672288a4949f 0x1d0a79ec36b1629) (w 0x11bc6b5848714b2 0x3be44554f3f816e 0x36e452a4f41915e 0x22827a0cf410d02)) (q (w 0x118c2de8ecb9d96 0x6b418480fb0aee 0x89452581af00f6 0xadc1f383c9162a) (w 0x3c743b18a2d1e82 0x363479f8e970b4a 0x7140e081bd1b0a 0x7147228a4f068a))) (q (q (w 0x1f6a0d7c663149e 0x341c70f8e171a66 0xd141e58dfd1b7a 0xdac1b683670692) (w 0x6bc1f281c1038a 0x14c470b41af8cc6 0x23a2184c8571b7a 0x105c4a387531892)) (q (w 0x1ec0d38a350da6 0xb641128a4b192a 0x22aa1b5cf010212 0xdac70747db8d02) (w 0x361477a8b151ca6 0x77416c83e70792 0x293c1a281af0796 0x3c747a08e4486d7)))) (q (q (q (w 0x7341e683e7056e 0xdae5278d8506d6 0x3cf2624c07b155d 0xf2c527836b06ce) (w 0x20c477c87c286cf 0x1a2c2ba436b9076 0x69423781550bfe 0x363c03d8cdf0176)) (q (w 0xf2458a82251496 0xadc3b683e70db2 0xf2c5528f41132e 0xd147228ef51e3a) (w 0xd9c0e9836d035e 0x1a044574367949e 0x14c47388f2c86db 0xd9c6c6ce451e2a))) (q (q (w 0x18244a64367949e 0x2d642c286410d26 0x39da6fec2b707c6 0x2ec0fd8e718b0a) (w 0x8945258d8f19be 0x22a41f383c91a0e 0xf845b54a4b913e 0x37f45254b6b8692)) (q (w 0x292e0ec86811156 0x56c5b08a0d1e41 0x292c48788ad1032 0x3c040e8810916d6) (w 0x3bd40ec8f1d03ae 0x293c78a8e530b0a 0xd9c1e581af068a 0x3c5429a8e52835f))))) (q (q (q (q (w 0xd9c0eb81af1e02 0x3cb445741af949e 0x19a433181ae868b 0xd9e4a38316835f) (w 0x6ba506c5850ae1 0x26c73741af8cce 0x212c71b87e89497 0xd943f44a4f8ede)) (q (w 0x3adc1524b6b9096 0x5cc2ba4cdf853e 0x3bf433c4d8f88e2 0x1d9449f89471322) (w 0x36fa6fec5a50eda 0xf147634e6f813a 0x2940f14eb7874e 0x3c8623a8bd09df3))) (q (q (w 0x130424f4f2d8cc6 0x15dc2ba8525140a 0x180a24fc09d08e2 0x311c23a85258f66) (w 0x212c0bc884b04ea 0x11bc5658c8c8f67 0x22d40bb83a51e7b 0xbfc33488b719ee)) (q (w 0x198c55288c10f66 0x1fc429f88bf0bc2 0x1f3468c8f128f67 0x3cfe45f85e10376) (w 0x47442581791e59 0x39bc45a411d8256 0x3c4c3e688b719ee 0x3d0646088bf0bc2)))) (q (q (q (w 0x15d42a4819702a5 0x33120cbc47113a2 0x22d4785878f08c6 0x3adc1b88051032e) (w 0x212c7a08275074e 0x1f3408e88b3117a 0x14645f85e11e26 0x22dc67b8f3d1169)) (q (w 0x14417f8669074a 0x178433188c1154a 0x22fc0858f3f104e 0x5e40bb884a80a3) (w 0xdc4724405180a2 0x3adc1348ec6823b 0x1ecc68c8050832f 0xd943df4051835e))) (q (q (w 0x9a62f088671e26 0x20044b683651bf9 0xd9472347b384d2 0x9a440087dd106e) (w 0x127e009849e84d3 0x2664662c92b034d 0x37f616084af012e 0xb044a78579188d)) (q (w 0xeb413a83a69c93 0x3926028810b1c92 0x4b62cd812d03bd 0x1ec09681b303bd) (w 0x9741d683c7151e 0x293c17f83ab074a 0xb042cd81af1c92 0x293a096c10b00a2))))))) (q (q (q (q (q (q (w 0x6bc096817902ee 0x214662412d8216 0xb0479b87bf1332 0x27442074a4f8a7e) (w 0x14fc6b849d1884a 0x4b6199812d0a62 0xe94662c25d199d 0x105c5a74ccf8756)) (q (w 0x256455d8d589d6f 0x3c860078f209d8f 0x7ba79bc6630cd2 0x3cf61d383a505fe) (w 0x1694257846f11cd 0x29444de85751d8e 0x1c843918579128e 0xeb41ee894f0e3e))) (q (q (w 0xb047248b171e7a 0x5e4724c10b00a2 0x1ec12e8ad49d8f 0x17fc34c86070c12) (w 0x1dc467b885308de 0x17843318d890cd2 0x3b1c0bb81f30ede 0x33de08580511c92)) (q (w 0x1b02653cca70c05 0x254466e46c18256 0xf741b8871b068e 0xeb41e2825d1c02) (w 0x3cf41d58dfb11e2 0x362400b82ff0cd2 0x1441608f370d82 0x33dc298812d0216)))) (q (q (q (w 0x5e40bb8d8880a3 0x14667b853100a2 0x2dd2096c6f507b9 0x36fc45a84af0682) (w 0x178478987cd0132 0x1374081810b117e 0x15e46224371826e 0x1f8c37acc590d83)) (q (w 0xb0443383650fde 0x22ac37a881699bb 0xb043d981b719ba 0x6bc09b8d8506e2) (w 0xdc6028810b0b36 0x127c45a8cf512bd 0x178429f8f130f9a 0x22f445f87f1104e))) (q (q (w 0x37f43fb46f58206 0xd943ff87e5093e 0x1ece081826910ce 0x293c6fe849f1de5) (w 0x40c29f87ff0fca 0x127c6fe88e692bf 0x9a43d98905106e 0xdc409d86f512be)) (q (w 0x40c007810b035e 0x163462c87c08277 0x1f4c23885750af2 0x15e45d942698f96) (w 0xdc62bb857509aa 0x1374298849f88ea 0x144081813b0256 0x4ee49f89908257))))) (q (q (q (q (w 0x249445f8a3d07b9 0x1db43b3893f14a2 0x334c2ba85790b46 0x2b403489191d2e) (w 0x1bd60d781b30132 0x107a3d9c09d0d7d 0x56c76d49058a62 0x22d42d0880f095e)) (q (w 0x39bc2bc858d19ea 0x230423a86610aea 0x209c78987cd0d02 0x293e34088c092bf) (w 0x257c29884dd0cc2 0x257e45f889b0bc2 0x15e42c68c591021 0x1ecc45084750aea))) (q (q (w 0x2dc425384af04d2 0x24142f082c11e26 0x28f44a742698216 0x239a3d9c5790b1a) (w 0x118c2388bb39e16 0x241416087b30aea 0x1bd44af8269106e 0x14408581af0256)) (q (w 0x1a0433188c08257 0x1440d782699136 0x7fc3318b148deb 0x30924afc1fb03fa) (w 0x198c5528cdd88de 0x1a0433188e899ef 0x12bc67b8d899142 0x42c2f082c116e2)))) (q (q (q (w 0x24143d94dfb920a 0x1a0448784eb0ae6 0x1446fd88ab0ede 0x42c37a82c10256) (w 0x12bc2508d888257 0xb042f08b71094e 0x144134806500da 0x1bd609581af0216)) (q (w 0x36fc0d2809711cd 0x243c38d84e71256 0x1ecc34083dd0ae2 0x1bd44558837147a) (w 0x5cc03682c102aa 0x144134806502d2 0x241409581af0216 0xd9c38f46f580a2))) (q (q (w 0xecc62c83dd0af6 0x228446288110d02 0x257a1b3c5e119ee 0xd9c0b3858d13be) (w 0x2dc425784b5096e 0x2eca1b3c2c10bc2 0x32344bd883708c6 0x1dbc3d980f902de)) (q (w 0x241408582c106ce 0x14409582690dea 0xd0c6f64051835e 0x9bc33183ab154a) (w 0x4ac24f84dc8257 0x1c0408181231b0a 0x1442cd80ab0366 0x192c63e8ebe8247)))))) (q (q (q (q (q (w 0x8942e181968257 0x2a941378ded0c02 0x65e13783ab0602 0x1ddc10f8ba10b99) (w 0x1a6c35283630dd2 0x247448f89590cf2 0x1d8c3b28929128e 0x1b042d0421f8bc2)) (q (w 0x454088821e844b 0x107c1128055093e 0x243a10fc2990666 0x89645586810cc6) (w 0x87e1348c51043e 0x87a180c2731cb9 0x6bc0918197120a 0x2e04473412380a2))) (q (q (w 0x18520cbc4a7095e 0x181c30485af0ef2 0xad415b820f0c06 0x3c00985e11802) (w 0x48c035806500da 0xadc3dc421f80a2 0x5a46008609147a 0x87c45f81970c06)) (q (w 0x48c036806b02f2 0x1440d78013001e 0x5a617f83aa8247 0x198c3b8419784e2) (w 0x7c40f783aa843f 0x1a0410f4367962e 0xd9e1b3821f908e 0x182478e84b9172d)))) (q (q (q (w 0x1a642ff85790152 0x107e552846f191a 0x105c3c78373169d 0x1a04450449f895e) (w 0x107c24f8eca8d37 0x14c4331841f954a 0x1b062f0819709ba 0x19a436081970449)) (q (w 0xd9e091805106ce 0x127c303846f1d91 0x7cc4db853104e2 0x1dbc334821f0bc2) (w 0x19a420f84dc843f 0x89448285e10cc6 0x48c1b3821f02ee 0x16342b9405180a2))) (q (q (w 0x87e05587008247 0x3cb2112c58d1035 0x12e44e04367801e 0x39bc05787e11232) (w 0x220220fc8c31b7e 0xb3c16087e11496 0x23ac25789c1056e 0x15e42c6881b083e)) (q (w 0xd9c45784750aea 0x11bc34c43679186 0x1a946188962883f 0x23c20b864b17ca) (w 0x28b44de841f11d6 0x1ec10d871b0e46 0xb04667812d07ba 0x244446d88651102))))) (q (q (q (q (w 0x9743b980d911ee 0xbfc1d681970756 0xd9c3b988dd1e7a 0x86e02881af1186) (w 0x23ac3258a2f17c9 0x15dc2bc846308de 0x86c78a84eb0ae6 0x244447b83670ee6)) (q (w 0x86e33481af00a2 0xd9e0b681710ee5 0x5dc20fc1790ee5 0x3c5210dc21b00a2) (w 0x146028821b0cc6 0xeac30383f503e1 0x2cf210dc19704e2 0x15240a9449f86c6))) (q (q (w 0x113c22981528d83 0xd061a088b48dd3 0xf4a37ac9df1dfd 0x6443484779864e) (w 0x135e26d84d68f67 0x2a9226dc4630fa1 0x11bc5578c250866 0x6445ac4881800e)) (q (w 0xe7c5ac490598ce 0x1f9248ec46f0c0e 0x18345f1491f9c6e 0x5cc650495f880a) (w 0x3c0bc8bd092c7 0x26560b78994967b 0x2e8620484850e85 0x2e062388b810ae9)))) (q (q (q (w 0x26ae4c882c11355 0x2ba235fc0ad0d7d 0xb0430a4bb389d2 0x2f8e23a857097a3) (w 0xeb4628c6090f71 0x147c5974c598d1a 0x11a459a4ca1966a 0x11c459e446987ea)) (q (w 0x3626167872499ef 0x2d226e9c3491ba5 0x379c0624ded890a 0x379e2f88460818b) (w 0x250459a84e7165d 0x1fda6fdc54513de 0x5cc6224dfd8a6a 0x392615b8724988b))) (q (q (w 0x2b3a72ec26f1911 0x1aac1ec4e6f8cae 0x3fe07780fe9d8f 0x4d476dc0b30365) (w 0x3cde65c8c249e5b 0x17fa79fc433155d 0x18027a0c5bf0b86 0x22127a1c693073e)) (q (w 0xd4c2cf4f45964a 0x1fbc3e582cf020e 0x7440e581cf1136 0x3d1e04389a48b3f) (w 0x2fb269acd350b45 0x192a7a4c4b1138e 0x41c4ae4f4b937a 0x6604480189e9b)))))))) (q (q (q (q (q (q (q (w 0x20b27a7c9ed0345 0xd7c34f4f51895e 0x3d5624083de9ea7 0x339a7abc48107b5) (w 0x8643e44f598f2a 0x99409e4f5b8fba 0x3d761d383a505fa 0x2fba63cc23118f1)) (q (w 0x22d444587f71876 0x1d8c61b4c3b91c2 0x3d862d78c249ebf 0xf6c15b83ad1a15) (w 0x3d9608389e89ec7 0x38d24f6c9ed1c85 0x3da62f08f67859e 0x3dae04382cf1485))) (q (q (w 0x378c25980890dfd 0x41c4f64f6d8f9a 0x3d8e7b183de9edf 0x23827b7c2191edd) (w 0x9745ff4f059e0a 0xbf416a813c9ee3 0x284c1388c4b1a16 0x3be40d94f738782)) (q (w 0x3dd64968e389df3 0xaba5f8c36517e1 0xcf415b807b041e 0x1b6438883df034e) (w 0xac408542af927e 0x3de64cf88389eef 0x31670d80c51045 0x14727bdc21914e5)))) (q (q (q (w 0xbc23049f193e2 0x276c58b4f7d8076 0x3e0601c82349eff 0x341e1be83771a0d) (w 0x20bc4468e2311e5 0x393e72787d49c47 0x356c1e08377159d 0x21c5c38ce49f07)) (q (w 0x23d4474890f1ba2 0x69a5c3c8390fbe 0xb3c4d84f85810e 0x120c30b4f87810e) (w 0x12d43b1878b0b46 0x3e2e25c80c89f13 0xf7a7c6ca3319e1 0x2a43ef4f8f9ad2))) (q (q (w 0x9fe13f81a69f23 0x36c3944f93810a 0x7c12044ff89fe 0x69406f8059050a) (w 0x2140d380c70192 0x8ec65940598626 0xa8406f80610056 0x27fc0d381a50546)) (q (w 0x1a92120c3130db2 0xa8406f802b00c2 0x254472181a50546 0x17a2015c0971256) (w 0x15e458642858486 0xf7c12083dc8e53 0x36c0d14241927e 0x334a06dc1050296))))) (q (q (q (q (w 0x1964487410588ea 0x48408d87709967 0xdec1ba8cfa8237 0x2f0e0b88bc29f2b) (w 0x23027cbc355112d 0xeb41e68b6517e2 0x2d64401891311ea 0x142c2ab85550a8a)) (q (w 0x15560838a8c8a17 0x8c44874bf196ca 0x11c47a804317ca 0x28b45f888030a92) (w 0x1d8c08184110db2 0x16944bc8b4f0eda 0x3c2c257807b0216 0x1f7c28588ff19d2))) (q (q (w 0x20e423788e914a6 0x118c0aa81650ee2 0x2424569812302ce 0x1024203852b11b2) (w 0x6dc03b40478a02 0x9c4578450b8332 0x13b2785c10b17e3 0x234428580ef0a3e)) (q (w 0x3e6e257884e9f33 0x200c47f8913177a 0x24242a48b350a8e 0x6ca7cec52b11b2) (w 0x23fc6748f9f80f6 0x3e7427680f50372 0x3e641d683cd1182 0x118c236812311d2)))) (q (q (q (w 0x14ac669816508de 0x20246754f99808e 0x1d444878667112e 0x1db43b184170db2) (w 0x23a425785a5169e 0x20e4231852b08de 0x202647f88f51f32 0x1b544e18dd10929)) (q (w 0x1f7c47480871f0a 0x1bb459c4fa18212 0x1b4c49589470e36 0x135409146ed86ca) (w 0x30245b2851902aa 0x156c48983650dda 0x200c0848fa10b06 0x73c0e881cb1182))) (q (q (w 0x14ac46c88f51012 0x24242318f991072 0x2cd42a68dec9013 0x15ca6f6c8d91212) (w 0x3e860d181550a3e 0x24ac4a3871b1809 0x1c6c6034c058da6 0x30142aa8fa0980f)) (q (w 0x3e6441c852b06ca 0x152440189130a26 0x23644848b49090a 0x16c27f4c059012) (w 0x68c0a5814d003a 0x11f436c86c7134a 0x19d44ab89530f5a 0x225c320835b020e)))))) (q (q (q (q (q (w 0x23041e681af0d22 0x152421d8803180a 0x244c5a48485081e 0x235c48388d91212) (w 0x20e4023852b10c2 0x20246f688ff1f32 0x12142368546890b 0x121640488d91212)) (q (w 0x12142b8851f0e85 0x185a023cd57008e 0x28b4528849306e6 0xb3c5da871b0e42) (w 0x121647487df1ba2 0x15c42708a57081d 0x13fe48488d9140a 0x3e74404c5ad11fd))) (q (q (w 0x281424984a71236 0x2a9427f846d08c6 0x3d5a4d2c8d91212 0x19a432d893f0376) (w 0x26942428d050e96 0x28fc3328aa5086e 0x328c45684111032 0x1384502897b11d2)) (q (w 0x121646c8909081e 0x17ec67d86530d19 0x21fc15982b505ae 0x10404380970fbe) (w 0x20e43b887d10076 0x1044468816502ce 0x23a465181550ae2 0x1384502897b17c6)))) (q (q (q (w 0x269646c8909081e 0x704766853f169d 0x7140de88ff1006 0x15c423189a51a0a) (w 0x15c25f1c48f0822 0x286441c808709b6 0x132226dc1550fbe 0x136c16e80d703b2)) (q (w 0xa3c003848f00f2 0x194c3348acf1dda 0x242420783c10d22 0x2f8c0b58acd11b2) (w 0xfc28984111516 0x123c21b803b006a 0x118c04b87d089b7 0x5d42b8887f1072))) (q (q (w 0x12125f1c155130e 0x2f8c2b88463134a 0xec20884db1182 0x121624784370082) (w 0x136e25384af1011 0x180c12e8c291345 0x1caa404c60908c6 0xac15081a5072e)) (q (w 0x1e543c589ff0db2 0x218446b88090c2e 0x12bc372402b892a 0x2026332890e8dcb) (w 0x283a4d2c1c31071 0x14fc2d04be38d06 0x30a633288f4980b 0x113c5aa4ded8a62))))) (q (q (q (q (w 0x3064207444f88aa 0x2f9c46c890908aa 0x24242ff860d0a8e 0x3d5e32c8aa511b2) (w 0x1e6a493c2c3124d 0x1fc23cdc8c1056e 0x8b44c34f99837e 0x39ec05781f09f3b)) (q (w 0xab412f82b49f43 0x97e13783431b9a 0x9bc6988af10021 0x3e8e4c084948687) (w 0xd1a69ac4b11a69 0x4bc4254bd997b2 0x27c40d44fa5826a 0x13745c188569f4f))) (q (q (w 0x3eae66884ec9f53 0x5542498a3316c5 0x3eb62b8857308c6 0x46008800b1b75) (w 0x22126ddcd21159d 0x3d127d7c7f1021a 0x32d43484f458902 0x3ece0ea87f09f63)) (q (w 0x3ed6328832716b1 0x3ede24a8a3317d9 0x328c23181550e8d 0x30b424c4fb98ae2) (w 0x1b543a989c30a3a 0x3eee4cf81170da6 0x12527dec1550fa1 0x3efe4e185ad094e)))) (q (q (q (w 0x26527e0ca050d21 0x23624cac40f140a 0x21ca7e1c89f0d02 0x392c1388d871876) (w 0x197432d867f0c02 0x161470188e10bda 0x1a3c34683c50af2 0x23944638c2b1ac2)) (q (w 0xeb40964c3b94ae 0x3a9c3fb4d87916a 0x329407680f31d2e 0x23841d285a316ae) (w 0x1a4c2bc85850ada 0xa7c37e89bd1b0e 0x9c44398e070582 0x2a7c30085ff04ba))) (q (q (w 0x22d43368e030cba 0x1a044508c3b1ac2 0x180261dc65711d2 0x1a044508c3b04d6) (w 0x181a61dc65711d2 0x19746524d878ada 0xe8c64e8d870d22 0x23a434088a1074e)) (q (w 0x35c74b4e4b8cae 0x19fc470824f04aa 0x185425385df0b5a 0x1c8403d8a510c2e) (w 0x381c16083dd1456 0x93450e42558cba 0x21cc691867f04a6 0x380c623829704aa))))))) (q (q (q (q (q (q (w 0x1a2c34383c70786 0x228445a8e4b075a 0x182432b88e90d02 0x15d212acc3b0c1e) (w 0x1d0a701c68b073e 0x1a443278e4b8cb6 0xf7c6e986149d4f 0x381a6e9c71b0f16)) (q (w 0x374c4a8829f0cba 0xb047018ea70d0a 0x9742fd827110e6 0x228461d860904aa) (w 0x22d432b88e90d02 0x19ca12ac6590f12 0x9c47b146cf8d9e 0x17c612985f090e7))) (q (q (w 0x146261dced31169 0x185a6e9c5350212 0x7643e54e03859e 0x161467888ec9d4f) (w 0x3ec2bb857308c6 0x1c6c516807b0756 0x2dc46f88b707ba 0x2c44db84dd02da)) (q (w 0x396c1564fc58156 0x3c07d8b1b0176 0xe9c1d583210012 0x20bc0d2815509ba) (w 0x22dc1ee871b1256 0x18245104fc780f6 0x8ec03a89849f93 0x31c30b8313076e)))) (q (q (q (w 0x1e2c4c883dd0546 0x28b449f89ff0d7a 0x166424a40758e96 0x1af63318e9c8b33) (w 0x280a74ec8730215 0x6927e5c6670cb2 0x18442d24945928a 0x1c6c3b1867907be)) (q (w 0x1846369892b128e 0x9941de82d11a15 0x264404b8bfc877b 0x24ac5f64bfd8582) (w 0xac47c082ac9f9b 0x3f3e1608f649f03 0x1fe44f481031431 0x399a7e8c2c100f6))) (q (q (w 0x168c3b68657127e 0x26dc67b8d8f0af2 0x237c0ba81b30242 0x6ec3ea84b90112) (w 0x8641ea8fd11a2a 0xa403d8875111a 0x27fc3888b3a9a2b 0x33f667e86169677)) (q (w 0x2cec3b687950b46 0x7043ea82c30972 0x22dc0ba81b30206 0x223410c80291a2a) (w 0xbda68ac07b10ea 0x278472c833903ee 0xb044c8871b12a2 0x11bc30d8c829b1f))))) (q (q (q (q (w 0xb437987051b1e 0xa7c19e825d021e 0x264438d895113c2 0x8642e388c910aa) (w 0x1c16160809711be 0x12f4569850718d9 0x35ac55785591246 0x23c4465882108de)) (q (w 0x8647e787f90b8e 0xe2445b87051406 0x237c727807b111a 0x21d468a882f012e) (w 0x3bbc6ad4d8f8052 0x363c04b88df00f6 0xa468a882f1c9e 0x46443a4d1590ea))) (q (q (w 0x6fc4f487f88233 0x393c0ba81b30206 0x363e45b82c100f6 0x70c4178fcf1cad) (w 0x23b408c88b71b1e 0x223410c80291a2a 0x5642ce411990ea 0x21544178e23034a)) (q (w 0x6ec68ac88d1192 0x71c40983b70d3e 0xd2c37e87f90d5a 0xa8c515835306a2) (w 0x23bc45b82c11356 0x223410c85c710aa 0xadc6ad4d8f90ea 0x7040e980c51c46)))) (q (q (q (w 0x21d42e380291b1e 0x112c0224e578232 0x3e2c37f8245008b 0xa8c37e86bb0972) (w 0xd2c4d54e678586 0x28ac5c583b703f2 0x1c6c42a88ef116e 0x3a5416182a312a2)) (q (w 0x56435986a31cce 0x37c46488551a2a 0xa8c37e86ad1e06 0x41c08980c50432) (w 0x1f5416181191c46 0x22342e388751cae 0x12e47444b8b905e 0x22dc4d58a2b00b2))) (q (q (w 0x3145c588130392 0x2154477882f1c46 0x1ab435d85c71192 0x1f5416182a30dfa) (w 0x21d444682191cae 0x71445b40598232 0x2e2e0df87f917de 0x1adc3994d1590ea)) (q (w 0x112c0a384f71cce 0x265c37f85a3003e 0x23b425c8f891f16 0x1aec46488ef1a2a) (w 0x254438d86fd137a 0x8643ea82c30546 0x13dc144401f90ea 0x168c06382450896)))))) (q (q (q (q (q (w 0x3e2c4cb86ff0c2e 0x26f435d84b91f12 0xa8c4a8878b0dfa 0x2e2c47641478586) (w 0xcf419f830d028e 0x1aa438d8059003e 0xb0c15186f912a2 0x86408c8e570faa)) (q (w 0x2234464885511de 0x12cc36f401f90ea 0x15d4231846f11be 0x1c6c51681750b0a) (w 0x1fe43ea88b717de 0x22340df81c3038a 0x466014805990ea 0x23dc68686091aa1))) (q (q (w 0xadc7718659028f 0x356c1e087d50ff2 0x23cc32f81c1037a 0xa408c88ed003e) (w 0x1f540538d6a848b 0x129c25784b911be 0xb0432c8a7f1f1e 0x3ec667428990ea)) (q (w 0x15dc03d858909da 0x5d42378ba5181e 0xcb428285728897 0x192c30485790d1a) (w 0x196422588df107e 0x1c8c52889bd02ea 0xa241d68e390e42 0x232c12288b70582)))) (q (q (q (w 0x197c43a88f1111a 0x23b400f88f30052 0x38f44cb41198232 0x26f418388ed01da) (w 0x31437e83a503ae 0x249c12881550206 0x97476c89a304fe 0x356c1e08ee3159e)) (q (w 0x23c43ea8e4f0586 0x197c08c882f10ea 0x91600f88f30052 0x9fc04b8d6b11bd) (w 0x17a2144cbff04ba 0x8446bc853d04fa 0x3c3c13f86170c32 0x237c04b84af1c82))) (q (q (w 0x68c36a8d6b14a2 0x215c185828902aa 0xb7416d80d5019e 0x1fe442a8d5b056e) (w 0x3140ec88ed03a6 0x2234014824503a6 0x464417801f10ea 0x161432588ec848b)) (q (w 0xd4c52142898af2 0x20bc44687f9018a 0x17a607d83068897 0x333c2b983a70642) (w 0x694150815504ba 0x264438d892b12a2 0x46441786591406 0x21d412288b70582))))) (q (q (q (q (w 0x7c479865f0052 0x11bc2198e648dbf 0x237c67b8a7f955e 0x21d436f807b012e) (w 0x197c0148119105e 0x31da36fc01f11e6 0xa2446f846f097a 0x232c3b68589140a)) (q (w 0x3f2c4c84b8b91e2 0x23cc36f8b8b127e 0x21d412288b7003e 0x27742c288ec8dbf) (w 0x9043b687d50af2 0x20bc47786df1c9e 0xb0442a88c90232 0x2e961228875116e))) (q (q (w 0xcb268ac01f1d55 0x182434686591e1a 0x2ddc2d684a70c2e 0x23c44658d1517ba) (w 0x1e54225801f11e6 0x23bc36f8e4f0482 0x21544648119105e 0x91443a88b70582)) (q (w 0x3774781401f974a 0x32fc409892b0226 0x150c1d683c71332 0xff4399875d0d26) (w 0x13dc2418609088e 0x12e44ee86170c32 0x2e9400f88ed132e 0x112c3b68795028a)))) (q (q (q (w 0x1b7c3ea8e4f0482 0x20bc12288b70582 0x215447780290232 0x7e43a888d1192) (w 0x4664cb80211f15 0x54625381510b59 0x11630c80450191 0x23b4022858502a1)) (q (w 0x8442ce86b30232 0x26ac0308113020e 0x3c0c72389270896 0x232442a882f1c9e) (w 0x254449582c1111a 0x1c8435c8a510e36 0xd244c88723137a 0x1163ea8875003e))) (q (q (w 0x333a02cc02900b2 0xe040d987a100f6 0x5d42b981e3029e 0xf1c1e2868d10ae) (w 0x3e3c2bc8609064e 0x23b425c89dd0c2e 0xa43ea804500b2 0x1c8452882c107aa)) (q (w 0xd244c88723137a 0xe0a022c875003e 0x23cc0dd80598cb2 0x466022801f07aa) (w 0xce412e82e91625 0x223408c8219053e 0x1c6c4f089510582 0x21d400f83491322))))))))) (q (q (q (q (q (q (q (q (w 0x75406241198052 0x27844468219067a 0x7c1a489910e36 0x53e08c804510ea) (w 0xf5432c81d50705 0x1140a788f3003e 0x11bc41f88de829f 0x196419687430c12)) (q (w 0x294449f865f1716 0x7c1a489910e42 0x101c0a788ed10ea 0x1c146c74151808a) (w 0xf540148389111a 0x91643a801f0692 0x1d042378ebd11bd 0x5540308ddd0aea))) (q (q (w 0x290c0d282a10226 0x24ac16088c910aa 0x294438d8a2d12a2 0x264439189bd0e42) (w 0xff621989b6853f 0x1ec04b8a7f11bd 0x5445028c47053e 0x223446581c71026)) (q (w 0x7c1a4887511e2 0x53c476824511e6 0xa40228119105e 0x20bc12288f300b2) (w 0x7c1ea80450232 0x197c12e8dba808b 0xf0400f8e2304fe 0x393c0148045116e)))) (q (q (q (w 0x21d43ea82c30336 0x4666948dba80b3 0xb0c37f84b91d29 0x23dc3ea8e4f0bc2) (w 0x398a0a7c37f03a6 0x1ab45fb81a7097a 0x3d3c46f870f02aa 0x31402c89ed067a)) (q (w 0x197c4798219029e 0x21d4478888d1196 0x22dc1e0801f0692 0x53e0cd8029008a) (w 0x2abc3358d1d07f9 0x25c46f8cf708de 0x54643a802900f6 0x251c53d81d911d9))) (q (q (w 0xb240d386210da6 0xd2444688f702a2 0xf0400f814f11ea 0x1fe40148045116e) (w 0x1660cd80c500b2 0xdf41bb826b1c01 0x53c6dd88f100b2 0x11445b83c1003e)) (q (w 0x4644d940598052 0x53c02c837f06ea 0x11445b83c1003e 0x6f445b40598052) (w 0x46602c882f008a 0x7044768d330fa9 0xd2432f88f3038a 0xbc20a7c8f70ff2))))) (q (q (q (q (w 0x23b40a38d510c12 0xf040e087d5038a 0x1fe400f814f11ee 0x1644178e550232) (w 0x21d402288b70052 0x35141358dba80b3 0xddc42b80290782 0xa3c737411986fa)) (q (w 0xdf41bb88570232 0x11445b83c100b2 0x398a00fc01f0052 0xc3c3504045894e) (w 0x19cc3d6893f07b6 0x16616682c70f4e 0x1642e68e8f0d69 0x1c842f0892914a2))) (q (q (w 0x9c47b18a8b0e36 0x232c19c833d01c2 0x23bc42a838911e6 0x46638d887280b3) (w 0x166465805913c2 0x14ac2af8c3711d9 0x197c35e8058828f 0xa400f888d11ea)) (q (w 0x11b45104059916e 0x1e24300414f8c1a 0x3ea41e18e0c82a3 0x261c158824710ae) (w 0xa413887890c0e 0x125478488ec848b 0x118c122807b19e2 0x54430787890c0e)))) (q (q (q (w 0x232c138814f0ab2 0x1fe4501801f11e2 0x28b445b888d06a6 0x1e24660429f8052) (w 0x237c014801f04e2 0x21aa14fca03053e 0xac474d8e010452 0x2e0c72d80a90566)) (q (w 0x16942bc87d5094e 0x23b446f85a1132e 0x14ac2af8559028e 0xa400f88f11196) (w 0x24c405a8244828f 0x1d0c646864f136e 0x11bc0148cf7003e 0x1e1c48b42458c36))) (q (q (w 0x2e3c30c828318fa 0x12bc2d280e9088e 0x15ec2be824511be 0x232442a88ef0af2) (w 0x1d8c3c5834b06aa 0x22341a98059053e 0x23b44a48a03116e 0x204c14f8763003e)) (q (w 0x185c1448b0a80b3 0x275a074c2cf0966 0x9162d686910c9e 0xeb407488df0b0a) (w 0x7543ea82cf07ba 0x1c6c47888cb00b2 0xa7c3b181470f16 0x22dc44683530ff2)))))) (q (q (q (q (q (w 0x150447640599406 0xf741dc82870396 0x5f40e387d5059e 0xa7c38d878b00b2) (w 0xd4c1a8834b0ff2 0xe24446885511de 0x299202cc8b70052 0x3a64f0833904e2)) (q (w 0x22dc02c88cb0231 0x261a08cc029003e 0x20bc12381a500f6 0x13ec0aa81751bea) (w 0xf141e182e910ae 0x2784074833904e2 0x223446581191256 0x16602c8029003e))) (q (q (w 0x2772074c2311cf5 0x3dca08cc4b919fa 0x232c02c801f077a 0x69441741478052) (w 0x6b473982b48513 0x17644c3429f82e2 0x1d8c4ee88ec87fb 0x1ec0d2892b0b0a)) (q (w 0x112e417857902aa 0x112c70683fd0c0d 0xb643ea8c9d053e 0x9c464088cb1a16) (w 0xa7c5528d86853f 0x32041d18acf15ca 0x16413881470782 0x382a02cc029003e)))) (q (q (q (w 0x294425986170c12 0x69473d86d511be 0x554032882f136e 0x32743ea8b791a2e) (w 0x282c16c88571902 0xab403d82b705aa 0x232c1388987077a 0xa400f82990712)) (q (w 0x1c220a3c059041e 0x2faa14fc6410c12 0x20bc7e381a518b6 0xf7438d8fc51256) (w 0x2e0c32b8acf075a 0x261c03d8147116e 0xa413882ad056e 0xff600f8059041e))) (q (q (w 0x181c345856d1901 0xff43c482710c02 0x20ba1fec029003e 0x5541d681a51f8a) (w 0x261c03d84fb0746 0x112e13882ad056e 0xeb462d8fc51f8d 0xab415b8987028e)) (q (w 0x164107802904e2 0x39e41734541803e 0x1944db82030a87 0x15046408c9d159e) (w 0x261c22586390a1a 0x1641078271055a 0x280c439871b1256 0x7c0a388b707fa))))) (q (q (q (q (w 0x150a225c0291196 0x1944db8203040e 0x51c6408c9d159e 0xa413882ad130e) (w 0x150e00f8059041e 0x6944db80b1105d 0x316c27d815500ca 0x164107898700f6)) (q (w 0x280c439871b1256 0x7c0a388b707fa 0x19ce2a180291196 0xa260aa816d0511) (w 0x19cc144854109f5 0x1ad4479865f0a86 0x294422586010c12 0x21cc38d87211256))) (q (q (w 0xadc1fe88f71406 0x9c44c382ad00f6 0x1641078147116e 0x7e4658029003e) (w 0x1292014c2f11a19 0x156433f40598bb6 0xf1c0b58bf6828f 0x69c0898ddc8513)) (q (w 0x1adc75f43fd834a 0x15060208aae8897 0x3eda2a1c1751b4d 0x2ae444a4673810e) (w 0x187c61a46b39132 0x1ade3a7851709ea 0x12a625684a90e65 0x261c27d803d195d)))) (q (q (q (w 0x1af632f8e10895b 0x1be0378afb027d 0x4d409781411085 0x197c54a413f8cc2) (w 0x12b236fc26f0282 0xfc55747059112 0x2dc3aeca250e13 0x17746cb8d748f0f)) (q (w 0x275c50347a78cb2 0x1a0444b865709c6 0x2b4c3a884d50a2e 0x224c4428bb50e36) (w 0xcc23fcc01f1112 0x3eac07e862f0c76 0xf942438a590ae2 0xf8c0e281bd19fe))) (q (q (w 0x104421880d50ff2 0x2abc6b589231016 0xadc441846f02ca 0x2444982b3130e) (w 0x2dc2a080b70f0e 0x32242ed82b48a83 0x150405b8aaf016e 0x9cc0b788428bb7)) (q (w 0x224c6d385410bb6 0x1ed22a0c0b71112 0x25c22edc1bf1e8a 0x1bc54a47878b0a) (w 0x210c0b981b3037e 0x1be44186bd0f0e 0x1bc64886df143d 0x1c12037c7871086))))))) (q (q (q (q (q (q (w 0x17ec5814705800e 0x161444b85750ae6 0xad438288830d02 0x1be03781b3007a) (w 0x195c6eb8f450d65 0x251c44b86610cbe 0xb3c5da871f0d02 0x6fc40588851106)) (q (w 0x5d40e281c30f92 0x1c160d6806f80de 0x1d4424c8a5f0a2d 0x176c6eb871b145a) (w 0x105c34088970cae 0x71444281bf112a 0x1ec44586bd003e 0x176c289831c8bb7))) (q (q (w 0x176e2c28572863b 0x176c35ec0fb09f5 0x210c382831d1106 0x202c03780ab0162) (w 0x3eaa037c1b90a82 0x5d42bb85750a06 0x3394441846300f6 0x186c51686810926)) (q (w 0x26ea18ec4170a26 0x134450c80b10d7a 0xa640ba8a9d0282 0x220a281c7ed0c36) (w 0x15e428186bd8d02 0x12c418e87630b46 0x22543f681bb0f92 0x15044458c391882)))) (q (q (q (w 0x326a281c06f111e 0x30bc44283dd056e 0x14345ff83ad0786 0x196430d82711902) (w 0x220c0ba86811106 0x22543b6893f0d02 0x140c2d28763063a 0x222c037888f0962)) (q (w 0x504256431d8a82 0x29435e81751432 0x186c444831d0f92 0x6cc3408280863b) (w 0x2c418e801f026a 0x15e42748a9c8503 0x16f42318ad6895b 0x12b42d18763145a))) (q (q (w 0x1ec4dc80a50f92 0x50409f88430366 0xa0434088831922 0xa6430d831d003e) (w 0x1bc44785411116 0x281c5ba888e827f 0x105c03786610cae 0x222c44b865f112a)) (q (w 0x12bc09f8a8d0a82 0x1bc44785411116 0x1bc257888e8503 0x313218ec5411116) (w 0x38c28b83fb09b2 0x16943b18a2d0ea2 0xa0418e84ad882e 0x197c32b8895140e))))) (q (q (q (q (w 0x4fc44b8a8d0cc2 0x1504445806f111e 0x3d4a037c841110e 0xf741ed82c50596) (w 0x169435c8766827f 0x152c6fd4281818e 0x15cc3d083a4858b 0xb2e2c283c1163a)) (q (w 0xf6a18ec65d035d 0xd5444d44d9925e 0x3de444b4503915e 0x2f0c13a8c608a83) (w 0x159e2b3858e8e0b 0x18bc1d286890ae5 0x18c434746898c62 0x10b621685dc8f0f))) (q (q (w 0x1e863df835b0fc1 0x18e470585f91895 0x1aac41f462d8c5a 0xf741c789888d57) (w 0x7e23fcc93f13fe 0x45c6144813875e 0x11cc139860690ab 0x21d60e6881888e7)) (q (w 0x22364d18391151d 0xe5c465ca3107b9 0x23c604b888d071e 0x2e0401d8c8d03f5) (w 0x24be5aa8d6b08de 0xd4404682610345 0x12541c883b1075e 0x1b6451683dd07be)))) (q (q (q (w 0x185c3ca878b127e 0xebe16088f084c3 0x3dd202bc46f00ad 0xb0444681a5071e) (w 0x21c0e687de911b 0x24c67d1861691e3 0x103a2aac5130aa9 0x252648488d916a6)) (q (w 0x200c6c581091411 0x3e147df86d492e3 0x21c0e588030212 0x16424dcc0470fbe) (w 0x24c22c8cc7508de 0x35543ef82cf010e 0x230458a83af10fe 0x17ec1e683cf115a))) (q (q (w 0x1a4414488d10c12 0x11bc47484630d1a 0x11bc47484af0513 0x31d427287710a0a) (w 0x165c023859111fe 0x31d423a890911b2 0x15ca1d7c9091292 0x26ee46c89090b2e)) (q (w 0x31c434a828f0a15 0x183c28549ed878e 0x1aac71c4a038d2a 0x2c411382b48d57) (w 0x17ec355887f1413 0x230458a868d0c12 0xeb41e683cf07a2 0x27b423788e91406)))))) (q (q (q (q (q (w 0x164447f85070ee2 0x334c2048995008e 0x252428283af1072 0x236448485971376) (w 0x26ec1d78839020a 0xebe2c68dde820b 0x323458286651905 0x15d43d9858d0ae2)) (q (w 0x2c143d943cf8b1a 0x16342ba8c8d0ae2 0x16464e484a487a3 0x2d324a4c04f02a5) (w 0x184c4018795020e 0x164447484db1292 0x1a4432a8db90652 0x63c293865b151a))) (q (q (w 0x17fc21586090322 0x11c4ef8aa509fe 0x15d40aa8cd31072 0x23442898c8d0ee2) (w 0x16342b883d109c2 0x63e1e88665079e 0x73447f85bd0fbd 0x2bf446081d111e2)) (q (w 0x1aa44e1833b071a 0xd6c0d186d30daa 0x10ac24243cf820e 0xf3c40181290a52) (w 0x20e43328a8b151a 0x11c0aa81650ade 0xf3e28984630b1a 0xac415b826119f1)))) (q (q (q (w 0x20e4043809710fe 0x28b424a807b0366 0x136c6dc86130f16 0x2a3419686090bf6) (w 0x218433285270cb6 0x11c456890711ae 0x11bc47484630b1a 0xf3c09184e10a26)) (q (w 0x11bc474846d115a 0x13a40914261831e 0x986130877102ce 0x3b346c58d250b79) (w 0x23fc0db81b50fbe 0x23a47d581b900f6 0x48c082840711ea 0x169432e8d8c820b))) (q (q (w 0x28b436c87630a82 0x23fc47a84950e96 0x23fc0e38970879f 0x21c1e743d1839e) (w 0x16341e887df1372 0x48c26a88f511d2 0x11bc13081051072 0x11c26d818f08c6)) (q (w 0x63c23788e90b1a 0xf3e2c684da820b 0x225c1e8c4171f59 0x121632c865d121e) (w 0xad4487822f112d 0x25e42fd8417022e 0x12146c6832d169e 0x1f7c43f81cf11fe))))) (q (q (q (q (w 0x1d1c339807b012e 0x118c2c68047079e 0x101c47a846f11d2 0x2c541138b08879f) (w 0x25c32987df10fe 0x3ee4144867300f6 0x234423788e908c6 0x16344ef8909081e)) (q (w 0x1dc41e784db08da 0x5940b3856f1072 0x23a4130810502aa 0x1634023818f08de) (w 0x73c2578e44808f 0x4142598f1c820b 0x295c2da8742820b 0x3ec20c7c40908da))) (q (q (w 0x4144508c67125e 0x22a40c7840f094e 0x15d2082c58d13be 0x103c2378c670f66) (w 0x16344ef88a9031e 0x13240e78d8084c3 0x277c454818f081e 0x1bda144c2610b1a)) (q (w 0xd944ab43cf8a0a 0xf3a242cf011dee 0x314434643cf8b1a 0xeb42c683cf0b23) (w 0x14221e7c2b7136a 0x22a40c7840f0322 0x42a284c58d13be 0x18242fd86ab1c0a)))) (q (q (q (w 0x1414272868d108e 0x39140c881230aea 0x32d41e785090b5a 0x63c20783ad136a) (w 0x4142c689df1152 0x1a0414482611142 0x3b947dc4289808e 0x22a44ef8c010216)) (q (w 0xad408543cf9142 0x24c403d80970a13 0x17ec1e782b7048e 0x2b4c58a8ef508c6) (w 0x194c304816502ce 0x1a443498bf70a0a 0x41413088a10512 0x277c468818f081e))) (q (q (w 0x11c34088a90b1a 0x98657e8882820b 0x24144c65b09d9 0x3a8c13043cf880e) (w 0x1bde32e888284c3 0x156475247b395fa 0x3d43d98f0100a6 0x65419683cf03f6)) (q (w 0x101c20288a913be 0x32d44da83ad020a 0x1a042c681910246 0x3bc0a94195808e) (w 0xe0432d84ed01ea 0x101c20280530ab2 0xbcc73581a681df 0xd4c38d8ae11256)))))))) (q (q (q (q (q (w 0xf3e3408e3b020e 0xcb40778f010dee 0x1a04422889d1152 0x213c5de47b3880e) (w 0x213e78a8f011dee 0x277c0be87b30329 0x32d44da83ad020a 0x15d423788a10246)) (q (w 0x11c340858d0322 0xa262038288832b 0x391420b8e9716bd 0x6e44558883036e) (w 0x13a472986590cba 0x2284203832d0512 0x6d4780857508de 0x64409181951dea))) (q (q (w 0x16340238681020a 0xa260b2850a832b 0x22840e384af0909 0x15d40cc846f00ee) (w 0x121478a450b9e2a 0x16340ca8692890b 0x2df40e38f1c832b 0x363409481528f67)) (q (w 0x11545d348f18a56 0x40c450894908de 0x228222ac9790f66 0x115425384af1d02) (w 0x5544e5804f11e2 0xa2477a859b0a16 0x72444d4455880a 0x23440e58e4508aa)))) (q (q (q (w 0x190402386810b1a 0xcbc19481950d0e 0x115608284070caa 0x1ec3d9c46f1245) (w 0x12bc0d288a111e3 0xd9424281550c22 0x3c0477b8f150a16 0x121620282891dea)) (q (w 0x220c78e835b1bd5 0x121444d81af039a 0x190402386811dee 0x1a1c32a832f1e2a) (w 0x41420388d1032a 0x6be22a8f010b1a 0x2d9477086651145 0x1c6c38f892b128e))) (q (q (w 0x6641b283df02aa 0x3c7403b889b059e 0x6bc72281cf03a2 0xa2477a84551e02) (w 0x101478a8655065e 0x1634082840711a2 0x1a1c32080470d02 0x167c4414077832a)) (q (w 0x6e432e88a11dea 0x16344ef855b048a 0x22aa0ccc4051152 0x394c5ea84170cb2) (w 0x39142578f010cb6 0x41434380770332 0x6be0238681032a 0x916203846f1c95))))) (q (q (q (q (w 0x163412281af1141 0x11c340810500ee 0xa2407f8122835f 0x10140d78ef502ca) (w 0x1634082840711a2 0x1dc32881950d0e 0x394c1e88ef481ff 0x196c0b288ab1106)) (q (w 0x3bc2b986590cba 0x91445084af01fe 0x194458a81991c8a 0x22a44ef868700ee) (w 0x6542c6810511a2 0x108403bc0470d02 0x104458388aa81ff 0x1e3c5a785df0bc2))) (q (q (w 0x133c7be4199895e 0xab40218d550be2 0x89c094842b0cca 0x14ac6c684e9108e) (w 0x2284355810b0332 0x11bc2fd85f71e2a 0x48c2ba80ef08c6 0x14c0e58e450322)) (q (w 0x3fc1d689b5196a 0x414454858d13be 0x11c34081950c12 0x29e423e857e8333) (w 0x229c77b8be9109e 0x1c7c4a38681113a 0x3c0478a836507b6 0x16b41678cd6835f)))) (q (q (q (w 0x39140e7854b1e3a 0xf6c3908a51035e 0x5f432d8f1506ca 0x220a0d7cf010876) (w 0x24ac7518b65079e 0x1ec772871b0216 0x211444e89b107ba 0x91634088a10336)) (q (w 0x227403d8e6b04c1 0x38ec37b4261908a 0x24ac376871b1e2a 0x7ec06c8261034e) (w 0xadc160810b0556 0x22847c38f1d048a 0x1d0c70c846f0bf6 0x26d465a81af1ca6))) (q (w 0x16344ef817d075a 0x6543048105080e 0x3c040cd80470d02 0x1dc2c686910332) (w 0xef 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,68915929865478614002499726),(10,1026919682631073939),(12,44131105699797614385815567),(15,14362787926),(16,1188999232510689289),(20,1117025764334076089),(21,55500177711872396021237740444133351438),(22,122406174417886809864421391),(34,13892198415),(35,1089973374942265458),(40,1117019163707097185),(43,1026944973747536011),(44,1040445326933418126),(55,100067303481398),(56,16616688715103144019930474951534026758),(57,15168282794),(58,55663450762543770446218016034564218894),(59,1089973374942265375),(95,927837191354318991),(96,963876435344416913),(98,963870386419859479),(109,86448526675474818955157523),(113,68623707732133345900019043124610875426),(114,282270278373146871828672757766),(116,1040445325121503367),(119,616567287988871729611703394457),(127,1089974476400205962),(133,1425454),(140,111234162781671314526961681),(141,8928940288138948984946),(142,65288746528713412862705809),(145,14094147738),(147,6789226075724599992455),(149,479134189942218015848361882102121757949981),(150,2398346971951317467174),(157,238048629948463),(158,1026919683100868776),(159,960738189015586725194300145681),(160,8929066404873044705419),(163,616567892599432052358900023449),(167,13758849199),(168,16712040618),(176,163425615864559321056148537350),(180,842273747041992851),(195,8376882779706391007930357639594050),(197,25942769225122153660684405521167855167062856146970),(199,16242147533),(202,1090000864679272586),(203,842273747377537171),(207,14508844000472308809646094),(246,873790146729820294),(247,873792345753075846),(248,873796743799586950),(249,124804368777350),(252,14905419600110310195234),(253,873791246241448070),(254,873793445264703622),(255,873797843311214726),(262,107214464712872),(265,2089335797133173826439968242941962),(269,68311208714765065155330182),(271,7932924206644854997131),(272,10847144907794660253702),(273,10847144912192706764806),(274,136354273886236),(281,1035927981531660455),(282,1035927981128999046),(283,1035927981531652230),(286,932325396946477086),(288,8782530966338704686193726175043598),(298,1121515068297052238),(303,564557181948514960797456326795),(305,1342104577746755594),(308,105565600014400),(315,106115153797167),(317,3033037474736217297269997036726999103628779534),(319,1771099123350428106766),(320,29319698112926089977380876),(322,297137347494716231541116469282),(330,102816753836205),(331,130302598029450),(333,3288653839),(335,931042139757982528364947710013),(343,1072108970797933207916078424086),(354,9150598491436939403458),(356,2066283061724846432270),(357,1117016415599550618),(367,864792845160399020),(369,105564995960976),(370,6789194545579405934697),(376,15839207605),(378,282280554095039643588122443794),(379,11289920815357093109778),(384,15168037003),(385,1094477525197996179),(386,6774572421017909044438524787998786),(387,1089971177462849682),(388,74961665921321318558793817),(392,222109201236019),(394,1013409982387240984),(395,7626485626920758319577906935300162),(398,1581239),(406,1117025764334338260),(416,8486466157489234174016),(417,68915671611061580860604555),(418,9150593984536695742522),(435,9150427321111833264248),(437,614085965161266737853063626782),(438,136351925076083),(439,9150548933144977547322),(440,7453178213453494149142),(441,15167496267),(449,1116998273120780440),(451,1116994424628682904),(461,851278747542053002),(471,13557522589),(476,247606446115881701997610811420),(478,873804443132747949),(479,106115422896285),(485,136355683770541),(510,1012721392766761445256419581966),(527,9150427318912206028920),(529,12027736550504451858438),(534,8560329705973458714759),(535,1040449725315760270),(538,963883583378350214),(539,1035941177416278150),(540,8744783628215627874498),(549,80095025335184220712615965),(551,14564319433),(557,136355079987368),(563,181424519471114),(564,8412728726839155613899),(565,13893214378),(569,124258706907275),(576,1116992773347090489),(579,8265136754352538648718),(582,134700644655253),(591,1441218405574451217),(596,15052993570294656000066),(597,436896997912944662),(598,18943588268311194510422012578941386775),(605,1035951623716331725),(606,8412670175645416308881),(610,8412728724089973784721),(613,1008923428546789520),(615,123159329751184),(616,716156463526002742),(619,19109680895795185690677187267669344262),(620,2398346976348290105366),(621,8929215042348351365199),(622,14362820694),(623,1522279351851835410),(630,1089988771796639890),(636,113652751966364216383176756),(637,102816284008602),(639,8929242063402266329202),(641,9150449853946866901047),(644,93469629595694),(646,136355683721389),(658,995406580874035354),(672,86447125146319662665621518),(673,8412647649399599784078),(675,9187505488733838868674),(676,8412692696941886718105),(679,465561775549399984620713495498123246845983),(682,968336594128019479),(684,9187505488733100589209),(685,9187505493132019597506),(689,1117015867454570701),(690,1117015867454570648),(691,14362828957),(703,30226576963107594317611036),(704,123709354033359),(705,1089994819244777677),(711,133055269789853),(712,9003001943873110376496),(713,1026944424931295426),(715,1026942224498704541),(716,1445699466153246734),(718,117570471175457090184601610),(723,36573806509521463998349329),(728,23757471843),(730,1859799),(734,12322861933837510909966),(736,136355079848104),(749,15101214874),(756,1089987120515678387),(759,136355080093896),(761,128108541313192),(762,1049465170907709608),(773,4021809089018348453932),(776,10588976087196414517304),(782,13208395741161340067878),(785,93696068076206599713513494),(786,13208386727914704101446),(790,133605898068155),(803,1675403390463148084),(805,193520556802127),(825,2951834876848101343249),(833,26106282042),(836,134706483388570),(843,14351864145614343323654),(844,8486466158039661658246),(845,113262180851790),(846,14647012050793696149510),(847,14315123789751604543522),(848,2312442300355490579888528234397714),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,3449143),(853,3984933612520189952047),(854,3514655),(855,3547451),(856,1860017436120989718),(857,113648177664763678119362614),(858,1657391190574424112),(859,15054083459546891345990),(860,3481873),(861,3514641),(862,102266796138550),(863,114363102126219),(864,4624921765511848535971321275908232),(865,3449113),(866,3514649),(867,3547417),(868,1292558934397468686),(869,3416349),(870,3547421),(871,113652604838271838107336760),(875,9150593972441799458873),(876,3547423),(877,14647165183078376472610),(878,14794739135668052885538),(879,56523997470041351514079371),(880,26576044090),(881,26844479546),(882,436897547668733966),(883,3186983),(884,7416487435122425118868),(886,10589421956753596620825),(887,3186987),(890,8338919224295212269702),(893,3481903),(895,3837283081693209870350),(896,968374535870169230),(898,73146911988711186133827723),(899,1589801458478759958),(900,113809588076679),(901,16624574910307145563291670),(902,11142189240628413808657),(904,3547447),(905,1441218405574606903),(906,13872496542762075086873),(907,26296165934664916056399889),(908,80273610948675),(914,468418346074177584),(915,3187043),(916,7315628093),(917,27381350458),(918,14647165200672710262850),(919,3187015),(920,14942313105852063088706),(921,15052993570294320398402),(922,3252579),(923,9150404801458388541468),(924,932341341543014539),(925,3187019),(927,3318091),(929,1089992070465749194),(931,2951834876848101343246),(932,3514703),(934,3318099),(936,3383639),(937,3449175),(939,3514711),(941,86445280471873255691771918),(942,7637740263872054542471),(943,12323911273100780077126),(944,711649014735487006),(948,3023201),(949,11806461178466844139537),(951,1035908187906162790),(952,1089951383434608754),(953,1116972981198831736),(956,7084401006901038776476),(957,3449191),(958,1400676665629884454),(961,58639654547857848767987850),(963,133606502006963),(964,2040035),(967,486445940870938703),(968,1859767),(971,3383667),(973,599221013984257034767646842902),(974,1616849446132883526),(975,3579082725447916797974),(976,9150269686871960772624),(978,10588822942266880737311),(979,69823804952427337073606798),(980,136905506914492),(983,15838961803),(984,15235178663),(985,13893181582),(986,1441187618846343197),(987,176478864670768),(988,486432744583692336),(989,86444025931174699101011982),(990,1035929631336022183),(994,4464634531228745654297),(995,990907379427532979),(1000,2914918868503522131982),(1005,126456320385126),(1012,684627416971264024),(1020,130870020295329207393058863),(1028,133055336300646),(1033,1000285777286429109445917474850),(1039,133604220297363),(1040,113813211979918),(1050,810742502202261534),(1054,1585333595798167632),(1055,13577290080341602082863),(1057,819735405792378934),(1059,837749804301860922),(1061,864771402066083904),(1062,846779546229530781),(1065,927821796849270862),(1066,8929264525865199591447),(1067,963869287847886934),(1069,1008886590141939808),(1071,8929188004810353401995),(1073,1734183115005848895502),(1075,4464575984982204809263),(1077,1035945575999725773),(1081,11806790008317904691256),(1082,1089977222427459612),(1084,113808983597127),(1085,106115490054193),(1086,1657391190238691376),(1088,8929156479064548163719),(1094,2398342467800860409870),(1125,2398346971950243594254),(1144,13893181455),(1154,1013427028039540891),(1162,31435871731116696058331150),(1163,200118431744044),(1164,105564794388529),(1165,1504255607157899334),(1166,9003029045194998112411),(1167,391234996059901507758966824990),(1168,1026942225639678146),(1169,113813011112078),(1170,111228259737975696661471312),(1171,1360112928807968785),(1172,3383655),(1173,3383583),(1174,2629919),(1175,990906281123922089),(1176,3984857051327128535054),(1177,1117019166458323040),(1178,9150621011629736509529),(1179,4464580488031405129753),(1180,6420237140058287759494),(1181,103366643605651),(1182,194068164837424),(1183,3547457),(1184,74962330067183108582080706),(1185,2941215),(1186,2398328957551734112270),(1187,3449209),(1188,65289410679054060817121415),(1189,1445722008624889912),(1190,4464634542775027302448),(1191,3579082729848245289008),(1192,3383599),(1193,4464634536726975152184),(1194,4464575989930946658329),(1195,4464634536726706651192),(1196,1693419988130259032),(1197,2892063),(1198,3579082724899234766870),(1199,1099003668505141442),(1200,864790646137094288),(1201,113810125013131),(1202,7896044216647773003834),(1203,3984965150913935835206),(1204,157786428866640),(1205,194070782279728),(1206,1035907085978312785),(1207,711647912471961630),(1209,1292599620019126359),(1210,4464634531777360625712),(1211,3481959),(1212,3579064711049407315990),(1213,14765670607),(1214,1933507),(1215,133605428486346),(1216,3023183),(1217,13614057440757258764296),(1218,32946918275615548856664098),(1219,102816082608270),(1220,11142297321521979711530),(1221,1103515515208040650),(1222,3023151),(1223,1094478076094898346),(1224,175926222979119),(1225,5350195369497797992497),(1226,8412634141899722317971),(1227,193520556769297),(1228,15200662105623265550384),(1229,8965991420966902775942),(1230,11437526296992653131814),(1231,1288077325875011598),(1232,8486430102296889712670),(1233,1771099123350428139534),(1234,1089994814613504030),(1235,16375980203),(1236,121508920557632),(1237,292764765259087886),(1238,1035945575462789254),(1239,1771099121151404851214),(1240,2398346971950243561486),(1241,869297544836251801),(1242,103914385440826),(1243,963850593868234838),(1246,3514721),(1247,3579082724900442931247),(1248,29319845686888028321480733),(1249,3481935),(1250,24181431311148993462222862),(1251,157786428899408),(1254,8412728729037776216258),(1255,1040449725315760209),(1256,68916704772862491877720218),(1257,8264857495984155508782),(1258,11437814539463432650783),(1259,8412728724089973891266),(1260,8301989711202151415872),(1261,878304192523108507),(1262,193520556802065),(1263,1802435),(1264,3383607),(1265,36574286156372784414244886),(1266,4464634531777360658488),(1267,2629943),(1268,2398324453952576495638),(1269,1292563332980850710),(1271,1876188),(1272,1292580927314640918),(1273,3247018808625449877526),(1274,3088727),(1275,1771099121151404851217),(1276,18438295717155610424459286),(1277,827042477460455760500823244872),(1278,7896026205551691227270),(1279,3547439),(1280,2810191),(1282,125359158264002),(1283,9150593984536427307062),(1284,788223404620898439),(1286,15101214922),(1287,14315123807345938333762),(1288,869297544769192109),(1289,1876156),(1290,106115422896282),(1291,8412584595156056244392),(1292,102815008735374),(1293,7084265876919165763648),(1294,102816149790886),(1295,842269348257251467),(1296,129755929600175),(1297,3579082725451138383886),(1298,932341340804694166),(1299,1013416029231235096),(1300,1860019085119840278),(1301,2398346971951317434382),(1302,3383631),(1303,2892111),(1305,2744607),(1306,3247018808625449869326),(1307,2941271),(1308,1008927826458574990),(1309,1040432130981970062),(1310,8486340029205837258813),(1311,8929061886975671803965),(1312,1612355193964904486),(1313,2398328957551734079502),(1314,4464634540575601393744),(1315,116560246309013),(1316,842269899086766219),(1317,96768768483467),(1318,8486340030308973068315),(1319,133053792387131),(1320,3481969),(1321,355825054573084689),(1322,468427693466451985),(1323,1851597),(1324,123159598211216),(1325,1040445877024571527),(1326,1441187618644942865),(1328,188022327369750),(1329,8412683687543608795336),(1331,103366642786347),(1332,968387732895285383),(1333,15101034613),(1334,7651246166),(1335,12550758446),(1336,102816753819802),(1337,16624574905800796888285198),(1338,2028404386284037923462673126735878),(1339,355822855549829137),(1341,13872496542762679066649),(1342,9150593954294085918775),(1344,8053899350),(1345,16710942806),(1346,136905438937174),(1347,16711041110),(1348,136355750281302),(1349,8053997654),(1350,7651115062),(1351,2398346971951317467150),(1352,963884130382315659),(1353,936862533691826311),(1355,1116976274834137143),(1356,4464575989931013759001),(1357,14094557277),(1358,120960373448863),(1359,113257751429198),(1360,87421509361679),(1361,13208332681418425950255),(1362,16242229475),(1363,16376365165),(1364,15167873163),(1365,15167996013),(1366,15167496235),(1367,13893157006),(1368,15167774859),(1369,36572404372303933834919974),(1370,96768164479022),(1371,13577348630436500594705),(1372,1693419987257720888),(1373,14764908653),(1374,932356185352691847),(1375,102816149790862),(1376,202864257859632),(1377,14765482157),(1378,247607957310063223079140941863),(1379,7084261359569871495198),(1380,16710811702),(1381,124259646652605),(1382,129757137608891),(1383,8929070911221921120426),(1384,67707778930728215499636878),(1385,1026936177319018690),(1386,3984965130019792044046),(1387,118211057238163),(1388,118211057508499),(1389,532376786257236973942259982479),(1390,1117027414004408500),(1391,2398324455052692103190),(1392,2398346976349900914710),(1393,68916704763853643288092819),(1394,14765433011),(1395,1360122824748253222),(1396,120960373448851),(1397,8412683686994054299790),(1398,15839494325),(1399,103915594293390),(1400,96218677321870),(1401,14764630043),(1402,8412683685344451289230),(1403,7852630109),(1404,118211057238167),(1406,2398346975798534291481),(1407,133605428469962),(1408,486442091975933969),(1410,1103514963975757970),(1414,14764843069),(1415,7158129427602614665262),(1416,8929151952371149299727),(1417,102816283967647),(1418,1089973376486047912),(1419,1597594),(1420,1103501219409182857),(1421,14094557338),(1422,134155184119995),(1423,1121517267790078139),(1424,202326045761616),(1425,1661876646850478150),(1426,1116998270905163831),(1427,950371132476932238),(1428,133605092835482),(1429,15101173914),(1430,8412728729038313152706),(1431,15101214925),(1432,936862535503962271),(1433,130306893562027),(1434,8412728726839155589314),(1435,7084401006900703273116),(1436,13872496542762007986201),(1437,1072112596985051201050039861270),(1438,1089988771125354635),(1439,31435871654542306642878486),(1440,96218408665227),(1441,14094393483),(1442,932356186829086879),(1443,1094477526070542490),(1444,1117025764334338265),(1445,120960843423946),(1447,3579064711052628934726),(1448,134155184070837),(1449,1679514),(1450,13960339654),(1451,1585320401323089945),(1452,16376406204),(1453,6715263390866586460175),(1454,6715398548333900587023),(1455,3579060207452397428761),(1456,3247018815222519644182),(1457,1288077325875011610),(1458,1288077324264357913),(1459,2066283061724846407694),(1460,96218408804491),(1461,58034047809302028981575737),(1462,103366643826847),(1463,1022432576684834975),(1464,468427693466714160),(1465,3579082729849184927758),(1466,3579064714900986707990),(1467,8412728726838417309849),(1469,3579064711049407315982),(1470,3579064710499651502097),(1471,1288061931101593622),(1472,120960239394955),(1473,136903963140277),(1474,15168299213),(1475,599232500144886186170731347990),(1476,1292563883072307222),(1478,4464503924087350042638),(1479,1657384043480358991),(1480,3247018808627060531226),(1481,1094477526070411403),(1482,1585333595798102089),(1483,3984965147614998364240),(1484,238054669541398),(1485,1288059732078313497),(1486,13209463093723271061574),(1487,29319698144468883112124441),(1488,1090001416717254861),(1489,36573991003987097997140038),(1491,114363102478471),(1492,3984965147614125834310),(1493,13556752411),(1494,3247018815222519644185),(1495,289712427268365160154757873716),(1496,1612355193965133894),(1497,120960708993171),(1498,1441187618846277661),(1499,136905507045596),(1500,133606166577322),(1501,103366643761311),(1502,1441218405574606873),(1503,193528073035864),(1504,7464226346766851400811507423445058),(1505,102816283877515),(1506,436899746692022342),(1507,184174707966032),(1508,3579082725451138416654),(1509,3579082724901046706193),(1510,7489814993672769626129),(1511,2951834874649078087697),(1512,1657384043480096815),(1513,193528878342224),(1514,3579060207452397232153),(1515,11437373169657520209951),(1516,886420685468344603951529517154),(1517,4464575989931013840921),(1518,133056008208589),(1519,4464580488581832212536),(1520,4464580488581832212505),(1521,34458075586175828362805306),(1522,12322888965331752706122),(1523,8486479672687237652682),(1524,4464548965583463874585),(1526,1288072926217846801),(1527,1441187618577834009),(1528,102816082632846),(1529,3984965138268276998214),(1530,15168258157),(1531,14295728282),(1532,12618009843415447429145),(1533,13577817069120519995481),(1534,2914878328411368275999),(1535,106115422830746),(1536,7158129430352400441490),(1537,3209985700644520189978),(1538,1585333595798208537),(1539,15201107975181051633720),(1540,12655457293009133510712),(1541,12618036865563303231567),(1542,14765645978),(1543,120959836577951),(1544,127243907144476693860114454),(1545,544730190538629478712951111702),(1546,7626953570371634206016490371997718),(1547,113813011087375),(1548,14564368591),(1549,10552528515885177233433),(1550,115462278439071),(1551,13892698183),(1552,851283146058317978),(1553,8412733227689466986690),(1554,1017924578943811722),(1555,102816485294234),(1557,9187541523577433555138),(1558,14764630091),(1559,819754099772031030),(1560,1504253408134668358),(1561,8296332496021207130562548075782162),(1563,193520556769359),(1565,9150512907648506642489),(1566,36573585126071831024336951),(1567,12618090908758831423510),(1568,819708464468508697),(1569,1860102650487038022),(1570,14765252747),(1571,14765482123),(1572,13893156879),(1573,106115422896298),(1575,136355885252787),(1576,1067397096514486320),(1577,995407130697097394),(1578,134706483789994),(1579,12618099930801560543254),(1580,9003002003797500764208),(1581,1089975025887764626),(1582,103366643826845),(1583,1657448921243123792),(1585,8929066404872709161106),(1586,73148756757709544305672338),(1587,16443416783),(1588,1089992070465708237),(1589,16376406077),(1590,569517707961641409315949715604),(1591,136355885244596),(1592,12550750365),(1593,129757137559709),(1594,1026931779137937562),(1595,1040445877025063113),(1596,1040428282691068039),(1597,9150648031032437604531),(1598,15089887047994768236578),(1599,240186967199489090452912824335),(1600,103366643802266),(1602,87421443268750),(1603,932356186829086859),(1604,8486322025257252274310),(1605,896312544523829383),(1606,14765605011),(1607,1094478076094881962),(1609,3579064711052628934670),(1610,932341891634348177),(1611,109413622153383),(1612,7637771781922016583734),(1613,1040428282691272873),(1614,103366643761299),(1615,15975240682192081371148),(1616,1026944424662982850),(1617,1026936177184751770),(1618,1103514961828012178),(1619,1914140903716028464),(1620,1950152650117210126),(1621,118208171499662),(1622,68917073743777711762563266),(1623,873796744135131270),(1624,1661894790738673720),(1625,136905438937190),(1626,103915124400186),(1627,7158124910807975280774),(1628,113812541137055),(1629,73147133372170714242826386),(1630,968361341193633816),(1632,15168299178),(1633,837748699420827695),(1634,6973639411135840378894),(1635,11031603344631304355874),(1636,1445686270402904102),(1637,202325776760880),(1638,292766964282376206),(1639,56523849801464234482458638),(1640,116009148244110),(1641,13557293213),(1642,13556883499),(1644,1089992620221554834),(1645,8486511180284925698087),(1646,1017927327722881162),(1647,91281500304240864053772326),(1648,62266542610596733110403098),(1649,927828394320977935),(1650,12322888959833724805134),(1651,1657381842778980369),(1652,436897547668766734),(1653,12617969311018801094687),(1654,7600896314770914394139),(1655,3209985700644520189966),(1656,1504255607157899278),(1657,927847081589481519),(1658,7600923336362504347663),(1659,1089988771460898955),(1660,8929021365024385925136),(1661,1089970077414260850),(1663,8412584591307564245127),(1664,73147133340642768407642226),(1665,564559297937638673671957897362),(1666,837756402579759239),(1667,75264044855604722401665196),(1668,846779545692659851),(1670,1117025764334076084),(1671,864790096045736000),(1672,7084337941660231131200),(1673,972895730300797075),(1676,864791740279365696),(1677,7084391984856363483200),(1678,111063292403859),(1679,1094480267869478976),(1680,102816753819818),(1681,101716571013289),(1683,8929066404873380405418),(1685,96218878623886),(1686,15168135341),(1687,15168037037),(1688,842269349196808334),(1689,4464575989929402900497),(1690,3579082724901046591502),(1691,869296993334673424),(1692,788217355763310608),(1693,968370137823658119),(1694,9187505475537685807239),(1695,968383331963191431),(1696,73146948904731627220058258),(1697,4178656753193337445729113929236614),(1698,136905507045564),(1699,7600878270131204579382),(1700,8486321976872633163830),(1701,102816485359786),(1702,124258371461295),(1703,9003105606939358675099),(1704,4464598507927002882065),(1705,792729753027223687),(1706,788223404620783751),(1707,14765236363),(1708,13577348633185682464815),(1709,106115422945456),(1710,13578244911082636845104),(1711,1067450430144184464),(1712,136905036882101),(1713,1121502422638133417),(1714,120960373448861),(1715,255041945181199821217651351566),(1716,1445758840989155376),(1717,13960339598),(1718,869297544030929050),(1719,9150422813659485626426),(1720,83568655515672),(1721,9150404799260976144438),(1722,136355079921832),(1723,74959009283906837427200087),(1724,1008923974476701785),(1725,1117015863091470423),(1726,15101149331),(1727,5829855740962542395422),(1728,117112015798416),(1729,873790147602374790),(1730,1117015867252736089),(1732,468418346074177553),(1733,8929233021562488823895),(1734,9150675054829426393177),(1736,123709823844433),(1737,226506375299120),(1738,127004197142558),(1740,7932942225441410891910),(1741,238046347968526),(1742,31133418919791602235465750),(1743,58639839069350577686372486),(1744,134702725243055),(1745,927841585306673206),(1746,7600878300365559554063),(1747,1026934527514329230),(1748,74960522106096258035064984),(1749,123157785501792),(1750,12322888965331752706062),(1751,869281594937565214),(1752,1013427028308377744),(1753,864778549361115200),(1754,1008919575893114961),(1755,932341339932188702),(1756,1117025763930816617),(1757,8929070911222122463402),(1758,1116991675178483832),(1759,1035945575932084363),(1760,8412647649397385052299),(1761,129757540491419),(1762,129757473153211),(1763,15839535292),(1764,124806650757288),(1765,103366643826731),(1766,8412557571359201657000),(1767,1026919682631073959),(1768,1089984369185931345),(1769,12618117929806504124441),(1770,616567892525631574062749122728),(1771,9150548930945954291766),(1772,1693419988130259000),(1773,873801694353686703),(1774,123615100178952994481725446),(1775,120959836577949),(1776,788223404419457159),(1777,105562780344367),(1778,16617317549041412627748213487919570978),(1779,614087780690106756606738104456),(1780,12987516721075380150302),(1782,8929264529717450252377),(1783,711647909250457630),(1784,1612355193965133862),(1785,1040437628540108969),(1786,7158178970498392998043),(1787,5608458783280471924752),(1788,11437499272096421175318),(1790,7600743172038122463310),(1791,846779546028318867),(1792,1026919682631098536),(1793,1657384041869484049),(1794,792729753094529159),(1795,8486430115490425069607),(1796,837768498281513075),(1797,134156257861819),(1798,995407130697097386),(1799,133056343523430),(1801,133053390700598),(1802,963853886832238615),(1803,1008905284121591904),(1805,963870386016215063),(1806,810742502202146832),(1807,1035926881885814886),(1808,1089994817834729496),(1810,9150620988537844391975),(1811,1094476967924981783),(1812,12322780866295170981919),(1813,100949106358957323512569887),(1814,11437373169657520111647),(1815,3367548648892260790728930442054176270729756678),(1816,10551803352778528759833),(1817,931039112868091513011654033446),(1818,3837278587440035397649),(1819,4464575984982204735513),(1820,175926223011887),(1823,8265069139324829949967),(1824,2914801762269296582678),(1825,1288072927291629590),(1826,133055940870240),(1827,2398328957001978265617),(1828,797194314018463800),(1830,1288055334031802385),(1832,12550791325),(1833,133055269781590),(1836,91284893901607603404111910),(1838,69520134529876093897367686),(1839,123617129618052973334986786),(1840,120960172122269),(1844,114363102257297),(1846,14352026281799475060742),(1847,9187325328253854843050),(1848,15101190291),(1850,932341891634380939),(1851,14765645971),(1852,842269348726972551),(1853,932341341542989959),(1854,1504313882482171918),(1855,932345739992227975),(1856,13960339591),(1857,1950089428668399654),(1858,1292624905967648790),(1859,9003105580547723968659),(1861,15101264080),(1862,15839371434),(1864,1657381842779119633),(1865,767579348133044891700750114838),(1867,113259362132049),(1868,3210026235790281293849),(1870,11806790008310522642478),(1871,9150454359204419666040),(1872,10551929466763308425241),(1875,1013416031513165840),(1876,2914878330610391531537),(1878,9150404794861318774800),(1879,157787166998576),(1880,7600923328665922953231),(1881,3984933619667955097647),(1882,486445940870971471),(1883,31133418919791602235465802),(1884,7158160953350030549130),(1885,468427693735141424),(1887,123314123386407213708361757),(1888,4316911943906366947368),(1889,11843201539279130247199),(1890,26296534905579585715617823),(1891,1661864000654606384),(1892,927844337978490958),(1893,133054732910670),(1894,8929151952371149709393),(1895,113643491624268673533354039),(1896,13208332681419566997542),(1897,9150512902143969075257),(1898,74960116241692341310070841),(1899,105565599457344),(1901,932332544376094855),(1902,1089977222964330526),(1903,1288061931101593614),(1904,113648177664765879021682744),(1905,99517682008208),(1906,7600896314764337471503),(1907,914274157146095633),(1908,8744526850458294542350),(1909,111611772813446),(1910,1067478468093370536),(1912,102265185525790),(1913,9150512885652569923662),(1914,133053390503966),(1915,9150422813660022513722),(1916,554655172496268449266531500182),(1917,1017906985616687238),(1918,1035933475532513344),(1919,8338838155103873089670),(1920,133053390454808),(1922,614087780985245627645176692792),(1923,1035952173472145547),(1924,15101263953),(1925,102815679758382),(1927,3579064710500725284886),(1928,124258371461259),(1929,468427693466443793),(1930,136355683713144),(1931,9150675055377437327504),(1932,166583260020784),(1933,102264246001680),(1934,133053390389264),(1935,1089992070196510798),(1936,1089988770118451339),(1937,12322888959833657188366),(1938,102264782872600),(1939,188030850195478),(1940,842273747444818089),(1941,7158178974346951868550),(1942,968387730009702535),(1943,8486466127797655748697),(1944,8929215034653381017714),(1945,26599578120813522855338001),(1946,1035907085977919535),(1947,68311946670107403721367690),(1948,1771099123350428139537),(1949,2914900848057698721809),(1950,58639839069354975732777094),(1951,127007485706375),(1952,1876170),(1953,1062973771638857883),(1954,1116998272919207993),(1955,10551893424771076136977),(1956,3579082724898160984081),(1957,235851754471503),(1958,29319845682378930330525721),(1959,2066283055127776673814),(1960,927828391167139870),(1962,11807033199947460124720),(1963,9187568539128085168242),(1964,1945612218930692113),(1965,8486322008206566809616),(1966,73450656103665879947215002),(1967,226505905602639),(1968,909829390988296291),(1970,2398324453952576544793),(1971,468417796318363665),(1972,4464575980034402484241),(1973,2914878328410294370321),(1974,58033752472213224987942950),(1975,31132754692872166214721561),(1976,106115422699563),(1978,157784281153583),(1979,96768432914478),(1981,31131869222130632009891854),(1982,8560262142083443318919),(1983,107214867251356),(1984,8486322025807343861928),(1985,75264561364439886183399594),(1986,1288072926217814033),(1987,2914878330609317625873),(1990,1292586424671485966),(1992,8929156473015153606672),(1993,1771099123350428106769),(1994,8929093428119875035250),(1995,8929043853335708835897),(1996,1013415479945461784),(1997,176478126538831),(1998,842273747377438855),(1999,87421510402063),(2000,512565815771121345115649622159),(2002,7932964730244871307328),(2003,26297162157915291007500302),(2007,7084369463005371957271),(2009,1013415479005937688),(2010,136904298668213),(2013,66494130168096287231303694),(2014,5718846487907151372302),(2016,1099003666827329724),(2017,16241942714),(2020,111063225196653),(2022,1860030078893899793),(2023,2398324453402820730905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576148 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec78e82cf1261 0x42a082caf1014a 0x391425781050d56 0xeb44da8cb50372) (w 0x11bc2fd88a101fe 0x1dc77a8cd308c6 0x11c34081950c12 0x192c120876c808f)) (q (w 0x327203bc0970582 0x41c52140ff8d16 0x2dc2a0410586a6 0x6662318fc8832b) (w 0xd9444b865d1225 0x9043a5802a835f 0x241c46b8861012e 0x9162eb8c868057))) (q (q (w 0x2aca0d7c353035d 0x58c1d3426186aa 0x362c5424163878e 0xaae6dc86188513) (w 0x9de13b8ee3060d 0xe8c0aa825d1345 0x3dd40d2432f999e 0x333c1978155075a)) (q (w 0x112c010432f8582 0x3242d185a50882 0x1ae44de82a3092e 0x1c843918951145a) (w 0x2502010c4b10e36 0x2132064c5570aba 0x9d468443cf878e 0x188431487c487a3)))) (q (q (q (w 0x194430681468843 0xcf20a3c3791ac2 0x1e5430c444186a6 0x1e043d68e328897) (w 0x45c4f8899e88ab 0x142e3c78830890b 0x209a2abcce70f85 0x28cc714455d8582)) (q (w 0x25c41b459f9c86 0x195674b8db48be3 0x125a37bc2710c01 0x111414247c58966) (w 0x9245388e00888b 0x213e086851a909b 0x383457248a38a66 0x1292454c3c11896))) (q (q (w 0x2382468c3f307ea 0x252c4c8497183aa 0x26d61cf8df49297 0x349a4dcc4e915c5) (w 0x5e43b849bb840e 0x256629889589393 0x33da4e5c097065d 0x5dc4e449ed8cd2)) (q (w 0x280e1e28cfa9393 0x3f02505ccc91321 0x1682518c4070c9e 0x25c1204a5f8a62) (w 0x29e63a88c5694cb 0x29fe20384e11945 0x192a542c4171f75 0x6ca54ac4af1782))))) (q (q (q (q (w 0x2ace0ba80b10266 0x2fb2571c2cf1299 0x15ca57dc2cf1d5e 0x3bb2581c3a50bd2) (w 0x22740b04b078b86 0x16c00e817f108a 0x36c0a6814b0722 0x1b6436383db034e)) (q (w 0x2d8428c8759127e 0x2644085417f8212 0x2c2e1e38c5c9613 0x257a518c40d1461) (w 0x122c5d0440b8816 0x257e0ba8f208917 0x29fa5a6c65d1cdd 0xfcc4e8440d881a))) (q (q (w 0x46106801093a3 0x51a077c20501dd 0x157c06441478416 0x8360b883428193) (w 0x1c121a1c3ef09ad 0x12cc57d44d7801e 0x8604480208abf 0x142201c4031461)) (q (w 0x100420547058cda 0x15e00980568803 0x217a077c3ff01dd 0x1534162440b82f2) (w 0x836055820c858b 0x217e28c8ec10ce9 0x28c61bd83750015 0x29fe0b0805b133d)))) (q (q (q (w 0x18fa57dc0970215 0x21c242463f8d12 0x197c45f4689882e 0x2e2e32f8e2496f3) (w 0x1f2a5d0c9bd186d 0x13f45d74ba58376 0x16842d2843d08fa 0x251c4de85170cea)) (q (w 0x1c6c38f87230ea2 0x178449b447d8a62 0x353a5d7c21909fb 0xf041d28b1d0c5a) (w 0x30a6298895297d7 0x69a0bfc53502fd 0x2b1c4114c359f1a 0xafc0108a5c958f))) (q (q (w 0x16c01380e49873 0x2d8c7168bd7076a 0x1b6438883db133e 0xafc79c4027927e) (w 0x248c21c84a0989b 0xf045098a168873 0x25c0ad819e942f 0x20c4602883a833f)) (q (w 0x315e572813c980b 0x31763f78365115d 0x192a630c2671f01 0x320e6788a2f945e) (w 0x321e004800f0175 0x220a648cac71075 0x2c841f345038a06 0x25543f84b218d26)))))) (q (q (q (q (q (w 0x22e445a88bf1186 0x1f0c1ad8d32996b 0x20dc411883b0fca 0x247c41d4cbf9062) (w 0x378c4d1491f906e 0x12546788db49993 0x33de16787c299af 0x38da67ece3f1061)) (q (w 0x239c3fb88eb1de6 0x342e1ad89549a13 0x2b8268ac6d91e8d 0x3e8415a4d1786aa) (w 0x15d466c85769a4b 0x275c4e68afe99b3 0x181a57fcb5508de 0x212a583c5ff160e))) (q (q (w 0x2c9a693c17302de 0x2a4e05b84a11526 0x22cc237892315a5 0x212a593c0b7117a) (w 0x2c9c05b8cd10eba 0x80c1e98b588ebb 0x22cc4eb82e70a0a 0x18cc34a4d29917a)) (q (w 0x122410185ff07a6 0x34a426982e718d2 0x1041598d2b01aa 0x2a4c49184a50862) (w 0x349c593856f0ad6 0x59605b817502ca 0x22cc0b28dc10eb9 0x20da0b2c0b7117a)))) (q (q (q (w 0x1de2244c895022e 0x43478043e187c2 0x1d7629585590a36 0xc9c58a837d07a5) (w 0x39144e1891a8ef3 0x295c3ae855b0eaa 0xfd42318e130f12 0x7c2378ecb082e)) (q (w 0x1964707865d0cb6 0x8141048b148ebb 0x12bc5cf4a938416 0x156c2ac8e451e02) (w 0x295c295889f164f 0x105c3c48a931c26 0x383c32e865b003e 0x1d447af4b9f8cb2))) (q (q (w 0x1a0446c8b269a53 0x2482593c417173e 0x3d5c3a18681113e 0x196c32c8c1917ce) (w 0x3b2a3aeca930eba 0x384c00f875d164e 0x1e2432d8a571c1e 0x14ac54986590cba)) (q (w 0x16346ab80468ebb 0x2c9e2c5818e808f 0xcfc375823b0441 0x106438886a317ae) (w 0x57c1ca815d082e 0x16944bc8b750eda 0x1a0443088d7022e 0x3ad45aa8eca8443))))) (q (q (q (q (w 0x10662ef845708a2 0x394c4568965187d 0xe341ed88c0973f 0x1d4419d8b9f1bf2) (w 0x1db43b1893f0e22 0xde4780810d16ae 0x106433f834906ee 0x3f0434785790c12)) (q (w 0x19447e18a930d22 0x394c3ae865d1c26 0x11bc2fa43798cb6 0x106632c82031d96) (w 0x31f43af847b0f71 0x1dd43bb873f17ca 0x28b449485cb0b62 0xf7223dc4af082e))) (q (q (w 0x4ae38d87630256 0x241c460881908f6 0x147223dc8d710c2 0x4ac3a889290c4a) (w 0x2d7c78081530206 0x2274453880d1136 0x117c23d8681108a 0x105c2f984af0876)) (q (w 0xc9c33f85df0832 0xde41d683c90656 0x19441858203008e 0x383c3ae865d1c26) (w 0x4ae32d8e530cb2 0x39142c28fb51ba9 0x80c32886590256 0x306c729412b8eba)))) (q (q (q (w 0x1b6477a84cd1e02 0x7140ec81d70cb6 0x183c30983d30f2a 0x103c61584030c12) (w 0x16142d684a708ae 0x3f0c593875d1526 0xc9e2ef812b008e 0x134c7838c9519b9)) (q (w 0x16dc0c3432b8992 0x14bc3c5847907da 0x2e3c75a8bf312ce 0x3b2c20b84af0f1e) (w 0x383c729832b125e 0x93412987890cb6 0x18243078b150cb2 0x103c5028c2b09de))) (q (q (w 0x4ac7e18b271526 0x61e1938e450bbe 0x183c33d89a70c01 0x17ac2f68aa5162a) (w 0x2f920c3c12b030e 0x15e45838463178e 0x196c7078e53095e 0x391476586590f12)) (q (w 0x183c14686930b0a 0x3372126c12b162a 0x9b4133824d0f12 0x3912126c12b162a) (w 0x118c5f284931e12 0x9b62378ecb082e 0x542146ca4f1135 0x4ac58a860f049a))))))) (q (q (q (q (q (q (w 0x1de433e86908257 0x54609580470402 0xcec28c8629147d 0x24fc388875107b6) (w 0x14cc5ab876d0ec6 0x391432d8e53021a 0xa340a885790b0a 0xd241c0837d1e02)) (q (w 0x4ac32e8e13008e 0x9b45178eca82a3 0x1a1472285ff08de 0x3bd2126c5790b0a) (w 0x12345b181530356 0x3bc029857302aa 0x9b43a586d9008e 0x2c9c207824d0e86))) (q (q (w 0x384c3c48a931f86 0x19fc327812b0cba 0x196c72986591c1e 0x14e3ae818702a2) (w 0x10c5f782270215 0x6b40e28eeb051a 0x3e1477a816f0356 0x15cc22c844d1e3a)) (q (w 0x391426a85ad098e 0x3c0408688a30a3a 0x24fc36c875300a6 0x3b2c3a58745082e) (w 0x9343a1846f04da 0x193c7078e53081e 0x19fc32c87890cb6 0x4ac32e8e1302a2)))) (q (q (q (w 0x2c9c3ae8a93030e 0x43440040539f86 0x4ae6058519112a 0x302a0a8c4af1169) (w 0xfb418241879a52 0x38e20d5c49308f2 0x195c029424d927e 0x9b623e83da80a7)) (q (w 0x145c6758d470911 0xc9e28b89a10a32 0x12bc47386b511d5 0xb04665432b8c2e) (w 0x1f941b2883a86f3 0x62e221818a86fb 0xe06298866109b9 0x2cfa20cc5e11229))) (q (q (w 0x1aca23dc417022e 0xb0c6b3447d9bae 0x21f446144c98112 0x320408545b7917e) (w 0x1fc44398b088b97 0x75c06245eb8fea 0x17d676386168be7 0x185a312c4b31c05)) (q (w 0x1614561467b8582 0x20ec29a87e48e7f 0x1d7e4c3810a8ebb 0xf6c2d1818b0b41) (w 0x1b2c38d876307ba 0x62e1d986d11256 0x9c41fc83f50c0d 0x16b23bcc8730da3))))) (q (q (q (q (w 0x146243ec5851942 0x188e3a889e10c46 0x186248ac4470c15 0x112622384491306) (w 0x60e4ee8183018d 0x209c40781a50972 0x24be4de86ad0d76 0x12e435d89bd0305)) (q (w 0x223c60188308307 0x26f42bc89dc8d77 0x184c32087930d22 0x259e25c85e11bb2) (w 0x22cc4d482c50b59 0x129c25789839172 0x25543348f44945f 0x293e46188bf0fe2))) (q (q (w 0x2c2660c844f081d 0x230a58ac5b50c0d 0x1d8c5afca5f0cae 0x13ac0b78b1a973f) (w 0x2e7a5e3c8b51436 0x288a5cfccf1145a 0x12c42bc807b1a3e 0x18fa511c8b90f9a)) (q (w 0x2dca31fc99b16de 0x230c33088b70a62 0x15dc231863f00a6 0x2644258d2709d6) (w 0x1ec4598a23013e 0x2f1c31fc8b90af2 0x288c2cd89a89447 0x2dbe33188849447)))) (q (q (q (w 0x22fc3e684b30992 0x212c085809f0cbe 0x288c2b984eb1a22 0x18fa511cbc7116e) (w 0x1c511463f8b0a 0x1a431f85749447 0x18fc2b94be7978e 0x288c5f3884b09d6)) (q (w 0x18fe0d68661178e 0x1a84377800304c5 0x2d1c02940038d3e 0x267c2db825d110a) (w 0x27fc36c8a51124e 0x168c6f1876d0ece 0x1f3423785750af2 0x198445b8b55094e))) (q (q (w 0x22f44598aff1172 0x15e46ef81e08b6f 0x1d8c46185a300a6 0x6945bd892b0a62) (w 0x198445b85b702aa 0x2d5445c810b094e 0x11bc57f80b50146 0x209c45988bd00f6)) (q (w 0x1a8601d865f0c7e 0x3394511c661116d 0x2bfe0d286d51386 0x2d7e2b8857916bd) (w 0x13545e3c48516dd 0x42c715846316be 0x2bfc25887cd0142 0x1b5449589c30ec6)))))) (q (q (q (q (q (w 0x18fc413807b034a 0xd0445a88bf116e 0x2bfe350865f0cc2 0x1d8c0d385150b41) (w 0x12643a58a2d0db2 0x15dc2b984630af2 0x5545e38b5f89aa 0x18fc413807b15fe)) (q (w 0x19841a088b5116e 0x1d6a57fc6a10cbe 0x12643a586d90cc6 0x22dc03d857708c6) (w 0x2e445b7475b8cc2 0x2f1c26a875b02aa 0x198445b882700f6 0x177c3938b9c96df))) (q (q (w 0x110c2c98461141e 0x33942b884a708ee 0x1f443bd89c308c6 0x69c0aa86d30daa) (w 0x135428a84f10eb6 0x22cc45e861b00f6 0x209c01788b11176 0x14ac45c88bf116e)) (q (w 0x19841a08aff16de 0x197c31f86a1116a 0x1a841a08bc70076 0x22dc31f882700f6) (w 0x343a221c65f0cc2 0x59c425436986d2 0x266c27d416780ca 0x110c0b3812288c3)))) (q (q (q (w 0x1a8603d84848a2b 0x22140288b9300a5 0x209c22183410d42 0x1c9e45c85c70a26) (w 0x42c2db8411178d 0x1c9c2dbc09d015e 0x13ac4258d570b0e 0x1ec0b3851509aa)) (q (w 0x171c31f88270886 0x209c03d85b682cf 0x15dc26a85c70c7e 0x11dc672451580d2) (w 0x1f4436a84671386 0x1a943a0815b1dbe 0x56c7d38111022a 0x203c41388491162))) (q (q (w 0x16de242888488ef 0xd0423b889b168e 0x15dc26a8515116a 0x1ec02a806700d2) (w 0x171c289863f104e 0x2e7c4d4405582ce 0x15dc45a857908c6 0x212c2758b1b0ae6)) (q (w 0x156221807b00aa 0x15e44d48a5f1185 0x1d8c646847780a6 0x3b7c3e8892b08c6) (w 0x1ec45a83411136 0x203c2e38513104e 0x1d8c23b45159096 0x14544bd8edf1256))))) (q (q (q (q (w 0x212c27581771136 0x203c02a815500ca 0x209c221807b02ce 0x1565118b790c7e) (w 0x19c20b3c4c31bc5 0x11de4a3877b0c3a 0x1e3466f8aad171d 0x293c0dd84770df2)) (q (w 0x16d44c185e11eda 0x1984460865b1186 0x221433288bf0432 0x286228ac8b50cd2) (w 0xa9466f807b1f4a 0x1824300825d04ea 0x22fc10c85b50c26 0xa3433488850cca))) (q (q (w 0x11dc37c878d0cc2 0x22fc10c865b1186 0x129c33488850cca 0x178433088c10a2a) (w 0x199445f865b1186 0x22cc45e854288ef 0x346c2378ad68a2b 0x123c28a80b31436)) (q (w 0x378c49786fc8a2b 0x26a456d82a50f9a 0x15d4286858d04ba 0x196c459846f0c0e) (w 0x22fc10c86610b6a 0x1ec33488850cca 0x22e429b8a948a1b 0x22c445d8f4503aa)))) (q (q (q (w 0x178422a45439186 0x27fc4de878b0a86 0x97415286fd12a2 0x242078c630876) (w 0x2ac40618b53081a 0x143445a80bf08ee 0x23042da88b3117a 0x1ec14682190532)) (q (w 0x199445f8669110a 0x2fe330865b1186 0x28bc66f898d0c25 0x181c304825d0bc2) (w 0x13842b5856f065a 0xec01b852b0a52 0x16d445a80c308ee 0xa64330865b1186))) (q (q (w 0x221433288bf0432 0x30e05f80650cd2 0x212c12e80a31991 0x16d423781770c0e) (w 0x1984413807b051a 0x30c05f806502aa 0x11bc57a8aae817f 0x260a05fc0bf117a)) (q (w 0x184c5c780c3894e 0x33c406184948a1b 0x1784286878b145a 0x230c2da86010c12) (w 0x30e33288bf0cb6 0x125425381511305 0x97415286fd0e92 0x22d410c84630186)))))))) (q (q (q (q (q (q (q (w 0x221433288bf19ea 0x1432061c0bf0cd2 0xa944a885e10f16 0x181c2ff825d0c12) (w 0x2fc45a8cf50186 0x86432d88c30b6a 0x19a44428665117e 0x1fc429f8db2817f)) (q (w 0x17847b684770376 0x22fc10c865b1186 0x2fc33488850cca 0x145414640c3916a) (w 0x2fe33080bf0186 0x181a061c3bb191d 0x2aba23bc5ff1dd2 0x143618e884b0146))) (q (q (w 0xda228ac0a31ad5 0x141c3078153023a 0x103c5848ad30bfe 0x1fc418e88b3117a) (w 0x130c24d88b917aa 0x22dc4108515094e 0xfc18e80a3154a 0x10442198429006a)) (q (w 0x47618e884b0a1a 0x4cc76d81750519 0xc74425811d104e 0xda67d988b8823b) (w 0x472214c59712f5 0x10a4682411d8cc6 0x10a62038da709c6 0x9a224dc1331db5)))) (q (q (q (w 0x2d47ce4269863a 0x9746f182a08a1b 0x1bec3338aa50c0e 0x209c04281a50daa) (w 0x198c66c815502ea 0x212c286810b08de 0xc7408e82690f9a 0x9a60428240823b)) (q (w 0x145646b88390fbe 0x126a134c2bf04d1 0x444109449b82ea 0x27fc36c8ae70346) (w 0x1e5404583b5076e 0x246430b832f0f72 0x1f3c3ea87c10fba 0x3134304810b0fb2))) (q (q (w 0x17fc303825d0742 0x129c0aa810b154a 0x11bc66c816b174e 0x134c633891c8a87) (w 0x11dc03d87b30872 0x170c2a187c3057e 0x199c5528a570bfe 0x11bc66c8ba7094e)) (q (w 0x47418e850d0216 0x126e24d800d0cc6 0xe7c5028c670d21 0x17fc30385c30872) (w 0x199c3d98cd9154a 0x28c006866308de 0x23d45b288028a1b 0x27bc62b45439072))))) (q (q (q (q (w 0x126c004850c8b2f 0x145a24dc009000e 0x20f447e450d8a62 0x23fa307c8f31222) (w 0x1eb230ec83912f2 0x2dc231fc6790276 0x39fc08546f98582 0x294430c86f9056e)) (q (w 0x1a42393c5a50ece 0x3c7428282cf18b2 0x161426189d712f6 0x199c7074505894e) (w 0x3c546c687270bc2 0x391418e828d0cba 0x198c14685050cd2 0x3a04006831d094e))) (q (q (w 0xd9429a863e8e4f 0x1c9c334849a8c7f 0x1c9c2378f408e4f 0x7cc0bb81688e4f) (w 0x1e4456541698c0e 0x27b458b85751e7a 0x1d6e331872708de 0x1d84468807b065d)) (q (w 0x5d41d0884b03de 0x9c4085875b02ee 0x198c23789ed02d2 0x1c120b4c727063a) (w 0x1614722875b8cce 0x3f0c23781ef191a 0x5a402987271e2a 0x7cc66047278cc6)))) (q (q (q (w 0x11bc3c886068fa3 0x199466c47278e4e 0x11c400787b300ca 0x1f663a885168f23) (w 0x141433d8d8d1645 0x182426e84110216 0x129c3328aaf1476 0x2e0403580650f5e)) (q (w 0x2b4c50284d50aea 0xa3402b8aa50f22 0x5a4029831d1526 0x198c39384710026) (w 0x3d40788b1a82d3 0x1c0578e5c851b 0x1c9e10189608a0b 0x3622350c4110d41))) (q (q (w 0x9642e047918bc2 0x3e6c4c8425988be 0x1ebe213859288bf 0x367c106826f1841) (w 0x261c05881f0917b 0x246627d819716d2 0x240248ec98119cd 0x24be44787fb126e)) (q (w 0x13724b0c96b0b45 0x15e4590496b97f2 0x260e05787729303 0x1d36188874d09bd) (w 0x4345fc833b01ce 0x1d8c3a8876d0e22 0x251c52886ce931b 0x41c0d386d30daa)))))) (q (q (q (q (q (w 0x21f440184a706b6 0x236448481d70b0a 0x144c545831d112e 0x1b3e332865b1b72) (w 0x26f40d28bab13b9 0x184c3ca87930db2 0x27b625c85ff0c12 0x14ec29b878b1781)) (q (w 0x33c46748bcb145a 0x27b4231846f11d2 0x27b648388d70972 0x11bc6608adb1ad5) (w 0x236425384af11d2 0x2a644014a238b6a 0x27b43ef8a2303a6 0x2a3432d83cb1b72))) (q (q (w 0x144c545866514da 0x262443f43cb8b6a 0x9f438d86f712a2 0xedc3dc83dd0c12) (w 0xd2c1a8869f18fa 0x185a511c90710c2 0x23a4528846f17ea 0x228c2d284170ece)) (q (w 0x225c3c48a8b0a66 0x244c32c890f0cba 0x2d8c0408ddc945f 0x6f43ef88390a82) (w 0x1d44517880303a6 0x2a2c46b88611256 0x206489865d112e 0x1d8c3c589810b45)))) (q (q (q (w 0xf046ad82b70102 0x1e241a48a231182 0x1964487865d112e 0x20641c486830e56) (w 0x244c32d80530ace 0x1b542318ca68103 0x23a46e88bed0ce6 0x2eec4e4883901d2)) (q (w 0x159e13883a702aa 0x19ce05880ab0ee1 0x3cc0d98b1b0179 0x23fa4c0c009001e) (w 0x15d40e2857913ba 0x271437e8463137a 0x374458882c30542 0x23a40ba887f0fbe))) (q (q (w 0x2412e8cba9447 0x5d426b8d431446 0x288e46c81c1063a 0x369c07d80b30ee1) (w 0x5d426b8a231636 0x288e18e88d91212 0x85c03886b9018d 0x26bc1ab834d0daa)) (q (w 0x200c08382c91c86 0x21840e881d71032 0xc7444b890711ae 0x15e45e640c7810a) (w 0x3e4a1a6c5730aee 0xd3447f435784ba 0x2c6c4748dd1018e 0x20e4174887f0586))))) (q (q (q (q (w 0x1f7c07d80f701b2 0x86465940c79446 0x2c6c72188e8869b 0x1c3c3568a2f820e) (w 0xcfa51dc1070676 0x28bc36986a9069a 0x41c51d835b1226 0x3ec06381d31006)) (q (w 0xc7444b887f01ee 0x31e511883905d2 0x1ec04b8da711d1 0x2424631825d04fe) (w 0xf9c15b831d11b2 0x20e444b887f020e 0xc1c18f8c5b1446 0x1bf21a6c31d018e))) (q (q (w 0xb0c49389a30306 0x318c12e8183810a 0x74c0e487df1032 0x75c47f8839063a) (w 0x288c43f834d1006 0x74c401434d818e 0x28ee1ad8912945f 0xd6c10c8cb31225)) (q (w 0x1b4c354833b067e 0xc7444b81071736 0x74c13b88fe949f 0x21fc527880303ae) (w 0x31c511883905d2 0x2e2213bc34d02aa 0xd360838b9b06b6 0xc1c18f827707cd)))) (q (q (q (w 0x31e18e80c718b6 0x60a13bc4a7138d 0x75c47f83c11b96 0x20643ef81bd1072) (w 0x31c43f81c903a6 0xaf41868002938f 0x218c19f833d0576 0x1aa44838861135e)) (q (w 0x1d32001c1a70da6 0x374c59c80e709ea 0xd6c164866511ea 0x86448786591226) (w 0x1b4c4a387530006 0xc7444b8107034e 0x2852001c8030712 0xc41c80e782ea))) (q (q (w 0x18243208e0a8007 0x271c0638002861b 0x704588400390fe 0x236448481751b4e) (w 0x271e001887f00f6 0x10cc21884030cd5 0x208455787b3081e 0x24241e08a151392)) (q (w 0x1f7c474831d11b2 0x271c41c8085012e 0x31c43f800300f6 0xb0c083819e8007) (w 0x7640e287df1072 0x200a063c31d112e 0x3354150419f837a 0x244c1618d51138f))))))) (q (q (q (q (q (q (w 0x27fc51685bd08c6 0x14fc2d2876d0ec6 0x1f7c7668b111006 0x21fc24781c1037a) (w 0x288e00180531226 0x2fe44c6c4f51319 0x1d8c332875111ea 0x342c61b8957121e)) (q (w 0x2a4e1ad853f095e 0x363429b8bc11011 0x2e542578c370c96 0x1b544958a510ec6) (w 0x11c48988191dbe 0x22b448388d700a6 0x288c41c80970b36 0x293a404c87f0006))) (q (q (w 0x235c0638927158a 0x1f7c18e8897120e 0x3b7c36a86fb02b6 0x74440c81c51072) (w 0x200c24781d91622 0x21fc40488ff03ae 0x28ea063c003115a 0x2b146608b670f12)) (q (w 0xb0c49382a304ba 0x1b5437d890711ae 0x20260838085034e 0x244c6bc8bbf16a9) (w 0x2a943c485b50bae 0x15c66e4a2391fe 0x225c404887e9477 0x23a400188ad063a)))) (q (q (q (w 0xdc447f4809818e 0x1dc40b78535038a 0x2a44557810d0166 0x16d42eb891311ea) (w 0x11bc51d8aa50f12 0xc18e88971212 0x293e0a280c711d2 0x21d2404c8091072)) (q (w 0x21d618e88971c62 0x2a9426185d716a9 0x24ac3b18a3b1446 0x1f7c527883910ea) (w 0x22b448481451012 0x202606388e90006 0x27fc4e34875945e 0x16943b682c31602))) (q (q (w 0x2abc5aa807b094e 0x16d42eb88ff1b1a 0x11bc51d81d7154a 0xc43f890900a6) (w 0x202440180c711d2 0x244a001c8750fbe 0x11bc79840c79bda 0x20264748e811702)) (q (w 0x169461b8579094e 0x1c8c4de85a110eb 0x23041b2887f1322 0x3cc2511c53f0006) (w 0x200a517c46f1d02 0x1a9c3954a239446 0x5a44748eb3050e 0x38e41b0835d112e))))) (q (q (q (q (w 0x1db449f899117de 0x21fc48388610b42 0x14c1c480031182 0x244c401859b0512) (w 0x5545cd42899446 0xd7660785751072 0x120c29c853d17c5 0x241c46b883f186e)) (q (w 0xd8643f80031182 0xd84474846f06b9 0x1c8c4958a51137a 0x225c5f7871b0e42) (w 0x15e402983890cba 0x21fc51189130512 0xa2600188c11006 0x23021aec169112d))) (q (q (w 0x175c2524361835e 0x97455282a100f6 0x19ec30486030bfe 0x1c844a88a5108de) (w 0xafc1b08a5d0e36 0x230440187df10fe 0x182433d43618006 0x125412e84630c06)) (q (w 0x25445168a510542 0xafc52e871b0e42 0x6bc43f80031182 0x21fc1b088e91622) (w 0xc46088030fbe 0x23040d7880286c3 0x1ebc51745398006 0x20e410c86bf121e)))) (q (q (q (w 0x225c03d81050546 0x24240b48d6b16aa 0xafc14488ff11b2 0x1c6c4a88361094e) (w 0x2304401853914ba 0x37443ef887f0006 0x155447a436186c2 0x1c6c4958ea11c86)) (q (w 0x2304401887f1322 0x23fc1b089a50006 0x41441c45398512 0x35ac44b81c300f6) (w 0x14e447484c302d2 0xa2447f887f0582 0xd8400188c11006 0xc4608803035e))) (q (q (w 0x275c633868c835f 0xac33d88e90c12 0x20e428a84a70f2a 0x7542c281bf0b5a) (w 0x21fc48388610582 0x6bc06480031182 0xaa144c90911b2 0x218425780770af2)) (q (w 0xa2447f890711ae 0x21fc00188c10582 0x24242608a048057 0x121447a436191b2) (w 0x104458d84e909aa 0x184442a8b7e8a2b 0x244c5528355018e 0x242445680531476)))))) (q (q (q (q (q (w 0xc460828911fe 0xac4748169112e 0x8641a48ec4818f 0x141c4878c6d11ea) (w 0x27244bd84330862 0x369c584840f06c2 0x1ecc4108aaf0942 0xb040d788d91212)) (q (w 0x11bc43f80031182 0xac4748169112e 0x14545aa4361818e 0x27406889c90ee2) (w 0x31c1b0807b0146 0xac4748169112e 0x20640e381ae8057 0x199c44b402b8056))) (q (q (w 0x38ac5008c0a813b 0x25c20b853116be 0x105c298851a818f 0x118c2bc8bc8838f) (w 0x15c21b0c5770ae6 0x24ac231876317a6 0xd840aa81a50e8e 0x235c2bd8be28a0f)) (q (w 0x19943a14515920e 0x9f40c145398af2 0x13dc241860b0afe 0x265c4ee867b0892) (w 0x1e5404282bf0972 0x235c43082690eda 0x230447f887f120e 0xac3ef82890006)))) (q (q (q (w 0x20e40dd81ae8057 0x845da41838056 0xedc72f4449857e 0xf743958a8b151a) (w 0x235c4308c390042 0xa2447f8145120e 0x60c3ef82bf035e 0x144c43f80031182)) (q (w 0x333c1b080fb09da 0x132c22488ad02ea 0x241c46b88e91622 0x129c14488ff028a) (w 0x23040c187df057e 0x6d440c887f0006 0x11260d7802b1072 0x5d408d8edb0ee1))) (q (q (w 0xeb451f83d11a3a 0x20e40d780031182 0x2a9208dc46f0056 0x26f42ff85a30a72) (w 0x38e43dc87230c12 0x11242378a590236 0xafc253828911fe 0xc46081830fbe)) (q (w 0xac41c81b510fe 0x84404411b835e 0x15e427b84470afe 0x277430c89970906) (w 0x29444de84b90f72 0xafc1ee87210e46 0x241c46b81830fbe 0x23fc0d7814510fe))))) (q (q (q (q (w 0x46c00188c10512 0x13dc14389148043 0x27744cb867b0c32 0x12e415f876d0f2a) (w 0x11bc26488e88237 0x19743a1890f112e 0x196c32c8403150e 0x12e41d6866f1226)) (q (w 0x8408d893f14ba 0x230414488d711fe 0x60c3ef887f0006 0xa1c2418984828b) (w 0x21842bc81451602 0x90c18982bf120e 0x8408d893f14ba 0x230414488d711fe))) (q (q (w 0x60c3ef887f0006 0x6be0238a3e828b 0xa1c353872b0712 0x1d9c528867b0893) (w 0x218412181450b46 0x297418984b9120e 0x235c47f811b127e 0x21fc00188c10512)) (q (w 0x51601081830fbe 0x244c3b585311519 0x23043ef828911fe 0x132e49f887f0006) (w 0x14c32881751605 0x15e426586910cba 0x46c0a28f1312c2 0xa2447f88d70972)))) (q (q (q (w 0x841d6802b1072 0x23040c187df057e 0x185a001c87f0006 0x23d2010c78b0e52) (w 0xd5429888970cd2 0x1e5449f83df0102 0x1b6a015c7290c2e 0xf7c3c283130486)) (q (w 0xa1c241893f122e 0x265c5808a550eda 0x12e448388610056 0x90c224402b859e) (w 0xf7c30b86190626 0x1db43b3893f14a2 0x241c430802b0b46 0x23fa015c2cf0972))) (q (q (w 0x6f4460802b037e 0x1f7a040c1bb0fbe 0x6e40db88ff0056 0x5d4640402b947e) (w 0xeb4001802b0237 0x46e08d80028057 0x23a40a2ca931225 0x2bc464b8aaf00a6)) (q (w 0xc0408803056a 0x23fc08d831d112e 0xeb401588c1038a 0xdc42318ce88237) (w 0x13a447a810d1b16 0x19cc0d688e906c2 0xc08d807b016e 0xc7444b80811006))))))))) (q (q (q (q (q (q (q (q (w 0x1f7c0e288ff0972 0x46e01588c10382 0x23a41f38d070289 0xc48480b7054e) (w 0x5120c1c31d112e 0x23fc401814580a6 0x121c0c784d2836f 0x23a42378d6b0f66)) (q (w 0x60c18e8897036e 0x23fc08d826704e2 0xac46081c1038a 0xc1d680811006) (w 0x741c580e48057 0x12942fe87a6803b 0x10cc11880e914b6 0x55458d4081816a))) (q (q (w 0x46e6758b6309aa 0xcec02d83190039 0x15045b1814b029a 0x235c36c86c70e22) (w 0x7641c8897022e 0xcf43cc80231cd9 0x1b0c3548647029a 0x1b4c2f3831b09ea)) (q (w 0x33ac28d86790cea 0x743ac87ad0236 0xc14c853506b6 0x16e41c8897022e) (w 0x230451f82cf0acd 0x7540eb81cb0fbe 0xdc208dc3ad0006 0x25e40aa818388de)))) (q (q (q (w 0x39a43ef418f91fe 0x37b40c784a70972 0x1964489811b11fe 0x22b208dc1170006) (w 0xe440aa818f9902 0xc29884af12f2 0xd547b541b7875a 0x7543ef81d71182)) (q (w 0x46c47481b711fe 0x27432c8913022e 0x171c536802b1072 0x2ce453588fe8237) (w 0x7447487ad1526 0x29b41ad805b0a6a 0x761d6831d112e 0x251c27c85e70d3d))) (q (q (w 0x1c7c3cc83b5076e 0x31c43bc86831032 0xd940d7838904e2 0x46c401801d1182) (w 0x21842e386591226 0x760158003120e 0x1e5410783511d05 0x373430a8e79112e)) (q (w 0x157c11c85e30fbe 0xed41db88e90d3e 0x2064174860908de 0x1a0c15b81551392) (w 0x31c41d186f71a9a 0xe241388ddb1902 0x24244838861035e 0xc69783ad11b2))))) (q (q (q (q (w 0x35344548ace80b7 0x2b4208dc31d04e2 0x1ec04388e908de 0xf9c1e58cf905b2) (w 0x200c0eb8f9511fe 0xe34489866b069a 0x46c45680530722 0x16c460831d112e)) (q (w 0xac41c83ad14ae 0x745528d2f121e 0x11fc4c2402b8006 0x6de2fd869280b7) (w 0xc745f8879b1e51 0x13ec63183ad04be 0x3c08189091902 0x261a12fc00304de))) (q (q (w 0x13ea137c03d006e 0x23643b88caf01e2 0x20e2144c00304de 0x236448488bd04be) (w 0x2724144800304de 0xcf212fc00304de 0x5546d3428986b6 0xc6646c8909054f)) (q (w 0x3e0a1c5c535109d 0x14c18e800304e2 0xf0c501444987c6 0x17fc2b68aec8907) (w 0x2a9448786b50c12 0x29440298913056e 0x2cdc46083dd0e42 0x6441d682b707c6)))) (q (q (q (w 0x16c45ec88968997 0x244c6dc877706aa 0xf6c1ee805318fa 0x1b4c495877b0e36) (w 0x20e40bd8edf01e2 0x241c430807b035a 0x22b40c88819075a 0x3643b844f9921e)) (q (w 0xd5444b82f5045a 0x24fc35783db0732 0x1ddc2d885cd0f02 0x218463e82c7059a) (w 0xbd61078003120e 0x136c47f845d1281 0x15b425780d709de 0x17fc4748dd10e62))) (q (q (w 0x129c23f8aaf0eea 0x104421e85b10c12 0x29042e686b50c32 0x1c6c390892914a2) (w 0x244c6dc82f507ba 0xacc12e820f00a6 0xc8446084f90562 0x241c46b830b0792)) (q (w 0xeb40aa88d91212 0x1e41f0890f115a 0x2a946978aa914ae 0xbd626581910006) (w 0x23465083cb11fd 0x106c47a86a30a52 0x2abc3ba88e9082e 0x29042e684110b62)))))) (q (q (q (q (q (w 0x236448488d710c2 0x1b0447a441b921e 0x1b647188b631006 0x295c41c841b0f02) (w 0x5bc07880f901d6 0x89c125877101b2 0xacc4898db9041e 0xc741f18449112e)) (q (w 0x23644848cfb07a6 0x2aa4456881902aa 0xc5528d2f07c2 0x20e207cc2f50322) (w 0xc03d80b7034a 0x89e42a81a28323 0x12bc47481911ad5 0x20640c589c1094e))) (q (q (w 0x15e42c2858d11fe 0x230448388d710c2 0xac6288aec85eb 0x150a1f0c2f51182) (w 0x200c0e188f50dda 0x16b40ea8b27166a 0x23a41f084af11fe 0xc46c89091cd2)) (q (w 0xe2402989131182 0x129c1f043e385ea 0xadc1738cfb07c6 0xa4c17a869287c3) (w 0xbd615b83e10522 0x12e46b4802b07b9 0xf8e0238b3687c3 0x230415b88ff07c2)))) (q (q (q (w 0xc16b87df0406 0xf8c78b43e18712 0x80c1c4805307c2 0xbd600182f505ae) (w 0x68c1cc833512cd 0x199441c802b121e 0x1b643578947037a 0x1e543c6880311ea)) (q (w 0x2c0430b8d510a62 0x12e418e8897056e 0x2bb430483d519f2 0xf2434886511226) (w 0xbd416a82d119f6 0x64451c43358006 0x27743b686d905b2 0x33e447f83350af2))) (q (q (w 0x64600182f507aa 0x29ec5fc835b1319 0x6f4332880311ea 0x6444748bed1072) (w 0x225c15b866d0556 0x1db436c84b9063a 0x1d9c52887630ea2 0x15e44ee8765128e)) (q (w 0xf5467c88ff066a 0x244a0c8c00305ea 0x6461c4819100a6 0x2d6458486531959) (w 0x23644848b270b0a 0x28a41a643358792 0x71459088390f16 0xcd46e8858507ca))))) (q (q (q (q (w 0x19645368913021a 0xc7444b82d90b8e 0x33ec0eb88030792 0x64400182d505a2) (w 0xd6c658433585ea 0x244c1558db90c82 0xe24155c05316b2 0x225c16c82b71ba2)) (q (w 0x75c40183c9063a 0xc16a82d119f6 0xf8619a82f50322 0x161415584a7145d) (w 0xf840018aa508e6 0x6440eb8803066a 0xb5444b8cfb0792 0xadc17a831d05a2))) (q (q (w 0x1eca0c8c3890006 0x13fc1ad8d331f22 0x14c23789130cd6 0x225c552890f0006) (w 0xba474281a68557 0x9c427d807b055a 0xcd608b82f5957e 0x1d8c1ee80210b45)) (q (w 0xe440c740218e36 0x63e1d681550006 0x33ea04ec1170139 0xb4e00182d305ae) (w 0x2760cd809d0c39 0xf26116822f0e09 0x23641f0c3c11bb5 0x1ec0ca43e38006)))) (q (q (q (w 0x16415941958006 0x1db436c81950cd6 0x166c47a8d8d0b4a 0x166029846f0006) (w 0x200c3b8844d1371 0x16d4155830109fe 0x242425380590cca 0x2c9c001846f157a)) (q (w 0x12e41e58058832b 0x2cc43ef807b1072 0xf8c0ca8e691ad6 0x16618e800308de) (w 0x5141108edd1005 0x12bc45680531b1a 0x166c001829907c6 0x164474831d112e))) (q (q (w 0x21c4f6422191ea 0x74c0de87df1072 0x5142da85e11006 0x14c289891314da) (w 0x16447483e30442 0x119a02cc31d112e 0x1cec21189fb0002 0x2f0450783050e5e)) (q (w 0x168c5ca85370afa 0x28b452889bd0b4a 0x12bc38d87210e46 0x1ed41aa8a8c8443) (w 0x109427f42ab8a26 0x11bc0ca85b516aa 0xaac11088e902d2 0x11c02988191226))))))) (q (q (q (q (q (q (w 0x230448388d7115a 0x2c6a0cac51300b2 0xf8e0b482ab8bd2 0x12bc1b086690bd1) (w 0x13ec19083e311d2 0x2afc1388df500f6 0xc46c81951bb6 0x23a40c3890e832b)) (q (w 0xd5444b81690cce 0x106e48388d704da 0xacc3da822f1f2d 0x105c03d893f121e) (w 0x30dc5a78b730eda 0x23a42bc8463095e 0x135458d85730aee 0x49c3ad422f8836))) (q (q (w 0xd5440188970792 0x49e00187b5177a 0x297c61b85791e3d 0x300221ec9bd0847) (w 0xba407b839904ba 0x1db449f86af024e 0x55420d84d50846 0x22b40d7800311b2)) (q (w 0x14c48980471032 0x49c1178002824f 0x11c40c81af115a 0x10f2093c0531226) (w 0xf6c136872309aa 0x241c46b81270692 0x49e0298913035e 0x1c8c4de887514bd)))) (q (q (q (w 0x3634093835f07b6 0x166c0d780531226 0x65447a80591182 0x29419a883880b3) (w 0x3ec1b088971d9a 0xf8c3b888e9032e 0xab41d580390642 0x9c42058df500f6)) (q (w 0x23d402c8ddb157e 0x16600188d9032a 0x49e02c83c305a5 0xa4410183bb05cd) (w 0x28b473e8a20832b 0x1ec3dc80210c12 0x33ec16a8bf11182 0xeb415b8003032a))) (q (q (w 0x16425781270522 0x13ec19083e2824f 0x353455280e91392 0x9c409388e908de) (w 0x3f3401041278006 0x126c46084b911d2 0xb4c5678d010fbe 0x55464e8059056e)) (q (w 0x2eec41c8c811392 0x860018271024e 0x3d2425584790a29 0x1f7c4748ecd092a) (w 0x261c73c8d2500f6 0x1aa44e1833f041e 0x45c5b186d30daa 0x144c01082f9112e))))) (q (q (q (q (w 0x55464e838911b2 0x20e41d182e91392 0x5ac40c82711776 0x8600181271902) (w 0x2df42be843f0a29 0x5541c48f49179e 0x20641388bbb1072 0xc0938c8102d6)) (q (w 0x154c0a941af895e 0x3d9413088031226 0x33e473c820f0066 0x97c15b80030fbe) (w 0x10c405a84a4845f 0x8bc44b425f88de 0xb4c17c8d210646 0x97c47481af0fbe))) (q (q (w 0xba441c802111ea 0x32041d18bbb1392 0x1640018271024e 0x33e404383ca8043) (w 0x49e02c80031182 0x25e404e84ad121d 0x166c46b886102b6 0x12bc0238819115a)) (q (w 0x8402989130a62 0x225c0a2819e813b 0xadc1ee88c1063a 0x8820a2c02100b2) (w 0x1c8c4de85a50a62 0x235c0c78145033f 0x244c0238819120e 0x63e257802100a6)))) (q (q (q (w 0x206448388d7033d 0x840298913008e 0xe3c0c8419f895e 0x22b402c818f028a) (w 0x49a0a2c19f0042 0x64447a838f07ba 0x51441c815b013a 0x22b402c82b7033e)) (q (w 0x27601080471032 0x2c0438d83dd19f1 0x18241138ded1256 0xe3c3038603154a) (w 0xc0ad819104ba 0x20644568059056e 0x840298913008e 0x23a40b4889708de))) (q (q (w 0x10473d4127813a 0x5bc0c8877104ba 0x2d146d3831902e6 0x11bc0938839016e) (w 0x84456809d11d2 0xc46c890900b2 0x146c43c85a48043 0x1b4c49587530ec6)) (q (w 0x2761188e7880b3 0x17d2093c5c714d9 0x230416789e51576 0x70c3ef8dd1038a) (w 0x6fc401853506b6 0x8447f85851226 0x2bf41ca8e98828b 0x294c6168bac831f)))))) (q (q (q (q (q (w 0x76440c87df02b6 0x14d40c788c103a2 0x23020c7c02111fe 0x7540eb87df1f0e) (w 0x23fc2c2818f1006 0x51441c81170042 0x51648988ad11d2 0x35f43b8824500ad)) (q (w 0x225c0a2808108de 0x242432c8667003a 0x49c01088ff0006 0x16144e48c0c824f) (w 0x49c040802111fe 0x37442cc41458006 0xb4c03d835507b6 0xf0464d8bf11182))) (q (q (w 0x7413884830786 0x244c0938667112e 0x51447480030cb2 0x2b3c1928b58831f) (w 0x118c0c781918746 0x23fc333800304e2 0x6420c7c1270042 0x8447f800304e2)) (q (w 0x23046e887b88323 0x64424183c105ae 0x17643048a1d056e 0x5140c78d4d1442) (w 0x49c001801d0cce 0x14c304832c803b 0x230401582cf0f72 0x41c3678b86824f)))) (q (q (q (w 0x75c41c8803010e 0x8447f8127038a 0x49e3ef88e9003a 0x1ee20a2c3c10235) (w 0x514460802b059e 0x16ac09386f70c12 0x129c25f84c70fbe 0x2a9401088ff0006)) (q (w 0x28ba093c407003a 0x1ee46e883010b0a 0x23fc00187df059e 0x63e00e8aa50042) (w 0x2b840aa82e909f5 0x20e41a9810715fa 0x63c0ea81c31006 0x51430488c10056))) (q (q (w 0x7455280030dee 0x63e01088ff024e 0x2424029887d0cd5 0x23fc199801d11b2) (w 0x49e093818f0042 0xd541ad8e211181 0x16020c7c02111fe 0x250452b84cd09c2)) (q (w 0x19ac65085ad03b2 0x23642c9801d154a 0x64601088ff1212 0x190455f80f916b1) (w 0x13346ec80d501a2 0x21f438f897b128e 0x19ac1ed840d09c2 0x243c015894114ae))))) (q (q (q (q (w 0x19b4001801d154a 0x23fc48488d90b26 0x63c0c888c10042 0x34609383330cda) (w 0x1f7c41c80870a81 0xd4c40181d5037e 0x1d2c49f86d910e6 0x16b420b84a70926)) (q (w 0x3304231855b11d2 0x9c46a68a8b00e6 0x236448480530b26 0xccc00e8aa5121e) (w 0x34448981270006 0xe460802111fe 0x164c5ee8b1f081d 0x236448480530cb6))) (q (q (w 0x23fc0688913024e 0xd74001c0030042 0x14d40718c0681a3 0x13bc0ea880306ca) (w 0x235c430840f099a 0x7448788d91212 0x344474831d1182 0x19744898a8d094e)) (q (w 0x8447f8bdd0b0a 0x38e00188970cd2 0x1d0c304846317e5 0x16140718407065a) (w 0x19a4253802111fe 0x23a44878a8d082e 0x197400e8db901a2 0x2f82068c003112e)))) (q (q (q (w 0x14ac401802b0bc2 0x19742d68b771226 0x2424068858514ae 0x243c01088ff11b2) (w 0xc74460801d154a 0x1f12001c003112e 0x29fc0d1401d923a 0xae2898d708043)) (q (w 0x34600380ab1cb9 0x34ec3f485851765 0xac199866501a2 0x2c944d5402b82ea) (w 0x1994400865b0432 0x6cc03d86690fda 0xac3f587f102ea 0x2ca463140d1997a))) (q (q (w 0x1a4033866901c7 0x38a07cc171001e 0x1d424a40e3801e 0x11c43fb84b30112) (w 0x1ff43f380e308c6 0x9d43f187f10582 0x1efc0dc80f91b32 0x34400381710386)) (q (w 0x3c02015c02b0fd6 0xae01580758cc2 0x346495871b0bd5 0x24fc392829b08a9) (w 0x69443e85eb094e 0x55434087ef01a2 0x1f943f887f50ffe 0x2c9433080030056)))))))) (q (q (q (q (w 0x20142f085131ae2 0xae33288010cb6 0x2ecc2ba8c650659 0x19a43fa8585081a) (w 0x3c04015865b0cc2 0x129c43e402b8cc2 0x21416182190dfe 0x1ffc1e0811b0fd6)) (q (w 0xac18e87ed0fea 0x20042f086610b6a 0xaa068c8050cca 0x34451340e383b2) (w 0x196c01580e30f7e 0x197c001402b80ea 0x34632b800280eb 0x462071c6610005))) (q (q (w 0xa8207cc78b0ec6 0x393404281551ee2 0x285c3268bea8233 0x284c42682490742) (w 0x21c445411b8782 0x21c47541278f92 0x18d458e418f8fc2 0x251c33b41918ad6)) (q (w 0x2e447a786d30b92 0x2354320882b0342 0x197c5f5807b035a 0xd2408d83a10566) (w 0x340098d7711ba 0x1fd408680170cae 0x7c1e083e71366 0x55418e83e11112)))) (q (q (q (w 0x348c061813c833f 0x307441541af8746 0x285403d82e90592 0x6bc08d819f0566) (w 0xd2450989b30fea 0x22241fa83c107ce 0x46e1f083f7063a 0x5541748c031055)) (q (w 0xe1c7ae83a3037a 0x22241a4820104ca 0xf8432b811b063a 0x284c18e801f07ce) (w 0x9c4061411b8782 0x46c16a82d1142e 0x9c43d88d248187 0x1ec45a0411b8da2))) (q (q (w 0x9c41d18c8100ca 0x14ac5bd419f8782 0x223c7578b62835f 0x2c0441841af835e) (w 0x54c29581af0f86 0xbc2c281dd0caa 0x8c44c3807b035a 0x46c0cf81f104de)) (q (w 0xc8c3688145154a 0x5540c983a3193a 0x2c743048c8104e2 0xf0418e801f1c16) (w 0xf9416c82b70186 0x285c6d082d5142e 0x11b85aa 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1982578),(2,14794586003383372562438),(5,1026919682631073927),(8,8412526041763293757582),(10,1026919682631073939),(12,44131105699797614385815567),(14,3837278590188277342222),(15,14362787926),(16,389297484450790414671770269821276755476486),(19,71946777681974904421364665488796540957),(20,1117025764334076089),(21,123709487775768),(22,122406174417886809864421391),(34,13892198415),(35,16241868957),(40,1117019163707097185),(41,2039994),(42,133603548848192),(43,125359493865611),(44,86748065148960638346387478),(45,32946918298133546993516578),(55,100067303481398),(56,16616688715103144019930474951534026758),(57,15168282794),(58,1892466),(59,2028481148540997140141485374849055),(64,127007485976711),(78,1040434330005020807),(95,118210385412143),(96,963876435344416913),(97,1094492370148745391),(98,963870386419859479),(99,3123790691585283222598006444777503),(100,8929251076100085792921),(104,2039922),(109,86448526675474818955157523),(113,1761394),(114,282270278373146871828672757766),(115,106115422896287),(116,1040445325121503367),(119,9187568535829147361433),(124,15200986414275600187409),(127,1067474620272427155),(130,2398324453952106733582),(133,1425454),(140,747802229045757543998701166609),(141,7896075761091987497132),(142,7896138809285666750528),(145,14094147738),(147,7600878292668978028559),(149,846820506821127387566534443087),(150,2398346971951317467174),(157,238048629948463),(158,1026919683100868776),(159,960738189015586725194300145681),(160,8929066404873044705419),(163,9187523490486085394585),(167,13758849199),(168,927847082864812096),(176,163425615864559321056148537350),(177,102815747006621),(178,932350687727312960),(179,8301976199303757439023),(180,1695927),(191,460550267830307604527801688089),(193,7637645654190589665302),(195,3800466176732373336143),(197,47688082829932397457944366957449158682),(199,9150512881256066441231),(200,8966067985459640164507),(202,851283146058375312),(203,842273747377537171),(204,102816082141259),(213,826974172819597133426425659462),(219,120959903695019),(227,103367622153040725921095702),(246,873790146729820294),(247,873792345753075846),(248,873796743799586950),(249,124804368777350),(252,14905419600110310195234),(253,873791246241448070),(254,873793445264703622),(255,873797843311214726),(262,8412557569709665673355),(265,2089335797133173826439968242941962),(269,68311208714765065155330182),(271,7932924206644854997131),(272,794794078917043190207840010269),(273,10847144912192706764806),(274,136354273886236),(281,1035927981531660455),(282,1035927981128999046),(283,1035927981531652230),(286,932325396946477086),(288,8782530966338704686193726175043598),(294,238048629981231),(298,1121515068297052238),(300,16644907145),(303,118211392954503),(304,4464404830053416173606),(305,1342104577746755594),(308,1072086299601892661338254336017),(311,102816082485383),(315,157793945133148),(317,3033037474736217297269997036726999103628779534),(319,1771099123350428106766),(320,29319698112926089977380876),(322,297137347494716231541116469282),(324,11437526291493953937430),(326,13892771987),(330,102816753836205),(331,130302598029450),(335,931042139757982528364947710013),(339,1026934527514230811),(341,8929156476865927864474),(343,1072108970797933207916078424086),(354,1013430877001801922),(357,1117016415599550618),(367,864792845160399020),(369,105564995960976),(370,6789194545579405934697),(376,15839207605),(378,56523776109112460556099606),(379,11289920815357093109778),(384,15168037003),(385,1094477525197996179),(386,6774572421017909044438524787998786),(387,1089971177462849682),(388,74961665921321318558793817),(390,106115422396525),(392,222109201236019),(394,1013409982387240984),(395,7626485626920758319577906935300162),(398,1581239),(403,846820507706706249576388157522),(405,111230326025547615251996720),(406,1117025764334338260),(407,6899883960038326525966),(416,8486466157489234174016),(417,2332724718724998253256490438705158),(418,9150593984536695742522),(422,4464359791307088150553),(427,6309002671831384244241),(432,7748326118632310038542),(435,9150427321111833264248),(436,864770849491124248),(437,614085965161266737853063626782),(438,136351925076083),(439,9150548933144977547322),(440,7453178213453494149142),(441,15167496267),(444,1657452763225268271),(446,9150296712868308394014),(448,1094476972153380953),(449,1116998273120780440),(453,12618117929805699014681),(461,851278747542053002),(471,13557522589),(476,247606446115881701997610811420),(478,873804443132747949),(479,106115422896285),(484,824254950284402785),(487,102816283877533),(488,103366643671179),(497,1089984921358196890),(510,1012721392766761445256419581966),(512,16376406221),(513,16711852220),(518,118211795763354),(524,36573806464478870050832398),(527,9150427318912206028920),(528,4464630027627306311705),(532,4929190098728207766750648266244231),(534,8560329705973458714759),(535,1040449725315760270),(538,963883583378350214),(539,1035941177416278150),(540,71637267482341324170477710),(544,11437274089914821189654),(545,1094480272164970560),(546,297137347494756763937762803746),(549,237501491576880),(551,14564319433),(554,130568453148416927244681254),(557,136355079987368),(559,3579064710501933449263),(560,73449401720558669591036038),(563,181424519471114),(564,8412728726839155613899),(565,13893214378),(569,124258706907275),(571,8338838092425132892174),(573,257522661221303457866307723295),(574,931005871429888218025383362614),(576,1116992773347090489),(578,3210102802481504575502),(579,8265136754352538648718),(580,8486322015906839584791),(581,133056813514957),(582,134700644655253),(591,1441218405574451217),(596,15052993570294656000066),(597,436896997912944662),(598,18943588268311194510422012578941386775),(605,1035951623716331725),(606,8412670175645416308881),(610,8412728724089973784721),(612,31133049948876931300974609),(615,123159329751184),(616,716156463526002742),(619,8929066404871970963595),(620,2398346976348290105366),(622,14362820694),(623,1522279351851835410),(630,1089988771796639890),(637,102816284008602),(638,4464575984431777759257),(641,9150449853955188408377),(642,8486434621845811880075),(643,7748069404107633582094),(644,93469629595694),(645,67705675555992466268741662),(646,12618117935304398225478),(658,995406580874035354),(675,9187505488733838868674),(676,8412692696941886718105),(679,465561775549399984620713495498123246845983),(683,111227005224248702539268126),(684,9187505488733100589209),(685,9187505493132019597506),(686,864777993162448926),(687,3984852540028033908753),(689,1117015867454570701),(690,1117015867454570648),(705,1089994819244777677),(711,133055269789853),(712,9003001943873110376496),(713,1026944424931295426),(715,120958292951208),(718,117570471175457090184601610),(719,2914918868504595914774),(723,36573806509521463998349329),(728,23757471843),(730,1859799),(731,475423984420481293670821388302),(734,12322861933837510909966),(736,136355079848104),(741,103366643630126),(749,15101214874),(756,1089987120515678387),(759,136355080093896),(760,8486213898727913283599),(761,8301998709604642701335),(773,4021809089018348453932),(775,106394622747099001271402576),(785,1022573837773095336522956595222),(786,1657384041802375185),(790,133605898068155),(799,4464580488032076292121),(805,193520556802127),(810,123159127916625),(829,1657384041869484079),(836,31133049957884130555584529),(843,14351864145614343323654),(844,8486466158039661658246),(845,113262180851790),(846,14647012050793696149510),(847,14315123789751604543522),(848,7342448203917374709791),(849,14942159955973048975366),(850,15089733908562725388294),(851,15089887040847405711394),(852,3449143),(853,3984933612520189952047),(854,3514655),(856,1860017436120989718),(857,113648177664763678119362614),(858,1657391190574424112),(859,15054083459546891345990),(860,3481873),(861,554652149554246349471216975898),(862,102266796138550),(865,3449113),(866,3514649),(867,3547417),(868,1292558934397468686),(869,3416349),(870,3547421),(872,13087760559),(875,9150593972441799458873),(876,3547423),(877,14647165183078376472610),(878,14794739135668052885538),(879,56523997470041351514079371),(880,26576044090),(881,26844479546),(882,436897547668733966),(883,3186983),(884,7416487435122425118868),(886,10589421956753596620825),(887,3186987),(890,8338919224295212269702),(891,129757540212911),(892,3837359664879322538031),(893,3481903),(895,3837283081693209870350),(896,968374535870169230),(898,1035928528602734689),(899,1589801458478759958),(900,113809588076679),(901,16624574910307145563291670),(902,11142189240628413808657),(904,3547447),(905,1441218405574606903),(906,13872496542762075086873),(907,26296165934664916056399889),(908,80273610948675),(914,468418346074177584),(915,105565264421008),(917,27381350458),(918,14647165200672710262850),(921,15052993570294320398402),(922,3252579),(923,9150404801458388541468),(924,932341341543014539),(927,15101026477),(929,1089992070465749194),(931,2951834876848101343246),(932,3514703),(934,4317051569790614134802),(936,3383639),(937,3449175),(939,3514711),(942,9150296712869919252510),(943,102815478431790),(944,711649014735487006),(948,3023201),(951,1035908187906162790),(953,1116972981198831736),(956,1441254696840339512),(957,3449191),(958,1400676665629884454),(961,58639654547857848767987850),(963,133606502006963),(964,2040035),(967,486445940870938703),(968,4464575980584158298129),(971,3383667),(974,1616849446132883526),(975,3579082725447916797974),(976,9150269686871960772624),(978,10588822942266880737311),(980,136905506914492),(985,13893181582),(986,1441187618846343197),(987,176478864670768),(988,486432744583692336),(989,86444025931174699101011982),(990,1035929631336022183),(995,990907379427532979),(1000,932338591153078406),(1004,1860035030454779974),(1005,126456320385126),(1020,130870020295329207393058863),(1033,1000285777286429109445917474850),(1039,133604220297363),(1050,810742502202261534),(1054,1585333595798167632),(1055,13577290080341602082863),(1057,819735405792378934),(1059,837749804301860922),(1061,864771402066083904),(1065,927821796849270862),(1067,963869287847886934),(1069,1008886590141939808),(1071,511841506800300719987525046715560516452374),(1073,1734183115005848895502),(1075,4464575984982204809263),(1077,1035945575999725773),(1081,11806790008317904691256),(1085,106115490054193),(1088,8929156479064548163719),(1094,2398342467800860409870),(1105,12618009843414642122777),(1108,914336839779131562),(1125,2398346971950243594254),(1128,13893132430),(1144,13893181455),(1154,1013427028039540891),(1164,58639802157848032563159194),(1165,1504255607157899334),(1167,614087778550032180345963929630),(1168,1026942225639678146),(1169,113813011112078),(1170,111228259737975696661471312),(1171,1360112928807968785),(1172,3383655),(1173,3383583),(1174,2629919),(1175,614085966046746482738434072614),(1176,3984857051327128535054),(1177,1117019166458323040),(1178,9150621011629736509529),(1179,4464580488031405129753),(1180,6420237140058287759494),(1181,103366643605651),(1182,194068164837424),(1183,3547457),(1184,74962330067183108582080706),(1185,2941215),(1186,2398328957551734112270),(1187,3449209),(1188,65289410679054060817121415),(1189,4464634540573453647919),(1190,4464634542775027302448),(1191,3579082729848245289008),(1192,3383599),(1193,4464634536726975152184),(1194,4464575989930946658329),(1195,4464634536726706651192),(1196,13872496542763082063959),(1197,2892063),(1198,3579082724899234766870),(1199,1089988770118492299),(1201,113810125013131),(1202,7896044216647773003834),(1204,157786428866640),(1205,103371053621237204633706521),(1206,1035907085978312785),(1207,711647912471961630),(1208,927825645609418830),(1209,1292599620019126359),(1210,4464634531777360625712),(1211,3481959),(1212,3579064711049407315990),(1213,14765670607),(1214,1933507),(1215,133605428486346),(1216,63475210247860176364396688),(1217,74961038556363733322481784),(1219,102816082608270),(1220,11142297321521979711530),(1221,1103515515208040650),(1223,1094478076094898346),(1224,175926222979119),(1225,5350195369497797992497),(1226,8412634141899722317971),(1227,193520556769297),(1228,15200662105623265550384),(1229,8965991420966902775942),(1230,11437526296992653131814),(1231,1288077325875011598),(1232,8486430102296889712670),(1233,1771099123350428139534),(1235,16375980203),(1236,121508920557632),(1237,292764765259087886),(1238,1035945575462789254),(1239,1771099121151404851214),(1240,2398346971950243561486),(1241,869297544836251801),(1242,7158187983745028841627),(1243,963850593868234838),(1245,1089973926376087722),(1246,3514721),(1247,3579082724900442931247),(1249,3481935),(1250,24181431311148993462222862),(1251,11142743207571903340558),(1253,6899883967736116011039),(1254,8412728729037776216258),(1255,1040449725315760209),(1256,8412683688093565903002),(1257,8264857495984155508782),(1258,11437814539463432650783),(1259,8412728724089973891266),(1260,8301989711202151415872),(1261,878304192523108507),(1262,193520556802065),(1263,1802435),(1264,3383607),(1265,36574286156372784414244886),(1266,4464634531777360658488),(1267,2629943),(1268,2398324453952576495638),(1269,1292563332980850710),(1271,1876188),(1272,1292580927314640918),(1273,3247018808625449877526),(1274,3088727),(1275,1771099121151404851217),(1276,18438295717155610424459286),(1278,7896026205551691227270),(1279,3547439),(1282,125359158264002),(1283,9150593984536427307062),(1284,788223404620898439),(1285,2398328961401300049958),(1286,15101214922),(1288,869297544769192109),(1289,1876156),(1290,106115422896282),(1291,869297544500707496),(1292,102815008735374),(1293,7084265876919165763648),(1294,102816149790886),(1295,842269348257251467),(1296,129755929600175),(1298,932341340804694166),(1301,2398346971951317434382),(1302,3383631),(1304,8412584594056007590023),(1305,2744607),(1306,3247018808625449869326),(1307,2941271),(1309,1026944973747470510),(1310,8486340029205837258813),(1312,1612355193964904486),(1313,2398328957551734079502),(1314,4464634540575601393744),(1315,116560246309013),(1316,842269899086766219),(1317,96768768483467),(1318,8486340030308973068315),(1320,3481969),(1321,355825054573084689),(1322,468427693466451985),(1323,1851597),(1326,1441187618644942865),(1327,1585333595798208599),(1328,188022327369750),(1329,8412683687543608795336),(1330,8782530970267750569991162705494047),(1331,103366642786347),(1332,968387732895285383),(1335,12550758446),(1336,102816753819802),(1337,16624574905800796888285198),(1338,2028404386284037923462673126735878),(1339,355822855549829137),(1340,15237537589268316872726),(1341,13872496542762679066649),(1342,9150593954294085918775),(1344,8053899350),(1345,16710942806),(1346,66494720499940390758244366),(1348,136355750281302),(1351,2398346971951317467150),(1355,1116976274834137143),(1357,14094557277),(1358,120960373448863),(1359,113257751429198),(1360,87421509361679),(1361,13208332681418425950255),(1362,16242229475),(1363,16376365165),(1364,15167873163),(1365,15167996013),(1367,13893157006),(1368,15167774859),(1369,842273747377578119),(1370,96768164479022),(1371,13577348630436500594705),(1372,1693419987257720888),(1374,932356185352691847),(1375,102816149790862),(1376,202864257859632),(1377,14765482157),(1378,247607957310063223079140941863),(1379,7084369466306188484638),(1380,16710811702),(1381,124259646652605),(1382,129757137608891),(1383,8929070911221921120426),(1385,1026936177319018690),(1386,3984965130019792044046),(1388,118211057508499),(1390,1117027414004408500),(1391,2398324455052692103190),(1392,2398346976349900914710),(1393,36574286174413023661793297),(1394,14765433011),(1395,1360122824748253222),(1396,120960373448851),(1397,8412683686994054299790),(1398,15839494325),(1399,103915594293390),(1400,96218677321870),(1401,14764630043),(1403,7852630109),(1404,118211057238167),(1405,95662813470735),(1408,486442091975933969),(1410,1103514963975757970),(1411,124258371403944),(1412,1026940025945292994),(1413,12550815901),(1414,14764843069),(1415,7158129427602614665262),(1417,102816283967647),(1418,14430060714),(1419,1597594),(1420,1103501219409182857),(1421,14094557338),(1422,134155184119995),(1426,1116998270905163831),(1427,1982669),(1428,133605092835482),(1429,15101173914),(1430,8412728729038313152706),(1431,15101214925),(1432,936862535503962271),(1433,130306893562027),(1434,8412728726839155589314),(1437,1072112596985051201050039861270),(1438,1089988771125354635),(1439,31435871654542306642878486),(1441,14094393483),(1443,1094477526070542490),(1444,1117025764334338265),(1445,120960843423946),(1446,1121499673859096746),(1448,134155184070837),(1449,1679514),(1450,13960339654),(1451,1585320401323089945),(1452,16376406204),(1453,6715263390866586460175),(1454,6715398548333900587023),(1456,3247018815222519644182),(1457,1288077325875011610),(1458,1288077324264357913),(1459,2066283061724846407694),(1461,58034047809302028981575737),(1462,103366643826847),(1464,468427693466714160),(1466,3579064714900986707990),(1467,8412728726838417309849),(1469,3579064711049407315982),(1473,136903963140277),(1474,15168299213),(1477,9150679535333000208423),(1478,4464503924087350042638),(1479,1657384043480358991),(1480,3247018808627060531226),(1481,1094477526070411403),(1483,3984965147614998364240),(1484,238054669541398),(1488,235851754438735),(1489,36573991003987097997140038),(1490,837756952133451792),(1491,114363102478471),(1492,3984965147614125834310),(1495,4464575984431777832985),(1496,1612355193965133894),(1497,120960708993171),(1498,1441187618846277661),(1499,136905507045596),(1500,133606166577322),(1501,103366643761311),(1505,102816283877515),(1506,436899746692022342),(1512,1657384043480096815),(1515,11437373169657520209951),(1517,4464575989931013840921),(1518,133056008208589),(1519,4464580488581832212536),(1522,12322888965331752706122),(1524,4464548965583463874585),(1525,1099011912694718642),(1527,1441187618577834009),(1528,102816082632846),(1529,3984965138268276998214),(1531,14295728282),(1533,13577817069120519995481),(1534,2914878328411368275999),(1535,106115422830746),(1536,7158129430352400441490),(1537,3209985700644520189978),(1538,106394622720041111435591705),(1539,15201107975181051633720),(1540,12655457293009133510712),(1543,120959836577951),(1544,127243907144476693860114454),(1545,544730190538629478712951111702),(1546,7626953570371634206016490371997718),(1547,113813011087375),(1550,115462278439071),(1551,13892698183),(1553,8412733227689466986690),(1554,1017924578943811722),(1555,102816485294234),(1556,4464634536726975143992),(1557,9187541523577433555138),(1558,14764630091),(1559,819754099772031030),(1560,1504253408134668358),(1561,8296332496021207130562548075782162),(1562,3579024175354226065422),(1563,193520556769359),(1565,9150512907648506642489),(1566,36573585126071831024336951),(1568,819708464468508697),(1569,1860102650487038022),(1570,14765252747),(1571,14765482123),(1572,13893156879),(1573,106115422896298),(1575,136355885252787),(1577,995407130697097394),(1578,134706483789994),(1581,1089975025887764626),(1582,9150422813657874776121),(1583,1657448921243123792),(1584,8486322025807343886504),(1585,8929066404872709161106),(1587,16443416783),(1588,1089992070465708237),(1589,16376406077),(1591,136355885244596),(1592,12550750365),(1593,129757137559709),(1594,1026931779137937562),(1595,1040445877025063113),(1596,1040428282691068039),(1597,9150648031032437604531),(1598,15089887047994768236578),(1599,240186967199489090452912824335),(1600,103366643802266),(1601,436899746692022286),(1602,87421443268750),(1603,927828394523099279),(1604,8486322025257252274310),(1605,896312544523829383),(1606,14765605011),(1608,9150449851754554531870),(1609,3579064711052628934670),(1611,109413622153383),(1612,7637771781922016583734),(1613,1040428282691272873),(1614,103366643761299),(1615,15975240682192081371148),(1616,1026944424662982850),(1617,1026936177184751770),(1618,1103514961828012178),(1620,1950152650117210126),(1621,118208171499662),(1622,68917073743777711762563266),(1623,873796744135131270),(1626,614087780985245649635946004536),(1627,7158124910807975280774),(1628,113812541137055),(1631,614087780985137544553192095774),(1632,15168299178),(1633,837748699420827695),(1634,6973639411135840378894),(1635,11031603344631304355874),(1637,202325776760880),(1638,292766964282376206),(1639,56523849801464234482458638),(1640,116009148244110),(1641,13557293213),(1642,13556883499),(1643,100953571006987251344818190),(1644,1089988771125084306),(1645,8486511180284925698087),(1648,62266542610596733110403098),(1649,927828394320977935),(1650,12322888959833724805134),(1651,1657381842778980369),(1654,7600896314770914394139),(1655,3209985700644520189966),(1656,1504255607157899278),(1657,927847081589481519),(1658,7600923336362504347663),(1659,711647910324215838),(1662,8265069173412978876431),(1663,8412584591307564245127),(1665,564559297937638673671957897362),(1666,837756402579759239),(1668,614087780320919616370755772463),(1669,4464575989930946650137),(1670,1117025764334076084),(1671,864790096045736000),(1672,7084337941660231131200),(1673,972895730300797075),(1674,15975236182441684312081),(1675,4464404832802530803734),(1676,864791740279365696),(1677,7084391984856363483200),(1678,111063292403859),(1679,1094480267869478976),(1680,102816753819818),(1681,101716571013289),(1686,15168135341),(1687,15168037037),(1688,842269349196808334),(1689,4464575989929402900497),(1690,3579082724901046591502),(1691,869296993334673424),(1692,788217355763310608),(1693,968370137823658119),(1694,9187505475537685807239),(1695,968383331963191431),(1696,73146948904731627220058258),(1698,136905507045564),(1700,8486321976872633163830),(1701,102816485359786),(1702,124258371461295),(1705,792729753027223687),(1706,788223404620783751),(1708,13577348633185682464815),(1709,106115422945456),(1710,13578244911082636845104),(1711,1067450430144184464),(1712,136905036882101),(1713,1121502422638133417),(1714,120960373448861),(1717,13960339598),(1718,869297544030929050),(1719,9150422813659485626426),(1721,9150404799260976144438),(1722,136355079921832),(1724,1008923974476701785),(1725,1117015863091470423),(1726,15101149331),(1727,5829855740962542395422),(1728,117112015798416),(1729,873790147602374790),(1730,1117015867252736089),(1732,468418346074177553),(1734,9150675054829426393177),(1736,123709823844433),(1737,226506375299120),(1738,127004197142558),(1741,238046347968526),(1742,31133418919791602235465750),(1744,134702725243055),(1745,927841585306673206),(1746,7600878300365559554063),(1747,1026934527514329230),(1748,74960522106096258035064984),(1749,123157785501792),(1750,12322888965331752706062),(1751,869281594937565214),(1752,1013427028308377744),(1755,932341339932188702),(1757,8929070911222122463402),(1758,1116991675178483832),(1759,1035945575932084363),(1761,129757540491419),(1762,129757473153211),(1763,15839535292),(1764,124806650757288),(1767,1026919682631073959),(1769,12618117929806504124441),(1771,9150548930945954291766),(1772,1693419988130259000),(1773,873801694353686703),(1774,123615100178952994481725446),(1775,120959836577949),(1776,788223404419457159),(1777,105562780344367),(1778,16617317549041412627748213487919570978),(1779,614087780690106756606738104456),(1780,12987516721075380150302),(1783,711647909250457630),(1784,1612355193965133862),(1785,1040437628540108969),(1786,7158178970498392998043),(1787,5608458783280471924752),(1790,7600743172038122463310),(1791,846779546028318867),(1792,1026919682631098536),(1794,792729753094529159),(1795,8486430115490425069607),(1796,837768498281513075),(1797,134156257861819),(1798,995407130697097386),(1802,963853886832238615),(1803,1008905284121591904),(1805,963870386016215063),(1806,810742502202146832),(1807,1035926881885814886),(1810,9150620988537844391975),(1811,1094476967924981783),(1812,12322780866295170981919),(1813,100949106358957323512569887),(1814,11437373169657520111647),(1815,3367548648892260790728930442054176270729756678),(1818,3837278587440035397649),(1819,4464575984982204735513),(1820,175926223011887),(1824,2914801762269296582678),(1825,1288072927291629590),(1827,2398328957001978265617),(1828,797194314018463800),(1832,12550791325),(1836,91284893901607603404111910),(1839,123617129618052973334986786),(1840,120960172122269),(1848,15101190291),(1850,932341891634380939),(1851,14765645971),(1852,842269348726972551),(1853,932341341542989959),(1856,13960339591),(1859,9003105580547723968659),(1861,15101264080),(1862,15839371434),(1864,1657381842779119633),(1865,767579348133044891700750114838),(1867,113259362132049),(1868,3210026235790281293849),(1870,11806790008310522642478),(1871,9150454359204419666040),(1872,10551929466763308425241),(1875,1013416031513165840),(1876,2914878330610391531537),(1878,9150404794861318774800),(1880,7600923328665922953231),(1881,3984933619667955097647),(1882,486445940870971471),(1883,31133418919791602235465802),(1884,7158160953350030549130),(1885,468427693735141424),(1887,123314123386407213708361757),(1889,11843201539279130247199),(1890,26296534905579585715617823),(1892,927844337978490958),(1893,133054732910670),(1895,113643491624268673533354039),(1896,13208332681419566997542),(1897,9150512902143969075257),(1898,74960116241692341310070841),(1899,105565599457344),(1901,932332544376094855),(1904,113648177664765879021682744),(1905,99517682008208),(1906,7600896314764337471503),(1907,914274157146095633),(1909,111611772813446),(1912,102265185525790),(1914,133053390503966),(1915,9150422813660022513722),(1916,554655172496268449266531500182),(1917,1017906985616687238),(1918,1035933475532513344),(1919,8338838155103873089670),(1922,614087780985245627645176692792),(1924,15101263953),(1925,102815679758382),(1927,3579064710500725284886),(1928,124258371461259),(1929,468427693466443793),(1931,9150675055377437327504),(1932,166583260020784),(1933,102264246001680),(1937,12322888959833657188366),(1938,102264782872600),(1939,188030850195478),(1941,7158178974346951868550),(1942,968387730009702535),(1943,8486466127797655748697),(1945,26599578120813522855338001),(1946,1035907085977919535),(1947,68311946670107403721367690),(1949,2914900848057698721809),(1951,127007485706375),(1953,1062973771638857883),(1954,1116998272919207993),(1956,3579082724898160984081),(1957,235851754471503),(1958,29319845682378930330525721),(1959,2066283055127776673814),(1960,927828391167139870),(1962,11807033199947460124720),(1964,1945612218930692113),(1965,8486322008206566809616),(1968,909829390988296291),(1971,468417796318363665),(1972,4464575980034402484241),(1973,2914878328410294370321),(1974,58033752472213224987942950),(1975,31132754692872166214721561),(1979,96768432914478),(1981,31131869222130632009891854),(1982,8560262142083443318919),(1983,107214867251356),(1984,8486322025807343861928),(1986,1288072926217814033),(1987,2914878330609317625873),(1996,1013415479945461784),(1998,842273747377438855),(1999,87421510402063),(2003,26297162157915291007500302),(2007,7084369463005371957271),(2014,5718846487907151372302),(2017,16241942714),(2023,2398324453402820730905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576148 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf9c18e82711b75 0x46e1e080c30236 0x30c08d82651375 0x9ac4dd40c3863a) (w 0x19246d4411b863a 0xf0418e89a70516 0x1ea46af8da8828b 0x8041e0831d159a)) (q (w 0x30c0ec8585033f 0x6920d7c1d70236 0x300c36c822796ba 0x255c33a896f0f5a) (w 0xe8a117c6bb0a62 0x7c11782e904d6 0x6f40d780c30782 0x8be18e834903a6))) (q (q (w 0x1f5c418808519dd 0x2b342bc8c29111e 0x2ffc50a828f05d2 0x6bc00f822f02aa) (w 0x74c0de80c30216 0x89a117c31d0692 0x2c043e142279806 0x1db436c82271bde)) (q (w 0x55435d8a5f0a62 0x18242bc82e91ada 0x382c58e8beb134e 0x46c00f822f0c82) (w 0x30c18e810b035e 0x89e1a481d3037a 0x1b4c3548b8b1c59 0x1f8408b8085034e)))) (q (q (q (w 0xdfc11388991076 0x42c08d801f0692 0x74c0de80c3063a 0x1f844ee8900844f) (w 0x356c1498786845f 0x46c1e082271422 0x64c5dd81dc844f 0x30c6ad82db033e)) (q (w 0x89c0a28d6d035e 0xe120a2c3c10236 0x46c11381450cae 0x46e18e82070402) (w 0xb742c2858d03b9 0x194408d8a171ac6 0xc1c2fd8d1c828b 0x382c18e8657159e))) (q (q (w 0x33620cfc3c1028a 0x181a0d7c5fb0742 0x67c17d81af1152 0x51470587890cae) (w 0x143c07580fc833f 0x6be1bb833081fb 0xb7433f85a903b9 0x285c6b1824f04a6)) (q (w 0xe940c980fd035e 0x46c1e08145033e 0x17a42fd8c1c81fb 0xf04705831d159e) (w 0x356c0e08d5e828b 0x39c0a28203063e 0xe844c040e79c16 0x7045b68ca50bd2))))) (q (q (q (q (w 0x3f40738651159e 0x195c06183c1063a 0x3f62fd874281cf 0x2b3c58e864f159a) (w 0x2e0c1e08657063a 0x132447040e781ce 0x21dc47e888f0fae 0x3b8c6ad41458caa)) (q (w 0xf0418e8acf1b76 0x9fc5338b668327 0x3d6c27e87dc833f 0x6be04287bf0fc2) (w 0x389410c835b1001 0x67e0d789af033e 0x208c41d8baf106d 0x1aa44ea42078fca))) (q (q (w 0x3cd436983e70432 0x6bc0cf81a7056e 0x18520cfc31d040e 0x251c5288671061a) (w 0x178416186d30daa 0x22643e48895034e 0x81c0cf8d7316ba 0x7c0e2810b018a)) (q (w 0xc7407380c30782 0x381c27e419f83b2 0x222c47388eb0fee 0x193417e8bea835f) (w 0x39c18e866b044f 0x6bc0c88a9a848b 0x3c3c1d38acf14be 0x336c712825d0ec6)))) (q (q (q (w 0x69c4d7827f1256 0x9140cf8d850782 0x30c0858207018a 0x64618e801f01ce) (w 0x234402c82a70345 0x23f42f0892e848b 0x912132c90119b6 0x9946c283c11426)) (q (w 0x25c0d7807b018a 0x30c08582070322 0xc7400f80e7033e 0x2c74318866a8323) (w 0x1aca122c31d01ce 0x1d94388894717ae 0x9142bc85a10eda 0x64415b83e70692))) (q (q (w 0x67c1328d850782 0x39c061810b040e 0x646174831d003e 0x15e44bd8f0f035d) (w 0x24ac26a87630b42 0xe940aa81a316c2 0xf0406282070322 0x30c08582651b0a)) (q (w 0xc7400f80e7033e 0x60e0ba81828323 0x30c08582651b0a 0xc7400f80e7033e) (w 0x3ec58d42078322 0x2c5c4b18edb03e2 0x2002122c17516da 0x9b640287bf156e)))))) (q (q (q (q (q (w 0x226444a8ab70f91 0x912145c26d021a 0x6441e082070206 0x1c54186832a840f) (w 0x9b444a89111e6a 0x251c1458b75082e 0x16943b3876514a2 0x70410381af0caa)) (q (w 0x7c08582650322 0x67c0738d85063a 0x35cc0c141918186 0x60e073831d003e) (w 0x69c4958763132d 0x1f240c1882316ba 0x222c00f8d730186 0x68a0cfc0e7063a))) (q (q (w 0x34740aa8c9900b2 0x60c411846f06e2 0x39c00f8d730782 0x16618e888b033e) (w 0xb0c0c983571045 0xc743e48869038a 0x223c0c8865f0186 0x223c0ec831d00b2)) (q (w 0x31202cc31d00b2 0x222c02c8103048a 0x336202cc31d0782 0x118c0c1c1751a3a) (w 0x1d8c51685bd0cbe 0x71444784b10b4a 0x7c6b981910782 0xc74434808901ce)))) (q (q (q (w 0x223a0cfc0590186 0x118c24885a5141a 0x12cc24a41af89aa 0x24ac4e18763035e) (w 0x3e1451a8b8d0daa 0x35cc0cf80c51046 0x1fb40738899003e 0x30c18e88690112)) (q (w 0x67e18e87c900b2 0x223c0628f0f1045 0x1640cf81d90382 0xc7400f8d7310d2) (w 0x20ea02cc0e70186 0x5545b187e50842 0x1c4419d82e9074a 0x104428d87590db2))) (q (q (w 0x36ec01485f90bba 0x92412b865f0006 0xf0416e83e70692 0x1d8c6024029863a) (w 0x146c5c887510fca 0x1f944de8c04833f 0x6be19e8f4f0e1e 0x2d82103c50b1059)) (q (w 0x1ec1038b670c52 0x35d412c849d01ae 0x6bc10785dd0bbe 0x1e42bc819f0822) (w 0x17ec2fc86090c1a 0xbc40aa806b163a 0xf9453883291a42 0x285c0e081cd0692))))) (q (q (q (q (w 0x34740f7419f83b2 0x22a20d7c6071e22 0x10c0d781cd8bf6 0x3041e085d50ba6) (w 0x67c6ad80d3019e 0xffc50b82270006 0x31401485c108a2 0x1640ec81c11b0a)) (q (w 0x7c08d80e70322 0x174c2ff41af863a 0x1a3c19283a50ada 0xa450b81af159a) (w 0x7640e08d85018a 0x39c18e801f00b2 0x6be0c883c10236 0x89c50a82fb19b1))) (q (q (w 0x1772103c11b142e 0xcfc107804303e6 0x10445b086a90c52 0x5dc0d189f30da6) (w 0x7c103815502f2 0xc6c28059063a 0x46c0738a17044e 0xc9462942078322)) (q (w 0xf040e68acd0d1e 0x3040d78206839b 0x67c6ad80d3019e 0x285c11381cd0006) (w 0x1646c280c50052 0xc7400f80e70322 0x3060ec81c10236 0x255c2d286230ec5)))) (q (q (q (w 0xd6c6b58f5101a7 0x3043f2883b1062 0x67c6ad80cf01aa 0xa450b82270006) (w 0x7640e08d85018a 0x7c073819100b2 0xb2a014c11b063a 0x39c32f81930742)) (q (w 0x16606180290322 0x371478b865301f9 0x197c1e0858516b2 0x39c1e080590746) (w 0x1a3a02cc0290322 0x60c5fb85fb189e 0x163c0ee817516da 0x39c06183c10326))) (q (q (w 0x64432f80590052 0x356c12382e08053 0x30c08d89b303a6 0x134c25040598052) (w 0x18342fd8939086a 0x3063358acf0bba 0x3bea073c5fb08ed 0x195467180e7193a)) (q (w 0x183405c84d30946 0x197c4d6810b1552 0x338c07340c18182 0x1ba425280e78caa) (w 0x7ec64e80eb0bf6 0x3041ff8aa90172 0x39a060c9fd0216 0x2d3449c85fb0d32))))))) (q (q (q (q (q (q (w 0xadc08580c10cb2 0x30617082531dc6 0x17ec2b886850cfd 0x100c24584ed0ab2) (w 0x3b8c5098657169a 0xf040e982e104a6 0xa44d98d5b0186 0x2c1458e40e78236)) (q (w 0x19ac2168a0515a6 0x241e08a13063a 0x1a142b840fd801a 0x17ec07e8beb18de) (w 0xb841298ee30742 0x304004800d01ce 0x75c0e981bd00b2 0x46c4d9831d1ab6))) (q (q (w 0x16601480c30782 0x181c3188e0d1639 0xc7402c83a3159e 0x74c6ad80c31dc6) (w 0xa41e0811b1366 0x3dc3188ca480b3 0x1646e18acc8183 0x356c7718d0c80b3)) (q (w 0xf0408d89b303a6 0x64a073c0290186 0x18b43c480e70bf2 0xa406181d300b2) (w 0x249c4a880f880b3 0x3f67ad870a81cf 0x338c41b865f07c5 0x3e44a882a11312)))) (q (q (q (w 0xc7441187c31062 0x3e65ff825d142a 0x338c07e865f0555 0x39c3e4811704fe) (w 0x2ffc12e810b063a 0x1f5a073ca1505d2 0x3e4073888f0e2e 0xadc085831d1dc6)) (q (w 0x6f402c8bff04ba 0x26cc6ad81d703a6 0x7c061811b0052 0x8fc1514029863a) (w 0x1b4c35482111c5a 0xaa02cc6d50df6 0x7643e0402b820e 0x3e630d8d0c81cf))) (q (q (w 0x208a07ec58513bd 0xac70a411b838a 0x64662a868c8057 0x13220c9c0871e45) (w 0x2d4557419f8966 0x776074841e835f 0x14143318aa51a99 0x1040d7406d80da)) (q (w 0x77403687731cf6 0x68c0ba883a80db 0x69c41d41af82aa 0xeaa103c07b016e) (w 0xc8438d892b035e 0x2bbc15b8dbd07ba 0x3a7c46183ad0562 0x1aa415b8e92835f))))) (q (q (q (q (w 0x20ec36981771362 0x2dc05a82070ee6 0x22640d7807b015e 0x5a474f88c3075a) (w 0xaa455740af874e 0x10446e81771802 0xaa40ee8c89015e 0x2bc0bb8c0102d2)) (q (w 0x260c15a41af91ba 0x2bc0bb81af1cf6 0x80c1f183aa815f 0x2d43b981770606) (w 0x2ba0d7caf10e72 0x3e0433288f7022e 0x226451282911076 0x309c17f8caf1b7a))) (q (q (w 0x3c0bb8c9d0756 0x2be0d788dd0012 0x2bbc73a80b503f9 0x309c1d38dbd0522) (w 0x1b405781af11ba 0x2ca447b406d815e 0x1f844618f87022e 0xab404d80691a06)) (q (w 0x1b447588dd056a 0xe9c1d683ab0606 0x2434613820d1076 0x3e1204dcb471132) (w 0x45c54440af93d6 0xeac17488eb015e 0x2434613820d1076 0x29243f0820f1132)))) (q (q (q (w 0x2d1c0038235048e 0x3a7a04dc06d0136 0xab2057ccff1c0a 0xe455f41af856e) (w 0x267c5444039855a 0x1c6c6aa892b031e 0xadc14883dd1b7a 0x20ec1d6806d0072)) (q (w 0x2d1c61383a71132 0x309c48680af1186 0x2c45774039874e 0x2bc5048dbc815f) (w 0xe9c04d899b0072 0xe646e83ab184e 0x1f842598aab0f71 0x230c0d78f9d0142))) (q (q (w 0xeb462d831d045a 0xe4552806d11d6 0x1dca04dc3a70012 0xbd2057c09b193a) (w 0x2ec47b811705ae 0x2a745d98bf11076 0x18044dd868b1b7a 0x3ec01c8aa500da)) (q (w 0x1dcc17f889905f6 0x2a9418080af0136 0x36f201cc3ab0072 0x26e61383a7078a) (w 0x309c5f88d311b79 0x9c404d40af84e2 0x321c3338c5a8137 0x176c1b08900835f)))))) (q (q (q (q (q (w 0x23740d789190bd2 0x1ec1d38c270756 0x12cc114865f015e 0xe464d82d70fc2) (w 0x9c403688eb0136 0x1e5468a88048137 0x177c22d8ce702a6 0x17742da8028815f)) (q (w 0x1b44758727015e 0x9bc46e8ddb056e 0x80c44c8dbb0fc2 0x9c432f8acf0646) (w 0x1c9a057c83b0cce 0x2a945678d4d039a 0x157a0d7c39d04e2 0x340c4618a530332))) (q (q (w 0x55448681af05fa 0xe746ed80f711d6 0x1f8441d88dd0136 0x35320ccc27100da) (w 0x6644c78aa51dce 0xbc41d87e1015e 0xaa405880a10076 0xe7407b8ddb0ee6)) (q (w 0x26c032815511ba 0x2be138806d11d6 0x65467f88cb1185 0x2ec6438c01056e) (w 0x2374486807b1076 0x26c032815500da 0x9c405783a3075a 0x2be058836680db)))) (q (q (q (w 0x1b405081770ee5 0x1b604d80af00ca 0x6746ee84ab1d7d 0x250c2e8409b8126) (w 0x65627d810a815f 0x79c0f481e514e5 0x3b940448d368333 0x64429419d9142)) (q (w 0x20ac04b88c68033 0x73632d8028835f 0x14a0eec681033a 0x77400141cd839a) (w 0x7a614c8ee283bb 0xcf42f0871108a9 0xa43328e0711ce 0x1fdc083835b1d96))) (q (q (w 0xc74001882d11d6 0x8363328028840f 0x1f9468588371dea 0x369410380971076) (w 0x20ea103ccfd063a 0x74c10342119afe 0x7a40ee81c103b2 0x81e273800283bb)) (q (w 0xa113c6630005 0x266c00142498b66 0x96631e800284af 0xa145c6370005) (w 0x18cc001428f8c72 0xa6e30d83068523 0x13b2153c4e30005 0x13ac00142a98c36))))) (q (q (q (q (w 0xb2631d80028557 0xa165c61b0cd5 0x2ca400142d38c5e 0xb6e30d8b0485ab) (w 0x2b72170c61b1549 0x2e4c00142f58c36 0xbfe5db800285fb 0x1d0a181c61b0659)) (q (w 0x207c00143078c36 0xc6630d8bdc861b 0x2d22190c61b1281 0x186c0a043238c36) (w 0xcb630d8d408283 0xa198cd1f0005 0x389c00143359a8a 0xd763d4800286af))) (q (q (w 0xa1b2c61b0b05 0x3a1c00143679772 0xdfe30d8f1686ef 0x22021c2c61b0915) (w 0x186c6c643878c36 0xe7630d8b3c8733 0x316a1d0c97f0005 0x186c4af43bb8c36)) (q (w 0xf865a380028797 0x32921f2c61b159d 0x186c26b43ff8c36 0x106e30d8c688817) (w 0x318a077c61b01dd 0x186c064441f8c36 0x108e30d89ba8193 0x2c9a216c61b19b1)))) (q (q (q (w 0x262c00144358c36 0x11e30d8046887b 0x3f0a1c0c3810005 0x154001443f8c36) (w 0x1126230800280ab 0xa228c61b0bd1 0x110c00144298852 0xf8e30d83e28887)) (q (w 0xa0c1c61b0305 0x186c0ee40038322 0x77675687cc8323 0x112222dc1751a75) (w 0x118613886d1083e 0x1ba23fc6691085 0x5d422d847f032e 0xb8434586f6832f))) (q (q (w 0x11246408bb30cca 0x11840ba845b002e 0x5d422d81970666 0x287c05586de832f) (w 0x65e0ba8197043e 0x1c05582731911 0x2ae4f581a8800f 0x18520d4c1d70055)) (q (w 0x379210fc617088a 0x15ac2944445896e 0x22242c5854688b7 0x26fc74e44619126) (w 0x11fe44488851e8a 0x17841a4887b1d75 0xf0433288950d66 0x1544227888b08fe)))))))) (q (q (q (q (q (q (q (w 0x1d9449f8947140a 0x14ac2bc85a10eda 0x224c596888f1132 0xbd2230c4611112) (w 0x11fe2308b1d1b42 0x2224449814f0a91 0x2c24110888a8907 0xb140a78873111e)) (q (w 0x222444988871122 0x202c44c84610a26 0x11fc44284830902 0x11fc0a7854688ff) (w 0xc8223fc8891126 0x2224449854b0a8a 0xadc4a643218cb6 0xbd430483291ab6))) (q (q (w 0x14ac58e8acd0c82 0x38dc3f642f59132 0x14ac44488930a92 0x222a240c8851132) (w 0x17845b884af1846 0x120420284090582 0xc8444782f5110a 0x2264332889505c2)) (q (w 0x118423f810b0cb6 0x1af429588891126 0xc865a5830685eb 0x118617a80290d79) (w 0x222c20dc41b1611 0x14ac4448893186e 0x182a23fc57905ea 0x186430b83b70bca)))) (q (q (q (w 0x104c75f448187ba 0xd7c03d86a70dca 0x42c43982710562 0xadc16082cd058e) (w 0x2c2444584af0902 0x210444888990ac6 0x14ac4448893110e 0x22142bd859b003e)) (q (w 0x339444a42c78052 0x9c41588c9b00f6 0x104e15b82c10216 0x106c44584af1aba) (w 0xb1c5c18ac3185e 0x29444418029110a 0x1d9c49f8a2d0d02 0x224c23f876d0ec6))) (q (q (w 0x15e417a801f1112 0xeb40c142c79016 0x34d41678463129e 0x6ec03d888b0f92) (w 0x13445a981b31612 0x222444983cb02ea 0xb1c23088850d7a 0xa021e5c52b05ea)) (q (w 0xb3c7a4894f0302 0x2c244458e97024e 0x1f24134810b029e 0x224c44388411122) (w 0x14ac2d0876d1112 0x5e404e81f0824f 0xe8c6408c9d112a 0x253c30c83ad0bc2))))) (q (q (q (q (w 0x16843b38a511112 0x30ba140c2710a56 0xadc2098ddb0786 0x42c13884230502) (w 0x156444c84af00ee 0x224c44388411122 0x16843b18a2d1112 0xbd400f86bd024e)) (q (w 0xb1c23088850a56 0x162c18341279016 0x3522140c40908da 0x3142b2851b0cb2) (w 0x1d442cd819b024e 0x2c2444585a10ec6 0xbd400f82c70502 0x49e44988890a56))) (q (q (w 0x2f9426a84631839 0x159432c88950256 0x166c09388230796 0x1d8c3a88a2d0d7a) (w 0xa04584888b0b42 0x14ac17a801f058e 0x2c4a093c8931112 0x140415480fb0bf6)) (q (w 0x3142ad8a9d0646 0x224c35e80c90632 0x223c2c283211112 0x208a163c2f5024e) (w 0x15cc54e81550346 0x3d143768c1309aa 0x7c35e8029110a 0x2ddc3f688990b0a)))) (q (q (q (w 0x22244498323070a 0x49c44785850a56 0x156a163c2c705ea 0x49c44782c70502) (w 0x49e17a88891126 0xb1e0df81c51e89 0x156c023838518e5 0x165444488930a9a)) (q (w 0x3ec1d442f5824e 0x35942fd8bf70552 0xf1c0b58ddf058a 0xbd42ca80470646) (w 0x369217ac1271112 0x281c5bd807b0f66 0x281440580e302b6 0x224c44186bd0b1a))) (q (q (w 0x208c2cd84a71112 0x222c25e87c8860f 0x22143b6807704d2 0x38c0148a070b4a) (w 0x221c42088910b12 0x166c25388891126 0x46444243198af2 0x210444882690586)) (q (w 0x46636c89ff110e 0x13a419680d507cd 0xf0425385070ad6 0xe1603b88850052) (w 0x1f2425e888b1b4a 0x168c3b683190232 0x221c42088910b12 0x22242bc8823094e)))))) (q (q (q (q (q (w 0x2252183c3071126 0x4643b6431980ea 0x162425e85a30f92 0x27344478579094e) (w 0xc1c02988891126 0x222444989cd111e 0xe1426741199046 0x166c183805301a2)) (q (w 0x208c44388411122 0x4646d2888b0af2 0x4642c2888e8233 0x13540bf88228233) (w 0x3d14237897b19a6 0x1fb444c81d1110a 0x161c7308587003e 0x13842348cac860f))) (q (q (w 0xe162c38d651bbe 0x224c1c286bd01c5 0x208a183c3071112 0xc621c2c86900de) (w 0x24c444543cb882e 0x1824231846f16ba 0xf1c3498ddf1ca2 0x221425382cf0d7a)) (q (w 0x73c0e885ad0f92 0xbd40dc88230b2a 0xc1e0e583068813 0x1bb47c2441380a6) (w 0x144c0e587ed018a 0x73c3e4888b1132 0x22140dc88230826 0x104e029859503a2)))) (q (q (q (w 0x104c00f840901c5 0x21a438d87788827 0x3147c28e471256 0xc1c7a2888b01c6) (w 0x102420981b91046 0x74444281cf0f92 0xc1e20480d10396 0xdd61bd83751c2d)) (q (w 0x271423180bf0859 0x110c0ba841f04ba 0x34444368de300f6 0x286c04f87cd0966) (w 0x22fc20c88b68813 0x197433388c30cd2 0x1f346f184b30812 0x21b450d807b013e))) (q (q (w 0xe741f044099a22 0xd9a209cd1b0cd2 0x346c0338069083e 0x212c03480670826) (w 0x2fc45b441b8812 0x221420d88bf033e 0x1a403387cd0826 0x21b4204884b0132)) (q (w 0x2ba2033cd111436 0x320c4d440698d16 0x3cec3e440998af2 0x102618381d51016) (w 0x1f62209c053140d 0x192c0688763140e 0x119c1fd847909be 0x30cc02f87410e9e))))) (q (q (q (q (w 0x221c420891b092e 0x12bc2cd80e3003e 0x1d8c2098c3680bf 0x166c071805f145a) (w 0x17e071801f0222 0x220c02f8409111d 0xf2c071819b018a 0xee202fc0e3003e)) (q (w 0x1be414382430626 0x12bc41f89911c72 0x1d9c528876d127e 0x2ecc1ff4243986e) (w 0x221401483bf163a 0x163472888690486 0x1af43408b091116 0x222442088910a56))) (q (q (w 0x223c093817d1126 0x11b463a417d85ea 0x49c44986bd02d6 0x502093c17d080a) (w 0x8c415a414182e2 0x309c6e741718162 0x1bdc0f685c302da 0x8c42ec82710da2)) (q (w 0x5f633381410452 0x1684114c49511c1 0x1c6c3918a2d137a 0xf7404c88b48487) (w 0x19540a9852b0486 0x2ba42ed857903c6 0x93c1288c1d08c6 0x32bc07680fb05ce)))) (q (q (q (w 0x5b464e84fb075a 0x58c15b86d10282 0x29405b807b04e2 0x2640f88b128133) (w 0x9c4368898702e2 0x5f43338141143a 0x211a04cc0290216 0x27ba0a0c16f02e6)) (q (w 0x2f9447241638b0a 0x28b4583846f08c6 0xc2442b85a10ec6 0x1d406880e31c3e) (w 0x82410285bf0416 0x82c704816311f6 0x27bc2bc8209040a 0x215c61e889282e3))) (q (q (w 0x6ec063883482fb 0x15b4231866910ae 0x180412e8ea91c3a 0x11bc47286f70216) (w 0x2fa43ff85bf160e 0x170c2e2868f075a 0x285c687816311f6 0x387c4f7857902e2)) (q (w 0x31e10582050412 0x15e40638ed5137d 0x82450b8d0f11f6 0x11bc47286f70216) (w 0x16fc102820b160e 0x27bc0b185c302e2 0x19940be40c7921a 0xeb448680c70cce))))))) (q (q (q (q (q (q (w 0x171434789ef0af2 0x343c0b188fb0b86 0x82c1028171142e 0xb0409640c78412) (w 0x197470f88930432 0x97408580c70cb2 0x285c68786010dee 0x82c34783ad02e2)) (q (w 0x8242e282050b7e 0x14cc0c340c78b86 0x5c613e826282c7 0x17844c489ff08a9) (w 0x8162bc864a82fb 0x8264ed858713bd 0x2b4105c1ef0fa1 0x90e07a83f7006e))) (q (q (w 0x1464127c9f50cf1 0x50c01b870885eb 0x181a0a1c16901ea 0x50a184c1ef03e6) (w 0xfdc6d341438a4e 0x90e0a18243018e 0x90c0a181b1155d 0x6c401f820a8363)) (q (w 0x3d41fb824302e6 0x25e447e41438286 0x103a0d8c935106e 0x31c2a44243818e) (w 0xefe0638a048773 0x275a1e5c0c715d5 0x31c59a43fb818e 0x10160638a6287ff)))) (q (q (q (w 0x2dda204c0c70ab5 0x31c00a440f818e 0x2e063800a802b 0x2482209c0c71855) (w 0x31c2ac441b818e 0x4f6063813c8887 0x328a230c0c715a5 0x31c2624469818e)) (q (w 0x120606389cc88ff 0x3802241c0c71a79 0x31c650448b818e 0x126e06389d08923) (w 0x42251c0c70b25 0x31c4ca4011818e 0x12f606384bc897f 0x32202bc0c700ad))) (q (q (w 0x31c21c40c9818e 0x13160638a308873 0x32b2264c0c71b4d 0x31c51d44cb818e) (w 0x10a6063842889a3 0xa22063c0c71611 0x45c7934289821a 0x11c03a44d79192)) (q (w 0x1fcc0df88cc89b7 0x138e340889c89bf 0xb262c282c90ae5 0x234c273cbb111b5) (w 0xfc41f5807501a2 0xfc41f58aa289d7 0x23340ea87f289db 0x199446944ef8f9e))))) (q (q (q (q (w 0x135c390897709da 0xb041ef871b0ea2 0x17ec332818289f3 0x313c10c868f11a6) (w 0x5d41748bf71416 0x13e44148bbb16da 0x135a0c1c8db06aa 0x13b446987510cca)) (q (w 0x199479344fd9252 0x2c4c12e8ae7066e 0x18ac17484fd1052 0x1d444a883ef07e2) (w 0x24a427688d30f2e 0x333c1f188c4866f 0x5d40d9807b0932 0x20a227fc3ed07d6))) (q (q (w 0xcec08184ff09f2 0x278451683370c42 0xeb41e183d90e36 0xb0446d83550306) (w 0x1ec3d988c48307 0x45c24282430b3e 0x100c32d88c90502 0xfb41f583dd075a)) (q (w 0x1c6c16083ef07d2 0x22c4414886f09fa 0x2cec55082a2866f 0x864276878113fe) (w 0xcdc0ba865911a6 0x21bc45882c10306 0x1e0219bc0d10307 0xfc41f58bb10276)))) (q (q (q (w 0x1d4469413b86aa 0x22c419b88db0276 0x233209dc18310de 0x246c04487cf0386) (w 0x60e71488290932 0x246c41481c51199 0xcde1f683eb1c52 0x1c6403d8431155d)) (q (w 0x11bc12e8d1d054a 0x1e044ff80571982 0xb844698bb10432 0x196c071820d11b6) (w 0xfc41f580290782 0x13b21ecc13b10de 0xcdc46987450ef6 0x4ec1ec88c5041a))) (q (q (w 0x1a04071413b90de 0xf6609d889d066f 0x20a227cc13b09c5 0x135c1c5853109be) (w 0x23241f783eb0a2e 0x1d544e1818289bf 0xf6402988db09be 0x4ec43783ed07d6)) (q (w 0x92612484d08307 0x21bc27c84ed11a6 0x25dc0c188c50276 0x11bc1d043d98eaa) (w 0x13e40c188c50b0a 0x4340df87f289fb 0xf6427e88c91e4e 0x4ee09d805289fb)))))) (q (q (q (q (q (w 0x13fe1f783eb0a19 0x81c23787b308c1 0x1e2c55b87cf014e 0x1d446984ed1252) (w 0x4ec46d84ff1192 0x21bc1f484f907b2 0x13f44668183118a 0xf6407184d68277)) (q (w 0x4ee09d882909f2 0x1d544bb80d109cd 0xfac512810314c2 0x38c46488d307e2) (w 0x28dc26f41838276 0xfac02988db1762 0x60c0ba83d987e2 0x13aa0c1c0e311a6))) (q (q (w 0x20a426b875512ee 0x35320c1c0e30306 0x138c09d84df88de 0x20a20c1c18305c2) (w 0xf62271c4d70386 0x234c44e868101c6 0x129c2f08bf287b3 0xffc32d85ad11b6)) (q (w 0x1bdc0a785850c12 0xfb41f580e305c2 0x4ec46288d307d2 0x2ec432d88da89cf) (w 0x233448d87450ef6 0xfc41f683eb09ce 0xf640c188c511a6 0x16145e288cc89cf)))) (q (q (q (w 0x13ae1f683eb0af2 0x233425984e30f9d 0x1d243ab891b0926 0x60c46283ed07d6) (w 0x5b422444e389ce 0x20a400380b10e32 0x12643a2875309ae 0xfa41f6898700f6)) (q (w 0x60c462813b0666 0x174410784e707b2 0xfac1f884e30efe 0x5438c416d91a6) (w 0x18943e78e7905ae 0x13ac30482ad1706 0x1bdc18082711a5a 0x30c458816d05c2))) (q (q (w 0x2ec42e888db041e 0x139c271877f0f26 0x234c0c188c507b2 0x5b609d83f107d6) (w 0xd4c043891b09dd 0x1d5415784851386 0x20a426b81170eb2 0x232406180991162)) (q (w 0xa641f783ed07d6 0x4ec199842302da 0x2274138816d0cca 0x39da061c13b0d02) (w 0x28841ce871901fe 0x2314074846f0cca 0x1a0444e82710186 0x2332061c16d0276))))) (q (q (q (q (w 0xfac48d84931e12 0x30c03a40ff87da 0x19a444340c382da 0x199c443413b8186) (w 0x3fc462416d8186 0x1d5c28b81690a56 0xfac5d8877f0e92 0x4ec46483ef07e2)) (q (w 0x5b4469865d11b6 0x7b2061c0c3110e 0xc04368821b02ee 0x7546d540ff845a) (w 0x153c5b284af0fde 0x21140aa8d831de2 0x1b643ce843f0d02 0x1dfc3ab87490f02))) (q (q (w 0x24a43c58e911e36 0x178410784170b9e 0x4ee061805306da 0x1fbc26a8dd31de1) (w 0x1a040ea85db0386 0x1ada0b6c05306da 0x12bc4ac81c71866 0x4ec0b68dab0732)) (q (w 0x1e2c3d18e911e36 0x1dfc49487490eae 0x13742f084170b9e 0x226c06c866906da) (w 0x211442380530d36 0x1a04107822d01fe 0x171c1708301063a 0x187c522413b8186)))) (q (q (q (w 0xe64257816d830e 0x14c1b685e11b56 0x33c173418389ba 0x17ec15a82ad1a46) (w 0x139407d83470606 0x16142ed8c8d01ea 0x1a0442386690306 0x61e34d8053063a)) (q (w 0x1a346d885fb1bc1 0x15d433482db0552 0x71e00485850bb6 0x5b625785e102d9) (w 0x6fc78d8c5d1ecd 0x71c0238d050386 0x226c34d813b0306 0xdb42f08681063a))) (q (q (w 0x2d920e3c66900a6 0x33840ea87ef0dda 0x5540b785851de2 0x71c42381870306) (w 0x34bc33484dd082e 0x14c34d889b06da 0xb84180831d0d02 0x1f520c1c13b0b8e)) (q (w 0x24c420b84b3019e 0x61e15b807b0932 0x71e1808ec90435 0x1c9c1ee83ad06fd) (w 0x61c45a81c71cf2 0x1e543c5893f145a 0xc7432e806d0d6a 0x1bdc30489870cd2))))))))) (q (q (q (q (q (q (q (q (w 0x171c1708d4d08c6 0x60c13882ad056e 0x14c403641878276 0x39e43e9865d1602) (w 0x19a447088df038e 0xadc37b8609130e 0x20c20e3c271055a 0x29420b821b1f7a)) (q (w 0x12bc32a88ed0142 0xadc0c381c71262 0xab4304846300f6 0x1bdc6a68669130e) (w 0xc0409d818304e2 0x5a409dc5c705c2 0x9c420f41838fb6 0x16843108706830f))) (q (q (w 0xd6c08381c792a6 0x27e04f81b28437 0x8844c842b5826a 0x229c029836d1b56) (w 0x30c76b8681101a 0x1f2c0dd81c318ba 0x1a6c0ce80891dae 0x14c289810b070e)) (q (w 0x28647cf8141008e 0x3c920cec07b0d02 0x6ec16dc7db1a16 0xb3c15987cb0462) (w 0x3b5c28183df056e 0x203411086690d7a 0x144c34088a7008e 0x97c34d805306da)))) (q (q (q (w 0x6f416d43878186 0x14c1b683870cca 0x97c34d86690d7a 0x129c3c887da85b7) (w 0x16b43328f1b1dae 0xb140e181c5058e 0x1a0416d88a50b0a 0x286421f805306da)) (q (w 0x3e7c0a0819d0cd2 0x67603d86811432 0xc8c20384370a51 0x113429442db8606) (w 0x35c16d83bf0836 0xacc423824b09d2 0x14c34082d71aa6 0x34bc03c8665087e))) (q (q (w 0x17fc2378435008e 0x325c29442db8b6a 0x1fbc15b83b90566 0x15a46d58d0b1d76) (w 0x4457685790b0a 0x1a6c04387cb05b6 0x10fc03d85ff08de 0x34bc33486bd086a)) (q (w 0x19943ed85e10b6a 0x674412805306da 0x3ad46d542db8d02 0x35c23f83878af2) (w 0xcc34d840d0aea 0x17ec11a8a691a0a 0x11c21f82b10566 0x14c1b687db0bc2))))) (q (q (q (q (w 0x140c56042b38c12 0xadc16c86b51dae 0x1a04029836d0566 0xf2a159c6090fb6) (w 0xb6623784a50a46 0x17ec6468d7d070d 0xb5c6a982b1108e 0x1a6c04387cb0566)) (q (w 0x1e416d860905b2 0x16d43ed8d2f0bc2 0x1ec3348665086a 0x2094023805306da) (w 0x5ea158c681033a 0xb820bdc575191a 0x3b9423784d1085e 0xace03d86810216))) (q (q (w 0x2bea158c19d0562 0x1ec4298761196e 0x17ec2b7841e85b7 0x101c21583030a52) (w 0x264c30943879766 0x2904494878b0c2a 0x2a7c4738e070bc2 0x2fcc6c88830873b)) (q (w 0x20dc41d85e11752 0x1ec304839d012e 0x261c0858f4319c6 0x1e42088041006a) (w 0x10142348d650a52 0x118c03d8513070e 0x34b432d866908da 0x2ecc16d866505c2)))) (q (q (q (w 0x6741fa846f0562 0x91c6ad81de806b 0xe1e02187bd0466 0x12458c8b510015) (w 0x1ec0858ce3070e 0xe762cb8d4a8093 0x17ec0248bf10022 0x148428f83231aca)) (q (w 0xb6c01a84910772 0xfd40ce807b1766 0x196c334846f08da 0xac433282e11a5a) (w 0x240c38386806b 0x64450b418780f6 0x338c06b81df05ba 0x8d20c8c07900f6))) (q (q (w 0x42c11ac98717e2 0x11740c3819105bb 0x1ec29483b90836 0x15b4334846f033a) (w 0x15a41fa83bf0b0a 0xb8469680350b1a 0x61e23682b10cca 0x8641e5c5f11c0d)) (q (w 0xe9412e83ad025a 0x2fc0a98a470756 0x35c0e982b705be 0x42c6718da50322) (w 0x10ac229844d046a 0x162403c81870a42 0x15b42c2858d077e 0xb843348d2d006a)))))) (q (q (q (q (q (w 0xac40ce807b0cca 0xd6237846d07ea 0x1e66848097123d 0x32dc6a6823105c1) (w 0x1220c3c6d1130e 0x3424883b90836 0x54c1c340498cd2 0x14a4270810108fe)) (q (w 0x2c2c14b80d70092 0x8cc10182470536 0x17fc69686690f7a 0x338c00682e114ae) (w 0x61c085819d14d2 0x1ec158803515b2 0x12633280330082 0x34291842b08c1))) (q (q (w 0x90c270846081af 0x295c06b80430096 0x34024866505c2 0x42c0ce8a6919c6) (w 0xac401a8ad9030e 0x234477f404980f6 0x7cc3b0809710a6 0x2b640c3810b0092)) (q (w 0x1ec0ce82b1006a 0x12656c8308806b 0x7b4429898715f5 0x84206bc07b0ec2) (w 0x196c6848079012e 0x33f41e08cf50cca 0x47c49d80798b0a 0x5dc27d810b1766)))) (q (q (q (w 0x32bc024846f01ae 0x25c4294049806a 0x20ac36888d110e2 0x12603d8049002e) (w 0x5d458b81ef083d 0xd40248137025e 0x4de29f821a8093 0x209479285791b56)) (q (w 0x47c2b985db0d7a 0x13a40788131025e 0x1a04029836d108e 0x12601a804901e3) (w 0x17bc12d839d0015 0x131c32d83830cca 0x16b456180d503b2 0xa6a08fc00d058a))) (q (q (w 0x312c0ef413195ca 0x338c08f80090262 0xfc557826f0216 0xc401e812900f6) (w 0x12401a8139026a 0x1834746403d82d6 0xf42b68b14823f 0x4d409481de807b)) (q (w 0x1242c2816b006a 0x1f94685883a830f 0x129c3cf81b1105a 0x196c0c3820d0322) (w 0x15e42c2858b19fa 0x369409480310206 0x4d4137810b0272 0xd4024803f155e))))) (q (q (q (q (w 0x9ac0b5815500f6 0x149c5994031807a 0xf41cf80310d26 0x11fc2d64031806a) (w 0xc42938572807b 0x17ec57c4187806a 0xd409c8009083e 0xe920c8c0490062)) (q (w 0x196c03c868f189e 0x1ec01f8aaf0252 0x34206826f0216 0x12409a81870062) (w 0xd32018c191006a 0x30c6ee86a505e6 0x30c75f813680f3 0x1614162803c830f))) (q (q (w 0x10ec03c8187114a 0x21c04682430f96 0x1a6c406840d16a6 0x341435e88251e4a) (w 0xdb442288a7008e 0x4a4557803100a6 0x6c09c8135007e 0x1a0401a8049001a)) (q (w 0x9cc58a403180f6 0xd601884750566 0xd6c6d58ef7038d 0x3c942bc85850d7a) (w 0x49462287010206 0xdb401a8173033a 0xc403d868100a6 0x5e42928c46806b)))) (q (q (q (w 0xc423a803504ea 0x34c461380108063 0xb5201ac27117e2 0x804630403d88de) (w 0x12649e89dc807f 0xc0a03cc4d502c5 0x3b4442e41258bf6 0xd2094c1e503d6)) (q (w 0x267c5b1807b02aa 0x58e23784608273 0x61e26486a116a9 0x267a0c8c2190511) (w 0x1a720cec713125a 0x30c00241b18186 0x71e06186a2800b 0x1cb20efc0c30d49))) (q (q (w 0x30c39941ed8186 0x84606186968403 0xc5a10dc0c30609 0x30c10942358186) (w 0x1c606180708427 0x38ba123c0c31bb9 0x30c01642738186 0xa5e061859c805b)) (q (w 0x2b12158c0c314e9 0x30c75f42b38186 0x5860618160858b 0x902072c0c301c9) (w 0x30c1fe42418186 0x1de061807685bf 0x12b2182c0c30951 0x30c01343098186))))))) (q (q (q (q (q (q (w 0xc5e0618a64804f 0x62a1c1c0c30889 0x30c134418b8186 0x886061822084d3) (w 0x26a010c0c30041 0xc7468c409b8186 0xe1e2478cd68187 0x2d8a1cec1970131)) (q (w 0x15a1ecc11713e2 0xb8402b428b8516 0x15e23882d50cca 0x61e0c38277133d) (w 0x15c2bb842d0515 0x36fa02bc471001e 0x1940358471162a 0xbcc19f427780ae))) (q (q (w 0x5e40b98ef08517 0x9dc035836700ae 0xd9a16ac47100ae 0x15c238827700d6) (w 0xf6426a846080d7 0x1044491815505e7 0x10bc00f82d5094a 0x15c032847102d2)) (q (w 0x1ac35e801304ee 0x15e0b4805702f2 0x7cc02b8e770de9 0x15ca032cc8d00ae) (w 0xd5460a406b840e 0x9de6d882a8840f 0x89c16ac6670305 0x348c14a800a86cf)))) (q (q (q (w 0xab4050831d0e4e 0x2e116836704e2 0x9dc2c287c706fd 0x2c1a3865d0cd2) (w 0x9c411382ad0e4e 0xdc05080b506ce 0x2e1168009063a 0x8b4005898705a9)) (q (w 0x8c010400b844e 0x1d5c0a680db0a36 0x2f5c38786c50d5a 0xd6c3fb4021820e) (w 0x84434f402391d6 0x3a0423780648143 0x29405b87d2829b 0x1d421f81ee845b))) (q (q (w 0x15e44b98b6284e3 0xb562578506852b 0x26dc46e81550529 0x199432c8b1713be) (w 0x307407e876110b6 0x9c40f783f507ee 0x6ba138c6671086 0x42c1fa83f7183a)) (q (w 0xa432d88dc835f 0x20fc5c788b30bc2 0x254407e878b10b6 0x86442981af054a) (w 0x7cc2ff86090216 0x1ab43dd41af87ea 0x2c6c37e8c1d02aa 0x6bc60b8219054a))))) (q (q (q (q (w 0xfcc1fb825d1086 0x309408582710ede 0x6be0f981ef07ea 0x216c382865d11b9) (w 0x7bc13881af01fa 0x277c2c68f7e835f 0x6bc0f78cb9052b 0x6bc0f788c70da2)) (q (w 0xd9e2988968868f 0x2e5a104c209162d 0x12bc2f089b70a62 0x25f446e860901c6) (w 0x277c2bc843f00a6 0x3f607e81ee86ff 0x307407e837f10b5 0xd1c0f783f507ee))) (q (q (w 0x7bc14a82710ede 0x3f60d781ef0da2 0x30dc18984470509 0x1c6c3b183dd07be) (w 0xa1625e84a084e3 0xe2a1a3c29b0751 0xef4085437f8822 0x30a453c8762877b)) (q (w 0x26c5b343e996ae 0x4dc1ad8021069a 0x3bc442288a70842 0x1a046d5869b0d7a) (w 0x26e1848b748043 0x42a09bc58d1029 0x1ac460343eb8272 0xd601a810a87db)))) (q (q (q (w 0xa241c585c911f9 0x1aa43a980750cf2 0x14621f7c35b128e 0x251c3548753040e) (w 0xfc609d810a840f 0xfa1f9c7790215 0x42a01fc31d05a2 0x24b43bc42d19a9a)) (q (w 0x3f430341398272 0xa9200bc01707ea 0x222a1fbc1e703ca 0x77202fc11700be) (w 0xff61ee83db059e 0x10163258a5f11d5 0xd9e25883671f09 0x1dda20dc7a5133d))) (q (q (w 0x802217c5b103be 0x38c26e44378a6e 0x204a222c1170877 0x71c09f849f0762) (w 0x12e44cc413f8422 0x19941a243b1859e 0x12bc1388618888f 0x16e42dd861484e3)) (q (w 0x11761c587f088a7 0x1c8c11089bd1079 0x24c6cd4221895e 0x192c14b82110eda) (w 0x8460c2815902ae 0x1e7c4bc853b0589 0x119429d843688d3 0xa5c046874716f6)))))) (q (q (q (q (q (w 0x31f434f821108d2 0xf7c1db83b5059a 0x2034110808d8e26 0x199c4418503008e) (w 0x12bc4578845114e 0x9c2108c8a1114a 0x1a0410842718f16 0x1d2c678421180ea)) (q (w 0xb0423b824108c6 0x2114453819b1dca 0x5a41084297895e 0x1af408b8206876b) (w 0x13742988a5f0eca 0x5ea21bc5790cca 0x11bc0cd8437008e 0xed41b68dab00ae))) (q (q (w 0x1d476b80750422 0x1084579834c8423 0x7546b787ef1826 0x16147b587cb022e) (w 0x22844418503022e 0xdb433284dd0d02 0xed603a82110cce 0x132c2ba890502f5)) (q (w 0x15c23782090b0a 0x128c2408c76886f 0x119426d817a88cb 0x8241da846f00ae) (w 0x1d476b819b0422 0x109c260849c8423 0x16e42dd8b8e876b 0x44e08981a6884f)))) (q (q (q (w 0x42a0f2c1e515cd 0x8942ba44658582 0x42a112c15502b6 0x22841708183052e) (w 0x220c281808c852f 0x11c4068221052e 0x229c1b688a1095e 0x122046c211108a)) (q (w 0x2a43e58049859e 0x140c2bc85890872 0x17fc023816902f6 0x234268805708de) (w 0x8440cd829505c2 0x54a046cdab0d02 0xa1c02d4297881e 0xd8c1eb86b50c32))) (q (q (w 0x10da02dc5e106be 0x17ec1574287818e 0xc0435e817b0056 0x252c3d6810b0276) (w 0x1a041708c5d1dc2 0x10fc21a8287008e 0x1a4c3ed85e10336 0xae2c286910c82)) (q (w 0x21c3ca8181193d 0x12cc1678ce70abe 0x182401581d50f96 0x20342c283ad0d26) (w 0x10d414388a1008e 0x1784340819b087e 0x2fec33c402b8fb6 0x1c844a38a511bb2))))) (q (q (q (q (w 0x4ee2f083db0e3e 0x11943e582691eb1 0x31740c181d50216 0x1784015813b0a06) (w 0x211421a82871142 0x1f6c2c2843f114e 0x8440cd836d0d02 0x1a42015ced7011a)) (q (w 0x2052046c693053e 0x4da0c0c5db0246 0xac07141378b0a 0xa7e015822684d3) (w 0x14c42578c7f0dc9 0x9c091880c855f 0x3b3c17a87ad09aa 0x1f2a013c1170a62))) (q (q (w 0x22843f781d50d12 0x13542ba846f02fe 0x9c45285db0b0a 0xa7c44185030bc2) (w 0x22bc45580e309ba 0x9e0aa802b0422 0x29346768417055d 0x1114570417f8336)) (q (w 0x2f921b1c7371016 0x7543aa89011386 0x3e1c20b87e10a3a 0x3a6408b88eb100a) (w 0x118c488889908de 0x10de6d1883c87af 0x1d4449f87630e26 0x11bc29883270eb2)))) (q (q (q (w 0x345c183888e864f 0xf5c193846f00be 0x15d403584d509ba 0xa7c1b1858d0246) (w 0x9c0ad83950722 0xac108819b02aa 0x1ae1d6808c804f 0x1f72046c4b91b11)) (q (w 0xc9e47e880103aa 0x136203ec07d027d 0x62c40d413f93f2 0xd8e16a89008317) (w 0x101425584af0355 0x3ab427881d51202 0x64c1ec8b91164a 0x22bc44c8417027e))) (q (q (w 0xa7c108890b1222 0x1d8c36a89c3091e 0xe4601381a31256 0x4fa1ebc531186d) (w 0x11a6452888f0dae 0x1fb403581d507f9 0xc3c63e406b912a 0x300c1ef88a70e56)) (q (w 0x1ac1aa8713027e 0xf5c23485850dda 0x1c6c3b181290722 0x24ac4a3877b14a2) (w 0x17c0d186d30daa 0x84424780e309ba 0x1ae015829f004e 0x242c2bc858d0315)))))))) (q (q (q (q (q (w 0x307c7d3418b90ca 0x194446810b016a 0xc3e4bd84d508de 0x14741c8c07b183d) (w 0xc3e4bd84d5061e 0xc3c2c2818b1201 0x45c5b186d30ea6 0x226447580e309ba)) (q (w 0x17c09f418b915e 0xac44588a11876 0xf7c18d8c7c87fb 0x140c3958ee10e26) (w 0x251c45388451106 0x11a6495871b0da6 0x15e42c28a5f111d 0x1d8c3698753061e))) (q (q (w 0x4fa187c1a31256 0x68c234830f06aa 0x53209fc02b0422 0x297c41e8579094e) (w 0xc3e25d8286829b 0x1a643e484290979 0x69403d807d1ad6 0x5343b6893f0db2)) (q (w 0x2244420830f111e 0x45408b81111106 0x13741fe846f027e 0x844035818b01c6) (w 0xac14a829f004e 0x24fc3da40278336 0xaac05a877280d7 0x15c46e8b1b0992)))) (q (q (q (w 0x68c0aa837080fb 0x13741a082ae827f 0x25e20c5c0e3116a 0x137214ac5310612) (w 0x5440c5829504d2 0x230c424802b116a 0x9c45c8211117e 0x10a407186988317)) (q (w 0x9a602a88b308de 0x47426a83d91109 0xe8473b897b09ba 0x104413484bd090e) (w 0x13245578d6b02aa 0x22cc0cd805708de 0x9c015818b00aa 0x14d4799411d8422))) (q (q (w 0x72c0e787f10f9a 0x27ca0c5c15b101e 0x7543f881090a6a 0xd040c58a770f9a) (w 0x22d444d80e309ba 0x47410888c30056 0x9a44ec418b804e 0x62c02a848f1ad6)) (q (w 0xac108819b023a 0x2a47b04027804e 0x127425084111762 0x10041488a568057) (w 0xfdc120411d965e 0xb341ef418b93fe 0x9a625788a08397 0x44a0e5c3510395))))) (q (q (q (q (w 0x110c3fb40938126 0x125c20a81ec8227 0x1b5423389c30e7a 0x9a0f6c1a7186a) (w 0x2c3456a429180a6 0x3a9a14fc2c1151e 0x10841ad8cef010e 0x22bc45081d70fde)) (q (w 0x1af433284dd0d02 0x3a9a157c075063a 0x14c15742cd9f0a 0x1372184cdab055f) (w 0x3c6a1d0c1170cca 0xd9c0108f2503a6 0xc7433284dd068a 0xe8434088af0336))) (q (q (w 0x1d434d82af0612 0x1d418e86bd00a6 0x36ac1b282868043 0x256c09f42af887e) (w 0xe64237814d027f 0x66c157430986da 0xc22157c6650042 0x199426e82af0b36)) (q (w 0x1af402980210742 0x4fa010c075063a 0x4fe237814d0a62 0x37da157cdfd11d5) (w 0x1b220c7c18f010e 0x68605581a10726 0xac615e82bb0561 0xc262528c8b1911)))) (q (q (q (w 0xd9640d81c91009 0xd9447580790245 0x1e603e89111036 0xf34169c2d30d21) (w 0xd9e2c6812306cb 0x8403c813f02fe 0x45c26e815500a6 0x56c34080e309ba)) (q (w 0x4dc1b2818080f3 0x202a0bfc155102a 0x56c0bf807906ce 0x1e6340831d02aa) (w 0x30dc61884f70435 0x101425784170956 0x25ea0bfc90b11d6 0x6062c683cd05a6))) (w 0x1a642bc80a9045d 0x1f40c08d0502f6 0x24440bf805708de 0x1f626e80210336))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,129757137420402),(2,1805962143481282566),(3,1035927981598695563),(5,123707340480647),(8,810744151738220686),(10,98967590600851),(11,124257901297798),(12,62265066808017147323080719),(14,3837278590188277342222),(15,14362787926),(16,127006546542623),(17,9150512885651294593079),(19,136352328269855),(20,14362878139),(21,7261617683733005217379566991908967),(22,14942074387581001416719),(24,14429347855),(26,102814673125422),(28,74961887160650264221007992),(30,118211392782450),(31,126456790638765),(34,13892198415),(35,12483534963),(36,436899745752350737),(40,1117019163707097185),(41,2039994),(42,105562713768000),(43,1695883),(44,86743637538542289527496718),(45,911160442720562899743416983586),(47,62266542718666632633507863),(50,120960172245126),(51,7084391984855759577152),(52,1067468573092831379),(53,1950094376739209245),(54,1116995523670302840),(55,100067303481398),(56,2028369718219765427300904573444102),(57,15168282794),(58,1892466),(59,247617327702758439407713533983),(60,67706967179397427588489243),(62,32156760583325349524912192442947816390315691204630),(64,127007485976711),(70,468427691923013649),(73,1288072927828500487),(76,69823362131476081516896302),(77,2312449739784081361135499582423074),(78,1040434330005020807),(79,716157013214765191),(80,247603725516224686323537100806),(85,16624574865262352122691598),(87,1292589724481404966),(95,118210385412143),(96,134702389682331),(97,100611824230464),(98,963870386419859479),(99,119310904819906),(100,1013429226190348403),(104,2039922),(105,2454456317570585903229726376779798),(107,510089935987621915355520221199),(109,86448526675474818955157523),(113,1761394),(114,34456525915544701768908806),(115,1013416029499654160),(116,1040445325121503367),(119,9187428918740993122419),(120,7932937704248188125299),(124,1117022462577901683),(126,94018043199622),(127,1017916332405285031),(130,2398324453952106733582),(133,1425454),(137,75263639085792342514974744),(140,8154402232967904018479),(141,1013416031244697630),(142,15101173874),(143,1679530),(145,14094147738),(146,9150575969039816155251),(147,119309226369078),(148,1612415116274950179),(149,846820506821127387566534443087),(150,2398346971951317467174),(152,990891985593319539),(155,14831845404),(156,56523738819258617728262175),(157,68010194465707507403161656),(158,98968060395688),(159,7637497035402818871318),(160,837756952268292154),(161,14161666199),(162,569520125518051654855073464407),(163,9187523490486085394585),(166,1585380876408856663),(167,13758849199),(168,927847082864812096),(176,17530678889124769464139782),(177,115462614089922),(178,932350687727312960),(179,8301976199303757439023),(180,1695927),(182,36574249258403579571134543),(184,1342132616232787978),(189,8117477221822117413002),(190,2454456319382793896898171861549094),(192,113812406771826),(193,1035930181158953075),(195,34397709559712658581063800691726999566),(197,130869909614858717284786190),(199,5030547658946294050329514641448975),(200,93696215596118192817561625),(201,12322888959833657303057),(202,102816283836462),(203,118210050777247),(204,247723820377620494),(206,36573216069578322816000014),(207,3800421135786149535761),(208,146093549099859670347962040334),(212,1013416022721683479),(213,826974172819597133426425659462),(215,783720353205665926),(216,1787947744971800582),(219,120959903695019),(227,1823976541990764550),(229,175926222970921),(230,2040001),(238,9150449851753615007760),(239,1841990940500246534),(242,1360122824748253219),(244,99517681762351),(246,140212952488975688057564931006053625217034),(247,873792345753075846),(248,873796743799586950),(249,124804368777350),(252,14905419600110310195234),(253,873791246241448070),(254,873793445264703622),(255,873797843311214726),(256,1837523629186318408),(258,193528878342223),(259,1042382087327481035551121268758),(260,123708145877150),(261,932351785292611718),(262,15503728827),(264,1117019714067316767),(265,255045873156951779398740230154),(269,826974172487537725151187107910),(271,7464223872398003729398358012690466),(272,11843354685858535563293),(273,10847144912192706764806),(274,9150494853659323785243),(275,1499250),(276,100953571006960863132860430),(278,788217355561451536),(281,1035927981531660455),(282,930967483754975380807849967688),(283,1035927981531652230),(286,932325396946477086),(288,1072086299564922611997169934350),(289,116561924391106),(290,932348489509363862),(291,15089589791726120427526),(292,1040445325859733618),(294,238048629981231),(295,1544801199621603384),(298,1121515068297052238),(299,7158178972145177116786),(300,124808731189362),(303,118211392954503),(304,4464404830053416173606),(305,1342104577746755594),(306,614087780985137541250898649135),(308,927843784329928762),(310,911198830801042889555688415256),(311,102816082485383),(312,8356649893145104130275694839431202),(313,411077715827796721407849408258558233034758),(315,68009973510159219637223539),(317,3033037474736217297269997036726999103628779534),(319,1771099123350428106766),(320,14362976371),(322,7822351843439410290830),(323,8301967190455370596510),(324,11437526309087280939033),(325,11437499269896189689875),(326,13892771987),(327,15235178610),(328,12886425631),(330,20106885885986636622106203388735905818),(331,557134680053386916845965181064),(333,819754100241612915),(335,8117035802530731606030),(339,14295916658),(340,963886882650996851),(341,14161174642),(343,9150512885652033036366),(344,247605841542286929390387412998),(345,30225322453892447301099559),(346,968361341395017863),(354,15052993577442286829597),(355,1117016414861123641),(356,123707071873138),(357,1117019165787865203),(358,708169711669871765550555979798),(360,124258371461166),(362,945809253363605518),(364,14430101646),(365,62266837758503016538882063),(366,8486344547101800710190),(367,123623216840922668260892686),(368,15436898419),(369,105564995960976),(370,6789194545579405934697),(376,15839207605),(377,500188229320002914771466969114),(378,36573843362474465589395478),(379,11289920815357093109778),(382,842273745968128114),(383,136905037152370),(384,15168037003),(385,1117022464725647475),(386,1837523629186359375),(387,123707273224246),(388,69520872489714885332385934),(390,111063224967282),(391,69521536626558479575236766),(392,222109201236019),(394,1013409982387240984),(395,1072086300081508007805330931743),(396,100063209373750),(398,1581239),(400,990911229396074611),(401,1117022464725688435),(403,1035883995830878224),(405,111230326025547615251996720),(406,56826413437437135541125235),(407,6899883960038326525966),(408,864753805920100416),(410,136905036890226),(411,1761339),(416,8486466157489234174016),(417,2332724718724998253256490438705158),(418,9150593984536695742522),(419,465521978768795551508016021619),(422,4464359791307088150553),(427,837732206746263575),(430,136903963148402),(432,7748326118632310038542),(433,74961665903273928458231822),(436,864770849491124248),(437,614085965161266737853063626782),(438,136351925076083),(439,9150548933144977547322),(440,7453178213453494149142),(441,15167496267),(442,8265010641466331177056),(443,9002812842722513281138),(444,1657452763225268271),(446,9150296712868308394014),(447,12618469229269472436249),(448,837736058795597913),(449,247617327407619541427951116322),(450,100059182383134),(451,12323433926724650876942),(453,12618117929805699014681),(456,13892116495),(460,9150593984536695955545),(461,851278747542053002),(462,69822365953252905672663086),(471,13557522589),(472,1855549573440217105),(474,1040445326933696657),(476,977399330331181209),(477,851280397144834163),(478,873804443132731438),(479,14832697538),(484,824254950284402785),(485,569514684466311547505743290383),(487,102816283877533),(488,103366643671179),(491,1585333595798167631),(496,842273747041992818),(497,932344090925940851),(498,6936818044912748806259),(500,2454456317570733481689763971014678),(501,10552379831124628979743),(502,544730190538530385226826661910),(503,8539449076849165432230234489806873),(504,927842136270626862),(505,1441254689458290734),(507,166029410197518),(509,1013426478418354370),(511,1013429227600052418),(513,16711852220),(514,12987624833855320195159),(516,1121520016837673154),(517,6899902026121064046707),(518,118211795763354),(519,1013429226861772953),(521,1121526063279177922),(524,36573806464478870050832398),(525,3209985700643714883598),(527,6899902032168378056819),(528,4464630027627306311705),(529,842273197487636595),(531,202316918300751),(534,963881381267652723),(535,4206303523861793161222),(538,1679475),(539,106393073004367394854592566),(540,8744711567872341065870),(541,12483182678),(542,1103511665843454066),(544,11437274089914821189654),(545,1121515617918664857),(546,837732206544936983),(547,9150625515231645474874),(548,58639802121807688792850546),(549,237501491576880),(551,14564319433),(552,950359589014364275),(553,24696889392),(554,130568453148416927244681254),(557,8154433776309922652310),(558,846809020918896792027456340023),(559,3579064710501933449263),(560,115462278545602),(562,11677474865),(565,13893214378),(569,124258706907275),(571,8338838092425132892174),(573,257522661221303457866307723295),(574,931005871429888218025383362614),(577,1121502422503882887),(579,8265136754352538648718),(580,8486322015906839584791),(581,98967590625448),(582,134700644655253),(584,123709622509762),(589,968390482010366106),(605,1035951623716331725),(606,954878033860771985),(607,918844288166781075),(610,869296444452053127),(612,113812473856142),(613,8302025743848804311234),(615,123159329751184),(616,124258706997422),(620,2398346976348290105366),(622,14362820694),(623,124258707005615),(641,9150449853955188408377),(642,8486434621845811880075),(644,93469629595694),(683,111227005224248702539268126),(686,864777993162448926),(712,9003001943873110376496),(723,36573806509521463998349329),(728,23757471843),(731,475423984420481293670821388302),(741,103366643630126),(749,15101214874),(761,8301998709604642701335),(775,106394622747099001271402576),(785,1022573837773095336522956595222),(786,1657384041802375185),(799,4464580488032076292121),(805,193520556802127),(810,123159127916625),(829,1657384041869484079),(844,8486466158039661658246),(845,113262180851790),(847,14315123789751604543522),(852,3449143),(853,3984933612520189952047),(854,3514655),(858,1657391190574424112),(859,15054083459546891345990),(860,3481873),(862,102266796138550),(865,3449113),(867,3547417),(869,3416349),(870,3547421),(875,9150593972441799458873),(876,3547423),(877,14647165183078376472610),(878,14794739135668052885538),(880,26576044090),(881,26844479546),(883,3186983),(884,7416487435122425118868),(887,3186987),(891,129757540212911),(892,3837359664879322538031),(893,3481903),(895,3837283081693209870350),(902,11142189240628413808657),(904,3547447),(906,13872496542762075086873),(914,468418346074177584),(915,105565264421008),(922,3252579),(923,9150404801458388541468),(927,15101026477),(931,2951834876848101343246),(932,3514703),(934,4317051569790614134802),(936,3383639),(937,3449175),(942,9150296712869919252510),(943,102815478431790),(944,711649014735487006),(948,3023201),(953,1116972981198831736),(957,3449191),(958,1400676665629884454),(961,58639654547857848767987850),(964,2040035),(967,486445940870938703),(976,9150269686871960772624),(985,13893181582),(986,1441187618846343197),(987,176478864670768),(1005,126456320385126),(1020,130870020295329207393058863),(1050,810742502202261534),(1054,1585333595798167632),(1055,13577290080341602082863),(1057,819735405792378934),(1059,837749804301860922),(1061,864771402066083904),(1069,1008886590141939808),(1071,511841506800300719987525046715560516452374),(1073,1734183115005848895502),(1075,4464575984982204809263),(1077,1035945575999725773),(1105,12618009843414642122777),(1144,13893181455),(1170,111228259737975696661471312),(1171,1360112928807968785),(1172,3383655),(1173,3383583),(1176,3984857051327128535054),(1177,1117019166458323040),(1178,9150621011629736509529),(1179,4464580488031405129753),(1181,103366643605651),(1183,3547457),(1186,2398328957551734112270),(1187,3449209),(1188,65289410679054060817121415),(1192,3383599),(1194,4464575989930946658329),(1195,4464634536726706651192),(1196,13872496542763082063959),(1198,3579082724899234766870),(1202,7896044216647773003834),(1205,103371053621237204633706521),(1206,1035907085978312785),(1207,711647912471961630),(1208,927825645609418830),(1210,4464634531777360625712),(1213,14765670607),(1220,11142297321521979711530),(1224,175926222979119),(1227,193520556769297),(1230,11437526296992653131814),(1231,1288077325875011598),(1232,8486430102296889712670),(1233,1771099123350428139534),(1236,121508920557632),(1237,292764765259087886),(1239,1771099121151404851214),(1240,2398346971950243561486),(1242,7158187983745028841627),(1246,3514721),(1247,3579082724900442931247),(1249,3481935),(1250,24181431311148993462222862),(1251,11142743207571903340558),(1253,6899883967736116011039),(1255,1040449725315760209),(1257,8264857495984155508782),(1260,8301989711202151415872),(1264,3383607),(1265,36574286156372784414244886),(1266,4464634531777360658488),(1267,2629943),(1268,2398324453952576495638),(1273,3247018808625449877526),(1275,1771099121151404851217),(1279,3547439),(1283,9150593984536427307062),(1285,2398328961401300049958),(1290,106115422896282),(1292,102815008735374),(1296,129755929600175),(1298,932341340804694166),(1301,2398346971951317434382),(1302,3383631),(1305,2744607),(1310,8486340029205837258813),(1313,2398328957551734079502),(1314,4464634540575601393744),(1315,116560246309013),(1317,96768768483467),(1318,8486340030308973068315),(1320,3481969),(1321,355825054573084689),(1322,468427693466451985),(1323,1851597),(1326,1441187618644942865),(1327,1585333595798208599),(1332,968387732895285383),(1335,12550758446),(1336,102816753819802),(1339,355822855549829137),(1341,13872496542762679066649),(1342,9150593954294085918775),(1344,8053899350),(1345,16710942806),(1346,66494720499940390758244366),(1351,2398346971951317467150),(1355,1116976274834137143),(1358,120960373448863),(1361,13208332681418425950255),(1363,16376365165),(1364,15167873163),(1367,13893157006),(1368,15167774859),(1369,842273747377578119),(1370,96768164479022),(1372,1693419987257720888),(1374,932356185352691847),(1379,7084369466306188484638),(1380,16710811702),(1381,124259646652605),(1391,2398324455052692103190),(1393,36574286174413023661793297),(1395,1360122824748253222),(1403,7852630109),(1408,486442091975933969),(1413,12550815901),(1415,7158129427602614665262),(1417,102816283967647),(1418,14430060714),(1419,1597594),(1421,14094557338),(1422,134155184119995),(1426,1116998270905163831),(1429,15101173914),(1432,936862535503962271),(1439,31435871654542306642878486),(1441,14094393483),(1446,1121499673859096746),(1449,1679514),(1450,13960339654),(1452,16376406204),(1453,6715263390866586460175),(1456,3247018815222519644182),(1457,1288077325875011610),(1461,58034047809302028981575737),(1466,3579064714900986707990),(1473,136903963140277),(1474,15168299213),(1479,1657384043480358991),(1480,3247018808627060531226),(1483,3984965147614998364240),(1484,238054669541398),(1488,235851754438735),(1489,36573991003987097997140038),(1490,837756952133451792),(1491,114363102478471),(1492,3984965147614125834310),(1495,4464575984431777832985),(1497,120960708993171),(1498,1441187618846277661),(1501,103366643761311),(1505,102816283877515),(1512,1657384043480096815),(1517,4464575989931013840921),(1519,4464580488581832212536),(1522,12322888965331752706122),(1527,1441187618577834009),(1531,14295728282),(1534,2914878328411368275999),(1535,106115422830746),(1540,12655457293009133510712),(1543,120959836577951),(1544,127243907144476693860114454),(1550,115462278439071),(1555,102816485294234),(1558,14764630091),(1559,819754099772031030),(1562,3579024175354226065422),(1563,193520556769359),(1565,9150512907648506642489),(1568,819708464468508697),(1569,1860102650487038022),(1570,14765252747),(1571,14765482123),(1572,13893156879),(1573,106115422896298),(1582,9150422813657874776121),(1583,1657448921243123792),(1587,16443416783),(1589,16376406077),(1591,136355885244596),(1592,12550750365),(1596,1040428282691068039),(1597,9150648031032437604531),(1602,87421443268750),(1603,927828394523099279),(1608,9150449851754554531870),(1609,3579064711052628934670),(1613,1040428282691272873),(1614,103366643761299),(1620,1950152650117210126),(1621,118208171499662),(1623,873796744135131270),(1626,614087780985245649635946004536),(1627,7158124910807975280774),(1628,113812541137055),(1631,614087780985137544553192095774),(1632,15168299178),(1633,837748699420827695),(1634,6973639411135840378894),(1635,11031603344631304355874),(1637,202325776760880),(1638,292766964282376206),(1640,116009148244110),(1641,13557293213),(1642,13556883499),(1645,8486511180284925698087),(1649,927828394320977935),(1650,12322888959833724805134),(1654,7600896314770914394139),(1655,3209985700644520189966),(1656,1504255607157899278),(1657,927847081589481519),(1658,7600923336362504347663),(1659,711647910324215838),(1662,8265069173412978876431),(1668,614087780320919616370755772463),(1669,4464575989930946650137),(1671,864790096045736000),(1673,972895730300797075),(1678,111063292403859),(1681,101716571013289),(1687,15168037037),(1689,4464575989929402900497),(1692,788217355763310608),(1695,968383331963191431),(1706,788223404620783751),(1708,13577348633185682464815),(1709,106115422945456),(1712,136905036882101),(1717,13960339598),(1724,1008923974476701785),(1725,1117015863091470423),(1728,117112015798416),(1730,1117015867252736089),(1732,468418346074177553),(1737,226506375299120),(1738,127004197142558),(1742,31133418919791602235465750),(1745,927841585306673206),(1746,7600878300365559554063),(1749,123157785501792),(1750,12322888965331752706062),(1751,869281594937565214),(1755,932341339932188702),(1758,1116991675178483832),(1759,1035945575932084363),(1763,15839535292),(1764,124806650757288),(1769,12618117929806504124441),(1771,9150548930945954291766),(1772,1693419988130259000),(1777,105562780344367),(1779,614087780690106756606738104456),(1780,12987516721075380150302),(1783,711647909250457630),(1784,1612355193965133862),(1785,1040437628540108969),(1786,7158178970498392998043),(1791,846779546028318867),(1795,8486430115490425069607),(1797,134156257861819),(1805,963870386016215063),(1810,9150620988537844391975),(1812,12322780866295170981919),(1813,100949106358957323512569887),(1818,3837278587440035397649),(1820,175926223011887),(1824,2914801762269296582678),(1825,1288072927291629590),(1828,797194314018463800),(1836,91284893901607603404111910),(1839,123617129618052973334986786),(1848,15101190291),(1851,14765645971),(1852,842269348726972551),(1856,13960339591),(1861,15101264080),(1864,1657381842779119633),(1868,3210026235790281293849),(1872,10551929466763308425241),(1880,7600923328665922953231),(1881,3984933619667955097647),(1882,486445940870971471),(1883,31133418919791602235465802),(1884,7158160953350030549130),(1889,11843201539279130247199),(1890,26296534905579585715617823),(1895,113643491624268673533354039),(1897,9150512902143969075257),(1899,105565599457344),(1901,932332544376094855),(1906,7600896314764337471503),(1909,111611772813446),(1912,102265185525790),(1915,9150422813660022513722),(1916,554655172496268449266531500182),(1918,1035933475532513344),(1922,614087780985245627645176692792),(1924,15101263953),(1925,102815679758382),(1927,3579064710500725284886),(1929,468427693466443793),(1932,166583260020784),(1933,102264246001680),(1938,102264782872600),(1941,7158178974346951868550),(1942,968387730009702535),(1943,8486466127797655748697),(1946,1035907085977919535),(1947,68311946670107403721367690),(1951,127007485706375),(1954,1116998272919207993),(1957,235851754471503),(1958,29319845682378930330525721),(1959,2066283055127776673814),(1960,927828391167139870),(1962,11807033199947460124720),(1965,8486322008206566809616),(1972,4464575980034402484241),(1974,58033752472213224987942950),(1975,31132754692872166214721561),(1979,96768432914478),(1981,31131869222130632009891854),(1982,8560262142083443318919),(1996,1013415479945461784),(2007,7084369463005371957271),(2023,2398324453402820730905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576148 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x239c27985e10469 0x297c5b084b5096e 0x14c409f883d07ae 0x8426e805300fa) (w 0x24ac4a389c30ec6 0x45c5b186d30daa 0x35e203ec0e309ba 0x105c3eb89f303a6)) (q (w 0x11640a940a98326 0x10443fd834916aa 0x251c5c883ef0cf2 0x5fe2278b630da6) (w 0xbc41bd8dc90bfd 0x116430981530c12 0xdd43744193894e 0x5fc6bc819316aa))) (q (q (w 0xa341558b1b01d6 0x113c3d980b510b6 0x11bc0c0817b077e 0x270c05488e100ae) (w 0x45c5b186d514a2 0x240449980e309ba 0x66c03e88cf11fa 0x1f60298021007e)) (q (w 0x1b641df88f10349 0x5340c0876d02f6 0x2a60cd805708de 0x2a44458da30529) (w 0x223c071889909ba 0x1f444a88891082 0xc74340805300f2 0xac44c440798042)))) (q (q (q (w 0x2a60f5842e80fb 0x2444473876307ad 0x3ae4cf8f7b1256 0x2a419f85e10ef9) (w 0x2444738e0711d6 0x892075c0eb012e 0x1374075846f027e 0x11141ca805301c6)) (q (w 0x1a040af815d072e 0x1ec2648cfc81d7 0x2c5c07588fd1ef6 0x5541ca8397088a) (w 0x1112075c6810336 0x238c03e415d8d02 0x244045839311ce 0x1f60d0833f012e))) (q (q (w 0x1f471283d71c0d 0x1b5437d86d30d52 0x1f60d1892b0ec6 0x38942e883910341) (w 0x134409f85af1222 0x42c19b84dd00fa 0x68c369877b00a6 0x22c17780a880fb)) (q (w 0x68419f85cd0122 0x1a0447e8cdb1266 0x1b4c354877b00fa 0xc74075815d0346) (w 0x14c01080790216 0x1304153846080fb 0x1d8c494802b097a 0xae02b846f029a))))) (q (q (q (q (w 0xac445805f1e1d 0x13745038f130f92 0x223c44c80e30bc2 0x14c03e88951112) (w 0xc7403c810b0d02 0x15e40c3405f8042 0x1094689407989aa 0x2e141df8847018e)) (q (w 0x11cc237817b04be 0x1f644f82e1008e 0x40c08b84dd01c6 0xc7444180210336) (w 0x97c07840eb80be 0x11cc09f84dd00fa 0x14c457819b05c2 0x1f409f843a80fb))) (q (q (w 0x14c45788a501d6 0x379a03ec02100be 0x4040e98203099e 0x211c02784c51292) (w 0x13a427085230486 0xc0416a8a570a3e 0x227c17080470062 0x228468587ef007e)) (q (w 0x22ac02988af00fa 0x137408188a50042 0xc7402f8883022e 0x317a01fc05f06ae) (w 0x30d436a846314a2 0xb841658031034e 0x1f445088a5063a 0x22bc01088ab0bc2)))) (q (q (q (w 0x3672027c05f00a6 0x13c07184dd068a 0x1f44508269007e 0x14c01088ab114a) (w 0x74c661403f80be 0xc426882690dfe 0x22bc2f088a505c2 0xfc085821900a6)) (q (w 0x45c26e80211156 0xc7444181070fde 0x13e02f835700be 0x1e0203ec2e109a1) (w 0x13742e6803d1732 0x1f4268813f0b5e 0x86402988af114a 0x7b201ec8ab0216))) (q (q (w 0x30d427b847900c6 0x3b944ae8f0f10c6 0x13c01e88a104d2 0x178445288a70336) (w 0x42c10c8053115e 0x22ac18e8883007e 0x6a401ec02100be 0xa1a01fc31d1106)) (q (w 0x38c187404f886a 0x13e010804f00bf 0x3ae0cd803d113e 0xd6c60886d30599) (w 0x220c01e81d71e4a 0xfc02988af063a 0x3c6127838a807f 0x22bc3f7836f06b6)))))) (q (q (q (q (q (w 0x137420b81d709ba 0x84455803d01c6 0xfc029831d1106 0x22bc2f080eb1142) (w 0xfe01088ab00a6 0x17ca075c1d70079 0x66c01e831d01c6 0xf4104804e8203)) (q (w 0xcdc01f404f8336 0x57e0e8803c82bb 0x4dc542808701cd 0x840ad8ced149a) (w 0x57c0cd803d0b36 0x8c1578ab8810f 0x294a073c8e711d6 0x20043ee8dd3185a))) (q (q (w 0x63c4f941379222 0x76409b8417150a 0x251c07387530b0a 0x21c07581a30da6) (w 0x14c010815d09ba 0xf401f86810202 0x7643e44087809e 0x13740ad841714ee)) (q (w 0xc1c44580e31016 0xc740278087112a 0xfc340803d0042 0x3400980168043) (w 0x5e25d80c6801b 0x192c20b84270355 0xf6297852d095e 0x3c0b984750859)))) (q (q (q (w 0x2684298809a807f 0x1d32027c0e309ba 0x13d40a5833b01ba 0x1d643888190810f) (w 0x20b440e804e81bb 0x847a88d95106e 0x3ae18e806e809f 0x3bda080c0211de1)) (q (w 0x25aa09bc9650cb6 0x19d43ed861f0cca 0xd6c3a889471a66 0x14c1b687630eca) (w 0x1fbc3e58137132e 0x134405b82d8826f 0x134a0a5c2e10596 0x56e05b8b310f66))) (q (q (w 0x7040de8681026d 0x11bc0ad41018202 0x4060808daa826f 0x8c086862314f5) (w 0x1c40c640238fee 0xeb406c8155083a 0x36dc14783770d6e 0x17fc3018e5f07ce)) (q (w 0x190408586cd0ea2 0xd241ac834f056e 0x1db43b186090506 0x169c1b58a451e26) (w 0x121c298883d172e 0x38c0bd84dd0af2 0x20dc2f0805708de 0x20746ca883b100e))))) (q (q (q (q (w 0x7243e1896f1066 0x40401081d3037a 0x38c01584dc82b7 0x365441d8837197e) (w 0x576010831d1056 0x2dc30484870d19 0x291408586130c82 0x2944402826d0bc2)) (q (w 0x2aba0afc5a50ece 0x228c1b88411035a 0x20020b9c46f021a 0x1d44237817302be) (w 0x1d40e085a50ec6 0x5740718d8509ba 0x42a0afc15b0202 0x17840868411167e))) (q (q (w 0x1e843df8b55026e 0x21ac25384b90fc2 0x13740af84a712da 0x5740e0807501c6) (w 0x4de029810102b6 0x4dc010804f1075 0x105c04d404f8202 0x4340438a7a8137)) (q (w 0x4ac400891106b6 0x251c07381290136 0x1b1c38887511252 0x16943b687630eca) (w 0x38c043c4dd1b0a 0x70432a81bd063a 0x14c0808137009e 0x58a027c10100ea)))) (q (q (q (w 0x274c17a87b309aa 0x13746c28265021a 0x1fec467848f01c6 0x3c2073c9331202) (w 0x38c26e8d85082e 0x1fec18e80e71e0a 0x29f448081c1037a 0x24cc47e80211062)) (q (w 0x404027805300ea 0x39e7788d94809f 0x17a00bc0e3002d 0x3c202fc0211056) (w 0x38c26e85351342 0x1f941ad8ef100be 0x20ec41b85e103ae 0xfd479b405f8042))) (q (q (w 0x17a009c3f90026 0x39c029804f038a 0xa64119405f8042 0x40614c823681cf) (w 0x42a094c2670215 0x8c408540b5816a 0x2c6058810a8257 0x2e205ec2990179)) (q (w 0xab408540b98532 0x296052810a826f 0x42a05bc0b70215 0xa64171415b85ae) (w 0x57e14c892482bb 0x42a0b1c2990735 0x32dc08541739442 0x5fe65c810a82f7))))))) (q (q (q (q (q (q (w 0x42a0c0cc9b0215 0x34e408541879a46 0x63e512810a831b 0x42a0c8c7830215) (w 0x37fc0854193957a 0x6866fa810a8337 0x13420d3ce790215 0xc0408541a98532)) (q (w 0x6b6525810a8357 0x42a0e4cef90215 0x4408541d198f2 0x75e697810a8023) (w 0x42a0f5cd550215 0x1bdc085406f80de 0x3a6074810a83db 0x42a0a7c14f0215))) (q (q (w 0x26d408542099566 0x5960b2810a844b 0x42a040c0810215 0x1414085422f8892) (w 0x8ce137810a8463 0x51204ec09d0215 0xe408541458532 0x1b6036810a8073)) (q (w 0x42a11ac3c90215 0x65c0854007800e 0x8de1ce810a832f 0x42a12fc4df0215) (w 0x60c08540ff81fe 0x99e6f9810a8307 0x42a0d7c299035d 0x8b4085400b8016)))) (q (q (q (w 0x4e609c810a845b 0x922075c0eb0215 0xa6403e42498532 0x9b614c846480fb) (w 0x36fa085c3090215 0xfe400640ad815a 0x178435e8318801b 0x31043c48f131132)) (q (w 0x7043e4888f0352 0x208c07581bd0fda 0x9be027831d0042 0x118c16189c71601) (w 0x1db44ff80891926 0x1fb4258853f0b4a 0x9bc44580eb037a 0x8441181c10f92))) (q (q (w 0x3ae18e804f111e 0xc7407580531131 0xa9c265404f809e 0x13c0e2805e81d7) (w 0xc74010804f0236 0x1eac4de814c8043 0xccc071801f1d9e 0x178401088271062)) (q (w 0x9c41d8ef1106e 0x2e843d5404f8042 0x20ba02fc5e10cf2 0x20b402f853101c6) (w 0x20ec4188ef1009e 0x840138c91106e 0xadc55a404f8666 0xccc0a5411b841e))))) (q (q (q (q (w 0x8476b414b809e 0x3c940dd8f1a837b 0x22842f08d0b011a 0x6f41aa88a51156) (w 0xdb40a5804f0d02 0x38c015801e8297 0x52c04687cb0057 0x140c44d88a50026)) (q (w 0x22bc2f080210666 0xd120dec04f1156 0x140c44d886701c6 0x71645780210666) (w 0x3c4a137c02102c9 0xac45b87cd0a62 0x9bc2f0802101c6 0x8445f88c31172))) (q (q (w 0x13c009814b0666 0x11842088c4284df 0x5343d98aaf0ec6 0x7c141c53108de) (w 0xccc009814b01c6 0x64a143c04f016e 0x35ac34c84a71c92 0xa1c49980e308de)) (q (w 0x2dc13783550296 0x53400f4193809e 0x264439189bd01c6 0x9bc0a583550666) (w 0x11439242878326 0x336c49982c11356 0x9bc1aa8333050e 0xf4c34a40458326)))) (q (q (q (w 0x12f421c8727087a 0x4a402082a7156a 0x42c34c83bf08c2 0x1ecc6b58aaf19a6) (w 0x4c01080e308de 0x52c1998193816e 0x31245154287809e 0x206c2e883b30822)) (q (w 0x6a43c08cd30b5e 0x389416087f908de 0x9bc0228911050e 0x1160278333037a) (w 0xe0404d80e3116d 0x22fc45c8151116a 0x1fba0d4c0211092 0x17845ed808d174a))) (q (q (w 0xf7a0dec8ab04d2 0x24fc388899d0236 0x3b3c5ef87ad071a 0xccc071801f0a62) (w 0xaac1b0411b86aa 0x634116865502de 0x23408d807b014a 0x205a046c3550bc2)) (q (w 0x183c0da876d00d6 0xccc0a580e3010e 0x11447384af009e 0x6a41aa81bd011a) (w 0x1ae02780450296 0x23632a8d890fad 0x23b43fd8d8501e1 0x23b420b808d0376)))))) (q (q (q (q (q (w 0x23f4470893301c6 0x1140d4835500d6 0x86a035c04f0296 0x12438d857d145a) (w 0x6ec40d87e10f6a 0x26c296852f036a 0x38c00f8087082e 0x242c43280211186)) (q (w 0x244448088eb095e 0xccc027814b008a 0x7a024c06b115e 0x1694043c0e3007a) (w 0x1c8c5168a51137a 0xb3c5da871b0e42 0x6ec0da87e11036 0xccc0a58049152e))) (q (q (w 0x8446188af009e 0x11447584af1222 0x282a024c06b1202 0x8640e289890726) (w 0x264438d89510582 0x12bc071860e809f 0x1c8c4de804f11ce 0x124022814b1322)) (q (w 0x1140a581a906aa 0x1ac02788fc80d7 0x1140a581a906aa 0x21c61b404f8092) (w 0x1fe43a5876d0f2a 0x244447588af0666 0x240401088c30582 0x52c0228049009e)))) (q (q (q (w 0x1f0c67b8e34808b 0x4ec1d98807039e 0x20b4024c5850bc2 0x11477880e3061e) (w 0x209c41b882b104a 0xccc01080271922 0x1ae1a0845c809f 0x1fc41c58535049d)) (q (w 0x7c1a081bf058e 0x3b5c2f080e302ca 0x1141998021117e 0x129c6b54087809e) (w 0x1784046c2cf0e4a 0x4ea078c8ab0f96 0x2343e0411b8b0a 0x23608d83b30bc2))) (q (q (w 0x16145578c0906fd 0x7c04688011e5e 0x70c078868101c6 0x6e419981bf016e) (w 0x21c1aa8045009e 0x22847b487ca811b 0x14d457140f19156 0x1f8c3e086410c12)) (q (w 0xeb41d98b590d26 0x3c41aa85850276 0x19042c8411b86aa 0x16144f282cf0966) (w 0x239c51e8f2f0fba 0x1a04071801f0236 0x2340df81c301e2 0xccc0dc808706aa))))) (q (q (q (q (w 0x3e62043c045009e 0x1784071801f126e 0x8445f8ed70432 0x1f400b408d8666) (w 0x3840548df08237 0xa8c19e802500ba 0x254410c898904c2 0xf7c38d892913c2)) (q (w 0x3ac4bd402586aa 0x1f408d858500bb 0x24fc22a40138026 0x9203ec5e11322) (w 0xd5410c807d0582 0xacc3864025811a 0x20043ee82891d32 0x25444f081bf0386))) (q (q (w 0x6e438d801f147a 0x1f6c473899101c6 0x4c01288ab1206 0xccc043808d06aa) (w 0x7a009c045009e 0x524065402581c6 0x62420b84b30a36 0x8540c9807111d6)) (q (w 0x1b2c35c8989043a 0xe544f489510ea2 0x1c841c982ef05d6 0x3a64167871b0e3a) (w 0x1f841d987b5021a 0x70c163881b100a 0x38c0dc801f037e 0x22bc022833306da)))) (q (q (q (w 0x84013883b1186 0x4c488890b10ca 0x1ec03c401380a6 0x11bc2648b1b0aea) (w 0x13e5b18155008b 0x2dc26480810281 0x84108889f104a 0xfa2038c0130d02)) (q (w 0x7c2b981030af2 0x33440e48d851e4a 0x5ec0a081bb0cca 0x3c6c05281ad03a2) (w 0x8841ef82b7059e 0x22844128047101a 0x2294457889b0a06 0x8410888a7113e))) (q (q (w 0x4c03883330d02 0x841088ef080e3 0x199400940798026 0x108408683ec8103) (w 0x16140df8f2506de 0x84457889b0a06 0xccc040801f00e2 0x7a038c68100f2)) (q (w 0x53423785a5139e 0x229411088a1088e 0x1c8c4de88af114e 0x206086820680f3) (w 0x3c94332801f06de 0x1c7c4068079037e 0x226c2818991008e 0x1c47788333115e)))))))) (q (q (q (q (q (q (q (w 0x1a0401080130422 0x1c6237842c808f 0x14c02380750025 0x11e0b7818e8027) (w 0xbfa03cc609043d 0x1c8c30489bd040a 0x3aca043ce390d56 0xd7419a85790c12)) (q (w 0xa42043c087075a 0x11c0bd408d8042 0x5fc05b80570322 0x4c0468384808f) (w 0x208a052c169011b 0x1af2054c0210522 0x3c4c3e440b78026 0x294447802b140e))) (q (q (w 0x38c44c85e11112 0x137431f83150026 0x22542f080b701c6 0x4c44288991046) (w 0x5a40528021004e 0x32e253815e8057 0x3172075c1d50f85 0x2dc124411b837e)) (q (w 0x14c0b4802b014a 0x1ecc1da80b88057 0x15c2378065077e 0x4c0544065801a) (w 0x22aa054c227014b 0xe6434d816d0cce 0x1374015836d0d02 0x36ac02980b70cd2)))) (q (q (q (w 0x1be009806e8173 0x23605c82270119 0x281a0a0c0b901c5 0x368c44a809b010e) (w 0x8444288411116 0x23405c802b0026 0x89a043c14109ba 0x2e403a80870172)) (q (w 0x21c113888e810f 0x2da043c0b90026 0x46c078408d8306 0x1a040158087115e) (w 0x2a604680a88137 0x2a4046822700dd 0x2264163813a80df 0x225405280530b0a))) (q (q (w 0x220c183880b0766 0x21c0098021110a 0x1e541c7824c811b 0x7546718557053e) (w 0xb042c2804906fa 0x2094413882d0bc2 0x84013883b106e 0x14c037802b010e)) (q (w 0x1a040718340804f 0x378c3e68eb1003a 0x22fc46185e10386 0xac010889b116a) (w 0x21c0e180268043 0x1bc01380210136 0x14c0468227010e 0x4c35e80748043))))) (q (q (q (q (w 0x4e01086670042 0x20b4671801d0f85 0x38ac5f28830803b 0x9e0ea88308043) (w 0x4a015c1c30179 0x15b409840498712 0x2ffc62580f700a7 0xc416f406f8026)) (q (w 0x1e541a082c50db2 0x2e3c5d48eb50a76 0x22d445d88490f1e 0x22e4442880f1dfa) (w 0x11bc03788271186 0x181c3048c7108c6 0x4c53782e103da 0x4c0718028810f))) (q (q (w 0x24a40a88d92811b 0x10415b85cd155e 0x3ddc16e85b1041e 0x15439a85e10a12) (w 0x1b8446188b9117e 0x1240098a6f011a 0x30c52a4041810e 0x69c09b87cd056e)) (q (w 0x22fc2f08051046a 0x10418e88c31172 0xe0a020c01314de 0xcac30986450c86) (w 0x1c844a38a511bb2 0x23841f985e10e3e 0x3b4c475885111c6 0x4c17081ed0c12)))) (q (q (q (w 0x7c0188cf080ab 0x2ea43c58417145a 0xc12043c5e1171e 0xb7c24a8dd90c86) (w 0xc44958a2d128e 0xfcc00f871b0e3e 0x216440a86d70272 0x21c447883111f2)) (q (w 0xfaa043c01307aa 0xc43ca88f70db2 0x12bc15b82d50c2e 0x20ec48081a10ade) (w 0x15404388990072 0x1824303846308de 0x29bc1708c7103da 0xfca01cc0130082))) (q (q (w 0x15640b83550442 0x244448188e711fa 0x31c42378039112a 0x10453782e10c0e) (w 0x2d40f940398026 0x11bc085830d05a2 0x21e0098a6f0462 0x20b409c80e311bd)) (q (w 0x21c1ea8c3b1116 0x105c012409b8026 0x14c475b40259746 0x5cc23180e3003e) (w 0x4c01284af0c12 0x38c09c801e804b 0xf5444788310dae 0x2bc1f540a58026)))))) (q (q (q (q (q (w 0x38c107801f082e 0x226441d806d0a12 0x960098a6f004a 0x2254488890300a9) (w 0x16c404d80a5004a 0x29bc63886e10e6a 0x12400980390082 0x239c2578930804b)) (q (w 0x1ec15b83f111fa 0x1d7c09b846308de 0x7b407f86070c12 0x4c0128a6f05c2) (w 0x21a012c025044e 0x11bc16882e1044e 0x28cc5f240398026 0x209c45c88bf07d6))) (q (q (w 0x10600988b5110a 0x4c44583eb1059 0x4c029841e80ab 0x327407d806880a7) (w 0x42029c01300a6 0x195403d80d703d6 0x4c53784930932 0x268424481a28023)) (q (w 0x28b402a8011082e 0xadc1ee871b1256 0xf0c112815502ee 0x14c1d183ab075a) (w 0x1bc32d801f0082 0x6ac30381d708c6 0x9453782e103da 0x92008c0130072)))) (q (q (q (w 0x9432e801101a2 0x48c2fd8c7a8023 0xf1c1d78b0b0b1a 0x4a012c01302d6) (w 0xbec009404185f2 0x1a61e1801280ab 0x4a043c26b0025 0x29bc009409b84ea)) (q (w 0x2a612b8012814b 0x4a057c1790025 0x5ac00940b582ee 0x2e60ba8012816f) (w 0x4a061c3a30025 0xea400940d7874e 0x3de1d2801281e3 0x4a07fc3c70025))) (q (q (w 0x124131410b8756 0x48e02482f68237 0x4a098c3c10025 0xe7c0094139878a) (w 0x50617e80128277 0x1b8a0a4cc470025 0xc34009414b8092 0x5965c1801282bf)) (q (w 0x4a0b5cbff0025 0x356c009416f9776 0x5d6196801282e7 0x4a0bbc75f0025) (w 0x31c400941799ac2 0x60e538801282ff 0x4a0c4cb430025 0x3474009418d9276))))) (q (q (q (q (w 0x6460248e58831f 0x4a0c9ce0b0025 0x312c009419b8336 0x6860d080128347) (w 0x3920b0c04902c1 0xf8400940e58092 0x6a61f28012834f 0x4a0d5c5cb0025)) (q (w 0x65400941ad9786 0x6d658e8012832b 0x4a0dcca9d0025 0x7b400941bd981e) (w 0x7267858012838b 0x4a0e7c3bd0025 0x2d3400941d18816 0x53e0a7801283af))) (q (q (w 0x4a0f5c04910bd 0x2ecc00941ed87a2 0x83e60e8012840b 0x4a104c2090025) (w 0xf3c0094211883e 0x86e1688012842b 0x4a0a3c1470025 0x272c009421d865e)) (q (w 0x8b62118012844b 0x4a118c73f0025 0x8bc0094235942a 0x8ce1198012845f) (w 0x4a014c0290025 0x309c009409d813a 0x1b603680128493 0x4a126cb130025)))) (q (q (q (w 0x1240b84245848a 0x5c60cb80128093 0x4a0cbc2370025 0x19c00940998132) (w 0x836106801280cf 0x4a11bc25f0025 0x2864009424f9e56 0x97e1d7801284af)) (q (w 0x4a01ac0350025 0x16340db4013868e 0x17a0dbc0ff04be 0x20dc41d8c910a62) (w 0x2d8c413405f905a 0x24fc36c83dd110a 0xf601e8c3684c7 0x4e600a81390335))) (q (q (w 0x66e00881710595 0x1c11780b10069 0x440cd80b9000f 0xfc40a0822e8163) (w 0x2e4023805111fa 0x11e05880110412 0x11440e2868b0ae5 0x6540d5824905c2)) (q (w 0x1e05c80a5000e 0x6dc0bf40118022 0x50675c81b28163 0x46023865d0021) (w 0x176a023c2e1046d 0xb2c052821109d2 0x4942ba419b8022 0xb240ca41258b0a))))))) (q (q (q (q (q (q (w 0xf9a0cdc19b0022 0x8261dd829b063e 0x72477580370a51 0x35426682e7089a) (w 0x1bc16584910b5a 0x1cc30380390022 0x15bc17081c50526 0xb8430381a10ada)) (q (w 0x726052819b016a 0x4de128824b026d 0x13644f983311169 0x14ac20780c51e8a) (w 0x1e5430b84a70b5a 0x2d62117c01f04c6 0x20ea060c0c30182 0x8bc3ca88370d6a))) (q (q (w 0x182406083ad04c6 0x161408e801f0006 0x554008808d01c6 0x68415b80390392) (w 0x5da001c19b014a 0xa019c02f0066 0x14c0e2411d839a 0xb8405281950c0e)) (q (w 0xb9c0c3867e80a7 0x1a1c06a84cd08ae 0x102414980c10b5a 0x1cc0e28b0f0ada) (w 0x11c05a80a50c0e 0xb8408e80030022 0xe00180d100a6 0xa023c06b1185)))) (q (q (q (w 0xb845584003800e 0xd40ca81a7049e 0x29400180110016 0x7545b58944800f) (w 0x2ec15b865d1b7a 0x7fc0fd884b02f6 0x6843b082db03fa 0x2c18e80b5015e)) (q (w 0xe405280030022 0x1a001c00702aa 0x282001c0030172 0x73c00a40078126) (w 0xc13382490422 0xa5c0ed400b814a 0x56c643846b03c2 0x4e40c08187026e))) (q (q (w 0xd4005800301fe 0x3cc07682490356 0x2e0ca80a50422 0x4611682490279) (w 0x2e001800b00e9 0x42a00acec307b5 0x7cc10d40118022 0x3a423780b5015e)) (q (w 0xd6052800b0006 0xeb400f819d1095 0x7c40618665041a 0x1dcc16d88430ec2) (w 0x2bc05a80a50006 0x67445c40398016 0x195441e888f1062 0xc0c288829680a7))))) (q (q (q (q (w 0x15c42fb81db0d1a 0x1db4029858504ee 0x19941d6801f04c6 0x61c12981a90bba) (w 0x8b40a782e70e4e 0x2d405b8155041a 0x27400581a1056e 0x1b403d80330466)) (q (w 0x29409585090076 0x1d401a80390006 0x196400186670006 0x65c03a400b8006) (w 0xce00580030252 0xcc0b8822d0131 0xc03a80030016 0x63a001c0030cce))) (q (q (w 0x4c4005c0f90bf6 0x8d4014829b0cb6 0xc4666403382d6 0xeb400182cb017e) (w 0x2c14d403584ba 0x2e019803501ee 0x33d41a085b7104d 0x26241e54035803e)) (q (w 0xe61608ae70542 0x45c01dc0bf003d 0x221467a821910c6 0x14e0018827117e) (w 0x25c22885db06c5 0xeb461d835501e2 0x254438d8e391322 0x1ae1708cc10072)))) (q (q (q (w 0x2ff4547879500b5 0x22644458da5062e 0x1ac4208891112a 0x1ae16082e11982) (w 0x20ec563821902f9 0xb0403588371046 0xc0198cc100a6 0xea035c2e10016)) (q (w 0x1784001888508f6 0x18c03087468077 0xb54228810a80c7 0xec7a281d51172) (w 0x22d410c85e11eda 0x22fc461888519ea 0xc0198cc1104e 0x1892036c2e10016))) (q (q (w 0x88437983270092 0x5845288903038e 0x86410b810f00c2 0x290c4a287211c0e) (w 0x79c1aa89911356 0x1ce00182c1020a 0x389451583ad0351 0xb041708cc100e6)) (q (w 0x30ec76240938006 0xc414e8097003e 0x2c0198cc10126 0x1b4160806b05c2) (w 0x3a2c44740938006 0x1e5430c84a71b46 0x22646d282410bc2 0x24c4488895024e)))))) (q (q (q (q (q (w 0x79c170800b1982 0xc03682c100d6 0x2b1c10c807c8017 0x2c41b88231076) (w 0x2e001803300da 0x4e00980d904e5 0x1ae13c8cc70321 0xefc08380ef0fe1)) (q (w 0x11bc03d857510c6 0x1b60018b1b0992 0x45c03ec65b003d 0x1b467a88630127) (w 0x2c12e80871a1e 0x221445f8219104e 0x2212036c0030066 0x196c01a40938126))) (q (q (w 0x1b4c354833f0c52 0x330445a80931c86 0x22fc442821900da 0xcc1708003104e) (w 0x15843fb406d8016 0x1ec04b84c904aa 0x90c32d801f133e 0x1bf41d686ad17ee)) (q (w 0x8644c48fcf025a 0x24e00182c116a6 0x4141df80ef1001 0x1324237807b0aea) (w 0x56400340999636 0x268c1a583b702ae 0x2ff440b86ad151e 0x239c0db86fd012e)))) (q (q (q (w 0x217448180990072 0x21c24582390126 0xb04005803304ba 0x75a003c00300da) (w 0x2665158093875a 0x44c12a409d8006 0x2d4c7e7809d012e 0x26c204ec0030582)) (q (w 0x25c54181170126 0x330404e8e070432 0x2c01982e1000e 0x1e001806d0582) (w 0xf8c264807b0439 0x4540e340338006 0xedc32d81f9003e 0x202c189815901be))) (q (q (w 0x2ff454789a304fe 0xcc4458da5036e 0x9740438c2f0472 0xc03682c10016) (w 0xce00388911082 0x36b46728f09111d 0x369418b874b1592 0x49c0198cc11116)) (q (w 0x1c4208891112a 0x1b4160800b05c2 0x118c01040078006 0x2c6c2ed8577105a) (w 0x1f9432d80ef003e 0x1c6c5fb8bef0486 0x1bf44a883ad0e92 0x21c4c4812d106a))))) (q (q (q (q (w 0xb045a9800b04ba 0x208c41b821900da 0x262010c003000e 0x1f92019c0030582) (w 0x1e2c5f7803d004e 0x25443a489bd0e36 0xc16089890dfa 0x189c4948aa2804f)) (q (w 0x8644c88a0b0e36 0x9f466380488127 0xeb44ff80128093 0x12433d86ab0f2a) (w 0x1f940ea88311ea2 0x24c1a5835106a6 0x25400f89a1004e 0xcc0188ce3011e))) (q (q (w 0x8640108cc1105a 0x207441988371046 0xb8403682c1000e 0xce2003c00b0006) (w 0x51a005c2ed0696 0x2f4440080138bbe 0x1824665867e8043 0x16c44c81790ca2)) (q (w 0x9e1a488911082 0x82019c10f0515 0x18240c581050f2a 0xc0e68179117e) (w 0x33c02140219206 0x7a4215804b0206 0xf9c12180fd04fe 0x103402a825d0136)))) (q (q (q (w 0xa411a816b0306 0x10e5a980690006 0xa8412e8cc100e5 0xd544c8871b12a2) (w 0x844888043117e 0x86001820301ce 0x1ec04b84c911cd 0x8641b80210006)) (q (w 0x22fc025c18302e5 0xc01082b70582 0x1b605f80028043 0x109423b84a70939) (w 0x61403b409588de 0x4940db86d70e6e 0x80c00840779da6 0x242c432809500ee))) (q (q (w 0xf7c1ee83550cb6 0x694206824300da 0x45c356871b003e 0x26bc02186fd12a2) (w 0xc10c8b530546 0x30ec221825480ef 0x22d47e787f71d8a 0x25c264801f0052)) (q (w 0x2d4c03b807b0062 0x86410180e705c2 0x18240c940778006 0x8d441d83250d6a) (w 0x18241bc4095839a 0x32443f28179028e 0x25441389ab17de 0xa8c4a8871b0f16))))))))) (q (q (q (q (q (q (q (q (w 0x20c204ac0030432 0x18242bc85851d66 0x24c648817902ca 0xa441689a1104e) (w 0x1ec01884c9003e 0x840018077012a 0x7a03bc2e1000e 0x11425e8b550936)) (q (w 0x3ad400987f0812b 0x26a404a88b51e9a 0x59420186090af2 0x4e034800302f2) (w 0x15d42c480951351 0x54445c409588de 0x46c592806303aa 0x25445a80530076))) (q (q (w 0x1b6c37880131186 0x212445d82bd0576 0xadc0258de30616 0xc01082c10006) (w 0x25c2648cf28027 0x1c025801300f6 0x1dc15b800305c2 0x4c025855c8027)) (q (w 0x1c0018077056e 0xa401880428027 0x5641db82128043 0x2a3c13f880b01be) (w 0x11bc12e825f1346 0x223a01dc8911982 0x5943048585107e 0x371c447404382f2)))) (q (q (q (w 0x356430c86091b46 0x222c02188990bc2 0x9c4d5404380d2 0x1e54021803b1456) (w 0x9e448830b0316 0xc03d84c91b49 0x8401388848077 0x2212010c1270006)) (q (w 0x8415b82c10096 0x4c44a88230076 0x1c10180e705c2 0x29a40d740078006) (w 0x2aa405a846f1982 0x5cc1948c6e8027 0x116c29482b7036a 0x4c21889a3006e))) (q (q (w 0x554014865b0062 0x2d466081af04ba 0x8643074021815e 0xa1415280130806) (w 0x59c37d87630146 0x268c36a892b1bc6 0x9742378155034a 0x6bc74084a70276)) (q (w 0xc05780b51982 0x7c20882f28077 0x1ec0188aaf0f66 0x11bc06380210076) (w 0x5541708003170a 0x1c540ec89348077 0x74c400834d0c42 0x294c23184768087))))) (q (q (q (q (w 0x10c79a87dd0966 0xb8400188e71502 0x69436989470a26 0x10e014865b0062) (w 0xadc12e82090345 0x10a025c2a3054a 0x1b5437d804b0432 0xc0148031034a)) (q (w 0x10e01d80b502aa 0xd2c1db80790c01 0x38e4160825d00e6 0x22fc40b80391322) (w 0x1b5437d8a510006 0xd201cc92b0e36 0x2ac15186290582 0xc0cc80390432))) (q (q (w 0xb84021803b016e 0x2d8c36a86fb022e 0x14e0038155003e 0x72c005803304e5) (w 0x238c4288e390582 0x25c0488cf51c0e 0x1aa437d871b00a6 0x2d8c36986d51256)) (q (w 0xec0aa8003003e 0x2fa005c0070086 0xe410c82a30582 0x69436a86fb07ee) (w 0x554001800b0062 0x1c021803b016e 0x37bc23b400b85c2 0x4c740823d094e)))) (q (q (q (w 0x2bc05a876108de 0xadc6d786188027 0x178422a834902e6 0xcc32d883a8067) (w 0x27fc3c58013105a 0xc405a804b12a2 0x86400382e10052 0x4e001800b106e)) (q (w 0x72c573806b1c71 0x3c644c440338582 0x17fc12e84a70c12 0xe62378cc11d02) (w 0x36b40cf80eb1061 0x1d243f2807d0006 0x26ac37e8c9106a6 0xe441682190546))) (q (q (w 0xee00188270582 0x2b9c01980490f6d 0x1e2c01e40438582 0x1bf44a88749137a) (w 0x7544188f510086 0xd441a9834b0fca 0x23c00f89a10126 0x20b401d803119c6)) (q (w 0x2bc3b082c10072 0x8640098827016a 0x2c40e8833106e 0x2e00382e10006) (w 0x4e014806f1629 0x1fb444789551131 0x74c0ec83490906 0x249c15b87c902e6)))))) (q (q (q (q (q (w 0x4c12e80870542 0x222c0d286d50df6 0x55401480210062 0x2d44218003024e) (w 0xa6c10e4013815e 0x225409382e1004e 0x2262010c0030582 0x4ec201888f0506)) (q (w 0x7c66084bd0986 0xc46d28b5b1ad6 0x4c442802100f6 0x2c44a8823016a) (w 0x1e00382e10006 0x2e0f381e51091 0x4e295840f1bd1 0xc0a010cf511079))) (q (q (w 0x360431280278c12 0x4c0ea85ad0f86 0x108456f4013905a 0x4c01cc7e5018a) (w 0x20bc01088310b0a 0xa8412e811f0cca 0x1c8c4a88a51137a 0x20ec4c8871b0e42)) (q (w 0x83441382c11922 0x1c32c8003000e 0xa8466a867a8027 0x1c6c390895114a2) (w 0x1964648403b8582 0x28c3e1803b14ba 0x10cc7408aaf094e 0xc009846f00ca)))) (q (q (q (w 0x4e003820d104e 0x8441881d50071 0x20ec4c88723137a 0x20bc67188271922) (w 0x1c001820d0062 0x8600386590026 0x8401ccf3f00c9 0x1c001801300f6)) (q (w 0x11d404d86028027 0xee33280068043 0x267c495871b1321 0x24043048dc6807b) (w 0xeb413c8271043e 0xd2c1608e3904fe 0x1c6c01e8ed306aa 0x66436a892b14a2))) (q (q (w 0xec00f8117133e 0xc00980070b8e 0x108429883688087 0x251c08b8cef03d6) (w 0x1264cf86d30ea6 0x122025c1511079 0x378c15d81d5164a 0x9ea024c8c30006)) (q (w 0x7542d687cd094e 0x108433a87f10a56 0x22ec677862105da 0x1b5435c86d3128e) (w 0x9c30b4053933e 0x7742d684b31b02 0x14c59281d50192 0x26a4024827f135e))))) (q (q (q (q (w 0x29443b1804b1172 0x267c36a892b00b2 0x230c01d801f022e 0x1c1068043116a) (w 0x25c2013c0030026 0x45c10382af0a62 0xc41ef801f0e3e 0x338c67988eb1876)) (q (w 0x834013809719ea 0x19640018013000e 0x19640034027800e 0x12603d80388087) (w 0x185c025cc67154d 0x26a42538de313b2 0x4fc74080a31172 0x1b5452880650072))) (q (q (w 0x83408b848f133e 0x83446180030092 0x7c0218027000e 0x31aa029c0130076) (w 0x38e403881e1091a 0x28c01780c702a6 0x2a5c12f8009006e 0x19401c82810692)) (q (w 0x10c013803d08de 0x267c495871b00a6 0x83401d801f0026 0xc0248003000e) (w 0x46a009c027000e 0x1b9c37782230002 0x8ec1af82790d3e 0x390452189b104fe)))) (q (q (q (w 0x88c0fa811a8003 0x1840e386eb0de6 0xb045fe89ab128a 0x16b46c08302804f) (w 0x7543e486250c12 0x386c21b888f0b0a 0x1e54332801f0002 0x171c16082410eda)) (q (w 0x22144488841024e 0xc4458899041a 0x1c41180031b4a 0x19ea01bc0130086) (w 0x129c1fd81190096 0x1940a68e81111e 0xb04120876d0f2a 0x224442088230006))) (q (q (w 0x10c44c820d110a 0x1c01b8665003e 0xc01b80490026 0x940bf4007800e) (w 0x77c0888b608027 0x12dc1008343048e 0x101441e857d0af6 0x199c00340258a62)) (q (w 0xe63348006806f 0x2bc010868b01ad 0x1a010c09b0292 0x14c40b6403b8cba) (w 0x230c45c88b7007b 0x24c2021c8bf116a 0x118c2b4868d0c12 0x12bc16a847718de))))))) (q (q (q (q (q (q (w 0xdcc5e84049812e 0x105c3a587951c52 0x23f447c88ed0316 0x89402080491266) (w 0xc16082e1012e 0xcac57b89588093 0x1db43ca87ad0b42 0x1da4012404b8a62)) (q (w 0x62c71c808b00b6 0x6c433804b127e 0x237c40880510a62 0x238c42888e111d6) (w 0xc160804911ce 0x1c18e80430026 0x9601d8039006e 0x118c25383210b59))) (q (q (w 0x16b2021ce2b19ca 0x1fc406481d50196 0x28b436c878b1d42 0x230c45b80430e96) (w 0xc45f88b519ea 0x1262c28007063a 0x182425383230b59 0x62c3ca8bd10c32)) (q (w 0x23dc47988ef0bc2 0x574172404b8582 0xd240ea804d1d22 0x4240138801064e) (w 0x62c00087950222 0x166c42e89031222 0x6c00180970582 0x62c3c584528003)))) (q (q (q (w 0x4021874b145a 0x93c09e822b0096 0xccc04b82250082 0xb042c28231063a) (w 0x62c22540018006 0x7542d68ce3094e 0x178431f87f70192 0x239c47188eb11be)) (q (w 0xc02482c10002 0x8401d8039006e 0x60128585000e 0x20bc32e803d1075) (w 0xdc41b80070cd2 0x72012c001105a 0x18fc4d087e503aa 0x20ec33485e1105e))) (q (q (w 0xb0401b88370cba 0xc003831d104e 0x600080251062 0x7618e80511171) (w 0x600381690001 0x1f2003c1ef0421 0x32bc0d940258cba 0x2dd2013c003017a)) (q (w 0x1fc47d781510a66 0xde28988b90682 0x1c8c66d8f4b1c0d 0xf7409685790073) (w 0x9341d681b904ba 0xb04657818d01ea 0x331407b403b8006 0x26fc703403d849a))))) (q (q (q (q (w 0x28ac1a4804199b6 0x441d685ed04b6 0x96a008c2c10352 0x122c34785ed0cfa) (w 0x4404381630bf6 0x11440dc820f0af2 0x154160803d03a2 0x1ec06680cf007a)) (q (w 0xdc160803b0366 0x40400381bb097e 0x74432c80250006 0x4b2008cb530002) (w 0x15e41608e390072 0x3dc15483ad0372 0x5e4209829b080e 0x10b401b825d0bf6))) (q (q (w 0x4400481bb0422 0x144c000800316a6 0x405c8659004a 0x85464281e28023) (w 0x401380bd000e 0x17b424540278006 0x5e420981b31efa 0x78c2fd81210886)) (q (w 0x21c0588b53085a 0x74401380090422 0x133c01285130002 0x197400080b90022) (w 0x1c09781b28023 0x40e88003017a 0x3ec03d803c804b 0x40e88006806f)))) (q (q (q (w 0x39dc56582448073 0xe401dc28d08de 0x196417080110002 0x3b6c0a18b1a8087) (w 0x4400080430093 0x440b480010172 0x3d1402089aa8023 0x15e40dd807b017e)) (q (w 0x19941028cab004a 0x255a020c0010006 0x6ec7d78f450c46 0x20f42988763004e) (w 0x22e444281511186 0x9e00780110002 0x23ac44589470045 0x3d5422f871b0e3e))) (q (q (w 0x8e1608d7b1e8a 0x3c0dd80bd1909 0x223c04087fa801f 0x3d54011871f1202) (w 0x4401382c11af6 0x9e0018001001e 0xe40138041003d 0x3d1406940278022)) (q (w 0x4d4090801f1b0a 0x230c03381b30206 0x2445c888502a2 0x291c0ba81528083) (w 0xbc0f183b90776 0x4c5a9840d007a 0x4d415a80310366 0x4e00480010006)))))) (q (q (q (q (q (w 0x254447583b10fa5 0x6cc03d82a1138a 0x8c0dd81210caa 0x81a011c0410582) (w 0x6cc0dd81031af6 0xa84386807b0fae 0x264438d871f12a2 0x238448086d7111e)) (q (w 0x7c21684630046 0x10400182c10026 0x24108825d0022 0x32a2009c001004e) (w 0x29c3b6824d1bc6 0x13240a680fb00f6 0x1c00080031636 0x1b400f801300ae))) (q (q (w 0x8e45c80111186 0xc58d80370991 0x15c00382c10002 0x12400980230006) (w 0x405c80010026 0x44333801c800f 0x93c01e4013800e 0x400180310042)) (q (w 0x93403d8140803b 0x7401f824f007a 0xc16080010006 0x237a009c013000e) (w 0x12542d288eb0a62 0x5ba00ec74b0eda 0x38e415083ad04ba 0x8a2010c93f13fe)))) (q (q (q (w 0x118c010874b003a 0x3b6c0048669085a 0x378c09981b300f6 0x19c76d809f0caa) (w 0x4c00481330366 0x1c00880010006 0x1fda003c0010172 0x92008ce070882)) (q (w 0xa418e80010382 0x7a414d4013800e 0x4c411a817507ce 0xc00482b5063a) (w 0xa400380010026 0x4e00080b9000e 0xe410682e10075 0x4c7968007063a))) (q (q (w 0xa400080b90002 0x70c0124007800e 0x4e33480070002 0xe42ed802b19a1) (w 0x4c01f80070006 0xac0d9401d8002 0x74127810b1d72 0x40018013007e)) (q (w 0x39c40034013800e 0x4c0b480130072 0x14a427081248027 0x84469f8b2b07fe) (w 0x409a865b0012 0x176a00ec013000e 0x2400e802384ee 0x400380130386))))) (q (q (q (q (w 0x74009800900e2 0x243348022803b 0x740998edb0386 0x2e400080070026) (w 0x1e06880018002 0x38a004c001044d 0x117c68440138002 0x1d47a28cb504ca)) (q (w 0xc009801f1b0a 0x1d200ec0070002 0x3dbc45f40238002 0x1fc44138885116a) (w 0x25c1608a42804b 0x42013c75d055e 0x290c4f08da5012e 0xa64c882c10e36))) (q (q (w 0xa441b88671075 0x3147a28025004e 0xc0118013003e 0x960008227000e) (w 0x1fc445f80dd008d 0x7c00388c300ea 0x221400180010026 0x15e40de40278012)) (q (w 0x3d6c044803c8053 0xcec008833d05d2 0x1efa008c0b90006 0x4343fb8801033e) (w 0x3d544f380108057 0x3d140138de30056 0x7c0e18003004a 0x1c011800101c6)))) (q (q (q (w 0x219a008c025003a 0x226400180e31bae 0x440008075112a 0x2401380071e8a) (w 0x22fc5d788c28013 0xc42008c7f1110a 0x13d452180db005a 0x25d441b88010a32)) (q (w 0xcf471282191e5e 0x1b0c005847d0676 0x25444f08751128e 0x264438d871f1256) (w 0x3d1400880c50582 0xc0098007003e 0x2e0118001044e 0x13240af80b30415))) (q (q (w 0x2b400080b908de 0x8c00580118026 0x26000808d0012 0x336a005c0010119) (w 0x26ba00ece25027e 0x22e466d8cfd0582 0x25c70340259062 0xb52013cec51486)) (q (w 0x33d445a803509aa 0x3894720402b8006 0xb040138c3b06aa 0xc08b80250056) (w 0x17c4184025803e 0x8c009801f004a 0x106400f4025800e 0x22546d282c11b46)))))))) (q (q (q (q (q (w 0x223c07188991116 0x40018025110a 0xca012c0070046 0x3d3c37d871b0696) (w 0x21940aa86d51256 0x11402788c31216 0x9e08b8003027e 0x6c18d808b01c9)) (q (w 0x106c5058f4f13c6 0x2404499885b002a 0x7401388b90dae 0x57c02b8003022e) (w 0x4c00f800108de 0x20ec2988866802b 0x209c6488831106e 0x1be42538ba68037))) (q (q (w 0x281c44a88430bc2 0x54442888f1132 0x57c009801f0036 0xc012846f00ae) (w 0x89c00380230002 0x390447540158002 0x381c19e401b9c4a 0x290c38d809713c2)) (q (w 0xb0400d83551322 0x52c1a786dc8037 0x27dc20d823f0572 0x1f3408b8219010a) (w 0x22ec44288c3117e 0x7600080031092 0x6e08b801b0005 0x1614000801700b9)))) (q (q (q (w 0x12cc20c40178046 0x226444a87c91116 0x9b400b8ce30036 0x38c00f8023003a) (w 0x24000800303aa 0x3db200bc007002a 0x7dc08d401b8bc2 0x6c438186f10246)) (q (w 0x20c03f80e1000a 0x27841518989067a 0x2974130871b12a2 0xafc0038c911076) (w 0x5400481d50f86 0x20dc10c8827103a 0x5c41180011b2a 0x1600082270006))) (q (q (w 0xe1c2d184630051 0xb04010874b0eda 0x140dd8008802b 0x22d410c801a802f) (w 0x6e44288bf1186 0x400c80a90079 0xc004800f0172 0x9643458604801f)) (q (w 0x62423a8c450136 0x23aa00cc1ad03da 0x8400a876d107a 0x3c090825700f6) (w 0x2400080030032 0x6c32a8de3000a 0x1c009801f028a 0x4401180170006))))) (w 0x240df80050046 0x2c0008227000a 0x1a 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h56 h59 h61 h80 h109 h117 h123 h125 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u95 := (R u127 (R u123 Z3259 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576148 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3934,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z906 82),(R u98 Z1731 98),(R (R (R u117 Z2748 117) u119 119) u125 125)⟩,⟨⟨Z305,Z4032,Z305,Z305⟩,(R u18 Z1088 18),(R u34 Z1918 34),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R Z510 u66 66),Z4139,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1274,(R u98 Z2145 98),Z3553⟩,⟨Z679,Z1440,(R u109 Z2356 109),Z3792⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3963,(R u1 Z91 1),(R u1 Z91 1)⟩,Z940,Z1769,(R u61 Z2919 61)⟩,⟨⟨Z332,Z4053,Z332,Z332⟩,(R (R Z1153 u31 31) u55 55),(R (R Z2008 u111 111) u119 119),Z3324⟩,⟨Z543,(R u82 Z1319 82),(R u123 Z2204 123),Z3617⟩,⟨(R (R Z746 u16 16) u47 47),Z1490,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3854⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3983,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z984 18),(R u34 Z1803 34),Z2965⟩,⟨⟨Z351,Z4076,Z351,Z351⟩,(R u56 Z1191 56),Z2044,Z3428⟩,⟨Z563,(R u123 Z1371 123),Z2245,Z3670⟩,⟨(R u80 Z811 80),(R u126 Z1530 126),(R u98 (R u82 Z2583 82) 98),Z3896⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4011,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1037,Z1850,(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨(R u1 Z420 1),Z4105,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1231 u120 120),(R u109 Z2091 109),Z3493⟩,⟨(R Z643 u45 45),Z1411,Z2269,Z3756⟩,⟨(R u80 Z827 80),(R u80 Z1644 80),(R u56 Z2652 56),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3943,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z912 82),(R u98 Z1739 98),Z2753⟩,⟨⟨Z310,Z4037,Z310,Z310⟩,(R u18 Z1095 18),(R u98 Z1943 98),(R u126 Z3222 126)⟩,⟨⟨Z519,Z4148,Z519,Z519⟩,Z1286,(R u98 Z2154 98),Z3574⟩,⟨(R Z692 u16 16),Z1447,(R u126 (R u109 Z2361 109) 126),Z3823⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3967,(R u1 Z101 1),(R u1 Z101 1)⟩,Z950,Z1779,(R u61 Z2931 61)⟩,⟨⟨Z336,Z4058,Z336,Z336⟩,Z1161,(R u56 Z2014 56),Z3333⟩,⟨Z547,(R u82 Z1329 82),(R Z2218 u111 111),Z3632⟩,⟨(R (R Z750 u31 31) u47 47),(R Z1498 u125 125),(R u80 Z2474 80),Z3862⟩⟩,⟨⟨⟨Z173,Z3987,Z173,Z173⟩,(R u82 Z998 82),(R u34 Z1814 34),(R u126 Z2992 126)⟩,⟨⟨(R Z378 u16 16),Z4081,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u56 Z1198 56),(R Z2058 u120 120),Z3445⟩,⟨Z580,Z1394,Z2253,Z3686⟩,⟨(R u80 Z815 80),(R u126 Z1539 126),Z2604,Z3901⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4017,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1057,(R u109 Z1880 109),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨Z429,Z4111,Z429,Z429⟩,Z1235,(R u109 Z2103 109),Z3500⟩,⟨(R u109 Z653 109),Z1423,(R u109 Z2307 109),Z3762⟩,⟨(R u18 (R u1 Z838 1) 18),Z1659,Z2671,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3949,(R u65 Z29 65),(R u65 Z29 65)⟩,Z922,Z1746,(R u56 Z2878 56)⟩,⟨⟨Z317,Z4042,Z317,Z317⟩,(R u82 Z1113 82),Z1959,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨⟨Z525,Z4156,Z525,Z525⟩,(R u18 Z1297 18),(R u98 Z2163 98),Z3579⟩,⟨(R u80 Z700 80),(R u61 Z1457 61),Z2368,Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3972,(R u65 Z116 65),(R u65 Z116 65)⟩,Z962,Z1790,(R u123 Z2942 123)⟩,⟨⟨Z343,Z4065,Z343,Z343⟩,(R (R Z1179 u95 95) u119 119),Z2020,Z3341⟩,⟨Z554,Z1337,Z2229,Z3639⟩,⟨Z761,Z1502,(R Z2513 u53 53),Z3866⟩⟩,⟨⟨⟨Z184,Z3993,Z184,Z184⟩,(R u82 Z1008 82),(R u98 Z1828 98),(R u126 Z3004 126)⟩,⟨⟨(R u80 Z388 80),Z4090,(R u80 Z388 80),(R u80 Z388 80)⟩,Z1210,(R Z2062 u120 120),Z3462⟩,⟨(R u80 Z610 80),Z1399,Z2258,Z3716⟩,⟨(R u80 Z819 80),(R u126 Z1546 126),(R (R Z2620 u55 55) u59 59),Z3905⟩⟩,⟨⟨⟨Z249,Z4021,Z249,Z249⟩,(R u117 Z1064 117),(R u109 Z1893 109),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4117,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1248,(R u34 Z2119 34),Z3521⟩,⟨Z658,Z1428,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3769⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 (R u1 Z1669 1) 34),(R Z2695 u120 120),Z3925⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3958,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z935,Z1764,(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨Z328,Z4048,Z328,Z328⟩,Z1129,(R (R Z1984 u47 47) u55 55),Z3318⟩,⟨Z534,(R u18 Z1305 18),(R (R Z2193 u47 47) u59 59),Z3613⟩,⟨Z722,(R Z1468 u31 31),(R u126 Z2375 126),Z3842⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3978,(R u65 Z126 65),(R u65 Z126 65)⟩,Z970,Z1796,(R u123 Z2953 123)⟩,⟨⟨Z347,Z4070,Z347,Z347⟩,Z1185,(R u56 Z2031 56),Z3395⟩,⟨Z558,(R (R Z1363 u31 31) u59 59),Z2236,Z3649⟩,⟨(R u80 Z807 80),(R Z1525 u62 62),(R u34 (R u18 Z2557 18) 34),Z3872⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3999,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1012 82),(R u98 Z1838 98),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨Z406,Z4098,Z406,Z406⟩,Z1216,Z2068,Z3467⟩,⟨Z620,Z1403,Z2265,Z3724⟩,⟨(R u80 Z823 80),(R (R Z1628 u31 31) u64 64),(R u123 Z2635 123),Z3910⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4026,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1081 18),(R u34 Z1910 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4133,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1262,(R u34 Z2131 34),Z3539⟩,⟨(R u109 Z664 109),Z1436,Z2329,Z3784⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R u65 Z1695 65) 98),(R u117 Z2733 117),Z3929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3937,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z907 82),(R u98 Z1732 98),(R (R (R u117 Z2750 117) u119 119) u125 125)⟩,⟨⟨Z306,Z4034,Z306,Z306⟩,(R u18 Z1089 18),(R u34 Z1922 34),(R (R u61 (R (R Z3149 u45 45) u53 53) 61) u62 62)⟩,⟨⟨Z512,Z4141,Z512,Z512⟩,Z1280,(R u98 Z2148 98),Z3559⟩,⟨Z680,Z1443,(R u109 Z2357 109),Z3800⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3964,(R u1 Z92 1),(R u1 Z92 1)⟩,Z941,Z1770,Z2922⟩,⟨⟨Z333,Z4054,Z333,Z333⟩,(R (R Z1154 u31 31) u55 55),(R (R Z2009 u111 111) u119 119),Z3325⟩,⟨Z544,(R u82 Z1322 82),(R u123 Z2210 123),Z3618⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z1495 u95 95) u125 125),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3858⟩⟩,⟨⟨⟨Z139,Z3984,Z139,Z139⟩,(R u18 Z985 18),(R u34 Z1810 34),Z2968⟩,⟨⟨Z352,Z4077,Z352,Z352⟩,(R u56 Z1192 56),Z2046,Z3434⟩,⟨Z564,Z1381,Z2247,Z3680⟩,⟨(R u80 Z812 80),(R u126 Z1533 126),(R u98 (R u82 Z2586 82) 98),Z3897⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4012,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1048 u53 53),Z1852,(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨(R u1 Z421 1),Z4106,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1232 u120 120),(R u109 Z2096 109),Z3495⟩,⟨Z647,Z1412,Z2270,Z3758⟩,⟨(R u80 Z829 80),(R u80 Z1646 80),(R u56 Z2654 56),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3944,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z914 82),(R u98 Z1740 98),(R (R Z2778 u53 53) u62 62)⟩,⟨⟨Z314,Z4038,Z314,Z314⟩,(R u82 Z1103 82),(R u98 Z1948 98),(R u126 Z3223 126)⟩,⟨⟨Z521,Z4149,Z521,Z521⟩,Z1288,(R u98 Z2157 98),Z3575⟩,⟨(R Z694 u16 16),Z1453,(R u126 (R u109 Z2363 109) 126),Z3826⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3968,(R u1 Z102 1),(R u1 Z102 1)⟩,Z951,Z1781,(R Z2936 u59 59)⟩,⟨⟨Z340,Z4059,Z340,Z340⟩,(R Z1176 u95 95),Z2016,Z3335⟩,⟨Z548,(R u82 Z1331 82),Z2223,Z3633⟩,⟨(R u80 Z751 80),(R (R Z1499 u95 95) u125 125),(R u80 Z2476 80),Z3863⟩⟩,⟨⟨⟨Z174,Z3988,Z174,Z174⟩,(R u82 Z999 82),(R u34 Z1815 34),(R u126 Z2997 126)⟩,⟨⟨(R Z379 u16 16),Z4082,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1199,Z2059,Z3452⟩,⟨(R Z588 u16 16),Z1395,Z2254,Z3688⟩,⟨(R u80 Z816 80),(R u126 Z1541 126),(R (R Z2615 u55 55) u59 59),Z3902⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4018,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u117 Z1058 117),(R u117 Z1881 117),(R u123 Z3068 123)⟩,⟨⟨(R u65 Z437 65),Z4112,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1236,(R u109 Z2109 109),Z3505⟩,⟨(R u109 Z654 109),Z1425,(R u109 Z2309 109),Z3763⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 (R u1 Z1663 1) 34),Z2681,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3950,(R u65 Z30 65),(R u65 Z30 65)⟩,Z924,Z1751,(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨Z318,Z4043,Z318,Z318⟩,(R u82 Z1115 82),(R (R Z1979 u47 47) u55 55),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨⟨Z529,Z4165,Z529,Z529⟩,(R u18 Z1299 18),Z2170,Z3591⟩,⟨(R u80 Z701 80),(R u61 Z1465 61),(R u126 Z2369 126),Z3831⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3973,(R u65 Z117 65),(R u65 Z117 65)⟩,Z965,Z1791,Z2946⟩,⟨⟨Z344,Z4066,Z344,Z344⟩,(R (R Z1180 u95 95) u119 119),(R u56 Z2021 56),Z3351⟩,⟨Z555,Z1341,Z2230,Z3641⟩,⟨(R (R Z776 u95 95) u111 111),Z1503,(R u117 Z2525 117),Z3868⟩⟩,⟨⟨⟨Z187,Z3994,Z187,Z187⟩,(R u82 Z1009 82),(R u98 Z1829 98),(R u126 Z3010 126)⟩,⟨⟨(R u80 Z396 80),Z4091,(R u80 Z396 80),(R u80 Z396 80)⟩,Z1211,(R Z2063 u120 120),Z3463⟩,⟨Z615,Z1400,Z2259,Z3719⟩,⟨(R u80 Z820 80),Z1547,(R u123 Z2622 123),Z3906⟩⟩,⟨⟨⟨Z261,Z4022,Z261,Z261⟩,(R u117 Z1065 117),(R u117 Z1894 117),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u65 Z446 65),Z4118,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1251,(R u34 Z2122 34),Z3524⟩,⟨(R u109 Z659 109),Z1429,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3771⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 (R u65 Z1689 65) 98),(R Z2696 u120 120),Z3926⟩⟩⟩,⟨⟨⟨⟨Z88,Z3959,Z88,Z88⟩,Z936,Z1765,Z2912⟩,⟨⟨Z329,Z4050,Z329,Z329⟩,Z1135,Z1985,Z3319⟩,⟨Z539,(R u18 Z1306 18),(R (R Z2195 u47 47) u59 59),Z3614⟩,⟨Z724,Z1478,Z2435,Z3847⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3979,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z972 18),Z1799,(R u123 Z2954 123)⟩,⟨⟨Z348,Z4071,Z348,Z348⟩,(R u56 Z1186 56),Z2039,Z3397⟩,⟨Z560,(R (R Z1364 u31 31) u59 59),Z2240,Z3661⟩,⟨(R u80 Z808 80),Z1527,(R u34 (R u18 Z2560 18) 34),Z3875⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4000,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1021,(R u98 Z1839 98),(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R u1 Z411 1),Z4099,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1222,Z2080,Z3488⟩,⟨Z621,Z1404,Z2266,Z3726⟩,⟨(R u80 Z824 80),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u123 Z2640 123),Z3911⟩⟩,⟨⟨⟨Z300,Z4027,Z300,Z300⟩,(R u18 Z1082 18),(R u34 Z1911 34),(R u123 Z3099 123)⟩,⟨⟨(R u65 Z452 65),Z4134,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1267,(R u34 Z2132 34),Z3540⟩,⟨Z665,Z1437,Z2342,Z3787⟩,⟨(R u82 Z901 82),(R u34 Z1723 34),(R u117 Z2736 117),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3938,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z909 82),(R u98 Z1735 98),(R (R u117 Z2751 117) u125 125)⟩,⟨⟨Z308,Z4035,Z308,Z308⟩,(R u18 Z1093 18),(R u98 Z1937 98),(R u126 Z3220 126)⟩,⟨⟨Z513,Z4142,Z513,Z513⟩,Z1282,(R u98 Z2151 98),Z3560⟩,⟨Z681,Z1444,(R u126 (R u109 Z2358 109) 126),Z3813⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3965,(R u1 Z99 1),(R u1 Z99 1)⟩,Z948,Z1777,(R u61 Z2929 61)⟩,⟨⟨Z334,Z4056,Z334,Z334⟩,(R (R Z1155 u31 31) u55 55),(R (R Z2010 u111 111) u119 119),Z3327⟩,⟨Z545,(R u82 Z1323 82),Z2211,Z3619⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R Z1496 u95 95) u125 125),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3860⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3985,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z986 18),(R u34 Z1811 34),Z2969⟩,⟨⟨Z356,Z4079,Z356,Z356⟩,Z1196,Z2052,Z3437⟩,⟨Z565,(R u123 Z1383 123),Z2250,Z3683⟩,⟨(R u80 Z813 80),(R u126 Z1535 126),(R u98 (R u82 Z2587 82) 98),Z3899⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4013,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1051,Z1856,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨(R u1 Z423 1),Z4107,(R u1 Z423 1),(R u1 Z423 1)⟩,(R Z1233 u120 120),(R u109 Z2097 109),Z3496⟩,⟨(R u109 Z648 109),Z1413,Z2272,Z3760⟩,⟨(R u18 (R u1 Z833 1) 18),(R u80 Z1649 80),(R u56 Z2664 56),Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3945,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1742 98),(R u126 (R u117 Z2787 117) 126)⟩,⟨⟨Z315,Z4039,Z315,Z315⟩,(R u82 Z1107 82),(R u98 Z1950 98),(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨Z522,Z4150,Z522,Z522⟩,(R u18 Z1290 18),(R u98 Z2160 98),Z3577⟩,⟨(R Z695 u16 16),(R u61 Z1454 61),(R u126 (R u109 Z2365 109) 126),Z3828⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3969,(R u1 Z103 1),(R u1 Z103 1)⟩,Z960,Z1782,(R u123 Z2940 123)⟩,⟨⟨Z341,Z4062,Z341,Z341⟩,(R (R Z1177 u95 95) u119 119),(R u56 Z2017 56),Z3337⟩,⟨Z550,(R u82 Z1332 82),Z2224,Z3635⟩,⟨(R u80 Z752 80),Z1500,(R (R Z2482 u111 111) u128 128),Z3864⟩⟩,⟨⟨⟨Z175,Z3991,Z175,Z175⟩,(R u82 Z1000 82),(R u98 Z1826 98),(R u126 Z2998 126)⟩,⟨⟨(R u80 Z384 80),Z4085,(R u80 Z384 80),(R u80 Z384 80)⟩,(R u56 Z1200 56),(R Z2060 u120 120),Z3458⟩,⟨(R Z590 u16 16),Z1397,Z2255,Z3704⟩,⟨(R u80 Z817 80),(R u126 Z1542 126),(R (R Z2616 u55 55) u59 59),Z3903⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4019,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u117 Z1059 117),(R u117 (R u109 Z1886 109) 117),Z3071⟩,⟨⟨(R u65 Z440 65),Z4115,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1239,Z2114,Z3506⟩,⟨Z656,Z1426,(R u109 Z2311 109),Z3764⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 (R u1 Z1666 1) 34),Z2693,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3952,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,Z1752,(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨Z319,Z4044,Z319,Z319⟩,(R u82 Z1120 82),(R (R Z1982 u47 47) u55 55),(R u126 (R Z3228 u125 125) 126)⟩,⟨Z530,(R u18 Z1302 18),Z2174,Z3596⟩,⟨(R u80 Z709 80),(R u61 Z1466 61),(R u126 Z2371 126),Z3832⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3974,(R u65 Z118 65),(R u65 Z118 65)⟩,Z967,Z1794,Z2948⟩,⟨⟨Z345,Z4067,Z345,Z345⟩,(R (R Z1181 u95 95) u119 119),(R u56 Z2025 56),Z3357⟩,⟨Z556,Z1344,Z2233,Z3642⟩,⟨(R u80 Z804 80),Z1512,Z2538,Z3869⟩⟩,⟨⟨⟨Z194,Z3995,Z194,Z194⟩,(R u82 Z1010 82),(R u98 Z1836 98),Z3015⟩,⟨⟨(R u80 Z399 80),Z4092,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1213,Z2064,Z3464⟩,⟨Z618,Z1401,Z2261,Z3721⟩,⟨(R u80 Z821 80),Z1606,(R u123 Z2629 123),Z3907⟩⟩,⟨⟨⟨Z262,Z4023,Z262,Z262⟩,(R u117 Z1069 117),(R u117 (R u109 Z1898 109) 117),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨(R u65 Z447 65),Z4121,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1259,(R u34 Z2125 34),Z3536⟩,⟨(R u109 Z660 109),Z1432,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3773⟩,⟨(R u18 Z890 18),(R u98 (R u65 Z1692 65) 98),(R Z2699 u120 120),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3961,(R u1 Z89 1),(R u1 Z89 1)⟩,Z937,Z1766,(R u61 Z2917 61)⟩,⟨⟨Z330,Z4051,Z330,Z330⟩,Z1141,(R (R Z2005 u111 111) u119 119),Z3321⟩,⟨Z541,(R u18 Z1308 18),(R (R Z2196 u47 47) u59 59),Z3615⟩,⟨Z735,Z1479,Z2446,Z3848⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3981,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z973 18),(R u34 Z1800 34),Z2958⟩,⟨⟨Z349,Z4072,Z349,Z349⟩,(R u56 Z1189 56),Z2041,Z3399⟩,⟨Z561,(R (R Z1366 u31 31) u59 59),Z2241,Z3665⟩,⟨(R u80 Z809 80),Z1528,(R u34 (R u18 Z2561 18) 34),Z3881⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4005,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1023,(R u98 Z1840 98),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨(R u1 Z415 1),Z4100,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1225,(R Z2085 u45 45),Z3489⟩,⟨Z630,Z1406,Z2267,Z3729⟩,⟨(R u80 Z825 80),(R (R (R Z1630 u16 16) u31 31) u64 64),(R Z2643 u119 119),Z3912⟩⟩,⟨⟨⟨Z302,Z4028,Z302,Z302⟩,(R u18 Z1083 18),(R u34 Z1916 34),(R u123 Z3101 123)⟩,⟨⟨(R Z507 u66 66),Z4135,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1268,(R u34 Z2134 34),Z3542⟩,⟨Z671,Z1438,Z2344,Z3789⟩,⟨(R u82 Z902 82),(R u34 (R Z1729 u2 2) 34),(R u117 Z2745 117),Z3932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3940,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z910 82),(R u98 Z1736 98),(R (R (R u117 Z2752 117) u119 119) u125 125)⟩,⟨⟨Z309,Z4036,Z309,Z309⟩,(R u18 Z1094 18),(R u98 Z1942 98),(R u126 Z3221 126)⟩,⟨⟨Z518,Z4147,Z518,Z518⟩,Z1285,(R u98 Z2152 98),Z3572⟩,⟨Z691,Z1445,(R u109 Z2359 109),Z3817⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3966,(R u1 Z100 1),(R u1 Z100 1)⟩,Z949,Z1778,(R u61 Z2930 61)⟩,⟨⟨Z335,Z4057,Z335,Z335⟩,Z1158,Z2011,Z3328⟩,⟨Z546,(R u82 Z1325 82),(R u123 Z2212 123),Z3620⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R Z1497 u95 95) u125 125),(R (R Z2461 u16 16) u64 64),Z3861⟩⟩,⟨⟨⟨Z172,Z3986,Z172,Z172⟩,(R u82 Z997 82),(R u34 Z1813 34),(R Z2990 u62 62)⟩,⟨⟨(R Z377 u16 16),Z4080,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u56 Z1197 56),Z2055,Z3439⟩,⟨Z574,(R Z1388 u95 95),Z2252,Z3684⟩,⟨(R u80 Z814 80),(R u126 Z1536 126),Z2594,Z3900⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4014,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u117 Z1053 117),(R (R Z1877 u45 45) u53 53),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨(R u1 Z426 1),Z4108,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1234 u120 120),(R u109 Z2102 109),Z3498⟩,⟨(R u109 Z651 109),Z1421,Z2274,Z3761⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1654 u95 95) u128 128),(R u56 Z2665 56),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3946,(R u65 Z28 65),(R u65 Z28 65)⟩,Z917,(R u98 (R Z1745 u66 66) 98),(R u126 (R u117 Z2788 117) 126)⟩,⟨⟨Z316,Z4041,Z316,Z316⟩,(R u82 Z1109 82),Z1958,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨⟨Z524,Z4155,Z524,Z524⟩,(R u18 Z1293 18),(R u98 Z2161 98),Z3578⟩,⟨(R u80 Z698 80),(R u61 Z1456 61),(R u126 Z2367 126),Z3829⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3970,(R u65 Z115 65),(R u65 Z115 65)⟩,Z961,Z1789,(R u123 Z2941 123)⟩,⟨⟨Z342,Z4063,Z342,Z342⟩,(R Z1178 u119 119),(R u56 Z2019 56),Z3339⟩,⟨Z551,(R u82 Z1334 82),Z2228,Z3637⟩,⟨(R u80 Z755 80),Z1501,Z2488,Z3865⟩⟩,⟨⟨⟨Z176,Z3992,Z176,Z176⟩,(R u82 Z1007 82),(R u98 Z1827 98),(R u126 Z3003 126)⟩,⟨⟨(R u80 Z387 80),Z4086,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u56 Z1202 56),(R Z2061 u120 120),Z3460⟩,⟨(R u80 Z597 80),Z1398,Z2257,Z3706⟩,⟨(R u80 Z818 80),(R u126 Z1545 126),(R (R Z2619 u55 55) u59 59),Z3904⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4020,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1063,(R u117 (R u109 Z1892 109) 117),Z3091⟩,⟨⟨(R u65 Z441 65),Z4116,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1247,Z2117,Z3517⟩,⟨(R u109 Z657 109),Z1427,(R u109 Z2320 109),Z3765⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 (R u1 Z1668 1) 34),(R Z2694 u120 120),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3955,(R u65 Z32 65),(R u65 Z32 65)⟩,Z934,Z1763,(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨Z320,Z4047,Z320,Z320⟩,(R u82 Z1121 82),(R (R Z1983 u47 47) u55 55),Z3317⟩,⟨Z531,(R u18 Z1303 18),(R (R Z2191 u47 47) u59 59),Z3602⟩,⟨Z716,(R u61 Z1467 61),(R u126 Z2374 126),Z3833⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3975,(R u65 Z125 65),(R u65 Z125 65)⟩,Z969,Z1795,(R u123 Z2952 123)⟩,⟨⟨Z346,Z4068,Z346,Z346⟩,Z1182,(R u56 Z2028 56),Z3359⟩,⟨Z557,Z1355,Z2235,Z3644⟩,⟨(R u80 Z805 80),Z1514,(R u34 (R u18 Z2551 18) 34),Z3870⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3996,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1011 82),(R u98 Z1837 98),(R u127 (R u123 Z3045 123) 127)⟩,⟨⟨Z402,Z4097,Z402,Z402⟩,Z1214,Z2067,Z3465⟩,⟨Z619,Z1402,Z2262,Z3722⟩,⟨(R u80 Z822 80),Z1617,(R u123 Z2634 123),Z3909⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4025,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1070,(R u34 Z1906 34),(R Z3095 u59 59)⟩,⟨⟨(R u65 Z449 65),Z4122,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1260,(R u34 Z2128 34),Z3538⟩,⟨(R u109 Z663 109),Z1433,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3774⟩,⟨(R u18 Z894 18),(R u98 (R u65 Z1694 65) 98),(R u117 Z2732 117),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3962,(R u1 Z90 1),(R u1 Z90 1)⟩,Z938,Z1768,(R u61 Z2918 61)⟩,⟨⟨Z331,Z4052,Z331,Z331⟩,(R (R Z1151 u31 31) u55 55),(R Z2006 u111 111),Z3323⟩,⟨Z542,(R u82 Z1316 82),(R u123 Z2199 123),Z3616⟩,⟨(R (R Z745 u16 16) u31 31),Z1481,(R (R Z2456 u47 47) u64 64),Z3849⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3982,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z981 18),(R u34 Z1801 34),(R Z2963 u125 125)⟩,⟨⟨Z350,Z4073,Z350,Z350⟩,Z1190,Z2042,Z3403⟩,⟨Z562,(R (R Z1367 u31 31) u59 59),Z2242,Z3668⟩,⟨(R u80 Z810 80),Z1529,(R u98 (R u82 Z2577 82) 98),Z3895⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4006,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1025,(R u98 Z1841 98),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨(R u1 Z417 1),Z4103,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1230 u120 120),(R Z2089 u45 45),Z3491⟩,⟨Z632,Z1407,Z2268,Z3745⟩,⟨(R u80 Z826 80),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2647,Z3915⟩⟩,⟨⟨⟨Z303,Z4031,Z303,Z303⟩,(R u18 Z1087 18),(R u34 Z1917 34),(R Z3123 u128 128)⟩,⟨⟨(R Z509 u66 66),Z4138,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1273,(R u34 Z2135 34),Z3543⟩,⟨Z677,Z1439,(R (R Z2354 u45 45) u62 62),Z3791⟩,⟨(R u82 Z903 82),(R u98 Z1730 98),(R (R (R u117 Z2747 117) u119 119) u125 125),Z3933⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
