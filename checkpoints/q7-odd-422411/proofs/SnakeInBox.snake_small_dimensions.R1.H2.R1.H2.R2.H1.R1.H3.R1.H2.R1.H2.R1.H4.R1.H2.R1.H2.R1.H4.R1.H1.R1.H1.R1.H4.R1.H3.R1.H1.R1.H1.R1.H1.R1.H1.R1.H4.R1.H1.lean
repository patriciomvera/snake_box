import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (lf 12081004712) (lf 8560262142083443769480) (lf 1859683)) (node (node (lf 1171471) (lf 138548666662936) (lf 1171471) (lf 1171471)) (lf 63225610018867) (lf 114912858316945) (lf 16175169768)) (node (node (lf 954862087250813074) (lf 126458467762266) (lf 954862087250813074) (lf 954862087250813074)) (lf 106115288719541) (lf 1540279456911376406) (lf 16980599003)) (node (lf 981886983818403986) (lf 139100906021045) (lf 9224371956382669815962) (lf 3260709))) (node (node (node (lf 9597689991) (lf 3391859) (lf 9597689991) (lf 9597689991)) (lf 3825541159) (lf 7315529805) (lf 127558852821158)) (node (node (lf 44533509398537) (lf 113261912113206) (lf 44533509398537) (lf 44533509398537)) (lf 1089971177462849682) (lf 8855378520966094717072) (lf 134706483716275)) (node (node (lf 118209782161559) (lf 138553901154406) (lf 118209782161559) (lf 118209782161559)) (lf 7084382990303170461848) (lf 53332287348809) (lf 139104664527037)) (node (lf 6936696433977169445004) (lf 1441187618913452080) (lf 139103322218715) (lf 3522871))) (node (node (node (lf 110512261243017) (lf 3391869) (lf 110512261243017) (lf 110512261243017)) (lf 102815948431499) (lf 44535523106831) (lf 136905372803241)) (node (node (lf 3422724115) (lf 1523770) (lf 3422724115) (lf 3422724115)) (lf 16443187381) (lf 133604958691475) (lf 13724936101522781667380)) (node (lf 119307280490633) (lf 138001394393259) (lf 136903762043033) (lf 3293443)) (node (lf 2214797329) (lf 1630279) (lf 9298167940976811344028) (lf 3522881))) (node (node (node (lf 13624254603) (lf 1179664) (lf 13624254603) (lf 13624254603)) (lf 12684992653) (lf 999913480378728590) (lf 131957301805228)) (node (node (lf 14161436819) (lf 119860592590926) (lf 14161436819) (lf 14161436819)) (lf 101167352135830) (lf 6241820693) (lf 1135043461982617780)) (node (lf 3959644179) (lf 68723570860085) (lf 1558296054712647754) (lf 3522841)) (node (lf 106113677893777) (lf 1646665) (lf 1585320401054597152) (lf 3359063)))) (node (node (node (node (lf 1204363) (lf 3359079) (lf 1204363) (lf 1204363)) (lf 1324114368224616454) (lf 1486230763086635018) (lf 1892455)) (node (node (lf 5301723147) (lf 113260167282716) (lf 5301723147) (lf 5301723147)) (lf 11289920813158069854226) (lf 132506252353743) (lf 132506990739664)) (node (node (lf 3691192343) (lf 136354072559706) (lf 3691192343) (lf 3691192343)) (lf 106115288719513) (lf 122610110881991) (lf 16846119099)) (node (lf 51129237069845) (lf 106115557138589) (lf 68725987057755) (lf 3309863))) (node (node (node (lf 11208351879) (lf 3309941) (lf 11208351879) (lf 11208351879)) (lf 7046897705) (lf 14027432139) (lf 127008761233574)) (node (node (lf 88520417992841) (lf 126456051843126) (lf 88520417992841) (lf 88520417992841)) (lf 3825639475) (lf 63228026200147) (lf 1126034063570518226)) (node (node (lf 963853893275631750) (lf 2064508) (lf 963853893275631750) (lf 963853893275631750)) (lf 9150449853405433495704) (lf 48934106505241) (lf 1139548161054703804)) (node (lf 8117414155484147122316) (lf 106115557171361) (lf 139103053766861) (lf 3326265))) (node (node (node (lf 1138699) (lf 3539325) (lf 1138699) (lf 1138699)) (lf 3288703019) (lf 5302214671) (lf 1117020816129196200)) (node (node (lf 3422773267) (lf 138550948364346) (lf 3422773267) (lf 3422773267)) (lf 9002857885867424759956) (lf 133605361344659) (lf 136905641320629)) (node (lf 6789122479188201341064) (lf 138001260044443) (lf 136904298930377) (lf 3514795)) (node (lf 6509830161) (lf 12027736546106405347334) (lf 15101321431) (lf 3227973))) (node (node (node (lf 11476885643) (lf 100065759117336) (lf 11476885643) (lf 11476885643)) (lf 11409866894) (lf 53331750412365) (lf 843855)) (node (node (lf 10182981059645284720658) (lf 131955220676686) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 35737953558581) (lf 16443416787) (lf 1693419988130267192)) (node (lf 6107389979) (lf 35738221977629) (lf 122610379350227) (lf 3440925)) (node (lf 123705863905425) (lf 5436416009) (lf 123710025212065) (lf 3539287)))) (node (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (lf 127005875314855) (lf 119860593524939) (lf 6913024071)) (node (node (lf 9731956871) (lf 126454307012636) (lf 9731956871) (lf 9731956871)) (lf 133602945179827) (lf 123709085556881) (lf 1666395641519816786)) (node (node (lf 5838659603) (lf 131956428636256) (lf 5838659603) (lf 5838659603)) (lf 136901614297241) (lf 118211661586583) (lf 1711436585663037532)) (node (lf 85837127663781805736280084) (lf 139101174472861) (lf 68725987057749) (lf 3162419))) (node (node (node (lf 13356032135) (lf 3408249) (lf 13356032135) (lf 13356032135)) (lf 12416524425) (lf 15906513101) (lf 13282160193960348811304)) (node (node (lf 7674566190327676371080) (lf 136351656640566) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852204085) (lf 63228026183699) (lf 1126033512673722546)) (node (node (lf 1253401) (lf 136355683172466) (lf 1253401) (lf 1253401)) (lf 1414163272303001642) (lf 123709622509781) (lf 2056415)) (node (lf 157232310468622) (lf 12953551008) (lf 123709890928797) (lf 3506491))) (node (node (node (lf 2885804043) (lf 100065222246416) (lf 2885804043) (lf 2885804043)) (lf 4094042157) (lf 114912858300559) (lf 68727060930605)) (node (node (lf 10403094675) (lf 123158187999296) (lf 10403094675) (lf 10403094675)) (lf 1396146674501730326) (lf 1089990970819895442) (lf 139104933028053)) (node (lf 7969822190145161576584) (lf 1126003273486385306) (lf 9150593986187843240136) (lf 3260681)) (node (lf 53328528777233) (lf 127008023109831) (lf 14967038159) (lf 3162439))) (node (node (node (lf 15944059559947) (lf 117657945423896) (lf 15944059559947) (lf 15944059559947)) (lf 11409866894) (lf 62127843434513) (lf 7584194641)) (node (node (lf 117108257235091) (lf 119861129461846) (lf 117108257235091) (lf 117108257235091)) (lf 66524279136281) (lf 14564368533) (lf 136905641238713)) (node (lf 120407060603027) (lf 68723839311901) (lf 138003542139083) (lf 3408159)) (node (lf 1008894837687255184) (lf 15638012103) (lf 123709890961617) (lf 3490139)))) (node (node (node (node (lf 4764852231) (lf 3162479) (lf 4764852231) (lf 4764852231)) (lf 127005875298439) (lf 5436448843) (lf 128108608643239)) (node (node (lf 13892706439) (lf 136349911810076) (lf 13892706439) (lf 13892706439)) (lf 133603213631667) (lf 132505178546321) (lf 138005152948451)) (node (node (lf 100615582834835) (lf 1884262) (lf 100615582834835) (lf 100615582834835)) (lf 106115288604825) (lf 999917878962077846) (lf 139105067245805)) (node (lf 121506572230805) (lf 9298023808194401697964) (lf 68725987057693) (lf 3359031))) (node (node (node (lf 110511187370119) (lf 3539321) (lf 110511187370119) (lf 110511187370119)) (lf 1400875) (lf 15906480269) (lf 136904835915977)) (node (node (lf 936836693155217544) (lf 117660227125306) (lf 936836693155217544) (lf 936836693155217544)) (lf 12148170901) (lf 133605092925651) (lf 66528306159669)) (node (lf 84628054252200188107194376) (lf 103916399648939) (lf 136904298930391) (lf 3195139)) (node (lf 2214830105) (lf 1679561) (lf 139103053717661) (lf 3375425))) (node (node (node (lf 5033517067) (lf 117657408552976) (lf 5033517067) (lf 5033517067)) (lf 7315234829) (lf 113813078204559) (lf 132507057627309)) (node (node (lf 12013723795) (lf 133053792796736) (lf 12013723795) (lf 12013723795)) (lf 101717107859607) (lf 6241820755) (lf 1135043461982863572)) (node (lf 1946378251) (lf 35738222026797) (lf 1794139) (lf 3277077)) (node (lf 53330676293649) (lf 963883583378350214) (lf 1585320401323098192) (lf 3457359))) (node (node (node (lf 95118293082253) (lf 1245208) (lf 95118293082253) (lf 95118293082253)) (lf 62126769446953) (lf 62128917192721) (lf 7583965233)) (node (node (lf 99516339658901) (lf 131955757547606) (lf 99516339658901) (lf 99516339658901)) (lf 66524816023593) (lf 9003002018649834406036) (lf 136905574121656)) (node (lf 120409073868947) (lf 106115557187757) (lf 8191345281055680184474) (lf 3522847)) (node (lf 160532187676712) (lf 14027399305) (lf 1013431976714764448) (lf 3375457))))) (node (node (node (node (node (lf 141838208024582) (lf 3539297) (lf 141838208024582) (lf 141838208024582)) (lf 1368103) (lf 1663051) (lf 23757373539)) (node (node (lf 1140973579) (lf 100066027552796) (lf 1140973579) (lf 1140973579)) (lf 63225878454323) (lf 123709085573321) (lf 132506990739664)) (node (node (lf 954862087519248530) (lf 1785946) (lf 954862087519248530) (lf 954862087519248530)) (lf 101717107974297) (lf 1540278906820018198) (lf 16980598971)) (node (lf 981886983818403978) (lf 103916399599773) (lf 1810525) (lf 3309861))) (node (node (node (lf 10134560903) (lf 3424627) (lf 10134560903) (lf 10134560903)) (lf 3825606697) (lf 5436448781) (lf 1044962122311188646)) (node (node (lf 82209907356971112272592904) (lf 117659958689846) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 1089973376486105234) (lf 8855446076609772716176) (lf 138005018599603)) (node (node (lf 118209782145171) (lf 1966192) (lf 118209782145171) (lf 118209782145171)) (lf 9150449853405433594024) (lf 66526963769431) (lf 139104664395965)) (node (lf 8117288054694580748428) (lf 1441187618913452064) (lf 123709890977949) (lf 3178809))) (node (node (node (lf 756688309946753158) (lf 3416479) (lf 756688309946753158) (lf 756688309946753158)) (lf 12550758539) (lf 5436465167) (lf 132506789159081)) (node (node (lf 5570207763) (lf 131953878499386) (lf 5570207763) (lf 5570207763)) (lf 12685058197) (lf 133605361377491) (lf 13724936103172250435636)) (node (lf 119309428007061) (lf 138001394393243) (lf 136904298930389) (lf 3326211)) (node (lf 4362346521) (lf 47834058006599) (lf 9298167940976811278492) (lf 3547567))) (node (node (node (lf 10403045515) (lf 136349106503696) (lf 10403045515) (lf 10403045515)) (lf 15906349229) (lf 999913480378695822) (lf 138554371571884)) (node (node (lf 7748434236364146507923) (lf 123159127523406) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 101167352037526) (lf 7852433429) (lf 2039929)) (node (lf 6107127827) (lf 33539064438813) (lf 1558296054712647706) (lf 3244315)) (node (lf 123705863938193) (lf 5436416071) (lf 12986944727638820388896) (lf 3408215)))) (node (node (node (node (lf 9799024774) (lf 3211625) (lf 9799024774) (lf 9799024774)) (lf 12282306727) (lf 120410416455883) (lf 7047274595)) (node (node (lf 9961593089371192508422) (lf 117658213859356) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 11289920815357093109778) (lf 123709085573265) (lf 1990771)) (node (node (lf 5838675991) (lf 138553095848026) (lf 5838675991) (lf 5838675991)) (lf 136902151184567) (lf 122610110881943) (lf 1135045111048782010)) (node (lf 51131384569883) (lf 139101174472885) (lf 53332555816989) (lf 3162411))) (node (node (node (lf 13355835527) (lf 3342709) (lf 13355835527) (lf 13355835527)) (lf 12416524455) (lf 14832738507) (lf 1908841)) (node (node (lf 114909770817679) (lf 1490998) (lf 114909770817679) (lf 114909770817679)) (lf 7852171315) (lf 63228026216531) (lf 1126034063570518194)) (node (node (lf 963870386017198226) (lf 133057014022256) (lf 963870386017198226) (lf 963870386017198226)) (lf 9150449853405299277976) (lf 66526426882073) (lf 1139548161054572732)) (node (lf 8117414157133615890572) (lf 106115490054304) (lf 121510733389981) (lf 3359035))) (node (node (node (lf 1006739467) (lf 3383707) (lf 1006739467) (lf 1006739467)) (lf 4094009387) (lf 5302181903) (lf 1117024664621220008)) (node (node (lf 5570256915) (lf 113262583201856) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 1089990970954121427) (lf 139104664576213)) (node (lf 7969714099905612644488) (lf 846779546229620890) (lf 123709622395033) (lf 3547567)) (node (lf 6510092321) (lf 118211393167559) (lf 15101321423) (lf 3260741))) (node (node (node (lf 13624369291) (lf 102264782405656) (lf 13624369291) (lf 13624369291)) (lf 1392806) (lf 53331750412361) (lf 201218144911438)) (node (node (lf 10182981059645553156114) (lf 133054732320846) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 35737953558569) (lf 14295916693) (lf 1693419988130136120)) (node (lf 50031738707979) (lf 68723839311925) (lf 122610379350171) (lf 3490077)) (node (lf 123708011454617) (lf 7047028745) (lf 123710025179345) (lf 3359067)))) (node (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (lf 12282290311) (lf 113263389532298) (lf 6913024039)) (node (node (lf 113809185431687) (lf 1277980) (lf 113809185431687) (lf 113809185431687)) (lf 102816485367955) (lf 132505178579089) (lf 1666395641519816754)) (node (node (lf 3691175943) (lf 133055940280416) (lf 3691175943) (lf 3691175943)) (lf 106115288703129) (lf 999917878962176198) (lf 1711436585663037500)) (node (lf 85837127663781805736280076) (lf 139100905971869) (lf 53332555767837) (lf 3277107))) (node (node (node (lf 9740205152083120300038) (lf 3424633) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 15637881001) (lf 14027432077) (lf 136905372803303)) (node (node (lf 936828446616682632) (lf 138550679928886) (lf 936828446616682632) (lf 936828446616682632)) (lf 4094074901) (lf 12470512451469814947858) (lf 2007157)) (node (node (lf 48932092846101) (lf 138554706460786) (lf 48932092846101) (lf 48932092846101)) (lf 1414163272303001626) (lf 136903762043093) (lf 2048222)) (node (lf 157232310435854) (lf 12953518240) (lf 139103322218701) (lf 3522875))) (node (node (node (lf 5033287691) (lf 102264245534736) (lf 5033287691) (lf 5033287691)) (lf 3288702989) (lf 122609573945543) (lf 1639371844329504812)) (node (node (lf 12013707411) (lf 126456722931776) (lf 12013707411) (lf 12013707411)) (lf 1396146124410372118) (lf 1089990970954113170) (lf 139104933028021)) (node (lf 7969822190145161560200) (lf 1126002723126591642) (lf 8265118743802991411352) (lf 3244303)) (node (lf 53330676293661) (lf 118211393151111) (lf 1008928926708973774) (lf 3342663))) (node (node (node (lf 24740957921293) (lf 119856968712216) (lf 24740957921293) (lf 24740957921293)) (lf 35737416605713) (lf 62128917192781) (lf 7584194609)) (node (node (lf 99516339626131) (lf 123159664394326) (lf 99516339626131) (lf 99516339626131)) (lf 35737953542169) (lf 16443482325) (lf 136905641107641)) (node (lf 102814874558603) (lf 68723570745373) (lf 122610245066907) (lf 3440927)) (node (lf 1008911880453062808) (lf 13490512009) (lf 123709890896033) (lf 3539291)))) (node (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (lf 1035927981128999046) (lf 6241755211) (lf 128108608413863)) (node (node (lf 927820697673220230) (lf 138548935098396) (lf 927820697673220230) (lf 927820697673220230)) (lf 133602945163411) (lf 132506252353681) (lf 138005152948435)) (node (node (lf 118207768879251) (lf 131956831289446) (lf 118207768879251) (lf 118207768879251)) (lf 136902151184553) (lf 999917328870719638) (lf 139105067180253)) (node (lf 121508719763613) (lf 9298010295745849426076) (lf 105181121517887267174711324) (lf 3408183))) (node (node (node (lf 92919001391241) (lf 3187075) (lf 92919001391241) (lf 92919001391241)) (lf 163830185680906) (lf 1695823) (lf 136904835915945)) (node (node (lf 1204243) (lf 119859250413626) (lf 1204243) (lf 1204243)) (lf 16443154611) (lf 118211795902611) (lf 68727597867093)) (node (lf 101715631349911) (lf 103916399648923) (lf 123709622509721) (lf 3219847)) (node (lf 2214830097) (lf 1745097) (lf 139103053652125) (lf 3408193))) (node (node (node (lf 9597722763) (lf 119856431841296) (lf 9597722763) (lf 9597722763)) (lf 12684992683) (lf 122609439662223) (lf 139104127393965)) (node (node (lf 14161207443) (lf 136352327729216) (lf 14161207443) (lf 14161207443)) (lf 100617327796375) (lf 7852433491) (lf 1135043461982863540)) (node (lf 3959660571) (lf 35738222026781) (lf 51133398278219) (lf 3326229)) (node (lf 88521223381137) (lf 1035941177416278150) (lf 12986944727638820388896) (lf 3244369))) (node (node (node (lf 112710479126669) (lf 131951596797976) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446929) (lf 101553901283135817486237712) (lf 62129722695729)) (node (node (lf 117108525703317) (lf 136353804124246) (lf 117108525703317) (lf 117108525703317)) (lf 66524816023577) (lf 1761367) (lf 136905573990584)) (node (lf 120409073868939) (lf 106115557187741) (lf 9224371956933029675162) (lf 3178789)) (node (lf 1417385) (lf 15638143177) (lf 1013431976714698912) (lf 3408225))))) (node (node (node (node (node (lf 1138823) (lf 3162467) (lf 1138823) (lf 1138823)) (lf 56628540153895) (lf 50033081294923) (lf 1884387)) (node (node (lf 1140973575) (lf 102265050841116) (lf 1140973575) (lf 1140973575)) (lf 63225878470707) (lf 132505178595529) (lf 16175169744)) (node (node (lf 1237015) (lf 131956025983066) (lf 1237015) (lf 1237015)) (lf 136901614297269) (lf 122610110882003) (lf 16846315739)) (node (lf 981886983751221386) (lf 139100906021037) (lf 53332555817045) (lf 3326245))) (node (node (node (lf 11208302727) (lf 3506547) (lf 11208302727) (lf 11208302727)) (lf 3288670217) (lf 6241755149) (lf 1044962122311188646)) (node (node (lf 82209907429036952849072140) (lf 119858981978166) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1089973376620322962) (lf 1728595) (lf 138005018468531)) (node (node (lf 118209782145159) (lf 1982578) (lf 118209782145159) (lf 118209782145159)) (lf 9150449853405433594008) (lf 53332287348761) (lf 139104127525053)) (node (lf 8117414157133615939732) (lf 1441187618913386528) (lf 139103053766869) (lf 3211577))) (node (node (node (lf 900812294115631238) (lf 3441021) (lf 900812294115631238) (lf 900812294115631238)) (lf 102266125508746) (lf 5302214727) (lf 136904835670185)) (node (node (lf 1812127763) (lf 133053390143546) (lf 1812127763) (lf 1812127763)) (lf 16443220149) (lf 120410953375891) (lf 139104933028083)) (node (lf 101715631349897) (lf 102816351084699) (lf 123709622493337) (lf 3350935)) (node (lf 6509830169) (lf 56630687948871) (lf 9298154428528259072156) (lf 3178821))) (node (node (node (lf 11476787339) (lf 138548129792016) (lf 11476787339) (lf 11476787339)) (lf 15906218125) (lf 999912930287337614) (lf 925799)) (node (node (lf 1220629) (lf 126457662455886) (lf 1220629) (lf 1220629)) (lf 100617260679318) (lf 14564368595) (lf 66528305946681)) (node (lf 3959644171) (lf 68723570860077) (lf 1558296054712582170) (lf 3375389)) (node (lf 123708011454621) (lf 5973352521) (lf 123710025212121) (lf 3424599)))) (node (node (node (node (lf 1105927) (lf 3309929) (lf 1105927) (lf 1105927)) (lf 11342766215) (lf 113813212455051) (lf 7047274567)) (node (node (lf 9731956875) (lf 119857237147676) (lf 9731956875) (lf 9731956875)) (lf 102816619602099) (lf 132505178595473) (lf 64329148424243)) (node (node (lf 47832447000599) (lf 126458870415456) (lf 47832447000599) (lf 47832447000599)) (lf 101717107875993) (lf 119311441649815) (lf 2072701)) (node (lf 85835946946058649289785356) (lf 106115557073053) (lf 68725718605901) (lf 3326251))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (lf 11342766217) (lf 15906480331) (lf 66527500755017)) (node (node (lf 114909770817673) (lf 131953610063926) (lf 114909770817673) (lf 114909770817673)) (lf 4094107701) (lf 50033618214931) (lf 1126034063570387122)) (node (node (lf 963870386017198214) (lf 136355548954736) (lf 963870386017198214) (lf 963870386017198214)) (lf 1531963) (lf 66526963769417) (lf 1139548160517701820)) (node (lf 1288047087359016974) (lf 12953551032) (lf 139103053766813) (lf 3391803))) (node (node (node (lf 2885787659) (lf 83572547584016) (lf 2885787659) (lf 2885787659)) (lf 3020251149) (lf 12322785372643846045710) (lf 1941613)) (node (node (lf 5570453523) (lf 117660629778496) (lf 5570453523) (lf 5570453523)) (lf 1396146674501828646) (lf 981902380739747986) (lf 139104664576181)) (node (lf 7969822190145161576596) (lf 1126003273486450858) (lf 136904298930329) (lf 3383707)) (node (lf 35736342732825) (lf 127007486189767) (lf 14967070935) (lf 3293509))) (node (node (node (lf 13624500363) (lf 105563317338136) (lf 13624500363) (lf 13624500363)) (lf 1392782) (lf 62128917192783) (lf 1974385)) (node (node (lf 86321931657363) (lf 136353267253326) (lf 86321931657363) (lf 86321931657363)) (lf 35737953558553) (lf 14832836821) (lf 1693419987324829752)) (node (lf 85232590957988797898440714) (lf 35738221912093) (lf 121510733439179) (lf 3522845)) (node (lf 123708011454609) (lf 14027399367) (lf 123710025179297) (lf 3391835)))) (node (node (node (node (lf 1543626759) (lf 3309933) (lf 1543626759) (lf 1543626759)) (lf 15503646887) (lf 119860459298954) (lf 13208337187768711561254)) (node (node (lf 13892722831) (lf 131951865233436) (lf 13892722831) (lf 13892722831)) (lf 133603213615283) (lf 132506252353737) (lf 1666395641519685682)) (node (node (lf 5838659591) (lf 136354475212896) (lf 5838659591) (lf 5838659591)) (lf 136902151184565) (lf 999917878962176150) (lf 1711436585662906428)) (node (lf 85837127663781805736230924) (lf 139100905906333) (lf 68725987057741) (lf 3309875))) (node (node (node (lf 9740205152083657170950) (lf 3449251) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 15637749897) (lf 15906611405) (lf 132506789404873)) (node (node (lf 936836693155233932) (lf 105565599039546) (lf 936836693155233932) (lf 936836693155233932)) (lf 12416622771) (lf 12470512453668838203410) (lf 68727597867123)) (node (node (lf 84628054252200188107210772) (lf 138555109113976) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 1414163272302936090) (lf 119311441764505) (lf 3162371)) (node (lf 157231907782670) (lf 630857) (lf 123709890863261) (lf 3277117))) (node (node (node (lf 2885902347) (lf 105562780467216) (lf 2885902347) (lf 2885902347)) (lf 7315267629) (lf 114912858267791) (lf 139104396091597)) (node (node (lf 14161191059) (lf 1572928) (lf 14161191059) (lf 14161191059)) (lf 101717107957927) (lf 1744981) (lf 136905641074869)) (node (lf 1269787) (lf 1548349) (lf 9150562459341049888920) (lf 3522833)) (node (lf 35736342700049) (lf 127007486173319) (lf 1843297) (lf 3162443))) (node (node (node (lf 42333143965709) (lf 123155503644696) (lf 42333143965709) (lf 42333143965709)) (lf 62126769446957) (lf 53331750395921) (lf 7584161873)) (node (node (lf 117108525670547) (lf 126458199326806) (lf 117108525670547) (lf 117108525670547)) (lf 66524816023605) (lf 14832803989) (lf 136904835801273)) (node (lf 120407060603019) (lf 95509714816837451367415836) (lf 138003407790235) (lf 3473695)) (node (lf 1008911880453062800) (lf 14564335817) (lf 123709622460577) (lf 3244381)))) (node (node (node (node (lf 4764917767) (lf 3482023) (lf 4764917767) (lf 4764917767)) (lf 1384489) (lf 7315497035) (lf 127008828350631)) (node (node (lf 44533509398543) (lf 102266795671606) (lf 44533509398543) (lf 44533509398543)) (lf 133603213598867) (lf 8855446076609906966728) (lf 138005152948403)) (node (node (lf 100615582834823) (lf 133056342933606) (lf 100615582834823) (lf 100615582834823)) (lf 136902151184537) (lf 1777753) (lf 139105067180221)) (node (lf 121508719730837) (lf 1581121) (lf 123709890978005) (lf 3424567))) (node (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (lf 12550774955) (lf 5436465227) (lf 128108608430249)) (node (node (lf 1543675923) (lf 123157785346106) (lf 1543675923) (lf 1543675923)) (lf 12685090997) (lf 133605361361107) (lf 68727597867061)) (node (lf 119307817394327) (lf 138001394393267) (lf 136903762043081) (lf 3227907)) (node (lf 4362346525) (lf 1745101) (lf 9298167940976811344076) (lf 3440961))) (node (node (node (lf 10403029131) (lf 123154966773776) (lf 10403029131) (lf 10403029131)) (lf 11611234445) (lf 999913480378728646) (lf 138554573168844)) (node (node (lf 12013756563) (lf 138551351017536) (lf 12013756563) (lf 12013756563)) (lf 828762948696850582) (lf 7852466261) (lf 1117027414004367540)) (node (lf 6107144219) (lf 68723839311931) (lf 51133398278171) (lf 3375385)) (node (lf 106113677893785) (lf 1035945575462789254) (lf 1585320401323098144) (lf 3277139))) (node (node (node (lf 918828891648401546) (lf 133051108442136) (lf 918828891648401546) (lf 918828891648401546)) (lf 11216124826914660876304) (lf 123709085573325) (lf 132507057856721)) (node (node (lf 117110136316053) (lf 138552827412566) (lf 117110136316053) (lf 117110136316053)) (lf 66524279021593) (lf 1540279456911474758) (lf 136904768684216)) (node (lf 837755303000948874) (lf 139101174472891) (lf 9224371956933029609626) (lf 3195173)) (node (lf 1482921) (lf 14564270217) (lf 1013431976446263456) (lf 3440993))))) (node (node (node (node (node (lf 1204359) (lf 3342691) (lf 1204359) (lf 1204359)) (lf 56628540137479) (lf 50033081278475) (lf 1982691)) (node (node (lf 5301739535) (lf 105563585773596) (lf 5301739535) (lf 5301739535)) (lf 63225610002451) (lf 114912858284177) (lf 16175136976)) (node (node (lf 1677910035) (lf 133055537627226) (lf 1677910035) (lf 1677910035)) (lf 106115288719529) (lf 119311441748119) (lf 16846315707)) (node (lf 1286173) (lf 139100906021021) (lf 53332555817037) (lf 3162407))) (node (node (node (lf 10134610055) (lf 3539315) (lf 10134610055) (lf 10134610055)) (lf 7046832169) (lf 7315496973) (lf 127558852591782)) (node (node (lf 114908697059469) (lf 123157516910646) (lf 114908697059469) (lf 114908697059469)) (lf 1482805) (lf 50033618231379) (lf 133605898215603)) (node (node (lf 819738705199775878) (lf 2031736) (lf 819738705199775878) (lf 819738705199775878)) (lf 9150418326558640242840) (lf 66526426882121) (lf 1139548161054703836)) (node (lf 8117414157133615939724) (lf 1441187618644951072) (lf 121510733455517) (lf 3309881))) (node (node (node (lf 900812294652502150) (lf 3506557) (lf 900812294652502150) (lf 900812294652502150)) (lf 1417261) (lf 43435743043599) (lf 1080992019110232232)) (node (node (lf 5570224147) (lf 136351925076026) (lf 5570224147) (lf 5570224147)) (lf 16443154581) (lf 133605092909203) (lf 136905641320661)) (node (lf 119309428072601) (lf 138001260109995) (lf 136903762026649) (lf 3449251)) (node (lf 4362346513) (lf 47834057990151) (lf 15101321435) (lf 3195205))) (node (node (node (lf 13624270987) (lf 85772107743256) (lf 13624270987) (lf 13624270987)) (lf 11476983951) (lf 1712209) (lf 925775)) (node (node (lf 46731190542357) (lf 1687630) (lf 46731190542357) (lf 46731190542357)) (lf 1515577) (lf 14832804051) (lf 1693419988130267224)) (node (lf 6107127819) (lf 68723570860061) (lf 1558295504352788506) (lf 3391773)) (node (lf 106113677861009) (lf 7047094345) (lf 123710025212113) (lf 3490135)))) (node (node (node (node (lf 1006706695) (lf 3342697) (lf 1006706695) (lf 1006706695)) (lf 15503532199) (lf 120410416439435) (lf 57731273252903)) (node (node (lf 113809185431691) (lf 123155772080156) (lf 113809185431691) (lf 113809185431691)) (lf 100617462112403) (lf 132506252353741) (lf 63228563054643)) (node (node (lf 3691175955) (lf 1835104) (lf 3691175955) (lf 3691175955)) (lf 136901614297257) (lf 122609976631447) (lf 68727329235005)) (node (lf 85837127537679366701088780) (lf 139101174472877) (lf 68725718605853) (lf 3211569))) (node (node (node (lf 13355901063) (lf 3375481) (lf 13355901063) (lf 13355901063)) (lf 15637749927) (lf 14832771277) (lf 66527500754985)) (node (node (lf 720655664502898824) (lf 133053121708086) (lf 720655664502898824) (lf 720655664502898824)) (lf 3825639445) (lf 63227757748243) (lf 1099011914909499570)) (node (node (lf 963870385950048390) (lf 138554572243056) (lf 963870385950048390) (lf 963870385950048390)) (lf 33539064487963) (lf 66526963769369) (lf 1139544861982818492)) (node (lf 157232310468630) (lf 106115490054304) (lf 139103322218709) (lf 3440955))) (node (node (node (lf 1812062219) (lf 85771570872336) (lf 1812062219) (lf 1812062219)) (lf 7315234859) (lf 114912858300615) (lf 68727060930637)) (node (node (lf 10134659219) (lf 119859653066816) (lf 10134659219) (lf 10134659219)) (lf 1396146674501828630) (lf 1089988771796639890) (lf 134706483601589)) (node (lf 7969822186296669536392) (lf 1126003273486450842) (lf 136903761928345) (lf 3211529)) (node (lf 35736342732817) (lf 127008023060679) (lf 14967070927) (lf 3342661))) (node (node (node (lf 7453250302387237781643) (lf 113259898847256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360014) (lf 53331750412305) (lf 7584194665)) (node (node (lf 99516071190675) (lf 138552290541646) (lf 99516071190675) (lf 99516071190675)) (lf 66524816023607) (lf 16443449557) (lf 136905641238745)) (node (lf 102814874558611) (lf 68723839311917) (lf 121510733439131) (lf 3359007)) (node (lf 864779649611399312) (lf 14564270279) (lf 123710025113761) (lf 3440987)))) (node (node (node (node (lf 2617368583) (lf 3342701) (lf 2617368583) (lf 2617368583)) (lf 15503515783) (lf 1679437) (lf 128108608643271)) (node (node (lf 13892706443) (lf 133051376877596) (lf 13892706443) (lf 13892706443)) (lf 102816619585683) (lf 123709085524113) (lf 1666395090623021106)) (node (node (lf 5838921751) (lf 138553498501216) (lf 5838921751) (lf 5838921751)) (lf 136901614280857) (lf 972895731106496662) (lf 1711436585126035516)) (node (lf 121506840682651) (lf 7084401006900703232156) (lf 53332555702301) (lf 3326259))) (node (node (node (lf 84122371432583) (lf 3506553) (lf 84122371432583) (lf 84122371432583)) (lf 1044936279962468488) (lf 14832738445) (lf 132506789404841)) (node (node (lf 936836693155233928) (lf 113262180548666) (lf 936836693155233928) (lf 936836693155233928)) (lf 12685058227) (lf 120410953392339) (lf 66528306159701)) (node (lf 84628054252200188107210760) (lf 1414162721943142426) (lf 123709622509769) (lf 3187075)) (node (lf 1318945) (lf 178126521466952) (lf 139103322218653) (lf 3350935))) (node (node (node (lf 5033385995) (lf 113259361976336) (lf 5033385995) (lf 5033385995)) (lf 7315365933) (lf 122609573945487) (lf 139104396091565)) (node (node (lf 10403111059) (lf 131954281152576) (lf 10403111059) (lf 10403111059)) (lf 101717107957911) (lf 5973385299) (lf 139104664330421)) (node (lf 1946378259) (lf 35738222026805) (lf 9150593986187708924056) (lf 3178773)) (node (lf 53330676293657) (lf 127008023044231) (lf 53332555800657) (lf 3342667))) (node (node (node (lf 86321394720907) (lf 126454038577176) (lf 86321394720907) (lf 86321394720907)) (lf 35737416572945) (lf 53331750363153) (lf 7584161841)) (node (node (lf 117110136283283) (lf 1753174) (lf 117110136283283) (lf 117110136283283)) (lf 35737953443865) (lf 16443416725) (lf 136905574121688)) (node (lf 120409073885339) (lf 106115557187765) (lf 9224371956933029675210) (lf 3490079)) (node (lf 1008911880453030032) (lf 15638077641) (lf 1013431976714764496) (lf 3318163)))) (node (node (node (node (lf 4765048839) (lf 3359091) (lf 4765048839) (lf 4765048839)) (lf 3288670247) (lf 6241787981) (lf 127558852821190)) (node (node (lf 44533509398541) (lf 105565330604086) (lf 44533509398541) (lf 44533509398541)) (lf 837769598330101906) (lf 8265082710607389065360) (lf 134706483716307)) (node (node (lf 118207768879239) (lf 136354877866086) (lf 118207768879239) (lf 118207768879239)) (lf 136901614182553) (lf 53332287348821) (lf 139104664527069)) (node (lf 121508719730829) (lf 35738222010417) (lf 123709890977997) (lf 3506487))) (node (node (node (lf 110512261177481) (lf 3375485) (lf 110512261177481) (lf 110512261177481)) (lf 11611234443) (lf 5436465223) (lf 136905372803273)) (node (node (lf 1812111379) (lf 126456320278586) (lf 1812111379) (lf 1812111379)) (lf 12416622741) (lf 120410819158163) (lf 13724918087124272185396)) (node (lf 119307280507017) (lf 103916399583387) (lf 119311441666201) (lf 3285391)) (node (lf 6509830173) (lf 14228750536) (lf 8265136760400524181660) (lf 3506497))) (node (node (node (lf 11476770955) (lf 126453501706256) (lf 11476770955) (lf 11476770955)) (lf 15906218155) (lf 936862535504150670) (lf 138554573168812)) (node (node (lf 14161240211) (lf 117661569302606) (lf 14161240211) (lf 14161240211)) (lf 101167352135846) (lf 5973385237) (lf 1135041812513849524)) (node (lf 50031738724379) (lf 33539064504349) (lf 51133398212635) (lf 3490073)) (node (lf 123705863938201) (lf 1035945575865442438) (lf 1585320401323032608) (lf 3342675))) (node (node (node (lf 918828892453707914) (lf 136349643374616) (lf 918828892453707914) (lf 918828892453707914)) (lf 1466419) (lf 132505178595533) (lf 132506990739664)) (node (node (lf 117110136348821) (lf 123159932829786) (lf 117110136348821) (lf 117110136348821)) (lf 94300641436780481642561560) (lf 1540279456911474710) (lf 16980599027)) (node (lf 981870491076804746) (lf 103916399665309) (lf 9224362949183415074970) (lf 3227941)) (node (lf 1482925) (lf 15638012041) (lf 1013430876934635680) (lf 3490145))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2396332866711c9 0x118249bc3f5077d 0x202249cc46507da 0x212c3b748099096) (w 0x6bc49ec7b91277 0x2444297887a927f 0x5a40d74941925a 0x242446381cb1287)) (q (w 0x2542408460928b 0x1f063a587c0928f 0x1ddc1d387490f7d 0x252e0aa834e9293) (w 0x1ef44a6c8351065 0x25460b488bc929f 0x1ff229fc53f077d 0x20ce4198953906a))) (q (q (w 0x17824aac6eb0bc2 0x24ec3fc49578396 0x20ba4adc1b312b3 0x212c3d5495d9096) (w 0x25764ae87988f57 0x192a4afc2e705c1 0x8bc325496187ee 0x2596013846292c7)) (q (w 0x24da4b3c0670015 0x25ae23189698852 0xefa4b6c3b90829 0xefa243c481090e) (w 0x1d2c3bc496f881a 0x25c608b89428ef3 0xf0423149738396 0xe8c1ad888c92eb)))) (q (q (q (w 0x25e60b481b092ef 0x25ac232497b8396 0x72c0e3885c92d7 0x25fe14e800a92fb) (w 0x260647883d11201 0x1dec3c8c83b0f21 0xb324c1c1f90512 0x186c324498585de)) (q (w 0xb04370498787e2 0x1af41b087129313 0x1a1c21886809317 0xfb41fa8518931b) (w 0xf6c23f83be931f 0xd544a5499187da 0x71408481b29297 0x265615a829e9327))) (q (q (w 0x265e12d825f0e51 0xcc44ccc7ab0f71 0x266e0e5835d0746 0x267639f878103f1) (w 0x13944b4499f8eb2 0x15ec2fc85fb1343 0x18824d1c5c70afa 0x1e2c11d49a5842a)) (q (w 0x150437e478b8e6e 0x26a636286ac934f 0x26ae1d2893d0365 0x1f2e39f87cb076d) (w 0x2a4d6c3130401 0xd4414b89af8486 0x210c3fd49b1869e 0x12242fe49b39082))))) (q (q (q (q (w 0xe1c381834e936b 0x26e63a6883e936f 0x1efc3ffc8010ffd 0x1f624dec5df1377) (w 0x12542fe47d9903a 0x26fe1c58200903b 0x1dba3a3c7470f39 0x25642ef476f9372)) (q (w 0x210442187ba8f3b 0x5bc0b9800a9383 0x1fae42587ea9387 0x210c3d649c58ff2) (w 0x20fa4e3c7710f5b 0x267c07449c98fd6 0x7e43c5877a933f 0xedc3a287ce8f17))) (q (q (w 0x120c1df49cb8f0a 0x17f42d985af139b 0xf4422e49cf8bf2 0x27362cf89cc93a3) (w 0x17ea4e9c4c50015 0x15141df85b308fa 0x27562e589cf0a96 0x275e2d985af077d)) (q (w 0x26b24ecc38f0761 0x102c2be49db8632 0x14fa4eec7010b52 0x854135453f8a6a) (w 0x1cdc3ea840893bf 0x144a3eac3b70f8a 0x240c049e18986 0x11f41df41818306)))) (q (q (q (w 0x17ec2a585450307 0x212c3cc49e38bf2 0x27964ae82d08f33 0x1ee24f3c94f0dd5) (w 0x27ae16889e98f32 0x1e7a4f6c27f0665 0x1ddc16889ef8e92 0x27ce41a87e493e3)) (q (w 0x27de28089f58ee6 0x20bc3f0c84b0fc1 0x27ee3a3877293f3 0x27f63bb89ef05a5) (w 0xefa4ffc21505c9 0x148c4584a018b52 0x1fe2501c8a71146 0x210c4204a058fc2))) (q (q (w 0x1d263a487769083 0x24523bbc22f0401 0x281e45388d105de 0x7e43d2883d0ef9) (w 0x282618882e08f4b 0x1e4a505c37913b5 0x1cfe3c0828b0e7e 0x1e123c0c7c5076d)) (q (w 0x1f3c3a2c1f90e8a 0x9c23c2c3b7055e 0x18c1384793812e 0xd3406e82d50016) (w 0x1bea506c23d06a2 0xde41d64a0f8d8a 0x1bf436487769423 0xddc10047778df6)))))) (q (q (q (q (q (w 0x1cec3be81f89427 0x1df63d282fe8e77 0xd323d2c37d069d 0xa8250ac34f00d2) (w 0x285e1a8834b0e0e 0x145250cc9bb0749 0x10ac2094a1b898a 0x287e3d6879a943b)) (q (w 0x1aaa510c40f0015 0xa5c0054a238d8a 0x289e3808732944b 0x275a514c5cb0e65) (w 0x210c3f64a2b892a 0x158a517c7e3145b 0x1b1437b4a318956 0x28d610582009467))) (q (q (w 0x28de10786370c4d 0x261a51cc9d90401 0x6740814987845e 0x6ca0cec2c309ea) (w 0x33c0ce4a3b93ee 0x167c0c0806e833b 0x854313406f8856 0x28fe10a8270947b)) (q (w 0x118c23083dd00da 0xd6c44d4a41812e 0xd6c4624a4386ba 0x12ac46c4a45912e) (w 0x291e3848707119e 0x292644983711251 0x1a14525c25f04d5 0x25240d94a4d8912)))) (q (q (q (w 0x13d40cc8102949f 0x19a447a4a5181a2 0xae40814a5391be 0x223c0ae88fe94ab) (w 0x25c121826c94af 0x296e4c8868694b3 0x14d452ec4bb0a29 0x1a041fb864894bf)) (q (w 0x19944914a618d0a 0x2996105826e94c7 0x299e45f815b1121 0x29a61fa83fb0d0d) (w 0x11941fa84290945 0x163c47f4a6b88c6 0x1002536c88f122e 0x128a537c4850c6a))) (q (q (w 0x118a538c3bb077a 0x7f41924a7387aa 0x7fc19343258652 0x374150432983f6) (w 0x208a53ac34d06a2 0x20d63d78823906a 0x2ba53bc4290829 0x207a53cc05f00ca)) (q (w 0x10c4331484b9096 0x29f6343868114f7 0x19243434a7f8466 0x198c1dc84311503) (w 0x7fc1914a8394c2 0x28742c04a8583f6 0x27041d14a1d8af6 0x2a2625b83be950f))))) (q (q (q (q (w 0x2084545c8430f35 0x1c544dc881e951b 0x178e41985e29373 0xd3a547c2bd0735) (w 0x20c2548c2b5057a 0x1ee41d14a939082 0xe8c4cc8332952b 0x2a6641d8734952f)) (q (w 0x2a6e0fc80030ef6 0x1baa35bc6b70dd5 0x210c4104a9d8a5e 0x2a7e54682ce9043) (w 0x1d363a6881f0d25 0x11240fc4f10205 0xbbc46a4aa187fa 0x1cd40014aa3924e))) (q (q (w 0xfb41ee47358e6e 0x2a9601784628e6f 0x1bb2553c6b50d29 0x1182554c2d112ba) (w 0x21fa39bc4650e6e 0xeb2555c2ed05de 0x7ec0fe8aad8736 0x2ac624283be955f)) (q (w 0x1eca559c0d70015 0xbc454e474b8e96 0x178e29785e30f67 0x1a0434283f7093d) (w 0x2ad617783a6953b 0x9c255bc8330dd9 0xd543954ab98472 0x287c1664abb8d66)))) (q (q (q (w 0x28062d28a00957b 0x2a55fc4ef0db9 0x96c1364ac187a6 0x1c9c16286dc9587) (w 0xa141994ac58e5a 0x2b2627484ce958f 0x19fa565c3070759 0x13cc3964acd8c6a)) (q (w 0x2b4635a88ee959f 0x17e42fe859d1399 0x2b4e24485f6939b 0x2b56343862b0dd9) (w 0x8da56bc37d0e55 0xb8211bc3f307e2 0xbc446d4ad984fe 0x14541f783da95b7))) (q (q (w 0xf442324add8a36 0x2b862cf83be95bf 0xefa4f2c9e50dd1 0x263c28a8ae389da) (w 0xf2c22e4ae5885e 0x26864d0851895cf 0xefa574c4ef077d 0x146a575c5310a6e)) (q (w 0x15241df4aed87a6 0x2a2e54587ec95df 0xcaa578c64d0d09 0x139c1df4af383f6) (w 0x1bf416086de95eb 0x16745704af78dee 0x2bee29586ea95f3 0x1cac57ec2630cc1))))))) (q (q (q (q (q (q (w 0x26e434a4aff8e4e 0x1bec11986469373 0x120c0c14b018dee 0x2c0e244845c8307) (w 0x2c161d982bd0761 0xedc0018a990f89 0xa7c15b83ae8f8b 0xb143704a99932a)) (q (w 0x1712584c723160f 0xefa585c37d06f6 0xa641724b0d892a 0x17f421785f8961f) (w 0xee41de85551623 0x2c4e14c83528aab 0x17e24e5c9cb03f1 0x1c9a58ac5fb07ea))) (q (q (w 0x8dc1ee4b1789de 0xfe01f83be846f 0x177258cc3ef07b1 0xef42e14a199432) (w 0x11e42f045c18b82 0x2c6e03584648b87 0x1aa258ec4c30a29 0x16843954b1f89e6)) (q (w 0x1bdc11986fa9643 0x1cfe39f81f89647 0x138c21382591395 0x1c5438b82f505f2) (w 0x20fc1d181910326 0x17723b2c7b90eca 0x2c9e0d78b2592b2 0x2ca62c0842b0af5)))) (q (q (q (w 0x1ac2595c10b035d 0xb82596c7070532 0x210c3b84b2f851e 0xccc4e381b09663) (w 0x17ea599c35d038e 0xb3a59ac1ed0922 0x12ac14285631516 0x101420387c49517)) (q (w 0xdc40ae8764966f 0xfb43134765837a 0x271c19a4b3987ee 0x2cf60ad8b2b1677) (w 0x104a59fc2630e4d 0x2d062bd857700d6 0x2d0e16789fb0365 0xe8a5a2c3710745))) (q (q (w 0x78c25049e793ce 0xef41dd85f70bf2 0x2d2621a8662968f 0x1a1a581c5cb1605) (w 0x28142f04b4b8c66 0x7741d74b4d8a02 0x1fb659887ec969f 0x2cc60b485651286)) (q (w 0x2d4625684a70f89 0x2d4e2a58545077d 0x2b525aac62b0d0d 0x150c5774b5785f6) (w 0x2c362478b0c95df 0x83c005823f0401 0x19641df4b59842e 0x17825adca690d02))))) (q (q (q (q (w 0x2d7e0d88b5d92b2 0x6ba5b0c08708de 0x14944fb4b6382b6 0x1cca5b2cb2b0216) (w 0x6ec4334b678e0e 0x1bfc3934b69909a 0x2d4010804696d7 0xf4428d4b6d8172)) (q (w 0x16242b24b6f8ba2 0x158c4e285dc96e3 0x1d0c3db87d696e7 0x1aaa5bac0030812) (w 0x27bc3f34b778532 0x2de64fd82ce93df 0x1f963f289530bb9 0x254e27f89f50365))) (q (q (w 0x6ba5bdcb5d035d 0x2df608b89f793ee 0x2dfe10886370c41 0x2d3a5c0c46b0bc1) (w 0x1f3c1db4b8386f6 0x2d3e1c88b4e8f9f 0x177a4e0c9c10e2d 0x11845c2c7f908ce)) (q (w 0x2e2633e86f6970f 0x2e2e08681d71699 0x2d123f3c8010fcd 0x1e825c6c8030f82) (w 0xbc28a47a18f86 0xac22e4b8f8a26 0xd9c1994b9188c2 0x2e562448b909727)))) (q (q (q (w 0xb4a5cbc1eb075d 0xf6c2894b998f42 0x2e441ee4b9b971e 0x25640d84b9d88ba) (w 0x14742ee4b9f8bbe 0x2e8e29c85f69743 0x6ba5d2c9c50bbd 0x2e242fb4ba7822e)) (q (w 0x1f343fb88289753 0xb825d5c3b70d82 0x8ac37e4bad81b6 0x18825d7c63b0c42) (w 0x1f241db4bb18422 0x188401883d88f93 0xf543144bb38c3e 0x187c4b18628976b))) (q (q (w 0x2ede31986f692c7 0x191a5dcc6c516d5 0x1acc38a4bbb845e 0x1b2414886ac977b) (w 0x2f060b48564977f 0x1b9a3e6c7cd076d 0x14e45cd4bc39066 0x2f1e2a386fa978b)) (q (w 0x16023f8c8010fe1 0x45c1674bc982f6 0x2f3607d84f89797 0x17725e7c5a516d5) (w 0x16bc5b54b8d971a 0xd541d64bd18d96 0x17ec27685fc97a7 0x2f5e1bd834e97ab)))))) (q (q (q (q (q (w 0x2b4a5ecc62b0d01 0x119c2f04ad38b96 0x2f761e8851297b7 0x6c25efc6330cfd) (w 0xb416f4be1810e 0xc2c37d4be385c2 0x29560698a5497cb 0x27424eec5cf13b9)) (q (w 0x13cc58449d18ba2 0x2e8e2e48ba29613 0x29ba52fc11b14bd 0x17445764a6f879a) (w 0x2c863808b2095db 0x273a5cac5cb1729 0x16c45a349cf8b96 0x1be2da806e968f))) (q (q (w 0xa5c5c5251715 0x1d0c00147418e82 0x1ce639c80028e87 0x7e2001c73d0005) (w 0x1dfc0fc473d8ef6 0x7e63c181f88ef7 0x19aa1dbc7c7076d 0x210c3b3466b9032)) (q (w 0x1d7e400875e8ecf 0x1d523b5c8010ed5 0x1f0c3b047558f86 0x1db63e1876c8ec3) (w 0x1f423bfc83b1009 0x20ec3c347839076 0x19ae41d866a8f0f 0xeda39cc83d0e71)))) (q (q (q (w 0x20b400143b7907a 0x1dee416877a8007 0x1d423e1c82d0f91 0x1fdc3a047519036) (w 0x1f1e3fb87cc8e83 0x1e323adc7b70eb5 0x1edc3cb478d8f6e 0x1ea63db87a88f2f)) (q (w 0x1ba3a1c7b70e85 0x14520406f886e 0x1f260dc8b3c8f6f 0x2d923e6c1c916c1) (w 0x7ec54047d1838a 0x200634287f78cc6 0x2652402c15f1725 0xd6c1d1481985ae))) (q (q (w 0x20b621a86849037 0x20ee316862f1395 0x1e5241ec06902fd 0x27e427f47958e82) (w 0x102c5ce48438dd6 0x1dcc4a686ec9483 0x2cf60ae8ba69503 0x2c7a5b0c6550d09)) (q (w 0x13a43584b1f89ce 0x19c20a4b658d56 0x2f9e231845d1727 0x1d0a5f4c05f0345) (w 0x2fae0d981150222 0x2eda5f6c36f0e89 0xe341d84bef8d8e 0x1dbe3b7871697e3))))) (q (q (q (q (w 0x13325f9c0db0999 0x78c2fd4bf581c2 0x2fe62da849117ef 0x2fee1d3894f0dd9) (w 0x9fc5fec4a50d59 0x30060ae8b2a97ff 0x2f4a4afc27f12bd 0x4940054c0385ce)) (q (w 0x2fba603c123180b 0x27242b14c098a86 0x158c51784fe9817 0x3036255852b0216) (w 0x802421c10d1085 0x158a607c3150636 0x2bc438b4c118fda 0x57c605871495e3))) (q (q (w 0xf742314c0b86ce 0x304e20a8067000a 0xe1c3954c15973a 0x306608684fe982f) (w 0x210a60dc0290015 0x7044a9484385e2 0x80260ec52b0216 0x2aec3754c1f860e)) (q (w 0x1f843e0882f0746 0x1f1c40a4c218fd2 0x308e12b88158ca6 0x202e39d880b0c61) (w 0x25d2612c6110d21 0x1140a749758102 0x30a62e38b40984f 0x30ae3b9894d16ad)))) (q (q (q (w 0x802605c58f1815 0x193c4e54c2d8712 0xde41d8464f8ca2 0x2bfe3688afe8ca3) (w 0x2eca617c6d10e4d 0x129428a4c318c66 0x5742c785629867 0x30de13f834e986b)) (q (w 0x30e631582030c41 0xefa114c2290c61 0x2c5a61dc5b90b76 0xe8a58bcac509da) (w 0x36c2684c3d83ae 0x194a61fc5190a26 0x18d430f48139026 0x19fa621c3cf1883))) (q (q (w 0x1a02622c3f107da 0x1b02623c68507ee 0x1aa2624c6ed0562 0x312e37f86cb0972) (w 0x1aaa624cc490dcd 0x18d43434c4d8d9a 0x31462168412989f 0x8a637382290dd5)) (q (w 0x166a629c0db0015 0x17722cdc7c30fea 0x315638a87f59366 0x315e1d189bb0bb9) (w 0x18823c4c7890411 0xd4262cc62907e2 0x2243e24c5b86fa 0x317e15b82a098bb)))))))) (q (q (q (q (q (q (q (w 0x6ba630c35306a2 0x8ac1004c638f3a 0x319e0b9835098cb 0x31a608f811b0015) (w 0x31ae2be80df099d 0x27b2636cb0d0bf5 0x1c142bd86ad02aa 0x31c61e284fc98df)) (q (w 0x54a3b2c58f0ec9 0x6761d78151033a 0x172463685310bf1 0xeec1f68c3e98e7) (w 0xeec1e78c3e98eb 0x31e6209857c98ef 0x2d04267800901be 0x31f615e8c6498f7))) (q (q (w 0x40a63fc29905bd 0x32060a88153019e 0xefa641c3850401 0x1be2642c5ab0b4e) (w 0xe8c38a82e70d66 0x200c3fd87c11082 0x18cc5a584670bbe 0x322618583ac990f)) (q (w 0xb9417182b50545 0x323628e86fa9917 0x3172647c63f077d 0x14cc1df4c5d88d2) (w 0x18e430f4c918a7a 0x187c1f78bb29927 0x153c2a383be992b 0x326618e83b2992f)))) (q (q (q (w 0x18cc5db84f315ed 0x13b421789369937 0xeec31f8af6926f 0x31ae6358576993b) (w 0x1bf264fc2bd0401 0xd741d14ca1863a 0x32960b8857a9947 0x1be2653c35d0749)) (q (w 0x1caa654c6d3060a 0x32b63698cab8702 0x32be0e2810b1699 0x32c61dd83f715ed) (w 0x1bea659c29705c9 0xb1436f4cb5860a 0x32e61ca872c996f 0x1bf265dc30f0401))) (q (q (w 0x1b4c1004cbd861e 0x33061ca8200997f 0x31c2661c35d1431 0x1b2465a4c718956) (w 0x2a1e5438714996b 0x321a662c50705c1 0x98c3954cc786ba 0x332e08481ae9993)) (q (w 0x1bea666c42f077d 0xa641a74ccf8622 0x1b2414a86ac99a3 0x335603c80ae99a7) (w 0x2ee439483870b7d 0x1ca266bc6ff0d8a 0x2fd43554cd98cae 0xf4430f4bf58d52))))) (q (q (q (q (w 0x11741f78b9c99b7 0x337e49b872699bb 0xf22670c40b18d5 0x1d0c5ba87d3076a) (w 0x158c00e8057018a 0x15e27f84fd0ac2 0x1e3a671c6070c51 0x146213ec27d0e76)) (q (w 0x2c0239dc3d312ca 0xefa3c7c3bb0da2 0x23c005496589d2 0x339e36883be99cb) (w 0xefa60cc5251831 0xef46704aff95fe 0x280461783be99d3 0x3641a74c2f8e02))) (q (q (w 0x11ce23987d499d7 0x33b60d8815917d5 0x33be15d82c5069d 0xf22678cc850af9) (w 0x7627f84fd003a 0x30fa02bc4ab00ad 0x1182679c3bb0796 0x19dc1d34cf580ca)) (q (w 0x2b6434946778dda 0x33de0918b6e95b3 0x177267cc6b50e29 0xe3c4df48339066) (w 0x33f61dd85be99f7 0x33fe13a82790e89 0xb3a680c1550361 0x45c0d94d038d1a)))) (q (q (q (w 0xaa615489829a0b 0x341e3e388290d7d 0x1452684c42b15c5 0x1aa2685c4c70246) (w 0x10b433f4d0d8d8e 0x11fc31989d11a1f 0x2ac623f8ab09a23 0x1214689c63f0d0d)) (q (w 0x12145734d15877e 0x27445c9846295cf 0x940224b9387a2 0x1c5c3268682804b) (w 0x34661fd85509a2f 0x1fda68dc3cb17cd 0xadc14f47f7885a 0x347e13183b09a3b))) (q (q (w 0x1fdc3424d218d0a 0x348e14e83528fef 0x15a692c42b15e9 0x17743fc87e10fd6) (w 0x349e3e3882880af 0x336a694c5230bc1 0x11642bc4d2b8c66 0x2ed2696c5cf0a36)) (q (w 0x13246524d2f8432 0x13942684ca58e0a 0x146406d8bdc9a63 0x2dba699c3d10ba2) (w 0x258a69ac0df01ae 0x178269bc61f07f6 0x19545624bc39786 0x195c1004d39877a)))))) (q (q (q (q (q (w 0x18ec18f86fc9a77 0x324e1e68c929a7b 0x2bf269fc431077d 0x2bf639587270862) (w 0x13fa6a0c3bd0cc1 0x12ac27e4d438956 0x351e1f78be69a8b 0x1ad44f34d498772)) (q (w 0x35364bf834e9a97 0x353e08584ab12a5 0x1cca6a8c10b0365 0x1b4c37d4d538e06) (w 0x1c9c49b86f69aab 0x27164e285da9aaf 0x17f42fd854913ad 0x356e0848b429ab3))) (q (q (w 0x19fa6aec6cd0e55 0x303a6afc3bf086a 0x18cc30f4d618cae 0x11f623e8aee9ac7) (w 0x1bf26b2c70515ed 0x16845694d678636 0x1c9c377867e9ad3 0x13cc65b4d6b8caa)) (q (w 0x1b7a6b6c6fb075e 0x35c637c8d6f89de 0x158a6b9c59918a9 0xb46294d7582be) (w 0x35de1e9851898a7 0x267a661c5891985 0x4cc26f82af0186 0x6442b1822304a6)))) (q (q (q (w 0x1fac1d183a50326 0x200c3fc87c10eda 0x137c3c2413386b6 0x64411182530846) (w 0x14ec28c44df8326 0x267e2cc8b8c8f0b 0x10525c6c2fb1161 0x1c5a240c4650902)) (q (w 0x13944b54d7986ce 0x2bb657683d30a32 0x315a4e0c9c1194d 0x80262bc52f05f6) (w 0x35f61c18d7b86fe 0x35fe0b081650e85 0x360617a836b0745 0xe8c158c2b10e29))) (q (q (w 0x16c41df4d8386d6 0x361e2fb8d858b6a 0x36261ab82f30745 0x362e1a882b706a5) (w 0x1aa26c6c58b16e5 0x9ba6c7c4ef09ca 0x5a43e64d918122 0x36561ae8cf89b27)) (q (w 0x1cca6cbc6b50dcd 0x25c2324d998e0a 0x367627284cc9b37 0x255a6cfc2b70e55) (w 0x13b45704da1940a 0x28ee0858a3a95c3 0x2fca6d1c20f0c41 0x28bc27e4bf389ca))))) (q (q (q (q (w 0x349c62444fd8ace 0x349e24585fa9893 0x30b26d2c3190765 0xc4c1d74c2d871a) (w 0xa741a74da78712 0x3cc0b781a49b53 0x69c06881aa9b57 0x8d41ff8b6c9b5b)) (q (w 0x8bc10d4b6d8172 0xa5436486aa9b5f 0x36ce107826a9b63 0xd32509c3791425) (w 0x1f26dac35101ba 0x36de0d181a504c2 0xefa6dcc15d0361 0x18ac3414dbb879a))) (q (q (w 0x1c04500857a8d07 0x36fe38286b09b7b 0x25c6e0c0990015 0x144c62985189b87) (w 0x18ac1018aa89b8b 0x1ac26e3c61f0c52 0x7ec5304dc98c0a 0x2f263848bc89b97)) (q (w 0xe9a6e6c429093d 0x34c428c49eb93d6 0x374606c800a9b9f 0x16042be84e71999) (w 0x1aa415d829e999b 0x29dc2314dd38d62 0x375612f820094ef 0x1ac24d0c9a108c5)))) (q (q (q (w 0xaec3584dd78986 0x1ac26ecc4c30d52 0x37662618dd9053e 0xb8a630c24318c1) (w 0x10bc2bc4ddb842a 0x377e52188c09bbb 0x9b26f0c25f0d01 0x37962308de380da)) (q (w 0x2a6a4f5c2ed13d5 0x73c1d24de78c5e 0x2af41994de986b6 0x37ae1fd8626957b) (w 0x33326f6c3d10c51 0x3336232846107da 0x37626f7c3cf077d 0x373c28d4dd98e0a))) (q (q (w 0x37c637f87329b9f 0x1cac39484350b7d 0x37d614286949be7 0xb326fbc42f0945) (w 0x26845b74df9850a 0x14624d0c3d115be 0x32da6fdc3fb07e2 0xe8c46a4cb78e46)) (q (w 0xa401586289bfb 0x253435a86e89bff 0x27764ee83be9c03 0x380e1dc898f1a35) (w 0x2f2426784e70af9 0x2a4e54987129793 0x121434383f108c5 0x381e31986209c0b))))))) (q (q (q (q (q (q (w 0x38262fe85b10305 0x196c3964e0b8bf2 0x383e1e689d69c1b 0x181a708c47d0bf5) (w 0xfc41ee4e138d16 0x385e1f783dc9c2b 0x386638186c516ed 0x13fa70dc63f0cfd)) (q (w 0xdc44474e1d822e 0x23440e488549c3f 0x22dc0ad88889c43 0x38962cc85dc9c47) (w 0x2d0a710c97d1c41 0x96c1224e27822e 0x18c60d4e2984d6 0x2dca60dc26d04d6))) (q (q (w 0x8f41004e2b8956 0xd446da8c1a9c5b 0x1ba2718c23d1c5f 0x4741724a939526) (w 0x20cc3754e338426 0xd4c12d834e9c6b 0x38e662c83d89c6f 0x9aa71dc2bd0699)) (q (w 0xf043144e3d8456 0x39061c28a749c7f 0x1b72721c4e70999 0x195c6e54acf959e) (w 0x8f456183509c8b 0x1892724c2011c8f 0xc7c10046258c0e 0x38ee15a8e3a9c97)))) (q (q (q (w 0x1b6a134c22b04d1 0x11e44744acf959e 0x162c44d4e4d88de 0xc0c1004e4f8b12) (w 0x21ca729c30d1ca3 0x192272ac9090a5e 0x2c343434e579bf6 0x396e22a851a9cb3)) (q (w 0x397645e858b1109 0xb9272fc6b51c69 0x1bd466d4e618426 0xa841a74e639a66) (w 0xc041004e659522 0x1c1c6d44e67860e 0x22342cc890a9b53 0x2b444754e4f9c9e))) (q (q (w 0x39a635a892495a3 0x17126e7c7071b9d 0x1ca2735c5f91622 0x36450b4e6d8d8a) (w 0x1f946a14e6f8696 0x54440f81488fcb 0x39c61bb83ae903f 0x101e203840516a1)) (q (w 0x19825a8c23d181d 0x39ce3958729086a 0x1f2632ca9118c9 0x1acc5fe4e75886e) (w 0xee41dd85c49cef 0x29b67278a6c9cf3 0x1ab273dc31b0765 0x39f66d4870701be))))) (q (q (q (q (w 0x390a73fc7031ce5 0x17242664e438ade 0x2e3c0934e818b8e 0x85c1374e838a2a) (w 0x3642743cdff1d0b 0x125c1df4e89841a 0xb413744918922 0x3a366e88e8b804e)) (q (w 0x16fa747c2e305be 0x30ec21789d71402 0xfec5dd4e9189e6 0x1bf2749c6f90df6) (w 0x1b7c27783bb1776 0xef424f4e959d26 0x3a6623685de9d2f 0x3a6e13780650489))) (q (q (w 0x3a7611581fb1c7a 0x313a74fc37d0759 0x3a8e1dd8ea1961a 0x1cb23c2c5c90f09) (w 0x1a02748c7291d22 0x1ac0be4ea58c66 0x1b4c1c0872882fb 0x2c342fb4ea78e06)) (q (w 0x1cbc3988ba89d53 0x1be25d4c9d70e56 0x3aae369872f057a 0x3742756c499077d) (w 0xb7c17180970132 0x17245e24eaf84de 0x5dc384857a978b 0x3ace1c9872a9d63)))) (q (q (q (w 0x8cc75ac3fb0c95 0x18ec3104eb78dea 0x210e29588429d73 0x172c245809508c1) (w 0xf742158be69d77 0x1cba75ec731173a 0x288a75fcc3b072a 0x14ac4354a238dfe)) (q (w 0x14ac4344ec1918e 0x30b41d84ec39162 0x140188dc49d8b 0x3b2618586fc9d8f) (w 0x3b2e291852b10e9 0x3b2c43f85251229 0x23cc29788709d9b 0x3b4618383b29d9f))) (q (q (w 0x3b4e1dd83bd0941 0x3b567668ecf11f5 0x3b5e437852511bd 0x2a76cc2bb05bd) (w 0xfc45cd4edb8246 0x149443c4edd8a26 0x3b8647b8edf921e 0x804771c38f0759)) (q (w 0x3b9e032826a9dcb 0xb8c16f80d90545 0x16bc330872e9dd3 0x8545304eeb877a) (w 0x7ec12d826304d6 0x3bbe1fc80449ddb 0x9ba6f2c0971bc9 0x10e403e4ee79dce)))))) (q (q (q (q (q (w 0x6940d5872d00ba 0xee45a9881c9de3 0x3ba419e82de9de7 0x3bde117826e9deb) (w 0x3be61dc84151271 0x332a77dc64114f9 0x1bfc7364efd8372 0x3bfe23788609cdb)) (q (w 0x3c06302820f0401 0x3c0e2c1857b14d9 0xeba3ebc78d0fad 0x268a782c31d06f6) (w 0x14c40c149a38b46 0x2bac2fe4f078bf6 0x8e01180449e13 0xefa785c0f902a5))) (q (q (w 0x14dc5704f0d8dae 0xee41de855295c3 0x2fce2838bf29e1f 0x278265bc4f3196d) (w 0x1c0c65649e18b9a 0x2b7e2e88ade995b 0x36926d3c1dd1b4d 0x3b2c7674f1183ce)) (q (w 0x375e3828dd69d97 0x2f72767c1dd1e09 0x1b2c5e74bdd8ba2 0x348e3838d22979f) (w 0x36aa573c5d115cd 0x1c1c6d84dab86fe 0x3c162428e1a9b63 0x31d2730c1251cc1)))) (q (q (q (w 0x174439d4c7587ea 0x33ce2e88cf28e77 0x3522600c1b91801 0x1cc46e74d4987ea) (w 0x2e4e2e88b929b9f 0x380a657c525195d 0x17444d04e038ba2 0x3c4e0fd8efa9343)) (q (w 0x3332520c3b91481 0x1c0964ccd8b9e 0x1c0c62d412b8256 0x316e29e8cf2825b) (w 0x39f26e7c7091b9d 0x1c046b24e7d853a 0x3c562e88de49acb 0x2902630c00918c1))) (q (q (w 0x75c62b4a418b9e 0x2bb62e88aec98af 0x1982099c15f0265 0x1d4c0454f1784be) (w 0x1b843554f198006 0x84c64546e196ca 0x3c7674e82009e37 0x80278fc5830af5)) (q (w 0xca41d64f219dee 0xc430d8dae9e47 0xc041c583ac9e4b 0x2192794c2011e4f) (w 0x2222795c8ef08de 0x912796c84f08de 0x3cc60368f2f84be 0x3cbe1358ee71e5d))))) (q (q (q (q (w 0x399a799c3010759 0x3cd61d983b1071a 0x3cde35984a50d5d 0x146279cc4550c51) (w 0x82c5304f3b87b6 0x3a6c1354f3d842a 0x3d061828cba9e7f 0x13f27a1c2151d25)) (q (w 0x3d1623083c10806 0x192a7a3c0691835 0x17f27a4c62118b2 0x3d2e2aa85fb15c6) (w 0xef427384a10bed 0x173c23144a18776 0x39e07389ca9e9b 0x2a7a7c2c50df1))) (q (q (w 0x9c1374f51812e 0x38e671c86289ea7 0x244c47f8d4311e5 0x3d5e35a88fc9eab) (w 0x2002626c6ff1899 0x20cc3764f5988ce 0x3d6e27485149067 0x26a7aec0d702fd)) (q (w 0x3d7e1378ee7004e 0x1c527b0cf2f0d09 0x11a7b1cc351392 0x171c2be4f6587fe) (w 0x123424481f09ecf 0x3dae21c807e9ed3 0x2a059c0950165 0x4841704f6d82de)))) (q (q (q (w 0x3dc6383834c9edf 0x18127b9c6570e59 0xa6463f86e10422 0x195c5678cd89eeb) (w 0x5742c78c0c9eef 0xdce1b981f8981b 0xecc1d883791ccd 0x3dee10a8f489ef3)) (q (w 0x1b7a7bec28d0401 0x163c4844f7f89d2 0x26743da4f819132 0x3e0e0858d428f6b) (w 0x3e160ac81570e85 0x3e1e38481770af9 0xd2a5decbbd0df5 0x3dc27c4c37f051a))) (q (q (w 0x5bc1a54f718532 0xb827c6c37b1f17 0xb614c8c7f005a 0x2b3c7c7c7030e51) (w 0x146c1f78ae29f23 0x14ac6a14f938a2a 0x3b6e7308eda9f2b 0x1c0c7c88d410db9)) (q (w 0xf5c3134d419cfe 0xb046a04f978c0a 0xd4c0318ac29a83 0x3e6e10982709f33) (w 0x320a7cccf990699 0x35c1704c838702 0x3e7e09182e09f3b 0x3c7a7d0c21505bd))))))))) (q (q (q (q (q (q (q (q (w 0x8447be4f1f894a 0x1c527d1c2e105c6 0x1cca73bc5631cee 0x17443994fa58b9a) (w 0x35be6b786fc9f4f 0x7ac1d94fa98df2 0x2aa27d6c3191f57 0x2aa6178852b021a)) (q (w 0x8027d7c285059d 0xd3a71ece3b1c7a 0xf627d8c7030702 0x2a7d9c5cd0b9e) (w 0xc8437d4fb59a66 0x3ee6380872a9f6f 0xb8a59fc701167e 0x3ef61868fbb8416))) (q (q (w 0x23827dfc23d1b69 0xb7a7e0c5cd0ba2 0x56c4464fc3851e 0x3f1e0d889791f8b) (w 0x1dca7e4ccfb0759 0x56c4494fcb9046 0x1be439086809f9b 0x3f267e483ad0c82)) (q (w 0xefa7e7c6c50df1 0x5a47e24fd18926 0x35866b08fc89f8b 0x275c2fc87310e4d) (w 0x1a04378863f0dea 0x2ea27e9cfc90752 0x1a04378863f0dea 0x39627e9cfc91fa6)))) (q (q (q (w 0x2bbc7eac6f70da2 0x17fa7ebcfd30caa 0x19f45d489d70752 0x2bbc7eb86f10c7e) (w 0x2ea67e48fd30caa 0x3e3a7e9cc0f1f91 0x2ac0f84fd786fa 0x1c10d8ebf04de)) (q (w 0x3f6e10d8ee69fb3 0x30644474fdd8016 0x2a2c3cf815f0fce 0x3f7e08684ab1f5e) (w 0x3f86101823904d5 0x1e7c29287ff0bb5 0x4347ef8faf11fe 0x27142b14fdf91ee))) (q (q (w 0x229c255815f0a4a 0x3f7c45288831146 0x139c5c7892510f2 0x311c7ee8ebf077e) (w 0x1a14217858308ce 0x350c50285da938b 0x2e3a2edc10d0a4a 0x22e47ee8af595ea)) (q (w 0x21ac44e88bb0bb6 0x3f644e288c5117a 0x160c21783b1036e 0x3f5c39787310e02) (w 0x18cc37a846719b2 0x1a0462386850de2 0xc6c18e830b05ce 0xe3c7368ba91f92))))) (q (q (q (q (w 0x23022edcd611fa6 0x42443849c5850a 0x162c4494871822e 0x69402e807c971f) (w 0x14bc4934ba98356 0x5a46654d6190f2 0x1e846fc88aa9997 0xb9c46085e11006)) (q (w 0x80c6b08925036e 0x3b1e3988ec69ac3 0xa47e4c24504d9 0x35844874fd3800a) (w 0x3a7479782010626 0x27ec77e4d619cce 0x22127ecc1691bf2 0x3f644814fdf82ba))) (q (q (w 0x230443c88ab1126 0x181c3108203124a 0x3f4c10d4fd985ce 0xb444554fe38456) (w 0x21ac08588b89fcb 0x21a408588a29fcf 0x3f8c797487190e2 0x7ac0f28e671fb2)) (q (w 0x1a1c1d884671ac2 0x1c0c2ed86810cae 0x1a02451c6ff0e02 0x71442e4d618e3a) (w 0x35844514fd98382 0x228c6b083ac9147 0x2ca47c9857a9147 0xb42594c5cd0986)))) (q (q (q (w 0x56c77e4d61822e 0x3f8e27789889f27 0x3fa617681c30745 0x2a7f5c30b05bd) (w 0x18ec6b34fed823e 0x3fc627786d89fdf 0x6940d0807b0b79 0x3fd63198a7c9fe7)) (q (w 0x20aa6fac4ab1be9 0xaac14486bf0f2e 0x1e5e3598c8c8513 0x2462646c7150bba) (w 0x16d45a94ff7878a 0x3fee0e188769ff3 0x3ff61a682d504d5 0x3d8e1b8858f1ec5))) (q (q (w 0x1ab2725c3171c95 0x7fc5794fff8532 0x4e6075813895e7 0x9ba800c2151495) (w 0x16443e3420d841a 0x30f617d8c3ca007 0x1f3a5f6c36b17d9 0x2e02802c5950b22)) (q (w 0x16548014b818a5a 0x401e3458ee8a007 0xd3a5dac2171769 0x6c10450098526) (w 0x188477b8f488037 0x3e661218f988413 0x29ca805c105035d 0x25c13640938126)))))) (q (q (q (q (q (w 0x40366ff8e3894e7 0x222a807c7432009 0x26413750118b32 0x40562078c52a027) (w 0x405e047840f08c1 0x1cd280cc2551029 0x18cc37c501b82ca 0x3ae61078eb8a03b)) (q (w 0x222a3bdc77b1025 0x97c53e481382b6 0x122c2fe501f9d4a 0x16c424850218b96) (w 0x2fe45a985fd0bf2 0x40962e78732a047 0x409e3588b650999 0x2c32814c20305a5))) (q (q (w 0x28b473b502b9812 0x2041374e779082 0x3a6e74d8db2a05b 0x3382817c4891695) (w 0x33862e383bd0b3e 0x40c636483150df5 0x1f12819c1130e69 0x138c05e801507ca)) (q (w 0x177c38a84230096 0x6440d881af0bba 0x1d243ff883f0326 0xccc3d887ab0ed6) (w 0x12e1b3815b0b32 0x1dae0b4858918c5 0xadc81ac2b50759 0x1cb46238c3aa06f)))) (q (q (q (w 0x116c31450398cae 0xfe4343503b84de 0x2c34342503d87fe 0x41066238a00a07f) (w 0x1812821c0291b5d 0x60c2fb50458c76 0x41262c58d74a08f 0x15ea361c4db0d85)) (q (w 0x18fc72c504b8b8e 0x413e124878aa09b 0x414663685430bf1 0x1242829c4f10355) (w 0x41562fc85fb0a8a 0x415e37f86c50e55 0x41663dc87ab158d 0x118238fc71f0ded))) (q (q (w 0x2e5a6fbc9391bee 0x1d2c5634b978626 0x10d41df505b9006 0x25e282ec68514d2) (w 0x5a4199505f8ef2 0x406e0b0901aa0c3 0x17ea819c10f2065 0x26d2831cbd520ba)) (q (w 0x14b42ec49b58b96 0x80418a83aea0cb 0x162438a5067985a 0x60c57785fca0d3) (w 0x2bba835c5b10b6a 0x41b62fd85fd0b6a 0x1a5a837c6d11561 0x20ac30186930d86))))) (q (q (q (q (w 0x1cf43a2877f0d87 0x41ce59c8acca0e3 0x1caa83ac0e1053d 0x201c36150778d96) (w 0x201e24d8bf68d87 0x41725fbc1ed1a4d 0x14742fb507989da 0x41f6819873ca0f7)) (q (w 0x17e283fc4890d0d 0x5a473b508193ae 0x27b60b489ed0b12 0x1a143438659191d) (w 0x3ab62498eac991f 0x3241545083991e 0x3a32154c3350662 0x8546ed82df1dce))) (q (q (w 0x3a4c15d8e949d1b 0x421e22b826ea10b 0x422616082bd0e51 0x3a42747cee71d1d) (w 0x2a845c685188e 0x8cc5d8508d8232 0x423e082814e9763 0x1ba437684dd0d81)) (q (w 0x18d424c868689bb 0xadc15e82dea123 0x2f5482e85fca127 0x417632183be97ab) (w 0x17e284ac20b1dd1 0x7a482a509795de 0x42665318918a0ab 0x220a84dc2ef0745)))) (q (q (q (w 0x148c493509d85de 0x42862558aa6a13f 0x24223cac7950515 0x2492851c9350b12) (w 0x1c3c37546e18dc2 0x2a02387c82f0746 0x16245924a818c56 0x1ee449d8d04a14b)) (q (w 0x42a62558694a14f 0x3a3a855c95b0bc1 0x90c63350ad8426 0x2a857c73118cf) (w 0xbbc45550b182f2 0x108e21189caa167 0x5b6001876302d9 0x2a3b1c2991249))) (q (q (w 0x85471c402d805a 0x42d649e81b09397 0x1fe43b888411919 0x80c1374c8d9276) (w 0x3243ca50b78102 0x1e5632086868193 0x22aa742c0991d09 0x11dc80250b9822e)) (q (w 0x9dc1d350bb8bc2 0x2e9a85fc2eb217b 0xdd2860c11716f2 0x17c0d443758f6a) (w 0x430e08b88828f6b 0x3872862c59918c5 0x98c75250c78fc2 0x23bc2e7890aa193))))))) (q (q (q (q (q (q (w 0x43361b88892a197 0x40a2867c09904e1 0x43463b990298e8e 0x36e2869c0811a09) (w 0x148c2ee50d592b2 0x436659e8892a1af 0x24a286dce4d10c1 0x11286ec8930b32)) (q (w 0x57471550df87fe 0x2c9e0ae8b269c57 0x189a50ac7311429 0xbbc49350e18c76) (w 0x66c0cb834ea1c7 0x11bc47050e58e62 0x439e2ee85e10b12 0x1be427683fb0aa5))) (q (q (w 0x16243f250e98df6 0x43b611e826ca1d7 0x239c877c6671245 0x2aac5c68868a1e3) (w 0x2aac56d886c971b 0x2b6e08688789557 0x2492879c2ed10f1 0xc5c37d50f58d8a)) (q (w 0x173c48150f78da6 0x43ee26c859aa1f3 0x2c9287ec6c517e9 0x80287fcb3d0b16) (w 0x1a12880c6c51646 0xf046a251038cae 0x394e72982e0a20b 0x1f12593c58b164d)))) (q (q (q (w 0x27d468251078a5a 0x3dce1c28f72a213 0xbbc428510b8e62 0x1b4628510d90c6) (w 0x21942c4885a98a3 0x4446217849ea21f 0x2412889c06302fd 0x204288ac89502ba)) (q (w 0x145a408c6530e6a 0x1de46dc511787b6 0x394e7be8e52a233 0x80288dc35b1125) (w 0x35ac64b511da1ee 0x44861088ee8a23f 0x1bf25d0c5891741 0x45c45251238c66))) (q (q (w 0x1084611512591e2 0x3582210c7110e2a 0x27a46b04c238e8e 0x44a618b8200a24f) (w 0x224a5cccb990fd1 0x1e40d3512b82ba 0x14003817ea25b 0x42c60bd90b0a25f)) (q (w 0x6124d4c7311351 0x1bea898c005000e 0xe5489651338da2 0x44d632086fca25b) (w 0x44de2d380fb0345 0xe5439885bb1c19 0x3ba61178ee89c1b 0x44e607c83930349))))) (q (q (q (q (w 0x239a116c22d05c5 0x18dc343513b8ba2 0x40e61ca9038a27b 0x1cc41708119204d) (w 0x450603b80b0a27f 0x450e119822b0c41 0x7660e981d9109d 0x44d2235c46b20c9)) (q (w 0x1b2437d5065863e 0x148c3765135862e 0x11b4491514585de 0x45266bd8888a28f) (w 0x23b284ed09d1131 0x2b528a5c8a105de 0x98c53e514d88ce 0x1624481514f8d02))) (q (q (w 0x3844ca51519252 0x1cc44cac6a90d56 0x1aa483a86aaa2a7 0x1b2480e51558e62) (w 0xd343508f8ea2af 0xc341168150a2b3 0x38fe1018e3e845b 0x221a8adc1bf110d)) (q (w 0x19545ef515d8b16 0x45861318680a2bf 0x24628b1c1bf1109 0x3dda638c8e718e2) (w 0x56c0d85165871e 0x446688c87f2a2cf 0x24a449185db124d 0x162c3ce8db8a2d3)))) (q (q (q (w 0x45b60e48860a2d7 0x45be0df81c9109d 0x1aaa8b8c1e70761 0x45ce39882b7058a) (w 0x23da8bac9791191 0x282c1d95177a13e 0x79c1d94a0b8762 0x45ee0df8b62a2f3)) (q (w 0x42328bec1bb111d 0x22e28bfc2e117c6 0x6fc44948139026 0x460e23f8684a303) (w 0x46163d689ed1249 0x39ca87fc1bf21fd 0x39ce39881ff0d9a 0x240c45590ff1125))) (q (q (w 0x461e47b89270a46 0x28561a78a1502fd 0x21b28c4d0e90e55 0x43ea8c5c1cb038a) (w 0x6fc43350fb883e 0x14bc476518d838a 0x5a4463518f90de 0x14bc42651919212)) (q (w 0x177c8c7846f10c6 0xc146aa51938bba 0x465e8a885dca32b 0x4666440852f1269) (w 0x39528cdcfc111bd 0x46762ea8ed50b9a 0x29b42e6901111f9 0x388c59550118baa)))))) (q (q (q (q (q (w 0x1664477519f90de 0x162479551a19112 0x465a8d1c5e10bba 0x16248cc51a58ab2) (w 0x149447e51a7a326 0x469c8d151a99102 0x46ae0858878a34f 0x39ea8d6cf690d09)) (q (w 0x11b44a051af83c2 0x17542ee85df231e 0x7240e2884c9283 0x16245928942a363) (w 0x46d60f083b2a367 0x46ce45b91b311c1 0x1b1482b8b3f137d 0x363c3228552937f))) (q (q (w 0x459259fcfcf141e 0x27d44a1516583fe 0x1bfc59f51b79a86 0x46e63848732967f) (w 0x439a8ddc4ef0a29 0x469c887890b1caa 0x45d44854e55a326 0x23bc8c791b2a1cf)) (q (w 0x1a946628be4a2eb 0x18643574cc58d36 0x1bbc30f51b38df2 0x186c76451bd8a26) (w 0x46cc34c91bd0a1a 0x1a6666282e11fd6 0x46ce16d850d0c51 0x46cc171861b0a35)))) (q (q (q (w 0x1a8c34e8be50df2 0x1a1234cccc50d32 0x2e4c4e88cc5885a 0x240c3b58928a367) (w 0x34dc28c51bd9182 0x470621785bca37f 0x8048e1c1e117e1 0x256e040895aa38b)) (q (w 0x15e28e3c3bd0aad 0x186c34351c982ea 0x24d40258898a397 0xf448df51cd918e) (w 0x31dc80a89d0a37f 0x34dc4b1896117ba 0x31de7a483d119b6 0x1cca80ac1fd2241))) (q (q (w 0x7f410891219dea 0x30fa8e7c307075a 0x47461e88bdd09d2 0x25aa8e9c3d10a31) (w 0x397445d51d587a2 0x2afc7ad86dc9cbb 0x7ec31b8a7c9eb7 0xbc2868b18a3af)) (q (w 0x476e6d38200a3b3 0x22ea8eed17910c1 0x2cba8efc88502ba 0x1a9428a4b2f8232) (w 0x23da8f0c1211ede 0x13ac52a51e38a46 0x4847b78515029a 0x22640df91cca3cb))))) (q (q (q (q (w 0x2d8c4a1888ca3cf 0x2ab60fd8aaca3d3 0x47ae43d852511f1 0x37fa8f6c6390aa5) (w 0xec28f7c7330d46 0x47c61009161a2c2 0x2bc05a83f9008d 0x3d9611a8f64a3e7)) (q (w 0x3ffa7b5c2651ed5 0x1c1c5bb4fff8e0e 0x334e3838cd296ef 0x2fda7d2c7051f49) (w 0x176c8b24bf78b96 0x47562e891d4a2cb 0x12827bbc1ff1eed 0x1c0c7c844a189ca))) (q (q (w 0x41361dd904c9f23 0x1a62811c1db2045 0x17448e846998616 0x12e0df804aa3a3) (w 0x46fa835c5cb20d5 0x7f47ba51bf8ba2 0x3f760fd8fdc9eeb 0x2ca263bc5d118ed)) (q (w 0xfd46584b298e0a 0x1a6639886989963 0x267a593c1bf164d 0x6fc8b541d383a6) (w 0x3dd63838f74933f 0x31e274bc3bb1d2d 0x287426784e7077a 0x45ae23c886098f3)))) (q (q (q (w 0x240a6c6c15f1b19 0x3c328fac8930b16 0x1c04500872b1a72 0x7f41838ee8a3ef) (w 0x1d2c1994ee99cae 0x47ee35a8928a3f3 0x2d8a8fec52b10f1 0xd9c3e451ff8216)) (q (w 0x480e1808e70a403 0x17e4902c4e50af1 0x3e3614b8f8ca40f 0x414e2d890530bf1) (w 0x482642d81c110e5 0x2252905c1c1109d 0x25a4635520d8372 0x6e45b149698bf6))) (q (q (w 0x483e5a985fc98d7 0x2da65b481b92415 0x17e42a2c54518d9 0x17f46a38f4aa417) (w 0x47f447b45558aaa 0x22440af89009a8f 0x47f62d085fa9e97 0xeb40fe820b2241)) (q (w 0x3df41a75121860e 0x181c7bd9098a423 0x148c45e5121a242 0x19a447448b99172) (w 0x3f1a472c8e51236 0x424c77a491b8ef2 0x2252909c2150e66 0x243a90ac87b23fe)))))))) (q (q (q (q (q (q (q (w 0x1c243158a6d1066 0x43b405587330d0e 0xeb417383010402 0x448456581b703e2) (w 0xeb290bc9271daa 0x306c1a552198612 0x9ac90b82d51f1a 0xc04530820104be)) (q (w 0x448490c8acb075a 0x467c3348a66a42f 0x486e41c87790362 0x249c76a86ed14a6) (w 0x25405586870c56 0x487604081b703e2 0x21d44268d7f2175 0x1c447f3810b022a))) (q (q (w 0x21043ff81b30362 0x20e441888370ef2 0x24a447b86b50dd6 0x48740f08927124a) (w 0x193412f826d0102 0xb9c1808a610402 0x2b2c0db9217075a 0x42ee89092191daa)) (q (w 0x1a1431484551c71 0x80412f86071bfe 0x854180826b04de 0x448456590bb075a) (w 0x3c0c3b78928a177 0x41409480db0366 0xcfc34282dd0c9a 0x20405580910672)))) (q (q (q (w 0x82c5328ef504d6 0x44840db81f11426 0xddc1bd83a906aa 0x3a2c846433fa176) (w 0x3b9c19c82dd0edf 0xea4509820b04d6 0x238a19fd0bb067e 0x23ba77ac90d0cd2)) (q (w 0x98c5414f038cd2 0xcfc846caaf14c2 0x485e89090bb0752 0x80490ec20b1e7d) (w 0x485c1c4838d243f 0x42ec1d4833f2426 0x40f681e8044867f 0x3da458189870d0d))) (q (q (w 0xd2c031809b082a 0x84c16a87090cb2 0x9ac13687331e7a 0xeb47998201047a) (w 0x7b40f581e51596 0x2c0c7b487f6a177 0xb7474582370136 0x9ac77386430672)) (q (w 0x484c1058a6514fa 0x42ec1d483791426 0x8de0f681eb03ca 0x26c6e586071bfd) (w 0x9bc7738a4d04be 0x15c4754521784d6 0x261c1dd8a691606 0x20067b486871002))))) (q (q (q (q (w 0x294c35a921b0dd5 0x24a44938d47124a 0x9b438580811002 0x85412f86590e66) (w 0xb9c10092171e7a 0x6dc56583ad1e66 0x8dc0f681eb03ca 0x4232754d121067e)) (q (w 0x8dc75483a92426 0x8de890833f03ca 0x45f442e433f9ef2 0x277c84c4ea9a2de) (w 0x2c141d8839b04b6 0xcfe11b833f1e6a 0x3bbe2fe8eef02a5 0x802890c665123d))) (q (q (w 0x45f6768916f960a 0x3bb68be8eed0761 0x224211bc237067e 0x23d445f887723fe) (w 0x23e490a88c2867f 0x4856291890ea427 0x485e48b852311f9 0x243c8de809522d5)) (q (w 0x17728dec66711ce 0x2444482921b8b12 0x46f676a91bd125e 0x230443c92011125) (w 0x46f40f288f71252 0x6dc0d9893b0ff2 0x1a8c17281050102 0x8e418483071ef6)))) (q (q (q (w 0x1c14137826b1d1a 0x2d9c84c8733042a 0x483443d51bd846e 0xec47738e28a403) (w 0x46f484c8e29842a 0xeb28dec23716ce 0x8bc79f508da11a 0x488653e8a83241b)) (q (w 0x163c6bc891b1091 0x6dc49480811126 0x163441d491b9206 0x12942f08563121a) (w 0x1aec34386af08ce 0x1bb4375862b0d66 0x486c48a46bb9316 0x21044a687f90d76))) (q (q (w 0x1dc43b9893b145a 0x79476a897902d2 0xb5446089031236 0xec41d681b705ce) (w 0x9b404082631252 0x372c326825f1e5e 0x2d9c6cc9221048e 0x1aee11b91bd0c0a)) (q (w 0x9bc74591ef05c9 0x20cc45e483b842a 0x1de40d94833918e 0x24d24c5c8391237) (w 0x1bb448a89090ed6 0x6a42c188331316 0x3b5407a810501ae 0x29348d68ab105ca)))))) (q (q (q (q (q (w 0x20ec005809b0536 0x9741d881b70156 0x18ac23382e704b6 0x1a1474682450102) (w 0x9ac773826f0d02 0x36645b382151e5e 0x1aee11b91bd0d76 0xeb4846838d2441)) (q (w 0xc24746883396ce 0x8de11b91bd0d76 0x223a35dce690dd1 0x29646e04a4d8372) (w 0x47be1c68892a37b 0x488e13682390669 0x35d28e6d1cd1229 0x1eac3f5833317fe))) (q (q (w 0x42560fe909497ff 0x31da912c38d0759 0x336c6f691bf045e 0x46fe1838e8c98ef) (w 0x489e84c86071ef6 0x48a626187050aed 0xd9c915c15b0665 0x21f40dc8896a45b)) (q (w 0x48c60dc8878a45f 0x28b4919c5631205 0xb947738c06a46b 0x46fc7bd92270d46) (w 0x426411b82150e66 0x196468d86488d47 0x46b43438a830e12 0x396268dcf690e66)))) (q (q (q (w 0xc241d95227896e 0x48e675183bea46f 0x2ab291dc59d0b3e 0xb82556c1fd060e) (w 0x4841849219067a 0x346c04a8a64a433 0x48f633489189a37 0x7c468d923f91ce)) (q (w 0x1a8c11b87332432 0x486610582de9a37 0x49061d48a13067a 0x46f404d81730695) (w 0x9b47c6821305aa 0x346c6ea81e104d6 0xeb485d8f3314c2 0x1a8c39992411596))) (q (q (w 0x2ac3434d1b9ef2 0x9b40f88ee91e67 0x3cbc12f830905b2 0x2ab45309221211a) (w 0x3de635182371a36 0x2004774922715b9 0x3cbc32c821305b2 0x1ccc3859221211a)) (q (w 0x3de40f58aad14c2 0x200668d82370d46 0xefc24f84b71cb5 0xb647748687131e) (w 0x97c32c8f2f04da 0x1c2c9108dcb244a 0xc1c84a4aad8e66 0x7940f08aac9cb7))))) (q (q (q (q (w 0x1a8c11b8d1b1002 0x200468f917c9003 0x1a8c68d8e5b14c2 0x12e48dd86ae9003) (w 0x395c343898f077e 0x196479782d905aa 0x181491083071b96 0x8dc4008b671066)) (q (w 0x37fc04d48018d46 0x33da419c6071bda 0x20ec005809b098e 0x1a141d880ab1066) (w 0xc041008dd504b6 0x9bc77391bf1d1a 0x1a8c400821504d6 0x1a8e6a98237846e))) (q (q (w 0x200648886651219 0x24b447c85231221 0x20ee45c88c69067 0x8024c7d21511ed) (w 0x2d8c4484aad9cb6 0x3c9c6f88aac99ef 0x8dc35190991c8a 0x2ab633388e68d47)) (q (w 0x354c3038e5b1ef5 0x346e11b86a31be2 0xac05584550135 0x3b9c13789d92206) (w 0x85479382010c52 0x346c6f891cf0c0e 0x3e7a11bc2370d46 0x7242e146a3852e)))) (q (q (q (w 0x347e1058ee69a37 0x286a72dc29b1f3d 0x9748f94a1b8246 0x199446b4ee984da) (w 0x75c4354f7991a6 0x1fd48344f8d916a 0x38464547f58b12 0x5d4678506985ca)) (q (w 0x423611b88d499e3 0x31fa85dc58b0fc9 0x18c100820b04d2 0x3dc41a98381070a) (w 0x9a614c87030486 0xd3a4eec3cb13b9 0xbec43e51bb944a 0x473e0e588d4a37b))) (q (q (w 0x1474291851511ed 0x489e0908878a443 0x2f6a920c4b90d59 0xf043f584630ff2) (w 0x100c27ec4fd0ace 0x253433b52438e6e 0x19de40187fd0f82 0x178433c867517f5)) (q (w 0x457446746778cee 0x456e0e5915a97f7 0x15ea8aec1cb1195 0xe1c8dd52458b5a) (w 0x2a840a451bb8e06 0x8dc8e74aa1829a 0x49263a59222a48f 0x1bb400a80531bcd))))))) (q (q (q (q (q (q (w 0x25344bd89430aca 0xd641ab87790fd6 0x315c40187f90ffa 0x379e17d81690bba) (w 0xcdc2b3868f0c29 0x118c11c84030782 0x42dc233826d08c2 0x1fac40487ff0bc2)) (q (w 0x20e441788370e96 0x4e230ac0810dda 0x255440186b90ec2 0x20c019847b0bc2) (w 0x1f6c3a787590e86 0x1f0c1db87cb0f9e 0x5430a862f0c5a 0xbec0b4897b1286))) (q (q (w 0x4e66f385850b0e 0x14fc1df8d0b19e5 0x1c1c58943b794be 0x18560f991f288f7) (w 0xefc3f5840d170d 0x129425c83cb0ac6 0x36fa316c5150a32 0xcaa317c29b0992)) (q (w 0x38c10582bf0286 0x131c72d8d0b05ca 0x3f8a0a1c1230536 0xcae35886af0dfe) (w 0x3cea347c3c511d5 0x1ae626883bb09ca 0x100c2228d9b11cd 0x1fac6a285610782)))) (q (q (q (w 0x12ac2ee87f90fc2 0x19a452c88e68f87 0x1b467a47db9232 0x297e046826c9013) (w 0x351434886111231 0x17743fc87e11096 0x24942c486b50956 0x18468f188f71252)) (q (w 0x23dc4928e2b1125 0x1f6c30891bb171e 0x162472f4b13a3c6 0x296a5c3c929124a) (w 0x147428a85190976 0x1a8c1738123170e 0x32cc1058e571aa6 0x4264589800b0246))) (q (q (w 0x1f6e4818b670fb6 0x350c280868f1239 0x1ae635c8adc8d1f 0x13f252dc523236d) (w 0x4440b4809716ea 0x12433488e7022a 0x12ac2c38a5b1232 0x148c46089250f86)) (q (w 0xbe485e44fd91ee 0x25342338b568f87 0x250c0b4877316f6 0x2354082812110f2) (w 0x24a48a88d9494b7 0x379c29f88789627 0x2dcc25284b10a2a 0x17c13644b182d2))))) (q (q (q (q (w 0x224c07f83930352 0x80425885830b16 0x1fec4208b131c8a 0x119c23f8ab10bc2) (w 0x82c48c80971bca 0x2452d86b91916 0x1f6c460909909fa 0x1ae6492823711aa)) (q (w 0x8042468303184d 0x82c136823f1012 0x488464584d109d6 0x239c09080971c06) (w 0x1474004866910f2 0x13f435c89190a5e 0xefa27ed0990fb6 0x1e2c15446b996c2))) (q (q (w 0x1c5c6c082f904aa 0x1f043a588410746 0x200c3fd8cc306ba 0x24a42c485dd11aa) (w 0xaa6165852304ab 0x18b212ac04904a9 0x19a40b488e7012e 0x162443c81211232)) (q (w 0x954494852f0a3a 0xb2c46082a911ee 0x37c43458049046e 0x2a12ac4fd0fb6) (w 0x2044bc44fd8176 0x1ad41ae87f48c5b 0x331422e4a5b9252 0xf046388b1397ce)))) (q (q (q (w 0x1fe42f084671a8a 0x25e43b9893b13e6 0x239c0b492430102 0x230429190990cd2) (w 0x24643ed88f70956 0xb9c56c4b8f924a 0x253437386eb0c16 0x17743fc87fd1096)) (q (w 0x231446485890d6a 0x296c46a460b917e 0x249409182370c16 0xef423f86b88c17) (w 0x2b6622a826c94b7 0x12ec09c851b1856 0xedc1df858b10f2 0x239c7018a5b0962))) (q (q (w 0x48c05d866d0cd2 0x249448c823711aa 0x182c72282451182 0x95400590990fb6) (w 0xd745434139971e 0x24a446a85890d6a 0x345a1dbc2e7046e 0xd741d187bb1082)) (q (w 0x236449989910b12 0x146484c8237076e 0xede17381230a3a 0xedc7228e5110f1) (w 0x3e7c10589871182 0x146425d80e120d2 0x4e428e852f2442 0x1f6c5c7800b0246)))))) (q (q (q (q (q (w 0x2bea09cd09904aa 0x100c39b43b785f6 0x1fac4bc8bc10102 0x177440187f90ef2) (w 0x237433485891196 0x3cdc5b944b191a6 0x45441ae816b0fea 0x1a2c30289290552)) (q (w 0x2c14d84b111ee 0x37c43ed82551182 0x2a0b5c2370272 0x148c0b541438286) (w 0x95409c814311ee 0xadc3974139846e 0x9aa0a1c2a30576 0x4e4481416b8416))) (q (q (w 0x391c7be83528273 0x956033806d1a3e 0xa8e38480091792 0x8f416e820b1505) (w 0x36c6a5835305ce 0x15ec0058925052e 0x26c41aa9099211a 0x3152154c1390e12)) (q (w 0xd5415485831cd2 0x24a409c87091362 0x3152151c1390546 0x249449482a98d6a) (w 0x131412a800a85bb 0xb742c1857b0afa 0x4e438489b106aa 0x1ad44dc42558546)))) (q (q (q (w 0x15f42528583124a 0xa3472480670b02 0x347c121835304fe 0x286c00589290e12) (w 0x1c244d8835511ee 0x954291851d0272 0xa8e392904084ab 0xefc55886430d0d)) (q (w 0x15f469c84bf0826 0x347c00582a30af6 0x39144d883810402 0x426409c870904aa) (w 0x22fc33488b684ab 0x118425b8ab08963 0x3845d644bb8e6e 0x239c04b84ba8c17))) (q (q (w 0x2c25dc9190cd2 0x1fd62bc860b0fb7 0x372c13282630351 0x28840768b2f0402) (w 0x2464334887911ce 0xbec44990950fea 0x352c2c1859905ce 0x2304492835d05ba)) (q (w 0x426409c825511aa 0x378a12ac929046e 0x488425d87f580ce 0x286c00588790242) (w 0x1474291852f11ee 0x95609c909904aa 0x95215dc2bb1b3d 0x2a12ac139144e))))) (q (q (q (q (w 0x15ec2be84c90fea 0x12ee09c82550e0a 0x1fd4005829b1b91 0x264609c87050b02) (w 0x1f6a4d8d22711ed 0x12ec4c884c90ada 0x4e609c82552132 0x235212acab108b9)) (q (w 0x393c16e8929219a 0xb7609c823702e6 0x240a25dc6111205 0x2c35182e7170e) (w 0x3d1a16ec2dd0976 0x1a8e09c86118012 0x1a8c25d8ab30a29 0xb7616e851d0272))) (q (q (w 0x2a25dc06904d9 0xb7406f86a38c22 0x1c2c39942dd8272 0x290c6b942dd85ba) (w 0x230446a88930d6a 0x2c0b889251252 0x47923edd0b10c22 0x297c54381f505ce)) (q (w 0x21e435a835d0b32 0x24a446088d51126 0x17540348175124a 0x8dc29188f70a5e) (w 0x23dc50d800b0a3a 0x42c43ed851d0a46 0xb7609c823705ba 0xb723edc2491305)))) (q (q (q (w 0x19a447349919aa6 0x4e47a381849373 0x38543434a1b9322 0x200a559cb131443) (w 0x2acc23385e120be 0x48fc25592430102 0x23dc48189251182 0x264406f922102aa)) (q (w 0x426409c8a1b01ae 0x2e1e0fb8ba89567 0x9144c38ad90d0d 0x146c56e8e4505ca) (w 0x37406b80df1566 0x4e484c8a1b0012 0x1cda4c8c99105ba 0xb7250dc06b00c6))) (q (q (w 0x48fa16ec991144e 0x3d624c8c00b1436 0x26244aa83bb077a 0x1abc17086b305ce) (w 0x264406e80d701be 0x426447b85231be2 0x264630282dd0272 0x3e7a351c6a30271)) (q (w 0x37c685832b8656 0x4e44c886a301ba 0x1ac209cc60505ba 0x4e216ec0dd01be) (w 0x1c049224139a48e 0x221c0e888548d47 0xf47e841d983b2 0x23453c9137016a)))))))))) (q (q (q (q (q (q (w 0x249a4c8ca5f00ee 0x123480b4a1b8272 0x1eb41ae89ec94f3 0xe8c4af83329567) (w 0x322a4afc7bf0f62 0x1c6cc87091ea6 0x102c5774ad98e66 0x2e3e109901295bb)) (q (w 0x21ba5d6c1c710c1 0x1c0469c4c278386 0x32ce121835298e3 0x3b247f58e791775) (w 0x1b2c9204bbb83ca 0x33ce03384629987 0x33d614d84c70d61 0x2f26004817b1791))) (q (q (w 0x122429885370d71 0x2bac2188b169a2f 0x12dc0c14d738a72 0x366625c8bdc9b2b) (w 0x2b1a5d8cbb12029 0x102c5754835906a 0x36fe08488789b3f 0x49a5e4c40f1791)) (q (w 0x4145b74dc98276 0x379e17888789bcb 0x2e4a2b6c56d08bd 0x275a715c9d10856) (w 0x73c4264e518796 0x397e57c85f69caf 0x7560e681d5109d 0x105272bce5710cd)))) (q (q (q (w 0x1ad45434e69800a 0x278279dc3711e6f 0x1acc54349e19bde 0x3d1e37e86f705ce) (w 0x3d4e45086671159 0x37e264ac6331929 0x12e45e24f598406 0x1bf25e2c53917de)) (q (w 0x2ebc31986d50642 0x2e243974fd1976e 0x139c27986ae9fc7 0x54415f81029fd7) (w 0x1fac91950158296 0x75472b50178f72 0x395e555889e83ab 0x2a52208c42b0821))) (q (q (w 0x249a820c3350f56 0x3c946e24de79bce 0x42c65a5923ea11b 0x9243ee82231339) (w 0x136c2598ca71b06 0x24a4259c3a30e2a 0x1ee41998335019a 0x24ec3d68841246a)) (q (w 0x290c7e28fc70ee2 0x1c1c460868b0fbb 0x9c28c499d8dfe 0xd9c44950bd8056) (w 0x47a43b887ad066a 0x41411c90cd9f8a 0x2c263851504da 0x6dc398826f1d8e))))) (q (q (q (q (w 0x12ca8ddc6ff1252 0xcd491a8333019a 0x1ee442087ad1486 0x3f1c8f1c7711276) (w 0x1f7446a51e59f8a 0x20485e809b03da 0x1cc434584fb2376 0x160c46081b70dfe)) (q (w 0x1eb491147dd8e0e 0x1bc2e251bb8ee2 0x372437d52238472 0x2e6c1ed869b0a32) (w 0x44326e4c7311696 0x1eec1d1914b010e 0x41428a84a5246a 0x290c7e291bb23d2))) (q (q (w 0xe8c2529016a44f 0x489c0f48b8d1d06 0x1cc427d8a43133a 0x405e7e281b70dfe) (w 0xcd43d887f12465 0x48ce043884ea44f 0x3f1c91383671112 0x1bc11c92350ee2)) (q (w 0x3a0c25284e70b8a 0x405c46a81eb03da 0x1c1c37f87310b06 0x1be7e28009036e) (w 0x7ac91a84a51d05 0x26747e388d50ee2 0x13ec7e2806f0102 0x240db87310b06)))) (q (q (q (w 0x489a037c6ff1252 0x14642528f251572 0x46ec8f481050a2a 0x489a4ceca431f8a) (w 0x2ae625284e72446 0x160c521899d1e8d 0x1bc0db86ff0e62 0x1bdc7928ee6933b)) (q (w 0x3a0c093869b0a32 0x24002873103d6 0x4794040899c9e8f 0x160c27d8f4711aa) (w 0x1bc0db86ff0d16 0x1f7446086ff1252 0x261c172406f8e0e 0x1cc428a85190d4a))) (q (q (w 0x1a9476382e48fbb 0x342c60285150016 0x277c32446a58e62 0x41486682391a3e) (w 0x26760db86a50fba 0x420c5f2812103dd 0xf6c100869b0a32 0x2d2c65a86411736)) (q (w 0x1a1c0028731178a 0x267449443db8be6 0x1bfc73c868707b6 0xf6e03786a50be6) (w 0x47a40828ab90a29 0x290c8f2808123c6 0x1cc4345858309f6 0x17ce7e287070dfe)))))) (q (q (q (q (q (w 0x2eea4cec731046d 0x267434c8be50d3a 0x1a9437f85f311aa 0x1bfc1ed8929036e) (w 0x1be38388c100de 0x26c137861d1fd5 0x40f40a943db9ba2 0x290c1d182e71b66)) (q (w 0x3fac30e8ee68be7 0x1ee42f988d51532 0x47a4866893b0472 0x13d41ed80091d06) (w 0x4145cd8b1115ea 0x39e424d87070a2a 0x1bfc73584e70a26 0xf6e398806f0bfa))) (q (q (w 0x17ce0e381bd109d 0x3bbc30b831323e1 0x235454c8fad1fd6 0xf6c5b4811b0be6) (w 0x2c4457a84f50e0e 0x139c28985151736 0x39ac73c85fd0936 0x24a439886ff00de)) (q (w 0x277a1edd0f10dfe 0x1c1c46090cd0472 0x1bfc24d8b691252 0x1a7691888928d33) (w 0xf6c090869921e1 0x2e6c28a81051182 0x1bc2fe8e6b09ce 0x1c1c37f87311cf2)))) (q (q (q (w 0x3614751923e80df 0x158a037d0f100de 0x21c43243db82d2 0x250c3f683da8d33) (w 0x21e41ae8c568d4b 0x267648788d5124e 0x2bc255cce972381 0x1f7257ac35d107e)) (q (w 0x1cc409091e10622 0x2f8449d8af48fbb 0x240c46a886102d2 0x3b1c85e826e95eb) (w 0x160c57a88e69777 0x3b725e2c1b715eb 0x45d43528b4b094a 0x8da602c8e10b06))) (q (q (w 0x1454450869b17ca 0x21bc60281050212 0x1bc383873111c6 0x2f82602c6ff0d0e) (w 0x200c3bc886102d2 0x39ae481890f2326 0x3b74273882d0b79 0x1a1c03787311696)) (q (w 0x7746028e6b0dfe 0x17042c181b7178a 0x2f1637f806f1572 0x2bd67108ab915e9) (w 0x2bd23eec7dd1339 0x21d257ac6ff00de 0x1a12602d1b11fb2 0x2f1457a8bf11692))))) (q (q (q (q (w 0x1bfc0378ab90b82 0x3f2257ac6ff1252 0x37248418005217a 0x18fc76e84c709ce) (w 0x160c0ed899d1696 0x2bd42e087070e62 0x2f1637f868700de 0x6140318f650161)) (q (w 0xafc15e8ff32262 0x16f437d84370642 0x3b7426384e70d36 0x160c4ce8b4b0c82) (w 0x2bd42e087070e62 0x2f1437f868700de 0x297c846826a8163 0xd7417790410472))) (q (q (w 0x5a445588d5124e 0x1bea5e2c9030e62 0x139c34d90832252 0x2f145a586411dba) (w 0x2bd439886870162 0x240c3b5890e8163 0x16f42738515020a 0x1cc40588467085e)) (q (w 0x238a058c06f0dfe 0x473c487469ba2ba 0x2c603780b1178b 0x3b7410084e72105) (w 0x1f745a58641196a 0x2c434387310b06 0x21d23eec06f15ea 0x26726e4c8d10386)))) (q (q (q (w 0x14545cd8121176e 0x12642de84e709e6 0x160c05887dd085e 0x2bd403786ff0e62) (w 0x1f7611982008163 0x46d40f08b0514fa 0x24a24cec6ff2386 0x170457a899d0162)) (q (w 0x48d2058c6ff00de 0x318c3fd81051866 0x248c0b4846d1d32 0x243c39888e71206) (w 0x1bc0588583178a 0x1fac25283da933b 0x4143fc851515eb 0x11b4398876b0bbe))) (q (q (w 0x239c48789031246 0xc640ce4b9b8b06 0x369c8e182010076 0x7140e4887910c2) (w 0x17045cd81b7121e 0x2c44ce89290dfe 0x1c1c46086ff00de 0x17c44168aea80df)) (w 0x2c6878806f121e 0x235443c81cd1125 0x39b 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,218254266155014),(13,1324114368224616471),(14,846849518089030855946956030024),(17,900812294585450633),(18,900812295659192457),(22,8965959894120512241802),(31,954875282531164297),(37,563003283695091741),(43,2332729673507802052770283804803104),(55,75869061293853182468481230),(73,8523395675534191108231),(88,75869061293853182401298528),(89,936862531678470280),(100,34456525915544701768908806),(115,188188648554790429151388180501),(149,117659959230615),(150,1139516821147566234),(153,874013476387037888069861900317),(156,74961887318280646809296993),(161,76473487377727441545355410),(181,12282314921),(182,27202970889757340920266758),(190,914332989407846546),(192,119859250954395),(193,123709286916303),(206,66801121396443998319747208),(230,105563586494497),(233,4612122915974116999197),(234,702645114417717281),(236,864776900026572833),(252,222104838832168),(260,9150666051479267491982),(262,11342561415),(276,931039717331005828323848421448),(278,7969817691493806317718),(283,136354341593271),(298,8892330559207405863110),(308,1139544308938367115),(318,4132304886632550826000),(324,36272091640008663909163026),(337,1139543211708735677),(340,309521584070576447957808676896),(344,14020088496554242416693),(349,1139548159443640499),(366,1126033512673271955),(402,1116998273120780440),(404,1116994424628682904),(405,5030639288877022623496438497558675),(415,708171223601909577270332014624),(441,14905532195049333653533),(442,37478951172067865624117276),(475,13872496542762008059929),(493,1558296054712647739),(515,27506272503543844001349638),(520,121510666289355),(528,940872213068901044927098134600),(529,25390430908734917042307085),(565,12987052816778924777545),(569,279803768429039435723697618954),(573,1094477526070542490),(574,1121520016837714127),(576,549711271611549216140074008714),(579,116562259992721),(584,123709286916241),(592,72543851211627149206864016),(600,126457663143994),(601,34714232176000836032643961585131396813145961136146),(605,10403037323),(622,931043344219167655751412285492),(623,386576056749472643801173466243810168381466),(638,9262120979),(671,119311441690777),(674,72846082666534655193514137),(682,5030594721826719419175362844950680),(694,66801232157986431163744398),(717,37480131907821365445066780),(736,1135030266232520860),(737,12987016787981636993041),(749,139104932995265),(753,299616551934913576221182001177),(761,85771571175457),(773,116010826260627),(776,1269899),(778,4543735170973700253582035753468038),(786,1089998668676251814),(790,1288108114616737824),(791,1094498968963309715),(807,37783101318056363772248104),(808,106115422855328),(821,213862528630862),(827,36574175444400737622622240),(833,132506990542953),(839,846824135369716858559388114966),(844,1134986279256711183),(845,1008919579114192929),(846,10470228001),(849,9335052420824926757018),(850,3394610782212584636438),(859,13872496542212319518776),(860,1139543211104665800),(861,13873041483267004235832),(865,1010270902270517682980363075634),(880,76171551124775457265172594),(903,8357145076113027251948350610014240),(911,9335174027911947329752),(922,213856219643910),(923,69521425946094037854437510),(924,216055242899462),(925,972895730972352647),(926,213308745809960),(927,34456525915544702910005266),(928,222652312666118),(929,224851335921670),(930,224853617901608),(931,3449143),(932,3514655),(933,3547451),(934,1860050425496748082),(936,3285257),(938,3547409),(941,3350805),(943,3514649),(944,3547417),(945,102816619585650),(946,124523971651310819905904669),(947,3416349),(949,37782510941179011878092822),(950,3547421),(951,100615582834826),(955,9187573042176412975271),(956,3547423),(957,4132561606655254822952),(958,36270136028414079079350296),(959,3187043),(960,213310893555784),(961,3187015),(962,1013428126947156118),(963,3186983),(964,1819510327235371014),(965,234211372765085706),(966,3350827),(967,9335174029561080512725),(968,3186995),(969,113810863341707),(970,136905372598441),(971,136901546647641),(972,3383607),(974,1292586425543950368),(976,3547447),(978,9335178507319298637978),(980,3350841),(981,3383611),(982,3416379),(985,13872496542762679066649),(986,66497856824778177679360139),(987,67103279131938002254094475),(992,3547457),(993,11806461178465904492561),(994,3099395317538511470598),(995,222656742391880),(996,3210003717241516040217),(997,220457719136328),(998,436897547668373521),(999,224306009833544),(1000,436896997308579865),(1002,3099404326940615180298),(1003,2711851),(1004,3481935),(1005,282266651374322594358569009170),(1006,128105521250476),(1008,3383639),(1010,284755528881373903497283764246),(1011,3514711),(1013,3383643),(1014,2842911),(1016,3514715),(1018,1663115),(1019,76171477306276165937881288),(1023,3514721),(1024,131956832206944),(1026,11585118278274758623261),(1027,8892344075504718160017),(1028,999913480378474635),(1029,33853797224871843798024232),(1032,33853944681715447718035462),(1033,963872585308356635),(1034,4132561611054912176172),(1036,837771247530205330),(1037,11806208973589243494429),(1038,8892344075504450085024),(1039,455616342022563348727372857480),(1040,3416435),(1041,3449203),(1046,132505983910093),(1049,9150666047630171045977),(1050,13688002049638943612954),(1053,9150593984536695742522),(1054,981878737481195666),(1056,3416445),(1057,4464634531228745654297),(1061,3383667),(1080,117659959230487),(1105,1139548710609158337),(1116,8265105217604838694970),(1138,16108011726),(1165,238046415077390),(1179,14832836817),(1180,999912930287362190),(1181,3383583),(1182,2629919),(1183,176473763954710),(1184,871584749913088801011032358944),(1185,1288079525166710806),(1186,708176663915671775896394014742),(1187,999912930488696977),(1188,1292568830941724704),(1189,1126002723125698587),(1190,3449209),(1191,3088705),(1192,1008908577555570715),(1193,3247018815222586720270),(1194,36574286124865180886564896),(1195,1585320401054597185),(1196,2892063),(1197,194073399132182),(1198,3088695),(1199,1059731987518848873676346228762),(1200,1117024664621293736),(1201,9150666051479267770566),(1202,134704336044232),(1203,111610229284998),(1204,41543283768542825911450101554345574560),(1205,8191331766408306016398),(1206,119860392173706),(1207,954876934080757899),(1208,10551947485560669921312),(1209,86441775180671684853588023),(1210,999913480377655311),(1211,792347517355601883927392223264),(1212,1288079525166710798),(1213,10551974509357860085774),(1214,123154966519841),(1215,1094477525801844870),(1216,8043712770668483002454),(1217,34456378341592113233592338),(1218,11437526296992653131814),(1219,136355079839911),(1220,1135043461982617785),(1221,207260089499662),(1222,16175136973),(1223,123159664599129),(1224,596753293527842446849910907019),(1225,1288082823433101326),(1226,75566866831521260429058230),(1227,1139548161054187691),(1228,2629947),(1229,37782510824073876493189162),(1231,436899197002948622),(1232,1040449725315334286),(1233,9224385467178196115610),(1234,127558852821175),(1235,1121523864993988761),(1236,9335174031209878143154),(1237,2398346971950310670350),(1238,869296444452176025),(1239,102815814008966),(1240,100615448084504),(1241,3121505),(1242,1085491219751624864),(1243,1139513522008596634),(1244,1687655),(1245,2892097),(1246,1445708812874547232),(1247,76473745663669673085378728),(1248,309517654212968340240143351840),(1249,102814874558598),(1250,102262299353139),(1251,2580767),(1252,3121499),(1253,8523413693231168675974),(1254,8302034752697594929312),(1255,1139534415280070816),(1256,1040449725382910154),(1257,986406530055225478),(1258,1139534414675706009),(1259,139103322218696),(1260,139101174341792),(1261,106115288629401),(1262,76472638732920062094139546),(1263,15503646890),(1264,73450766923757856256327884),(1265,8302034753246746378393),(1266,36574286156372784414244886),(1267,36574286084320138514333728),(1268,2629943),(1269,19647073926779507122053142),(1270,8458542306634247192136072540160059),(1271,2810167),(1272,1292563883072208918),(1273,3449175),(1274,2810143),(1275,3247018808625516986390),(1276,3088727),(1277,2547999),(1278,1292563332980850710),(1279,127005875388566),(1280,139103053766856),(1281,9150593984536427307062),(1282,2892119),(1283,9150593972441799458873),(1284,1121496924475826326),(1285,106115422748825),(1286,75564800543960885636735110),(1287,1139547611231617208),(1288,106115422945453),(1289,106115557187752),(1290,619037425300760848709645992082),(1291,56826413423925238221193362),(1292,29319845722916825407553568),(1293,9150621010532305518689),(1294,75566055066686831400796298),(1295,2580791),(1296,8892366589104003539078),(1297,1139547611231699122),(1298,842273747645841542),(1299,16980361435),(1300,16779059407),(1301,1139543211977187537),(1302,3416411),(1303,2842967),(1304,12765664863547799822362),(1305,1139547611231748312),(1306,100617394946215),(1307,132506654916777),(1308,1139516820677787808),(1309,3247018808625516978190),(1310,127558852591799),(1311,127005875323022),(1312,8486488679886492393677),(1313,1134992872366907451),(1314,8929061886975671803965),(1315,9261130318940826394688),(1316,138548934615101),(1317,15906218150),(1318,1008892084880678937),(1319,2398328957551801188366),(1320,121508115734677),(1321,126458200178774),(1322,116560246309013),(1323,1008926173768187931),(1324,13893066891),(1325,1139543210769096904),(1326,8191327264458348347539),(1327,11409694859),(1328,1117025214578606248),(1329,1966183),(1330,12282306702),(1331,1035930179346415643),(1332,16175014089),(1333,594278926894212714844285698190),(1334,1135030266030686301),(1335,8892371093803075444872),(1336,1080987070167130256),(1337,13892927627),(1338,75566792796825545340256426),(1339,67103426701384793145327754),(1340,8892330563055696093323),(1341,138554371612844),(1342,138554640236716),(1343,1135039609665061033),(1344,1292661194280861752),(1345,9298276038363789492392),(1346,1116998273120780461),(1347,37783211921949166198521888),(1348,986406530055766216),(1349,2332704912893443004169322554933270),(1350,3039543),(1351,9298010295746184970396),(1352,1126002723596443802),(1353,37783396497499936803749944),(1354,1855518784631537696),(1355,19647258443769736931311642),(1356,7121280982050149761170),(1357,1918659564040838266886),(1358,8892393616199191724176),(1359,1670866251771428886),(1360,455612715245090992391564951686),(1361,136352327213111),(1362,8191291231259122057351),(1363,13651153631026661179442),(1364,4464580488031405129753),(1365,1116998270905163831),(1366,1687665),(1367,9298028310144627318940),(1368,132505379938511),(1369,1032517559593413686697973522491),(1370,11806461178466844147744),(1371,1589837195895308344),(1372,76170591772482038329360528),(1373,1139548159443116093),(1374,18136064262251954405949466),(1375,1117027414004408500),(1376,968387732693991562),(1377,12684992654),(1378,76473782579687914410311892),(1379,11585073225236054728730),(1380,1103514963975757970),(1381,106115490046121),(1382,1085497268072218825),(1383,75567014414489848808702132),(1384,9298248997517256466510),(1385,1085491220020134095),(1386,13873037025297109286968),(1387,9335178535359059861691),(1388,999919526081773703),(1389,83568722632727),(1390,9187491979034602627275),(1391,1040449725315760270),(1392,1013431426891849943),(1393,121510599164104),(1394,8191349782456284356758),(1395,1085485721589465289),(1396,134704738697416),(1397,123709622509772),(1398,968387729405624455),(1399,136904298930380),(1400,14020610977887054168124),(1401,1116998273120706712),(1402,1860102650755506235),(1403,9298280542513307254996),(1404,123709890977992),(1405,13872496542762007986201),(1406,9335178535360402260177),(1407,76473782584190413452181704),(1408,9187577558973267247304),(1409,1085491219147604166),(1410,12953493664),(1411,1135043461982617789),(1412,136355885326525),(1413,66801195268999683409158331),(1414,132506252378321),(1415,1094477526070509718),(1416,1013431976446238880),(1417,8892330562506007896262),(1418,1013431976714641568),(1419,76473782579687914410311897),(1420,977398780709625990),(1421,8191286722711960797323),(1422,8966117539351138853014),(1423,1126033512673812693),(1424,1139544861244612796),(1425,136905573990569),(1426,1292586425544015904),(1427,436899197539819542),(1428,1094495120403939478),(1429,1288077324331466777),(1430,1094498968359362743),(1431,828762948898070675),(1432,3394610777814538125334),(1433,37781330205426611501801486),(1434,8302034753246612430993),(1435,27506161805062804009533446),(1436,127007620407462),(1437,1292566082363932698),(1438,10551947485560401297437),(1439,5132066197314019215469570044534936),(1440,75566055071195379099353292),(1441,2066283061724913516558),(1442,11806479192865420607517),(1443,72543851211628798608523421),(1444,138554371711148),(1445,136905372786896),(1446,29319698144468883111936022),(1447,1139516820946133145),(1448,1121502422638207147),(1449,123709622419609),(1450,16174940265),(1451,113647919311233919278915609),(1452,1040430481446068370),(1453,1085495068109471917),(1454,1292586425275514912),(1455,3579064711049474424846),(1456,139104395854029),(1457,1288061931168702486),(1458,1126033512673747122),(1459,16309272763),(1460,85772108693537),(1461,1139544862452711644),(1462,8597119575042276073612),(1463,1040449725517127830),(1464,12765709902292852490266),(1465,29319845736440270149648410),(1466,2878034390303264292870),(1467,1099011914909311159),(1468,1292563883072307222),(1469,3579064711049474424854),(1470,3247018808627060539418),(1471,1085494518957400233),(1472,12987052816778052313120),(1473,869297544769020057),(1474,1855597951952060448),(1475,37222846517228019213326997614924824720),(1476,9187577559523492823249),(1477,29319661219450040407744537),(1478,1116992773347090489),(1479,13893034119),(1480,999913480378728583),(1481,8523377664984039940300),(1482,1085491219147604103),(1483,1013416031648391321),(1484,1544764912113598486),(1486,69521425946094587946287304),(1487,3579082725447983906830),(1488,12987485177736650776608),(1489,1121520017039089872),(1490,1562802403186180128),(1491,1288077325875019802),(1492,544755279439118145865691332752),(1493,37481017459623294560436276),(1494,9664208929),(1495,1121523315976634537),(1496,8929264587446643253417),(1497,8560329705974331457736),(1498,127008761307271),(1499,1121530463808970968),(1500,1139547611231781084),(1501,1130525566757953671),(1502,114857140314817161924935740),(1503,9224493566766748197045),(1504,1558296054712582203),(1505,36574286156395326617550880),(1506,15033958433),(1507,1121530461929537689),(1508,619043167846117597221704130699),(1509,1396163716999209010),(1510,73752592536779443454320793),(1511,1139544312226996437),(1512,1139544312227045589),(1513,12953518141),(1514,8892344075504785686688),(1515,9224241334399142174874),(1516,16175169641),(1517,1585381974309797920),(1518,1040450275608510671),(1519,1121528814205984976),(1520,1288072926284955665),(1521,101167352135815),(1522,1121530462130938039),(1523,8191336267808910180550),(1524,66497229585940075653529739),(1525,15090724729618744590346),(1526,1842040971433844776),(1527,9187573055923462799573),(1528,106114483224733),(1529,119861331779735),(1530,75566866831521262576779476),(1531,1013430876330533009),(1532,1013431975707648145),(1533,8043645193034236928064),(1534,1126034063570124883),(1535,68626466488985379665682959290887020570),(1536,1288079527045734425),(1537,12952510521),(1538,123155504037921),(1539,118209782145162),(1540,9187573055923462873301),(1541,4612208486017445355549),(1542,37783396492986990186438681),(1543,136902151184556),(1544,1292583676697788442),(1545,4665503920111680218673296354926792),(1546,569519521498007839193517621448),(1547,9335178535359059812509),(1548,12618009843415447429145),(1549,11409776786),(1550,4464503924086947323918),(1551,869296445190471852),(1552,6957492967278382196123699555794976),(1553,1896063275637334054),(1554,13651113095330674655303),(1555,927825091357057057),(1556,75566165751659821356662988),(1557,86749319824808420141703193),(1558,106115557032093),(1559,9335174027361318961352),(1560,75264524642109967228846280),(1561,999917878961684563),(1562,1558314196654506013),(1563,1126003273486254131),(1564,127008760471591),(1565,139103053611165),(1566,11806461196059701379097),(1567,73148203422957272563351750),(1568,1085494518957547718),(1569,1085494518957662409),(1570,132506990485703),(1571,16175169737),(1572,7626493056676983223126425174900808),(1573,1139544311555875029),(1574,1139544311555596466),(1575,132506654998729),(1576,130305953980587),(1577,116009685147786),(1578,37783211944482009621430304),(1579,4464548965583463874585),(1580,127008761258150),(1581,9187568539678377894089),(1582,240185758052304044438235242502),(1583,1089975025887764626),(1584,9224462010781151740043),(1585,3579082725447983906838),(1586,9224214311701463752858),(1587,1126003273486278795),(1588,118207768879242),(1589,1288061930967343126),(1590,8892344075504718610592),(1591,6369280803736230665563365718851643),(1592,76473708765689470978318541),(1593,1085491220020125856),(1594,8929224050653896777929),(1595,74962330121229603585056975),(1596,5071201630995395356439648268337290),(1597,5071201630995432272450195763609804),(1598,103916265373863),(1599,1094477526137757862),(1600,534854176828936409132123234440),(1601,139100906021032),(1602,121510733349021),(1603,5050916748228279694518374927663136),(1604,136902151209143),(1605,8929061901822569136274),(1606,710652844971044110869247524896),(1607,1121528812595183789),(1608,136903762043084),(1609,1121523315976560841),(1610,75264524642109967430238414),(1611,136903761952921),(1612,136902150979737),(1613,76171514204273961841959128),(1614,9298280542513911234761),(1615,103916265373864),(1616,1121523865061171353),(1617,11806479192865622130720),(1618,8966117539901095518355),(1619,11806479192865622065184),(1620,1139547610493149365),(1621,9335178535359059812533),(1622,1139547609687875765),(1623,436896997980028953),(1624,1135044011537080521),(1625,1126002723126460555),(1626,1121529912375042229),(1627,134706416558269),(1628,9335178530961013186717),(1629,1121498024323219628),(1630,1121523865061089449),(1631,1139547611365474472),(1632,1139514621654532253),(1633,9335178534808968667314),(1634,132505111470283),(1635,5050916748228279694518374927654944),(1636,9335178535360200933549),(1637,10551947470167238508569),(1638,9224358438986180673678),(1639,1121530462130856089),(1640,9224466514930870706330),(1641,1121529911972421813),(1642,6383294111765278867592),(1643,5132066197314388150353245138157755),(1644,9335178535360469106861),(1645,1044962122311327951),(1646,69521425959608685430431946),(1647,9335178535360133800145),(1648,75566792963476325886714061),(1649,133056410730662),(1650,932325396946477190),(1651,1139547611365736648),(1652,619043167846122103570580496589),(1653,9224218816399394660499),(1654,15090724729618744713230),(1655,1126034609567867034),(1656,75566055066682432951656587),(1657,8191291231262612177035),(1658,9224466535823470682259),(1659,86446682307337513307734038),(1660,14020088512500852293692),(1661,139101174472872),(1662,8265136760399987286172),(1663,1842034374364004401),(1664,157240564908046),(1665,93696068076206599713513494),(1666,1288077325875019790),(1667,36272091640008665385730100),(1668,121510599155912),(1669,8966117537701804040339),(1670,9224493566767822184658),(1671,1085495067505434827),(1672,9187564043225576104141),(1673,136905372598473),(1674,1121528812595175628),(1675,9335137992516851917007),(1676,9150634522432981614804),(1677,1585329197751664657),(1678,851282596369686674),(1679,12282306699),(1680,1085481872359006368),(1681,1094477525197996179),(1682,121510196502728),(1683,8302034753246746378385),(1684,12987052816778589241376),(1685,9187564043226314367183),(1686,544759813907237043329574289551),(1687,1040455772629557383),(1688,1089990971155439762),(1689,1040450275608486035),(1690,1040449725315375251),(1691,9150666051479267909830),(1692,76473782579687914745856205),(1693,1139543212782157992),(1694,1121523315305160857),(1695,130306356682952),(1696,5132063722038993922369994127515820),(1697,12618090910408166268950),(1698,12618090910408166268998),(1699,117657945710681),(1700,999918978607997129),(1701,309521584070535900715876286496),(1702,75566829690313690879967366),(1703,34759975017706602023297038),(1704,1288077324331458574),(1705,16980361403),(1706,1139547609419415733),(1707,76473782584192613549408465),(1708,9335174021314206367904),(1709,2066283061724913541134),(1710,9335178534809304006837),(1711,8892375600151817486536),(1712,1396163716999208998),(1713,1121528813870399686),(1714,9261387048867457597652),(1715,1121523865061171369),(1716,9335137992516986142927),(1717,626473226929692370600772370637),(1718,623997044361322215168565248160),(1719,76171514217785310546690228),(1720,76171514204269013099806900),(1721,626473226671365895974800777425),(1722,12765561280206010277917),(1723,8191327264457945694343),(1724,14020088505352482938909),(1725,851283145454321821),(1726,103916399558813),(1727,224854087524358),(1728,11806479223652350337056),(1729,114859759342597481028821024),(1730,123709890822301),(1731,8302034751047790559389),(1732,11806208973589042167833),(1733,1126002723327918234),(1734,29319808829438023770046493),(1735,1126033512673779925),(1736,11141259399),(1737,3579078226249557434385),(1738,8302021239699354034383),(1739,13872514559911175979096),(1740,8966158070098450620623),(1741,999912930287337611),(1742,981904030141407378),(1743,8302021240799134081227),(1744,1544788004408262721),(1745,127558852821161),(1746,106114214789273),(1747,106115020071065),(1748,1094478076094660755),(1749,8117409665079062012051),(1750,8117414157133615882380),(1751,1049465169229701254),(1752,1121529913046163637),(1753,15503540393),(1754,1126003273486385299),(1755,544755278406032920444406988938),(1756,1288079523354746894),(1757,1040448076048335047),(1758,9335052420824927109274),(1759,10200997911),(1760,113809252540554),(1761,13892731023),(1762,8191327264457341853834),(1763,571996609764109550677930729494),(1764,1008911879848591393),(1765,1117025214578606253),(1766,8265082710607321956496),(1767,9261233907786281304210),(1768,98416425255046),(1769,75566829861463123251609746),(1770,130304208887976),(1771,1094498968963571890),(1772,73450582456316567458594962),(1773,127005942538390),(1774,67103463608387038451679386),(1775,1135009371148263485),(1776,132506721820843),(1777,13624262795),(1778,1040449725517127703),(1779,136349642858551),(1780,11806208973588706598929),(1781,1040450824424702118),(1782,1040455773166624934),(1783,1040449725651321031),(1784,16980533470),(1785,626473226745148367570164220060),(1786,111829918476942290041921591),(1787,594278926894230729243063615630),(1788,11437499272096421175334),(1789,1049460773398061206),(1790,1441257437901815840),(1791,127008760782983),(1792,15532721526545035624504),(1793,981902930159935638),(1794,1085489569880154254),(1795,1121528813870399654),(1796,68010268703105896915665053),(1797,8302034751047723122845),(1798,1139533315029967005),(1799,9335092956520846581959),(1800,75263934305763913543311520),(1801,1859699),(1802,1049465171377447046),(1803,1035947225669755014),(1804,9335174031210079281335),(1805,1121528814205796553),(1806,1540279456911474743),(1807,8264843975289668640829),(1808,123158188392481),(1809,927843788289327131),(1810,12987070831177165439005),(1811,3209985700644520198158),(1812,1040437629278412960),(1813,8523391177432659263695),(1814,102816418193576),(1815,137451571470506),(1816,137451571470509),(1817,100617260572807),(1818,36574286124867380446691360),(1819,1126002723126616218),(1820,8523413693231168536710),(1821,1126002723596443818),(1822,1126002723596370090),(1823,127008760193063),(1824,626473226671194738295756398762),(1825,995413179554291858),(1826,1139547061341700269),(1827,1126002722790916238),(1828,9224214308952416141454),(1829,136901614207129),(1830,1080977166776803345),(1831,1135026963334570077),(1832,9335065932723656450247),(1833,6899906536868456636566),(1834,7140032177226632345236223594078240),(1835,9150449851754151936057),(1836,132506722246868),(1837,1094492919300546707),(1838,8265123232005697019962),(1839,8302034752697594937544),(1840,118209782366343),(1841,75264155684704447117074579),(1842,619043166591594869076782170258),(1843,106115288719532),(1844,119860459298951),(1846,1139547611231781052),(1847,56826413423925238221193367),(1848,869297544769216672),(1849,9335147007962846298293),(1850,995390085313699978),(1851,8458383848191200402402953375744026),(1853,136902151053472),(1854,1099011912359174291),(1855,9335151511560124850348),(1856,1013432525933666450),(1857,67103352950441142543122578),(1858,15503843463),(1859,15503999111),(1860,11342585991),(1861,1237127),(1862,15503655095),(1863,12349530278),(1864,9335178530960275210428),(1865,9187577558973266985127),(1866,623997044361407791257462669479),(1867,1008923428546789520),(1868,12987016787981905813536),(1869,1040433780048076966),(1870,12483764393),(1871,139101174456504),(1872,1085494518890528969),(1873,132506655137993),(1874,136905372827879),(1875,1139547610761617589),(1876,123155772473377),(1877,9335174027362191507637),(1878,132505379938449),(1879,113811803005094),(1880,8191345281055680061597),(1881,9335178535359059763357),(1882,1117024664621359272),(1883,131957033476281),(1884,136904701657257),(1885,123708951314577),(1886,5091454329735835829346296296702086),(1887,9335151509361906786461),(1888,9150422813659485626426),(1889,9150404799260976144438),(1890,106114147680413),(1892,1121523865061171383),(1893,1008923974476701785),(1894,1117015863091470423),(1895,1121502422637977753),(1896,106115154387104),(1897,1080981022584717456),(1898,1117015867252736089),(1899,7896134288640320413774),(1900,1103483076057931942),(1901,968374537145213066),(1903,123155503587415),(1904,123159664853081),(1905,139101174431917),(1906,1139516820946321576),(1907,1360011),(1908,52292240525000991210324102),(1909,76473561182720885484126380),(1910,1117025211692540064),(1912,5132068666241372136679530912972944),(1913,8892344075503443116185),(1914,126458871267424),(1915,15637749902),(1916,8191336267258751205514),(1917,1135044011469668521),(1918,1288059731944095769),(1919,79171347423311),(1920,124806650757287),(1921,138552290541671),(1922,1121528814205788361),(1923,68010268698602847581364384),(1924,8302034750498034778272),(1925,65288783476248604570755208),(1926,1139545409590984885),(1927,1008925627905581208),(1928,106114214731921),(1929,138555177181353),(1930,118211460325515),(1931,131957301805227),(1932,2877773149089082458118),(1933,8929061901821495361671),(1934,102266997997740),(1935,9224371956378910826579),(1936,128105185640590),(1937,9150454358654328348824),(1938,128106460790951),(1939,139101174423733),(1940,1139516820879147176),(1941,9298086833846011830353),(1942,7600761199081552486428),(1943,15906324646),(1944,130305752514731),(1945,1085495064350826639),(1946,106115154313373),(1947,309521584070553915114385768480),(1948,8523413690482456576143),(1949,309521584070553915114117136413),(1950,1117025214578221223),(1951,12483657894),(1952,136901614297260),(1953,9187577558970179969191),(1954,36890296136796300583487281444680253466),(1956,9150666051479267508390),(1957,8486484144393913065499),(1958,986402681496584334),(1959,1121523863249158325),(1960,113809252540550),(1961,131955221250102),(1962,846824135148410040490903928854),(1963,9298122849998177460310),(1964,11437733490063571353655),(1965,74962440810696296556298390),(1966,981870491076845706),(1967,113260838969488),(1968,132505111314598),(1969,4612208486017445404701),(1971,9224385467731911721114),(1972,8892272009660383592600),(1973,130302598029450),(1974,842259452384067718),(1975,968375087236792473),(1976,1094478076094898346),(1977,9335178533709792370861),(1978,76171477315259724081848489),(1979,76473782579687914745594029),(1980,131956831944768),(1981,9150666051479267631272),(1982,842273747646120104),(1983,1135041812513841332),(1984,9150566931049000927325),(1985,12618090910408166268953),(1986,224852074258438),(1987,8191345281055143190685),(1988,6899906541816393212058),(1989,6936818042713054355603),(1990,7084387477404552478753),(1991,1139544861982556347),(1992,76473708765686720051503284),(1993,1288061932712206361),(1994,103367622207080622914215958),(1995,1044959922549473415),(1996,1126002723126616203),(1997,100616723611783),(1998,828762948696760467),(1999,968375087236792467),(2000,127005942538418),(2001,8523238036351483216022),(2002,16309248215),(2003,16778977487),(2004,9298280542513306992820),(2005,123708011643033),(2006,123708011520153),(2007,11437499272096421175318),(2008,1139513522210095258),(2009,1004423126850265222),(2010,8523368657784717525126),(2011,616567892008974100318041473176),(2012,1139544860909068476),(2013,101167352062102),(2014,100616656593046),(2015,1126003273486409875),(2016,122609975640142),(2017,828762948898177171),(2018,119857236893723),(2019,10552519480646496944142),(2021,3039519),(2022,10469466139),(2023,1139547611231748280),(2024,5050916748232006472816148891484312),(2025,102266125475975),(2026,9335174030110970618072),(2027,1139544861982597307),(2028,123154966257689),(2029,1035927981128769670),(2030,1035927981464371334),(2031,837755298705260571),(2032,352295),(2033,626472924513770026206316077244),(2034,1396215943801389078),(2035,963872585039691799),(2036,1441187618913443865),(2037,1094498969097773234),(2038,968358042658816138),(2039,1121523315305357481),(2040,1135043461982863577),(2042,1135044011470151852),(2043,126449676312647),(2044,1013431426757140633),(2045,1035911484024561697),(2046,9224218816401475297450),(2047,1099011913835569335),(2048,130307631538349),(2049,1824026575072108616),(2050,1837537373954220104),(2051,6863017558368784269427),(2052,9224218816401206624403),(2053,157240296472602),(2054,8523413693231168536719),(2055,37782510950181810334679046),(2056,9298163401634934923350),(2057,13892894855),(2058,534854175943384603354314457224),(2060,4132561611054912176177),(2061,213858971246598),(2062,1121530463808970936),(2063,9298280541963551563947),(2064,1013428677307007121),(2065,1013431972486389905),(2066,16779010255),(2067,75566829861467523177136274),(2068,1896107256035295254),(2069,9187573055923462873297),(2070,1359887),(2071,1121528813870391503),(2072,1121529912375124149),(2073,213858702778378),(2074,106115490029747),(2075,12953493683),(2076,1139548160852861085),(2077,1040455773703495846),(2078,1085459878837821574),(2079,132506990682324),(2080,19647258443769736394440730),(2081,1049465169229701263),(2082,136904835883177),(2083,8302034753247350784207),(2084,12765583798204147130397),(2085,9224385467731911786650),(2086,136905372737737),(2087,234214121544155146),(2088,9187564039927511089312),(2089,68010268667061703579771020),(2090,1013431976714248337),(2091,1139547611231649980),(2092,11843327642267988451354),(2093,13023919262985399754778),(2094,1085495617529675945),(2095,1950108670390173710),(2096,1414180314800414770),(2097,8892344075504517251232),(2098,1121528812863299737),(2099,9187347838004714799261),(2100,8929174493463661822102),(2101,9187491980133442781341),(2102,9187491980683265704093),(2103,9335174032310597722319),(2104,7504798598752878630140239046606888),(2105,1085497268072161446),(2106,950361788171845811),(2107,9335178534809304211644),(2108,132505983983824),(2109,1013431976714698841),(2110,2029376059480614297610),(2111,132506722246863),(2112,9335065933273479315616),(2113,1121528812594897041),(2114,623997044361407791257462661287),(2115,122609573945510),(2116,1139548160517415093),(2117,1139548160853377212),(2119,7969822186296535220247),(2120,132506654941329),(2121,103916131229862),(2122,1089973376754573481),(2123,9187491980684071370912),(2124,1966310),(2125,11806461178467179749408),(2126,9150404801458388541468),(2127,136345952133207),(2128,111830250545370408986271794),(2129,9298276025712023183453),(2130,10588994101595125514272),(2131,1445703312832987150),(2132,13651113095329869389874),(2133,3579064711049474392078),(2134,12349530247),(2135,1004406083547275403),(2136,136905372598478),(2137,100063678832697),(2138,176473763954702),(2139,319503),(2140,12214525975),(2141,284755528844466903997535723542),(2143,11806208971389213605905),(2144,3209985700644520198170),(2145,819740899927097367),(2146,37782510891613025684635670),(2147,1860035030454779959),(2148,1121528813870096557),(2149,1135029709966098510),(2151,113810863341703),(2152,1292624905967648790),(2153,1288108114348269600),(2154,1589820698388570126),(2155,12987052816778924843040),(2156,10552240221737351307296),(2157,1080977169931051089),(2158,138548934877277),(2159,1049431081818857606),(2160,1121523314097201318),(2161,136343804387383),(2162,8228243255208392794269),(2163,86447494243346117275418638),(2164,75264635291046463315312792),(2165,309519770017737215563647942678),(2166,12550774926),(2167,1966159),(2168,1966286),(2169,83567246254135),(2170,139104933027954),(2171,1139547609419391129),(2172,14966972506),(2173,37480131907820816024797212),(2174,626473226929701381098629152980),(2175,3579078226250094272541),(2176,9335174031209408135340),(2177,139104395853997),(2178,12618469225971206258775),(2179,299610809242086470554723893254),(2180,1544782504635138062),(2181,9335137991417541386413),(2182,9150404794861318774800),(2183,9298140877039728304144),(2184,8265136755452319170704),(2185,981870491076804751),(2186,1080983767806246939),(2187,569517707998579937309006938246),(2188,1562799100624347150),(2189,85766269542459),(2190,9335174016363048272025),(2191,626473226929692370600772370585),(2192,136354877866097),(2193,1121528813870317752),(2194,981902378725490711),(2195,1445703312900284454),(2196,1121498023584923801),(2197,10469728283),(2198,76472675437228434505547921),(2199,119857237680263),(2200,119859250946183),(2201,1139547609419653304),(2202,1121529912375025817),(2203,66196547657538609962229900),(2204,76472675473257231524511897),(2205,14967038030),(2206,132506654998697),(2207,4929185149990771092706637930447001),(2208,62870046285209169762017416),(2209,127008761127081),(2210,113643491624268673533354039),(2211,131947905556559),(2212,62266653421680964301078556),(2213,9150512902143969075257),(2214,13873036977466138828856),(2215,138554640236733),(2216,138553095626845),(2217,73753441132048326315155638),(2218,73753441132048326315131060),(2219,9187573055923462537397),(2220,626473226708308927564465266858),(2221,105563586043937),(2223,9335174030110903369933),(2224,1085495066498539680),(2225,837755299107913761),(2226,9335178534260957520045),(2227,1288061931168702478),(2228,106111194562672),(2229,79172421296209),(2230,9664471073),(2231,106114416181408),(2232,106115489800337),(2233,1094498969231794357),(2235,136353803935833),(2236,106115221364881),(2237,1288082823701569558),(2238,106115154411680),(2239,828762948696744074),(2240,10469777441),(2241,132506990534861),(2242,1032517555239932545706618224699),(2243,9150566962938663632993),(2244,5132068675008150598438717417259160),(2245,105563317608481),(2246,85772108308513),(2247,9150512885652569923662),(2248,1117012566838542363),(2249,871584748658467005220858331168),(2250,1139547609419407541),(2251,12987642854850899410976),(2252,9298275989428407902297),(2253,1004415972641783886),(2254,9150589446846235230297),(2255,708163969013839111175342243872),(2256,9298086840441269624910),(2257,871585957584250565214088134688),(2258,12987642788330043277344),(2259,7140032177226189380179673486155808),(2260,9298122867041077305433),(2261,10201260055),(2262,8892393606850322595992),(2263,1121502421430018193),(2265,8892371094903124000975),(2267,34759975017706603835293718),(2268,14899962043),(2270,8928908745346887721017),(2271,127006546518185),(2272,9298167940976811344081),(2273,106114483200145),(2274,869293695404581009),(2275,9150593986187239162008),(2276,67103500542408132071235723),(2277,1085494517749571751),(2278,623996741465626865880520867872),(2279,12885696545),(2280,74055635715979087561023695),(2281,8523395679932774998166),(2282,8523373161384681005198),(2283,138554640228521),(2284,119310837670039),(2285,869289297358069913),(2286,106115221364752),(2287,981886983817609243),(2291,76171477058537498595827762),(2292,10552519480646496944150),(2293,8855401009271242760281),(2294,616564568016516616730908983448),(2295,106115557072924),(2297,50780788066544879878111366),(2298,119857237205085),(2299,626472622208528145703354466485),(2300,1950091627960090650),(2301,138546586230899),(2302,9335065933273680707744),(2303,10551929455767185498137),(2304,1080949682677350433),(2305,869297544702107808),(2306,67103500542411981100499098),(2307,557140121178963533485944602778),(2308,981868291314892833),(2309,8892344075504718184601),(2310,128105588293801),(2311,8302034746649475285145),(2312,75564800543959785386868890),(2313,708174245916458613843268861984),(2314,123153423212631),(2315,9298167937122211668057),(2316,101167352135849),(2317,12987070831177367224352),(2318,102266863714473),(2319,102266863780012),(2320,8191300207120281772121),(2322,106115221528733),(2324,8966117539901095993546),(2325,1414163272303001629),(2326,1414199006430904349),(2327,1089956881932107809),(2329,702640712008826895),(2331,106115154313369),(2332,1085494518890528972),(2333,1085494518890602715),(2334,1884239),(2335,1884366),(2340,1950136708004012058)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x224a4cec1bd1119 0x31c2594b9b837a 0x250c1ed835d066a 0x1fac42088d502d2) (w 0x1fec3e087790e96 0x2f142ee88030ff2 0x41e2259c5d51206 0x2c42ea85bd085e)) (q (w 0x1be03784ed0dfe 0x43c2058c0871325 0xbc46e3406f80de 0x39e62e487329cd7) (w 0x42449f4ec780de 0xeec2de493f9fd2 0x1bc3994edd8772 0x1fec4208af09ddf))) (q (q (w 0x216c1ae846f0bbe 0x2bc67e088ff119e 0x2acc7a3c7bb1945 0x2f827b2c8e32296) (w 0x243c4308ab30ee2 0x8547b04fc182d2 0x2d2c7e08f651f93 0x3bbc578923f11aa)) (q (w 0x1bc2c18ab91c42 0x29f2578cec7065a 0x3d963198bef2106 0x249c55982ef1e8d) (w 0x4102559c90f1156 0x854173826b0472 0x48fc5598f479d1a 0x23545e2816906ba)))) (q (q (q (w 0x2bc491f8f651206 0x2f82559cec700de 0x2ef2578c46f0f3a 0x10bc4164bbd85ce) (w 0x232c33488d2905b 0x2d2c5f791c09ecb 0x2ae47e483289f83 0x2fc491291c303ba)) (q (w 0x13cc35690370402 0x20b47e085bd09ce 0x3f062e0923f23ae 0x3fce00380d9222d) (w 0xcb4559806f1f81 0x190465e4ab39d8e 0x43c45598928997b 0x3f0657888609567))) (q (q (w 0x206280bc4c7053d 0xc447b7481981b2 0x1dc43d689eca083 0x10bc21b8b6ca11b) (w 0x1bdc30b86a8886f 0x243c0b48fc096db 0x405a7e0c1b703c2 0x1bec35486ab062a)) (q (w 0x794836501797ca 0x72c5d28bc0a17b 0x12ce259890e974b 0x12ca866c1cb121d) (w 0x1474345858309f6 0x445e5598eef0bca 0x369c5f88da50401 0x445c8bac1dd22bb))))) (q (q (q (q (w 0x179476e85c10aae 0x3b7655984ed1dde 0x19fc30286ef0d51 0x1a2c25951179696) (w 0xebc8e18c0e8967 0x27b43e6835510c2 0x200c3fd874b02d2 0x3f04491846d0bb2)) (q (w 0x239c2e08903121e 0x16f421a91170966 0x1474282893709da 0x179476e84fb0b06) (w 0x24a40378ab31dde 0x17666ba88928967 0x17f24f6c4970bf9 0x215a559c49703d2))) (q (q (w 0x243a76ec8cb038e 0x456c4874fc1a316 0x456e74688aaa22f 0x1ee41d182e705de) (w 0x20b41df84f317fe 0x249c430835b2122 0x243c4738af11126 0x1bc0b4858311aa)) (q (w 0x46c691f90f10b92 0x22a4f8c9f1035d 0x25e42ef8753013a 0x1de43fc8003074e) (w 0x1fcc3f580490f82 0x129426383db0016 0x41408781130a2e 0x452c450821713e2)))) (q (q (q (w 0x189c51e820302d2 0x46d431a90f0a36b 0x48fc2e488e3079e 0x12cc2c188cb1876) (w 0x30ea8daceef2362 0x5a457888612122 0x46d48d884b321e2 0x160c77785c9121e)) (q (w 0x424487851b1a47e 0x52a8dac5c91c42 0x48fa8ddc0ed0236 0x445c2598c3b236a) (w 0x240c77785c92362 0x33f61dc8cfca363 0x200a8dac2f50e79 0x2ffc54a51c1a3f2))) (q (q (w 0x2344447816906b6 0x26a254ad11711fe 0x9aa4d4c50f1032 0xaf41cb91e1932e) (w 0x185c28b84e71be6 0x478e2e491530c32 0x233a5b6cb6d0a2d 0x1f043f583a307b6)) (q (w 0x436c2ef88030ff2 0x16fc6f98355086e 0x7cc5b684a509ce 0x18cc54a91e30622) (w 0x1b1437b806f0b06 0xcb450789a905ce 0x16fa0f9c5c9222e 0x2a566258437905a)))))) (q (q (q (q (q (w 0x33f40f986051602 0x8020f9c5c90d8a 0x454c16a82b523c2 0x30ec31c86050d56) (w 0x2c8c196806f03e6 0x46c436286f7141e 0x12ca0f9ceef0966 0x7b44f651539be2)) (q (w 0x1874797868093db 0xa7c06c85170c2e 0x16fc58f8cc3206e 0xcb403785c9105a) (w 0x374c7f986b0853f 0xcb4037829f0c0a 0x10da14fc5c919fa 0x12cc0f9829f09ce))) (q (q (w 0x80214fd1530b92 0xa7c87844379e22 0x1ab457a87f8853f 0x1b3481b890f2326) (w 0x8040db81e103ba 0xeb481c83b11d3a 0x454c2e4806f0b06 0x12cc0f9829f0722)) (q (w 0xec214fc903065a 0xa7c878461d836e 0x292c7488f60853f 0x46fc10a8cfb0402) (w 0x20b42df8b1f0c0a 0x1bc2e48cfd1e4e 0x7cc87884b3065a 0x80257ac29f22a6)))) (q (q (q (w 0x2b2c7938dd3a072 0x2bd4037829f0722 0xa7e87884b303e6 0x145a57ac1e10761) (w 0xefc27385131352 0x181421a86390c2e 0x2c8c80b8cfb1cda 0xa7c3628a0f0dee)) (q (w 0x12cc196806f03e6 0xa7e29b89d683e7 0x43c4259c93720f1 0x57c5ff41f383e6) (w 0x185e33389048a6f 0x26a60378e790b81 0x21ca5ffcb9b11a9 0x7cc4604cfb85f6))) (q (q (w 0x405e61a88929fe7 0x48e283cc15d1df9 0x38b22d8c5b10b6a 0x43941a88e2d852a) (w 0x23040cb819b0e66 0x2ae434386370337 0x66e8eb819aa1cb 0x66a6a6cc671a99)) (q (w 0x66e4d481f300de 0x23b472a918f156d 0x52c010826ea2a7 0x6640058217023e) (w 0xd3a08fc17302de 0x45220ccc3511c5a 0x454c08f81990706 0x61c037862b0c6e))))) (q (q (q (q (w 0x38b685b81b2823f 0x45263bc87a105a2 0x395443788030212 0x452c08f8686a2a7) (w 0x47e4d485b11572 0xe9c0d9827320f9 0x1de44208d83217e 0x59c40187fb0f82)) (q (w 0x11bc0438af10bbe 0x249c43088ab05de 0x253434186eca0fb 0x14fc8d184350ffa) (w 0x228408f91530a3a 0x243c83e88ed2296 0x66c7f9858311aa 0x47e4d485b11572))) (q (q (w 0x2c57982431c79 0xb9463f81230242 0x66e14c82151cc2 0x3fcc0cd811f1251) (w 0x16c455c8b4b00de 0x85c6c8411f9352 0x2c26386ac8337 0x83c6d98ee70672)) (q (w 0xe0c1bf8b090402 0x2d2475289c31a9a 0x66c4e18d4d0706 0x26a47f9811f0d07) (w 0x1a0c710411f80de 0x26a42d88ff3023e 0x2c3a08fc90300de 0x3db22d8c219024a)))) (q (q (q (w 0x1a0e7b88cd100d2 0x2fc208fc11f247d 0x475c10091c321ca 0x2c7c3568605206e) (w 0x20b42de84e709e6 0x7cc03787330b92 0x353208fc9a9023e 0x43c22decc671eda)) (q (w 0x83c870411f823e 0xf5c10b86289353 0x31fe75c82009573 0xa647a0821105bd) (w 0x35360ee83268423 0x36461d183551c5d 0x13cc6698b231f6d 0x43c62e4e3d89ce))) (q (q (w 0x36e423585df0226 0x1efc49d87ff035e 0x9f2235c15d0f72 0xda466c8201043a) (w 0xe9c1d1835506da 0x243c0ae8af108d6 0x13542798cc3052a 0x160c336882d0b7e)) (q (w 0x2354493889305de 0x3fcc08f911700de 0x25fa235c8e71d8e 0x41428b83d71dce) (w 0x1e644c282cf0406 0x9fc48482ef0f72 0x253431884dc98bb 0x177c4aa87fd0a5a))))))) (q (q (q (q (q (q (w 0x203c41584670d82 0x87431b87450d0e 0xdb41b48cd90402 0xa5462e83a306aa) (w 0x139c2798cc309da 0xbbc41685bf09aa 0x223448488cf11fe 0x160c336911708d6)) (q (w 0x47c386806f0d16 0xdb63048ec71fe6 0x9d413c83690e79 0x1f0481983a70746) (w 0x318c4cf88030112 0x248c0ae846d1d32 0x249c177890f1126 0x6c2235d11711aa))) (q (q (w 0xa2c0aa8985216e 0x1e4400580bb1b52 0x38bc39e819b0486 0x9e41aa836910b6) (w 0xe9c1d1827b04ea 0x200c3e087790f42 0x241447f82ef1d32 0x1a2c4468909119e)) (q (w 0xdb4473846b222e 0x3fcc0f9806f0b06 0x2a520f9c8ab1d8e 0x3b1c08f81f30c0a) (w 0x239c235861683e7 0x22ac2c18ec703e6 0x9d60e5891483e7 0x80411e8a4b22b1)))) (q (q (q (w 0x3e5c31a863d1ce6 0xe1c2de82171572 0xda67778c3b247e 0x1bc7f981f3023e) (w 0x21e42f188aa83e7 0x177c487436d924e 0x1a1c055826e88d7 0xa5410086370456)) (q (w 0x7c441685bf1986 0xdf41d6832900de 0x11b62e4837d0762 0x9bc1a780811a01) (w 0xc9c121822b12fe 0x6dc74f8e2f0336 0x200c3bc837d0762 0x243c0db81f11282))) (q (q (w 0x160c2368e730762 0x3fcc0f9837d00de 0x11b677785c9023e 0x1ae4487914706d9) (w 0xec421786b3036e 0x239c62585bf1be6 0xdf42c1846d0c0a 0x1bc08f8ff303e6)) (q (w 0xdb677785c919fa 0xdb474f8e3113b5 0x47c7f981f306fa 0x1bc7f9836900de) (w 0x13b471e41f3823e 0x1aa44d4860486d3 0x80459185050a12 0xda46f98381070a))))) (q (q (q (q (w 0xda62e486c500de 0xdb610083851c61 0xda42a090f71646 0x1b147f9806f1dde) (w 0x37ea1b4c11f03e6 0x17244eb912f024e 0x2db4897812688db 0x33f46f98b0109ce)) (q (w 0x37540968db508da 0x1bdc5918315063a 0x3f5c21a8c91141e 0x1bc1b485db06fa) (w 0x47c0f986c51fe6 0x18fc78b8e2e825b 0x1b141c38c910dee 0x16dc66b8c3b0b76))) (q (q (w 0x7cc09685bb0b72 0x4b608f806f1fe6 0x2c24668883d1ee1 0x3dc20f9ccf516ee) (w 0x2c3a1b4ccd100d2 0x9a610a8269180e 0x1bc134860503e5 0x7ce0968ff3023e)) (q (w 0x7cc1c38e610d05 0x47c0378ff30532 0x84410041f3825a 0x2c1b48381070a) (w 0x1b147ff84c70b62 0x9a65f982e08423 0x3fcc70c82110c09 0x1bc08f812d03e6)))) (q (q (q (w 0x47e56888ec80df 0x4b6224843d173d 0x1fe40d884430bbd 0x15943f987eb0ef2) (w 0x3b6c172412d825a 0xb9c13f8a9683e7 0x84610a8ddb05ca 0x407431986571add)) (q (w 0x9c7cd43699d4a 0x2e742168c12887b 0x2bba236c4890d0a 0x1fb42b244dd9ad6) (w 0x35c43208d668a0b 0x176c0fe86410636 0x122456e8cdc8637 0x246a284c5c70a72))) (q (q (w 0x1a122d8c7e90102 0x9a435745bb84c6 0x178e15e910084d3 0x140a31ecff70a05) (w 0x41344eb46c193ea 0x237c71388a0901f 0x23d471388a89057 0x246e7138868907b)) (q (w 0x86a4a0c1e517e1 0x2be45694a958052 0x2a5e826902f0a12 0x2b46135904304d9) (w 0x2c060d789431fbd 0x1c0c1be831514e9 0x303c74f4b099d3e 0x6ca584cb09047a)))))) (q (q (q (q (q (w 0x32b44944b6d810e 0x2e7e20589d096ef 0x3dfa609c7031c81 0x312e5db91230582) (w 0x2eba03bc0770345 0xb041904c5d8c0e 0x33d6247915e99af 0x25e4680c93d1945)) (q (w 0x35be3dc8ca69acf 0x26926b8c2e71d19 0x3b6437d4dfb8c0e 0x181c71c4e19860a) (w 0x42d46f44e3d8336 0xa3c7cf4e4182b6 0x29760918a5c851f 0x4962e881251aed))) (q (q (w 0x1bf437d863f12c9 0x35de13281a892cb 0x4072730c2971f15 0x4a274fc3051db2) (w 0x1f12763c0050012 0x1f12065c4d90196 0x2dba270c4e1017e 0x1b445db4ed9898a)) (q (w 0x3bbe2e891d29db7 0x41c09a80bf035d 0x23e0479140817f 0x1ec0d181410171) (w 0x5061fe8046820f 0x17fa7b6c0190195 0x9ba7c5c1e916a6 0x308c3b94f9788b6)))) (q (q (q (w 0xe8c10f8bec9847 0x350c4674bed874e 0x3e7e2528ffe9f37 0xd4a7dbd0cf1ea1) (w 0x21b214bc29701ae 0x3f7e42a8fd78382 0x39827f9ca7708c9 0x27e457d4e618706)) (q (w 0x3e7a7fbcf950d6a 0x8543144f9f8d66 0xb8412d8c7ca05f 0xa64587847b19a2) (w 0x1ad457d4c7d8e0e 0x41f618182e0a09b 0x6d285bc1790ba5 0x38fc28150bf8d82))) (q (q (w 0x38fe3a389f305a6 0x2432870c6410d01 0x43961e083c50c4e 0xa14880c15b2181) (w 0x451e14290c0a283 0x13727eac6411fa9 0x1cc47ea85e50bd6 0x3f563f38d4489bb)) (q (w 0x1caa8a9c4ab0acd 0x98405c5159857a 0x20d641a8df484c3 0x9b28afc7ed0acd) (w 0x383c5f34de19bc2 0x38ee71d8a749c1f 0x1a1c32a863f1829 0x1c7a60ac6851696))))) (q (q (q (q (w 0x2e9a38fcf050c7e 0x457c59e51a3938e 0x1c7c50051b182ba 0x46fe37f86a88e3f) (w 0x324470b8e6919b9 0xfec37c4cdd97ce 0x39a63808b409c2f 0x263639786ef1319)) (q (w 0xcd28e9c0091b6d 0x395a127c257049e 0x16cc69c4257971a 0x43f637f90fc9caf) (w 0x17e255ec2851579 0x42028f0c5b703c6 0x9cc3a2481d903a 0x32e632b8cb8a103))) (q (q (w 0x31763208a3318b9 0x195c75f86d12105 0x80436986f6a3c7 0x457c4bc51e58cfa) (w 0x2ac45a551f182d2 0x32fa76dcedb11ce 0x19fc37b86570f2a 0x32fc3208d3a997f)) (q (w 0x44bc73251f98d0a 0x28c2911c703000e 0x249448188f7145a 0x55404081b30ee2) (w 0xd3c1378871039a 0x86c39987030ba2 0x37cc3028feb2446 0x160c38f8c3b13ae)))) (q (q (q (w 0x190431f8703195a 0xaf415a90f7197e 0x47e436986fb060a 0x190410d8f610e3f) (w 0x47e436986fb060a 0x2b4465f4df3997e 0x91436986fb060a 0x1c7e8fc81ff0e3e)) (q (w 0x1c7a65fca011f71 0x1c7e76d8df3000a 0x37ce3df87ff08d5 0x3a4422b8ac30401) (w 0x2c8c37d8b892112 0x12143988ab10da2 0x1d405e8b749f73 0x6445e080150106))) (q (q (w 0x22f45808db90326 0x23fc447885d14ae 0x1d9c3ff85df1906 0x1eec3df893b0fd6) (w 0x388446a83a30f72 0x12142338c2f06aa 0x1c7c246848908fe 0x2dd632b91e4817b)) (q (w 0x1c7c5ba8cc10179 0xb9c8998ab0817b 0x223a05ec71f017a 0x2dd646888bd1036) (w 0x37f4660d11b11a9 0x1bec6f982e71182 0x2ac474886d10e06 0x388424284670cae)))))))) (q (q (q (q (q (q (q (w 0x37ce100848d0912 0x2ac461d86d11fc5 0x2f46f98dfd890a 0x1b4459140bd8e3e) (w 0x2f638f80bd1562 0x1bea6f9cb011175 0x37ca88dc6d3057a 0x2e247534df3a3d2)) (q (w 0x200c3bc86d31be6 0x21c2753c4670bbe 0x243a8f2c10515ca 0xc5c18291e51d4e) (w 0x32fc7f186fb09ce 0x1b4c558911b1bfa 0x12247108485017a 0x2f638f8fb9091a))) (q (q (w 0x229c43a8a57127d 0x2b4437b4dfd91a2 0xaf4591820104b6 0x160c8378fe30df6) (w 0x2dd41d18bfa9d4f 0x3f1c0408ac297f7 0x39745fd87b91276 0x1c9c3818201072a)) (q (w 0x3a9c65e8b89185e 0x1224710847f090a 0xaf41738355091a 0x160c8378fe30df6) (w 0x2f638f8edb017a 0x70c49f471f91ce 0x2e262e588e6927f 0xc3c5fdc20b1d1d)))) (q (q (q (w 0x2ecc1f6861e997b 0x3a9e2e590f09cbb 0x3ffa76dcd850bfd 0x452c4654fb99312) (w 0x14ac08584fe9fc7 0x10243eb823aa0df 0x92c02c841b0813 0xcdc19983db0ace)) (q (w 0x209c412874b0fe2 0x228220dc1690d2e 0x163c73b47d7850a 0x446e0e18b2a904b) (w 0x1f043bc83a31296 0x22224a5c1c30e62 0x1cc471b514b837a 0xa647ce802c9c6f))) (q (q (w 0x47962e38902805b 0x1cc416282b70d59 0x47e61bb83ac856f 0x488e433810b16d9) (w 0x6dc0f681eb109e 0x48c63058128a44f 0x1a1291ac37b15e9 0x1c1c6685241891a)) (q (w 0x490e30c826a99a3 0x49160488037016d 0x491e7798d852415 0x476a5c1c3191705) (w 0x3b40d1524ba386 0x40e27a8102a49b 0x38ba27ac2bd1e9d 0xf627a7c23d06f2))))) (q (q (q (q (w 0x335c37e43d98056 0x43247184cd78dee 0x37c2b984cca49f 0x45cc1a786b116ca) (w 0x9aa8b9c707052a 0x36ea54ac26d152a 0x121c23084630816 0x494607082a09b77)) (q (w 0x2aca929c4790bbd 0x2ace4eb854b8a96 0x173c6745255a0aa 0x433e10b90ce99d3) (w 0x9bc34384550c45 0x1c0c8448f90a4af 0x275c2d78ea0a4b3 0x202e113880a9d43))) (q (q (w 0x9bc31183ed07b1 0x496e31b820f227a 0x1ab2923c1df248d 0x7f414a81991c86) (w 0x1332721ce7d0e0e 0x4976273856f01be 0xf6292fcab71c49 0x3c0451b826f1672)) (q (w 0xc4c1d643d98402 0x3ebc3728df49673 0x1fcc3d081171c3a 0x12ac3f7882313e6) (w 0x30a62728c288fdf 0x233a930caf90bf1 0x14843e7497792ee 0x17246f852638a3e)))) (q (q (q (w 0x2d5e4178b56a4cb 0x350a933caeb15a5 0x49a629285e1140a 0x2a6a605c6b51815) (w 0x89400782510566 0x4dc1d380bf026a 0x9dc8da42b38366 0x2a6e1d283a304e6)) (q (w 0x46d623a84770f01 0x118423183ef1a11 0x241488a8564a4d7 0x28b488ac5830b42) (w 0x39ec100526d8ee2 0x470c8d79066a4df 0x15dc0be857aa0cf 0x840a2804282fb))) (q (q (w 0x189c231822b0152 0xf342fe86fd0802 0x862e585490c72 0x10e39889971cfd) (w 0x206a054cc330ac5 0xacc1d14577837a 0x26764ce88ce8567 0x122c04a926b2041)) (q (w 0x172c24585fb0b96 0x24a42c788929867 0x35148928500a35f 0x231c17788b4a4e3) (w 0x49d65be88aea4e7 0x25de45d899d12ed 0x49de1008377172d 0x49e648281691185)))))) (q (q (q (q (q (w 0x281a93dd18b11a1 0x13fa93ec2e7075a 0x25344f986eb0d1a 0x4248608efd0ee6) (w 0x271c916527f8a56 0xce1128032a503 0x3ff28fcc30123f1 0x1cc4508823d06f2)) (q (w 0x4a0e4f78fae9ffb 0x4a1e08692858a02 0x271c0da52898a56 0x328a916d22d02b6) (w 0x49a2945cfaf13d2 0x22f443588c5021a 0x1c0420a528d9176 0x140c26b84b4a51f))) (q (q (w 0x112c28044d78a02 0x4a4e36081aea523 0x448a94ac35703f1 0x16c03f5297992e) (w 0x33aa94cc0b70172 0x2d1c24e4ceb81ae 0x2d1e3ff85de893b 0x356a06ec0dd2225)) (q (w 0x2b8a889c2ed0386 0x5260a4814d07fa 0x34121fec7e11831 0x2482360c1170d82) (w 0x3c0a571ce8d0cca 0x242c38287330b9e 0x1a140408467133e 0x2b8c4974f0384da)))) (q (q (q (w 0x24840f589171e06 0xe3474683b31136 0x2b8e131825b0612 0xb5e16b90ad1449) (w 0x3c0e47e90a5035d 0x425a852c74324c5 0x425e6c28bf903c6 0x1e3a94dc4ab1205)) (q (w 0x23323c7c18308fa 0x90c1354f9b9f36 0x217a16bc2db05ae 0x47ac488529d8cd2) (w 0x1a5694d8694a3d7 0x23422a1c5432265 0x14341ee4e1f9c3e 0xc3c3208fa8a267))) (q (q (w 0x4a7e10a923ea537 0x4a6c1718fa32109 0xa3414c8201061e 0x5ac1004fa385ae) (w 0x3ff41d68339051a 0xce67fe828d183e 0x284460fd1f91469 0x80219cc33905be)) (q (w 0xce418383011ffa 0x1cc484483ac8673 0x3e947d3806ea10b 0x1acc71a50898e62) (w 0x28e28fccee505ce 0x422476a91f9036e 0x42145678ee50612 0x2b2c394872d0b06))))) (q (q (q (q (w 0x15a45fa4acf8e62 0x1aa63988b1f0d52 0xc1e10583071d1d 0xe3c1c58b1f8402) (w 0x4262567cacf1dcb 0x2b2c7945085842a 0x195c84c4acb9dca 0x4a6e33388b6a3f3)) (q (w 0x40048fc52a19186 0x2b2e4938acf1596 0x173c484810b1285 0x47fc4ac8e24959f) (w 0x173447d887f233a 0x48da8fcc909037e 0x2bc443191f903ce 0x23b42cc815b037e))) (q (q (w 0x42aa8fcc9090b9e 0x467423780870216 0x7840ee886310fe 0x47e444c8f35036e) (w 0x173c2e688ed11f6 0x2c9456750ab9212 0x23b42e888fb1daa 0x218c43f816915e2)) (q (w 0x3cd40db81e103ba 0xce446390ab0b12 0x1f52567cacb126a 0x2c9c1f28475094e) (w 0x4146318b310d4a 0x1744170804911f6 0x9fc476830922fe 0x16248f38af103e2)))) (q (q (q (w 0x42ac567889902be 0xce44638acb126a 0xa22578c863036e 0x315406684db0d1a) (w 0x3361b385891b1a 0x3b542e8812d11d9 0x79c8e680cd0513 0x162416581b715e2)) (q (w 0x42ac567889902be 0xce44638acb126a 0x162491b828895e3 0x231c44c815f126a) (w 0x3348e042898672 0xd9c16582891c4a 0x231c44c815f126a 0x226457881bf0672))) (q (q (w 0x231c49a90ab159e 0x48da066cacb0672 0x3b14144d18d036e 0x3dba567c1b71da2) (w 0x225a578c301206e 0x201613f8291100a 0x1d2c402900b05c1 0x2dcc40184ab0ef2)) (q (w 0xc0447b85230bba 0xa4483e480582d2 0x2c9c25581051266 0x485c44d88fd16e6) (w 0x369c5788169100a 0xb82402cacb019a 0x250c0828933a06e 0x177440187790602))))))) (q (q (q (q (q (q (w 0x5a4096918e95e3 0x3345788ecb0ba2 0x20165678b1f100a 0x201453683890759) (w 0x2b2c58f83010ab2 0x2302402c3391182 0x3cf484c4af18672 0x9bc136821504be)) (q (w 0x17447658b249b4f 0xeb4878830912f2 0x204842826b04b6 0x23dc573923e964b) (w 0x1a1c34290010c92 0x177420184670a46 0x28b43fc8bc10bbe 0x2044bc87711276))) (q (q (w 0x369c18380cd164a 0x17848a6892e964b 0x46644a687f90b86 0x1dcc49d82e7221e) (w 0x439c91291c303ba 0xce4592858914da 0x2042ac80cd1596 0x393c5924da79b4e)) (q (w 0x20145788da717e2 0x20165658559159e 0x98c567ca6111c9 0x2bc62e78307075a) (w 0x42c8e18b6d10bd 0x1de43348877067e 0xa2219fc5dd1006 0x2b3a144c1b717e2)))) (q (q (q (w 0x2ff48374acf9496 0xcfc359886f023e 0xb9c16a83091c6a 0x1fe43f08acf15e2) (w 0xc1c39885230bba 0x240c2e685cf0512 0x294c19c8acb019a 0xb5648185cd0b9e)) (q (w 0x1bb4315868121e1 0x46742ee87fd129a 0x85474782e70612 0x240c2e782d52002) (w 0x104a16ac289019a 0x35c4c4857f077a 0x132414d82e50d5a 0x1a1486d433f8e62))) (q (q (w 0x25343fe85e108ce 0xac51e862b0dda 0x85474782e70122 0x173419f8e3c8827) (w 0x2c04d91c31c9e 0x3b9c80085830826 0xcfe10a826f1d1e 0xa2419f85cf22a1)) (q (w 0x8547478309233a 0x201456582d5247e 0xb5640290f9019a 0x1a146468ae31d29) (w 0x25422b8a6d03e2 0xecc91281ff0b9e 0xa24561826306aa 0x9ac10a830b1dc6))))) (q (q (q (q (w 0x9aa184cc8904b6 0xc24644825b253e 0x459c44d430985aa 0x2048b3433f9192) (w 0x2222209c4b11586 0x489420988910cd2 0x53c86f8ec88827 0x315452a82db0a3a)) (q (w 0x181435986c7227e 0x7c43428f431d2a 0x174404a845714da 0x85419f84130b9e) (w 0x2b0c144826b0102 0x42b41aa825b04c6 0x322477192250766 0x7ec0ff83390616))) (q (q (w 0x354443942898612 0xb6e2e785d111e2 0xa26487828905a9 0x142c09e8f690ba5) (w 0x3a4c5f2917d0d0a 0xc0449942d58512 0x12ac2c486a48613 0x24ce2918e248827)) (q (w 0x24ec64687f9019a 0x224467b88f50b32 0x243c19c88bf1242 0x47a42e78e229597) (w 0x173c4464acf835e 0x24ec3fc8e251112 0x2b3e2918669159e 0x2b8e47885cf14a5)))) (q (q (q (w 0x2b8c56786692195 0x22ec2e784b0959f 0x33440281b7159e 0xe24565890f0672) (w 0x41479383ad06aa 0x12c618081b70612 0x204e4098f0315c5 0xb542e9867d0165)) (q (w 0x468464642d59d26 0x204c334919f11de 0xef403f82d50b9e 0x5042a981f11d8e) (w 0x2f9431f851d027a 0x2b2c25884f51d26 0x7f448782890672 0x3c9c0db8309020a))) (q (q (w 0x424c1c48355215a 0x50618083ad058a 0x242c483919d0551 0xadc5f280cd100a) (w 0x143c28581212022 0xb140a084fb0b9a 0x3c9c1d683550712 0x6dc1848301121e)) (q (w 0xc041d983011d1a 0x3341448b1e819b 0x5060db8b04819b 0x2fbc80e85470641) (w 0x7ec0ff90830d8e 0xb568158b4a8513 0x78c5c4848b20d9 0xc148ab43098876)))))) (q (q (q (q (q (w 0x1b241348cb48963 0x9a2285c3050522 0x37fc13742698dde 0xeca287c2151c72) (w 0x2c342a9480583da 0x448c5a584ef14d2 0xb9c8ad4813a03a 0x4342804acb85da)) (q (w 0x4262571c525159f 0x2bc611b830b1d1a 0x10a6232842908c5 0x243a58fd28116c5) (w 0x35244eb4b2583d6 0x12244e791fd0bf6 0x2ff61858236939f 0x118a62acee31e51))) (q (q (w 0x44cc7b481f1012a 0xb8431f8be5027a 0x13d416283890426 0xecc1d69093206e) (w 0x322611b8bfd1d1a 0x33de38586c71561 0x13dc60d80d7029d 0x3dfc36f8cb70af2)) (q (w 0x325c5f28cf70e0a 0x46b481e847f08a2 0x98c04a80990d0a 0x804912825b1586) (w 0x315411b87331912 0x32265fe83b3075a 0x32240fe81fb243d 0x1ccc134870a9913)))) (q (q (q (w 0x18145418a9717ca 0x31541009037058a 0x41fc3428263243a 0xeb47468c890912) (w 0x9a657888e717fa 0x9a61348b890199 0x2a5e13483391aa5 0x28447d18c1f05bd)) (q (w 0xce454b82370616 0xb5c171426984d2 0x131c091851a85af 0x96c675433987a2) (w 0x17cc46a4297852e 0x6c441287708be7 0xe8c44388cf11ba 0x121c05b4825a16a))) (q (q (w 0x2bc62d48ce8952f 0x39625f2c1ff1825 0x2f943304bfda0ba 0x25348a24c139e2e) (w 0xb5e16b82de983f 0x31561dd84b71b79 0x25a2644c5c70e65 0x17e48fe84ef1ae6)) (q (w 0x10ec64880bc89df 0x32de889887892d3 0xeaa674c4a5218d 0x6fc4874cf78632) (w 0x29e62e78a789a93 0x2b5a6a8c5cd2451 0x1b148df4ad78e06 0x369e2ed871e9ae7))))) (q (q (q (q (w 0x1aa2010c4830041 0x79c67b46a9a112 0x2cbe1818b2e99ef 0x31c2661c6ff1985) (w 0x171c8fe4c718b52 0x2bc63808af09c9f 0x16f25e4c5cf1791 0x1c1c34145bd8e0e)) (q (w 0x66638381988d07 0x30ca749c7031e25 0x172c4e741e983d2 0x30ce9009212939f) (w 0x3c2256cc21315b1 0x6f47204e958b92 0x3b1617892889c83 0x263232ecc130cb9))) (q (q (w 0x76c083498d8caa 0x304e27d9270820f 0x3ba224ec3bb0939 0x76c4c84ec983f6) (w 0x4e637181389323 0x31525e4c7091791 0x7fc1b44c558b9a 0x12761de849c86d3)) (q (w 0x11b24c8c1751321 0x13c682446d8b96 0xf042814ecb82da 0x2d2c1448a7a9dd3) (w 0x26410642899d4a 0x29ee61084fe841b 0xd3c56b925d0d59 0x148c71a4ad786fa)))) (q (q (q (w 0x32ce0bd8cb29843 0xefc39584351cd9 0x1b1431d86391906 0x320e641872a886b) (w 0x2742307c60f0791 0x34fc2304f03926e 0x1a7c2894d3f9272 0x3c9e0f285f89e13)) (q (w 0x8da794c15f111d 0x171c11b40cd819a 0x123c6144f35819a 0x393c2e3870118da) (w 0x794913888a9853 0x3d0e0db8db90b92 0x3b1c62982b70759 0x80414882e105be))) (q (q (w 0xc1c2e481eb1cce 0x2472733c237019a 0x240448f8877181a 0x247652989211122) (w 0xc1c10083011d19 0x7ac79a8e67123a 0x19a42e4843b03ca 0xc06066823704d2)) (q (w 0x3ff48778fc91231 0x8dc2f786690602 0x1a12180c0cd04d2 0x499449243078cb2) (w 0x294e5aa86e6923b 0x1dcc4a688790a56 0x399e0858872981b 0x7ac0db81b31e86))))))))) (q (q (q (q (q (q (q (q (w 0x1acc772872a9e87 0x3cd41348f43181a 0x3342f485ef03d6 0x23dc11b87310602) (w 0xc0606682370b92 0x43ba606c38b1ab9 0xc0613489270602 0x14ac085844b13ed)) (q (w 0x6dc11b85c910b2 0x5740f5884d10c6 0x21c42d81e5109e 0x7b479a82690602) (w 0x2b0c1d840cd819a 0x3bb2180d16f046f 0x3343284d5d819a 0x3bb60dd888c9dcb))) (q (q (w 0x480c7728ed10401 0x23940668e29019a 0x3366ae82690876 0x3222134d23d04d1) (w 0x43247fa4c898e0a 0xc2c74682689abb 0x162443940cd819a 0x17842ef85252352)) (q (w 0x3e3445e426989f6 0x33ee67d89088617 0x29368c68a4d10e9 0x38a6481912b0259) (w 0x802768c15d0259 0x2fc44494ee58576 0x3cd60db8bc5037e 0x23047a1c3831c61)))) (q (q (q (w 0x240c0968e2902d2 0x162c81c88929edf 0x43c479a8f6f22a2 0xefa79ac90f1206) (w 0x3b9c32a897f1986 0x475c1e783d71e5e 0x18dc51b820f0d02 0x2f142c58ed0879f)) (q (w 0x1cac1c9838b1126 0xdfc0cc43d78d9a 0x38a40aa81691182 0x2f12661c903025a) (w 0xf5c8a88cc30282 0x243c79a83cf0402 0x1cc4878923f1206 0x174484485c90b9a))) (q (q (w 0xf3e55b921a8283 0xf5e2b187ed0361 0x5062e8814111cd 0x2ade1ae908d12f5) (w 0x6aa661c0790351 0x1760c2818100ba 0x60643582fb118d 0x38a61008e9d0765)) (q (w 0x53c0a681e70089 0x3e360ee8bf09edf 0x16f27d1c5c9121d 0x5a445b4ff5870e) (w 0x33243934ffd91c2 0x2d1e5a387b09993 0x290e4608a4311a9 0x402e0db8e7b2315))))) (q (q (q (q (w 0x6dc8058e7b1b91 0x3f1c8ef81b09b93 0x131c14e86b09f8f 0x1c004809aa017) (w 0x40ae0908fbca023 0x227213ac27511b5 0xbbc496505da4e6 0x2852841c8ad11ae)) (q (w 0xfb424f4a158e62 0x1a1c32a8ead210b 0x98c5dc50898d02 0xbbc6514bb9a0ae) (w 0x42ae1ae893ea11b 0x3ff445b88cb10de 0x7d440f50ad9142 0x42d62c488ee903f))) (q (q (w 0x7ec3028f011d35 0x3c060e288789d37 0x3f667ec8b6d10b9 0x218c40187790161) (w 0x21fc0e288ed1caa 0xddc73e8a148163 0x1b347594e55852a 0x17602e81a49d67)) (q (w 0x431e4408b57125d 0x3e9a85ad0b511c1 0x3edc13850cb8e0e 0x439e2a088789f6f) (w 0xdca4e0c35d1381 0x103c6784373855a 0x43e6244880899e3 0x443e16989ef0a05)))) (q (q (q (w 0x3202899c27f13fd 0x24dc6af51578082 0x73c42e4d5f89da 0x73e0ec888f11a2) (w 0x38820eccaef0df9 0x413a8adc1b71b4a 0x156199833100aa 0x2b9a26fc3e509bd)) (q (w 0x33ce1e58ab119e6 0x268a827d15b1809 0x125c84b49a382ee 0x152c684506da0da) (w 0x172c75d902120aa 0x24401b8cd49a13 0x124424d849c806f 0x478458a8ae88123))) (q (q (w 0x122c048449d8b6e 0x2465fc8e9515d6 0x397a574d04103dd 0x1bc3854b158a12) (w 0x396c37986ae99ab 0xcac3988d0b0536 0x131c19c86050d62 0xcae0a08d0b0536)) (q (w 0xce63198d5f1935 0x210a358c1691515 0x5742824a8b8956 0x224447a88771802) (w 0x1fb460045059202 0x23e4482887b222a 0xf2c2828665112a 0x3aec2a584630806)))))) (q (q (q (q (q (w 0x16842db8583012a 0x23944eb84830b96 0x275c1f8907e8a0b 0x104684c85a10822) (w 0x1fb64eb83cb11ed 0x1fb427d8e1520fd 0x48fc84c8411172a 0x57488c85648823)) (q (w 0x2f9a3f6c9011122 0x16cc91f85cb0912 0x36e247ac4110b42 0x199444a890524da) (w 0x16842db85830fda 0x118c040845d0806 0x172c20889d70906 0x2da2208c8f511ca))) (q (q (w 0x141420881b713aa 0x10462db88f511ca 0x80424882312531 0xec440289d90716) (w 0x14162d985af0b6e 0x275a1c5c38b172d 0x7f418c8b5322ae 0x1fb62d985af0b6e)) (q (w 0x23544558ab5124d 0x23d67368924900b 0x2a7e1428a9f1be9 0x276255ad1411149) (w 0x3bc50a4b9583d6 0x326e640815314aa 0x342e0a882bf0295 0x36e4255844911d5)))) (q (q (q (w 0x5740de85630aca 0x172c44987eb1276 0x224a72dc5b70b06 0x20405b4e5f8b6e) (w 0x179c72f81bd1b72 0x235449d91e50bd2 0x39b66758a149cbf 0x224c2bb8e311181)) (q (w 0x16c03f826111aa 0x179c2d985b70e62 0x3741a6407f8bd2 0x1fc05c40dd86a2) (w 0x397c3dc85e90bce 0x17a42f380b705ce 0x9c046800a80ff 0x54464080ef016e))) (q (q (w 0x16bc2db807f02a6 0x1fe2f285e90bce 0x54c64082c31935 0x9863988e6c811b) (w 0x342c52a8a51069d 0x4ba528c7310296 0x3bc2088e8b1d1a 0x16bc0a981511902)) (q (w 0x17242db85e50bd2 0x97c34290f09903 0x9bc136822b0402 0x326e15f85e70b96) (w 0x220c44f881b1139 0xb9c10182d91ac2 0x24ec3a387b904de 0x52c0828b010ee6))))) (q (q (q (q (w 0x172447b8c811936 0x17cc8f285e50bd2 0x319264dc5b700fe 0x2343988a511eba) (w 0x8ac11e8243193e 0x326c046826f04da 0x17942f485af0b8e 0xb64135408d8b6e)) (q (w 0x4bc04d80651902 0x2348089015004e 0x16dc2e485cb00fe 0x1fe2f285e90b5e) (w 0x1042046c7b91035 0x5a44424a51947a 0x45c3524c8182ba 0x227a64dc8851106))) (q (q (w 0x1fcc08b87c11036 0x230464fcd750d4a 0xb0435684a51936 0xffc5198323056a) (w 0x1794118858313ae 0x172447b82e70be6 0xf5a118c7310b6e 0x214c46280870956)) (q (w 0x396c0464c9b916e 0x327c25588d9011b 0x45c3584c9f8b06 0x326c64f8883112e) (w 0x172c2f98c810462 0x172447b85b70b06 0xf44eb423185ce 0x1fc8f282310d63)))) (q (q (q (w 0xffc1f98a508463 0x8c603f823113ae 0x1f3c3e182f52101 0x2254496881b1c82) (w 0x129c5e084050d0e 0xf5c51686670f72 0x2f8404387711276 0x179c2c1886107c2)) (q (w 0xffc2db91e502d2 0x1bf45c4807f007a 0x23dc03f85e507fe 0x275c46082310b92) (w 0x1ac42f9423191aa 0xe147df46b18b6e 0x10401c800b0402 0x1fc358823113ae))) (q (q (w 0x40f40214a518e62 0x33ac6da814d0582 0x2c528838101de 0x8c42f285e90e62) (w 0xe401e80410d62 0x52201ec07f13ae 0x29547be82b5025e 0x10e0ff8381142a)) (q (w 0x4bc7b88f771d4d 0xffc2f281490dfa 0x80412083850206 0x17a401c80090086) (w 0x1cc42e485af0b66 0x275c2db80410b8e 0x40e03f86b10462 0x8041c280391419))))))) (q (q (q (q (q (q (w 0x8c44eb80410e62 0xc8a0a4c07f0d62 0x40c0a48be51466 0x2402182010482) (w 0x16dc2e385c9007a 0x17942f485b30b5e 0xffc02086b10462 0xe603f89d70072)) (q (w 0xe2c10085e913b1 0x17a401c87ed0072 0xf67e291de8073 0x2184020c1bb1125) (w 0x6bc2828b688087 0x160c2b187f30ef2 0x17a401c80cd10e2 0x101a03fc5c90b6e))) (q (q (w 0x28b41e385650786 0x2e9c295877116fa 0x48bc47588af10fa 0x23dc2c1807f0956) (w 0x17242db8039019a 0x6e4352407f8b96 0x40e44c887f118e 0x41ba0a4c5e91609)) (q (w 0x12946f9823193ea 0x90647b86ad15ae 0x2ad4880890704fe 0x1c8c58582f11176) (w 0x39ec0dc83b11212 0x2234452820110e6 0xf1e066887111ee 0x418444e82f11795)))) (q (q (q (w 0x1dcc13f87ad0e8e 0x23dc6f982410ee2 0xfc94c4241819a 0x1416333887a880f) (w 0x2da406688710482 0x904333892c8483 0x2c2c3428b89080e 0xec41aa87230e4a)) (q (w 0x5241e382011cf6 0x17a401c89d90bce 0x171c2db85af0b66 0x40a120c7310b92) (w 0x320403f89310956 0x160c73d83b11616 0xf1c066887111ee 0x17a401c89d90292))) (q (q (w 0x171c2db85af0b66 0x80412087310b92 0x1fe2f489d90292 0x225c4628acb1035) (w 0x158c25588d910fa 0x24ec51687b90822 0x23dc6408df30ee2 0x1fc0e685830b92)) (q (w 0x40e2e385b70072 0x44ac0a4cc11035d 0xf1e49284ab0483 0x43c410085e72205) (w 0x2ff475344078b96 0x101e20385b30b5e 0x240a2f4c6c51645 0x73447b8871078e))))) (q (q (q (q (w 0x9844ff8410878f 0x171c2e483c7051a 0x16dc01c807f0b06 0x390a130c4070702) (w 0x17241c082610d9a 0x3a847394261880e 0x101c3668bf50c0a 0x1cc42d785c70b92)) (q (w 0x1c945668ea6878f 0x2fd42f38605078e 0x275c2d785c70b92 0xf1e20387310d9a) (w 0x241c45291411175 0x21c41738103111a 0x17942e391951aaa 0x16dc01c807f039a))) (q (q (w 0x172413088f7080e 0x49fc4524407878e 0x223443989071212 0x21c412b803d0206) (w 0xe403f81cd0b8e 0x172413088f70b6e 0x25da2f2c407078e 0x171c0818df3127a)) (q (w 0x16dc01c807f039a 0x219a358c3c704c2 0x3f9c439886d011a 0x7342e386b10216) (w 0x23dc2db803900fe 0x2361e385c904c2 0x158c1ad87f112bd 0x21cc43688670956)))) (q (q (q (w 0x734082810b1fce 0x233a358c03d11ee 0x234358810319f6 0xe42db85830b92) (w 0x171c1e3826100fe 0x2362081c5e5080e 0x2340818931237a 0xe403f83c7080e)) (q (w 0x260c5f184fc8073 0x41841248ec704fe 0xd6c3e4895f074a 0x604484889900ff) (w 0x1dc43d6874904ae 0x23dc595893b0f72 0xbb417381cd007a 0x23617d82f705e6))) (q (q (w 0x1dc43d6874900fd 0x23dc595893b0f72 0x18646b5864680ff 0x17ac5778549045e) (w 0x3f3c87e83972126 0x40e5dc9057141e 0xe42e385c9118a 0x225a0c0c5430e62)) (q (w 0xe40c0807f0206 0xbb40e6803d0e62 0x2342a182f705e6 0x1fe17385c90b8e) (w 0x17ac5778d6b1ea5 0xe42e588af141e 0x2fcc5df41038e62 0x415c507895f072e)))))) (q (q (q (q (q (w 0x2234483835b1772 0x234081818100fe 0xe439882e705da 0x172447b8b2b0e92) (w 0x1fe0e685c7007a 0x2bec44c8577118d 0x291439590570d66 0x1cc403f83a306aa)) (q (w 0x1ee43b9894d0072 0x172447b8b2b1276 0x1fe0e685c7007a 0x159c28184451711) (w 0x3a34452408d8956 0x19a417382ed1202 0x1fc04688e112ee 0x1dc4516810b0b96))) (q (q (w 0x24ec3dc877313e6 0xf42e488f71656 0x23203fc1cd0b8e 0x27cc3b88a2d0216) (w 0x172447b8b2b0ee6 0x21e403f88d48207 0x48fc92d820080ff 0x172c2e490f10c0e)) (q (w 0x20d47d088aa8303 0xb044818925247e 0x23dc2e381810576 0x172c39586b30b92) (w 0x232a0c0c7310072 0x602124c88906b6 0x23042e3803d1982 0x60432b90f08303)))) (q (q (q (w 0xe42e587310e5a 0xa1471f87ae8303 0x38e2130c117158e 0x22ac10a8211023a) (w 0x12ac4498261037a 0x48fc3038903124a 0x17242e5835511ee 0x60403f85c7007a)) (q (w 0x430a0c0c8d51182 0xbce7e381b5037a 0x1a1a17bc4911f15 0x48fc31b8da307b2) (w 0x172c1cbc1fb03fa 0x3e2a1e3cea70b92 0x112445043d98936 0x1fc47e38ba70ace))) (q (q (w 0x42cc1d144078e92 0x249c46a84070f7e 0xf642f98fa11206 0xaf45a984a512ca) (w 0x1cac356860506aa 0x80477286cd189a 0xe42e586550cae 0xf42e488f70e62)) (q (w 0x3a9c0c0807f0b8e 0x2f4481f407f878e 0x1fe0c08ea700fe 0x3c8a0c0c52b16ad) (w 0x43c21ecc0cd172a 0xeb42f782330d0e 0xf6410085cb0762 0xe403f8c0d0d8a))))) (q (q (q (q (w 0x40fc87843d98e62 0x172c36583d90e42 0x33474d915487b3 0x30341ec8cc90402) (w 0xf66398803900fe 0x1eb47d78c03158d 0x101e3b987470ee2 0x101c4528f951161)) (q (w 0x13f63b989f3019a 0xf0431b82030c49 0xbc493a868f1ac2 0x241c45789310a56) (w 0x1dcc3a389f309fa 0x150e06681b918d6 0x3b142b384470369 0x220c25584fd0fde))) (q (q (w 0x150c44688971132 0x23dc2e58879019a 0x21c42e383d9007a 0x3eb45c485c9019a) (w 0x46c22a1c07f0bb6 0x6e46a78b7d088e 0x2214760889d0956 0x150c43588bb118a)) (q (w 0x3342e488f70bb6 0x2e242e383d9007a 0x40a223c07f1f5a 0x22ec46288850372) (w 0xf642e3803d10d6 0x23922a1c07f1f5a 0x172c73d85ed1fde 0x13f43338c328bcb)))) (q (q (q (w 0x171c01e88f70bca 0x17240668fad10e2 0x1796333892a89fb 0x150c2f284fd0a09) (w 0x1fc7d68b89088e 0x2e54100444787b2 0xe2e223807f0716 0x1dcc4f98e3f0c79)) (q (w 0x240c77e82850956 0xf443c89251126 0x33443888f70b8e 0xe2c5c485c900fe) (w 0x33445583d90c0e 0x2aec6fa407f80fe 0xe2e41087ad158e 0x240a03fc07f1181))) (q (q (w 0x23dc2e38925011a 0x27cc3b88a2d0b92 0x5a4481408d8ee6 0x2362e3808d07b3) (w 0xe4c39582c70349 0x78c532912d0402 0x2db40d9885b0102 0x229406688cf0386)) (q (w 0x1cc40aa8ffd02d2 0x1fc01c85c70b96 0x6947ce889e888f 0xb0416383af00ba) (w 0x3b9410083930e56 0x14164ec88d489fb 0x150e0408a65113d 0x13f42a183910761)))))))) (q (q (q (q (q (q (q (w 0x6bc0da81b70a0a 0x1cc404684472236 0x172447b80390b8e 0x35c0d2408d80fe) (w 0xb0416382e100ba 0x80477283930e56 0x44b48988ec8888f 0x2044268a65088e)) (q (w 0x250c0da81b7038e 0x334436887302d2 0x159c2228502888f 0x1dc43b98a2d13e6) (w 0x21f40b484ab088e 0x234437887310d2 0x1fc01c85cb0e62 0x46ac2e488f70b8e))) (q (q (w 0x43c2046c5c911ee 0x13f62e58447872e 0x804282ccb921e1 0x172c0468eb3078e) (w 0x23603f87310072 0xe42e587310a09 0xf1c100450580fe 0x3acc282c5050a87)) (q (w 0x179603f87310072 0x1e6a2f6c1c311a9 0x21f40b48faf0716 0x3b14484438b90e6) (w 0x43046ad81690896 0x171c2f68925050a 0x23ac0e181028c4b 0x189447088cb1ffa)))) (q (q (q (w 0x2aac01c87310716 0x172447b8adb0bca 0x40e2e585c7011a 0xe2e1c881e50761) (w 0xc82081c07f0206 0x233a312c2cb1d3a 0x48fa31ec87305da 0x181c87886479862)) (q (w 0x40c2f285c90b96 0x18fc31c88e48bcb 0x18942f283b903b2 0x1fc1c5808d0b96) (w 0x24fa0ecc1030da6 0x199c46b887b24f2 0x48fa2f2c5c71712 0x18941aa85e5203a))) (q (q (w 0x1cc40ec872b0726 0x1fc081838b0072 0x23646085cb011a 0x6ac778807b05ed) (w 0x2340ef87310072 0x71c42d410380fe 0xe5c10041d9919e 0x1b5c08142f78b96)) (q (w 0x7fc1c980f90e56 0x1fc04680390e62 0x1374753407f8a0a 0x1fc01c8cad0402) (w 0x1cac36b9238811b 0x48fc1cb82010702 0xe42e485cb1a72 0x43c4046807f0e62))))) (q (q (q (q (w 0xedc439408d8b96 0x40e47888cf1212 0x1fc2e4838105ed 0x6f459e42f79d4e) (w 0x220a1c5c8931156 0x150a1cbcdb91a0a 0x1cc417b872b0d9a 0x43c2046c039011a)) (q (w 0xe403f808d2216 0x1fe39980398b96 0x3ed2046cdb91125 0x1cec4e8846300ce) (w 0xede61388ca85ef 0x1cc426ec2c122b1 0x140421f89568a0b 0x24ec3fc877313e6))) (q (q (w 0x179609580e28a87 0xe8c2ef84df0bb9 0x1d9c3dc87f9074a 0x18961ad87711276) (w 0x12ac6a18a2f1ae9 0x1ac67de8e528d1f 0x13fa362c68b1939 0x1b5e3f087991a06)) (q (w 0x3882391cbed05a1 0x2d2a392c1b70bf6 0x388239dcea50862 0x283a3e4c1b718da) (w 0x14522f1d0570bc6 0x1fce0a084b90a6a 0x21a637f85b920ed 0x229a44bc9950df5)))) (q (q (q (w 0xfa427048afa182 0x23665f59262918b 0x178a475c54b15f1 0x8d486f45e39772) (w 0x21549238fd6920f 0x71c923884c9257 0xf6a495c92b0386 0x37d24abc4ab0fde)) (q (w 0x3cf413749778d6a 0x265606688d49307 0x27d625581690acd 0x2192506c4e50295) (w 0x285642d88632142 0x3df2109c21304dd 0x28be17182e50466 0x291606682e315e6))) (q (q (w 0x24c44848f8310fd 0x10ac5c84a5191f6 0x24f44a1442b885e 0x14748db4a559946) (w 0x2aee0038f1a956b 0x2bb2552c0271549 0x2ac45894acb8132 0x28362758a0c959b)) (q (w 0x409c06f80db18f9 0x3b9a585c299165a 0x91453e80051b5e 0xeb47898a9504b6) (w 0x445c0f485f2965b 0x2fae0668b95839a 0x152e2e3854b24c1 0xcc25f6c03924a9)))))) (q (q (q (q (q (w 0x85c1044bf38f56 0x8cc7a44bfd9bfe 0x1f043874c118c42 0x1c4a387c7e90fc2) (w 0x1f3a1d0c3a10cf6 0x26cc2ef458d8b1a 0x19ce33986790e2e 0x328a33cc1411be1)) (q (w 0x9ec46a467b9376 0x3c246214c2790c2 0x50434383bf07da 0x1cec6488bef176e) (w 0x10a41df4c338c66 0x31ae715806e989b 0x31ac55889371b31 0x14e42fe4c6b80de))) (q (q (w 0x1bec40c86ae9937 0x345425c86c70a2a 0x206664881410c0a 0x12e4626c3d11899) (w 0xb9264ec14117ba 0x1c0178c8b068e 0x322e3038ce31c72 0x2b4264fc291204d)) (q (w 0x127a660c25b2192 0x181c6588d6308aa 0x2a54136924f0e0e 0x421267dc1fb047a) (w 0x1c1c303861f08aa 0x33ec19481dd01ba 0xde41368a950156 0x7ec11e86511422)))) (q (q (q (w 0x1a043438a7d0862 0x18c50b40dd819a 0x9b4014809b2022 0x7fc11e837904d6) (w 0x2ce41004379819a 0x475c91f4a179426 0x285a1bcc379142e 0x33ee789831d1422)) (q (w 0x220c501925f1161 0x1dcc3a38d61114e 0x20477788f7072e 0xb9c09d81470406) (w 0x2844135826d15a2 0x37431580cd047a 0x156450581dd036e 0x11aa67dc70d19f6))) (q (q (w 0x1c5c326868508ce 0x1dc449d88410ff2 0x2342ac870d14da 0x3bdc1d6808106aa) (w 0xde467d8a170466 0x37450581b703ba 0x270a046c70d0ab2 0x6c4040826f042e)) (q (w 0x85c005437982aa 0x2648d3890e88d7 0x1fe4235826f1386 0x2a0c0b783791276) (w 0x2f5c63382330652 0x3340468327206e 0x3741bd83ad0466 0x306a1bcc70d0ab2))))) (q (q (q (q (w 0xf3a235c16f0692 0x2c445843cf8a5e 0x21e2058c00b1d0a 0x1c340588c67879e) (w 0x1aec49340b18ab2 0x1c348d387fd129a 0x23dc28e8d328d77 0x21f435a8c211c6a)) (q (w 0x3fca1e7c589079e 0x21f66f683d104ce 0x21f447b8ed50fc9 0x21fc45889310212) (w 0x162405886bb079e 0x90c3038559121e 0x1cc4383846b0696 0xc9c541903706f2))) (q (q (w 0xeb417382330652 0x18ac06681f106f6 0x6dc046855901ba 0x2d441d6408d8e1a) (w 0x3c4c3198a13152a 0x156406e80cd011a 0x19443ee408d8e1a 0x244a058c3b3160a)) (q (w 0x3bf473e87731c02 0x21d448a8a57135e 0x249a1bcc88f114e 0x80c4f843cf98ce) (w 0x295c1bc810904d6 0x66c1e788a710ea 0x303c1008a830582 0x48d40db862b019a)))) (q (q (q (w 0xea4173808d03ce 0x156406e82330162 0x18cc56843798e1a 0x3341bc823d0652) (w 0x374058808d03ce 0x48fa1bcc70d0ab2 0x284c8eb8ef7012a 0x2c40468379075a)) (q (w 0x2362ac870d01ba 0x914541822f1dcd 0x22f206ecad104b6 0x267c4874379933e) (w 0x20434284671126 0xeb49128ac304c6 0x9b4040899e8753 0x1d2c19a82391126))) (q (q (w 0x5a448785df1006 0x15643868a6d06aa 0x45c4d088f6879f 0x318c45b8081020a) (w 0x221476883791902 0x29b41e7889d117a 0x3dba1bcc5590e1a 0x2c04435851d020a)) (q (w 0x22f444290792436 0x9b21e7c0cd113a 0x5a419a82390c5a 0x1de43a587ff079e) (w 0x193438b8849108e 0x119c7b086851fa6 0xecc0db835506f2 0xe2453682c30c6a))))))) (w 0x3748eb83a90402 0xeb4066808d229e 0x6ec5590e1a 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,218254266155014),(13,1324114368224616471),(14,846849518089030855946956030024),(16,1121523315909451977),(17,900812294585450633),(18,900812295659192457),(22,8965959894120512315530),(25,9740205157030922625030),(27,6383294111765815763079),(28,16980386015),(30,119859250954267),(31,954875282531164297),(32,10469253137),(33,10470162465),(37,563003283695091741),(42,94902890714778204033654824),(43,2332729673507802052770283804803104),(46,544759510679549847462585991314),(55,1094496220117393614),(59,66496823744058005491163275),(63,16980590817),(70,8892339555959957332059),(71,62871780292669494613074056),(72,8302034750494813167761),(73,8523395675534191108231),(84,856721610538433558381347954714),(88,128106058178720),(89,936862531678470280),(94,76473745654660274002067534),(95,86448526675474819022266387),(100,34456525915544701768908806),(101,28110587807869520008265734),(102,1581239),(110,74962293155662968587788379),(115,188188648554790429151388180501),(129,931005870987166365753912754266),(131,544759209186050273497125691537),(143,9298276038911934242894),(146,972895730905047175),(149,117659959230615),(150,3579082731498452025370),(153,874013476387037888069861900317),(156,8486502173637977514081),(160,16309280983),(161,76473487377727441545355410),(164,3394610782210772647958),(181,12282314921),(182,27202970889757340920266758),(190,619037123143232545580559597714),(192,124528251687765581784162329),(193,123709286916303),(204,1094478076094775450),(205,15503335559),(206,66801121396443998319747208),(230,105563586494497),(231,1008911880117420065),(233,4612122915974116999197),(234,702645114417717281),(236,981890281547448353),(244,123708950913169),(249,968374537145335946),(252,222104838832168),(260,9150666051479267491982),(262,13892919431),(264,571983612040409045366091284506),(265,12282085511),(276,931039717331005828323848421448),(278,7969817691493806317718),(280,1292599619347955737),(283,106114483224718),(288,5755798532196380442646),(292,7600923335263932358715),(295,1414190210337841178),(298,8892330559207405863110),(299,1116998272919207993),(304,4685796202101120276533642439090202),(308,871585958027008451779867836448),(314,1117015865776078881),(318,4132304886632550826000),(324,623997044398305783554801844369),(327,968375087236817043),(331,9224214310602019102867),(335,1139534415615697111),(337,1139543211708735677),(340,309521584070576447957808676896),(344,14020088496554242416693),(345,53174921293816300060066955865673089034),(347,1094497319091937461),(349,1139548159443640499),(362,1121529914053157089),(363,102816686727334),(365,86446424282631552240975886),(366,1126033512673271955),(377,5801308944723272096581231774482446),(379,69823657410009292852551878),(384,106114147680398),(387,132505111470253),(388,1121520016166199441),(389,8265006138415116664865),(397,1121529364297031849),(402,1116998273120780440),(404,1116994424628682904),(405,1094492920844050579),(412,76171514204273961841959112),(415,86447494099214436525146126),(436,9187568552323835166893),(438,1139548157229039784),(441,14905532195049669197853),(442,37478951172067865624117276),(453,10552357351062059540545),(459,86444911419900391755874318),(464,7708107968795989421022639869624376),(475,927847086555775009),(483,15101321385),(491,3394610782210772647950),(492,14630215707),(493,1558296054712647739),(510,15237447501882203758617),(515,86747548518508491603918870),(516,2878034390305009393674),(520,139103657795805),(521,309519770017737215012013080598),(525,34760233285631687147348018),(528,940872213068901044927098134600),(529,25390430908734917042307085),(532,999912930488664206),(533,999920627204333703),(538,626473226929701384947792249019),(539,869293695672983697),(542,100616723685511),(547,14362984617),(566,72846267147485091458572488),(569,279803768429039435723697618954),(573,1094477526070542490),(574,1121520016837714127),(576,549711271611549216140074008714),(579,116562259992721),(584,123709286916241),(590,626471714886888559583406825617),(592,72543851211627149206864016),(600,9187573055923462529205),(601,16175046873),(605,10403037323),(619,846853145309220564801958363154),(622,1139548159443673269),(623,47189460052425859396275059923991371802),(624,28110329535413350150782982),(631,5132068673799150996355793225998496),(634,136904768463029),(638,123710025154729),(642,1139533316036698293),(644,75264524637605818181296335),(645,9187573047676252905653),(647,1040455773099507895),(667,8377254210081223103721064366563357),(671,119311441690777),(673,86744006622064544204726294),(674,72846082666534655193514137),(677,8302021240245686837393),(682,5030594721826719419175362844950680),(694,66801232157986431163744398),(699,1441187618846343197),(710,15053106165233813717064),(717,37480131907821365445066780),(728,188575840993302),(733,132505111339181),(734,1094478076094685318),(736,1135030266232520860),(737,12987016787981636993041),(748,12765849511132521971771),(749,139104932995265),(753,1139547611231650008),(754,529901812135089093925043077267),(756,1139547611231617193),(758,12885172249),(761,105563586428961),(773,116010826260627),(775,98531328466168114862940166),(776,1269899),(778,4543735170973700253582035753468038),(779,131956025802831),(782,12953550881),(786,710606902395427608525661249562),(791,1094498968963309715),(798,8043645190834743615543),(803,9187564040476729917640),(807,37783101318056363772248104),(808,106115422855328),(814,8929305125891811532982),(821,213862528630862),(825,37783101264017565484982304),(827,36574175444400737622622240),(828,16980533463),(829,13023964301730452537376),(833,8965964399369407144070),(839,284754017687192385712879280150),(842,13651572463043227607090),(844,1134986279256711183),(845,1008919579114192929),(846,10470228001),(849,9335052420824926757018),(850,3394610782212584636438),(852,1099011914909606109),(856,842273747176202390),(859,13872496542212319518776),(860,1139543211104665800),(864,3210102802481504583694),(865,1010270902270517682980363075634),(866,9298280541962477576307),(875,1022573837773095336522956595222),(880,76171551124775457265172594),(903,849264650346164774728439889952),(911,9335174030109896605774),(913,8296297903215038845687315439026198),(914,8191345275007157796897),(922,213856219643910),(923,69521425946094037854437510),(924,216055242899462),(925,136905372786893),(926,213308745809960),(927,34456525915544702910005266),(928,222652312666118),(929,224851335921670),(930,224853617901608),(931,3449143),(932,3514655),(933,3547451),(934,1860050425496748082),(936,3285257),(938,3547409),(941,3350805),(943,3514649),(944,3547417),(945,102816619585650),(946,124523971651310819905904669),(947,3416349),(949,37782510941179011878092822),(950,3547421),(951,100615582834826),(955,9187573042176412975271),(956,3547423),(957,4132561606655254822952),(958,36270136028414079079350296),(959,3187043),(960,213310893555784),(961,3187015),(962,1013428126947156118),(963,3186983),(964,1819510327235371014),(965,234211372765085706),(966,3350827),(967,76473745650164372164190415),(968,3186995),(969,113810863341707),(970,136905372598441),(971,136901546647641),(972,3383607),(974,1292586425543950368),(976,3547447),(978,9335178507319298637978),(980,3350841),(981,3383611),(982,3416379),(985,13872496542762679066649),(986,66497856824778177679360139),(987,67103279131938002254094475),(992,3547457),(993,11806461178465904492561),(994,3099395317538511470598),(995,222656742391880),(996,72845971977058613957099553),(997,220457719136328),(998,436897547668373521),(999,224306009833544),(1000,436896997308579865),(1002,3099404326940615180298),(1003,7600878276727670267955),(1004,3481935),(1005,282266651374322594358569009170),(1008,3383639),(1010,284755528881373903497283764246),(1011,3514711),(1013,3383643),(1014,76472860120860096462061721),(1015,104878779481598909382877239),(1016,3514715),(1017,1094492921246458006),(1018,1663115),(1019,76171477306276165937881288),(1023,3514721),(1024,131956832206944),(1026,11807033205447031390240),(1027,8892344075504718160017),(1028,999913480378474635),(1029,33853797224871843798065196),(1031,1139547611097473245),(1032,33853944681715447718035462),(1033,9187564043225508806808),(1034,4132561611054912176172),(1036,616567590700027555275819548858),(1037,11806208973589243494429),(1038,9335137992517187469472),(1039,37222278560237887437003879249375002760),(1040,3416435),(1041,3449203),(1042,2810234217761501866980157620779959597794541582),(1045,529900603208819065450215505934),(1046,16175046861),(1049,9150666047630171045977),(1050,287236849089221411937397956634),(1053,9150593984536695742522),(1054,569517102317698549896393785358),(1056,3416445),(1057,4464634531228745654297),(1061,3383667),(1076,1139544310683238557),(1080,117659959230487),(1086,571996610649990185208966897802),(1099,619045284278066755054710767798),(1105,1139548710609158337),(1111,554652147266809534891753209882),(1116,8265105217604838694970),(1122,230281330858954635311359008774),(1132,708131022206275472071256555530),(1138,16108011726),(1141,8302034753797307441297),(1146,1139547610761625714),(1155,128102769434758),(1165,450656116691009473866453155854),(1166,139103322169458),(1173,72846082666519258004062241),(1177,106390084357094681826557981),(1179,14832836817),(1180,999912930287362190),(1181,3383583),(1182,2629919),(1183,292766964819116057),(1184,123708011552925),(1185,1288079525166710806),(1186,708176663915671775896394014742),(1187,999912930488696977),(1188,1292568830941724704),(1189,1072123478535466805773294043161),(1190,3449209),(1191,3088705),(1192,1008908577555570715),(1193,3247018815222586720270),(1194,36574286124865180886564896),(1195,36574249208860685067837495),(1196,2892063),(1197,194073399132182),(1198,3088695),(1199,1059731987518848873676346228762),(1200,1117024664621293736),(1201,9150666051479267770566),(1202,9187564034978970435768),(1203,111610229284998),(1204,76473745654659724246352064),(1205,8191331766408306016398),(1206,119860392173706),(1207,954876934080757899),(1208,10551947485560669921312),(1209,86441775180671684853588023),(1210,999913480377655311),(1211,916113412467674390415538610231),(1212,1288079525166710798),(1213,10551974509357860085774),(1214,123154966519841),(1215,1094477525801844870),(1216,8043712770668483002454),(1217,1117025214578221198),(1218,11437526296992653131814),(1219,136355079839911),(1220,1135043461982617785),(1221,207260089499662),(1222,76473745654662473696518332),(1223,123159664599129),(1224,8892317018168329642123),(1225,1288082823433101326),(1226,1499200),(1227,1139548161054187691),(1228,2629947),(1229,37782510824073876493189162),(1230,981890282352754721),(1231,436899197002948622),(1232,1040449725315334286),(1233,9224385467180008079517),(1234,127558852821175),(1235,1121523864993988761),(1236,136904701427881),(1237,2398346971950310670350),(1238,869296444452176025),(1239,102815814008966),(1240,100615448084504),(1241,3121505),(1242,1085491219751624864),(1243,1139513522008596634),(1244,1687655),(1245,2892097),(1246,1445708812874547232),(1247,76473745663669673085378728),(1248,37782916774043986778521632),(1249,102814874558598),(1250,102262299353139),(1251,2580767),(1252,3121499),(1253,8523413693231168675974),(1254,8302034752697594929312),(1255,1139543211977072800),(1256,1040449725382910154),(1257,986406530055225478),(1258,1139534414675706009),(1259,139103322218696),(1260,139101174341792),(1261,106115288629401),(1262,76472638732920062094139546),(1263,15503646890),(1264,73450766923757856256327884),(1265,8302034753246746378393),(1266,36574286156372784414244886),(1267,36574286084320138514333728),(1268,2629943),(1269,19647073926779507122053142),(1270,8302034751047320739985),(1271,2810167),(1273,3449175),(1274,12765664862997775466555),(1275,3247018808625516986390),(1276,3088727),(1277,2547999),(1278,1292563332980850710),(1279,127005875388566),(1280,139103053766856),(1281,9150593984536427307062),(1282,2892119),(1283,9150593972441799458873),(1284,1121496924475826326),(1285,106115422748825),(1286,7859263322892843270280),(1287,1139547611231617208),(1288,106115422945453),(1289,106115557187752),(1290,7505115550092362133623752429551632),(1291,869297543963803801),(1292,29319845722916825407553568),(1293,9150621010532305518689),(1294,75566055066686831400796298),(1295,2580791),(1296,8892366589104003539078),(1297,1139547611231699122),(1298,842273747645841542),(1299,16980361435),(1300,16779059407),(1301,1139543211977187537),(1302,3416411),(1303,8597025012095827361942),(1304,12765664863547799822362),(1305,1139547611231748312),(1306,100617394946215),(1307,132506654916777),(1308,1139516820677787808),(1309,3247018808625516978190),(1310,127558852591799),(1311,127005875323022),(1312,8486488679886492393677),(1313,1135012671697158205),(1314,74961997841119104256376982),(1315,9261130318940826394688),(1316,138548934615101),(1317,15906218150),(1318,123155772538913),(1319,2398328957551801188366),(1320,846825949201222249091968204888),(1321,13873037025297109516376),(1322,37782289463144991978422294),(1324,13893066891),(1325,1139543210769096904),(1326,8191327264458348617875),(1327,11409694859),(1328,1117025214578606248),(1329,1966183),(1330,12282306702),(1331,1035930179346415643),(1332,16175014089),(1333,594278926894212714844285698190),(1334,1135030266030686301),(1335,8892371093803075444872),(1336,1080987070167130256),(1337,13892927627),(1338,75566792796825545340256426),(1339,67103426701384793145327754),(1340,1085487920612253835),(1341,344407298161287724538416036308078697906198),(1342,138554640236716),(1343,1135039609665061033),(1344,1292661194280861752),(1345,9298276038363789492392),(1346,1116998273120780461),(1347,37783211921949166198521888),(1348,986406530055766216),(1349,36574286205931623916429337),(1350,3039543),(1351,9298010295746184970396),(1352,1126002723596443802),(1353,37783396497499936803749944),(1354,126456052400296),(1355,7822351820346377748616),(1356,7121280982050149761170),(1357,117277610963797497126060049),(1358,8892393616199191724176),(1359,287236849089221411387440816150),(1360,455612715245090992391564951686),(1361,136352327213111),(1362,999913480378310791),(1363,13651153631026661179442),(1364,4464580488031405129753),(1365,1116998270905163831),(1366,1687665),(1367,9298028310144627318940),(1368,132505379938511),(1369,9335065933273814474897),(1370,65588468875105984730890262),(1371,619043466498354643795309977614),(1372,127008761372807),(1373,1089973376687194247),(1374,34758831188952601950732314),(1375,1117027414004408500),(1376,968387732693991562),(1377,12684992654),(1378,76473782579687914410311892),(1379,11585073225236054728730),(1380,1103514963975757970),(1381,118211392749703),(1382,8892330562506276331718),(1383,12617969311017995788313),(1384,128108541165738),(1385,1085491220020134095),(1386,13873037025297109286968),(1387,626473226745233933762785927346),(1388,122060489023623),(1389,83568722632727),(1390,9187491979034602627275),(1391,1040449725315760270),(1392,1013431426891849943),(1393,12618009843414642122777),(1394,8191349782456284356758),(1395,1085485721589465289),(1396,616559126411297644121521619088),(1397,123709622509772),(1398,968387729405624455),(1399,136904298930380),(1400,9335142492817743012045),(1401,1116998273120706712),(1402,106115489833105),(1403,9298280542513307254996),(1404,123709890977992),(1405,13872496542762007986201),(1406,9335178535360402260177),(1407,76473782584190413452181704),(1408,10552375365460568571926),(1409,1085491219147604166),(1410,12953493664),(1411,1135043461982617789),(1412,9335174030658108874934),(1413,75566829861467523177210039),(1414,132506252378321),(1415,1094477526070509718),(1416,1013431976446238880),(1417,8892330562506007896262),(1418,5050916747929738151449241551757512),(1419,76473782579687914410311897),(1420,977398780709625990),(1421,8191286722711960797323),(1422,8966117539351138853014),(1423,4611951758295341178902),(1424,1139544861244612796),(1425,136905573990569),(1426,106113677860960),(1427,436899197539819542),(1428,1094495120403939478),(1429,1288077324331466777),(1430,623997044324469246772938997942),(1431,100617461899411),(1432,3394610777814538125334),(1433,37781330205426611501801486),(1434,8302034753246612430993),(1435,27506161805062804009533446),(1436,106115490029721),(1437,1292566082363932698),(1438,10551947485560401297437),(1439,5132066197314019215469570044534936),(1440,75566055071195379099353292),(1441,2066283061724913516558),(1442,11806479192865420607517),(1443,1418687215110324256),(1444,138554371711148),(1445,136905372786896),(1446,29319698144468883111936022),(1447,1139516820946133145),(1449,123709622419609),(1450,16174940265),(1451,124528251687765581851271193),(1452,1040430481446068370),(1453,1085495068109471917),(1454,1292586425275514912),(1455,3579064711049474424846),(1456,139104395854029),(1457,1288061931168702486),(1458,1126033512673747122),(1459,16309272763),(1460,85772108693537),(1461,1139544862452711644),(1462,1288072926284922897),(1463,1040449725517127830),(1464,12765709902292852490266),(1465,29319845736440270149648410),(1466,792349332072929274772731658272),(1467,1121517266045149308),(1468,1292563883072307222),(1469,3579064711049474424854),(1470,3247018808627060539418),(1471,1085494518957400233),(1472,12987052816778052313120),(1473,869297543762387097),(1474,1855597951952060448),(1475,37222846517228019213326997614924824720),(1476,15101321294),(1477,29319661219450040407744537),(1478,1116992773347090489),(1479,13893034119),(1480,999913480378728583),(1481,8523377664984039940300),(1482,113812339654689),(1483,1013416031648391321),(1484,1544764912113598486),(1485,10469515297),(1486,69521425946094587946287304),(1487,8523382168583667310797),(1488,12987485177736650776608),(1489,1121520017039089872),(1490,29319845736435871566536763),(1491,1288077325875019802),(1492,544755279439118145865691332752),(1493,37481017459623294560436276),(1494,9664208929),(1495,1121523315976634537),(1496,8929264587446643253417),(1497,8560329705974331457736),(1498,127008761307271),(1499,1121530463808970968),(1500,1139547611231649965),(1501,1130525566757953671),(1502,114857140314784724117061689),(1503,9224493566766748197045),(1504,1558296054712582203),(1505,36574286156395326617550880),(1506,15033958433),(1507,1121530461929537689),(1508,8929210537655454359691),(1509,1396163716999209010),(1510,73752592536779443454320793),(1511,1139544312226996437),(1512,1139544312227045589),(1513,12953518141),(1514,8892344075504785686688),(1515,9224241334399142174874),(1516,16175169641),(1517,1585381974309797920),(1518,1040450275608510671),(1519,1121528814205984976),(1520,1288072926284955665),(1521,101167352135815),(1522,9335142475223409205418),(1523,8191336267808910180550),(1524,66497229585940075653529739),(1525,113811735674913),(1526,139103321661585),(1527,9187573055923462799573),(1528,106114483224733),(1529,1860019635412680746),(1530,75566866831521262576779476),(1531,1013430876330533009),(1532,1013431975707648145),(1533,12349530281),(1534,1117024664487215239),(1535,12886179873),(1536,1288079527045734425),(1537,12952510521),(1538,123155504037921),(1539,118209782145162),(1540,9187573055923462873301),(1541,37783396492986989851140125),(1542,9335178534809304047797),(1543,136902151184556),(1544,9150666051479267647654),(1545,103371201177185291808202822),(1546,626472924403003992271492874447),(1547,9335178535359059812509),(1548,12618009843415447429145),(1549,11409776786),(1550,4464503924086947323918),(1551,127243907094933251748798519),(1552,36574286124867380379582496),(1553,1292580925569687590),(1554,13651113095330674655303),(1555,105562780868657),(1556,626470505961059946005140193440),(1557,86749319824808420141703193),(1558,106115557032093),(1559,9335174027361318961352),(1560,75264524642109967228846280),(1561,1121529914053157079),(1562,1558314196654506013),(1563,1126003273486254131),(1564,127008760471591),(1565,139103053611165),(1566,11806461196059701379097),(1567,73148203422957272563351750),(1568,1085494518957547718),(1569,1085494518957662409),(1570,132506990485703),(1571,16175169737),(1572,7626493056676983223126425174900808),(1573,76171514204273961841918163),(1574,69823657405504043890573454),(1575,132506654998729),(1576,130305953980587),(1577,116009685147786),(1578,1139531116678127770),(1579,4464548965583463874585),(1580,127008761258150),(1581,9187568539678377894089),(1582,9335174030110903435433),(1583,1089975025887764626),(1584,9224462010781151740043),(1585,3579082725447983906838),(1586,9224214311701463752858),(1588,118207768879242),(1589,8966203114341464228055),(1590,8892344075504718610592),(1591,6369280803736230665563365718851643),(1592,9335169527061702992077),(1593,1085491220020125856),(1594,8929224050653896777929),(1595,74962330121229603585056975),(1596,5071201630995395356439648268337290),(1597,5071201630995432272450195763609804),(1598,1094477526070411414),(1599,1121523315976339628),(1601,9335178535359059812520),(1602,121510733349021),(1603,5050916748228279694518374927663136),(1604,16309297371),(1605,621519048256707228700480200870),(1606,710652844971044110869247524896),(1607,1121528812595183789),(1608,136903762043084),(1609,1121523315976560841),(1610,75264524642109967430238414),(1611,136903761952921),(1612,136902150979737),(1613,9187491980683735859360),(1614,73450766910246507081433230),(1615,619043470225141949867436187794),(1616,1121523865061171353),(1617,11806479192865622130720),(1618,8966117539901095518355),(1619,11806479192865622065184),(1620,1139547610493149365),(1621,9335178535359059812533),(1622,1139547609687875765),(1623,436896997980028953),(1624,1135044011537080521),(1625,1126020315916681355),(1626,1121529912375042229),(1627,684582881179615246),(1628,9335178533709792256157),(1629,1121498024323219628),(1630,16711606441),(1631,1139544860841803964),(1632,9187564044323342696621),(1633,66497856833785376934101137),(1634,132505111470283),(1635,5050916748228279694518374927654944),(1636,1139548161054572717),(1637,10551947470167238508569),(1638,9224358438986180673678),(1639,1121530462130856089),(1640,1094478076094898330),(1641,1121529911972421813),(1642,76171587896662019047801018),(1643,75264192533143952200892568),(1644,9335178535360469106861),(1645,1044962122311327951),(1646,616563660990083490834089107660),(1647,9335178535360133800145),(1648,75566792963476325886714061),(1649,133056410730662),(1650,932325396946477190),(1651,1139547611365736648),(1652,1860102650487038007),(1653,1126003273486229651),(1654,15090724729618744713230),(1655,1126034609567867034),(1656,75566055066685181730726027),(1657,72845971954540616827347083),(1658,9335174030110903509197),(1659,869298093518168209),(1660,14020088512500852293692),(1662,1008927827197239452),(1663,1842034374364004401),(1664,10588994084000791724064),(1665,93696068076206599713513494),(1666,1288077325875019790),(1667,36272091640008665385730100),(1668,1013423726350508177),(1670,9224493566767822184658),(1671,1085495067505434827),(1672,9187564043225576104141),(1673,136905372598473),(1674,1121528812595175628),(1675,9335137992516851917007),(1676,9150634522432981614804),(1677,1585329197751664657),(1678,851282596369686674),(1679,12282306699),(1680,1085481872359006368),(1681,1094477525197996179),(1682,121510196502728),(1683,8302034753246746378385),(1684,12987052816778589241376),(1685,9187564043226314367183),(1686,544759813907237043329574289551),(1687,1040455772629557383),(1688,1089990971155439762),(1690,1040449725315375251),(1691,9150666051479267909830),(1693,1139543212782157992),(1694,1121523315305160857),(1695,8744756606617729450126),(1696,5132063722038993922369994127515820),(1697,12618090910408166268950),(1698,12618090910408166268998),(1699,117657945710681),(1700,15032655901),(1701,309521584070535900715876286496),(1702,614076596982460083579682824349),(1703,34759975017706602023297038),(1704,1094495670428688586),(1705,16980361403),(1707,76473782584192613549408465),(1708,9335174021314206367904),(1709,2066283061724913541134),(1710,1135044011470151869),(1711,1085495068377948360),(1712,1396163716999208998),(1714,9261387048867457597652),(1715,37782289463144991978422286),(1716,9335137992516986142927),(1717,626473226929692370600772370637),(1718,623997044361322215168565248160),(1719,15200680102428179562528),(1720,15503646777),(1721,1139547611231699154),(1723,71636972226331059042861204),(1724,14020088505352482938909),(1725,851283145454321821),(1726,103916399558813),(1727,224854087524358),(1728,11806479223652350337056),(1729,114859759342597481028821024),(1730,123709890822301),(1731,8302034751047790559389),(1732,11806208973589042167833),(1733,1126002723327918234),(1734,29319808829438023770046493),(1735,1126033512673779925),(1736,96723289783473781921480736),(1737,3579078226249557434385),(1738,8302021239699354034383),(1739,13872514559911175979096),(1741,999912930287337611),(1742,981904030141407378),(1743,8302021240799134081227),(1744,1544788004408262721),(1745,127558852821161),(1746,106114214789273),(1747,1139547611097399374),(1748,1094478076094660755),(1749,8117409665079062012051),(1750,8117414157133615882380),(1751,1049465169229701254),(1752,1121529913046163637),(1753,15503540393),(1754,1126003273486385299),(1755,544755278406032920444406988938),(1756,1288079523354746894),(1757,69823657423518442399604878),(1758,9335052420824927109274),(1759,10200997911),(1760,113809252540554),(1761,13892731023),(1762,8191327264457341853834),(1763,571996609764109550677930729494),(1764,1121519463860207649),(1765,1117025214578606253),(1766,8265082710607321956496),(1767,9261233907786281304210),(1768,98416425255046),(1769,9335178533707107860637),(1770,130304208887976),(1771,1094498968963571890),(1772,73450582456316567458594962),(1773,127005942538390),(1774,67103463608387038451679386),(1775,1135009371148263485),(1776,132506721820814),(1777,13624262795),(1778,1040449725517127703),(1779,136349642858551),(1780,11806208973588706598929),(1781,1040450824424702118),(1782,1040455773166624934),(1783,1040449725651321031),(1784,16980533470),(1785,10552519497145680920598),(1786,111829918476942290041921591),(1787,594278926894230729243063615630),(1788,11437499272096421175334),(1789,133056478109879),(1790,4543799551110257259754182165364768),(1791,127008760782983),(1793,981902930159935638),(1794,1085489569880154254),(1795,1121528813870399654),(1796,68010268703105896915665053),(1797,8302034751047723122845),(1798,1139533315029967005),(1799,5132021626032291166052654465540300),(1800,75263934305763913543311520),(1801,1859699),(1802,1049465171377447046),(1803,1121530462198112440),(1804,1121515066753458342),(1805,1121528814205796553),(1806,1540279456911474743),(1807,8265006121920630620221),(1808,123158188392481),(1809,927843788289327131),(1810,12987070831177165439005),(1811,3209985700644520198158),(1812,869296994744893600),(1814,157232780279830),(1815,137451571470506),(1816,137451571470509),(1817,100617260572807),(1818,36574286124867380446691360),(1819,1004405533187612826),(1820,8523413693231168536710),(1821,75566792796825545541599402),(1822,8929264580850915524753),(1823,1042415336882693115867868577814),(1826,1139547061341700269),(1827,1126002722790916238),(1828,9224214308952416141454),(1829,136901614207129),(1830,1080977166776803345),(1831,1139534415481405600),(1832,9335065932723656450247),(1834,604188189643036910581785731228),(1835,76473782579687914745897165),(1836,132506722246868),(1838,8560329705974331482318),(1840,6899906537418346700947),(1841,75264155684704447117074579),(1842,619043166591594869076782170258),(1843,981868287690989591),(1844,76472749435906350980382924),(1845,571996609764109550677863374870),(1847,56826413423925238221193367),(1848,869297544769216672),(1849,9335147007962846298293),(1850,995390085313699978),(1851,8458383848191200402402953375744026),(1852,16779059415),(1853,136902151053472),(1855,9335151511560124850348),(1856,1013432525933666450),(1857,67103352950441142543122578),(1858,15503843463),(1859,15503999111),(1860,11342585991),(1861,1237127),(1862,15503655095),(1863,12349530278),(1864,9335178530960275210428),(1865,1130540411842420905),(1866,1013428127618662560),(1867,1008923428546789520),(1868,12987016787981905813536),(1869,124807053476009),(1870,12483764393),(1871,9187564043223428407462),(1872,1139543212379873501),(1873,132506655137993),(1874,136905372827879),(1875,16107970783),(1876,123155772473377),(1877,9335174027362191507637),(1878,132505379938449),(1879,113811803005094),(1880,8191345281055680061597),(1881,9335178534809303949469),(1882,1117024664621359272),(1883,131957033476281),(1884,136904701657257),(1885,123708951314577),(1886,5091454329735835829346296296702086),(1887,9335151509361906786461),(1889,9150404799260976144438),(1893,47521726481594169395975816304220323846),(1894,1117015863091470423),(1895,1121502422637977753),(1896,3579082731498452025373),(1897,1080981022584717456),(1898,1117015867252736089),(1899,7896134288640320413774),(1900,8523382168583599734931),(1901,8302007725051442626717),(1902,927847086018904097),(1903,123155503587415),(1904,123159664853081),(1905,139101174431917),(1906,9335178522162168692904),(1907,1360011),(1908,1540340479806816278),(1909,76473561182720885484126380),(1910,981870486713802769),(1911,1040450275608486038),(1913,8892344075503443116185),(1914,126458871267424),(1915,15637749902),(1916,8191336267258751205514),(1917,1135044011469668521),(1918,1288059731944095769),(1919,79171347423311),(1920,10201341985),(1921,8523391176882903441610),(1922,1121528814205788361),(1923,68010268698602847581364384),(1925,65288783476248604570755208),(1926,1139545409590984885),(1927,1008925627905581208),(1928,106114214731921),(1929,138555177181353),(1930,118211460325515),(1931,131957301805227),(1932,2877773149089082458118),(1934,102266997997740),(1935,9224371956378910826579),(1936,128105185640590),(1937,9150454358654328348824),(1938,128106460790951),(1939,8302034753247350628509),(1940,8264843959346414444571),(1941,9298086833846011830353),(1942,7600761199081552486428),(1943,15906324646),(1944,130305752514731),(1945,1085495064350826639),(1946,9224380963031900069967),(1947,309521584070553915114385768480),(1948,8523413690482456576143),(1949,309521584070553915114117136413),(1951,12483657894),(1952,136901614297260),(1953,137451504246941),(1954,36890296136796300583487281444680253466),(1955,69822217883842777622773786),(1956,9150666051479267508390),(1957,8486484144393913065499),(1958,986402681496584334),(1959,137451907014829),(1960,113809252540550),(1962,846824135148410040490903928854),(1963,9298122849998177460310),(1964,11437733490063571353655),(1965,74962440810696296556298390),(1966,981870491076845706),(1967,113260838969488),(1968,132505111314598),(1969,4612208486017445404701),(1970,126457663193152),(1971,9224385467731911721114),(1972,8892272009660383592600),(1973,130302598029450),(1974,230281935322067132098109628426),(1977,9335178533709792370861),(1978,76171477315259724081848489),(1979,76473782579687914745594029),(1980,131956831944768),(1981,9150666051479267631272),(1982,842273747646120104),(1983,1135041812513841332),(1984,9150566931049000927325),(1986,224852074258438),(1987,8191345281055143190685),(1988,6899906541816393212058),(1989,8302025739450220486801),(1990,106114483200153),(1991,1139544861982556347),(1992,76473708765686720051503284),(1993,1288061932712206361),(1995,122609439662246),(1996,1126002723126616203),(1997,846816881224440323224990384150),(1999,1094477526070108243),(2000,127005942538418),(2001,14967038048),(2002,16309248215),(2003,16778977487),(2004,9298280542513306992820),(2005,123708011643033),(2006,123708011520153),(2007,11437499272096421175318),(2008,1139513522210095258),(2009,1004423126850265222),(2011,113810863341714),(2012,623996742166720263963106812087),(2013,101167352062102),(2016,123158188458017),(2017,828762948898177171),(2018,119857236893723),(2020,1085494517749465271),(2021,3039519),(2022,10469466139),(2023,1139547611231748280),(2024,5050916748232006472816148891484312),(2025,102266125475975),(2026,15827824379233628250182),(2028,86446460892362136071905302),(2029,1035927981128769670),(2030,1035927981464371334),(2031,864774701003046945),(2032,352295),(2033,9150512907648506642489),(2034,1396215943801389078),(2035,963872585039691799),(2036,1441187618913443865),(2037,1094498969097773234),(2038,968358042658816138),(2039,1121523315305357481),(2040,1135043461982863577),(2041,8191336267258549878922),(2042,1139544308938154118),(2043,309521584070549423609117614102),(2044,1013431426757140633),(2045,1035911484024561697),(2046,981897980947316763),(2047,1099011913835569335),(2048,130307631538349),(2049,1824026575072108616),(2050,1837537373954220104),(2051,6863017558368784269427),(2052,9224218816401206624403),(2053,9224466535823470715027),(2054,8523413693231168536719),(2055,37782510950181810334679046),(2056,113259563843727),(2057,13892894855),(2058,534854175943384603354314457224),(2059,1558331241366511698),(2060,4132561611054912176177),(2061,213858971246598),(2062,1121530463808970936),(2063,9298280541963551563947),(2064,1013428677307007121),(2065,1013431972486389905),(2066,16779010255),(2067,75566829861467523177136274),(2068,1896107256035295254),(2069,118209782292633),(2070,1359887),(2071,127008761233591),(2072,1121529912375124149),(2073,213858702778378),(2074,106115490029747),(2075,12953493683),(2076,1139548160852861085),(2077,1040455773703495846),(2079,132506990682324),(2081,1049465169229701263),(2082,136904835883177),(2083,8302034753247350784207),(2084,12765583798204147130397),(2085,9224385467731911786650),(2086,113643639274792352479641625),(2087,123156644888609),(2088,9187564039927511089312),(2089,68010268667061703579771020),(2090,1013431976714248337),(2091,1139547611231649980),(2092,11843327642267988451354),(2093,13023919262985399754778),(2094,9150449853955188408377),(2095,1950108670390173710),(2097,8892344075504517251232),(2098,1121528812863299737),(2099,1121502420826038417),(2100,8929174493463661822102),(2101,9187491980133442781341),(2102,9187491980680044454033),(2103,1540297598853333017),(2104,7504798598752878630140239046606888),(2105,1085497268072161446),(2106,950361788171845811),(2108,1288079524898250777),(2109,1013431976714698841),(2110,824258249557745814),(2111,132506722246863),(2113,9150666030035837517881),(2115,122609573945510),(2116,76473450466227096385077447),(2117,1139548160853377212),(2118,96718677800160054364004384),(2119,7969822186296535220247),(2120,132506654941329),(2121,103916131229862),(2122,1089973376754573481),(2124,1966310),(2125,11806461178467179749408),(2126,9150404801458388541468),(2127,136345952133207),(2129,9298276025712023183453),(2130,29319735037954828017942534),(2131,1445703312832987150),(2132,13651113095329869389874),(2133,4611978784842451206169),(2134,539804123892523447159433961550),(2135,1004406083547275403),(2136,136905372598478),(2137,100063678832697),(2138,9298140911124588765262),(2139,67708074110159690749141139),(2140,12214525975),(2141,284755528844466903997535723542),(2142,9187491980683265974429),(2143,3210102802479558344718),(2144,3209985700644520198170),(2146,37782510891613025684635670),(2147,8356976741354039034996823241195585),(2148,1121528813870096557),(2149,133605092876475),(2150,15032918049),(2151,127007485935751),(2152,1292624905967648790),(2153,1288108114348269600),(2154,1589820698388570126),(2155,12987052816778924843040),(2156,10552240221737351307296),(2157,1080977169931051089),(2158,138548934877277),(2160,136905372827817),(2161,136343804387383),(2162,70125962426643834552836167),(2163,136903762042904),(2164,75264635291046463315312792),(2165,309519770017737215563647942678),(2166,12550774926),(2167,1966159),(2168,1966286),(2169,83567246254135),(2170,139104933027954),(2171,1139547609419391129),(2172,8892344075503845859467),(2173,37480131907820816024797212),(2174,76473745663672971553325268),(2175,3579078226250094272541),(2177,139104395853997),(2178,12618469225971206258775),(2179,299610809242086470554723893254),(2180,1544782504635138062),(2182,9150404794861318774800),(2183,26297162157928486757777430),(2184,8265136755452319170704),(2185,292764215704494094),(2187,123158188490785),(2189,1288077326546059289),(2190,9335174016363048272025),(2191,626473226929692370600772370585),(2192,136354877866097),(2193,1121528813870317752),(2194,981902378725490711),(2195,1445703312900284454),(2196,1121498023584923801),(2199,119857237680263),(2200,119859250946183),(2201,127005875159091),(2202,1121529912375025817),(2203,66196547657538609962229900),(2204,76472675473257231524511897),(2205,14967038030),(2206,132506654998697),(2207,4929185149990771092706637930447001),(2208,34759827313132582266470429),(2209,127008761127081),(2210,113643491624268673533354039),(2211,34759827313132582266470426),(2212,1950089428668252182),(2213,927827290380312609),(2214,13873036977466138828856),(2215,138554640236733),(2216,138553095626845),(2217,12765664862997775466522),(2218,73753441132048326315131060),(2222,106113610784921),(2223,1292583126337929242),(2224,1085495066498539680),(2225,837755299107913761),(2226,9335178534260957520045),(2227,1288061931168702478),(2228,106111194562672),(2229,79172421296209),(2230,9664471073),(2231,106114416181408),(2232,106115489800337),(2233,8966135555948537143477),(2234,12953297049),(2235,136353803935833),(2236,106115221364881),(2237,1288082823701569558),(2240,10469777441),(2241,132506990534861),(2242,1032517555239932545706618224699),(2243,9150566962938663632993),(2244,5132068675008150598438717417259160),(2245,105563317608481),(2246,85772108308513),(2247,9150512885652569923662),(2248,1117012566838542363),(2249,871584748658467005220858331168),(2250,1139547609419407541),(2251,12987642854850899410976),(2253,1004415972641783886),(2255,708163969013839111175342243872),(2256,9298086840441269624910),(2257,1418681715068764186),(2258,12987642788330043277344),(2262,8892393606850322595992),(2263,138548934844507),(2265,8892371094903124000975),(2266,1747449987371507729),(2267,34759975017706603835293718),(2268,14899962043),(2269,65289927079803932852248712),(2273,106114483200145),(2274,869293695404581009),(2275,9150593986187239162008),(2276,67103500542408132071235723),(2277,1085494517749571751),(2279,12885696545),(2280,74055635715979087561023695),(2281,544755278406032920444407013520),(2282,8523373161384681005198),(2283,138554640228521),(2284,119310837670039),(2285,869289297358069913),(2286,106115221364752),(2289,76473745654651475627057297),(2290,15101321306),(2292,10552519480646496944150),(2293,8855446079355061403737),(2294,616564568016516616730908983448),(2295,106115557072924),(2296,3357676757270472687630),(2297,50780788066544879878111366),(2298,119857237205085),(2299,626472622208528145703354466485),(2301,138546586230899),(2306,67103500542411981100499098),(2307,557140121178963533485944602778),(2308,981868291314892833),(2309,8892344075504718184601),(2310,128105588293801),(2311,8302034746649475285145),(2312,75564800543959785386868890),(2314,123153423212631),(2315,9298167937122211668057),(2316,101167352135849),(2317,12987070831177367224352),(2319,102266863780012),(2320,8191300207120281772121),(2321,708148856186404542788254531601),(2322,106115221528733),(2325,1414163272303001629),(2326,4611951758295139794958),(2328,64685316704144713229459590),(2329,702640712008826895),(2333,1085494518890602715),(2334,1884239),(2335,1884366),(2336,132506990534801),(2337,128108608643242),(2338,936836693692129415),(2339,1085491220153868441),(2340,1950136708004012058),(2341,869287097596584081),(2342,66496823744058005826723980),(2343,9224493565668645888173),(2344,1089987120515678387),(2345,12987016787981905428497),(2347,8892375605650315141286),(2348,76473708765686720051503289),(2349,8892371099301103386793),(2351,309521583664748076135027572765),(2353,1837521980254511180),(2355,8892344074404871397580),(2356,284755528844462396549617623062),(2357,8191349783555661750414),(2359,1121502422168338592),(2363,8301904130713262031001),(2364,1080983769819512859),(2365,1008911879848329249),(2366,9150593970242776203321),(2369,12654984380961251581974),(2370,284752808613717738307371589654),(2371,284752808613717738307371589657),(2373,309519768837001462063827255318),(2374,40213690672043000916755063430053290016),(2375,1139548708125892746),(2376,12617969311018599497743),(2377,3210102802479961030678),(2378,14905261979072161218600),(2379,9187564043224837718169),(2381,113262180835386),(2382,126453501517840),(2383,13825925287),(2384,131955221282874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x497a161c6af1249 0x147ed437985e2 0x18cc6608a95048a 0xeb48a780dd1e26) (w 0x37604680cd0e1a 0x23021d4c633247d 0x2bb4438890f0ed6 0x86c1338e8b0752)) (q (w 0x6dc18e808d1d3a 0x1a142338cc10762 0x3343198ad104be 0x6a21e7c0dd181e) (w 0x3a5c24f8101105a 0x1c809913103e2 0x1dac45341018156 0x1abc13f8e27113a))) (q (q (w 0x206426088f710e2 0x1ccc3858fdd1562 0x1c3404d847f08ae 0xb9c04680cd0ab2) (w 0x181406e8c0f063a 0x2ac0408467036e 0x1a141e7826f0202 0x8fc12f825d0762)) (q (w 0x1bc418a8ad11982 0x18cc31f831d181e 0x37404680cd0ab2 0x6bc042901a81bb) (w 0x78c04841018366 0x414c03c8eea8123 0x17ec5fc8491093a 0x1e9212ec5b70072)))) (q (q (q (w 0xbc45bc43cf8e06 0x2f5a235c1091dfa 0x482a24ec70902ee 0x18b62e38ef315f2) (w 0x17ea357d0631369 0x83c92b46bb97aa 0xbc416847a58c6e 0x194c3c688168fbb)) (q (w 0x93402680750476 0x118a11dc1930e2e 0x1d42044653a396 0xcd42b2824d009a) (w 0x1d9c3d68a2d0326 0x1d62958ace809b 0x278a126c3170591 0x17f2204c5cb03d6))) (q (q (w 0x48323c6c5cb24d6 0x3b9483e481783f6 0x2d2c3198e5c9033 0x244e15a89fe908f) (w 0x24c6232806d1fe5 0x476a4dac633203d 0x7746d249f19f1a 0x9bc792846294af)) (q (w 0x2bb6216853e959f 0x4ba5a8cacf0d0d 0x25c036821515be 0x2de674280091dce) (w 0x2d2c31984550c3d 0x16448da85e097ab 0xd743df8a190ffe 0x21c6b34c67994e))))) (q (q (q (q (w 0x330629c8eb49903 0x18cc5a5907f1cb9 0x342e0f5920e99f7 0x914005811915e5) (w 0x129460e4af3819a 0x34ce8648398983b 0x6ba69cc15f110d 0x1acc3974d559d96)) (q (w 0x7944334d6386aa 0x366640b86869aeb 0x3348a78f2314f9 0x33ce1dd8cf29c03) (w 0xbda715c6051fd5 0x9fc7d04e4187a2 0x394e2db85f89c87 0x2ef61ae8bbd1945))) (q (q (w 0x33aa72dc21505ad 0x3b3272fc73106fe 0x1e02736c51d19ae 0x249273ec5850b0e) (w 0x350473f4dd79bae 0x11e02380b29a83 0x2ac48448a37247d 0xc9c11986871cb2)) (q (w 0x19e456b82c10d96 0xeb47a78c0f019a 0xdf43818e2f068a 0x218c2e1892c8167) (w 0x253476a8afb122a 0x1fc49d87f90ee6 0x2cc73f86b305ce 0x1c0c7a78c0f11ee)))) (q (q (q (w 0xec40db81ad075a 0x21c4040815506fa 0x25487841ad819a 0x19e443c80b3035a) (w 0x255401c88a68167 0x22b435984711aa6 0xeb417380cd1cfe 0x6b61be83b1036e)) (q (w 0x28dc51d83c51079 0x3b0c4588851035a 0x9fc48d8c0f1ab6 0xec40db867911ee) (w 0x3341be83ad05ce 0x3a24809802b1056 0xf3c0cc827f12fe 0xb9c04082670166))) (q (q (w 0x38bc12183b1036e 0xdf41d687031e9e 0x2b5a015c679019a 0x8ac1a282010d9a) (w 0x9ba059c70318ca 0x38bc33c80b30056 0xdf41d687031e9e 0x214404388a08057)) (q (w 0x218c04388ec8167 0x3d3c4ed802a835b 0xae1be83ad0e06 0x1a1a1a2cb5f11c5) (w 0xf3e119822b210e 0x7c48978f69008d 0x14140cb8cfd1ed6 0x173c1e782011522)))))) (q (q (q (q (q (w 0xeb44ed83b10e06 0x90c92c873306fa 0x2c243818e3b1a82 0xdf401583ad019a) (w 0x174a023c7031452 0x1c0c54885050ad6 0x5dc73241978072 0x2ac2e981f12022)) (q (w 0x8cc115868704de 0x1ccc01c81970402 0x2c244ed8d41008e 0x1c0c06683ad0762) (w 0x2f92023c02b06fa 0x3340158047047a 0x11e17888aa8057 0x383a0cbc0cd1155))) (q (q (w 0x24221e7c5a10072 0x140c25588730a56 0x4347aa44718a02 0x794449450590ea) (w 0x207414f8c728b87 0x30a440e429f8072 0x20f62d08039139e 0x3bcc40e89d70a89)) (q (w 0x246e3cc875c8a8b 0x2492383c7071249 0x16848254ad796ce 0x172c24486ae9613) (w 0x2d9e084886a8d5f 0x2762614c48908c1 0x7fc0fd8ee31a9a 0x6ba632c5db019a)))) (q (q (q (w 0xfc45664407880e 0x24921f8c6490776 0xe46f846499be2 0x122c3c68bf6959b) (w 0xd7c14183328f1b 0x245468488628507 0x6e40df81bb10fe 0x1b0a1afc899036e)) (q (w 0x2492361c10f0e86 0x39d46d54bf79a46 0x5bc1bf80f30342 0x282c5b441a183fe) (w 0x34260db81a10be6 0xb221e7c5b3079d 0x4152691c1471fe2 0x14ec810854b00de))) (q (q (w 0x452c465454b8b92 0x1f849488d049a83 0x45c40187f90ef2 0x36ae10a826e9a9b) (w 0x36e41c58df18102 0x88c3bd438b9126 0x1c5c5a283a504a6 0x21043dc81931b06)) (q (w 0xe2c3b8893b0ece 0x224c52491af02ba 0x240c47b82538cda 0x105c91f892921e2) (w 0x172c46a814117fe 0x1d9220bc0390b8e 0x224c1c583b51276 0xefc604892704a6))))) (q (q (q (q (w 0x43c448188f71d46 0x172c20b923f1252 0x171c5ff814111aa 0x434468242538072) (w 0xe2e08b8081201a 0x29321b6c73106d9 0xed60db927b17e2 0x301220bc7311e9d)) (q (w 0x17540db918d20ce 0x32648e74765a316 0x174a3b2c1b70eca 0x126c878477b812a) (w 0x48fa602c5cb168b 0x181c3234d838b96 0x172c76983bb0b92 0x191c604923e8c8f))) (q (q (w 0x234a323c5cb1da6 0x3a9a604c85f038e 0x30143238e0f961a 0x6ac2198ba88c8f) (w 0x5320d5c2bf057a 0x3c2c07c83f90046 0x70c426402383fa 0x111485f484d838e)) (q (w 0x134c06f91d2980b 0x3fc5d482c509f2 0x98271dc3bd03fe 0x235430388ab06ba) (w 0xf1c1009225247e 0x2a12130c9250b96 0x38ec1308f1d1282 0x17bc2f585e70b8e)))) (q (q (q (w 0x12ac0b48e0f0c8e 0x9862e488f7124a 0x45c0438c0522a5 0x302c441884f0fde) (w 0x48b21e3c4ab02d2 0x22640d68117050a 0x249413083c71162 0x172447b86470b96)) (q (w 0x490c54c902684c3 0x458412d9011247e 0xecc1d88a8f1586 0xe42e3873104a6) (w 0x383c76985ef0b92 0xbbc64043c78b96 0x249c4558861038e 0x21e2542c94111aa))) (q (q (w 0x1b3c01184f9183a 0x80404380ff0356 0x172c223892710c2 0x191c2f785eb0bce) (w 0x2a1470785c911ee 0x9863238261078e 0x3ec01183991751 0x2ea41c483bd215a)) (q (w 0x111c10080ff0356 0xe42e485c70b96 0xef42f785eb0bce 0x34040d743999c1e) (w 0x2a1676e8fe31196 0x2a141e389410731 0x172447b88a1022e 0x172c323816904c2))))))) (q (q (q (q (q (q (w 0x250407d8ba88733 0x20d4444886f06aa 0x47c2558c0b1516 0x45c5428399124a) (w 0x5a413088ed1142 0x191c2f785e70072 0x383c1de85c911ee 0x24a42e389030b96)) (q (w 0x181c28742618072 0x9842e485cb247e 0xb9c64043999182 0x218446a8e8d038e) (w 0x9842e580cd247e 0xf1e2e389031182 0x9bc17380811acd 0x2bca105cbfb0416))) (q (q (w 0x277c108823f1d16 0x181e2e5923f1d1a 0x1ab45f1923105c1 0x1b3c14881ab0046) (w 0xe6412986070402 0x3b74465835d0416 0x1cc41e388e11ffa 0x17ac2f385c90b8e)) (q (w 0x172c70786470bde 0x24a44608261019a 0x9417240238072 0x29f2012c22d0296) (w 0x1632058c6510162 0x1d1c3dc85610e46 0x24ec22283c3145a 0x341436087710ee6)))) (q (q (q (w 0x135446a81c705de 0x22ac58680b1022e 0x8c2f790f11252 0x172c430808711ee) (w 0x1cfa0a5c0390b92 0x9cc13b87b91b02 0x34145278e271276 0x45c46a81c705de)) (q (w 0x43c449488ab0162 0x172c47b832d0072 0x52c25584ad0b92 0x21c47b80230bde) (w 0x191c49385c910c2 0x2bea0a5cb8923ca 0x1fa441c906f1f3e 0x82e49282991296))) (q (q (w 0x98608582fb1fee 0x2f340d280df09a5 0x179c1c18e0f01f6 0x171c01185ef0bd6) (w 0x191c0ff86db0b92 0x3d8c44942e58072 0x3e040ae83d68733 0xe6435a81ad1132)) (q (w 0x172c17281ad8be6 0x191c2e3814b019a 0x6b2172c9250956 0x171c0a580cd0b96) (w 0x6b649284ab0c8e 0x13e4116811909a5 0x38ec07d82010db6 0x179c2e480390b8e))))) (q (q (q (q (w 0x52c32385ef0bd6 0x3a9c17281ad161a 0x11ea0d6c0391252 0x46400589c317d2) (w 0x2c3407d8025023a 0x17bc2f585e7092a 0x8c14c80cd04a6 0x3a047ff40258296)) (q (w 0x31f46688119160e 0x3a047dc411d8072 0x4740b78173005a 0x172c12980251da6) (w 0x33401186470072 0x6b448140258296 0x172447b80250b8e 0x960a580cd11aa))) (q (q (w 0x29146fd402d90f2 0x8540118647161e 0x984493411d8296 0x52c4ca8023005a) (w 0x23dc01c89290c8e 0x3d7c08e40238b92 0x28ec1e28901042a 0x216c439852b010e)) (q (w 0x213401188f11212 0x171c2e58025132a 0x2e240a586470b92 0x5a41ae83328047) (w 0x172c5a28022804b 0xa1417480548047 0x110c5a6402d8446 0x14942a181b30896)))) (q (q (q (w 0xc345fd40558216 0x11bc3ce8b6c823b 0x173c64291c8835b 0xc547384223881e) (w 0x98650f8336845b 0xa6608f91a11c69 0x2492172c4c31249 0xa4449243998e0a)) (q (w 0xa5614a89248523 0x24921e1c6c91249 0x1aac49243c58d9a 0x11ee3568924878f) (w 0x1b7224ac68b0db1 0x1a2c36f44ad8d16 0x15864bf89248987 0x24922c6c6a11249))) (q (q (w 0x1a7c49245e78d4e 0xa8634582a08bd7 0x2492268c68b09a1 0x1b2c49245ef8dfe) (w 0x12e625c89248c0f 0x249225ec4bd1249 0x1a2c26544c18982 0x133e34584ce8997)) (q (w 0x2492269c68b09a5 0x131c49244c98992 0x191e345870a898f 0x1b6a152c68b0549) (w 0x1b1c492469f8d16 0xa7614e89248d43 0x249214dc29b1249 0x1a2c56446a78eee)))))) (q (q (q (q (q (w 0x1ab63458abe8d57 0x2492363c68b15ed 0x2c3c49246c996d6 0x1b365df89248d97) (w 0x2b12367cbd11249 0x1a2c61f46d98d16 0x1b765f789248db7 0x249236fcb651249)) (q (w 0x1a2c63d46ff979e 0x1c2e63789248e0b 0x31d2391c68b1961 0x2fd449247778d16) (w 0x252e65a89249283 0x24924bfc68b162d 0x1a2c62d4a1f9b1e 0x293e6528924948b))) (q (q (w 0x2492542c68b1ad9 0x36c44924a999bb2 0x2b163458c60957f 0x2492564cda91249) (w 0x1a2c7bb4a239446 0x2c3e7ba892495ef 0x249258bc68b1f21 0x3f3c4924b459ffe)) (q (w 0x2dae669892496cb 0x24925d4cfa51249 0x415c4924b299652 0x283e5078924977f) (w 0x33825e7ce771249 0x44fc4924bd18d16 0x2fa68aa892497c7 0x31da5f7ce731249)))) (q (q (q (w 0x1a2c7ad4bf58d16 0x302e34591f697f7 0x459260ec68b23a1 0x26fc4924c3f8d16) (w 0x2cfe59f8924937f 0x249262dc68b2129 0x1a2c638462f8c5e 0x31be345906898c3)) (q (w 0x2ec20a1c68b0285 0x1a2c5e44bb18d16 0xb7616e89249793 0x2492037c06f1249) (w 0x354449245bd8b7a 0x1a0e341892498e3 0x249229bc5371249 0x1a2c62f41998332))) (q (q (w 0x27864f0892498bf 0xc6a08fc68b023d 0x1a2c625431b8d16 0xda634583689897) (w 0x31e263ac68b1cad 0x1a2c53a4c778d16 0x31e687e892494eb 0x249263dcd731249)) (q (w 0x40c44924a339466 0x32963458e3c9903 0x2492658c68b1efd 0x1a2c9464cb5a2e6) (w 0xade15b892499a3 0x249232ec68b0cb9 0xa2449244b18962 0x322664489248513))))) (q (q (q (q (w 0x3ea2354c6a91249 0xb544924cd38d16 0x10d621a892485ab 0x2bc263ecc7d1249) (w 0x1a2c6984af18d16 0x13be34584ee99c3 0x2492412c8251249 0x1a2c5f2450b8a16)) (q (w 0x3406686892497cb 0x24925dccbb91249 0x3fd44924d0da196 0x303660689249a63) (w 0x24926a8ceb31249 0x17a44924d6d9caa 0x5060a089248bd3 0x2492195c32b1249))) (q (q (w 0x2adc4924d73a016 0x19e633c8924956f 0x2492635cc6b1249 0x1a2c19c486990d2) (w 0x327e64f89248673 0x2aea528c68b14a1 0x32744924abb8d16 0x178e2f18924993b)) (q (w 0x249258ecb1d1249 0x1a2c92847f38fe6 0x30ce61989249b03 0x249244bc8971249) (w 0x1a2c6454b0b9616 0x363e71589249917 0x1412671c68b19c5 0x2b3449245058d16)))) (q (q (q (w 0x348e3458d22959b 0x24922a5c54b1249 0x94c4924da9a26a 0xa66345829884a7) (w 0x4152345d10d10a9 0x52c2ff48eb91d6 0x35741d6414b8bf2 0x128426849258bb6)) (q (w 0x13460fd8a7e8943 0x1c24481808d1251 0x35763ff85e094ff 0x43c26d8c2ef1e75) (w 0x27ac43c43a98752 0x1774924880293d7 0x37ee6fc88c09bb3 0x23043dc87991f5d))) (q (q (w 0x1ed603487b49c1f 0x91438182bb069d 0x19547864e2b83fe 0x322a71dc72d0e56) (w 0x148c4844c8b842a 0x36bc53e4e3d91fe 0x36be00280cd1dce 0x198c2bc83bd099d)) (q (w 0x97c39887011692 0x1b0a72ac0690012 0xb4c4c282a70226 0x208c137820316b2) (w 0xa1419b87af0e8e 0x2491f86090472 0x230438680650092 0x1946d540498e06)))))))) (q (q (q (q (q (q (q (w 0x1b0c02488aa8d87 0x1c0c460923f02d2 0x3b9c1738f588093 0xcdc3d783ad0e8e) (w 0x2354455828502d2 0x1c744608049132a 0x12648182390e06 0x12602482430c8d)) (q (w 0x395e10a81f31915 0x6a259acb350119 0x2a4c5248e6581e6 0x26c59a88d505de) (w 0x3a1c13786b50016 0x18ac31b89271baa 0x193439886211c0e 0xd041a489031c26))) (q (q (w 0x10e4494865f1692 0x395c45587030cc6 0x12412f8245068e 0xeb446a4a93a47e) (w 0x1ba417382ef166b 0x46bc3888845129a 0x249c31586b51cca 0x2c4da8a7d1baa)) (q (w 0x22ac549820f042e 0x197c49484391cae 0xd041a38b490cc6 0x12412287030692) (w 0x48fc12f864d1206 0x37e460183308093 0x2a9c41387a10e96 0x3b9c4da8203124e)))) (q (q (q (w 0x2a4e14289290472 0x249c43c85411895 0x208c3dc8aa71fd2 0xd7419887af0f56) (w 0x22ac1428a9311aa 0x39542bc86c3094a 0x2d2432f892900d2 0x1c2438082451182)) (q (w 0x97c11c87310092 0x6a2024d23f18a2 0x348c63646c381fe 0xe8a549c7310bee) (w 0x1c5c42487c117fe 0x1ed446a8ddf235e 0x375415e8b49057e 0x97c12285ef1d3a))) (q (q (w 0x2a9e32680490e0e 0x1fac41f8d791125 0x186416184a50bb2 0x2ce470091af1dce) (w 0x19344608aa71b5e 0x198c1de89890cbe 0x2d2415f87b5056a 0x375415e82450bde)) (q (w 0x124383825f1d3a 0x240c02485ef1252 0x2a0a3dac0490732 0x1c1c1228d1f1d1a) (w 0x262612f85ef0cbe 0x2a9e02483991205 0x1c5c1aa835d1669 0x14742fb890f0b12))))) (q (q (q (q (w 0x18ac46089290dda 0x1c1c5a4864d0e62 0x97c2f786630862 0x20bc55380490f6a) (w 0x17bc32f8a7d107e 0x235259ac04904be 0x21e41aa835d1672 0xb440b48109066a)) (q (w 0x24a4773820316b2 0x1e643d588ab1182 0x9140048239166a 0x262438385ef04be) (w 0x48fc55380490f6a 0x1c5c4e485d88f6b 0xe2416191af094a 0x375430c88c11252))) (q (q (w 0x1a1c68e8b071dce 0xeb41aa8daf227a 0x193445582ef11aa 0xef412280090cbe) (w 0x17bc12f86630862 0x1ed417389890e0e 0x1241cc89030092 0x181428545d9924e)) (q (w 0x26d42ec44b18962 0x1242f7825f0cbe 0x210438b4049a47e 0x36e446a877106e2) (w 0x29b44948893011a 0x2e8c6ea8e651a12 0x10e45a4864d0f2a 0xd2400580950102)))) (q (q (q (w 0x2e441ee89030682 0x91438484610772 0x10b412a847f1012 0x97c3318731077a) (w 0x36c4455450b8092 0x24a444988d50b1e 0x42461581b28bb3 0x21e428e88d51156)) (q (w 0x35406780ed0a2a 0xeb43e485d90352 0x142c1f889270466 0x2d241ee81f31206) (w 0xef412a84390772 0x2c13380950102 0x1c1c38483491722 0x29f412283470682))) (q (q (w 0x11fc404842d08c2 0x97c02487310cc6 0x4144ff83968a17 0xe5e6dc81b31116) (w 0x148c4ff85f7114d 0x351436081050a3a 0x176639884ab0a06 0x23f47ab858f0e21)) (q (w 0x21044f985d91116 0x1c1c1cb87710ee6 0x4144ff9124872f 0x29b40778a928bb3) (w 0x21044f9871108e2 0x17640d987710ee6 0xe5c48589810d6a 0x249c6ea8e651a12)))))) (q (q (q (q (q (w 0x182443e89b523ae 0xd041a38e130a16 0x2c1a487090e0e 0x9141e08081012a) (w 0x202412a84611722 0xef423f842d0872 0x19343988b490cc6 0x24221cbc04904be)) (q (w 0x3f43a3824d130a 0x2e2c19888730f5e 0x233c452835b050a 0x93645d888d11fe) (w 0x162c6c681330bbd 0x231c48a88db1132 0x435c5028d448267 0x2af2285c58b0a46))) (q (q (w 0x2344453815f06b6 0x142e28588bd24fa 0x148c4c289ef1a89 0x220c4478887050a) (w 0x12ac099850b110a 0x33443d08df88267 0xb9c6a288ab0fd2 0x369c80e851d192e)) (q (w 0x1b0c0e7824d0266 0x8545ac88f7054a 0x17bc21d823915be 0x1c6438d871d0e02) (w 0x17c03480090caa 0x12342338d3f21f2 0x3cc403284650782 0x3b9c101867d1146)))) (q (q (q (w 0x91402487311012 0x4ce12f83970e06 0xd6c2c58b470669 0x243c44988c102be) (w 0x4d2126c8d5039e 0x21e4168852f1236 0x41449388ab121e 0x3ec0db851504ae)) (q (w 0x487c07284f109d6 0x1cc436181a9034e 0x394126890281cb 0x80c099873712d2) (w 0x123433e88a31dce 0x202487c8d3f08ce 0x14034805f00ca 0x1c6c32a82451e62))) (q (q (w 0xe5c38187010e3a 0x12412f82390e62 0x1c0c404824480cb 0x19478b865f0862) (w 0x126398825f0092 0x423a032cbaf2239 0x37e402282d305ce 0x3bc5018947050a)) (q (w 0x1cc4100800b165e 0x1c92034c51d0772 0x39639889790c3a 0x14742f7806500d1) (w 0x3b541828dda80cb 0x17dc03288710402 0x1d1c4f98d450a3a 0x39485f8773020a))))) (q (q (q (q (w 0x36cc48184ab02d2 0x274447b88c1128e 0x1c0438180492132 0x17bc709871b0e3a) (w 0x34fc0408b910cb6 0x10b422e83c1077a 0x9aa032c4310e62 0x19602480650406)) (q (w 0x69a034c7011205 0x249a072cdad030a 0x27f40da4133a42a 0x380c66084a2830b) (w 0x23dc4e88eef19b6 0xa140c28105022e 0x20404a81691156 0x9ac13682150406))) (q (q (w 0x7ec03490991182 0x1240328661251e 0x17bc70987010e06 0x6160f58dbe80cb) (w 0x4762126c7031e7d 0x384c31482e31d5e 0x3f142b1425f8bde 0x2b1a152c5831876)) (q (w 0x23042f7806902d2 0x1e4c03242e38e06 0xb8c1aa872f0092 0x230487888ab054a) (w 0x97c03487010e06 0x1fa43f1874b145a 0x316437783c11a8a 0x147470986210c52)))) (q (q (q (w 0x17bc03488f70956 0x188484c4065a132 0x17bc70980651d6e 0x42646f690f080cb) (w 0x1962f78e1300ca 0x8c659584ab0461 0x21c212fc3b9238d 0xac45942a583d6)) (q (w 0x3e2c011905485c7 0x10c62a68da8872f 0x16f2048c5c90121 0x3c1c79344a3a48a) (w 0x120c74a450b83ca 0x7942858d850b6a 0x158e80881268a17 0x52a32dc6b30dd5))) (q (q (w 0x2104389465f9c12 0x11f432f467d8f76 0x11f62e581e5217a 0xec232fc5a300dd) (w 0xa8c47a471986f6 0x311a151c6571772 0x1c76500871b8cae 0x249c487898f1785)) (q (w 0x373431581cf18e2 0x119c5588ead161a 0x1acc62391030d02 0x1cb465c8cc9071e) (w 0x195c37f87010e3a 0x18fc6ab86888e4b 0x2ee487a85a9185e 0x16a638086570e4a))))))) (q (q (q (q (q (q (w 0x369a24cc4990d11 0x48fc340843b0dde 0x1cb466490c90d13 0x1c7638086570e3a) (w 0x20f488b47259c8a 0x468c47b4793836e 0x39a40aa8d35158e 0x5f63808dbd02fa)) (q (w 0x1734561838b11ed 0x13a43c9817d0b9e 0x30fc5008cc90db2 0xe541c2835518c2) (w 0x2bdc3928657188e 0xa1470987010e3a 0x2bdc1c288c10b52 0x5f62d487010e3a))) (q (q (w 0x4144818a9f1181 0x7fc19188f7029a 0x40a191c1fb0596 0x1e643f3882f1a86) (w 0x3b5456d8faf0f3e 0x23dc0db83230616 0xc2e3818f728207 0x20744ec817d0205)) (q (w 0x124c3424103836e 0x12b41df8ebf039e 0x6dc4ec865703fe 0xe2e75f91168647) (w 0x40c38d832309ee 0x6dc40e89d90cae 0x276432b838a8207 0x40c35981b7103a)))) (q (q (q (w 0x3afa081c657188e 0x7fc356865714d2 0x124e5868d188717 0x1c6e0db89d9222d) (w 0x126c5a981d511a9 0x440c24983bd0e36 0x195c081838b0d02 0x2c5a081c1b713b2)) (q (w 0x40c0eac1ff070a 0xe5488b41038cae 0x1cc401c8af70927 0x40e0db89d90206) (w 0x6dc4ec80390925 0x195c2f7908a8e37 0x17bc399871b8e36 0xe3c24941038206))) (q (q (w 0xa7a249c1b7053e 0x17214fc103036e 0x3a5c88b80791b5a 0x1cbc35684f7183a) (w 0x445a02ec1b703fe 0x3914191805d0b72 0x19e40ea9103188e 0x124c14f89d90cae)) (q (w 0x1760db817d0206 0x276402e91cf140d 0x1c6a081c2cb036e 0x40a14fc73115ee) (w 0x2764555829f0a8a 0x445a081c05d036e 0x2aac1ca81b70a8a 0x176081805d071e))))) (q (q (q (q (w 0xe3c02e8039222d 0x356202ec103072a 0x40e0db90511456 0xa7e02e85db222d) (w 0x195c8f1863f0931 0x235402e829f12fa 0x40a14fc05d0bb6 0x17602e829f0072)) (q (w 0x1cbc36886ef16b5 0x3a9491f41038cae 0x40c14fcda70876 0xa7a081c3950cae) (w 0x3c1491f429f8cae 0xa7c49b8b4b1876 0xe2c081c6570206 0xc8e6228c40853f))) (q (q (w 0xe2e32b8e131876 0x3ebc3cf87491285 0x230408288d505de 0x2552249c5151206) (w 0x491c23388bd1076 0x126682e886b0d0a 0x37d4413877912e1 0x1741658a8b0932)) (q (w 0x2bdc632873103aa 0xe2c39781030d66 0x240c27d8657072a 0x124c47b449982fa) (w 0x75402e817d0932 0xa7c57b8c650e62 0x40c0ff84ad09d2 0x195c1ca838b0e5e)))) (q (q (q (w 0x40c7228103124e 0x40c2f790388207 0x33f474886848207 0x1cb4771832703d6) (w 0x176c32b81fb03fe 0x1cba14fc38f13b2 0x7fc25683bf105a 0x22621c5c657188e)) (q (w 0x43021cac8c72282 0x43fa249c2851f8a 0x221445d88bd1172 0xe54249849991ee) (w 0x139c1c5439591ee 0xe545fd85150e5e 0xc9c0f581470276 0x1c0c2f78ee305ce))) (q (q (w 0xe3c4ec829f0e62 0x7ec0ff82cb0bb6 0x40c02e817d0cae 0x20e43768926853f) (w 0x206c1ad90588717 0x224c46a88c102be 0x8fc539438f9206 0x5f4551838e872b)) (q (w 0x1c0c14f810300ba 0x96c4c644938bde 0x369c54a8c970966 0x246417688790cd2) (w 0x5f40fd88d5071e 0x1c0c14f810300ba 0x195c2f784931d4a 0x8f454a44938596)))))) (q (q (q (q (q (w 0x23042dcc1fb0a8b 0x337c6d346ad8596 0x19a46e586890d0a 0xbbc83846898cae) (w 0x1ee440d82e905d6 0x2b1c3d787ab1046 0x3d2c44888d306b6 0x174123870d0d12)) (q (w 0x5f4249829f0206 0x233a344c6ad050a 0x195c75246ad9a72 0x3a842ef88bc8da3) (w 0x1ba435987270b06 0x1ef43df894d0ffe 0x231c82e88b50746 0x23fa377c6810c56))) (q (q (w 0x1ffc56385df1e52 0x1c6e3dc87bf0f56 0x221c2ef815f20b5 0x1c6c1d18b75119e) (w 0xbbc0af89088e37 0x1d2c56386ad213a 0x1c6c50385df1006 0x1bbc2c18ea10596)) (q (w 0x2bdc1aa910308ce 0x5f408186d103aa 0x17414f84930d12 0xe8a38dc2cb0cae) (w 0x232c38ec6e9129e 0x1fa392cfe311da 0x10ec79a407f8926 0x1fc249817d0e4f)))) (q (q (q (w 0x233c60f88fe8f27 0x2b1c41a87af1212 0x1c9460e88f71f8a 0x3324359807f0f26) (w 0x18ac377871b12fe 0xd54881868108ce 0x1a243688af703aa 0x1740be86570596)) (q (w 0x756249829f0206 0x369a344c2ef0e39 0x1b465dc84b30cd2 0x174493868911a9) (w 0x195c340862b053e 0x24dc30288968ddf 0x3a945dc90f52206 0x124c32b82cb0dde))) (q (q (w 0x1a22377c32d03aa 0x195c18588c717b2 0x1a24493430b80ba 0x16fc217867f0c56) (w 0x23041c28f8f09e6 0x40c02e817d0cae 0xa7c46a86ef0616 0xe1436888be8617)) (q (w 0xc2c47a867fa192 0xc2e0ea86570dde 0x1a141d184671379 0x22d445e867f20ba) (w 0x1ab233fc3850cae 0x1d2c4a68333228a 0x177c40187fd124e 0x17414f85830cfe))))) (q (q (q (q (w 0x139c23d827f08ce 0x31ac47b86810c56 0x1a1421785bf1c8a 0x195c3648cd90206) (w 0x75418586b302fa 0xcce48782cb0926 0x24dc5ba82e7141d 0x223c29b91030f72)) (q (w 0x1b242c1867f11fe 0x1ab666c83850cae 0x240488185371709 0x432435686d11122) (w 0x33642c1867f0666 0xb2c18586b30d92 0x40c02e817d0cae 0x1760ea8493053e))) (q (q (w 0x17432b86cf207d 0x10bc342405d83aa 0x1ca4279807f0b7e 0x124c02e83550e5a) (w 0x17632b817d0206 0x6e167801b0599 0x9ba03fc6552305 0xa5423d41d58ef6)) (q (w 0xa7e31c8a32852b 0x1872185c3ef1bd5 0xcce2db8fc10722 0x223444289571131) (w 0x21ac34788728927 0x356428e84930372 0x2da40db849713da 0x3344558dbf0072)))) (q (q (q (w 0x73401588f7149a 0x29342d0858313ae 0x124c2488e948927 0x2da452685af0b66) (w 0x2762199c333036e 0x672248c5f3036e 0x6dc3f683f9135a 0x17c424885f30666)) (q (w 0x17cc4eb8d0b1d52 0xccc75480390b66 0xe45598332833b 0x3645944333833a) (w 0xe6454c8dd705ba 0xae406982a081b3 0x132a15cc34f034a 0x1ad4421449189ca))) (q (q (w 0xa6614c88ec8927 0x219479581d10bbd 0x369451c41d1922e 0x13ce7c68200892f) (w 0x2d2c29bce131cb9 0x384c80645af8c66 0x16fe10a85b384de 0x496a265c4e70995)) (q (w 0xa145cc467f9c26 0x1a3e28e88ab1a86 0x3a5c2a8873b077d 0x14122a8ca691696) (w 0x1ab63f387ff0bba 0x2452364cc5d19ad 0x42ec48746cfa146 0x19cc48746d19206))))))))) (q (q (q (q (q (q (q (q (w 0xef424a46ef9252 0x1fa43d08fe4892b 0x1c967098bb48e37 0x1b1238dc71b0a01) (w 0x1782394cc31192a 0x163c518479388de 0x1ed65a590f08f5f 0x26ec86b47c9924e)) (q (w 0x168c75847eda136 0x2e3c09c48098b8e 0xbbc29186768273 0x20766728e209037) (w 0x208e56b8bc909a5 0x20b627f89f90dd9 0x1744679896f04a9 0x21f604b8c069087))) (q (q (w 0x225e0db81a30be5 0x21f62e8887d08c9 0x3f7a451c16922bd 0x228c4a1484d909a) (w 0x259450d890e9147 0x28fc16c90990912 0x10a4005806d04e2 0x141c092887d08c6)) (q (w 0x36c4b380db0ba2 0x49643e8507024a 0x49406d8b8f0251 0x15b42fb42d98ede) (w 0x18c02d88968853 0x18403581a280b7 0x15b63028c9e8347 0x29cc1ca8b790402)))) (q (q (q (w 0x134c04b873114ca 0x49616c812501b6 0x68a269c7f505b1 0x228c481476f83be) (w 0x134c6cd47f59182 0x366a092c2d9024a 0xb6409285cf081e 0x33342d88502824b)) (q (w 0x23dc20783c1094a 0x388216cc56f0732 0x168c1f683f3011e 0xb640db8beb19e2) (w 0x23e1cc85cf019a 0x5540ba8bff2525 0x12941cc808f0afa 0x103c2e783c1019a))) (q (q (w 0x2de451f408f91ee 0x5d608281b30102 0x5d40db85f91c41 0x3dea0bac5cf019a) (w 0x384c66782d99762 0x1fa43bc817514f2 0x1394273850307ba 0x23c26786ab0776)) (q (w 0x4142e7882311ee 0xbc09483c1094a 0x23e092851101b6 0x36aa03bc1db00ed) (w 0x13341dd83dd012e 0x144406d802f011e 0x494017800b024a 0x485c49a408f81b6))))) (q (q (q (q (w 0x21840e4890e824b 0x2414332890082eb 0x134e4a288da87e7 0x36c0478e8b025d) (w 0x16c66d084fe8adf 0x1aae6298ded2131 0x12dc12a82e51c26 0x366c2b785d10a22)) (q (w 0x208e2b785110ba2 0x384c411840f0d55 0x2a355c56f05ca 0x36c3558ab1154a) (w 0x208c20784b70ba2 0x228c44e46ab8ade 0x24c45394823914a 0x14442e88dc5012e))) (q (q (w 0x21f6355856f0a0e 0x144404b893104e1 0x15bc43e86ab0ba2 0x2c013846490fb) (w 0x144436d83bd082a 0x21f42b785d10a0e 0xd4a36dc6ab01b6 0x1b41fb8cdb0bce)) (q (w 0xbdc3838465193a 0x2c6a036c0970ba2 0x174484c806d00c6 0x1b6c25c88430a0e) (w 0x4262031c56f0a22 0x100c3fa406d9c82 0x18c2e884a51b36 0x15bc28886ab020a)))) (q (q (q (w 0x12e4243817480c7 0x1b4031856f0db6 0x12e442185070ba2 0x18e2b785110db6) (w 0x2c2e880271fe5 0x15bc03186ab0a22 0x36c6e1402781b6 0x3fcc6ca846280c7)) (q (w 0x15bc28885d100c6 0x60c2144063804e 0x1192036c5d1096e 0x16e02d85f30ede) (w 0x102402d8a590fe9 0x122c0c18d2509d6 0x1b423184030906 0x1409380971b36))) (q (q (w 0x141c288802700c6 0x414047856f0ba2 0x3332013c0db094a 0x1334267840f0732) (w 0x143429a896a80b7 0x181416140638ba2 0x23e788924a80db 0x3340029175024d)) (q (w 0x1ad409240db9fda 0x15a161c6e90dda 0x1bb217bc90322a2 0x1ff44a689270266) (w 0x119608687dc8853 0x86a266cb051c51 0x3342ed8f13136a 0xec41be80b089d7)))))) (q (q (q (q (q (w 0xdf62688a828163 0x9ba283c6b308f5 0x426c3dc893b21a6 0x9fc101834f06aa) (w 0x1812286cbcb1ac2 0x2d8a21ac5ef086a 0x6f408b8577127a 0x4d446281368a23)) (q (w 0xadc0d2456f883e 0xade0b884c9149e 0x163c7e283670099 0x13265f884cc809b) (w 0x39044e88aed0d09 0x2f740138eee899b 0x344436dcc910d57 0x446c1978bca8edf))) (q (q (w 0x4892197c2ed1fd2 0x41463147dd8652 0x14e435547f595ca 0x160c23387f49087) (w 0x172c1e785f68feb 0x21f650f8940879f 0x48aa44bcba11779 0x3c0c35548b986b6)) (q (w 0x1de481681b2917f 0x1aac298896a918b 0x2342298c5cb07a2 0x2a469c9170056) (w 0xb740bf48f58536 0x25161bf90089203 0x9ba4a7ce130e0d 0x35ec0cc4965841e)))) (q (q (q (w 0x25be756868492cf 0xe8a4bec1410ba5 0x6c249ec1af127a 0x27ec68249499292) (w 0x3f1459d8df292ff 0x2cec0d74981865a 0x26363028b0a9313 0x1bf42ff86451b09)) (q (w 0x263e18f82530a9a 0x3fea4d6c1b71cf5 0x26a446a89bb8cd2 0x21341db8e891632) (w 0x26b40a08fc10b96 0x3ae42de8e9a937b 0x100405c83df033e 0x3614744803f0c8a))) (q (q (w 0x94c2ff884d0b6a 0x6dc0a080230b96 0x3f0459186a103fa 0x26a01fc9ad137a) (w 0x9bc745877b103a 0x8c4c740b99dce 0x54c0a880cf0172 0x39ec35386fd046a)) (q (w 0xc7c0db81fb0282 0x25454b40b9807e 0x6dc4be904f0076 0xfc05c85470a9a) (w 0x250421a88168077 0x17a487a8b650a8e 0xfe18f81410e62 0x2e61078f971351))))) (q (q (q (q (w 0x25f405c8f132131 0x77c4c7403f807e 0xfc0118fab04a6 0x50427e403f863e) (w 0x2cfc8228b648173 0x1e5422985d2819f 0xc2c2a984ed15fe 0x1cc42f48f0f0c4e)) (q (w 0x2e4067822b0466 0x31e2067c141007e 0x5460a08731143e 0x17a40a880cf0c09) (w 0x504398887c819f 0x23dc438850082a3 0x181431383c10fc2 0x8cc0a0851d007e))) (q (q (w 0x54e37981510456 0x54c3fc9197121d 0xec05c80cf0a3a 0x67e90d88b282a7) (w 0xfbc185c9a92131 0x154c32683f51c36 0x50435986a10e22 0x54482286f8863f)) (q (w 0x486c3fd8841063e 0x2e40a9851d0b12 0xc7e481803b007e 0x7ec3328efb1221) (w 0xfbc4d443df921a 0x18ec37c86a10aa6 0x54c18f83df07eb 0x50401f80b9019e)))) (q (q (q (w 0x54c0a083f4863f 0x24ba0a9c03f0172 0x24840fd86651df6 0x54e067831f02a6) (w 0xc3c14d81291f75 0x25f45c78141007e 0xc3c90c81530172 0x1cc44c6415382a6)) (q (w 0x26cc388431f8282 0xfd6067892887bf 0x22ac57183c10615 0x149490d87f90fc2) (w 0x100643c814111ee 0xf7a21ac8410e21 0x119c87082690c9a 0x1acc2c484010f2a))) (q (q (w 0x32f40a088f71646 0xec01f80cf02a6 0x2e4487890307ea 0x49433b88dc8077) (w 0xfe177892f122e 0x2041e08ef70c4d 0x1de43f08d050a02 0x45c10788030ff2)) (q (w 0x486c01f88dc8173 0x23dc29188ab0172 0x2eaa01fc03b0282 0x3b6205cc5870b0a) (w 0x16245b940cf8246 0x2682091c8d1119e 0x8020a9c8f7020a 0xd4472389af128a))))))) (q (q (q (q (q (q (w 0xfd6709872884d3 0x2ee4200c6050d51 0x31bc2bc4453a1ea 0x160c2f1915089fb) (w 0x17a66be86828b6b 0x43c2322c5c7121d 0x459c46046a78b9e 0x842354c0871126)) (q (w 0x20764ca810506b6 0x217c428917b02b6 0x35343548853109e 0x178440187790cd2) (w 0x191429185c71d52 0x1aa62e688f7124e 0x2df44fb881d10a1 0x56c334843f10be))) (q (q (w 0x191477f86a8903b 0x232a354c5cf11ce 0x2824066827f1172 0x45ec5d381051142) (w 0x468242fc7790e96 0x17842ef851d1b4e 0x333c3eb86be90fb 0x1c5402586b30556)) (q (w 0x1f1c0e8882906ce 0x147428f85d71b4e 0x215c23b84750dc6 0x160c88f8da68baf) (w 0x175c71285dd11de 0x2224398887d08ce 0x217c401884921e2 0x173c45b88891c46)))) (q (q (q (w 0x171c75485cd11ee 0x48ca2ebc6a90c8a 0x16ba34cc6990b32 0x178c48c85cd0b9e) (w 0x11bc40e88528b5f 0x16bc28e85e11e5a 0x173447b85cf0cd2 0x1aa432285c71d52)) (q (w 0x43bc2c190dd0bae 0x8022d7c6450bae 0x178e83290f72206 0x35e43268bdf2539) (w 0x11bc42985e303a2 0x177c28e84671e5a 0x212487785af0bba 0x19142e38ea90b9e))) (q (q (w 0x2ca0e8c5d70d52 0x9fc5d381051412 0x12c0ad917b22ce 0x3cb42378f2b10a6) (w 0x59446c85e08b5f 0x16642ca88850362 0x16bc2ef8699067e 0x3aa42e688f70b9e)) (q (w 0x175c35486450b8e 0xd22d7c1d10ef2 0x28c39c82250e9e 0x3140b28115014a) (w 0x21c5f08b6d084a 0x1564442884f0b36 0x1d543bc85d70262 0x177c2d7870d03a2))))) (q (q (q (q (w 0x3aa42f0851f0a42 0x173447b86450b8e 0x44404490a4806b 0x28e8bd9167022a) (w 0x214c931808719d9 0x177c01a85970146 0x3aa42e688f70bc2 0x1de42eb86450b8e)) (q (w 0x28046b5403583a2 0x436c2f1854f192e 0x1cc42d7803508ce 0xd635486450b9e) (w 0x282442a827f1171 0x2e9c08280b3019a 0x213c0ad917b22ce 0xc446ed40a390a6))) (q (q (w 0x41444e8a67014b 0x2db468291670cd2 0x1b1a062c08717c2 0x175a0e8cb4b1d2e) (w 0x1de43a580a3018a 0x191435480351006 0x173447b85c71d52 0x29444140c58b9e)) (q (w 0x34143348a67020a 0x3140438be116da 0x200c3bc874b0146 0x191435485d7006a) (w 0x3aa42e688f70b9e 0x459c7f340358b8e 0x467c911808716da 0x173447b85cf0147)))) (q (q (q (w 0x2962e380351d52 0x243c062c5250bc1 0x39c0c6422591ee 0x362404f827304ee) (w 0x1dc43b3835b1bd2 0x243a04fc93b0f72 0x24ec3fc822508de 0x3aa401a80a510f2)) (q (w 0x232a073c5c70b9a 0x11dc477809f0bb6 0x31486d8e2508ea 0x3b5c43788b71c46) (w 0x23dc2e780e711c6 0xd42e38ea90b9a 0x39e052893b0ff2 0x223c79680c510cd))) (q (q (w 0x29449d87f901ce 0x3aa42e688f70b9e 0x2dd2052c0350b8e 0x2bea073c8d105f6) (w 0xbc413f82850a0e 0x39c06688a708d6 0x254c4c587b9094a 0x2454043815b1276)) (q (w 0x238c45e888f1fb2 0x3b542e78731018a 0x3aa401a810b014a 0x39e2e688f70b8e) (w 0xbc41c5801f0c1d 0x1e0c06688a108ca 0x27dc3c088cb0e8e 0x164c04f87730ef2)))))) (q (q (q (q (q (w 0x22dc711919f11da 0x464c796847508ee 0x42c073890f08de 0x3b5475488f70b9e) (w 0x17342e38035014a 0x16641b382a8813f 0x200c3bc80a281cf 0xd475488f70b9e)) (q (w 0x21ba051c5cd0b8e 0x28c04f88750f26 0x17342e780a51daa 0x218401a85c71d52) (w 0x27cc21f8ae2813f 0x35342f040a38ee6 0x6360f38c98814b 0x6ba112cfc3200d))) (q (q (w 0x2b7a212c2cf13f6 0xf4469b446b94ee 0x1aac2a08bf48a0f 0x14c12c88108a4b) (w 0x1c5c0638015083a 0x6bc61a85650326 0x24ec3f587671082 0x562c787b90f76)) (q (w 0x435a063c5c711d5 0x15443d425992b2 0x107648881cb11f2 0x40bc10a845904dd) (w 0x4240e1928a8a9f 0x168c204456585da 0x28c22189928b27 0x33445680a3814a)))) (q (q (q (w 0x10748f581c511ae 0x244447c88e910f6 0x45ec4e388b8814b 0x110c8848500883b) (w 0x1ffc4af443f887e 0x426a2cdc5dd0b2f 0x3fe44f145afa14e 0x178e5e787ba8baf)) (q (w 0x42aa2ebc5d71c15 0x175a307c8c324f2 0x20846fa45d783be 0x3d607a8db68c8b) (w 0x109234cc5cb1a4d 0x141c84c46a9850a 0x181437046bfa1e2 0x486c15580b88e2b))) (q (q (w 0x25343fc86eb0bba 0x43043b9893b07c6 0x45c5d38b7d16f6 0x235c84181cb0e73) (w 0x2e23a7c92d115a 0x177490d82ab07ce 0x25343fc86eb0dda 0x2dec21287731276)) (q (w 0x46c28a40b9835e 0x1d561bd81988237 0x3d423c1c27f059d 0x131e4d08b6f098e) (w 0x35ca3c9c1411969 0x173458e47d78e0e 0x20763808b089023 0x303238fc0cd0e3d))))) (q (q (q (q (w 0x17bc6a848298bde 0x21563818c16909f 0x33ca0d0c0090341 0x7240d648578ba2) (w 0x7262e4850a835b 0x25a2152c0cd0549 0x6fc768450b8bb6 0x21f638489a290bf)) (q (w 0x3a6a461c7031905 0x172c82348d983fa 0x6ae0ff81aa91d7 0x13ca02ac1c500a9) (w 0x3f4c79f44f394ae 0x5060a08be291f3 0x1e3a054c7310151 0x29346fe478f8912))) (q (q (w 0x24862e78b14921b 0x23ca179c03d05e5 0x1c0427745058a0a 0x1ab627d86ac89df) (w 0x2dba479c0cd1659 0x3b9a4a0c6ab19c2 0x25c39b4969842a 0x103c00285cf09f6)) (q (w 0x388449585f29317 0x15e40ad87f48be7 0x2304449890f0c22 0x2ac425b8223039e) (w 0x3342e78c2908c2 0x262c47b8ae714f2 0x46e404b840f12d2 0x25a484c41cf8b9e)))) (q (q (q (w 0x7ec10d41cf839e 0x12ee04b84ba8447 0x3b9c7928a7d2131 0x3334380826d047e) (w 0x2b7c2e78d9b0976 0x8fe0e78097081e 0x60a25dc2570e35 0x118449c8af9240e)) (q (w 0x25c20786110b9e 0x2c14264839a8307 0x6dc11b839b8762 0x184466687090e02) (w 0x15e211bc097081e 0x245388df700b6 0x103c04b85cf08c2 0x2d3202dc611047e))) (q (q (w 0xe6c0f388711dc2 0xf04487805b072a 0x173c23084671b36 0x184466687090e02) (w 0x8fc47b8097081e 0x224a1cdc237039e 0x23043f4877916c6 0x21c40f284a50a06)) (q (w 0x2be420481830af2 0x366c1e089390736 0x184466687090b9e 0x8fc47b8097081e) (w 0x29f20c1c237039e 0x3b9c1ca82379e4a 0x173c6cd81cf0306 0x103c3088ccd0e02)))))))) (q (q (q (q (q (q (w 0x8dc7734183812e 0x1c040e78d9b046f 0x103c3088ccd0b9e 0x48121cdc395012e) (w 0x44dc88b471b926e 0x12ea3fac1b723e6 0x1dc4388e6d19ae 0x1de47b8c8501fe)) (q (w 0x22ac3dc828517e5 0x53207fc3a31182 0x185407e814f015a 0x235407f82e7025e) (w 0x1c6c3fa80771486 0xf0449c8ebb090e 0xe64384870108c2 0x73c79282030306))) (q (q (w 0x3b9c5ac820f1b36 0x1411f87370012 0x9b402f82390b9e 0x25c2078611199a) (w 0x45c4e2910e80bf 0x2be42bc84a51156 0x3b9c101805f00b6 0x333438483990736)) (q (w 0xf0411f88f70c22 0x173c04b8d9b1272 0x249a02dc1cf081e 0x22ac46a88c1211a) (w 0xb3c44f405f9252 0x1fa43e087a10746 0x134455740778a06 0x3f690a8b7c815b)))) (q (q (q (w 0x15ea07fc2631c61 0x15ba0a6c39905ca 0xa1c3e2418385e2 0x3620e7c2cf0d6e) (w 0x182c6ce423f8fae 0x252c366830504c7 0x103e10a8e9e8737 0x121e56180811049)) (q (w 0x29b40ae84ab0291 0x273225dc89b1216 0x340c37544d18b96 0x18cc0e8460b85de) (w 0x8c7b08ea683a3 0xa610980290c23 0x8642e485cb0b65 0x86474586ca8427))) (q (q (w 0xa66c182130052 0xcdc1ab83590f15 0x6c43b887ad158e 0x41641d24213850a) (w 0x146028878a8433 0x1c5a2d9c0832065 0x1772127c365049e 0x1f843ff84ff1e3e)) (q (w 0x35521b2c7b90f7e 0x4dc05f85010026 0x1e7c3af87490fce 0x5b230ac1091796) (w 0x13c09b80bf001e 0x3c2c384e0817f 0x4d42ee85e107d2 0x1e7c3af87ff026e))))) (q (q (q (q (w 0x356c1678425009e 0x15ba0b6c109038a 0x17742f0800f02ce 0x1ffc09b81af1326) (w 0x4240e2875f0e92 0x161c3468b72801f 0x1cd43e5828b02ce 0x3ac3ab87590f22)) (q (w 0xfac00880c109c6 0xaac0e28137026a 0xf9c0e780c88183 0x17840b380170b0e) (w 0x200c0d789930bba 0x3043ae87611276 0x1ecc37682d10556 0x5b400788370f3e))) (q (q (w 0x30629781c50212 0xce1f480a10065 0x2c143438233064d 0x171c2fd40a18766) (w 0x73e24880e28193 0x2d72145c1cb1169 0x1e744bc42ab8a46 0x88c13743e78b12)) (q (w 0x30e43764223848a 0x1f843d0882f08ca 0x39ac1e085010fd2 0xfa6178810d1c26) (w 0xfae7d791b91181 0x1e6441791fb0dd5 0x289c17883eb08cb 0x138676c800a87d7)))) (q (q (q (w 0x2eda1f5c10907d5 0x29f2271c73b1922 0x448a1b4c63306d2 0x23822fdc73b1922) (w 0x17ec87846178c2e 0x1a362e8923f0ba2 0x384c49491431a75 0x177c3fd88410e22)) (q (w 0x119c32686b30582 0x48fc5a58ea509c6 0x17342e4897d0d1a 0x424212468d8ba2) (w 0x174434690f08d6f 0x1c462e890f08d1b 0x1c6e7098da3247d 0xb0427146418c82))) (q (q (w 0x80491f85fb8bf6 0x17444be87110c82 0x42d2320c5c90b9a 0x43c48fa87272072) (w 0x1744398868d0c82 0x172448785c90b9a 0x1a3617886b68c83 0x1a3235bc9131bb5)) (q (w 0x119c615468d850a 0x1e465af897b0e23 0x2043ced29f04dd 0xbec33b88e90f22) (w 0x232c476886f231e 0x1adc91f4791819a 0x92447790390402 0x25ec3a4895f06ba)))))) (q (q (q (q (q (w 0x40ac878879d0102 0x466c46587910242 0x17443208fa30e62 0x3cfa124c0cd09f6) (w 0x92491f8727042a 0x17342e4832d0e62 0x9262e683d90ba2 0x1e4656389992135)) (q (w 0x2354449917510f1 0x83c71d82008f3b 0x1c9c79f89291886 0x25f43988e1321e2) (w 0x1ece2e485cd0ba2 0x1ec44c28fe1066d 0xd543d947c58f3e 0xcb4346879d0f22))) (q (q (w 0x162c2c48583247a 0x25f41ec8903025a 0x3e8c2e885cd0b92 0x190412488ab124e) (w 0x8e41308df88f3b 0x204137826d0406 0x232c3e287490362 0x228414288ed1fc6)) (q (w 0x14c254910684c3 0x41242ee85df0832 0x1fc43ff81b11782 0xb32254c58b0e92) (w 0xeb413582e70406 0x2b1c19b83550472 0xb36142879f0f62 0xb3425491751111)))) (q (q (q (w 0x9842038113021e 0x23b4450868d10de 0x9241ec879d2336 0x17342e8897d09f6) (w 0x9267d186410b92 0x1c6a1ecca1703e9 0x13ee91f90f10c6e 0xe048d7885f1125)) (q (w 0x47d4096464186fe 0xa4c1a781551386 0x8043208e2f135e 0x384c48187271572) (w 0x44ec27d8fa30e62 0x17442e685c912fa 0x1ba227dc5d1247e 0x2302320c3a71016))) (q (q (w 0x38ea124c24909f6 0x2a27dc3931876 0x18748e7471b928a 0x2af23cec2491f46) (w 0x9ac10191631f8a 0x804173838d04b6 0xd545058b050766 0x33445581b71b4a)) (q (w 0x1fd62c48cf88f67 0x25f43ce87b31789 0x17342e482491f46 0x3c047d145c98ba2) (w 0x45ba124c2490b92 0x11ea2e4c1b71b92 0x3612160c2c1056a 0x24434e45d18eee))))) (q (q (q (q (w 0xdec5f88f3e8d3b 0x1dde61683b30456 0x1a745b481b70762 0x145a34ecf01121e) (w 0xfe48dd84a101b6 0x491c6c2865f07da 0x17e42d185fd0392 0x1a7402182490a76)) (q (w 0x194493b40db836e 0xfe466a873287f3 0x17e481080c71f5a 0x17e419982490a76) (w 0x14ec06d854b0492 0x36c81181b70d3a 0x1a7206dc69d0492 0x36c6a4408f811e))) (q (q (w 0xccc04788928667 0x268403186aa811f 0x36c047817480c7 0x2dc21980ae811f) (w 0x2de14588bc815f 0x15e206dc08f1789 0x5d612484c502e2 0x2352145c51d0d55)) (q (w 0x17440374333811e 0x9245758e0b0bf2 0x23c0488bfe87f3 0x8843be408f975a) (w 0x1b6350806c8943 0x95a28bc2491935 0x1ba22a5c2fb132a 0x23c06d43a18742)))) (q (q (q (w 0x71c345408f8666 0xcce1fc8e9481b7 0x1404983d50901 0xe341c484368127) (w 0x6dc1d54389a39e 0x47121c6d1cf0712 0xe2467b838d0626 0x46048b68f01239e)) (q (w 0xe261248ad68627 0x150465086ab0751 0x42641c488f2871b 0xc742a08a0f071a) (w 0xe362ed88f28713 0x23cc1d98a1107b1 0xc6c2ed818d22ea 0xc741d486ab2132))) (w 0x17541c485411942 0x713 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,218254266155014),(7,129660873231895227001135129),(10,6510963001635288078020396248678415),(13,93702598165047054264844328),(14,846849518089030855946956030024),(16,1121523315909451977),(17,15101321425),(18,11585118278275161350194),(19,14161666199),(20,123710024900743),(21,139102583791803),(22,777461103686879711224725430321),(25,1188994835135143942),(26,8228234247457905778832),(27,6383294111765815763079),(28,16980386015),(29,1121518917392867442),(30,119859250954267),(31,188590712355583382149785844061628555981555139892437024),(32,10469253137),(33,10470162465),(35,100063678767129),(36,16846266539),(37,563003283695091741),(38,69290431231857410485823701071943671825),(40,234211372765085711),(42,436896997912879129),(43,2332729673507802052770283804803104),(45,14698537099),(46,139104395567159),(47,96723363845181756778397728),(49,1040449725315358862),(50,9335183041708808675494),(52,16980598874),(54,9187514493733734596722),(55,995415378846400626),(58,12618117929805699014681),(59,31905163512812197951481212663652155414),(63,139104395845837),(70,8892339555959957332059),(71,1761313),(72,123709487816849),(73,69823657419012089832390791),(79,1004423125910388880),(80,74962293083605374415929496),(81,29319698144468332349489177),(82,8855446079358685610096),(84,856730375250625764442864574490),(86,9298244486775166017692),(87,923325894273122440),(88,132504104689824),(89,927841588460568591),(91,1008911882129981473),(92,20106885871129542798737606708272775190),(94,76473745654660274002067534),(95,3189387694596430508562082309010629110825926671),(96,299610809315756342266617364505),(98,12986944724889504055321),(99,123709756219537),(100,1013430877135962272),(101,28110587807869520008265734),(102,1581239),(103,8523382168583600005267),(108,8338914727845095194738),(109,74960485185565614680776737),(110,75264524651116065562009691),(114,544759510679549847462585925770),(115,309521584070576445756839034909),(122,4462657536921223530864991035064458),(126,67704310402336725674491930),(127,137454859804845),(128,14352854951277199802385),(129,1139543208487002167),(131,544759209186050273497125691537),(141,8191327264458147045523),(142,12282306713),(143,9298276019114752237646),(145,4543799551108154024646519560601626),(146,9298276029016866521177),(149,117659959230615),(150,3579082731498452025370),(153,136354474958935),(156,8486502186835405381729),(160,559616303415044578916955267186),(161,76473265944722270825103475),(164,3394610782210772647958),(165,8302025743846790660240),(166,8191345281056015335538),(168,9003029044096224927858),(169,1040445322906222615),(181,12282314921),(182,29319808829423729850597401),(186,8117553798961654112403),(190,1139543211574140983),(192,124528251687765581784162329),(193,3122269039913937477638995475949369358056243206),(194,1013416029835419671),(198,136902150922385),(203,1581110),(204,846779545558401138),(205,15503335559),(206,9335047882586253582369),(207,871585956698595177194806755360),(208,6899897523071393882256),(209,8117481711128026448011),(213,66498631651092862805975184),(214,436899746691596305),(228,1013428127551463581),(230,105563586494497),(231,4422102624257213091369524367876211),(232,5111783787106089102680146289229939),(233,4612122915974116999197),(234,8265145767599912829073),(236,981890281547448353),(244,123708950913169),(249,968374537145335946),(252,222104838832168),(260,9150666051479267491982),(261,4523440386501836109656362402119705),(262,13892919431),(264,571983612040409045366091284506),(265,2332638054458734359515138187444234),(268,284745856294081232413839851546),(273,69520097636385747455000710),(274,6863017558367844589683),(276,931039717331005828323848421448),(278,1121502422638174368),(280,36574249204354882725953561),(283,9298244490073432490123),(285,517276387849255355810583870719605722005521),(287,8338914727844826472562),(288,5755798532196380442646),(292,1827031),(294,139105066647718),(295,114859537981668596111482906),(297,1013432524591038578),(298,8892330559207405863110),(299,1116998272919207993),(300,10588976087196683132960),(302,76473413541193956875018385),(303,1117015867454496920),(304,5030547671036954316114049481572378),(305,8043757814918409552055),(308,619026846056050999647542558854),(314,1117015865776078881),(318,4132304886632550826000),(321,11585073224685896048666),(324,623997044324473749822541799538),(325,127008023109721),(327,968375087236817043),(328,100617462112370),(330,9224471030625125965938),(331,9224214310602019102867),(332,41875712414885004146464739614200889376),(333,100617327632498),(334,102816350888050),(335,9335174024612338540658),(336,819754100241612915),(337,9335174030110097776754),(338,1013427576855863319),(340,309521584070576447957808676896),(341,10588976087196347531296),(344,14020088496554242416693),(345,53174921293816300060066955865673089034),(347,544759812652633238847762882674),(348,5071147151356616597222010668662899),(349,1139548159443640499),(352,1126015367980163186),(353,7626810007714493832351594782195768),(358,15791282185049337159706),(362,1121528813870391410),(363,102816686727334),(364,74962256293718160636829811),(365,86446424282631552240975886),(366,1126024162059640946),(369,7896075761092322623542),(370,120410953375858),(377,708167595791415050852201144334),(379,5111706996737730259243737069240352),(384,106114147680398),(387,132505111470253),(388,1121520016166199441),(389,136905305407657),(393,794657),(397,1121528811319795827),(399,8486506696482615648370),(401,1085497268072366281),(402,1116998273120780440),(404,1116994424628682904),(405,968387731620257906),(407,792375327445592968764011765785),(409,8302016736099256500381),(412,76171514199764863985188979),(415,86447494099214436525146126),(418,554659400526547804383476924430),(431,1117006517511323681),(434,53340344482982234131238060359843840022),(436,9298280541963484070003),(438,1139533313822064808),(441,14905532195049669197853),(442,37478951172067865624117276),(444,2535600813381616239697596120277017),(446,9298276038363789598892),(452,1121514517668503649),(453,1945691385445941304),(454,9187564042674343723192),(455,539799892430658722243904200736),(458,13892952203),(459,1013430876128878737),(460,16846119026),(461,75567051186365409569185906),(464,63145956778113885530151118148204986424),(468,16712016078),(474,1008901434487865377),(475,927847086555775009),(481,136905640812658),(482,139104664068210),(483,1126034062429274226),(487,9335092956520511045839),(491,3394610782210772647950),(493,1558296054712647739),(495,1589839395724034140),(499,37782510941179011878092814),(500,69819930712773014048923673),(501,67103463207514986716258329),(504,614091105863399086081110040744),(505,131956832157786),(506,76171514199764863515476083),(510,15237447501882203758617),(512,1099004767882682482),(515,58334913813285427608764438),(516,1013430876330533017),(519,1121528813870047413),(520,139103657795805),(521,309519770017737215012013080598),(523,122608500039853),(525,34760233285631687147348018),(526,3578961116714380795926),(528,940872213068901044927098134600),(529,25390430908734917042307085),(530,2066283061724913549334),(532,13024518331898813669432),(533,999920627204333703),(536,1121520014421336178),(538,1878069771875745884),(542,100616723685511),(543,26599578129825671523074070),(547,14362984617),(553,9335174024063052259442),(562,11475009787481610190904),(565,571995401576583102792582938762),(566,72846267147485091458572488),(568,846825948315481241548315213846),(569,279803768429039435723697618954),(573,1126034061355532402),(574,75263934238195073376559248),(579,23021438677869666550374080237026789085668188618778),(584,981904030141407347),(585,37783396492984790827851801),(586,1135043461982560371),(587,1139516820677722265),(588,554663031953063579293235757111),(590,986394433817034909),(592,36270136028414079079342104),(593,515039882756043027758930075762),(596,583944648542483942448531215126609510154246),(598,1117027411990839411),(600,9187564036076602826866),(601,16175046873),(604,118211795902578),(605,5111721883150033908855731084591126),(606,120410819158130),(608,117112149532786),(609,1135041810500321395),(611,8523364149783218405490),(612,106115355639965),(613,995415378779332723),(614,72846304027460790325469337),(615,963886882650996851),(616,1013430327178813600),(617,708176663915698833779585720342),(619,846853145309220564801958363154),(622,1139548159443673269),(623,47189460052425859396275059923991371802),(624,69823546725036849028481158),(625,1121530463808970967),(629,9187564022331902058630),(631,626471714886888568383459295347),(633,106114952962201),(634,136904768463029),(637,9335178533708450144413),(638,36890539555423013664474058918764658803),(642,6937138747480824195424324179132471),(643,74962256293718162717466831),(644,75264524637605818181296335),(645,9335174030109829619916),(646,51512655902102525793919811177362677792),(647,1040455773099507895),(648,3210026235240592629789),(651,1121520016703488160),(658,72544072590571531473723507),(664,1040455223410811022),(667,8560329699376926146675),(671,119311441690777),(673,86744006622064544204726294),(674,1035930730847641768),(677,9150449835259397087257),(679,1040455772629721271),(680,616566985868155845989258346640),(682,5030594721826719419175362844950680),(688,842271545871089778),(689,62266395009626398927216774),(690,4612203968122623287321),(694,619039540921062265702191349874),(695,381131705011954687059855483829009095147526),(699,1441187618846343197),(710,134705409581170),(713,8302021235300099137689),(715,874040981626041832441477595162),(717,30409133005208674505372812331022811162),(724,1139543211574141042),(727,36573216069578322816008206),(728,29319698144469983294922774),(729,1751930493160529935),(730,9187460452181030477917),(732,126456388042925),(733,132505111339181),(734,846779544820039794),(735,1040449175492681843),(736,1135030266232520860),(737,123708011454492),(740,9187487461138303746081),(747,1013431975841865881),(748,8523377664432269901847),(749,139104932995265),(753,6511272506593640068554884049764378),(754,529901812135089093925043077267),(755,124808731189362),(756,6899906534668695027826),(757,134705409843314),(758,12885172249),(759,16980598898),(761,1085489568873054241),(765,1121528813870309557),(771,139104664330354),(773,7626953570371634206016490975977494),(775,594277112176903336191989309465),(776,123710024925350),(778,14955600020044523243488778466661466137),(779,131956026753114),(782,12953550881),(786,710606902395427608525661249562),(790,1085491219952566425),(791,1017933924591100018),(798,8043645190834743615543),(800,4192975678860342424932223391143930295453319200),(802,126034796857414182844719159),(803,1135045109437907059),(804,16980361330),(807,37783101318056363772248104),(809,72846304027456941967335566),(813,1693488158186602552),(814,8855504620655008465011),(821,213862528630862),(825,37783101264017565484982304),(827,36574175444400737622622240),(828,16980303986),(829,13023964301730452537376),(830,1445724207648178236),(831,8892371092703496446067),(833,6936818045460960821362),(836,36574286156377732552253472),(838,36574249060222102464053273),(839,537320987417808517285672173590),(842,13651572463043227607090),(844,1013430876330262673),(845,1008919579114192929),(847,1135043461982355571),(848,136905641074802),(849,9335052420824926757018),(850,3394610782212584636438),(851,16107954395),(852,34758794281953104350101526),(853,127008090284239),(854,71284395073505132211378290059744043040),(855,132506252337312),(856,842273747176202390),(859,127005875413142),(860,1139543211104665800),(861,1085491220154286240),(863,1117024664151597271),(864,3210102802481504583694),(865,66498779238556251163148428),(866,9298280541962477576307),(867,9298280537014675341427),(868,5132066196709777698117437411999896),(869,842273746773524594),(870,9224493548622994382962),(871,9298276029017134923869),(872,554663028300166861996138143766),(875,1022573837773095336522956595222),(876,76473782579684614801621107),(877,1121523315238363340),(878,9187564043225643262066),(879,1126024165952209010),(880,76171551124775457265172594),(887,76170591286023999340290080),(895,1139540462795399282),(898,5071152112789361031424639741034611),(899,16845856882),(901,6369280797389296321101713841291323),(903,849264650346164774728439889952),(904,86749319432977110148849689),(906,76171551124777656288428146),(908,106115422748829),(909,75564763623435745344176262),(910,36574286156377732552261664),(911,9335174030109896532046),(913,1135044009322422387),(914,127007485649011),(915,1126023066776084559),(916,623997044324473768516387455091),(922,213856219643910),(923,69521425946094037854437510),(924,20106885871129542798877218848020627482),(925,136905372786893),(926,213308745809960),(927,34456525915544702910005266),(928,222652312666118),(929,224851335921670),(930,224853617901608),(931,3449143),(932,3514655),(933,3547451),(934,1860050425496748082),(935,337599988720117791765793691190697963216922),(936,3285257),(938,7121285477951719293042),(941,3350805),(943,3514649),(944,3547417),(945,102816619585650),(946,16710901793),(947,3416349),(949,37782510941179011878092822),(950,3547421),(951,1121528813870309583),(955,106115556966557),(956,3547423),(957,8265145767599912657039),(959,3187043),(960,213310893555784),(961,1396214294534086678),(962,1013428126947156118),(963,3186983),(964,1819510327235371014),(965,234211372765085706),(966,8301967184405774606478),(967,9335174024063186772175),(968,299616248522722925113529073690),(969,1017936123883069554),(970,136905372598441),(971,136901546647641),(972,3383607),(976,3547447),(978,1085494518957596841),(980,3350841),(981,3383611),(982,3416379),(983,104576695600647841765367834),(986,136904701509838),(987,67103279131938002254094475),(992,3547457),(993,11806461178465904492561),(994,129359527103597574468550682),(995,222656742391880),(996,127007553339512),(997,220457719136328),(998,436897547668373521),(999,224306009833544),(1000,436896997308579865),(1002,3099404326940615180298),(1003,1017931725836279922),(1004,3481935),(1005,282266651374322594358569009170),(1006,9150454355355189354648),(1008,3383639),(1010,284755528881373903497283764246),(1011,3514711),(1013,3383643),(1014,299610809352780439751368302624),(1015,104878779481598909382877239),(1016,3514715),(1017,968391028141899890),(1018,114852565094406982325723196),(1019,76171477306276165937881288),(1023,3514721),(1024,131956832206944),(1026,11807033205447031390240),(1027,8892344075504718160017),(1028,1013430326775996573),(1031,1139547611097473245),(1032,986407080079573106),(1033,9187564043225508806808),(1034,4132561611054912176172),(1035,15637889193),(1036,5132068666241187709777788271796374),(1037,36574175444400187866800160),(1038,1139534415481421978),(1039,37222278560237887437003879249375002760),(1040,3416435),(1041,539798078894022058797917536278),(1044,1139531664957284466),(1045,529900603208819065450215505934),(1046,36573843362474465589395478),(1049,9150666047630171045977),(1050,287236849089221411937397956634),(1053,9150593984536695742522),(1054,1139543211977171104),(1056,3416445),(1057,1121523315909517519),(1059,9187564043226314358990),(1061,3383667),(1062,105563317993505),(1063,1139531664151781490),(1066,1139544860908806301),(1067,1085485721589457035),(1076,1139527816330846322),(1080,117659959230487),(1086,1013430325232271517),(1099,517287690242628605853346771535619414253600),(1105,3357676757270472687638),(1111,554652147266809534891753209882),(1116,1414166021082071069),(1119,1040453024387555530),(1121,1139544860908806312),(1122,238055407747094),(1129,8265105218154795892800),(1132,15235236009),(1138,16108011726),(1141,1013430876934668495),(1145,76171514199764312350212280),(1146,824257147361607794),(1148,12483657863),(1152,75566202636106131213205618),(1155,128102769434758),(1158,554663031141388825653586690108),(1165,2547993),(1166,139103322169458),(1168,616566985831266862540575596744),(1170,1121528813870129336),(1176,8191336267258550116494),(1177,106390084357094681826557981),(1181,3383583),(1182,2398346976348357214230),(1183,292766964819116057),(1184,69823509831548701609443443),(1185,1288079525166710806),(1186,9224214309501433757843),(1187,999912930488696977),(1188,2398328957551801221134),(1189,1121515066753458290),(1190,3449209),(1191,16846184635),(1192,1008908577555570715),(1193,3247018815222586720270),(1194,36574286124865180886564896),(1195,36574249208860685067837495),(1196,2892063),(1197,194073399132182),(1198,3088695),(1199,1059731987518848873676346228762),(1200,1117024664621293736),(1201,9150666051479267770566),(1202,15503532174),(1203,6899856995072794116210),(1205,8191331766408306016398),(1206,119860392173706),(1207,132506990575761),(1208,10551947485560669921312),(1209,86441775180671684853588023),(1210,999913480377655311),(1211,916113412467674390415538610231),(1212,1288079525166710798),(1213,10551974509357860085774),(1214,1008928926708908146),(1215,1400667316559282190),(1216,65892212823396703455674390),(1217,1117025214578221198),(1218,11437526296992653131814),(1219,136355079839911),(1220,2213875024315052933142),(1224,8892317018168329642123),(1225,1288082823433101326),(1226,1499200),(1227,1139548161054187691),(1229,37782510824073876493189162),(1230,981890282352754721),(1231,436899197002948622),(1232,1040449725315334286),(1234,127558852821175),(1235,1121523864993988761),(1236,136904701427881),(1237,2398346971950310670350),(1239,102815814008966),(1240,100615448084504),(1242,1135044011470151851),(1243,1139513522008596634),(1244,1687655),(1245,1035911482481057825),(1247,76473745560086330155008114),(1248,37782916774043986778521632),(1249,102814874558598),(1251,2580767),(1253,8523413693231168675974),(1255,1139543211977072800),(1256,1040449725382910154),(1257,986406530055225478),(1258,1139534414675706009),(1259,139103322218696),(1260,139101174341792),(1261,106115288629401),(1262,76472638732920062094139546),(1263,15503646890),(1264,69823546729544850863652978),(1266,36574286156372784414244886),(1267,36574286084320138514333728),(1268,2629943),(1269,45941579469809861215387670),(1271,2810167),(1272,106114147655833),(1273,3449175),(1274,12765664862997775466555),(1275,3247018808625516986390),(1278,1292563332980850710),(1279,127005875388566),(1280,139103053766856),(1281,9150593984536427307062),(1283,9150593972441799458873),(1286,7859263322892843270280),(1287,1139547609419415666),(1288,106115422945453),(1289,106115557187752),(1290,7505115550092362133623752429551632),(1292,29319845722916825407553568),(1293,9150621010532305518689),(1294,75566055066686831400796298),(1296,8892366589104003539078),(1297,1139547610090455154),(1298,842273747645841542),(1299,16980361435),(1300,16779059407),(1302,3416411),(1303,8597025012095827361942),(1306,100617394946215),(1307,132506654916777),(1309,3247018808625516978190),(1310,127558852591799),(1312,8486488679886492393677),(1313,1135012671697158205),(1314,9187460451637516640371),(1315,9261130318940826394688),(1316,138548934615101),(1317,15906218150),(1320,846825948315760485068392259672),(1321,13873037025297109516376),(1322,37782289463144991978422294),(1324,13893066891),(1325,1139543210769096904),(1326,8191327264458348617875),(1327,11409694859),(1328,1117025214578606248),(1329,1966183),(1332,16175014089),(1333,594278926894212714844285698190),(1334,1135030266030686301),(1335,8892371093803075444872),(1337,13892927627),(1338,75564800543959236167942259),(1341,344407298161287724538416036308078697906198),(1342,138554640236716),(1343,9298289549162269122747),(1344,1292661194280861752),(1345,9298276038363789492392),(1346,623997043586536433429639331955),(1347,37783211921949166198521888),(1348,986406530055766216),(1349,36574286205931623916429337),(1350,3039543),(1351,9298010295746184970396),(1352,1126002723596443802),(1354,126456052400296),(1357,117277610963797497126060049),(1358,8892393616199191724176),(1360,455612715245090992391564951686),(1361,136352327213111),(1362,999913480378310791),(1364,4464580488031405129753),(1366,1687665),(1368,132505379938511),(1370,65588468875105984730890262),(1371,619007802780847642613046009870),(1372,127008761372807),(1373,837770146072289395),(1375,1121520564580032626),(1376,968387732693991562),(1377,12684992654),(1378,9224214310050988122227),(1379,11585073225236054728730),(1380,846779544618819698),(1381,118211392749703),(1382,16980385906),(1383,8597182651829029617806),(1384,128108541165738),(1385,1085491220020134095),(1386,13873037025297109286968),(1387,14899699826),(1388,122060489023623),(1389,83568722632727),(1390,9187491979034602627275),(1391,1040449725315760270),(1392,1013431426891849943),(1393,12618009843414642122777),(1395,1085485721589465289),(1396,616559126411297644121521619088),(1399,136904298930380),(1400,9335038907277064642675),(1401,614074481362280256629311094918),(1402,106115489833105),(1403,76473782579687361432887411),(1404,123709890977992),(1406,9335178535360402260177),(1408,10552375365460568571926),(1409,1085491219147604166),(1410,12953493664),(1414,132506252378321),(1415,76171477063056495614435442),(1416,1013431976446238880),(1417,8892330562506007896262),(1423,4611951758295341178902),(1424,1139544861244612796),(1426,106113677860960),(1427,436899197539819542),(1429,1288077324331466777),(1431,100617461899411),(1432,3394610777814538125334),(1433,37781330205426611501801486),(1435,27506161805062804009533446),(1436,106115490029721),(1438,10551947485560401297437),(1440,75566055071195379099353292),(1441,2066283061724913516558),(1442,1098993770350174322),(1445,136905372786896),(1447,1139516820946133145),(1448,8892330557008382443662),(1449,123709622419609),(1450,16174940265),(1451,124528251687765581851271193),(1452,1040430481446068370),(1455,3579064711049474424846),(1456,139104395854029),(1457,1288061931168702486),(1459,837753097467387927),(1460,85772108693537),(1461,1121511768487010418),(1462,1288072926284922897),(1463,1040449725517127830),(1464,12765709902292852490266),(1465,29319845736440270149648410),(1467,1121517266045149308),(1469,3579064711049474424854),(1470,3247018808627060539418),(1471,1085494518957400233),(1472,12987052816778052313120),(1473,869297543762387097),(1475,37222846517228019213326997614924824720),(1476,15101321294),(1478,1116992773347090489),(1479,13893034119),(1481,8523377664984039940300),(1482,113812339654689),(1483,1013416031648391321),(1485,10469515297),(1486,69521425946094587946287304),(1487,8523382168583667310797),(1489,1121520017039089872),(1490,29319845736435871566536763),(1491,1288077325875019802),(1492,14698602610),(1494,9664208929),(1497,8560329705974331457736),(1498,127008761307271),(1499,1121530463808970968),(1500,1139547609687761010),(1501,1130525566757953671),(1502,7708108006276379231926934898696224),(1503,1139547609687883890),(1504,1558296054712582203),(1506,15033958433),(1507,1121530461929537689),(1509,1396163716999209010),(1510,73752592536779443454320793),(1512,75566165747153472748888179),(1513,12953518141),(1514,9187564043226314301583),(1515,9224241334399142174874),(1517,1585381974309797920),(1522,9334894774494520754291),(1523,8191336267808910180550),(1524,73752813929218680074698866),(1526,139103321661585),(1527,9335133487815766483058),(1530,74962256293718162583183475),(1531,842266599142613106),(1532,1013431975707648145),(1533,74962440720620453369135219),(1534,1117024664487215239),(1535,12886179873),(1536,1288079527045734425),(1538,26297162198471876909645838),(1540,1035933477075992609),(1541,626472622171535567917967384691),(1543,136902151184556),(1544,9150666051479267647654),(1545,103371201177185291808202822),(1546,626472924403003992271492874447),(1548,12618009843415447429145),(1549,11409776786),(1552,36574286124867380379582496),(1553,1292580925569687590),(1554,13651113095330674655303),(1555,105562780868657),(1556,8892344075503846113422),(1557,86749319824808420141703193),(1560,75264524642109967228846280),(1561,1121528813870309490),(1563,1126003273486254131),(1565,139103053611165),(1566,11806461196059701379097),(1569,1085494518957662409),(1572,7626493056676983223126425174900808),(1573,76171514199764863649734771),(1574,69823657405504043890573454),(1575,132506654998729),(1578,1139531116678127770),(1579,4464548965583463874585),(1580,127008761258150),(1581,837770698042974323),(1583,851280397144834163),(1584,9335169526510470668403),(1585,3579082725447983906838),(1587,7869884440546367514938403241328657),(1588,118207768879242),(1589,8892371096552592826482),(1591,7785363769252576936051),(1592,990912328974811250),(1593,1085491220020125856),(1594,76473782579687363916177523),(1595,5071152112486945073019558468599923),(1597,1139547610090717298),(1598,842273745968218226),(1599,1121523315976339628),(1600,1121515067424546930),(1602,121510733349021),(1603,5050916748228279694518374927663136),(1604,15101288562),(1605,75868618540463616762929267),(1606,710652844971044110869247524896),(1607,1121528812595183789),(1608,136903762043084),(1609,1121523315976560841),(1610,75264524642109967430238414),(1611,136903761952921),(1617,11806479192865622130720),(1618,8523359645634909053043),(1619,11806479192865622065184),(1620,1139547610493149365),(1621,9335178535359059812533),(1622,1139547609687875765),(1623,436896997980028953),(1624,1135041810433212531),(1625,1126020315916681355),(1627,684582881179615246),(1628,9335178533709792256157),(1629,1121498024323219628),(1630,16711606441),(1631,1139544860841803964),(1633,66497856833785376934101137),(1634,132505111470283),(1635,5050916748228279694518374927654944),(1636,1139548161054572717),(1637,10551947470167238508569),(1639,1121530462130856089),(1641,9298280537012527595635),(1643,75264192533143952200892568),(1645,1044962122311327951),(1646,616563660990083490834089107660),(1649,127006881923187),(1651,1139547611365736648),(1652,1860102650487038007),(1653,1126003273486229651),(1655,1126034609567867034),(1658,9335174030110903509197),(1660,14020088512500852293692),(1661,9187564043226314449110),(1663,1842034374364004401),(1664,9224493557421100908658),(1666,1288077325875019790),(1667,36272091640008665385730100),(1670,118211393052786),(1671,1085495067505434827),(1673,136905372598473),(1674,1121528812595175628),(1675,9335137992516851917007),(1677,1585329197751664657),(1680,1085481872359006368),(1684,12987052816778589241376),(1685,9187564043226314367183),(1686,544759813907237043329574289551),(1687,1040455772629557383),(1688,1139513520599122034),(1689,623997044324473749823011897524),(1690,1040449725315375251),(1694,1121523315305160857),(1696,927847086824210465),(1697,12618090910408166268950),(1698,12618090910408166268998),(1699,117657945710681),(1701,309521584070535900715876286496),(1702,13023797680640209903648),(1703,34759975017706602023297038),(1704,9335178522162302787698),(1705,16980361403),(1710,1932097572362125344),(1711,1085495068377948360),(1712,1396163716999208998),(1713,1139540462861721661),(1714,9261387048867457597652),(1715,37782289463144991978422286),(1716,9335137992516986142927),(1718,604182144829358803409194680434),(1719,15200680102428179562528),(1720,15503646777),(1722,8301904116418267545624),(1723,71636972226331059042861204),(1724,14020088505352482938909),(1726,103916399558813),(1727,224854087524358),(1728,950359589014364275),(1729,15436882143),(1730,123709890822301),(1731,8302034751047790559389),(1733,1126002723327918234),(1734,29319808829438023770046493),(1735,1035949424625729650),(1736,96723289783473781921480736),(1737,3579078226249557434385),(1739,13872514559911175979096),(1740,132505111314601),(1742,981904030141407378),(1743,8302021240799134081227),(1745,127558852821161),(1746,106114214789273),(1747,1139547611097399374),(1748,1121515066619011186),(1749,15503646862),(1751,9298244507116600918155),(1752,309521584070553915114050027549),(1753,15503540393),(1754,1126003273486385299),(1755,544755278406032920444406988938),(1757,69823657423518442399604878),(1759,10200997911),(1760,113809252540554),(1761,13892731023),(1762,8191327264457341853834),(1763,571996609764109550677930729494),(1766,8265082710607321956496),(1767,9261233907786281304210),(1768,98416425255046),(1769,9335178533707107860637),(1770,130304208887976),(1772,351604291002770912147912523802),(1773,127005942538390),(1774,67103463608387038451679386),(1776,132506721820814),(1777,13624262795),(1778,1040449725517127703),(1779,136349642858551),(1782,1040455773166624934),(1783,1040449725651321031),(1784,15503646735),(1788,11437499272096421175334),(1789,11437819058456290058278),(1791,127008760782983),(1792,9298276038363923882136),(1794,1085489569880154254),(1795,1121528813870399654),(1797,8302034751047723122845),(1798,1139533315029967005),(1799,11843647428077900193814),(1800,75263934305763913543311520),(1801,1859699),(1802,1049465171377447046),(1803,1121530462198112440),(1804,1121515066753458342),(1806,1540279456911474743),(1807,8265006121920630620221),(1808,123158188392481),(1809,927843788289327131),(1810,12987070831177165439005),(1811,3209985700644520198158),(1813,76472675504793974727721098),(1814,157232780279830),(1815,137451571470506),(1816,137451571470509),(1817,100617260572807),(1818,36574286124867380446691360),(1819,1004405533187612826),(1820,8523413693231168536710),(1821,76473782548150619974631605),(1822,9150593986729276547159),(1823,1042415336882693115867868577814),(1825,127005942538291),(1826,1139547061341700269),(1828,9224214308952416141454),(1829,136901614207129),(1830,1080977166776803345),(1831,1139534415481405600),(1832,9335065932723656450247),(1833,9335065933273478987933),(1836,132506722246868),(1837,127006143873207),(1839,8228090129521117946003),(1840,6899906537418346700947),(1841,75264155684704447117074579),(1842,66497856869814173953056908),(1843,981868287690989591),(1845,571996609764109550677863374870),(1847,56826413423925238221193367),(1852,16779059415),(1854,1747449987975569480),(1857,67103352950441142543122578),(1858,15503843463),(1859,15503999111),(1862,15503655095),(1863,12349530278),(1865,1130540411842420905),(1868,12987016787981905813536),(1873,132506655137993),(1874,136905372827879),(1877,9335174027362191507637),(1878,132505379938449),(1884,136904701657257),(1885,123708951314577),(1886,5091454329735835829346296296702086),(1887,9335151509361906786461),(1895,1121502422637977753),(1898,1117015867252736089),(1901,8302007725051442626717),(1902,927847086018904097),(1903,123155503587415),(1904,123159664853081),(1905,139101174431917),(1906,9335178522162168692904),(1907,1360011),(1908,1540340479806816278),(1910,981870486713802769),(1914,126458871267424),(1915,15637749902),(1916,8191336267258751205514),(1927,1008925627905581208),(1928,106114214731921),(1929,138555177181353),(1930,118211460325515),(1932,2877773149089082458118),(1936,128105185640590),(1938,128106460790951),(1943,15906324646),(1945,1085495064350826639),(1947,309521584070553915114385768480),(1948,8523413690482456576143),(1951,12483657894),(1952,136901614297260),(1953,137451504246941),(1954,36890296136796300583487281444680253466),(1955,69822217883842777622773786),(1956,9150666051479267508390),(1958,986402681496584334),(1959,137451907014829),(1960,113809252540550),(1966,981870491076845706),(1968,132505111314598),(1969,4612208486017445404701),(1970,126457663193152),(1971,9224385467731911721114),(1974,230281935322067132098109628426),(1980,131956831944768),(1982,842273747646120104),(1986,224852074258438),(1987,8191345281055143190685),(1988,6899906541816393212058),(1993,1288061932712206361),(1996,1126002723126616203),(1997,846816881224440323224990384150),(2000,127005942538418),(2003,16778977487),(2005,123708011643033),(2006,123708011520153),(2007,11437499272096421175318),(2008,1139513522210095258),(2009,1004423126850265222),(2011,113810863341714),(2017,828762948898177171),(2020,1085494517749465271),(2021,3039519),(2022,10469466139),(2024,5050916748232006472816148891484312),(2026,15827824379233628250182),(2030,1035927981464371334),(2033,9150512907648506642489),(2036,1441187618913443865),(2039,1121523315305357481),(2041,8191336267258549878922),(2043,309521584070549423609117614102),(2045,1035911484024561697),(2046,981897980947316763),(2048,130307631538349),(2049,1824026575072108616),(2050,1837537373954220104),(2051,6863017558368784269427),(2055,37782510950181810334679046),(2056,113259563843727),(2057,13892894855),(2058,534854175943384603354314457224),(2059,1558331241366511698),(2060,4132561611054912176177),(2062,1121530463808970936),(2065,1013431972486389905),(2066,16779010255),(2068,1896107256035295254),(2071,127008761233591),(2073,213858702778378),(2074,106115490029747),(2075,12953493683),(2076,1139548160852861085),(2077,1040455773703495846),(2081,1049465169229701263),(2085,9224385467731911786650),(2086,113643639274792352479641625),(2088,9187564039927511089312),(2094,9150449853955188408377),(2095,1950108670390173710),(2098,1121528812863299737),(2101,9187491980133442781341),(2102,9187491980680044454033),(2103,1540297598853333017),(2104,7504798598752878630140239046606888),(2105,1085497268072161446),(2106,950361788171845811),(2108,1288079524898250777),(2109,1013431976714698841),(2111,132506722246863),(2113,9150666030035837517881),(2116,76473450466227096385077447),(2118,96718677800160054364004384),(2120,132506654941329),(2121,103916131229862),(2124,1966310),(2125,11806461178467179749408),(2126,9150404801458388541468),(2127,136345952133207),(2132,13651113095329869389874),(2135,1004406083547275403),(2136,136905372598478),(2137,100063678832697),(2139,67708074110159690749141139),(2140,12214525975),(2141,284755528844466903997535723542),(2144,3209985700644520198170),(2146,37782510891613025684635670),(2147,8356976741354039034996823241195585),(2148,1121528813870096557),(2150,15032918049),(2151,127007485935751),(2154,1589820698388570126),(2155,12987052816778924843040),(2156,10552240221737351307296),(2161,136343804387383),(2162,70125962426643834552836167),(2163,136903762042904),(2164,75264635291046463315312792),(2165,309519770017737215563647942678),(2166,12550774926),(2167,1966159),(2168,1966286),(2169,83567246254135),(2170,139104933027954),(2171,1139547609419391129),(2173,37480131907820816024797212),(2175,3579078226250094272541),(2178,12618469225971206258775),(2183,26297162157928486757777430),(2184,8265136755452319170704),(2185,292764215704494094),(2187,123158188490785),(2189,1288077326546059289),(2192,136354877866097),(2193,1121528813870317752),(2194,981902378725490711),(2195,1445703312900284454),(2196,1121498023584923801),(2201,127005875159091),(2204,76472675473257231524511897),(2206,132506654998697),(2208,34759827313132582266470429),(2210,113643491624268673533354039),(2211,34759827313132582266470426),(2212,1950089428668252182),(2214,13873036977466138828856),(2215,138554640236733),(2216,138553095626845),(2222,106113610784921),(2224,1085495066498539680),(2227,1288061931168702478),(2228,106111194562672),(2229,79172421296209),(2230,9664471073),(2231,106114416181408),(2232,106115489800337),(2234,12953297049),(2235,136353803935833),(2236,106115221364881),(2237,1288082823701569558),(2242,1032517555239932545706618224699),(2243,9150566962938663632993),(2244,5132068675008150598438717417259160),(2247,9150512885652569923662),(2248,1117012566838542363),(2250,1139547609419407541),(2255,708163969013839111175342243872),(2256,9298086840441269624910),(2258,12987642788330043277344),(2262,8892393606850322595992),(2263,138548934844507),(2265,8892371094903124000975),(2266,1747449987371507729),(2267,34759975017706603835293718),(2268,14899962043),(2273,106114483200145),(2279,12885696545),(2282,8523373161384681005198),(2283,138554640228521),(2286,106115221364752),(2292,10552519480646496944150),(2294,616564568016516616730908983448),(2295,106115557072924),(2296,3357676757270472687630),(2298,119857237205085),(2308,981868291314892833),(2312,75564800543959785386868890),(2317,12987070831177367224352),(2319,102266863780012),(2320,8191300207120281772121),(2333,1085494518890602715),(2335,1884366),(2336,132506990534801),(2339,1085491220153868441),(2342,66496823744058005826723980),(2343,9224493565668645888173),(2345,12987016787981905428497),(2353,1837521980254511180),(2355,8892344074404871397580),(2356,284755528844462396549617623062),(2359,1121502422168338592),(2364,1080983769819512859),(2369,12654984380961251581974),(2370,284752808613717738307371589654),(2371,284752808613717738307371589657),(2373,309519768837001462063827255318),(2378,14905261979072161218600),(2379,9187564043224837718169),(2381,113262180835386),(2384,131955221282874)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeae3998d5314fd 0x43c51384a91205 0xb3420389290226 0xa140ad804b07b3) (w 0x45d444983ab1182 0xc4c2ea909907f3 0x249c12480cd1156 0xfe487844378712)) (q (w 0xc4c2ea84370d56 0x249c12480cd1156 0x39c1ec43f98712 0xc4c8ba889302b6) (w 0x249c12480cd1156 0x39e1fc851d0712 0x384c49185251559 0x39c1d588c087b3))) (q (q (w 0x10dc12485d507b2 0x2a540248a6081cf 0x34347d39175015a 0x39c1c480cd247e) (w 0x298c07382490c92 0xe6439940ad9232 0x24a48b583e68713 0x18c3248081012a)) (q (w 0x924189892321e2 0x46ca1ecc0ad01ce 0x2b4355853f08fe 0x4b48ba91f4815b) (w 0x5a41ec80ad11ce 0x39c1898ba91206 0x39c1248ad71182 0x224c0ee8718815b)))) (q (q (q (w 0x23dc08b8903164e 0x39e06688ab015a 0x1acc62486750451 0x20345df872b124e) (w 0x161c3e385ef0722 0x486c26c858322a2 0x1fe41f184ff0bba 0x2dec5be894d13e6)) (q (w 0x25c40b487731276 0x2c9c44980e71182 0x2b447b81170626 0x8a648180cd1156) (w 0x1dac3b886710869 0x23021ecc11712e2 0x248c49483d91422 0x36a450786b30402))) (q (q (w 0x1bec2da8fef2246 0x14742918927063a 0x22ac18986090452 0x240c05688f7019a) (w 0x210433284208453 0x2cf40ae877118c6 0x1bec76786b31126 0x148c2908927063a)) (q (w 0x24a48a8851d0a3e 0x45c189802b01ce 0x33445580ad11ee 0x39e11489191206) (w 0x148c493831d0719 0x42648ba889321fe 0x2b447b822901ce 0x39e48180cd1156))))) (q (q (q (q (w 0x5744938ecf1125 0x45443f281490a46 0x22ac08b83130056 0x240c07384ab019a) (w 0x224a114c0ad11ee 0x45442c582e7169e 0xa140b486a52182 0x39c25582291182)) (q (w 0x23dc08b83131206 0x39e06688ab015a 0xb9c3d68bd3158d 0xc4c5d390c10ee2) (w 0x230414280ad11ee 0x1982114c0cd1156 0x99421c84ad0bb6 0x69c396872b01f6))) (q (q (w 0x7741c89139034a 0x8a40aa815b1126 0x69607387011182 0xb4c86b83630941) (w 0x1d1c3fc8ac70506 0x1dc43b9893b0f5a 0x224c0ad917b2282 0xc4c0d285830b5a)) (q (w 0x23dc08b8131073a 0x230414280e7015a 0x21820d2c0cd1156 0xf8c7b641a7831a) (w 0x45c9428e1d0bc2 0x1f9c8608e27009e 0xa145e5879f0ffe 0x119c7a688e68453)))) (q (q (q (w 0x14042f083c10882 0x1dcc49d89f30ff2 0x224a132c0810626 0xa140258283a2ea) (w 0x24a406688ab1182 0xf8c2f041a5834a 0x165480292630a02 0xae42c190d686c7)) (q (w 0x3b3c1bd8177124e 0x23dc066831303ba 0x39c0d28709015a 0xabc1568190871b) (w 0x4304169822105fe 0x1d1c3b88767022e 0x2182157cba70ee6 0xd5403883af03ce))) (q (q (w 0x1d0c0748191031e 0x1ea415782870502 0x1d9c098839d0eb6 0x3344558ba70ee2) (w 0x4772038c927063a 0x5e44d7418f88ea 0x6441aa834f069a 0x413f828101d2)) (q (w 0x1d6403882af001a 0x1f1c3e592630f4e 0x318c28f831d031e 0x24cc2cc8521124e) (w 0x1fe41c688931c4a 0x2e9c3b8893b0ece 0x45c098839d0626 0x1c2406688ab11ee)))))) (q (q (q (q (q (w 0x694015892901ce 0x1d1c3b44001815a 0x1cc10381951ac2 0xbfc3a2891910c2) (w 0x80410e8d3d22f2 0xd3c074835506ee 0xe7413f82811422 0x1d6c09880cd1156)) (q (w 0x249c76788930f52 0x341400b82d2801b 0x1c608b893b0f32 0x88417f83730561) (w 0x1ce08b8bcb05a6 0x1ca0c8c085034d 0x1dcc0c787470f8e 0x6443fc8d050bbe))) (q (q (w 0x3e140068071107e 0x249c767889302ae 0x147428f85230a42 0x334455839d0626) (w 0x39c38488f70262 0x2b40d2802b1252 0x363d4800102aa 0x13c25780190e85)) (q (w 0x1f846828e1d0a02 0x177440187f90ef2 0xc7449341a7822e 0xc4c0d38523001a) (w 0x2b447b80cd1156 0x1ad4610400d8002 0xc4c173831d124e 0x694015892911ee)))) (q (q (q (w 0x2f4c15441a7815a 0x24a447b83130a46 0x69c05681a50056 0x87681288e6840f) (w 0x22ac18985dd1a9a 0x39c38488f7019a 0x1c5a143c1a5015a 0x3a41aa8195084e)) (q (w 0x1cc13f8281069e 0x1cd43a087570f46 0x1e844208d050322 0x200c3fd87790eda) (w 0x147c931818f0bbe 0x224c0ac8157050e 0x69c10389271d9e 0x22ac1ce8313001a))) (q (q (w 0x1c2447b8131019a 0x694015892901ce 0x360008155015a 0x224c0ee837b0571) (w 0x55400685830b32 0xac38489290002 0x39c05680cd034a 0x362cc82828003)) (q (w 0x441481dd092d 0x1ce2c1800d1252 0x332429182e70cb5 0x26fc10089271dc6) (w 0x441480e70732 0x45ec3b9894d0b06 0xac46080731126 0x23dc08b800d1252))))) (q (q (q (q (w 0x3a606688ab015a 0xc648bc80350e65 0x39c000839901d2 0x34494802b00e6) (w 0x6b410e400d815a 0xc02039c18d10c2 0x6b443081e71e22 0x23dc08b85cf11ce)) (q (w 0x39c06688ab015a 0x2041cc8733001a 0x200c3bc80011a0a 0x3418985dd01ce) (w 0x2b447b80cd1156 0x148c039892681d3 0x41cc800d01d2 0x2b447b811701ce))) (q (q (w 0xea2006c0cd1156 0x12dc6b2800b00b6 0x470c53e40739d06 0x43c491f83a903a2) (w 0x11642278b50815b 0x1aac642909902ea 0x131428980ad0796 0x24a4025889300e6)) (q (w 0xe6446082850e02 0x1c245dd80cd1156 0x21e429789270e66 0x14742ea800d1dc2) (w 0x312c7ee823680e7 0x146433389230bb6 0x16c4738e831022 0x240668005024e)))) (q (q (q (w 0x14dc1cc40ad801a 0x246439986331696 0x239c33386691246 0x2b602d80ad01cf) (w 0x246439983e90731 0x21e445588f70cd2 0x16c4738073001a 0x2ea2074c0cd124e)) (q (w 0x3443c88ab07d6 0x3a4066892700e6 0x36ba056c0ad01d3 0x248c2ed873b1fba) (w 0x140668c910cce 0x2b402d88e70012 0x16c073400581d2 0x312002c00501d2))) (q (q (w 0x1a143cf84670ffe 0x2a541738049059e 0x33484c831b11e6 0x2f5413640ad821a) (w 0x27f44c940e9936a 0x9b413580810406 0x3443c88f7021a 0x2b3a098c0cd1156)) (q (w 0x187c062826708ce 0x1e7c1e087ff19c6 0xeb417382cf250a 0xc4c098824504b6) (w 0x23dc086800500e6 0xa14709800d10f2 0x22ac39987091182 0x230414280ad019a))))))) (q (q (q (q (q (q (w 0x39c3998a270e12 0x3443c88f70626 0x2b61c480cd1156 0x102c2628d351bb9) (w 0x2ed436d800b173e 0x248c33388e72132 0x1ccc1cc8e13000a 0x115428940e7815a)) (q (w 0x2ac45dd84b70446 0x12434086850dea 0x33469588f3152a 0xc6c70987090e02) (w 0x2ac13641318732 0x26d453e9161093e 0xea43e48c430e76 0x39c09886e3247e))) (q (q (w 0x1ccc1cc87011c26 0x1605680050baa 0x11ea056c0811325 0x200c35987a10f06) (w 0xe22073c5dd1842 0x1cc002892707d6 0x334455800d10f2 0x1ce57a8860800b)) (q (w 0x23dc77080a311cd 0x175400285cd0b9e 0x21e406688ab0626 0xc4c0514005801a) (w 0x22ac006887911ee 0x1de46654131819a 0x486c04688031182 0xc4c2ea866d22d2)))) (q (q (q (w 0x3443c80051206 0x1d520abc0cd1156 0x2e9c460889302aa 0xf041858ccb1802) (w 0x1fe43bc87e115c6 0x1c3490d82f71006 0x21e406688ab0626 0x249c0028903001a)) (q (w 0x56647b815714c6 0x2dec1c8847900e5 0xc4c87f81691126 0x21e408680051206) (w 0x230406688ab001a 0x248c0ac89290056 0x1ce2039c8f702ae 0x3043cf8faf02d2))) (q (q (w 0x1cc17890ff001e 0x43400289030626 0x22ac006887911ee 0xfc2007c131019a) (w 0x1a1c1d686090466 0x46d4491866b0bb6 0xe4457a886108f2 0x1448191510b0a)) (q (w 0x22aa039c46711ce 0x3443c80cd015a 0x10546629098815b 0x2b4231846107a2) (w 0x1cc2ee88030ef2 0x1418984671e2a 0x1ce473800f0492 0x380411583910759))))) (q (q (q (q (w 0xf4479284eb0436 0x9bc136893107a6 0x68a098c249019a 0x13b42788ff303c2) (w 0xf4456f896b14d6 0x2b409890990d56 0x1cc2f088030ef2 0x1400683130baa)) (q (w 0x1ce473800f0492 0x1774401877920f1 0xc4c03988930b16 0x3443c80cd1156) (w 0xde2039c0051206 0x24a470089270c56 0x1ffc16686791866 0x224c8fa815f0bba))) (q (q (w 0x3443c80cd1156 0x48fc1d588c11206 0x248c00782490876 0x1418980730cce) (w 0x364c43040ad8baa 0x230405684c903c2 0x1cc33389230756 0x240c2ea800f0492)) (q (w 0x375454a400f800a 0x3746198c810d02 0x1ccc1d591690c8e 0x33433685db1e26) (w 0x1ce49382491206 0x3b8443c852f21e2 0x14007851d001a 0x1aac84c40ad8baa)))) (q (q (q (w 0x3b842978073015a 0x21e42ea800f0a3a 0x2b02002c005001a 0x92428a8519098a) (w 0xd5484d400f80b6 0x200c35987c10e56 0x24a2039c5e112aa 0x2b635986b510aa)) (q (w 0xdd413e84772005 0x944140821f03f2 0x1e8440282cf05a2 0x1bac4aa88390f82) (w 0xb2c46080ad13ce 0xc4c33b86e30b06 0x2b6449800511aa 0x178206ec46716a9))) (q (q (w 0x1ffc4178131a29a 0x3ebc0abc79f0f32 0x235418986771246 0x20bc56a4159800a) (w 0x24ec1898e2c82bf 0x119c0af879905a2 0x74c494870300e6 0x160c0ac88c1015a)) (q (w 0x235418986771246 0x1c0c65540ad800a 0x63606e85e082eb 0x1efc4a687ff0261) (w 0xc4c33b89230f7a 0x3cba098c00511aa 0xc4c0ab418f8406 0x184c3a6815e82af)))))) (q (q (q (q (q (w 0x1cac00d84670d66 0x1cf4126878700e6 0xa146fc8203043e 0xc4c33b892302ae) (w 0xa9c0ff800511aa 0xffc0a78dbe8037 0xb1c2338a690d0e 0x5d403984dd1c76)) (q (w 0x248c00d88c10e06 0x1446a83130cee 0x1734267401b820a 0x10b4732857f0afa) (w 0x1a1433183bd0872 0x5dc384895508ce 0x4544524805f0d6a 0x160c0ff801b1252))) (q (q (w 0xd5405686771246 0x201446a909b04a2 0xc4c37182cb0262 0x1c24718401b800a) (w 0x80402e915100be 0x1b8c098909b06aa 0x235418986771246 0x6e00d82cb000a)) (q (w 0x292402f87f71f0d 0x1446a831322a2 0x13dc0a7415f8b06 0x1ae4126853f0e56) (w 0x23dc124815f0caa 0x8cc084811710f2 0x44f41178643046a 0x4142c186870d0a)))) (q (q (q (w 0x426c1aa86e30596 0x7ec00288d50626 0x1c0c0c78dfa82bf 0x1ad449480730e5e) (w 0x57c23389550d66 0x248c2c181570036 0x426c1aa80ad0cee 0x1446a83130262)) (q (w 0x104456989b88037 0x5dc61b40ad8c12 0x74c45b88890c2a 0x156439882ed2516) (w 0x42c2e388e3038a 0x2eca098c24911be 0x924709923f1d46 0xa1416941578b96))) (q (q (w 0x23f408584ba82bf 0x92447b41759102 0x111a0c8cedf031f 0x4144af41958492) (w 0xf6c1ae86a50fe2 0x2a4437d41a382d2 0x1cc45b583c30ae6 0x25c47e58976834b)) (q (w 0x2a4467786fa834f 0xea40ab41ad8e62 0x2e242e586671246 0x7863338b8883bb) (w 0x8c29590b1124d 0x9242e588f721e2 0x24220c8c19110f2 0x1acc85442079a86))))) (q (q (q (q (w 0x22644db885504fe 0x134c0aa85830d9e 0x2cac41087e52176 0x1fa43f1810b0ef2) (w 0x92448a890914a2 0x8760c8818f019a 0x12ac3f2858314f5 0x1d84159421f8e62)) (q (w 0x594111c7c10ef2 0x8ae0628b7b1006 0xbec117c21f1205 0x1a12122c9950467) (w 0x119c863425188ce 0x350c9348ff70fc2 0x352a13ec2fb0322 0x22ec485828186ba))) (q (q (w 0x64417d867704fa 0x64412288d50507 0x63c10e810b019a 0x23540c88232848b) (w 0x8ce10e818f019a 0x1d8416d80bf1655 0x41340e988390ef2 0xbec33b827d1216)) (q (w 0x43ac46e427d8322 0x334119827d119e 0xcb410e8191031e 0x42c12485d3048a) (w 0x88c3f44233831e 0x8c417d84ff02ce 0x23fc46884ab0216 0x63c066821d0466)))) (q (q (q (w 0x154476421d8322 0xf04817422391b6 0x1f842808e13247e 0x3ab404f42338302) (w 0xd5439585a50b5a 0x200c35987c1187a 0x8cc23380c512aa 0x27e17d85cf0e62)) (q (w 0x352c1ae8055116d 0xbec2e7809f1252 0x15ac2239210813f 0x30f41aa8af70e56) (w 0x255440186b30f82 0x1cc41198467018a 0x173c111809f05f6 0x1d6204fc249019a))) (q (q (w 0x3ac00980330ea2 0x4dc27f85010186 0x1f842c883a7026a 0x25541b587c10ec2) (w 0x74c41c882f1c6a 0x24a482686b51a96 0x173c11182fb013e 0x19dc052810b019a)) (q (w 0x173c111824905f6 0x3340c8818f043a 0x1bb431590e48027 0x23143f488390a02) (w 0x3bd408582fb042a 0x2654009891511c6 0x6440c7821d0b9e 0x9fc12b816c8027)))))))) (q (q (q (q (q (q (q (w 0x55446389b70056 0x22643678ba71286 0x1fa487f87e50ef2 0x24244588a51021a) (w 0x92400988f70322 0x27e3f081808067 0x30e124822f11ed 0x30c141832d04f9)) (q (w 0x21c447b8191171a 0xb8c44e40c38492 0x8c43f281690b12 0x23dc1788257114a) (w 0x30441140eb90e2 0x42ec118855f02d2 0x8a20b6c4ab0fca 0x1ffc35680c5083e))) (q (q (w 0x229445d8faf0f3e 0x4a0c6a1416d82da 0x227c85d80c0843b 0x304459422f919e) (w 0x3412119d0bb1fee 0x1664122cba7017e 0x20e471a87790ec2 0x2294485904d0d6a)) (q (w 0xcb4117802b0466 0x21c406180eb02da 0x4c47b81910ba6 0x234a019c0330492) (w 0x1ee43ae87790566 0x59c36b87e9117a 0xbc4282849302d2 0x12ac1188a8b10e2)))) (q (q (q (w 0xcc47f8915114e 0x92400988f70322 0x22c405188ec8067 0xcc2e780470187) (w 0x644124801311ee 0x227405188b6808f 0x3142b785dc81d7 0x5943af87ff0032)) (q (w 0xa14346879f1686 0x3ac45592871f5e 0xcc2e780c310e2 0x644124801311ee) (w 0x27c57140c5808e 0x48fa04fc3c107da 0xe04605809f1cd6 0x5f42238e130402))) (q (q (w 0x4c204fc5cf0492 0x27c4948d4b06aa 0x19dc02a80a51142 0xcc2e780c310e2) (w 0x644124801311ee 0x185204fc0c5008e 0xa640c3849d04fe 0x22ac05188cb0056)) (q (w 0x644062832d013e 0x1564124801311ee 0x243c02380330b9e 0xce0e2890e8027) (w 0xe1c34140138026 0x27e33d921a808f 0xbec4a187110455 0x23dc0c888c10216))))) (q (q (q (q (w 0x64433b89230492 0x249c4ca890305f6 0x1acc2528b44818b 0x162c0ae8e3516e6) (w 0xd542c48c568263 0x222c023868311fa 0x233447882fb0262 0xbec1054047819a)) (q (w 0x25f45c780470263 0x33406288d50492 0x11e0c88013124e 0x3082062c22311f5) (w 0x1f7c25a84d909b6 0x41bc28080190e86 0x6cc3f0816502c2 0x119c61581811656))) (q (q (w 0x4c445b88e90456 0x19dc0c7810b00aa 0x173c4ca80c505f6 0x64412480470ab2) (w 0x11e48780cd0026 0x11c4ca81d7121d 0x12640c380c0808f 0x49e43a740c5913a)) (q (w 0x1fe425283fc8263 0x5b639885dd01ce 0x5f62c1884f23e9 0x203433a860d0c61) (w 0x129c2c387c71892 0xf8c27f85dd2436 0x2dec4a689f30ff2 0x5a43b9893b0fa2)))) (q (q (q (w 0xbf4452889d1286 0x5a405c41c585e2 0x1774008818283af 0x1e843fc813705a2) (w 0x1fa43f081650ec2 0x465718b7d195e 0x71445581d70189 0x249c481824911ee)) (q (w 0x11c009819110e2 0x11c45540c58492 0xcb42c580c0826f 0x240c12488f702da) (w 0x6444388927026e 0x2e3406282490026 0xac4944137808e 0xbc40b6858911aa))) (q (q (w 0x644455810d124e 0x92402388f70026 0x243c4818137018a 0x2fc0c485dc818b) (w 0x1de43b087f9026a 0x28ec00887e90fc2 0x461788ae316fa 0x59400c80cb1831)) (q (w 0x2d5c5d38d050fc2 0x119c1f1841f1856 0x80205fc2f10456 0x3cfa09ac8290b52) (w 0x38048d086190fba 0x3ac05f88d5026a 0x48fc6e390f1088e 0x440b685830782)))))) (q (q (q (q (q (w 0x30c17880a30ab2 0x31443888ab0b9e 0x4c124804711ee 0xf1410040118322) (w 0x66205fc5a91186 0x46840bb89670706 0x5b42c18011017e 0x28c178844721e2)) (q (w 0x4c0c880c31156 0x31443885cf11ee 0xc4c48780470492 0x41344854011921e) (w 0x4e3f488391a86 0x3d92023c54b1fed 0x24a2051c3b71376 0x42c4938903008e))) (q (q (w 0x24a41788ff6808f 0x33443888ab1206 0x171c1248927008e 0x11e008818f0072) (w 0x23542f48a551181 0x240c12484471252 0x171c01c85cb0052 0x55428640bf84a6)) (q (w 0x295488d87991182 0x24a446a8c2b0302 0x2fc45590f11206 0x171c2e580230a96) (w 0x63c49380390e62 0x17b400880470322 0x2312023c18f0216 0x18ac554838b0406)))) (q (q (q (w 0x22ac17890f11c02 0x63c49380390b96 0x11c06688710322 0x43c205fc0110492) (w 0x33405f81b70142 0x4401185cb008e 0x162c1ad859a8023 0x15c6128d44808f)) (q (w 0x1f842c484ab0d6a 0x15e90d87f91096 0x35340d984430bc1 0x182c27f40a18a86) (w 0x2fe4a6874713e6 0x43a2008c01110f1 0x32b4369856b1522 0x171c00882490e62))) (q (q (w 0x316040826c8187 0x1cc44cb87790366 0x200c2ee890e81d7 0x43d45dc858301d6) (w 0x2ac2075c0110322 0x98c36641358d42 0x1cc41008f411296 0xefa09bccbd0492)) (q (w 0x3c3c37c84bd07f6 0x252c1e186cd060a 0x4412487310402 0x924409416d8b8e) (w 0x12f468041778022 0x924398839a8307 0x43d41c291888313 0x71600882490e62))))) (q (q (q (q (w 0x15cc2a98a911c2d 0xf0c0d28b6b09ca 0x171c00882490e62 0x22ec87588c8834b) (w 0x240c8db88c08417 0x92447b810b0322 0x8be8db89028447 0x17742c18bb91251)) (q (w 0x256400881912436 0x243c481810b1286 0xec0c482011182 0x8ce12488f70022) (w 0x172c87882d5247d 0x44111823304c7 0x2cac0b382b28447 0x1f043bc876105da))) (q (q (w 0x46dc3f4889d116a 0xaca0b3c10b1a86 0x5943af87490f72 0x3ebc212879f0f32) (w 0x229445d82ed050a 0x59e0858167119e 0x9fc45582ed059d 0x27cc27f84a508f6)) (q (w 0xf0c0c887310e8e 0x250c46042338022 0x9f612488f70216 0x18f4197891b0565) (w 0x2cac02788a51176 0x1dcc13e810b0366 0x42c46a82330f7a 0x92447b822302ce)))) (q (q (q (w 0x3ac8d2404f8322 0x250c49d87f9121e 0x80446081911206 0x13c08580110076) (w 0x92447b822302ce 0x88c0b382630322 0x440c8824911ee 0x3ae14b8128809f)) (q (w 0x4a472f86d11125 0x644182828d05c2 0x4412485d3171e 0x32ec51a82d68253) (w 0x42c008818f0252 0x3146a74129831e 0x4a40c7823d1206 0x440ee804f0322))) (q (q (w 0x13c414980e28253 0x2b1400584910aa6 0x441248731035a 0x27cc6a189028447) (w 0x88c0aa8b2b0ee6 0x440c88e131926 0x4a4095887111ee 0x9242e9804f0e4a)) (q (w 0x88c7098c7e8447 0x16245bb42238022 0x240c48787e50b06 0x23dc02780110322) (w 0x98e124812910e2 0x49a423387950401 0x98c481890f2132 0x4a443888f70022))))))) (q (q (q (q (q (q (w 0x6ca111c2230492 0x29b40ba8081191a 0x29d41aa83831586 0x44398823d17ca) (w 0xc840ff824910e2 0x88c0ff81fb121e 0x440ee8129009e 0x27fc07582008253)) (q (w 0x1cc43b18189171e 0x3ae008803b0492 0x2a4427291ed0df1 0x1de45958155035a) (w 0x2dac25284ff0fd2 0x440c887310786 0x5d6124887111ee 0x2352111c23d04d5))) (q (q (w 0xd340aa8355127e 0x186437c858d1c6e 0x98e11e87310446 0xf043b990290c51) (w 0x55413f89f71656 0x6663988199069a 0x29b449186731431 0xd541c1890d11aa)) (q (w 0x22ac49482630332 0xc84927823d038a 0x23dc43881750402 0x13c0c8873101d6) (w 0x174c00881290076 0x181455f40eb8492 0x5d42a2820082eb 0x4a401d804f063e)))) (q (q (q (w 0x2d2a027c0eb0022 0x3ae2e590f10046 0x4402785cb247e 0x4420790f0809f) (w 0x6478c41298b9e 0x4a1c0b281611c9a 0x444c17690c10456 0x199c14288cb11c6)) (q (w 0x42c05288ab2542 0x384c64a40a591ee 0x4a4052863319ae 0x173c008819103fa) (w 0x4a6124804f0b8e 0x5da0bac2490b7d 0x5d4052867f0642 0x171c2e781910252))) (q (q (w 0xfd2052c249009e 0x30c2e790f10492 0x493c10040c38022 0x924398867f0253) (w 0x30c2e7801121e2 0x173c91f804f014a 0x213c49440a5809e 0x1dcc2b48ca3233e)) (q (w 0x15417682c10f7a 0x243c45586f90466 0x5b41d488d51182 0x1cc40fe81ff0786) (w 0x13c2e385cf0022 0x92447b810b014a 0x30e4da89de80ab 0x80415181770642))))) (q (q (q (q (w 0x4412490f1088e 0x13c02a816d8b9e 0x6940b64055814a 0x48fc052804f00aa) (w 0xcc027c04f0b9e 0x70c5a588d68067 0x44019802303c2 0x172c0514055809e)) (q (w 0x1402a804f0066 0x82c45e4033921e 0x156002890e809f 0x8c2e587c9247d) (w 0x21e400886e30066 0xce12488468023 0xb2051c95111fd 0x2967d7802d873e))) (q (q (w 0x2a6a0b6c133031d 0x1d0439a81f906b2 0x1de43e181b3022a 0x5840b288030f82) (w 0x214423787cd0bc2 0x22aa059c8a10166 0x28445a417782ea 0x64608b883b116e)) (q (w 0x62c74382691111 0x384c1aa81550102 0x6bc0d990d70cfe 0x1dcc3fe88e90746) (w 0x3f8c05f881b0f7a 0x45c39880a111da 0x4cc46a824911ee 0x9240ba88f702ee)))) (q (q (q (w 0x34a404e8f188317 0x640b08165074e 0x4a1421287bd0ffa 0x23b47f1882b017e) (w 0xa1447b81170142 0x353421f8d288033 0x5b400c88db1196 0x5dc08b818b0322)) (q (w 0x243c124817511ee 0x384c01990f082db 0x1ee40388d7e8067 0xa1467f8ca70432) (w 0xcc0b6417586ba 0x5b641d804e8067 0x5de10a8e132075 0x227408b821f009d))) (q (q (w 0x20ec46388b520ba 0x13e12488f71176 0x45da0c5c15d0291 0x5dc45541918492) (w 0x2fc10341998066 0x38ac6c541a593e6 0x17740aa8583158a 0x1cc43b987fd035e)) (q (w 0x6947cd41c58702 0x1c6c53641a593e6 0x2b143fe85dd038a 0x1cc43b981af02aa) (w 0x2040fcce4903c3 0x1dcc0d78d0502aa 0x6440cc8117034a 0x92447b87310f4a)))))) (q (q (q (q (q (w 0x5dc0278e13176a 0x39220c8c0330b9e 0x6bc1048155041e 0x254c3b981e10102) (w 0x42e4255909f034a 0x13c0c889031156 0x5dc47b8e13176a 0xcc2e782490e62)) (q (w 0x64670982d8809f 0x12ac4b88e3f0ee5 0x206c4824199850a 0x427c85c822e834b) (w 0x92402788f702ee 0x13e48780330b9e 0x38644818ab51181 0xb5c803810511ee))) (q (q (w 0x92418882151bb6 0x329a0bbc5cf0022 0x1f043d0874b014a 0x5548a88148814b) (w 0x6b600881ad21ee 0x29d48a883830481 0x6b4100823d17ca 0x92447b84ab0e62)) (q (w 0x3ae42e788c1035b 0x23dc45581171c26 0x924019804f02ee 0x5540fc88c083c3) (w 0x27cc0408779035e 0x14746a189530fd2 0x173c39884ab03c2 0x45c7098eb9176a)))) (q (q (q (w 0x13c0bb88f71156 0x173c48182490066 0x240a0d7c90f0066 0x23dc45590b90332) (w 0x5dc0d78e130492 0xce01985cf009e 0x37e2027c16f1289 0x5de31586ed12ba)) (q (w 0xca0ccc3111cb5 0x45c0af4033978a 0x15e291805682bf 0x6be008830d18b5) (w 0x78629191211065 0x48fa0fcc117236d 0x41440c42078066 0x2dcc8db89290b06))) (q (q (w 0x44398852300ae 0x15e0b484ab0402 0x240c49491510345 0x13ec6c688928347) (w 0x32a405e863f0a3a 0x12ac02b89270346 0x235446089030402 0x6bc12488f70e62)) (q (w 0x15e10385cf0876 0x391405e807f192d 0x240c46a84ab0346 0xcc00880571182) (w 0x173c21d824911ee 0x2a02bc90f040e 0x2e3c358811914b2 0x1a120d1c011247e))))) (q (q (q (q (w 0x8f4136845701fe 0x15c398923f0346 0x2f449340578066 0x104c28e85231252) (w 0x173c48190b9236e 0x23dc91f88c10876 0x243c02b80330492 0x249c83281ac81ff)) (q (w 0x3fc008851d0a46 0x173c48190b9121e 0x15c47b8033247e 0x3c8434341a38492) (w 0x2042338929038a 0x254c2d8858913e6 0x12ac0d187e51a86 0x23542e789032172))) (q (q (w 0x3fc2dc890f247e 0x924019805711ee 0x2302019c0332132 0x240c45588d512e6) (w 0x243c8e7803280af 0x22cc4b888c88067 0xa44e540ff9216 0x22aa0d1c5cb0492)) (q (w 0x68a0d6c35d0f22 0x172c91f80331c26 0xd7441a41a38066 0x1f847748628835f) (w 0x1ba44f2882f0406 0x55c35a82ef0c56 0x24a446a90f1124e 0x172c01c8e1303ba)))) (q (q (q (w 0x68c45581170066 0x172c91f818f0956 0xcc2e389030066 0x8c690916e8067) (w 0x55e00881eb1b4a 0xcc0088001121d 0x172c0ab90f08003 0x6019800102af)) (q (w 0xce45686651151 0x854181829105bd 0x3a320c7c0010022 0x14746d441a38622) (w 0x126444288c721fe 0x4445e88bb113a 0x71612488f70002 0x3764312808105e5))) (q (q (w 0x220c501835b0b16 0x77601e824911ee 0x427444c852303ad 0x137c6314207822e) (w 0xd6c2c590ff074a 0x1d9c3dc82070a22 0x45c5d387711276 0x92447b800103ba)) (q (w 0xf0c80e41dd807a 0x81e0008011062e 0x223448482ef0a21 0x14444474209914a) (w 0x8240ee88a7140e 0x3cfa0eec24911ee 0xf0c0a886f90c32 0x774104c3171b52))))))))) (q (q (q (q (q (q (q (q (w 0x440ff818f038a 0x1a120e2c00111aa 0x9bc10084572002 0x8540088e8d061a) (w 0x20cc02c84728417 0x2cc4631851f0a42 0x8440828b271312 0x23dc449835b0b16)) (q (w 0xf446a843b0492 0x25f40e2820b1182 0xd6c7a3420b8002 0x82c481421f911e) (w 0x235401e88c1043e 0x231a105c0110346 0x7760ee889d0932 0x8ae10588d50492))) (q (q (w 0x2d2c31984571bc1 0x147c2908422845f 0x162c87f819318c6 0x243c5d387710ece) (w 0x14441ad82e905d6 0x22ac48190b91126 0xec10082471182 0x23dc0e2820b0456)) (q (w 0xf400088d50492 0x1cc4597856c8327 0x71600080110492 0x1b8208ec11d0021) (w 0x18145c7839511ea 0x1cc408e82011c8a 0x199444a411d8002 0x1643ea420b9122)))) (q (q (q (w 0x26241f28419094e 0x318c0a48b271662 0x427c02341498b16 0x92447b8149020a) (w 0xf410583f306b6 0x10ec460811d1002 0xe5447a8140808f 0x80400880010c0a)) (q (w 0xc445c7803b0283 0x4400081c5008e 0xf0c3028150808f 0x11c0ee41499b52) (w 0x44be88d50326 0xd6c4c041dd8492 0x2a5411c90b91126 0x11c0ee803b1182))) (q (q (w 0x25f412488f70326 0x27fa023c00111aa 0x25c005829b0232 0x8540008b8f04de) (w 0x47484c41938022 0x44be8193038a 0xec0c48140823b 0x64c08e8311171e)) (q (w 0x476000897d0022 0x1cc427d8485189d 0x39c67487f88283 0x50446485892436) (w 0x45c46380010e62 0x3cfa073c24911ee 0x64e1008189841e 0x232490d91491005))))) (q (q (q (q (w 0x4c407381930206 0x417441d81171036 0x22f444e88b5118e 0x11c08e824911ee) (w 0x4612073c00112fa 0x504092810386ba 0x1cc450189730ee2 0x3762098c0010492)) (q (w 0x1b3c55b835d0102 0x5a40008731126a 0x1de408180fe8327 0x439888030ff6) (w 0x2e2081c24911ee 0x2e6459811705de 0x64c08181c5a436 0x23dc00081310282))) (q (q (w 0x2372098c1690492 0x24ec0a087f92436 0x227c46d89710a46 0x4c612488f70262) (w 0x776000839317dd 0x64c081881b033d 0x92447b909f0e9e 0x25c20cfc1690002)) (q (w 0x236c105c58904b2 0x67c115c8dd113e 0x92447b813103ba 0x245c0a081dc8263) (w 0x229c503811714aa 0x92447b813111a2 0x259422d8a368263 0xd748c28770833f)))) (q (q (q (w 0x1cc4501812512e6 0x64a0eec0010492 0x408181dd038a 0x8ac0b4824911ee) (w 0x374a081c24911ee 0x23520c9c731033e 0x427c3a789271036 0x23dc08181931156)) (q (w 0x4c40b480010492 0x11c08e80e7121e 0x32a073c00112fa 0xb442f083e3003e) (w 0x1e643ff85011c3a 0x1efc387859502ca 0x42343f6893d0f72 0x64a00fc2ef06ba))) (q (q (w 0x241400f890b0282 0x22ec4848e3d1036 0x233c47f88a5224a 0x4023897d01ce) (w 0x32e08e824911ee 0x442783c50801 0x38742ae90d681cf 0x1ce48a487e91006)) (q (w 0x231c82e883b022e 0x23dc00088bd113a 0x181c55841318492 0x80446c8d9917d2) (w 0x247a0a0c0011c8a 0xcc7bc86651036 0x39c0a081e10e9e 0x4023897d0206)))))) (q (q (q (q (q (w 0x5a4065824911ee 0xce487811d0262 0x178486b83e321f5 0x1fa440185011c3a) (w 0x38f4177801f2292 0x229489288bb1212 0x23dc01988cf11fe 0x47402381870492)) (q (w 0x40a480108067 0x81c11782008197 0x822073c0010076 0x40e008800103fe) (w 0x383461d8c97053d 0x4c600080111772 0xd8468383d911ad 0xf9428f841906ba))) (q (q (w 0x1dac90d8b71230a 0x28b43fc89290b12 0x45c4b887711276 0x1b8c00087311156) (w 0x506487890302d2 0x39c08182010262 0x230401d824911ee 0x25f4023811d0066)) (q (w 0x4d45f440478002 0x2a546ea86050d0a 0x422940e78002 0x32c10080e70282) (w 0xcc01d88c1008e 0x25f412488f7023a 0x42019cbc50002 0xcc487800d801a)))) (q (q (q (w 0x11e12491868067 0x3d42065c9f10021 0x2e3c365826f0232 0x39e0008011042a) (w 0xcc4be8047808e 0x7d455041038002 0x4d612481d4823b 0x16f2023c0470065)) (q (w 0x40c019837f1d0a 0x8020a0c00112fa 0x1cc40cf81411e86 0x40c019800112fa) (w 0x192c4b6845e8283 0x26410b862712c2 0xdfc85785bd07aa 0x16f20a4c00103fa))) (q (q (w 0x8f41c18187a19e 0x5260a480010402 0xfc46781a51149 0x38841068d31124e) (w 0x5040a4820f026a 0x25f407388f70206 0xfe01980010492 0x249c4558a490fd9)) (q (w 0x25408e40e791aa 0x3bc30c826f023b 0x9c6ce86f9000e 0x1e4c6d483c3062e) (w 0xec019824916d6 0x4401f800112fa 0x401d836c804f 0x5541aa848681df))))) (q (q (q (q (w 0xb9c2c68e37069a 0x2ffc39886fd0dee 0x2b0a09ac23d0002 0x3d740bf80d1023a) (w 0x163471b8f99069a 0x1f046c882e70df2 0x4d428e85dd1006 0x23545ff82230c32)) (q (w 0x1cc4100823d219e 0x29b4000897d0076 0xfc008802701de 0x283468040d18066) (w 0x924398812f202a 0x2fda077c0010022 0x476000873105ba 0x3bc40f86f302a1))) (q (q (w 0x47409781f5008a 0x401d8201047a 0x11612480330022 0x324c022877b21d9) (w 0x80411e90cf01a2 0x664124897d004e 0xfc01d80110066 0x36746d440278002)) (q (w 0x9243988b6b009e 0x25f2022c0010022 0x8041c1823d030e 0xec0198027008a) (w 0x1e4a013c001007e 0xc7a01fc0010c0a 0x80411e8a950002 0x1c843704045807e)))) (q (q (q (w 0x1b7c1e38ab10d0a 0x834005829d1592 0x42640008a590e62 0x11452c86051202) (w 0x4398897d007e 0xca027c0270066 0x13c01d80d1808a 0x112027c0270002)) (q (w 0x2a022c033004e 0x25f40228a59041a 0x1b82077c0010066 0x3bc003829d1a62) (w 0x1cc4022803b0c0a 0x9c027803f0002 0x40a003c90f0066 0xcc0008d6d0786))) (q (q (w 0xec0234027800e 0x25f420b80270402 0x9e01980070002 0x1160088b830195) (w 0x1c0228027121d 0x158438a40278066 0x34401f803b041a 0x1cc44be802714b2)) (q (w 0x1c124802b0002 0x12f423d40078066 0x28041e28ead1dca 0x43988a7d0d0e) (w 0xbbc6e3402783fe 0x249c45581170057 0x3ecc01386190266 0x23dc8488f3f11f2))))))) (q (q (q (q (q (q (w 0x63c0ff88d50492 0x43c40038011006a 0x43c2013c0070b9e 0x173c0138033840e) (w 0xa6c4ff4027800e 0x277c0cd800b15e6 0x410a8ee71d1e 0x195c37f896e8077)) (q (w 0x468201fc0070002 0x22ac07381170142 0x23545ff85cf0266 0x11612488f7000e) (w 0x114878803f0401 0x4401a85cf0076 0xa22022c027000e 0x440d18001007e))) (q (q (w 0x804022803fa1e2 0x4401a85cf004e 0x7ec0c44027800e 0xd4013890e806b) (w 0x1cc42d68d50804f 0x2cc45840358002 0x23dc44f889d1406 0x23540158926808b)) (q (w 0x173c02281170266 0x63c153824911ee 0x261c30c80071c42 0xd40ff8f3f14fa) (w 0x2a015c007004e 0x424464288f9056e 0x1c01581db1322 0x4401380f903fe)))) (q (q (q (w 0x1a9c003402b8002 0x173c019802b006b 0x218a015c90f000e 0x34a2019c8c71666) (w 0x15fc0aa80330852 0x26c719827f0bce 0x18ac2338dcd1252 0xb9c81c8ee70b56)) (q (w 0x2a74340868520e6 0x23dc00087311d1a 0x173c124850f132a 0x9bc0409001000e) (w 0x38848788011042a 0x1c2e782010076 0xd2019c0270056 0x1cc400385ad1972))) (q (q (w 0x177c2338c4e806b 0x7a01dc583190a 0x249c45588c1022e 0x493200fc13311aa) (w 0x7c47b404582e2 0x11200fc9290492 0x2644848800b190a 0x6dc710803700f2)) (q (w 0x9c0038011003e 0x804019803521e2 0x9c01580070b9e 0xf7c01d401f921e) (w 0x26c033857f0b06 0x306c10b86b30bd6 0x40443268a4b176e 0x37843408551136a))))) (q (q (q (q (w 0x92439888470c66 0x1d9400389290b9e 0x9c87881310002 0x1c2e7802b0402) (w 0xac100803f003e 0x243c003801f0b9e 0x9242e78446803f 0x173c91f8007003e)) (q (w 0x42dc63e401f800e 0x32cc719800b0232 0x412487310ec6 0x9e00385cf0022) (w 0x4524401818d0715 0x22ac493811705de 0x173c09990f111aa 0x9c12488f7000e))) (q (q (w 0xaac5b64027803e 0x9c487402b88de 0x43c41038128804f 0x1c2e78731032a) (w 0x48fa00fc01f004e 0x2f1400f80070b9e 0x7e6118d04800f 0x1e487800d000d)) (q (w 0x2952006c2150c22 0x2354493892905de 0x22ac08b88c11206 0x92447b8039001a) (w 0x8c3da80070b8e 0x1c6c180070b96 0x9e0ab8006801b 0xc34587400d801a)))) (q (q (q (w 0x270c71b85e9026e 0xe400880290ec6 0xa600080070b8e 0x196435982950401) (w 0x13fc34286eb094a 0x14745a987e91072 0x361417785ff2292 0x313c0758447124e)) (q (w 0x235487880230e62 0x22ac08b801103be 0x9c00682530052 0x400385cb11ee) (w 0x1c2e5923f0492 0x99c16e8c1a801b 0x3d8408380b50c32 0x17fc1cb807b0d0e))) (q (q (w 0x313c46a8d85175a 0x6dc01180110e62 0x48788253001a 0x172c91f80070b96) (w 0x35f42514029800e 0x441248bad088e 0x400681b70046 0xa446a80070b96)) (q (w 0x9c000800704a6 0x24d41ae8ac68003 0x1922003c8db1162 0x414108400d8002) (w 0x25c448e88f68023 0x9e6b186e88047 0x21e434b81212265 0x113429788f70ab6)))))) (q (q (q (q (q (w 0x11bc6c980870056 0x1dd43ec87711042 0x2e043c0877f0c06 0x16144a1893b0ff2) (w 0x18240b4812d0b0e 0x93412d80e48053 0x29c055826b1dce 0x1ccc10a8fc904de)) (q (w 0x31bc910402b8002 0x364c01481050067 0x160c8fa802b10c2 0x249c314812d0782) (w 0x5a410a8e13121e 0xca014c0011182 0xb9c721402b8242 0x1dc43d68a55004a))) (q (q (w 0x454409640339286 0x5a40148035921e 0x2248f840299182 0x39f428a9033094a) (w 0x23dc28e852d166e 0x6c082810f0226 0xbbc2c284252182 0x243c455812d050a)) (q (w 0x249c46a800102d2 0x1e42014c0291182 0x854652403786ba 0x159c2248c048073) (w 0xe445581170fde 0x2dc13a84ab02d2 0xa404788f70be6 0x24f2014c0010876)))) (q (q (q (w 0x3f0c0a14027804e 0xe610a8fa1200e 0x9e4628839004d 0x38e41aa8bfb0e5d) (w 0x41455d82110d6e 0x275c01c82e7004e 0x269462c8f2f0c56 0x410a8e13124e)) (q (w 0xd740088032804f 0x9c323401182d2 0x265439988c102d2 0xce00080290876) (w 0x1a341c7924710f1 0x449388ab1546 0xa401988c102d2 0xe624d86ba8067))) (q (q (w 0xa401981b70be6 0x4449440298002 0x265432488c10067 0x4143f9403b8002) (w 0x14bc49e88f710f2 0x21a403983550266 0x28dc89e908908ce 0x47d40be82010c6e)) (q (w 0x22ac0968aa30b06 0x249c393890f11aa 0x10ec014803b0bde 0x5a401a88c102d2) (w 0x24ec01140359182 0x3962011c5770f72 0x24fc31b835510d2 0x491c6a888790402))))) (q (q (q (q (w 0x17401188930b6e 0x446081690bde 0x5492388928047 0xd7452a8d671b7e) (w 0x5a4011892900be 0x235446088ab1546 0xa4336803b006a 0xe448740158002)) (q (w 0x17cc00081b7239e 0x564818001002a 0xa2c47b402391ce 0x23b4015918e8053) (w 0x9441a2402b8002 0x854471802b1be2 0x322c21e8aba8057 0x1ccc797802b1c72))) (q (q (w 0x547fe8e13042a 0x22dc7fe80270002 0x1a12013c0151196 0x40bc797898308aa) (w 0x1172015ce13042a 0x100c23389f3220a 0x25e48f88b5f0ee6 0xd600084ab02d2)) (q (w 0x982013c02b004d 0xae00a88b71ffa 0x21aa01cd2471601 0x46cc084847f0a7e) (w 0x1aac1e8851d1b8e 0x20b201dc89d118e 0x22f441d85b101ba 0xfe47b8117118e)))) (q (q (q (w 0x59c3b9803910d5 0x12241e7851d017e 0x23dc2558117007e 0x231c44e905d0076) (w 0x384c013802b116a 0x42443f40398002 0x147448a8b7b0a7e 0x21b46ae87c4807f)) (q (w 0x1a3428e853f10ea 0x119c244847f007e 0x1aac45591b3050a 0xa1417788ae807f) (w 0x118a022ca030a46 0x4a52023c0011e8a 0x1d0454d87c306b2 0x200c04187c10e6a))) (q (q (w 0x119c2468d2910a2 0x45401a8081008e 0x7e48db88a70222 0xd62558169008a) (w 0x2344027c52303f1 0xd64938035113e 0xf3c28e81f91155 0xfc47b80350912)) (q (w 0x9c015803902d2 0x443c888a0804f 0x3ff447688ef06ba 0x2352015c8cb116e) (w 0x9c019c8c10066 0x2214923816c806b 0x2a2c08b8f6310d6 0x384c01d88f70956)))))))) (q (q (w 0x227482e88c90d6a 0x9c01588b5118e 0xe60008035002a 0x25c401dc08102a5) (w 0x1ec43a489791286 0x1e0b488b1000e 0x22cc14282ef2181 0x237201fc169035a)) (w 0x23dc01f889f034e 0xbbc2328984807f 0xbf 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,223),(1,218254266155014),(2,1581153),(3,343045836609924487218096134515928305459232),(6,2072690),(7,986407080080040086),(8,69822218154075798098108448),(9,71783423479384008735369059903935291414),(10,74962293187201910412099663),(12,2765583720555397157625573058723831551799779360),(13,36574249231379782783402039),(14,846849518089030855946956030024),(15,3209985700643714891790),(16,1121523315909451977),(17,74962293187201911351673018),(18,11585118278275161350194),(19,42041866001036592540129284064021274656),(20,127007485272150),(21,343045836609951726130570013652227795304480),(22,94904919883651758609063985),(25,76170849896277087137521696),(26,41210956502041063803992368897858428960),(27,309521584070432314625576140826),(28,41210956502041063803992331512852201504),(29,1040445319147610127),(30,119859250954267),(31,5111697116492189590936177749745696),(32,10469253137),(33,10470162465),(34,2765597333179099015824305861938894093622181914),(35,515045623493168444301780860954),(36,16846266539),(37,563003283695091741),(38,69290431231857410485823701071943671825),(39,299616249703454172812820275232),(40,234211372765085711),(42,1835201),(43,86446239747655518607122519),(45,14698537099),(46,139104395567159),(47,623958354049022490539918245926),(49,1040449725315358862),(50,9335183041708808675494),(52,16980598874),(54,9187514493733734596722),(55,995415378846400626),(56,15237402448291596337159),(58,12618117929805699014681),(59,31905163512812197951481212663652155414),(63,139104395845837),(70,8892339555959957332059),(71,1761313),(72,123709487816849),(73,69823657419012089832390791),(79,309514329630174497402702463008),(81,1008926175781453851),(82,1072093857196046178592611368982),(84,856730375250625764442864574490),(86,1139543211977146471),(87,923325894273122440),(88,132504104689824),(92,2810141641183465347542788487094354378714513434),(94,76473745654660274002067534),(95,1042382087327481035551121268758),(96,299610809315756342266617364505),(97,1135044011470151863),(98,1392655),(99,123709756219537),(100,1013430877135962272),(102,1581239),(103,8523382168583600005267),(108,8338914727845095194738),(109,74960485185565614680776737),(116,9298280541963484414159),(122,4462657536921223530864991035064458),(126,67704310402336725674491930),(127,708177872841491424612241301536),(128,14352854951277199802385),(141,8191327264458147045523),(143,9298276019114752237646),(145,4543799551108154024646519560601626),(146,9298276029016866521177),(149,117659959230615),(153,136354474958935),(156,8486502186835405381729),(165,8302025743846790660240),(166,8191345281056015335538),(172,299616249703440646620574048278),(175,11437499287489785290790),(181,12282314921),(186,67959316870464644861077941104752885792),(187,576916632556178036795283791910),(192,124528251687765581784162329),(193,9224493557421503586418),(194,1013416029835419671),(197,3394610782210772672534),(200,9150666051476583276659),(203,1581110),(206,9335047882586253582369),(208,6899897523071393882256),(213,66498631651092862805975184),(215,2535588437305548024408092587778074),(228,1013428127551463581),(230,105563586494497),(231,4422102624257213091369524367876211),(232,5111783787106089102680146289229939),(233,4612122915974116999197),(235,20106885871129542798751118058454253590),(236,981890281547448353),(244,123708950913169),(249,968374537145335946),(252,34759975017706603835482144),(261,309521583406466636955775328288),(265,2332638054458734359515138187444234),(268,284745856294081232413839851546),(270,284753715345052498620337020950),(271,4685791270895247782196554292789274),(274,6863017558367844589683),(276,19109620063423166770211377184479043616),(278,1121502422638174368),(280,36574249204354882725953561),(283,9298244490073432490123),(285,517276387849255355810583870719605722005521),(287,8338914727844826472562),(290,3189387694596430580363209936037807846540386326),(295,114859537981668596111482906),(296,16175169617),(298,8892330559207405863110),(299,1116998272919207993),(302,76473413541193956875018385),(303,1117015867454496920),(306,86748507668151476273987599),(320,309521584070535900715809177632),(327,968375087236817043),(333,100617327632498),(336,819754100241612915),(338,1013427576855863319),(349,1139548159443640499),(353,7626810007714493832351594782195768),(362,1121528813870391410),(364,74962256293718160636829811),(370,120410953375858),(387,132505111470253),(388,1121520016166199441),(393,794657),(401,1085497268072366281),(402,1116998273120780440),(404,1116994424628682904),(405,968387731620257906),(409,8302016736099256500381),(412,76171514199764863985188979),(415,86447494099214436525146126),(431,1117006517511323681),(433,8276094731445308140653526317793302),(434,53340344482982234131238060359843840022),(436,9298280541963484070003),(446,9298276038363789598892),(452,14899961970),(458,13892952203),(460,16846119026),(464,63145956778113885530151118148204986424),(474,1008901434487865377),(475,927847086555775009),(491,3394610782210772647950),(500,69819930712773014048923673),(504,614091105863399086081110040744),(515,58334913813285427608764438),(516,1013430876330533017),(520,139103657795805),(521,309519770017737215012013080598),(525,34760233285631687147348018),(526,3578961116714380795926),(530,2066283061724913549334),(533,999920627204333703),(536,1121520014421336178),(565,571995401576583102792582938762),(566,72846267147485091458572488),(568,846825948315481241548315213846),(573,1126034061355532402),(574,75263934238195073376559248),(584,981904030141407347),(585,37783396492984790827851801),(586,1135043461982560371),(600,9187564036076602826866),(601,16175046873),(604,118211795902578),(606,120410819158130),(608,117112149532786),(609,1135041810500321395),(611,8523364149783218405490),(612,106115355639965),(613,995415378779332723),(614,72846304027460790325469337),(616,1013430327178813600),(619,846853145309220564801958363154),(624,69823546725036849028481158),(625,1121530463808970967),(631,626471714886888568383459295347),(633,106114952962201),(634,136904768463029),(638,36890539555423013664474058918764658803),(643,74962256293718162717466831),(644,75264524637605818181296335),(645,9335174030109829619916),(648,3210026235240592629789),(651,1121520016703488160),(658,72544072590571531473723507),(664,1040455223410811022),(671,119311441690777),(677,9150449835259397087257),(679,1040455772629721271),(682,5030594721826719419175362844950680),(688,842271545871089778),(689,62266395009626398927216774),(690,4612203968122623287321),(713,8302021235300099137689),(715,874040981626041832441477595162),(727,36573216069578322816008206),(729,1751930493160529935),(732,126456388042925),(733,132505111339181),(734,846779544820039794),(736,1135030266232520860),(737,123708011454492),(740,9187487461138303746081),(747,1013431975841865881),(748,8523377664432269901847),(749,139104932995265),(753,6511272506593640068554884049764378),(754,529901812135089093925043077267),(759,16980598898),(761,1085489568873054241),(765,1121528813870309557),(775,594277112176903336191989309465),(779,131956026753114),(782,12953550881),(786,710606902395427608525661249562),(790,1085491219952566425),(791,1017933924591100018),(800,4192975678860342424932223391143930295453319200),(802,126034796857414182844719159),(803,1135045109437907059),(804,16980361330),(807,37783101318056363772248104),(809,72846304027456941967335566),(814,8855504620655008465011),(825,37783101264017565484982304),(827,36574175444400737622622240),(830,1445724207648178236),(836,36574286156377732552253472),(838,36574249060222102464053273),(839,537320987417808517285672173590),(842,13651572463043227607090),(844,1013430876330262673),(845,1008919579114192929),(847,1135043461982355571),(848,136905641074802),(849,9335052420824926757018),(852,34758794281953104350101526),(853,127008090284239),(855,132506252337312),(861,1085491220154286240),(863,1117024664151597271),(864,3210102802481504583694),(865,66498779238556251163148428),(866,9298280541962477576307),(867,9298280537014675341427),(868,5132066196709777698117437411999896),(871,9298276029017134923869),(876,76473782579684614801621107),(877,1121523315238363340),(878,9187564043225643262066),(887,76170591286023999340290080),(898,5071152112789361031424639741034611),(899,16845856882),(901,6369280797389296321101713841291323),(910,36574286156377732552261664),(911,9335174030109896532046),(913,1135044009322422387),(916,623997044324473768516387455091),(923,69521425946094037854437510),(924,20106885871129542798877218848020627482),(925,136905372786893),(926,213308745809960),(927,34456525915544702910005266),(928,222652312666118),(929,224851335921670),(930,224853617901608),(931,3449143),(932,3514655),(933,3547451),(935,337599988720117791765793691190697963216922),(944,3547417),(947,3416349),(949,37782510941179011878092822),(951,1121528813870309583),(955,106115556966557),(956,3547423),(962,1013428126947156118),(964,1819510327235371014),(965,234211372765085706),(966,8301967184405774606478),(967,9335174024063186772175),(968,299616248522722925113529073690),(970,136905372598441),(971,136901546647641),(972,3383607),(976,3547447),(978,1085494518957596841),(981,3383611),(982,3416379),(983,104576695600647841765367834),(987,67103279131938002254094475),(992,3547457),(993,11806461178465904492561),(994,129359527103597574468550682),(999,224306009833544),(1003,1017931725836279922),(1005,282266651374322594358569009170),(1008,3383639),(1011,3514711),(1013,3383643),(1014,299610809352780439751368302624),(1018,114852565094406982325723196),(1019,76171477306276165937881288),(1023,3514721),(1026,11807033205447031390240),(1027,8892344075504718160017),(1028,1013430326775996573),(1031,1139547611097473245),(1034,4132561611054912176172),(1035,15637889193),(1037,36574175444400187866800160),(1038,1139534415481421978),(1040,3416435),(1049,9150666047630171045977),(1053,9150593984536695742522),(1054,1139543211977171104),(1056,3416445),(1057,1121523315909517519),(1061,3383667),(1062,105563317993505),(1067,1085485721589457035),(1080,117659959230487),(1086,1013430325232271517),(1099,517287690242628605853346771535619414253600),(1105,3357676757270472687638),(1116,1414166021082071069),(1119,1040453024387555530),(1122,238055407747094),(1138,16108011726),(1141,1013430876934668495),(1155,128102769434758),(1158,554663031141388825653586690108),(1168,616566985831266862540575596744),(1170,1121528813870129336),(1176,8191336267258550116494),(1181,3383583),(1182,2398346976348357214230),(1183,292766964819116057),(1184,69823509831548701609443443),(1185,1288079525166710806),(1187,999912930488696977),(1188,2398328957551801221134),(1190,3449209),(1191,16846184635),(1194,36574286124865180886564896),(1195,36574249208860685067837495),(1197,194073399132182),(1201,9150666051479267770566),(1208,10551947485560669921312),(1210,999913480377655311),(1212,1288079525166710798),(1213,10551974509357860085774),(1215,1400667316559282190),(1218,11437526296992653131814),(1219,136355079839911),(1226,1499200),(1229,37782510824073876493189162),(1230,981890282352754721),(1231,436899197002948622),(1232,1040449725315334286),(1234,127558852821175),(1235,1121523864993988761),(1236,136904701427881),(1237,2398346971950310670350),(1239,102815814008966),(1240,100615448084504),(1242,1135044011470151851),(1243,1139513522008596634),(1248,37782916774043986778521632),(1249,102814874558598),(1251,2580767),(1255,1139543211977072800),(1256,1040449725382910154),(1257,986406530055225478),(1258,1139534414675706009),(1259,139103322218696),(1260,139101174341792),(1261,106115288629401),(1262,76472638732920062094139546),(1264,69823546729544850863652978),(1268,2629943),(1269,45941579469809861215387670),(1271,2810167),(1274,12765664862997775466555),(1275,3247018808625516986390),(1279,127005875388566),(1280,139103053766856),(1281,9150593984536427307062),(1283,9150593972441799458873),(1288,106115422945453),(1289,106115557187752),(1290,7505115550092362133623752429551632),(1293,9150621010532305518689),(1294,75566055066686831400796298),(1296,8892366589104003539078),(1297,1139547610090455154),(1298,842273747645841542),(1299,16980361435),(1300,16779059407),(1302,3416411),(1303,8597025012095827361942),(1310,127558852591799),(1312,8486488679886492393677),(1313,1135012671697158205),(1314,9187460451637516640371),(1315,9261130318940826394688),(1316,138548934615101),(1321,13873037025297109516376),(1322,37782289463144991978422294),(1324,13893066891),(1325,1139543210769096904),(1326,8191327264458348617875),(1327,11409694859),(1329,1966183),(1332,16175014089),(1333,594278926894212714844285698190),(1334,1135030266030686301),(1335,8892371093803075444872),(1337,13892927627),(1342,138554640236716),(1344,1292661194280861752),(1345,9298276038363789492392),(1346,623997043586536433429639331955),(1347,37783211921949166198521888),(1348,986406530055766216),(1350,3039543),(1351,9298010295746184970396),(1354,126456052400296),(1361,136352327213111),(1362,999913480378310791),(1364,4464580488031405129753),(1368,132505379938511),(1372,127008761372807),(1378,9224214310050988122227),(1379,11585073225236054728730),(1381,118211392749703),(1382,16980385906),(1384,128108541165738),(1385,1085491220020134095),(1387,14899699826),(1388,122060489023623),(1389,83568722632727),(1390,9187491979034602627275),(1392,1013431426891849943),(1393,12618009843414642122777),(1395,1085485721589465289),(1396,616559126411297644121521619088),(1399,136904298930380),(1400,9335038907277064642675),(1404,123709890977992),(1406,9335178535360402260177),(1409,1085491219147604166),(1410,12953493664),(1414,132506252378321),(1416,1013431976446238880),(1417,8892330562506007896262),(1423,4611951758295341178902),(1424,1139544861244612796),(1426,106113677860960),(1429,1288077324331466777),(1431,100617461899411),(1432,3394610777814538125334),(1436,106115490029721),(1438,10551947485560401297437),(1440,75566055071195379099353292),(1441,2066283061724913516558),(1445,136905372786896),(1448,8892330557008382443662),(1449,123709622419609),(1451,124528251687765581851271193),(1452,1040430481446068370),(1456,139104395854029),(1457,1288061931168702486),(1459,837753097467387927),(1460,85772108693537),(1463,1040449725517127830),(1464,12765709902292852490266),(1469,3579064711049474424854),(1470,3247018808627060539418),(1471,1085494518957400233),(1472,12987052816778052313120),(1475,37222846517228019213326997614924824720),(1479,13893034119),(1481,8523377664984039940300),(1482,113812339654689),(1483,1013416031648391321),(1485,10469515297),(1486,69521425946094587946287304),(1487,8523382168583667310797),(1489,1121520017039089872),(1490,29319845736435871566536763),(1491,1288077325875019802),(1494,9664208929),(1497,8560329705974331457736),(1498,127008761307271),(1499,1121530463808970968),(1502,7708108006276379231926934898696224),(1504,1558296054712582203),(1506,15033958433),(1507,1121530461929537689),(1509,1396163716999209010),(1510,73752592536779443454320793),(1512,75566165747153472748888179),(1514,9187564043226314301583),(1515,9224241334399142174874),(1517,1585381974309797920),(1522,9334894774494520754291),(1523,8191336267808910180550),(1526,139103321661585),(1530,74962256293718162583183475),(1531,842266599142613106),(1532,1013431975707648145),(1534,1117024664487215239),(1535,12886179873),(1540,1035933477075992609),(1543,136902151184556),(1544,9150666051479267647654),(1545,103371201177185291808202822),(1546,626472924403003992271492874447),(1549,11409776786),(1552,36574286124867380379582496),(1555,105562780868657),(1556,8892344075503846113422),(1557,86749319824808420141703193),(1560,75264524642109967228846280),(1565,139103053611165),(1569,1085494518957662409),(1574,69823657405504043890573454),(1578,1139531116678127770),(1580,127008761258150),(1581,837770698042974323),(1583,851280397144834163),(1584,9335169526510470668403),(1585,3579082725447983906838),(1587,7869884440546367514938403241328657),(1588,118207768879242),(1589,8892371096552592826482),(1592,990912328974811250),(1593,1085491220020125856),(1594,76473782579687363916177523),(1595,5071152112486945073019558468599923),(1597,1139547610090717298),(1602,121510733349021),(1603,5050916748228279694518374927663136),(1604,15101288562),(1607,1121528812595183789),(1608,136903762043084),(1609,1121523315976560841),(1611,136903761952921),(1617,11806479192865622130720),(1619,11806479192865622065184),(1624,1135041810433212531),(1627,684582881179615246),(1630,16711606441),(1631,1139544860841803964),(1633,66497856833785376934101137),(1634,132505111470283),(1635,5050916748228279694518374927654944),(1637,10551947470167238508569),(1639,1121530462130856089),(1641,9298280537012527595635),(1643,75264192533143952200892568),(1645,1044962122311327951),(1646,616563660990083490834089107660),(1649,127006881923187),(1651,1139547611365736648),(1653,1126003273486229651),(1658,9335174030110903509197),(1660,14020088512500852293692),(1661,9187564043226314449110),(1666,1288077325875019790),(1671,1085495067505434827),(1673,136905372598473),(1674,1121528812595175628),(1675,9335137992516851917007),(1677,1585329197751664657),(1680,1085481872359006368),(1684,12987052816778589241376),(1686,544759813907237043329574289551),(1687,1040455772629557383),(1689,623997044324473749823011897524),(1690,1040449725315375251),(1694,1121523315305160857),(1696,927847086824210465),(1697,12618090910408166268950),(1699,117657945710681),(1701,309521584070535900715876286496),(1705,16980361403),(1711,1085495068377948360),(1712,1396163716999208998),(1715,37782289463144991978422286),(1716,9335137992516986142927),(1719,15200680102428179562528),(1720,15503646777),(1722,8301904116418267545624),(1723,71636972226331059042861204),(1724,14020088505352482938909),(1726,103916399558813),(1727,224854087524358),(1728,950359589014364275),(1730,123709890822301),(1731,8302034751047790559389),(1733,1126002723327918234),(1735,1035949424625729650),(1736,96723289783473781921480736),(1739,13872514559911175979096),(1743,8302021240799134081227),(1745,127558852821161),(1746,106114214789273),(1747,1139547611097399374),(1749,15503646862),(1752,309521584070553915114050027549),(1753,15503540393),(1754,1126003273486385299),(1755,544755278406032920444406988938),(1757,69823657423518442399604878),(1759,10200997911),(1760,113809252540554),(1761,13892731023),(1762,8191327264457341853834),(1763,571996609764109550677930729494),(1767,9261233907786281304210),(1768,98416425255046),(1773,127005942538390),(1777,13624262795),(1778,1040449725517127703),(1779,136349642858551),(1782,1040455773166624934),(1783,1040449725651321031),(1784,15503646735),(1788,11437499272096421175334),(1791,127008760782983),(1794,1085489569880154254),(1795,1121528813870399654),(1797,8302034751047723122845),(1799,11843647428077900193814),(1800,75263934305763913543311520),(1801,1859699),(1802,1049465171377447046),(1806,1540279456911474743),(1807,8265006121920630620221),(1808,123158188392481),(1809,927843788289327131),(1811,3209985700644520198158),(1815,137451571470506),(1818,36574286124867380446691360),(1820,8523413693231168536710),(1829,136901614207129),(1831,1139534415481405600),(1832,9335065932723656450247),(1833,9335065933273478987933),(1836,132506722246868),(1840,6899906537418346700947),(1841,75264155684704447117074579),(1842,66497856869814173953056908),(1843,981868287690989591),(1847,56826413423925238221193367),(1852,16779059415),(1854,1747449987975569480),(1859,15503999111),(1862,15503655095),(1863,12349530278),(1865,1130540411842420905),(1868,12987016787981905813536),(1873,132506655137993),(1874,136905372827879),(1877,9335174027362191507637),(1884,136904701657257),(1885,123708951314577),(1886,5091454329735835829346296296702086),(1887,9335151509361906786461),(1898,1117015867252736089),(1901,8302007725051442626717),(1902,927847086018904097),(1904,123159664853081),(1910,981870486713802769),(1915,15637749902),(1916,8191336267258751205514),(1929,138555177181353),(1943,15906324646),(1945,1085495064350826639),(1947,309521584070553915114385768480),(1948,8523413690482456576143),(1956,9150666051479267508390),(1959,137451907014829),(1968,132505111314598),(1969,4612208486017445404701),(1971,9224385467731911721114),(1982,842273747646120104),(1988,6899906541816393212058),(1993,1288061932712206361),(2000,127005942538418),(2005,123708011643033),(2006,123708011520153),(2007,11437499272096421175318),(2008,1139513522210095258),(2011,113810863341714),(2020,1085494517749465271),(2022,10469466139),(2024,5050916748232006472816148891484312),(2026,15827824379233628250182),(2036,1441187618913443865),(2041,8191336267258549878922),(2043,309521584070549423609117614102),(2045,1035911484024561697),(2050,1837537373954220104),(2051,6863017558368784269427),(2055,37782510950181810334679046),(2056,113259563843727),(2057,13892894855),(2059,1558331241366511698),(2060,4132561611054912176177),(2062,1121530463808970936),(2065,1013431972486389905),(2071,127008761233591),(2073,213858702778378),(2074,106115490029747),(2075,12953493683),(2081,1049465169229701263),(2085,9224385467731911786650),(2088,9187564039927511089312),(2094,9150449853955188408377),(2095,1950108670390173710),(2101,9187491980133442781341),(2102,9187491980680044454033),(2104,7504798598752878630140239046606888),(2106,950361788171845811),(2109,1013431976714698841),(2111,132506722246863),(2113,9150666030035837517881),(2118,96718677800160054364004384),(2121,103916131229862),(2124,1966310),(2125,11806461178467179749408),(2126,9150404801458388541468),(2137,100063678832697),(2140,12214525975),(2144,3209985700644520198170),(2146,37782510891613025684635670),(2148,1121528813870096557),(2150,15032918049),(2151,127007485935751),(2154,1589820698388570126),(2156,10552240221737351307296),(2161,136343804387383),(2163,136903762042904),(2165,309519770017737215563647942678),(2166,12550774926),(2167,1966159),(2168,1966286),(2169,83567246254135),(2183,26297162157928486757777430),(2184,8265136755452319170704),(2187,123158188490785),(2193,1121528813870317752),(2195,1445703312900284454),(2196,1121498023584923801),(2208,34759827313132582266470429),(2210,113643491624268673533354039),(2211,34759827313132582266470426),(2215,138554640236733),(2216,138553095626845),(2222,106113610784921),(2224,1085495066498539680),(2227,1288061931168702478),(2230,9664471073),(2231,106114416181408),(2232,106115489800337),(2242,1032517555239932545706618224699),(2248,1117012566838542363),(2250,1139547609419407541),(2262,8892393606850322595992),(2263,138548934844507),(2265,8892371094903124000975),(2268,14899962043),(2282,8523373161384681005198),(2283,138554640228521),(2292,10552519480646496944150),(2295,106115557072924),(2296,3357676757270472687630),(2308,981868291314892833),(2317,12987070831177367224352),(2319,102266863780012),(2333,1085494518890602715),(2335,1884366),(2336,132506990534801),(2339,1085491220153868441),(2345,12987016787981905428497),(2355,8892344074404871397580),(2359,1121502422168338592),(2370,284752808613717738307371589654),(2371,284752808613717738307371589657),(2373,309519768837001462063827255318),(2379,9187564043224837718169),(2381,113262180835386)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b9c040905f1071 0x237443686b500c6 0x336c101862b00be 0x384c142868d1bda) (w 0xfc355851d1156 0xd401c8169000e 0x9e00a80270056 0x3f4455402b801a)) (q (w 0x486a01ac3c1124e 0xca01cc8bd1076 0x343c12a40338056 0x14d429f862b1562) (w 0x3044a6886b0dda 0x147490d81d30ffa 0x3314581403f8002 0xfc45e848924ce))) (q (q (w 0x231c464889d20ba 0x31a45b7403f916a 0x100c04091f1094a 0x2744231825f081a) (w 0x41e886ab1726 0x2dec52a891680bf 0x12e412b8b6f020a 0x119c23f8ab10a7e)) (q (w 0x5a4355851d00be 0x1ce24491b280cf 0x3794631406780ce 0x17c2c484a508ce) (w 0x1aac28e88d10246 0x332a02fc8dd02d2 0x21e412b86871502 0x236c02f84890a76)))) (q (q (q (w 0x147401f8067113e 0x9c35583d118d6 0xfe01980230056 0x2f2c8a282270e7d) (w 0x1e844a6836f074e 0x1fb40b186bd0f82 0x1ce461088030ffa 0x22f441d80390b12)) (q (w 0x2f9a01cc8c711ee 0x42448b03198a 0xf4521893c80bf 0x6043f0807480cf) (w 0xf04033924710d6 0x45c01c848900be 0x231c464889d20ba 0x8c0158027116a))) (q (q (w 0xe6000803311ee 0x17e09280b9122d 0x17c6b38b71140d 0x1dc45168bc10d9e) (w 0x1174040840312f2 0x1d6000816908c6 0x1d202fc05f1269 0x234201ac169006a)) (q (w 0x227c46e88db0416 0x491c4404035806a 0xbbc08b818100ce 0x24d407f88b31276) (w 0x2a8c52a40678002 0x235403388ab022e 0xcc47b802b006a 0x9c011803f0072))))) (q (q (q (q (w 0x29543b58a06806b 0x5a402f88ab022e 0x45c2918b7a80bf 0x17c44f88db11a2) (w 0x5a401a84670912 0x9c01f88f70072 0x240c01980230056 0x21144a68a528047)) (q (w 0xd74342864d0e26 0x80c0bb40278d6a 0x1aac6f68cdb0a3a 0x1a6c9238d408057) (w 0x1552019c001076e 0x2f14000848d03d2 0x23c2f980150066 0x560008023036e))) (q (q (w 0x78c12e40239246 0xe600a90f0806b 0xfe28e86ab1075 0x17e0b48df11291) (w 0x22f2033c0150321 0xfc463905d0cee 0x25e42d98942807f 0x1cf483888270ef2)) (q (w 0xec4a44075850a 0x1d417590c1084a 0x9ec10c835906ae 0xee14281690c12) (w 0x206c014c0290ced 0x229a03ac85110ba 0x23dc02281171a36 0x1ffc4a181051342)))) (q (q (q (w 0x1ee43df80811276 0x1d413d83a71292 0x1d601f81692166 0x268445581050d51) (w 0x7e433b88a680f3 0x42cc03c88f7008a 0x5a44938075012a 0x19c01c8023007e)) (q (w 0x206c1778028807f 0x242448288ff114a 0x19c01c8015007e 0x22c401d88c68053) (w 0x1166df8424807f 0xfc4318bed04ae 0x1c0b482850e1a 0x1e85988c71162))) (q (q (w 0x22ac29d82850089 0x451c455403f8d56 0x5a4003803f11ee 0x19c01c80231182) (w 0x2f14003c9030052 0x20fc17383a08053 0x212c7d087c1105e 0x1a441ae827f104e)) (q (w 0x180408f88ef0836 0xedc76e82d917da 0x12ac94d866711da 0x1c04788f7002a) (w 0x21ca01fc0290046 0x1164ce81d92046 0xa400381c3007e 0x6bc477403f8002)))))) (q (q (q (q (q (w 0xedc76e8bed023e 0x23dc94d81690cce 0xfc4558617011e 0x1c00a80230052) (w 0x214c811886a807f 0x2a3450a40758002 0x213406d89d51f5e 0xa1404788f7036e)) (q (w 0xf3476d40799156 0x25402384630a3a 0x1d40b480790916 0x19c45581171126) (w 0x71c47b81b70956 0x1c04781c3037a 0x1140008029007e 0x400381c30052))) (q (q (w 0x1dc43728644800f 0x23dc0fc89712182 0x1e00388d48053 0x24a201fc5070d55) (w 0x230400880010c92 0x49a022c903000e 0x2684031846b0012 0x11e00080950126)) (q (w 0x18e4538a030ced 0x29ac0828099098d 0xf4428e804703ae 0x22b4488892d0d56) (w 0x20cc3a740678002 0x2444841806711ee 0x11401c8007002a 0x243a003c8c102d2)))) (q (q (q (w 0x1aac28e90b30cee 0x1d640d890e80cf 0x19c47b90b300c6 0x11401c8007124e) (w 0x25240238c26800f 0xf4429890b30102 0x309c1d3404782d2 0x24a41aa87b9006a)) (q (w 0x295449e893b1126 0x22ac08b89710a22 0x249c02388f72166 0x23040b480070046) (w 0x240c0228039002a 0x408c43c400791aa 0x40e18bff175a 0x1e46a8007178a))) (q (q (w 0x5623485950bbd 0x1d24011d0330201 0xb417487b10e7a 0x403a01ac27704e6) (w 0x5940b081130a5a 0xdc9458d4b150e 0xe61ae86b5006f 0x2fa022c1172515)) (q (w 0x11444d4047822e 0x322022c883213a 0x40db85f30936 0x19e0008a2680c7) (w 0x24a435a8d71150d 0x1c0338a43124e 0x4cc00c40798b06 0x23dc03dc8ab121e))))) (q (q (q (q (w 0x24a41778f36810f 0x280452188ab124e 0x384c46080871886 0x43c403c80070b06) (w 0x384c31a89a480f3 0x23dc03d88c0810f 0x43c47098c43010e 0x2f140038079190a)) (q (w 0x31845448b4080f3 0x384c62180010e02 0x2e042c8901880f7 0x329c67c8713002a) (w 0x20dc3e088410ffe 0x1ad41ae88391062 0x148c4d88dda802b 0x1ba437382e705f6))) (q (q (w 0x384c4d2862b002a 0x289c49488e70d6a 0x43c433688c1124e 0x148c00c40158002) (w 0xe4494401991ee 0x22ac177801900f6 0x249c48788c1002a 0x2f1403c800721e2)) (q (w 0x33c005401591aa 0xaa00ccd2f00b6 0x2a015c8ab05de 0xb9c01cc215044a) (w 0x1e67098d2f00b6 0x4140b88c8509f9 0x2043bc88c5067e 0x2c161826f1072)))) (q (q (q (w 0x289c2a783cd0c56 0x16c81789a5042a 0x470980191a5e 0x148c46080790502) (w 0x249c709801911ee 0x1e240af4019921e 0x5943cc80710e82 0xa141d282190f72)) (q (w 0x14fc5b38dc680e3 0x1e65cf86ab07a2 0x5449380192165 0x45c0ac4087800e) (w 0x22648788ab0a46 0x230401588f7010e 0x5449380070032 0x5646a8bc51c26))) (q (q (w 0xe2200cc3c909ad 0xe24003402b8002 0x2a9200ac001002a 0x34d45bd800b08ce) (w 0x414355851d02aa 0x12dc58640878002 0x14ec09085f70a2a 0x152c38e40938002)) (q (w 0xd7435a809310f2 0x24a471c862b15f2 0x289c56c89a518b2 0x43c449388c1042a) (w 0x47098015000e 0x2b844f0409391aa 0x1cca050c59d0b3e 0x24c01540a78002))))))) (q (q (q (q (q (q (w 0x2bf47274093800e 0x1c042d0883d09de 0x48ec03140b38002 0x24c00a800721e2) (w 0x542448fc88127 0x1c01581910126 0x5491d80068127 0x388c2258076816b)) (q (w 0xbbc3c885af022e 0x249c46088ab050a 0x12942748b2106aa 0x1ec5a0870511ee) (w 0x24c003870118c2 0x1de00080b5002a 0x23044558fcd0f21 0x24c03b8a43124e))) (q (q (w 0x2de70783a280ef 0x2c845a084e90e09 0x43808c6100f6 0x2e6945892880f7) (w 0x2dc1aa807b1182 0x22ac92382571b7e 0x24c00a800700ee 0xe248788001016a)) (q (w 0x1de46a8001000e 0xa1494289751c4d 0x23dc12b8dbf1182 0x499c455851d16a6) (w 0x1dc2448c611ad2 0x24c00a80070b42 0x309c402407b8002 0x224c3cc81e30f72)))) (q (q (q (w 0xbbc8a08faf1246 0x23044558117124e 0x2cc03d8bf511ee 0x24c00380771c26) (w 0x2546dd407b802a 0x367c63840b38002 0x403d8648816b 0x21ac3b0824480f7)) (q (w 0x45c92388390ee6 0x290c1b886eb008e 0x1e46a586b511ee 0x1564463905d1192) (w 0x22ac28e84891c26 0x1ec7518af915a6 0x24c00a8077000e 0x27a41d140478002))) (q (q (w 0x1e612b8dbf059e 0x1141e0815b16f9 0x14ec20588f708ba 0x1224521807916a6) (w 0x22ac02382850a3a 0x1ec7518af915a6 0x24c00a8077000e 0x2d5c44040458002)) (q (w 0xb3c9458799126a 0x11492382571b7e 0x14744558047050a 0x12247518af915a6) (w 0x1ec03b8015000e 0x22aa022c0010126 0x438c05c40478126 0x23dc02381171182))))) (q (q (q (q (w 0x1dc709804517ea 0x28405a404580f6 0x3f3446040798d56 0xf22049ca43127a) (w 0x387428187d30a4e 0x412c00b84a51afe 0x1e643f081551ac2 0xd743dc893d0b5e)) (q (w 0x23044938929211a 0x45c87180930b46 0xe64023807911ee 0x1c304807b008a) (w 0x235403b843b002a 0x168c03190f0802f 0x1c00a801717fe 0x175c34c884c808b))) (q (q (w 0x114023c001036e 0x5400b8bff0b46 0x450d4007800e 0x5e003923e802b) (w 0x5c0038139124d 0x11648788ab0002 0x2044bc87490f89 0x9dc4a4406382d2)) (q (w 0x1f3c81987450106 0x161c00d852d1cfa 0x119c2468ba510c2 0xefc26a806308c2) (w 0xbbc2128ae714b6 0x1e441ac8357050a 0x14200dc00102d2 0x1eac4c28337040a)))) (q (q (q (w 0x3ec0d440518f32 0x10541df806100d6 0x3be2030ca5b1876 0x6c031806110ae) (w 0xd54346828510f2 0x224c00081690f22 0x240c0b4879106b6 0x84c02c83368037)) (q (w 0x25243b882770f5a 0x1660b4828512f2 0x1ee481987c30e79 0x218402c805100a6) (w 0x24640318461091a 0xd641ab82ef050a 0x420181690f22 0x13c21288f70036))) (q (q (w 0x249c177890302d2 0x1141428017000e 0x4e200dc90f1182 0x13146e040458002) (w 0x2ac44ee86a308c6 0x5540ad8c551126 0x3a027c00100b6 0x109443c81050a7e)) (q (w 0x22447b804f0d1a 0x11445582ef050a 0x6c4938c61000e 0x426448780171182) (w 0x48fa00dc929000e 0xbbc01b4045808a 0x249c35a80451156 0x1c460801b06ba)))))) (q (q (q (q (q (w 0x491c43b401b921e 0x201a01bc0011122 0x129440e40518002 0x5540b484ff1206) (w 0x30ac595810b0fc2 0x2b4c28e848916ae 0x23dc43c8411247e 0x2b4c5b08d1716a6)) (q (w 0x48fc46084110912 0x24a4493801b000e 0xe8a02cc0072132 0x41ec01340618cfa) (w 0x492340278002 0x2048b3889280c7 0x261c1f884630b46 0x21243bc8f61102e))) (q (q (w 0x9c2c1868719f2 0x23041ae923f0912 0x16400d8007124e 0x235400390990002) (w 0x9e5c7800a8037 0x30a202cc7490361 0x3aea035c0010fee 0x381403540778806)) (q (w 0x23da035c0010912 0x6c006407b8b5e 0x5541b240899252 0x2d631281b08143) (w 0x4614082851d0151 0x1eec52a809f0fd6 0x22ac84682ef0f72 0x243c0b48589008a)))) (q (q (q (w 0x6c00389271206 0x27e460808906ba 0x162402287ed1155 0x23dc4938903121e) (w 0x2241ae8007013e 0x1f6c653409f9182 0x1eb43dc8025066a 0xbe417782f50176)) (q (w 0x359c00587711276 0x20404b809912f2 0x249c481806b02d2 0x1c3400d8017013e) (w 0x1c460808906ba 0x24f200bc0072132 0x23dc29190b90142 0x22ac06c908d05de))) (q (q (w 0x249c302890f008a 0x2304044835d000e 0x400d80170732 0x8fc03d88aa808b) (w 0x20404c800b0c5e 0x249c91f806b00b6 0x6c00380450c0a 0x2304044835d0e1a)) (q (w 0x23540039099002e 0xda00dd0cd002f 0x6f447280330cd2 0x7a47fd40338386) (w 0x1aea01bc0331812 0x6dc426887b0916 0x18c49140458002 0xcc01b8665008a))))) (q (q (q (q (w 0x70c0038bff0036 0x269200bc8d5002e 0x1bc475f401b9c26 0x85410f90071e5e) (w 0x18ec10088bd0c72 0xbac13c83a68067 0x116182828e806f 0x80203dc6470e65)) (q (w 0x165a044c795191e 0x1a1204fc5df020a 0x32c428a40a18092 0x439d84e31922) (w 0x2de29e86c48153 0x171205cc30f18b5 0x17e4588833309ce 0x408281850a2a))) (q (q (w 0x146425b8dee817f 0x4312060c0010a2a 0x384c6ff40c982b6 0x11f40f2906c8197) (w 0x14cc62640cf8002 0x1342068c0010d56 0xf841df40db83d6 0x102c25284bd003a)) (q (w 0x35fc2be857b0fa6 0x41cc843b02aa 0x3763508bc6803b 0x13b42ee895b23a9) (w 0x16c043814d0b06 0x2dbc08286ab0a3a 0x152043c00105ca 0x379a072c6ab0a72)))) (q (q (q (w 0x338c1e68af90812 0x1dcc3a3815f0406 0x65c1428d051c4e 0x39e002890f11ee) (w 0x118c241848912c5 0x1e7c3f385010782 0x45c137820302be 0x2044878e13032e)) (q (w 0x39c00288f70002 0x2264295886681d7 0x57c3cf874916c6 0x13440f2826f0406) (w 0x204075851d01b6 0x65c08b890f01ce 0x351a073c8f7000a 0x14487851d01b6))) (q (q (w 0x14644890e81b7 0x1382073c8c101ce 0x2f6c48740eb80b6 0x6cc04085310ca6) (w 0x1aac28e87490ffe 0x365c46440ef8002 0x1e7c1698285118e 0x3ac08280ef106e)) (q (w 0x80c3158ab9144e 0x384c35f8ded19b6 0x39c35588ab0a3a 0x243a075c001019a) (w 0x39c0758079010e 0xecc7d58d7480f3 0x371a043c2e705e2 0x35d2073d2850782)))))))) (q (q (q (q (q (q (q (w 0x14ac1aa83b103d6 0x1eb411c80e70662 0x3ebc040879b04da 0x1448780871c4e) (w 0xa1408b840702b6 0x249c4608e131156 0x7ac3164087819a 0x21e04388f681cf)) (q (w 0x36fc6398b1f0b85 0x24a414280e72476 0x33451388ab121e 0xac043800521e2) (w 0x1e6460800100f2 0x139455884cd0aad 0x43558a6916de 0x2fd41428028810f))) (q (q (w 0x384c460892702d2 0x1e8400940299206 0x21cc29582f11f5e 0x242c58f888d0bae) (w 0x4e0008117050a 0xa603c8029032d 0x5a40f289cf0025 0x101c8c8803d0146)) (q (w 0x1cc47f4013822e 0x21c3c2887880e7 0x5a420381050212 0x4c47b83d100e6) (w 0xa403c8005032e 0x8c48d988f68027 0x7ac0f2886b007a 0x22ec45e86af0912)))) (q (q (q (w 0x1e40148013118e 0x7942644013800a 0x2cc403b88608053 0x10ec449804d0b1e) (w 0x1363b8803d9206 0x240c49489710052 0x192447b8055022e 0x4c06680791156)) (q (w 0x1347c940738002 0x14ec4498dbf10f2 0x1aac48789290392 0x14455864900e6) (w 0x400980cd00f2 0x14ec6df40139182 0x27648b7404d817e 0x1ccc0f58fad0c8e))) (q (q (w 0x5a4493868d10f2 0x1e402a81971206 0x2052039c8c10002 0x224c4fb8d790a4e) (w 0x129c4738405088a 0x210480b8b31049e 0x25c43b887ad145a 0x218203bc169022e)) (q (w 0xd9c0f683350476 0x1eb4420889318e6 0x1344a187710ece 0x46bc03b88f700de) (w 0x5a456689290052 0x249c48188c11156 0x1cc878866d121e 0x33403c80050026))))) (q (q (q (q (w 0x10246df8b1e800b 0xa140678af91126 0x289c46088ab1252 0x1406680550042) (w 0x101a009d0f10002 0x240c4558169022e 0x210c47b8013019a 0x43c4460800500aa)) (q (w 0x176c70980e88027 0x158a014c0050026 0x2ae464880c10156 0x26d48b0826d0e52) (w 0xc746078e130e76 0x176c06689251696 0xa400280130c66 0x1400985db00f6))) (q (q (w 0x33c01e40138002 0x42e44b8877100aa 0x22ac460802b1206 0x143248929019a) (w 0x23da014c0010026 0x43c4002802901ca 0x4c16a80548053 0x243a002c0050052)) (q (w 0xa600280138626 0x42688af91c21 0x1be0db83b2809b 0x1ce18e83b50b91) (w 0x21e2026cc930099 0x21e203bc59307d2 0x224c02181b9018e 0x23dc49380db00ee)))) (q (q (q (w 0xa406688ab011e 0xa4709804d000a 0x1e32026c005036e 0x175c0204077812a) (w 0x106000920910b6 0x1e2a03cc0010bad 0x14c11082ad0496 0x3ebc563833713ea)) (q (w 0x1e843a58a2d036a 0x350c3f487e30ef2 0x23dc08b851d0d1e 0x5a44558285011e) (w 0x40db8e0a80a7 0x160c4ab835e80f7 0x6dc029814b00f6 0x334455808f11ee))) (q (q (w 0x21ac2eb88848147 0x442981c10376 0x13405180408157 0xa40db80770156) (w 0x33c7764041800a 0x2a12051c0cd10b6 0x1ec0ce8b69063a 0x10405180530296)) (q (w 0x13401480770156 0x43c400280cd036e 0x21ac8ae88848083 0x1360db81c10376) (w 0x8e46d991ef0401 0x1eb4563833102b6 0xd541738faf0f36 0xa141d88b050766)))))) (q (q (q (q (q (w 0x3344558117036e 0x14e002808f11ee 0x13435d849b10a5 0x6dc020802900a6) (w 0x1dda020c001000a 0x1dc02183b1036e 0x43c40148005036e 0x348424d8042809b)) (q (w 0x13241d983b1151e 0x10400281b7159a 0x22a002c04d0052 0x1d4c8028e9924a6) (w 0x1ca001c0030e86 0x2d42014c06f073a 0x106000848d012a 0x2d42026c0052131))) (q (q (w 0x3347b0907f2086 0x402a8489000a 0x16002923f009a 0x2e7c205842f18e1) (w 0x4262811a809b 0x288c83a8c7a80a7 0x1ce000851880df 0x17f203dc0010a35)) (q (w 0x42fb408b8002 0x2ae00084628147 0x15e205fc0010b01 0x423040c18002) (w 0x36e0008514818f 0x251a072c0010f6d 0x456b40e78002 0x3ae0008b9c81d3)))) (q (q (q (w 0x354a077c00117f1 0x438540f98002 0x3f60008be681f7 0x371207fc0011b0d) (w 0x450e41038002 0x43e0008e04820f 0x1cda088c0011df1 0x42aa41138002)) (q (w 0x46e0008b12822b 0x31da08ec0011829 0x466e411f8002 0x48e0008ff28243) (w 0x2972092c0012371 0x483641298002 0x4be0008dba825b 0x4142098c0010855))) (q (q (w 0x41f841338002 0x4de0008930826b 0x382a09cc0010d75 0x42f941418002) (w 0x52600083648287 0x2482000c0011ca5 0x1bea0a5c4891a26 0x34a20a6c63919ce)) (q (w 0x45ff415184a2 0x3bc0e64001836e 0x42a68aef109a 0x6dc83580468003) (w 0x104c46740ef97fe 0x271c012415391a2 0x45c0a9415792e2 0x1ee441f889682a7))))) (q (q (q (q (w 0x5663d887ab0ffe 0x58e176810d2515 0x59e1d189e91795 0x2c7a0a4c1550291) (w 0x27bc168416d822e 0xde01b907082ef 0x53664b814d0df9 0x1b020bec9d70145)) (q (w 0x1624663417f8956 0x448c69e91288303 0x1446a4185992e 0x6260028016830f) (w 0x5a029c54100a5 0x5a0c6c0050002 0x21820c7c00501de 0x6dc5ff81c7025a))) (q (q (w 0x62400288d5025b 0x39e20180e68323 0x64e84c8005000d 0x14940688081196d) (w 0x65670990f11926 0xd6441087b9006d 0x59c3cd879906ae 0x218201bc2851796)) (q (w 0x12ac01d88a301ce 0x43c43868af11206 0x65447b90b90dc6 0x61c46082850326) (w 0x21e201dc2cb2132 0xb9c01d82ed029a 0x1b8c3868609006e 0xa140c9819511ee)))) (q (q (q (w 0x248c84c81871182 0xbb4086821c806f 0x39e00980368077 0x140738001000d) (w 0x1bba000c0372132 0x1fa4401807106c6 0x2c05281750176 0x59c17582e9121e)) (q (w 0x21e2003c28506ba 0x248c003803780f2 0x55c449890300b6 0x159447b90b902da) (w 0xb2c00b8bb5032a 0x43c484c86091c26 0x230414280011252 0x4c000c00511aa))) (q (q (w 0x61c0968192800f 0x60008005000e 0x32003c5410d55 0x12f45e640178002) (w 0x2cc35085a70a8e 0x29600b892880e3 0xbb40848a551205 0x1c36d8879009a)) (q (w 0x214001404da1e2 0x24ec3ff88611a0a 0x1efc0b0816500e2 0x328c49e80930f72) (w 0x5c878835d000a 0x29402688f7022e 0x23040c481872132 0x9fc02540038002))))))) (q (q (q (q (q (q (w 0x1a8425e889308f6 0xe6404a812f00e2 0x24ec6bf8ba680e3 0x27043dc8085200a) (w 0x309c4308ca71356 0xc175864f00e2 0xd7400285210a3e 0x13447b811721e2)) (q (w 0x6240c39099014a 0x24f205dc0011182 0x39e1ae8ca30292 0x26ac63382650201) (w 0xd740388c2710c2 0x2ec174800280e3 0x43c400280710a42 0x29402688f7022e))) (q (q (w 0x23040c481872132 0x19cc6b740038002 0x1402b91511276 0x39a02bc35d0596) (w 0xc770887905da 0x5c08b80570732 0x4264052804d11ee 0x44608189030e)) (q (w 0xe009890f1246 0x13625e8add11d5 0x37401e8af911d5 0x24c5b182e70ee2) (w 0x142a680791126 0x426487880211252 0x1f7c2948018807b 0x1f846bf801d0fa6)))) (q (q (q (w 0x1ee40b080851206 0x3fa449f89ab14aa 0x21e4613886105da 0xd7453190f121de) (w 0x13482540199252 0x24fc1cc81551ece 0x361400c887b0c1e 0xd7401080050612)) (q (w 0x23dc85c803d1252 0xb2c84c90f11086 0xc0c380170312 0x24a00cc0011182) (w 0x42e401e801921e6 0x43c484c884311ee 0x230400082cb000a 0x62400b81870006))) (q (q (w 0x40c880028003 0x37e4173901c8003 0x188410082030da6 0x18cc02e8e131d72) (w 0x42487388f68007 0x5e1428faf1796 0x25ec47b804f1205 0x107c04e82290362)) (q (w 0x1ee42ee85e1074e 0x1e7c3cc87490ffe 0x230400288d5002e 0x147491f804110c2) (w 0x246400686691b4e 0x5e16580010312 0x23dc57881f91205 0xbb443c8541192e))))) (q (q (q (q (w 0x369c28e800d002e 0x243c460923f0cd2 0x400288d51232 0x5dc57140178312) (w 0x6645e886b021a 0x4a1c3cf8fd510e5 0x324447b80190006 0x32fc6af8eab0caa)) (q (w 0x14741f782e7062e 0x1b4c27a8bb7203a 0x368c10183c10402 0x17470986210c3e) (w 0x3400081890c66 0xec43c4003802e 0x14e42a6890311ee 0x48fc056851d0a12))) (q (q (w 0x1446a89191182 0x5e00181890002 0x203c51182bb00dd 0xb2c30280170bde) (w 0x5e00181890002 0x33d457781850d91 0x1400180170c66 0x624000805d0596)) (q (w 0xc0c680130007 0x321469682708007 0x80c0aa805b13a6 0x240c11c80b71596) (w 0x23dc6fc8ac71126 0x1eac45c80251336 0x1ee408290b90f32 0x41658ca32516)))) (q (q (q (w 0xc494835d247e 0x2304142800511aa 0x147400740178312 0xb4c63388f7020a) (w 0x1e64011890302be 0x1ee40b281691276 0xd7491f8ca70432 0x20c02c400f850a)) (q (w 0xb401a87b102ca 0x1a4c3cb8c668033 0x184c49d884b0046 0x86400787b902ca) (w 0x24644308019194e 0x5c173828506ba 0x62400082cb0082 0x24a400288d51182))) (q (q (w 0x4c487923f0006 0x2e8c2c18bbc801f 0x23dc3dc883f0a72 0x5e01281570f56) (w 0x24a40c4814b1206 0xa1400288d50006 0x3c91f84891182 0x48fc02081430002)) (q (w 0x3e00082cb000a 0x663ca80a11529 0x345200ec3990305 0x4e2011cab11482) (w 0x7401140258936 0x181400082cb01b2 0x760c4923f001e 0xcd411c8f131529)))))) (q (q (q (q (q (w 0x240c8a8815902d2 0xc494835d003a 0x62400288d51182 0x323a00ec0010596) (w 0x153410080a31b1e 0x9fc3ca88790862 0x240c0b48017127e 0x7448784890296)) (q (w 0xc494835d247e 0x400288d51182 0x243a007c00f0312 0x104007916d01de) (w 0xb2c002923f0312 0x102c063400f8002 0x3f4409d80a8802f 0xda472c85390bf6))) (q (q (w 0x30200ec63319f6 0x443c2528687089e 0xf0419c888702e2 0x12c02d82030016) (w 0x381c5da861f1926 0x18cc709828502a6 0x23dc08b88d111ba 0x119c5a5402d8ede)) (q (w 0xac46740358ed6 0x234408b802d006a 0xc00288b511ba 0x40c4876f11ee) (w 0x453c6bb402d801e 0x1b1c27b8ea514fa 0x14040aa851d176e 0x1e7c3a487e7174e)))) (q (q (q (w 0x381c101811702be 0x18cc709861f0782 0xce43b788f71182 0x3c0c48e131926) (w 0x321a01ac0010006 0x232445e88850b32 0x290c0c4800f0002 0x107201dc0050006)) (q (w 0xf648b889b022e 0x59c43382e7252d 0xa1401e816302da 0x11fc01a8a430076) (w 0x23dc00180051696 0x3c00081890ede 0x7ec5c34035805a 0xb2c0d58d330642))) (q (q (w 0x62400780030002 0x47a201ec00503ee 0x1ee449d87ab01f6 0xf4521803b0746) (w 0x139480e8adb05ce 0x1a84276854709e2 0x2d2c23f8ab10dba 0x10447b802d006a)) (q (w 0xc16580050ede 0xb600780010312 0x7440058b5914bd 0x269c2a08053062e) (w 0x381c394821710f2 0x6243198e130aca 0xc4948001001e 0xac460800511aa))))) (q (q (q (q (w 0x243c46081811206 0x14016892911aa 0x62400780030002 0x74099402d8026) (w 0xb547518e130672 0xc0078189005a 0x600282cb0002 0xe5490f40039156)) (q (w 0x3cbc75f8892801f 0xf5c019858b0402 0x1bc405c899502d2 0x230400d8215200e) (w 0x12ac8ca8dab0102 0x37b4034806511ee 0x62470980a71926 0x7684c8003042a))) (q (q (w 0x309c43c810b1355 0xc44491892906ba 0x25404b88c10072 0x37b447b8dab0102) (w 0x8544ca801d1c26 0x42640028003171e 0xee4068401d8312 0x36ac001402d8db6)) (q (w 0x328c4944033a132 0x4140d9893b0f72 0xa6c7d089ff05ce 0x230401980811b86) (w 0xc00e800d132a 0x5f200ec0132132 0xce29c8a450f1e 0xd6091811107b9)))) (q (q (q (w 0x399a01dc32b0015 0x22a01ec1b312f2 0xc4437a80ff03de 0x25404b84550072) (w 0x384c6d5902f134a 0x840018b8f000a 0x8684c801d0312 0xa6c02f82e71f41)) (q (w 0x242c432800b04f6 0x26aa01cc995125e 0x216c14d827b0bb2 0x441ae89050016) (w 0x25404b89950072 0x2b344608dab0102 0x62442180210056 0xc5c79099003a))) (q (q (w 0x440c7801c8023 0x324409483be8023 0x3c40a7401d816e 0x46466984c3120e) (w 0xc4464b8ccf165e 0x44c6f180348043 0x19c01ccb8f0057 0x1034022800a8097)) (q (w 0x11fc64780c70402 0x44025850b0a66 0x1784487404b971e 0x119c01e893b0ff2) (w 0x142c0908c9711ee 0x204460851d00ce 0x4400280bd0096 0xc0c480b90876))))))))) (q (q (q (q (q (q (q (q (w 0x47201ec01100fe 0x19c01e84890066 0x322019c1890022 0x224c0ad8599013e) (w 0x290c487892911aa 0x840fb88c101ea 0x15d40558467091a 0x7408983dd0ae2)) (q (w 0x2c08780051a2a 0x29c019864700b6 0xc5c780110312 0xf423f8016807b) (w 0x4405380330c8e 0x5c464280f4802f 0x16c013403d8776 0xc05380330c8e))) (q (q (w 0x56c2cc80b4804f 0x24a446a890f1126 0x7dc01e88c1000a 0x16c0028d150042) (w 0x323c02282008043 0x841de847f0046 0x5c0408095004e 0xcc32380b9171e)) (q (w 0xc0088189014e 0x29c01986470296 0x243a00bc0110312 0xec01a4015802a) (w 0x8e260806c8043 0xa6c0118ab10111 0x370c05383990962 0xe64258800f0042)))) (q (q (q (w 0x5c0c48b8f014e 0x2d2a007c0030022 0x18cc51e826f08aa 0xc00782150312) (w 0x3bc5e240038022 0xe0018189000a 0x164b184830155 0x1424490871f0d89)) (q (w 0x43c2007c4890876 0xc91f40118006 0x400d88aa8007 0xc0c480110c66) (w 0x3406188aa802f 0x62400b80110002 0xe07c80018006 0x41a006c1250001))) (q (q (w 0x362c1a98ac51b02 0x2008c0010e12 0xddc00040178526 0x861c080008037) (w 0x2011c37f0001 0x5ec00040278ac2 0xee0bc80008067 0x201ec3430001)) (q (w 0x5cc000404b8676 0x13e1a48000809b 0x2029c16f0001 0xd440004057869a) (w 0x16e1a7800080b3 0x202ec7030001 0xd2c000405f86a6 0x19e384800080cb))))) (q (q (q (q (w 0x2034c7070001 0x8f4000406d8682 0x1c6121800080df 0x203fc3470001) (w 0xe0c0004083867a 0x22652c8000810b 0x2045ca470001 0x2fdc000409381d2)) (q (w 0x27e6da8000813b 0x2050ca130001 0x373c00040a39c5e 0x2b67378000814b) (w 0x205aca110001 0x3e2400040b79efa 0x2ee7d880008173 0x205ed0ed0001))) (q (q (w 0x35f400040c19386 0x31e2de80008187 0x2064cd910001 0x398400040d19d26) (w 0x3765eb800081b3 0x2073cceb0001 0x197400040e99e9e 0x3d65f2800081e3)) (q (w 0x207cc87d0001 0x23400040fb8fae 0x4065178000811b 0x2083c1a10001) (w 0x362c0004109845a 0x4364d780008217 0x2088c5b90001 0x2c400041139012)))) (q (q (q (w 0x46651280008163 0x208ec94f0001 0x841004001936e 0xa60148e208043) (w 0x48a00acb8f0029 0x26480980318062 0x2c04c826c8243 0x2b2c086409d813a)) (q (w 0xc207dcc6901f6 0x27c0138fb70132 0x53a013c06900ae 0xdf4086823501da) (w 0x31a40908a7d1506 0x4445688a7c8063 0x14bc43c803100af 0x38d444988f70a3a))) (q (q (w 0x23541778db11842 0x24a404686b50b12 0x22408889271206 0x22ac00680032132) (w 0x23dc07d88788063 0x249c30285230a5e 0xd5409080c6813f 0x200c44987c12136)) (q (w 0xbbc481921b03a6 0x55402585e2818f 0x9c04e80c906aa 0x235417780c7013e) (w 0x240c494808d0b12 0x22484c800d124e 0x22ac01880690006 0x6600c80a6804f)))))) (q (q (q (q (q (w 0x3414082807311ed 0x11544018779118a 0x119c13785df0102 0x3c4c09080190436) (w 0x24a42c488ab0112 0x30c44940319206 0x3dc04082c9133e 0x119c558826f0daa)) (q (w 0x64005821b002e 0x44478981210402 0xc2025c9030112 0x44453e804b0dea) (w 0x340019099004e 0x2c47104027921e 0x42640208027036e 0x48fc00a8027a47e))) (q (q (w 0x2e3c04a802a802b 0xc604a80bc8057 0x334047802b1c41 0x4904024826c8057) (w 0x11fc647404b812a 0x11400e8201077a 0x29ca00ec003197a 0x74034c00b021a)) (q (w 0xe4013401d971e 0xc147474039801a 0x32f403782670402 0x36405c820080e7) (w 0x5540ae889300e6 0x20404b83d70016 0x7447b84ab0072 0x2e3c65e890322a2)))) (q (q (q (w 0x5401590990006 0x48fc487800d004e 0x19c51480158126 0x394407e401da47e) (w 0x1742448c7524ce 0x5402e8a28804f 0x21c4238402ba47e 0x12473c403991ee)) (q (w 0x26453e86851c2a 0x4264244806b0236 0xac0378015003a 0x317c81a82a0803b) (w 0x7600e923e8057 0x15a046c10b0401 0x7600e90990006 0x802027c04f014d))) (q (q (w 0x19c51440578036 0x8046d28b68813b 0x1e42f88114813f 0x23c0db80470282) (w 0x940a1404797fe 0x4249374025836e 0x4c420a408f80de 0x1b145698ebd01d6)) (q (w 0x6400e40b98912 0x48fc84c80150912 0x207425f86d88033 0x1aa00ec0670b42) (w 0x540f9802704ce 0x2e3c03881190126 0x645c78a210032 0x9e00a84890236))))) (q (q (q (q (w 0x9c0b581350d0d 0x542448019001a 0x8040228034804f 0x1bc038810d00e6) (w 0xd600c8cbd171e 0x145c07f811915d1 0x33429c8a4514e6 0x29c0258489171e)) (q (w 0x24c00a800f006a 0x152423640358032 0x3c00180a70172 0x3e00c8093002a) (w 0x3c04b810f01c9 0x42642448027006a 0x2162007c019002a 0x3c91f4015942a))) (q (q (w 0xec019800a801f 0x1d402a88d48033 0x2fd447b88ab124e 0x248c0098e13001e) (w 0xeba01ac09d004f 0x7ac4ed8da500ae 0x24a4255849310f2 0xd445589271206)) (q (w 0x2fd447b806f0006 0xd60138e13001e 0x1ad4030866f0d11 0x2354493892905de) (w 0xd54078801d1156 0x2fd4033805b17a2 0x764918e13001e 0x235459e909b1211)))) (q (q (q (w 0x2cf446740459156 0x2cf4485404b913e 0x11402583711166 0x57449e40459126) (w 0x402d889306aa 0xdc449400180ba 0x24a435a8f631fee 0x235417784ab0002)) (q (w 0x22ac49390b91206 0x2fd447b8035003a 0x60138e13001e 0x16c06e801b013d) (w 0xec200ec1b700de 0x6dc03b801d00da 0x6dc07c8b94803b 0x3540598db6806b))) (q (q (w 0x3c2d18113097e 0x19c5e888d51736 0x6dc709800f17ea 0x4038801d008e) (w 0x3bdc3254001804e 0x264055862307ee 0x4086821707aa 0x43c4049800f1c26)) (q (w 0xbbc89388f68003 0x80c493803f2136 0x768788db31e92 0x235400e80c31735) (w 0xd546d988ab0142 0x402f8065023a 0x5fc4554001801e 0x1fc053401d9206))))))) (q (q (q (q (q (q (w 0xd402340278002 0x42c0748200806b 0x240a01bc00f1b66 0x148c85c892921d6) (w 0x1e8416988aa807f 0xa941e080390fd2 0xfc4878b97000a 0xa8404b82b5075e)) (q (w 0x20c033827f0016 0x3d241018bfd0002 0x2fd447b8927006e 0x3c0018db31c26) (w 0x2c941d84005804e 0x80405a8329007e 0x2fd447b8005002e 0xc6d98e13124e))) (q (q (w 0xdc0418067001e 0x18748788001004e 0x9c00080370106 0x22ac2d788d4800b) (w 0x16413683550102 0x1d44534039924e 0x27aa023c8d11222 0x5446a807904f6)) (q (w 0x1d2441087b9008a 0xb4c3cf879b0f32 0x23dc01f8047022e 0x248c4558e1317ea) (w 0x1a400b82010062 0x19c6d98f490406 0x2fd447b803900ba 0x9fc00790cf124e)))) (q (q (q (w 0x384c00280270002 0x17407a808c8003 0x600090f0802b 0x400280350025) (w 0x1792000c09321e2 0x1f436188bf0996 0x46b423f8ab1082a 0x1c4037800f0082)) (q (w 0x1602d804900ce 0x6a2013c49b00a9 0x7c424f91110866 0x249c55488788063) (w 0x17d408188f71156 0x9bc101861b0062 0x43400280272022 0xafc02486851d0e))) (q (q (w 0x40dc02d862b0c6a 0x28453e83ad1672 0xc8eb80b10402 0x1c40378001001e) (w 0x99c09b40059c26 0x4da013c3d11bda 0x3ce2018c26f0c36 0x29f4342803104ce)) (q (w 0xd6033804900de 0x1e9410080bb014e 0x3c0008e1300de 0x8045da810d002e) (w 0x1bc000800f0f4a 0x2ae408f40399c26 0x384c038800f021a 0x24a48d78cf8807f))))) (q (q (q (q (w 0x426c3dd88411206 0x1fd4494404191aa 0x1eec420890f1206 0x1f2022c8d52136) (w 0xc9473282c9092a 0x3cc04880631b0a 0x249c02288aa808f 0x1f044a68640808b)) (q (w 0x14b42ef88030ffa 0x243c481858912aa 0x1ad41b7868508ce 0x804153866d0c12) (w 0x3c037800323ae 0x235402282ef1252 0x1b40248323008e 0x1bc8eb820100e2))) (q (q (w 0x29c0338ab9021a 0x3c0008e130006 0x1164558927000a 0x2354023ca490081) (w 0x29c03380450097 0x22ac49380050006 0x1ffc0a8890e808b 0x235417782c3106e)) (q (w 0x2c3403e86c280ab 0x36140288685091e 0x14402a88aa80a3 0x11c455405191ee) (w 0x18ac493805111aa 0x1b419180451766 0x80405380670092 0x4007800323ae)))) (q (q (q (w 0x14709807100de 0x209c34a40058072 0x1ad44558117118a 0x249c10b827f1252) (w 0xfc0868ab911ee 0x384c8eb8201002e 0x1fc037800f0002 0x1601c8003000a)) (q (w 0x6dc05880250025 0x1600080050027 0xd5406180411155 0x3c6d980a1124e) (w 0x22c2c7818a8073 0x19c46e8887119e 0x1940338038807f 0x3c6d9801500be))) (q (q (w 0xc1c1df4039800a 0x404427c8a6f1562 0x13cc8b881470b82 0x1a7c193814503d6) (w 0x19c07080d30402 0x28481b826d075a 0x5405880370056 0x1400780011b66)) (q (w 0x2fc22885ba8057 0x42c1368d810402 0x36cc033801100b2 0x12246e880868023) (w 0x3c55c91b30112 0x26c2598cc2806f 0x24069826d01b6 0xa846c08201015a)))))) (q (q (q (q (q (w 0x2d0a004c00f1b66 0x8dc04080a5020a 0x235445582ef04da 0x7fc00b800b124e) (w 0x9fc6d980150012 0x29c01b8ab90106 0x3c002802b0022 0x260008e130072)) (q (w 0x23544558047124d 0x446d980150012 0x400280390056 0xbbc00f4009801e) (w 0x227c08b803e8023 0xbbc0628b42802b 0x249c46a88ab022e 0x9fc015800911ee))) (q (q (w 0x400980050072 0x28b43d740018126 0x1dc44948903000b 0x224c4558009974e) (w 0x2015c0030027 0x37c03d4037809e 0x433c005403981ae 0xcc5fe800a807f)) (q (w 0x384c000800f0076 0x14c026803e8067 0x3c5fa88f70056 0x384c01b800102aa) (w 0x62015d0f10066 0x28a019c00f219e 0x36cc07a805d0042 0x144414021801e)))) (q (q (q (w 0x7c3b888b3114a 0xeb417380058362 0x148598014803f 0xf400f88f7124e) (w 0x20469a88f7014e 0x9b460d80c10406 0x3c867815504d6 0x401b80210066)) (q (w 0x5679980b0800b 0x9ac01c861b0096 0x3c60d805304da 0x21c476a8dc6803f) (w 0x79c0f682e70c36 0x2c405083ad002a 0x9b4493826b1b66 0x5400888d4802b))) (q (q (w 0x4044455801f11ee 0x306c1018081124e 0x4007826b04da 0x14709802b006e) (w 0x10a002c003001a 0x224c0df890f00ee 0x3c86781b70182 0x460008005006e)) (q (w 0x433c00880c11729 0x1401b8001001e 0x14c60d4011a1e2 0x440588025222e) (w 0xdc0008005036e 0x304474640018126 0x4740534005842a 0x160078001000a))))) (q (q (q (q (w 0x7cc71c803501cd 0x40401790930016 0x18848178201016e 0x1bc0388e1316fe) (w 0x40028003042a 0x410a826b001e 0xeb2000c093001e 0x41c86c4005862a)) (q (w 0x4f43bc80af1206 0x38c3f4812b027e 0x22ac24883bf1826 0x1bf436a82c70a3a) (w 0x2e47b80170df2 0xafc09581cf19ad 0x48c1e0800b1c96 0x1400b80710062))) (q (q (w 0x1bc75c820100da 0x324c0538067004e 0x16709800f0002 0x99c31483c10039) (w 0x9c47b80050102 0x3c70980a700ce 0x22002c10d21e2 0x22ac481889302ba)) (q (w 0x2ed4878400991ee 0x243a005ce13001e 0x23c46a81cb025a 0x40058005036e) (w 0x14940934005809e 0x36045b7400b9282 0x8040428065015a 0xb4a008c3d11352)))) (q (q (q (w 0x20445590b912fe 0x9fc135826d0406 0x23dc6d980c300ca 0x1400780010022) (w 0x240c86a88928023 0x387c48640158bba 0x20405a8015122e 0x1c7318a6d0a3a)) (q (w 0xc42186ab005a 0x24709800f0002 0xc0028db30402 0x1a40068011001e) (w 0x20400a890c8023 0x210c016800714da 0x2400780010006 0xaf416286fb0a3a))) (q (q (w 0x1941aa80230036 0xc0348011002e 0x43c400680050002 0x2a004c0c1000f) (w 0x4c47b400b9a6a 0x384c00c80090016 0x1c0aa800f0006 0x32c1384007a1e2)) (q (w 0x2541364009842e 0x10242a68a848017 0x3bc0678b69063a 0x4001800b0052) (w 0x2400390f1036e 0x16049800f000a 0x2a405680d71835 0x9b43918bd51862)))))))) (q (w 0x3441008b4b2192 0xc0498e13136a 0x29f2003c00f014e 0x14319800703fe) (w 0xe00780010006 0x854137807304d5 0x780010006 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h53 h55 h59 h61 h79 h87 h88 h95 h117 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3976 u53 53) u79 79) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1850,Z2488⟩,⟨⟨Z300,Z3939,Z300,Z300⟩,Z1239,Z2041,(R (R (R Z2907 u88 88) u119 119) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4127,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1421,(R (R Z2195 u47 47) u59 59),(R u127 Z3153 127)⟩,⟨(R Z667 u79 79),Z1533,Z2328,Z3493⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3835,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z972 18),(R u34 Z1917 34),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z372,Z4038,Z372,Z372⟩,(R Z1285 u81 81),Z2060,Z2947⟩,⟨⟨Z548,Z4157,Z548,Z548⟩,Z1441,Z2228,Z3221⟩,⟨Z718,(R (R Z1628 u31 31) u64 64),Z2358,Z3579⟩⟩,⟨⟨⟨Z187,Z3874,Z187,Z187⟩,Z1057,Z1965,Z2691⟩,⟨⟨(R u1 Z414 1),(R (R Z4060 u53 53) u117 117),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1329 82),Z2100,(R Z2990 u50 50)⟩,⟨Z606,Z1482,Z2259,Z3325⟩,⟨(R u15 Z782 15),Z1746,Z2378,Z3619⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z3913 u53 53) u117 117),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1119 82),(R Z2008 u119 119),(R (R Z2802 u114 114) u117 117)⟩,⟨⟨(R u65 Z452 65),Z4104,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1390 u95 95) u123 123),(R u34 Z2135 34),(R Z3017 u114 114)⟩,⟨(R u15 Z630 15),Z1507,(R (R Z2297 u47 47) u61 61),Z3439⟩,⟨Z817,Z1799,(R (R Z2460 u47 47) u64 64),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3784,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z940 u17 17) u23 23),(R (R Z1875 u33 33) u53 53),Z2594⟩,⟨⟨(R u15 Z315 15),Z3949,(R u15 Z315 15),(R u15 Z315 15)⟩,(R Z1259 u17 17),Z2045,(R (R Z2911 u88 88) u128 128)⟩,⟨⟨(R u15 Z518 15),Z4131,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1426,Z2201,(R u127 Z3166 127)⟩,⟨Z678,Z1538,Z2332,Z3505⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3848,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z985 18),(R u98 Z1932 98),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z384,Z4044,Z384,Z384⟩,(R u18 Z1290 18),Z2070,(R Z2959 u123 123)⟩,⟨⟨(R Z560 u79 79),(R (R Z4161 u53 53) u117 117),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1445,Z2232,(R Z3225 u128 128)⟩,⟨Z722,Z1644,Z2363,Z3587⟩⟩,⟨⟨⟨Z194,Z3879,Z194,Z194⟩,(R u18 Z1077 18),(R u55 Z1974 55),(R Z2697 u114 114)⟩,⟨⟨(R u1 Z423 1),Z4064,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1337,Z2109,Z2995⟩,⟨Z612,Z1493,Z2266,Z3337⟩,⟨(R u15 Z786 15),(R Z1769 u33 33),(R u127 Z2414 127),Z3635⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3923,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R (R u87 Z1176 87) u88 88) u95 95),Z2013,(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨(R Z483 u2 2),Z4110,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1395,(R u98 Z2151 98),(R (R Z3093 u59 59) u64 64)⟩,⟨(R u15 Z634 15),Z1512,Z2303,Z3454⟩,⟨Z821,(R u34 Z1812 34),Z2465,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,Z952,(R (R Z1899 u97 97) u117 117),(R u55 Z2606 55)⟩,⟨⟨(R u87 Z332 87),Z3955,(R u87 Z332 87),(R u87 Z332 87)⟩,Z1265,Z2052,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u15 Z525 15),Z4137,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1430,Z2211,(R (R Z3198 u61 61) u64 64)⟩,⟨Z694,Z1542,Z2341,Z3553⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3859,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1010 82),(R u98 Z1943 98),(R Z2670 u50 50)⟩,⟨⟨Z401,Z4048,Z401,Z401⟩,(R u18 Z1303 18),Z2083,(R Z2964 u123 123)⟩,⟨⟨Z565,Z4165,Z565,Z565⟩,(R (R Z1469 u31 31) u61 61),Z2250,(R u127 Z3255 127)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R (R (R Z1656 u88 88) u95 95) u128 128),Z2368,Z3595⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3901,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1087 18),Z1988,Z2768⟩,⟨⟨(R u65 Z437 65),Z4070,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1366 u31 31) u59 59),(R Z2115 u97 97),Z3003⟩,⟨Z616,(R Z1497 u95 95),Z2270,Z3355⟩,⟨Z792,Z1789,(R u127 Z2425 127),Z3642⟩⟩,⟨⟨⟨Z249,Z3929,Z249,Z249⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2021,(R u55 Z2862 55)⟩,⟨⟨Z489,Z4114,Z489,Z489⟩,Z1404,(R u98 Z2158 98),Z3112⟩,⟨Z651,Z1516,Z2310,Z3462⟩,⟨(R Z825 u79 79),(R u98 Z1828 98),Z2472,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3818,(R u1 Z101 1),(R u1 Z101 1)⟩,Z963,(R u34 Z1906 34),Z2624⟩,⟨⟨(R u87 Z345 87),Z3959,(R u87 Z345 87),(R u87 Z345 87)⟩,Z1274,Z2056,Z2943⟩,⟨⟨Z541,(R (R Z4153 u53 53) u117 117),Z541,Z541⟩,Z1437,(R Z2221 u123 123),Z3208⟩,⟨Z704,Z1548,Z2345,Z3572⟩⟩,⟨⟨⟨Z176,Z3864,Z176,Z176⟩,Z1023,(R u98 Z1950 98),Z2681⟩,⟨⟨(R Z405 u88 88),Z4054,(R Z405 u88 88),(R Z405 u88 88)⟩,(R u82 Z1322 82),Z2093,Z2969⟩,⟨Z591,Z1478,Z2255,Z3319⟩,⟨(R u15 Z778 15),(R u98 Z1735 98),Z2374,Z3614⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3907,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1095 18),Z1997,Z2795⟩,⟨⟨(R u65 Z446 65),Z4076,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1375,(R u34 Z2122 34),(R Z3012 u114 114)⟩,⟨(R u15 Z620 15),Z1502,Z2276,Z3417⟩,⟨Z797,(R Z1794 u97 97),(R (R Z2456 u47 47) u64 64),Z3684⟩⟩,⟨⟨⟨Z287,(R (R Z3935 u53 53) u117 117),Z287,Z287⟩,Z1200,Z2031,(R u55 Z2869 55)⟩,⟨⟨Z497,Z4120,Z497,Z497⟩,Z1412,Z2166,(R (R Z3119 u123 123) u128 128)⟩,⟨Z663,Z1528,Z2324,Z3467⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1838 98),(R Z2484 u128 128),Z3758⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3764,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z917,Z1852,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53)⟩,⟨⟨(R u15 Z302 15),Z3944,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1242,Z2042,(R (R Z2908 u88 88) u119 119)⟩,⟨⟨(R Z510 u66 66),(R (R Z4128 u53 53) u117 117),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1423,(R (R Z2196 u47 47) u59 59),(R u127 Z3154 127)⟩,⟨(R Z668 u79 79),Z1534,Z2329,Z3495⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3837,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z981 18),(R u34 Z1918 34),(R Z2643 u119 119)⟩,⟨⟨Z375,Z4039,Z375,Z375⟩,(R Z1286 u81 81),Z2063,Z2956⟩,⟨⟨Z554,(R (R Z4158 u53 53) u117 117),Z554,Z554⟩,Z1442,Z2229,Z3222⟩,⟨Z719,(R (R Z1629 u31 31) u64 64),Z2359,Z3581⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3875,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u87 Z1063 87),(R u55 Z1968 55),Z2692⟩,⟨⟨(R u1 Z415 1),Z4061,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1331 82),Z2102,(R Z2991 u50 50)⟩,⟨Z607,Z1483,Z2261,Z3327⟩,⟨(R u15 Z783 15),Z1751,Z2379,Z3620⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3916,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1120 82),(R Z2009 u119 119),(R (R Z2804 u114 114) u117 117)⟩,⟨⟨Z455,Z4105,Z455,Z455⟩,(R (R Z1392 u95 95) u123 123),(R u34 Z2137 34),Z3071⟩,⟨(R u15 Z631 15),Z1508,(R (R Z2299 u47 47) u61 61),Z3445⟩,⟨Z818,(R u34 Z1800 34),(R Z2461 u64 64),Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3794,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u87 Z948 87),Z1880,(R u55 Z2595 55)⟩,⟨⟨(R Z323 u23 23),Z3950,(R Z323 u23 23),(R Z323 u23 23)⟩,(R Z1260 u17 17),Z2046,Z2912⟩,⟨⟨(R u15 Z519 15),Z4132,(R u15 Z519 15),(R u15 Z519 15)⟩,Z1427,Z2203,(R Z3175 u117 117)⟩,⟨Z681,Z1539,Z2333,Z3517⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z998 82),(R u98 Z1936 98),Z2647⟩,⟨⟨Z388,(R (R Z4045 u53 53) u117 117),Z388,Z388⟩,(R u18 Z1297 18),Z2076,(R Z2960 u123 123)⟩,⟨⟨(R Z561 u79 79),Z4162,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1446,Z2233,(R Z3226 u128 128)⟩,⟨Z723,(R (R Z1653 u88 88) u95 95),Z2364,Z3589⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3881,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1081 18),(R u55 Z1977 55),(R Z2699 u114 114)⟩,⟨⟨(R u1 Z424 1),Z4067,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1341,(R Z2111 u97 97),Z2997⟩,⟨Z613,(R Z1494 u95 95),Z2267,Z3339⟩,⟨(R u15 Z787 15),Z1777,(R u127 Z2416 127),Z3637⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3924,(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R (R (R u87 Z1177 87) u88 88) u95 95) u119 119),Z2016,(R u55 (R (R Z2829 u23 23) u53 53) 55)⟩,⟨⟨(R Z484 u2 2),Z4111,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1399,(R u98 Z2152 98),(R (R Z3094 u59 59) u64 64)⟩,⟨Z638,Z1513,Z2306,Z3456⟩,⟨Z822,(R u34 Z1815 34),Z2466,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u87 Z960 87),(R (R Z1901 u97 97) u117 117),(R u55 Z2607 55)⟩,⟨⟨Z333,(R (R Z3956 u53 53) u117 117),Z333,Z333⟩,Z1267,Z2053,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u15 Z529 15),Z4138,(R u15 Z529 15),(R u15 Z529 15)⟩,Z1432,(R Z2217 u123 123),(R (R Z3199 u61 61) u64 64)⟩,⟨Z695,Z1545,Z2342,Z3559⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3860,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u82 Z1011 82),(R u98 Z1944 98),Z2678⟩,⟨⟨(R Z402 u88 88),Z4049,(R Z402 u88 88),(R Z402 u88 88)⟩,(R u18 Z1305 18),(R Z2088 u33 33),Z2965⟩,⟨⟨Z581,Z4166,Z581,Z581⟩,(R (R Z1470 u31 31) u61 61),Z2252,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),(R (R (R Z1657 u88 88) u95 95) u128 128),Z2369,Z3596⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3902,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1088 18),Z1989,(R (R Z2776 u50 50) u53 53)⟩,⟨⟨(R u65 Z440 65),Z4073,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1367 u31 31) u59 59),(R Z2116 u97 97),Z3004⟩,⟨Z617,(R Z1499 u95 95),Z2271,Z3385⟩,⟨Z793,Z1790,(R Z2430 u79 79),Z3651⟩⟩,⟨⟨⟨Z261,Z3930,Z261,Z261⟩,Z1196,Z2025,(R u55 Z2863 55)⟩,⟨⟨Z491,Z4115,Z491,Z491⟩,Z1406,(R u98 Z2160 98),Z3113⟩,⟨Z652,Z1520,Z2315,Z3463⟩,⟨(R Z826 u79 79),(R u98 Z1829 98),Z2476,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z967 u81 81),(R u34 Z1910 34),Z2630⟩,⟨⟨(R Z348 u79 79),Z3960,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1277,Z2057,Z2944⟩,⟨⟨Z542,Z4154,Z542,Z542⟩,Z1438,(R Z2222 u123 123),Z3211⟩,⟨Z713,Z1551,Z2354,Z3574⟩⟩,⟨⟨⟨Z184,Z3866,Z184,Z184⟩,(R (R (R Z1046 u17 17) u23 23) u53 53),Z1958,Z2682⟩,⟨⟨Z406,Z4055,Z406,Z406⟩,(R u82 Z1323 82),Z2094,Z2977⟩,⟨Z597,Z1479,Z2256,Z3320⟩,⟨(R u15 Z779 15),(R u98 Z1736 98),Z2375,Z3615⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3908,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1107 82),Z2002,Z2799⟩,⟨⟨(R u65 Z447 65),Z4077,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1381,(R u34 Z2125 34),(R Z3013 u114 114)⟩,⟨(R u15 Z621 15),Z1503,Z2281,Z3420⟩,⟨Z814,(R Z1795 u97 97),(R Z2457 u47 47),Z3691⟩⟩,⟨⟨⟨Z288,Z3936,Z288,Z288⟩,Z1202,Z2034,Z2872⟩,⟨⟨Z498,Z4122,Z498,Z498⟩,Z1413,Z2170,(R (R Z3120 u123 123) u128 128)⟩,⟨Z664,Z1529,Z2325,Z3488⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),(R Z2485 u128 128),Z3759⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3765,(R u65 Z24 65),(R u65 Z24 65)⟩,Z926,Z1854,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117)⟩,⟨⟨(R u15 Z305 15),Z3945,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1248,Z2043,(R (R (R Z2909 u88 88) u119 119) u128 128)⟩,⟨⟨Z512,Z4129,Z512,Z512⟩,Z1424,Z2197,(R u127 Z3162 127)⟩,⟨(R Z670 u79 79),Z1535,Z2330,Z3496⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3840,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z982 18),(R u34 Z1923 34),(R Z2644 u123 123)⟩,⟨⟨Z377,Z4040,Z377,Z377⟩,(R Z1287 u81 81),Z2064,Z2957⟩,⟨⟨Z558,(R (R Z4159 u53 53) u117 117),Z558,Z558⟩,Z1443,Z2230,Z3223⟩,⟨Z720,(R (R Z1630 u31 31) u64 64),Z2361,Z3582⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3876,(R Z190 u66 66),(R Z190 u66 66)⟩,(R (R Z1074 u81 81) u117 117),(R u55 Z1970 55),Z2693⟩,⟨⟨(R u1 Z417 1),Z4062,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1332 82),Z2103,Z2992⟩,⟨Z608,Z1490,Z2262,Z3328⟩,⟨(R u15 Z784 15),Z1763,Z2380,Z3632⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3917,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1121 82),(R Z2010 u119 119),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨Z459,Z4108,Z459,Z459⟩,(R (R Z1393 u95 95) u123 123),(R u98 Z2145 98),Z3087⟩,⟨(R u15 Z632 15),Z1509,(R (R Z2300 u47 47) u61 61),Z3451⟩,⟨Z819,(R u34 Z1810 34),Z2462,Z3719⟩⟩⟩,⟨⟨⟨⟨Z88,Z3799,Z88,Z88⟩,(R u87 Z949 87),Z1882,(R u55 Z2600 55)⟩,⟨⟨(R u87 Z329 87),Z3951,(R u87 Z329 87),(R u87 Z329 87)⟩,Z1262,Z2047,Z2922⟩,⟨⟨Z522,Z4135,Z522,Z522⟩,Z1428,Z2205,Z3177⟩,⟨Z692,Z1540,Z2337,Z3525⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z999 82),(R u98 Z1937 98),Z2655⟩,⟨⟨Z397,Z4046,Z397,Z397⟩,(R u18 Z1299 18),Z2077,(R Z2961 u123 123)⟩,⟨⟨(R Z563 u79 79),Z4163,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1447,Z2240,(R Z3227 u128 128)⟩,⟨(R (R u15 Z746 15) u47 47),(R (R (R Z1654 u88 88) u95 95) u128 128),Z2365,Z3591⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3895,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u18 Z1082 18),(R Z1980 u47 47),Z2753⟩,⟨⟨(R u1 Z426 1),Z4068,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1363 u31 31) u59 59),(R Z2112 u97 97),Z2998⟩,⟨Z614,(R Z1495 u95 95),Z2268,Z3341⟩,⟨Z789,Z1778,(R u127 Z2420 127),Z3639⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3925,(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R (R (R u87 Z1179 87) u88 88) u95 95) u119 119),Z2019,Z2859⟩,⟨⟨Z486,Z4112,Z486,Z486⟩,Z1400,(R u98 Z2154 98),(R (R Z3096 u59 59) u64 64)⟩,⟨Z643,Z1514,Z2307,Z3458⟩,⟨Z823,(R u98 Z1826 98),Z2468,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3816,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u87 Z961 87),(R (R Z1903 u97 97) u117 117),(R Z2618 u59 59)⟩,⟨⟨(R u87 Z336 87),Z3957,(R u87 Z336 87),(R u87 Z336 87)⟩,Z1268,Z2054,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u15 Z530 15),Z4139,(R u15 Z530 15),(R u15 Z530 15)⟩,Z1433,(R Z2219 u123 123),(R (R Z3200 u61 61) u64 64)⟩,⟨Z697,Z1546,Z2343,Z3560⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3861,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u82 Z1012 82),(R u98 Z1948 98),Z2679⟩,⟨⟨(R Z403 u88 88),Z4050,(R Z403 u88 88),(R Z403 u88 88)⟩,(R u82 Z1316 82),(R Z2089 u33 33),Z2966⟩,⟨⟨Z588,Z4167,Z588,Z588⟩,(R (R Z1471 u31 31) u61 61),Z2253,Z3317⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1719 34),Z2370,Z3602⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3903,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1089 18),Z1991,Z2793⟩,⟨⟨(R u65 Z441 65),(R (R Z4074 u53 53) u117 117),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1369,Z2117,Z3007⟩,⟨Z618,Z1500,Z2273,Z3399⟩,⟨Z794,Z1791,Z2435,Z3661⟩⟩,⟨⟨⟨Z262,Z3931,Z262,Z262⟩,Z1197,Z2026,(R u55 Z2865 55)⟩,⟨⟨Z492,Z4118,Z492,Z492⟩,Z1407,(R u98 Z2161 98),Z3117⟩,⟨Z653,Z1525,Z2322,Z3464⟩,⟨(R Z827 u79 79),(R u98 Z1836 98),Z2479,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3830,(R u1 Z103 1),(R u1 Z103 1)⟩,Z970,(R u34 Z1911 34),Z2636⟩,⟨⟨Z363,Z4034,Z363,Z363⟩,Z1280,Z2058,Z2945⟩,⟨⟨Z546,Z4155,Z546,Z546⟩,Z1439,Z2223,Z3212⟩,⟨Z716,Z1606,Z2356,Z3575⟩⟩,⟨⟨⟨Z185,Z3868,Z185,Z185⟩,(R u87 Z1051 87),(R u55 Z1961 55),Z2683⟩,⟨⟨(R u1 Z408 1),Z4056,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1325 82),Z2096,Z2978⟩,⟨Z598,Z1480,Z2257,Z3321⟩,⟨(R u15 Z780 15),(R u98 Z1739 98),Z2376,Z3616⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3909,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1108 82),(R Z2005 u119 119),(R (R Z2800 u114 114) u117 117)⟩,⟨⟨(R u65 Z449 65),Z4078,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1388 u95 95),(R u34 Z2131 34),(R Z3015 u114 114)⟩,⟨(R u15 Z622 15),Z1504,Z2283,Z3432⟩,⟨Z815,(R Z1796 u97 97),(R (R Z2458 u47 47) u64 64),Z3703⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3937,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1205 u23 23),Z2039,Z2897⟩,⟨⟨Z501,Z4123,Z501,Z501⟩,Z1414,(R (R Z2191 u47 47) u59 59),(R (R Z3122 u123 123) u128 128)⟩,⟨(R Z665 u79 79),Z1530,Z2326,Z3489⟩,⟨(R u82 Z907 82),(R u98 Z1840 98),(R Z2486 u128 128),Z3760⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R u65 Z25 65),(R u65 Z25 65)⟩,Z937,Z1867,(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117)⟩,⟨⟨(R u15 Z309 15),Z3946,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1251,Z2044,(R (R (R Z2910 u88 88) u119 119) u128 128)⟩,⟨⟨(R u15 Z513 15),Z4130,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1425,Z2200,(R u127 Z3163 127)⟩,⟨Z671,Z1536,Z2331,Z3498⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3841,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z983 18),(R u34 Z1924 34),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z383,Z4041,Z383,Z383⟩,Z1288,Z2065,Z2958⟩,⟨⟨(R Z559 u79 79),(R (R Z4160 u53 53) u117 117),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1444,Z2231,(R Z3224 u128 128)⟩,⟨Z721,(R (R Z1631 u31 31) u64 64),Z2362,Z3586⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3878,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1076,Z1971,(R Z2696 u114 114)⟩,⟨⟨(R u1 Z421 1),Z4063,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1334 82),Z2106,Z2994⟩,⟨Z610,Z1491,Z2265,Z3333⟩,⟨(R u15 Z785 15),Z1764,(R u127 Z2411 127),Z3633⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3918,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u87 Z1167 87),Z2011,(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨Z472,(R (R Z4109 u53 53) u117 117),Z472,Z472⟩,Z1394,(R u98 Z2148 98),(R (R Z3092 u59 59) u64 64)⟩,⟨(R u15 Z633 15),Z1510,(R (R Z2302 u47 47) u61 61),Z3452⟩,⟨Z820,(R u34 Z1811 34),Z2463,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3800,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u87 Z950 87),Z1893,Z2604⟩,⟨⟨Z330,Z3952,Z330,Z330⟩,Z1264,Z2051,Z2932⟩,⟨⟨(R u15 Z524 15),(R (R Z4136 u53 53) u117 117),(R u15 Z524 15),(R u15 Z524 15)⟩,Z1429,Z2209,Z3196⟩,⟨Z693,Z1541,Z2339,Z3546⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3858,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1000 82),(R u98 Z1942 98),Z2656⟩,⟨⟨(R Z400 u88 88),Z4047,(R Z400 u88 88),(R Z400 u88 88)⟩,(R u18 Z1302 18),Z2080,(R Z2962 u123 123)⟩,⟨⟨(R Z564 u79 79),Z4164,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1453,Z2242,(R Z3229 u128 128)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R Z1655 u95 95) u128 128),Z2367,Z3593⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3896,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1083 18),Z1985,Z2767⟩,⟨⟨(R u65 Z434 65),Z4069,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1364 u31 31) u59 59),(R Z2114 u97 97),Z3001⟩,⟨Z615,(R Z1496 u95 95),Z2269,Z3352⟩,⟨Z791,Z1780,(R u127 Z2422 127),Z3641⟩⟩,⟨⟨⟨Z244,Z3928,Z244,Z244⟩,(R (R (R (R u87 Z1180 87) u88 88) u95 95) u119 119),Z2020,(R u55 Z2860 55)⟩,⟨⟨Z488,Z4113,Z488,Z488⟩,Z1401,(R u98 Z2157 98),Z3111⟩,⟨Z650,Z1515,Z2309,Z3460⟩,⟨(R Z824 u79 79),(R u98 Z1827 98),Z2470,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3817,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u87 Z962 87),Z1905,Z2623⟩,⟨⟨(R u87 Z342 87),Z3958,(R u87 Z342 87),(R u87 Z342 87)⟩,Z1273,Z2055,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u15 Z531 15),Z4140,(R u15 Z531 15),(R u15 Z531 15)⟩,Z1436,(R Z2220 u123 123),(R (R Z3201 u61 61) u64 64)⟩,⟨Z701,Z1547,Z2344,Z3561⟩⟩,⟨⟨⟨Z172,Z3863,Z172,Z172⟩,(R Z1021 u88 88),(R u98 Z1949 98),Z2680⟩,⟨⟨(R Z404 u88 88),Z4053,(R Z404 u88 88),(R Z404 u88 88)⟩,(R u82 Z1319 82),Z2091,Z2968⟩,⟨Z590,(R (R Z1473 u31 31) u61 61),Z2254,Z3318⟩,⟨Z777,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2371,Z3613⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3906,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1094 18),Z1993,Z2794⟩,⟨⟨(R u65 Z443 65),Z4075,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1370,(R u34 Z2119 34),Z3010⟩,⟨(R u15 Z619 15),Z1501,Z2275,Z3412⟩,⟨Z796,Z1792,Z2446,Z3670⟩⟩,⟨⟨⟨Z275,Z3934,Z275,Z275⟩,Z1199,Z2029,(R u55 Z2866 55)⟩,⟨⟨Z495,(R (R Z4119 u53 53) u117 117),Z495,Z495⟩,Z1411,(R u98 Z2163 98),(R (R Z3118 u123 123) u128 128)⟩,⟨Z654,Z1527,Z2323,Z3465⟩,⟨(R Z828 u79 79),(R u98 Z1837 98),(R Z2482 u128 128),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3833,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z971 18),(R u34 Z1916 34),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z369,Z4035,Z369,Z369⟩,(R Z1282 u81 81),Z2059,Z2946⟩,⟨⟨Z547,Z4156,Z547,Z547⟩,Z1440,Z2224,Z3220⟩,⟨Z717,Z1617,Z2357,Z3578⟩⟩,⟨⟨⟨Z186,Z3873,Z186,Z186⟩,(R u87 Z1052 87),(R u55 Z1964 55),Z2690⟩,⟨⟨(R u1 Z411 1),Z4059,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1328 82),Z2097,(R Z2989 u50 50)⟩,⟨Z600,Z1481,Z2258,Z3324⟩,⟨(R u15 Z781 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2377,Z3618⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3912,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1109 82),(R Z2007 u119 119),(R (R Z2801 u114 114) u117 117)⟩,⟨⟨(R u65 Z450 65),Z4103,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1389 u95 95) u123 123),(R u34 Z2132 34),(R Z3016 u114 114)⟩,⟨Z628,Z1506,Z2285,Z3437⟩,⟨Z816,(R Z1798 u97 97),(R (R Z2459 u47 47) u64 64),Z3706⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3938,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1235,Z2040,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z504,Z4124,Z504,Z504⟩,Z1420,(R (R Z2193 u47 47) u59 59),(R u127 Z3151 127)⟩,⟨(R Z666 u79 79),Z1532,Z2327,Z3491⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),(R Z2487 u128 128),Z3762⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
