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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 117658213859356) (lf 155655) (lf 155655)) (lf 15637749897) (lf 44535523106831) (lf 132507057627309)) (node (node (lf 5301723143) (lf 126458870415456) (lf 5301723143) (lf 5301723143)) (lf 1089973376486105234) (lf 1089990970954113170) (lf 1693419988130136120)) (node (lf 118209782145159) (lf 9150449853405299277976) (lf 136903761928345) (lf 3408159)) (node (lf 157232310435854) (lf 47834058006599) (lf 14967038159) (lf 3408225))) (node (node (node (lf 10134560903) (lf 1490998) (lf 10134560903) (lf 10134560903)) (lf 11611234445) (lf 53331750412365) (lf 16175145169)) (node (node (lf 1812111379) (lf 138554572243056) (lf 1812111379) (lf 1812111379)) (lf 9002857885867424759956) (lf 14832803989) (lf 16846315707)) (node (lf 101715631349897) (lf 1126002723126591642) (lf 121510733439131) (lf 3359031)) (node (lf 53330676293661) (lf 5436416071) (lf 123709622460577) (lf 3309941))) (node (node (node (lf 1006739467) (lf 113262583201856) (lf 1006739467) (lf 1006739467)) (lf 1581225) (lf 123709085573265) (lf 1126034063570518226)) (node (lf 14161436819) (lf 35737953558581) (lf 999917878962176198) (lf 1139548161054703804)) (node (lf 6107127819) (lf 139101174472891) (lf 53332555816989) (lf 3375425)) (node (lf 1008911880453062800) (lf 8560262142083443769480) (lf 128108608643271) (lf 3383707))) (node (node (node (lf 13624500363) (lf 136353267253326) (lf 13624500363) (lf 13624500363)) (lf 63225878454323) (lf 63227757748243) (lf 139104664576213)) (node (lf 1237015) (lf 136902151184567) (lf 103972048106303450790821912) (lf 3547567)) (node (lf 51129237069845) (lf 1581121) (lf 123709890928797) (lf 3244369)) (node (lf 15503646887) (lf 7315529805) (lf 136904835915977) (lf 102264782405656)))) (node (node (node (node (lf 1204363) (lf 1277980) (lf 1204363) (lf 1204363)) (lf 11611234443) (lf 5302181903) (lf 131957301805228)) (node (node (lf 13892722831) (lf 136354475212896) (lf 13892722831) (lf 13892722831)) (lf 3825639445) (lf 7852433491) (lf 136905641107641)) (node (lf 963870386017198214) (lf 1414163272302936090) (lf 9150593986187708924056) (lf 3522847)) (node (lf 2214830097) (lf 118211393167559) (lf 1585320401323098192) (lf 3539297))) (node (node (node (lf 13355835527) (lf 138550679928886) (lf 13355835527) (lf 13355835527)) (lf 1941677) (lf 62128917192781) (lf 1666395641519816786)) (node (lf 3422773267) (lf 1396146674501730326) (lf 1540279456911474758) (lf 68727329235005)) (node (lf 7969822190145161576596) (lf 35738222026781) (lf 122610245066907) (lf 3522871)) (node (lf 88521223381137) (lf 5436416009) (lf 1013431976446263456) (lf 3408249))) (node (node (node (lf 5033287691) (lf 126456722931776) (lf 5033287691) (lf 5033287691)) (lf 1974465) (lf 132506252353737) (lf 1126033512673722546)) (node (lf 10182981059645553156114) (lf 66524816023607) (lf 999917328870719638) (lf 2056415)) (node (lf 120407060603027) (lf 139100906021037) (lf 68725987057693) (lf 3522881)) (node (lf 1482921) (lf 1486230763086635018) (lf 127558852821190) (lf 102264245534736))) (node (node (node (lf 42333143965709) (lf 126458199326806) (lf 42333143965709) (lf 42333143965709)) (lf 11289920815357093109778) (lf 133605092925651) (lf 139104933028021)) (node (lf 47832447000599) (lf 106115288703129) (lf 123709622509769) (lf 3277077)) (node (lf 85837127663781805736230924) (lf 175926222979104) (lf 139103053717661) (lf 3424599)) (node (lf 1384489) (lf 14832738507) (lf 136905372803241) (lf 119856968712216)))) (node (node (node (node (lf 2617319431) (lf 138548935098396) (lf 2617319431) (lf 2617319431)) (lf 1417261) (lf 113813078204559) (lf 843855)) (node (node (lf 88520417992841) (lf 136354877866086) (lf 88520417992841) (lf 88520417992841)) (lf 12148170901) (lf 14564368595) (lf 136905573990584)) (node (lf 84628054252200188107210772) (lf 138001394393267) (lf 51133398212635) (lf 3326245)) (node (lf 4362346521) (lf 127008023109831) (lf 123710025212121) (lf 3309933))) (node (node (node (lf 9740205152083120300038) (lf 119859250413626) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1400999) (lf 101553901283135817486237712) (lf 138005152948451)) (node (lf 10403094675) (lf 101717107859607) (lf 122610110882003) (lf 1711436585126035516)) (node (lf 1269787) (lf 33539064438813) (lf 8191345281055680184474) (lf 3309881)) (node (lf 123705863938193) (lf 15638012103) (lf 1884387) (lf 3539321))) (node (node (node (lf 10403029131) (lf 136352327729216) (lf 10403029131) (lf 10403029131)) (lf 16174653585) (lf 8265082710607389065360) (lf 66528306159669)) (node (lf 99516339626131) (lf 66524816023577) (lf 66526963769431) (lf 3195139)) (node (lf 120409073868947) (lf 106115557073053) (lf 139103322218715) (lf 3227973)) (node (lf 56628540153895) (lf 119860593524939) (lf 127008761233574) (lf 123154966773776))) (node (node (node (lf 112710479126669) (lf 138552827412566) (lf 112710479126669) (lf 112710479126669)) (lf 102816485367955) (lf 133605361377491) (lf 1135043461982863540)) (node (lf 5838659591) (lf 136902151184553) (lf 119311441666201) (lf 3490073)) (node (lf 6936696433977169445004) (lf 106115490054304) (lf 9298167940976811344028) (lf 3359067)) (node (lf 1384615) (lf 15906513101) (lf 1117024664621220008) (lf 131951596797976)))) (node (node (node (node (lf 4764852231) (lf 117659958689846) (lf 4764852231) (lf 4764852231)) (lf 7315365933) (lf 999913480378728590) (lf 7584161873)) (node (node (lf 14027071633) (lf 2031736) (lf 14027071633) (lf 14027071633)) (lf 16443187381) (lf 14832836821) (lf 16980599027)) (node (lf 101715631349911) (lf 846779546229620890) (lf 1558295504352788506) (lf 3326251)) (node (lf 6510092321) (lf 963883583378350214) (lf 123710025179297) (lf 3391859))) (node (node (node (lf 110512261243017) (lf 131953878499386) (lf 110512261243017) (lf 110512261243017)) (lf 11409866894) (lf 123709085573321) (lf 138005018599635)) (node (lf 12013723795) (lf 101167352135830) (lf 122610110881943) (lf 139104664527037)) (node (lf 6107144219) (lf 68723570745373) (lf 1810525) (lf 3440955)) (node (lf 123708011454617) (lf 14027399305) (lf 7047274567) (lf 3391869))) (node (node (node (lf 11476787339) (lf 126457662455886) (lf 11476787339) (lf 11476787339)) (lf 16174817425) (lf 50033618231379) (lf 13724936103172250435636)) (node (lf 117110136316053) (lf 101717107974297) (lf 66526426882073) (lf 3326211)) (node (lf 981886983818403986) (lf 139100905906333) (lf 139103053766861) (lf 3342663)) (node (lf 15503532199) (lf 5436448843) (lf 13282160193960348811304) (lf 136349106503696))) (node (node (node (lf 1140973579) (lf 131956025983066) (lf 1140973579) (lf 1140973579)) (lf 133602945163411) (lf 1089990970954121427) (lf 2039929)) (node (lf 100615582834823) (lf 9150449853405433594024) (lf 136903762026649) (lf 3440925)) (node (lf 8117414155484147122316) (lf 1745097) (lf 15101321431) (lf 3539291)) (node (lf 1515689) (lf 15906480269) (lf 68726792233005) (lf 100066027552796))))) (node (node (node (node (node (lf 141838208024582) (lf 119857237147676) (lf 141838208024582) (lf 141838208024582)) (lf 1400875) (lf 5436465167) (lf 139104127393965)) (node (node (lf 9961593089371192508422) (lf 1835104) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1482805) (lf 1744981) (lf 1693419987324829752)) (node (lf 819738705199775878) (lf 1531963) (lf 9150593986187843240136) (lf 3440927)) (node (lf 157231907782670) (lf 56630687948871) (lf 1008928926708973774) (lf 3440993))) (node (node (node (lf 11208302727) (lf 131953610063926) (lf 11208302727) (lf 11208302727)) (lf 15906218155) (lf 53331750412361) (lf 132506990739664)) (node (node (lf 3422724115) (lf 136355683172466) (lf 3422724115) (lf 3422724115)) (lf 1499191) (lf 16443416725) (lf 16846119099)) (node (lf 119309428072601) (lf 1548349) (lf 138003542139083) (lf 3408183)) (node (lf 53328528744465) (lf 4899528713) (lf 1013431976714764496) (lf 3342709))) (node (node (node (lf 2885787659) (lf 117660629778496) (lf 2885787659) (lf 2885787659)) (lf 1384593) (lf 132505178595473) (lf 1126034063570518194)) (node (lf 7748434236364146507923) (lf 66524279136309) (lf 999917878962176150) (lf 1139548161054572732)) (node (lf 6107389979) (lf 103916399665309) (lf 68725718605853) (lf 3408193)) (node (lf 1008911880453030032) (lf 1663051) (lf 128108608643239) (lf 83572547584016))) (node (node (node (lf 7453250302387237781643) (lf 138552290541646) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 63225878470707) (lf 63228026183699) (lf 139104664576181)) (node (lf 1677910035) (lf 101717107875993) (lf 123709622509781) (lf 3211529)) (node (lf 85837127537679366701088780) (lf 175926223011896) (lf 139103322218701) (lf 3342675)) (node (lf 15503515783) (lf 5436448781) (lf 136904835915945) (lf 105563317338136)))) (node (node (node (node (lf 9799024774) (lf 131951865233436) (lf 9799024774) (lf 9799024774)) (lf 102815948431499) (lf 12322785372643846045710) (lf 138554371571884)) (node (node (lf 13892706443) (lf 138553498501216) (lf 13892706443) (lf 13892706443)) (lf 7852204085) (lf 7852466261) (lf 136904835801273)) (node (lf 963870385950048390) (lf 1414162721943142426) (lf 1794139) (lf 3178789)) (node (lf 4362346525) (lf 127007486189767) (lf 1585320401323098144) (lf 3162467))) (node (node (node (lf 11208417415) (lf 105565599039546) (lf 11208417415) (lf 11208417415)) (lf 12684992653) (lf 53331750395921) (lf 1666395641519816754)) (node (lf 5570256915) (lf 1396146124410372118) (lf 1540279456911474710) (lf 1711436585663037532)) (node (lf 7969822186296669536392) (lf 68723839311931) (lf 138003407855819) (lf 3178809)) (node (lf 106113677893785) (lf 7047028745) (lf 1013430876934635680) (lf 3424633))) (node (node (node (lf 5033385995) (lf 1572928) (lf 5033385995) (lf 5033385995)) (lf 1974417) (lf 123709085524113) (lf 2007157)) (node (lf 86321931657363) (lf 66524279136297) (lf 1777753) (lf 2048222)) (node (lf 102814874558603) (lf 139100906021021) (lf 105181121517887267174711324) (lf 3547567)) (node (lf 1482925) (lf 120410416455883) (lf 127558852821158) (lf 105562780467216))) (node (node (node (lf 86321394720907) (lf 1753174) (lf 86321394720907) (lf 86321394720907)) (lf 102816619602099) (lf 118211795902611) (lf 136905641074869)) (node (lf 3691175955) (lf 136902151184565) (lf 136904298930391) (lf 3326229)) (node (lf 121506840682651) (lf 12953559225) (lf 139103053652125) (lf 3490135)) (node (lf 3825541159) (lf 15906480331) (lf 136904835670185) (lf 123155503644696)))) (node (node (node (node (lf 4764803079) (lf 102266795671606) (lf 4764803079) (lf 4764803079)) (lf 4094009387) (lf 122609439662223) (lf 1974385)) (node (node (lf 10805715087) (lf 138553901154406) (lf 10805715087) (lf 10805715087)) (lf 16443154611) (lf 14832804051) (lf 1121530463204868280)) (node (lf 84628054252200188107210760) (lf 138001394393259) (lf 1558296054712647754) (lf 3211559)) (node (lf 6509830169) (lf 118211393151111) (lf 123710025212113) (lf 3342701))) (node (node (node (lf 110511187370119) (lf 123157785346106) (lf 110511187370119) (lf 110511187370119)) (lf 1400975) (lf 123709085573325) (lf 138005152948435)) (node (lf 12013707411) (lf 100617327796375) (lf 119311441748167) (lf 139105067245789)) (node (lf 1946378259) (lf 68723570860077) (lf 9224371956933029675162) (lf 3326265)) (node (lf 123708011454621) (lf 13490512009) (lf 1982691) (lf 3187075))) (node (node (node (lf 11476770955) (lf 138551351017536) (lf 11476770955) (lf 11476770955)) (lf 12953395345) (lf 8855378520966094717072) (lf 68727329415253)) (node (lf 117108525670547) (lf 66524279021593) (lf 53332287348761) (lf 3227907)) (node (lf 120409073868939) (lf 139101174472877) (lf 123709890977949) (lf 3260741)) (node (lf 56628540137479) (lf 113263389532298) (lf 1908841) (lf 126453501706256))) (node (node (node (lf 918828891648401546) (lf 123159932829786) (lf 918828891648401546) (lf 918828891648401546)) (lf 133603213615283) (lf 120410953375891) (lf 1117027414004367540)) (node (lf 5838921751) (lf 136902151184537) (lf 136903762043033) (lf 3522841)) (node (lf 8117288054694580748428) (lf 630857) (lf 9298167940976811278492) (lf 3391835)) (node (lf 12416524455) (lf 14027432077) (lf 1941613) (lf 133051108442136)))) (node (node (node (node (lf 4764917767) (lf 119858981978166) (lf 4764917767) (lf 4764917767)) (lf 7315234829) (lf 999913480378695822) (lf 132507057856721)) (node (node (lf 7674566190327676371080) (lf 2064508) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685058197) (lf 16443449557) (lf 16980599003)) (node (lf 119307817394327) (lf 1126003273486450858) (lf 122610379350227) (lf 3162419)) (node (lf 35736342732825) (lf 1035941177416278150) (lf 123710025113761) (lf 3424627))) (node (node (node (lf 756688309946753158) (lf 133053390143546) (lf 756688309946753158) (lf 756688309946753158)) (lf 1581229) (lf 132505178595529) (lf 138005018599603)) (node (lf 14161207443) (lf 101167352037526) (lf 119311441649815) (lf 139104664395965)) (node (lf 50031738724379) (lf 106115557187765) (lf 53332555817045) (lf 3506491)) (node (lf 123708011454609) (lf 15638143177) (lf 7047274535) (lf 3416479))) (node (node (node (lf 13624270987) (lf 1687630) (lf 13624270987) (lf 13624270987)) (lf 1080969475229286544) (lf 63227757764691) (lf 139104933028083)) (node (lf 117110136348821) (lf 136901614297269) (lf 66526963769429) (lf 3350935)) (node (lf 981886983818403978) (lf 7084401006900703232156) (lf 121510733389981) (lf 3162443)) (node (lf 100616656707719) (lf 6241755211) (lf 136905372803303) (lf 138548129792016))) (node (node (node (lf 1140973575) (lf 133055537627226) (lf 1140973575) (lf 1140973575)) (lf 133603213598867) (lf 981902380739747986) (lf 66528305946681)) (node (lf 118207768879239) (lf 9150449853405433594008) (lf 136904298930377) (lf 3490077)) (node (lf 8117414157133615890572) (lf 1745101) (lf 15101321423) (lf 3244381)) (node (lf 1384585) (lf 1695823) (lf 1639371844329504812) (lf 102265050841116))))) (node (node (node (node (node (lf 1138823) (lf 123155772080156) (lf 1138823) (lf 1138823)) (lf 163830185680906) (lf 5302214727) (lf 138554573168844)) (node (node (lf 113809185431691) (lf 131956428636256) (lf 113809185431691) (lf 113809185431691)) (lf 7852171315) (lf 5973385299) (lf 136905641238745)) (node (lf 963853893275631750) (lf 1414163272303001642) (lf 8265118743802991411352) (lf 3473695)) (node (lf 1318945) (lf 47834057990151) (lf 1843297) (lf 3490145))) (node (node (node (lf 10134610055) (lf 133053121708086) (lf 10134610055) (lf 10134610055)) (lf 1548461) (lf 62128917192783) (lf 1990771)) (node (node (lf 1812127763) (lf 138554706460786) (lf 1812127763) (lf 1812127763)) (lf 1396146674501828646) (lf 9003002018649834406036) (lf 1135045111048782010)) (node (lf 6789122479188201341064) (lf 35738222026805) (lf 121510733373595) (lf 3424567)) (node (lf 53330676293657) (lf 5973352521) (lf 1013431976714764448) (lf 3252619))) (node (node (node (lf 1812062219) (lf 119859653066816) (lf 1812062219) (lf 1812062219)) (lf 1974441) (lf 132506252353741) (lf 1126034063570387122)) (node (lf 1220629) (lf 35737953558569) (lf 972895731106496662) (lf 1139548160517701820)) (node (lf 85232590957988797898440714) (lf 139100906021045) (lf 68725987057749) (lf 3440961)) (node (lf 160532187676712) (lf 50033081294923) (lf 128108608413863) (lf 85771570872336))) (node (node (node (lf 15944059559947) (lf 119861129461846) (lf 15944059559947) (lf 15944059559947)) (lf 63225610002451) (lf 12470512453668838203410) (lf 134706483601589)) (node (lf 3691192343) (lf 136901614297257) (lf 136903762043093) (lf 3244303)) (node (lf 85837127663781805736280084) (lf 1441187618913452064) (lf 123709890863261) (lf 3359063)) (node (lf 127005875298439) (lf 7315496973) (lf 128108608430249) (lf 113259898847256)))) (node (node (node (node (lf 1105927) (lf 133051376877596) (lf 1105927) (lf 1105927)) (lf 12550758539) (lf 114912858300615) (lf 925799)) (node (node (lf 13892706439) (lf 1884262) (lf 13892706439) (lf 13892706439)) (lf 12416622771) (lf 6241820693) (lf 136905574121688)) (node (lf 1253401) (lf 103916399648939) (lf 51133398278219) (lf 3195173)) (node (lf 6509830173) (lf 113812943986823) (lf 1585320401323032608) (lf 3309929))) (node (node (node (lf 13355901063) (lf 113262180548666) (lf 13355901063) (lf 13355901063)) (lf 15906349229) (lf 53331750363153) (lf 1666395641519685682)) (node (lf 5570453523) (lf 101717107957927) (lf 1540279456911376406) (lf 1711436585663037500)) (node (lf 7969822190145161576584) (lf 33539064504349) (lf 138003407790235) (lf 3211577)) (node (lf 123705863938201) (lf 14027399367) (lf 1859683) (lf 3449251))) (node (node (node (lf 5033517067) (lf 131954281152576) (lf 5033517067) (lf 5033517067)) (lf 12953428113) (lf 132506252353681) (lf 68727597867123)) (node (lf 99516071190675) (lf 66524279136281) (lf 53332287348821) (lf 3162371)) (node (lf 120407060603019) (lf 106115557138589) (lf 123709890978005) (lf 3178821)) (node (lf 12081004712) (lf 113813212455051) (lf 1044962122311188646) (lf 113259361976336))) (node (node (node (lf 112709673787531) (lf 131955757547606) (lf 112709673787531) (lf 112709673787531)) (lf 100617462112403) (lf 133605361361107) (lf 139104664330421)) (node (lf 5838659603) (lf 136901614280857) (lf 123709622509721) (lf 3375385)) (node (lf 121508719763613) (lf 12953559201) (lf 9298167940976811344076) (lf 3539287)) (node (lf 7046766631) (lf 13758980237) (lf 1080992019110232232) (lf 126454038577176)))) (node (node (node (node (lf 1543626759) (lf 105565330604086) (lf 1543626759) (lf 1543626759)) (lf 3020251149) (lf 999913480378728646) (lf 7584194665)) (node (node (lf 14026940557) (lf 1966192) (lf 14026940557) (lf 14026940557)) (lf 12685090997) (lf 16443416787) (lf 136904768684216)) (node (lf 84628054252200188107194376) (lf 138001260109995) (lf 1558296054712647706) (lf 3309863)) (node (lf 4362346513) (lf 127007486173319) (lf 123710025212065) (lf 3482023))) (node (node (node (lf 92919001391241) (lf 126456320278586) (lf 92919001391241) (lf 92919001391241)) (lf 1368207) (lf 132505178595533) (lf 138005152948403)) (node (lf 14161191059) (lf 828762948696850582) (lf 119311441748119) (lf 139105067180253)) (node (lf 1946378251) (lf 68723570860061) (lf 9224371956933029609626) (lf 3359035)) (node (lf 106113677861009) (lf 14564335817) (lf 1892455) (lf 3219847))) (node (node (node (lf 13624254603) (lf 119860592590926) (lf 13624254603) (lf 13624254603)) (lf 16174817449) (lf 8855446076609772716176) (lf 13724918087124272185396)) (node (lf 99516339658901) (lf 94300641436780481642561560) (lf 66526426882121) (lf 3285391)) (node (lf 837755303000948874) (lf 139101174472861) (lf 139103053766869) (lf 3293509)) (node (lf 1324114368224616454) (lf 119860459298954) (lf 66527500755017) (lf 1179664))) (node (node (node (lf 918828892453732493) (lf 126458467762266) (lf 918828892453732493) (lf 918828892453732493)) (lf 102816619585683) (lf 133605092909203) (lf 1135041812513849524)) (node (lf 100615582834835) (lf 136901614182553) (lf 136904298930389) (lf 3244315)) (node (lf 8117414157133615939732) (lf 178126521466952) (lf 9298154428528259072156) (lf 3440987)) (node (lf 11342766217) (lf 15906611405) (lf 68727060930637) (lf 136349643374616)))) (node (node (node (node (lf 4765048839) (lf 123157516910646) (lf 4765048839) (lf 4765048839)) (lf 1417387) (lf 999912930287337614) (lf 16175177961)) (node (node (lf 1204243) (lf 133057014022256) (lf 1204243) (lf 1204243)) (lf 16443220149) (lf 14564368533) (lf 16980598971)) (node (lf 119307817394325) (lf 1126003273486450842) (lf 122610379350171) (lf 3309875)) (node (lf 35736342732817) (lf 1035945575462789254) (lf 123709890961617) (lf 3506547))) (node (node (node (lf 900812294115631238) (lf 136351925076026) (lf 900812294115631238) (lf 900812294115631238)) (lf 1417361) (lf 114912858284177) (lf 138005018468531)) (node (lf 12013756563) (lf 100617260679318) (lf 118211661586583) (lf 139104127525053)) (node (lf 3959644179) (lf 106115557187757) (lf 53332555817037) (lf 3522875)) (node (lf 864779649611399312) (lf 14564270217) (lf 6913024071) (lf 3506557))) (node (node (node (lf 11476885643) (lf 131955220676686) (lf 11476885643) (lf 11476885643)) (lf 1466419) (lf 63228026216531) (lf 136905641320661)) (node (lf 954862087250813074) (lf 106115288719529) (lf 66526963769417) (lf 3449251)) (node (lf 981886983751221386) (lf 9298023808194401697964) (lf 139103053766813) (lf 3342667)) (node (lf 127005875314855) (lf 7315497035) (lf 132506789404873) (lf 85772107743256))) (node (node (node (lf 5301739535) (lf 136354072559706) (lf 5301739535) (lf 5301739535)) (lf 837769598330101906) (lf 1089988771796639890) (lf 1693419988130267224)) (node (lf 118209782161559) (lf 9150418326558640242840) (lf 123709622395033) (lf 3522845)) (node (lf 157232310468630) (lf 14228750536) (lf 14967070935) (lf 3318163)) (node (lf 1908905) (lf 5436465227) (lf 139104396091597) (lf 105563585773596))))) (node (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (lf 12550774955) (lf 5302214671) (lf 138554573168812)) (node (node (lf 113809185431687) (lf 133055940280416) (lf 113809185431687) (lf 113809185431687)) (lf 4094107701) (lf 6241820755) (lf 136905641238713)) (node (lf 963870386017198226) (lf 1414163272303001626) (lf 9150562459341049888920) (lf 3490079)) (node (lf 2214830105) (lf 12027736546106405347334) (lf 53332555800657) (lf 3514795))) (node (node (node (lf 11208351879) (lf 136351656640566) (lf 11208351879) (lf 11208351879)) (lf 1417357) (lf 53331750412305) (lf 64329148424243)) (node (node (lf 5570224147) (lf 138555109113976) (lf 5570224147) (lf 5570224147)) (lf 1396146674501828630) (lf 1761367) (lf 2072701)) (node (lf 7969714099905612644488) (lf 35738222026797) (lf 138003542139035) (lf 3506487)) (node (lf 53330676293649) (lf 7047094345) (lf 1013431976714698912) (lf 3375481))) (node (node (node (lf 2885804043) (lf 123158187999296) (lf 2885804043) (lf 2885804043)) (lf 1581201) (lf 123709085556881) (lf 1099011914909499570)) (node (lf 10182981059645284720658) (lf 35737953558553) (lf 999917878962077846) (lf 1139544861982818492)) (node (lf 102814874558611) (lf 103916399599773) (lf 68725987057741) (lf 3506497)) (node (lf 1417385) (lf 50033081278475) (lf 127008828350631) (lf 100065222246416))) (node (node (node (lf 24740957921293) (lf 123159664394326) (lf 24740957921293) (lf 24740957921293)) (lf 11289920813158069854226) (lf 120410953392339) (lf 139104933028053)) (node (lf 5838675991) (lf 136901614297241) (lf 119311441764505) (lf 3178773)) (node (lf 85837127663781805736280076) (lf 175926223011872) (lf 139103322218653) (lf 3408215)) (node (lf 1035927981128999046) (lf 14027432139) (lf 136905372803273) (lf 117657945423896)))) (node (node (node (node (lf 1006706695) (lf 136349911810076) (lf 1006706695) (lf 1006706695)) (lf 102266125508746) (lf 114912858267791) (lf 925775)) (node (node (lf 927820697673220230) (lf 131956831289446) (lf 927820697673220230) (lf 927820697673220230)) (lf 12685058227) (lf 7852433429) (lf 136905574121656)) (node (lf 48929945346069) (lf 103916399648923) (lf 51133398278171) (lf 3309861)) (node (lf 2214797329) (lf 127008023060679) (lf 1585320401054597152) (lf 3178861))) (node (node (node (lf 13356032135) (lf 117660227125306) (lf 13356032135) (lf 13356032135)) (lf 15906218125) (lf 62128917192721) (lf 1666395090623021106)) (node (lf 10134659219) (lf 101717107957911) (lf 1540278906820018198) (lf 1711436585662906428)) (node (lf 7969822190145161560200) (lf 68723570860085) (lf 9224371956933029675210) (lf 3277113)) (node (lf 106113677893777) (lf 14564270279) (lf 23757373539) (lf 3506553))) (node (node (node (lf 9597722763) (lf 133053792796736) (lf 9597722763) (lf 9597722763)) (lf 16174817453) (lf 8855446076609906966728) (lf 66528306159701)) (node (lf 117108257235091) (lf 66524816023593) (lf 53332287348809) (lf 3187075)) (node (lf 120409073885339) (lf 139101174472885) (lf 123709890977997) (lf 3195205)) (node (lf 1368103) (lf 120410416439435) (lf 127558852591782) (lf 119856431841296))) (node (node (node (lf 95118293082253) (lf 136353804124246) (lf 95118293082253) (lf 95118293082253)) (lf 133602945179827) (lf 120410819158163) (lf 1135043461982863572)) (node (lf 3691175943) (lf 106115288604825) (lf 136903762043081) (lf 3424537)) (node (lf 121508719730837) (lf 12953526433) (lf 8265136760400524181660) (lf 3211609)) (node (lf 7046897705) (lf 14832771277) (lf 1117020816129196200) (lf 1245208)))) (node (node (node (node (lf 2617368583) (lf 113261912113206) (lf 2617368583) (lf 2617368583)) (lf 7315234859) (lf 936862535504150670) (lf 7584194641)) (node (node (lf 14026940553) (lf 1982578) (lf 14026940553) (lf 14026940553)) (lf 12416622741) (lf 14295916693) (lf 1121530463204868280)) (node (lf 119307280507029) (lf 138001260044443) (lf 1558296054712582170) (lf 3162411)) (node (lf 6509830161) (lf 127008023044231) (lf 123710025179345) (lf 3359091))) (node (node (node (lf 110511187435657) (lf 1523770) (lf 110511187435657) (lf 110511187435657)) (lf 11476983951) (lf 114912858316945) (lf 134706483716275)) (node (lf 10403111059) (lf 101167352135846) (lf 122610110881991) (lf 139105067180221)) (node (lf 3959660571) (lf 68723839311901) (lf 9224371956382669815962) (lf 3391803)) (node (lf 123705863905425) (lf 15638077641) (lf 7047274595) (lf 3375485))) (node (node (node (lf 10403045515) (lf 123159127523406) (lf 10403045515) (lf 10403045515)) (lf 16174620817) (lf 1728595) (lf 13724936101522781667380)) (node (lf 117108525703317) (lf 106115288719541) (lf 48934106505241) (lf 3293443)) (node (lf 981870491076804746) (lf 139100905971869) (lf 121510733455517) (lf 3342661)) (node (lf 12282306727) (lf 1679437) (lf 66527500754985) (lf 131951059927056))) (node (node (node (lf 1171471) (lf 1785946) (lf 1171471) (lf 1171471)) (lf 133603213631667) (lf 133605361344659) (lf 1135043461982617780)) (node (lf 118207768879251) (lf 7084382990303170461848) (lf 123709622493337) (lf 3391773)) (node (lf 8117414157133615939724) (lf 1679561) (lf 15101321435) (lf 3490139)) (node (lf 15637749927) (lf 14832738445) (lf 68727060930605) (lf 138548666662936)))) (node (node (node (node (lf 9597689991) (lf 126456051843126) (lf 9597689991) (lf 9597689991)) (lf 12684992683) (lf 1712209) (lf 16175177937)) (node (node (lf 1543675923) (lf 136355548954736) (lf 1543675923) (lf 1543675923)) (lf 16443154581) (lf 16443482325) (lf 16846315739)) (node (lf 119309428007061) (lf 1126003273486385306) (lf 121510733439179) (lf 3326259)) (node (lf 53328528777233) (lf 1646665) (lf 123709890896033) (lf 3539315))) (node (node (node (lf 1138699) (lf 138550948364346) (lf 1138699) (lf 1138699)) (lf 1974445) (lf 132506252353743) (lf 133605898215603)) (node (lf 14161240211) (lf 1515577) (lf 122609976533143) (lf 1139548161054703836)) (node (lf 3959644171) (lf 106115557187741) (lf 68725987057755) (lf 3350935)) (node (lf 1008894837687255184) (lf 15638012041) (lf 6913024039) (lf 3539325))) (node (node (node (lf 13624369291) (lf 133054732320846) (lf 13624369291) (lf 13624369291)) (lf 63225610018867) (lf 50033618214931) (lf 136905641320629)) (node (lf 954862087519248530) (lf 106115288719513) (lf 66526963769369) (lf 3514795)) (node (lf 1286173) (lf 9298010295745849426076) (lf 139103322218709) (lf 3457359)) (node (lf 12282290311) (lf 6241787981) (lf 132506789404841) (lf 100065759117336))) (node (node (node (lf 5301723147) (lf 138553095848026) (lf 5301723147) (lf 5301723147)) (lf 1089971177462849682) (lf 1089990970819895442) (lf 1693419988130267192)) (node (lf 118209782145171) (lf 9150449853405433495704) (lf 136904298930329) (lf 3359007)) (node (lf 157232310468622) (lf 1630279) (lf 14967070927) (lf 3375457)) (node (lf 15637881001) (lf 5436465223) (lf 139104396091565) (lf 113260167282716))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2166306860f10b1 0x1062454c3b506f9 0x1bfa455c41d075a 0x22b63a086ff8f82) (w 0x1f043a048af82fa 0x22ce0a1817c9163 0x22d643e883d0332 0x22de04484370831)) (q (w 0xda43a4c6e10e91 0xda436f87469173 0x4c418e48bb8e0e 0x22fe3d687aa917b) (w 0xda433f88c18e8a 0x13c6278837c9187 0x1eac462c7ad0f05 0x231e340858f0f57))) (q (q (w 0x1dfa464c1990b1d 0x23360c088cb8dfe 0x1cd2467c7c10f4d 0x10bc3e947358f82) (w 0x233c39048d1911e 0x234e15f82b8919f 0x17c246ac3b70be1 0x9420d48d783ee)) (q (w 0x236e02d800a91b3 0x106c46ec3e71151 0x23861bb83d491bf 0x10f621b843d06f9) (w 0x1c22471c3cd06f9 0x77c15d47098dc2 0x3cc45948e581f2 0x106a474c19911cf)))) (q (q (q (w 0xca440148eb86fe 0x38415c48ed86ca 0x10bc0d1858e91df 0x23c60a1817e8347) (w 0x237c20e48f38332 0x6640ca87d091bf 0x23de13d800a91eb 0x1c6a47cc4410835)) (q (w 0xb24152471b8f66 0xec42e285ee91f7 0x23fe195836291fb 0x131a480c2990ced) (w 0x22f2481c3ad076a 0x3940c048bd8646 0xa3413e49058326 0x242639a8740920f))) (q (q (w 0x6641958365060a 0x243624888dc9217 0x14d429985a50b4e 0x7842e5490f8aee) (w 0x1b3c38b82049223 0xd9c45681808e2f 0x1b543a983749227 0x1d4e17481cc8dab)) (q (w 0x9d448ac20d0015 0x1e0248bc31d063e 0xc7248cc7b90f76 0x1e1248dc34b0d3a) (w 0x24763a387858f0e 0x1e543af491f8b1a 0x1e5622485a88ebf 0x163236ec6dd0e49))))) (q (q (q (q (w 0x1eec3a147259196 0x248e1b389218f72 0x24960a3814b0015 0x1dfc493c7c10ee1) (w 0x1cde3dd87369253 0x249c3db492b8e02 0x24be48f8366925b 0x1c5e0e287170e15)) (q (w 0xd7e1b8822506bd 0x1c441ba86db0ead 0x24ce21c837c9263 0x16942d485630abe) (w 0x24de1c88414926b 0x2a499c54f1265 0x10cc2d3493988e6 0x13f427b837d0ac6))) (q (q (w 0xdf249dc57b126a 0x1b1249ec5630abe 0x25061a9893f8452 0x14d24a1c2ef0ea5) (w 0x251634d85590796 0xf22278c4e709e1 0xdd43a686cf0eb6 0x251e23884c08eb7)) (q (w 0x5660ad800902b1 0x13dc0adc43306f9 0x25262d285a709fa 0xaa2390c7c10e41) (w 0x2304340494b919e 0x253e3908740929b 0x97418349518552 0x255636f872692a7)))) (q (q (q (w 0x1c0c4abc7ad0ed1 0x1d924adc4ad12b3 0x25763d387658f82 0xaaa4afc6dd0e05) (w 0xaf24b0c70712aa 0x15641be496383c2 0x2064268882692cb 0x1d943bf4967903a)) (q (w 0x1ee63dd87b892d3 0x1a4236fc6df0e0d 0xb24444470789e6 0x1c324b5c81d108e) (w 0x1c360e2872d0f6a 0x732396c2e70571 0x1d341ba496d8476 0x71436d871092df))) (q (q (w 0x1c4602b82388db7 0xc6c05e82ad0016 0x1a42156c207063e 0x9044b649718cb6) (w 0xcf410e831a92e7 0x25de19d81cc92eb 0xc6a386c70d05a9 0x9fa4bcc31d00ba)) (q (w 0x25ee18f83190d42 0x130a4bec91d06cd 0xfa41e9497f88e6 0xc1c39b87229303) (w 0xf3c00549838556 0x261e13a800a930b 0x1b2a4c4c69b0d95 0x1eec3b9498b8af6)))))) (q (q (q (q (q (w 0x14544c7c767131b 0x264e22e85149323 0x1a324cac2491141 0x75c0e649978cb6) (w 0x23f60fb88fc9333 0xa6c250816f01bd 0x266e14782b682df 0x5ba4cec95b0301)) (q (w 0x564031416f815e 0x25ca4cfc3e90a9e 0x173a4cdc1e11336 0x78411c49a183c2) (w 0x10641ce80611347 0x20424d2c08b0836 0x20ea4d3c32b0652 0x8e24d4c80d0652))) (q (q (w 0x117442749ab841a 0x26b635186a1108a 0x26be40483371135 0xc7a4d8c8bb0301) (w 0x1b24388c20d0e22 0x26d614880de9367 0x26de402813910e5 0x139c4dcc46b0985)) (q (w 0x26f630688949377 0x26fe41a8137100d 0x270619d826b0635 0x10741da83e708a9) (w 0x150c43949c38836 0x11524e2c8051116 0x106a4e3c37906f6 0x72417d49c9872a)))) (q (q (q (w 0x2f413f42fb85fe 0x1e6a17fc31b063e 0x272e39c879b8f5a 0x1e5a4e6c3e707a9) (w 0x260429b47978f82 0x24841b247c18a66 0x273e233837c9303 0x27463cc87bb0e45)) (q (w 0x274e14682950639 0xc1a3d4c7b90f51 0x7324eac3651212 0x8e410389d783f2) (w 0x276e3d986cc93b3 0x27760e280030e16 0x1a02327c64f0d01 0x1eec3cc49df89be))) (q (q (w 0x27864e882a68f33 0x212a4f1c49d01bd 0x279e44c89e58592 0x1b3636786cd0005) (w 0x106a367c3ad0739 0x193431649e9805a 0xaa4467868293d7 0x1074367841893db)) (q (w 0x8e410e820e8d9f 0xb1c16487f493df 0x27ce484830893e3 0x2a4fac43b06f9) (w 0x1b8439e49f7816e 0x1cf616689de8dc3 0x1a0a4efc2c906d1 0x80c11c49f98f56))))) (q (q (q (q (w 0x1b0a4fec1cf13f7 0x25924ffc64b0646 0x126c33945558aaa 0x28061c9800a92cb) (w 0x280e362829d0d7d 0x1b1435f829d0ce5 0x281e1318306940b 0x9fa504c49508f9)) (q (w 0x187c3044a0b8526 0x28362ee86228c3f 0x218a507c49f0d89 0x15344994a118c9a) (w 0x168a499c5a50b52 0xd043614a13887e 0x285e12e82b8942b 0xe6a50cc2cd10a1))) (q (q (w 0x286e26484c3075e 0xdf250ec3910839 0x252c33f4a1f8a9e 0x288624c837c9297) (w 0x288e1f789030986 0x96a512c3890829 0x24342634a278396 0x188c0fe85ee921b)) (q (w 0x138c274837c9453 0x28b6112835a9457 0xdf2517c3930991 0x71c1804a3189f6) (w 0x28d6249837c9467 0x1a3434a82990ce9 0x28e62a68a1e946f 0x182251dc4d90d01)))) (q (q (q (w 0x1afc3618a3d845a 0x1a440ff85ec947f 0x7f434a4a418d1a 0x56e21c815a9487) (w 0x1d32522c43f0829 0x1d361ba800313b6 0x1aec4edc29d0ced 0xd0419f8574948f)) (q (w 0xdc40fc82fc9493 0x292e224837c85fb 0x1692526c2770579 0x141c527c5a907de) (w 0xc82528c37706f6 0x24c40e24a5384ee 0x295624d86be9263 0x162a52bc3af0731))) (q (q (w 0xdec2b9497d92fa 0x10bc2c745718ae2 0x296602f841c8ae7 0x1b0a52dc49f0c81) (w 0x7fc3484a5d8aa2 0x232c2c54a5f8d1a 0x14ca531c17d14c3 0x5f2532c53707d2)) (q (w 0x9dc3244a6781ce 0xb5c4b94a698d42 0x29b613682b894d7 0x1d32537c7bb0e01) (w 0xc22538c3c5078e 0x13ac2614a739256 0x14bc02f83d294eb 0x257c0c04a778a66))))))) (q (q (q (q (q (q (w 0xcdc1b24a79854e 0x25364a6836494f7 0x168c2d281b108a5 0x182a53ec37b06f2) (w 0x15ec5224a7f87ea 0x12b44b4858e948b 0x2a0e0d583709503 0x22cc3b9ca6f0ee5)) (q (w 0x1d32537c1430a2e 0xdf222fc45f08b2 0xda2542c4fd09ee 0x13d45184a8785a2) (w 0x292e2228a4a9463 0x2a26311822914fd 0x2a2e149829d0635 0x5fc546c8cb0b1d))) (q (q (w 0x2a4603e8427151f 0x256a549c13702f9 0x2a5653380e709a6 0x1f7254bc6a10d95) (w 0x1afa54cc7c30312 0xe442644a9b8d32 0x14fc28b4a9d8b02 0x2a860f88238953f)) (q (w 0x2a8e02f80570831 0x1454552c9290b15 0x1b6439f875c954f 0x190a554c0030792) (w 0x25543b54aab84ee 0x2ab64af82a692ab 0x1da63b488c50b15 0x231625589590301)))) (q (q (q (w 0x5f2557ca8d02f9 0x2ac6079895b92b6 0x2ace0ee85df0b95 0x2a0a55ac4230b1d) (w 0x1d5c1ba4ab7867e 0x2a0e1aa8a828eaf 0x1632490c9210d61 0x2ae620c877f083e)) (q (w 0x1daa55dc61b0d19 0x1d2453d476b8f0e 0x1d2c3944a7b8f12 0x130401684c28e53) (w 0x10640148414957b 0x2b0619a8306957f 0xdc2561c43f157d 0x1ca41554ac58372))) (q (q (w 0x2af41cd84c0958f 0x105455f839c9593 0x1634465817e9597 0x2b3e265858a959b) (w 0x1632568c4eb0b45 0x3cc0be4ad39252 0xfd41f885a295ab 0x1d543be87a095af)) (q (w 0xaea56cc3750cae 0x2ec15c4adb83f2 0x172c0f9869495bb 0x7742e54adf8bc6) (w 0xdd2571c5e315c3 0xbc1cc47518ea2 0x1742572c5c90b96 0x235c2e84ae7872a))))) (q (q (q (q (w 0x176c34648d78b92 0x2a6e32d8a9a95d3 0x1aba575c1f70bd9 0x9bc3224aed8c96) (w 0x50c28b4aef8cbe 0x1d563aa837495e3 0x190432482930ced 0x2bd627c869095e7)) (q (w 0x14da3bbc7870eed 0x22c43b84af782a6 0x22c607982a68ee3 0x162a57cc0d70949) (w 0xcfc18e4a7b94f6 0x284e2bd8a1295f7 0x130257ec41f0b1d 0x176c3114aff8722))) (q (q (w 0x2c0e03e817e9603 0x2c1615c802b056d 0x26d2583c2e10d21 0x15fc4a249b58166) (w 0x24de2c08936928b 0x2b42523c49f148d 0x3dc4dd4ad18af2 0x28be2c08a2e9377)) (q (w 0x2b0a52ec69b14b9 0x15ec49a4ac38af6 0xdae1b5899a926b 0x267a4cdc56114f9) (w 0x1b5c001499f8aca 0x1b6636c80028daf 0xa368c6d10005 0x1c2c0e240038da6)))) (q (q (q (w 0x71638781c48da7 0x1bda1bac74f06e9 0x1eb437746f78f76 0x1bc63c386f08ddf) (w 0x1bca37dc7870df5 0x1d2c37e46f38e96 0x1c2e3d9878a8dfb 0xdd2368c7b50da1)) (q (w 0x1e9400143758f6a 0x1c3e3d287508007 0x1d5236bc77d0dad 0x1cfc375474b8efa) (w 0x1c6639f87188dd7 0x1cca38fc73f0e3d 0x1cfc36c47338e7e 0x187e1f8861e8db3))) (q (q (w 0x269239fc3f7133d 0x65c548474f800a 0x1d560c98a948ea3 0x182a3bec37f0829) (w 0x1e2e51487878452 0x241a3d2c13b1581 0xca41b247ad855e 0x1ed602e81568f67)) (q (w 0x12aa38ec6d70e39 0x2b2a3ddc68112ba 0x22fc34149078796 0x4e456a499f8e06) (w 0x29f62fe8a28934b 0x192252dc49314b5 0xf52548c643092a 0x106c20a8a9580b6)))))) (q (q (q (q (q (w 0x2c263c386229583 0x2ba2585c05302e5 0x24841b34b0d8cba 0x2c4605d847a961f) (w 0x169a589c0c108f5 0x15942238b158362 0x2c663a08366962f 0x2c6e1b488c10d05)) (q (w 0x191258ec6230ba6 0x4e45334b1f88ae 0x2c8e2ed8a889643 0x2c3a469c25d11a5) (w 0x2c3e2ed86230be6 0x3fc592c1010015 0x2ca627a8b0c964f 0x1eea595c92d0a29))) (q (q (w 0x1dcc28a47bb81d2 0x4ec59586ae965b 0xe7420d4b2b866a 0x1aba597c05b000a) (w 0x19342a183371246 0x2cce1a586c29663 0x23ba59ac0e90955 0xb343dd48ef84ba)) (q (w 0x2cde12a81cc8f77 0x1364073818f1189 0xd944ff8680918b 0x1db43b287490f4e) (w 0x17ec3a587909673 0x16f431447918432 0x23ae03b88ea9677 0x299a59ec57714ed)))) (q (q (q (w 0x1d045434b3f831e 0x2caa5a0c6ff150f 0xd340e64b2b8a86 0x17dc2fa89309687) (w 0x17de098817c8beb 0x1afa51fc667147d 0x176c5724b458cce 0x2d2622b84c2968f)) (q (w 0x2d2e09c85430a29 0x3725a6c79b0ee9 0x2d3e0bd81770162 0x172a5a8c1a112f9) (w 0x17625a9c5d3039e 0x15ac1be41ef83de 0x126452a4b558ad2 0x95c12881cc94ab))) (q (q (w 0x295652a8a0484af 0x131c26080bb08fd 0x2d662ee85c896af 0xeb43114b5b871e) (w 0xa2c32b4b5d8762 0x190a5afc67d0d06 0x77415d4b618cc6 0xddc2ee8b0896c7)) (q (w 0x2d9e1f583d296cb 0x1a025b4c26f0399 0x2a0f7c67d03de 0x94c0e64b6b8176) (w 0x1c3c3bd854a96db 0x1dee48c858a8a97 0x24742c549198d5e 0x3842554b6f86ca))))) (q (q (q (q (w 0x1c5638a81d496e3 0x2dce2e883b10b95 0x2d425bac341063d 0x1fc3a64b518652) (w 0x2de61cb84c696ef 0xc8418f828f04fd 0x2df6392817c96f7 0xc7a5bfc1f30399)) (q (w 0x3dc0054b818296 0x11f25c2c0fb1707 0x169a5c3c535017e 0x4c44a94b899496) (w 0x2e2e34f85330c8a 0x4ba5c6c3830951 0x5be1b8812d02de 0x2e3e1bc838f16ad))) (q (q (w 0x2fc1e9c3d30a69 0x2e4653b847d0012 0xada5bfc29516fd 0x2bc06f4b9384ee) (w 0x732057c12d025e 0x155c1be4b958692 0x192c3474b978ab6 0x1ee41b286af057e)) (q (w 0x16343c487810e92 0x2c3e2ed8b0f083e 0xaf415d828d0501 0x2e6e26586909733) (w 0xdf2210c42116ed 0x17225bbc4ef09ca 0xebc5724b9d8bc2 0x13e41be4b9f8b92)))) (q (q (q (w 0x127c51b4ba18a02 0x22a25d1c5db15d2 0x28da454c49907de 0x14ba5d2c3790bce) (w 0xcac1b24b87970e 0x2ea61958366974f 0x2eae33482db0d1d 0x19a45d6c3450d85)) (q (w 0x64c0738a80975f 0x2ece13a82bc9763 0xc725dac2db0d21 0x19d25dbc34304d6) (w 0xd643624bb9853a 0x2ef617281cc9777 0x7325dfc2e50d29 0x72433a4bc18cd2))) (q (q (w 0xd640e64bc38bda 0x2f1e195897c978b 0x2ed25c6c45d1719 0x26043574bb58cbe) (w 0x2f2625a82b89303 0x1b0a5e5c32b161d 0x3940be4bcd845a 0xfd41f5852e979f)) (q (w 0x2f4e1f7837c97a3 0xc725eac2e70d21 0x9cc3224bd784ee 0x17fc3604bd98cbe) (w 0x1904589864297b7 0x144c1e1877c9627 0x1df63b289270952 0x2b2a5eec3910b91)))))))) (q (q (q (q (q (q (q (w 0x2e1a5efc415075e 0xdcc1c34be18796 0x29436c8aa90eb2 0x144c28a801b0096) (w 0x1742025c4ab0952 0x236426340a58b66 0x199c52043738726 0x12541be48d986f2)) (q (w 0x2f96042800a97c7 0x2cd25f3c66706f9 0x28fc1be4b3589a6 0x2fa61bd8be0947f) (w 0x1a6c2aa8b4506f9 0x2fae05c831c968b 0xc725f6c4290eb5 0x2fc61498bef853a))) (q (q (w 0xe1a5f9cb970a69 0x6e25584a90036 0x193433e86150d55 0x12e22e804a97eb) (w 0x2fde1bc838916ad 0x2fd202cc0590831 0x1e043c187b9117e 0x285c3154bf58b12)) (q (w 0x2fe632686ae942f 0x15ba3d5c7ab0b15 0x1ea433e4bfb86f2 0x2fd430b86190d56) (w 0x189c15347a98c9a 0x2ff6079818097eb 0x10623bec45d0ef9 0xb841b84bff8786)))) (q (q (q (w 0x1d2c3d086549803 0x30161f48a209807 0x130a603c3b10829 0x1902604c47501fe) (w 0xfac3114c0b8cba 0x10d42ed8937181b 0x27d621a89f4981f 0xdf421d85e71611)) (q (w 0x289621d8a249823 0xe4449b8a950835 0xddc1bd8502952b 0x8e011803c8a07) (w 0x1e1a609c3891581 0x3034584478787d6 0x1e1e3c38a28981b 0x28d260ac27b0641))) (q (q (w 0x249c0254c1787d2 0x12e2c5877f0eca 0x163a60cc74b0f41 0x10442984c1b89a2) (w 0x2b9a208c57f0992 0xe542e74c1d83ca 0x124423f4c1f83ca 0x131c05d8afe9843)) (q (w 0x2a72611c3910b02 0x235a612c0bf016e 0x1e72613c5c90776 0x17f45024c298ed6) (w 0xbd434a4c2b86f6 0xe2c5ce4c2d8bc6 0x30be1f8837c973b 0x1b0c35f83f11479))))) (q (q (q (q (w 0x30c622e84aa947b 0x2b02619c45d0951 0x30de1bb8c35875e 0xc724a6c64d1299) (w 0x263c2574c3991ee 0x39c0c04c3b8a26 0x30fe34e86ca987b 0x24f2620c6690d21)) (q (w 0x310e2d485a709f6 0x1b0a622c0e514f1 0x93c59b4c478cc6 0xdf41fa8622966f) (w 0x260e13189829893 0x28c2625c5db0b91 0xbc434a4c4d8866 0x31462a88a12989f))) (q (q (w 0x17f435f86850c45 0x315611486c098a7 0x1a441b8849f1771 0x315e24d86749773) (w 0x152448c4c598d1e 0x31761f6807298b7 0x2daa62fc13b0a29 0xe4c2634b6b8056)) (q (w 0x318e29f8bc698c3 0x25f253dc54914f5 0x209a632c3370a92 0x247c5d44c6785a2) (w 0x10dc1ea491f8a7e 0x124446f4437883a 0x28be5178393098e 0x2dba490c9211751)))) (q (q (q (w 0x7325b7c4df05a2 0x31ae1a38c698686 0x31b609e813f0db1 0x2ea2145c28b0d5d) (w 0xdf24f9c32b13e6 0x168c637c5650ac2 0x2d462a08b5098e3 0x31ce18f828f0641)) (q (w 0x2a9a63ac3291631 0x12443204c778a82 0x50c3a84c798936 0x31f61958bf898f7) (w 0x107263fc69f0d95 0x124423d4c818116 0x2a840f382389907 0x321e14786c2990b))) (q (q (w 0x2646619845d1321 0x267250fc499143d 0x7642e5499d81ce 0x2c462488b109913) (w 0x24a62c589290a25 0x322e28c898f0951 0x169a5afcc1916bd 0xd445a14c198882)) (q (w 0x323612681cc86a3 0x323e1a682e906e1 0x5d2648c27b0639 0xd341b84c93828e) (w 0x324e0688c92992b 0x190a64bc1f703cd 0x25da64cc2730cbe 0x2f418d4977867a)))))) (q (q (q (q (q (w 0x8ac0394c9b863e 0x5fa64ec17302ea 0xe2c1be4c9f8272 0x2dc02b800a9943) (w 0x1a6c2aa85329947 0x329e34f8648994b 0x28de51b8bc31481 0x22c5e1c08d0015)) (q (w 0x13045b584c69953 0x174c0e789ec9957 0x19224f6c5c90ba2 0x1a8c57b4cad8b62) (w 0x25464a8836895ef 0x2f4a657c0b90015 0x2f4e29b85350926 0x7324e6c9cd0835))) (q (q (w 0x243420d4cb18446 0x32ce2388648921b 0x11c432082930c91 0x32d413e8648996b) (w 0x8345bd427d88e2 0x32de0f082ba996b 0x321265cc3ef0a61 0x106c20c839100c2)) (q (w 0x254616389509977 0xd9a4eec5d713b9 0x173a65ec329033a 0xe442e84cbf8776) (w 0x10641d68bd29983 0xe3c1be4bd3883a 0x9f634f827c9987 0x15ba662c6990d95)))) (q (q (q (w 0x331e36186c107ea 0x1152664c2630c59 0x98c152445587de 0x28744868a9c854b) (w 0x12cc46f490d8722 0xec426344b38922 0xd944254ccb8776 0x9c01485d0999b)) (q (w 0x334612e89ea999f 0x304a4a2c94506f9 0x14d2481c3771206 0x2bde57b847d0926) (w 0x106a5ffc41f17fd 0x304e21d8b090762 0x56a669c5db0b95 0x169466ac5a90ac2))) (q (q (w 0x336630186c499af 0x24f266dc3d50839 0x31342d34cdd8716 0x33861f483d499bf) (w 0xe72671c6250b65 0xebc1ce4ce58762 0x1a7432d8aaa99cf 0x33ae2f3862299d3)) (q (w 0x2012676c0f30955 0x65c3e54cef866e 0x4dc3ff4cf1908e 0x15242c54cf3905a) (w 0x33de0fc868e99eb 0x29e247ac8f519e1 0x11745534cf181e6 0x33ee10381cc99f3))))) (q (q (q (q (w 0x11fa67ec915063d 0xaf267fc5210926 0x2402680c1df01f2 0x1a02681c6431522) (w 0x87c18e47ab8f56 0x2dcc1cc4d058642 0x342614a831a9a0f 0xbfa685c37f0ba1)) (q (w 0x124c23d4d0d8692 0x283e50786729a1f 0x34461038225063d 0xbd40e64d13839a) (w 0x34261468d089a2b 0x2172507ca0f0ce1 0x204268bc427085e 0x73268cc53f0a82))) (q (q (w 0x34761718d1b85b2 0x347e40784df0fb9 0x348643e84df0fd1 0x1fea691c5b30b95) (w 0x1eaa692c8330a82 0x77c15e4d278c9a 0x34ae2e2868c9a53 0x3242696c2eb0399)) (q (w 0x152443f4c918d42 0x217a68ccd191006 0x193444b4a119422 0x169452785749a5f) (w 0x34ce10e81cc9a63 0x196c3604d3583f2 0xc6405c897a9a6f 0x1da63b48c309a73)))) (q (q (q (w 0x278e09689e30249 0x117a69dc33b06e1 0x8e21e2c3c7078a 0x18221e3c6cb062e) (w 0x117e36186c107ea 0x2c7a1fbc3f700e5 0xde42ba4b1f8c96 0x34644e24d3d86ee)) (q (w 0x1a8405f8644938b 0x1a7422f4d3f9922 0x350e2908d0e9a83 0x35162bb857908f5) (w 0x351e2618abd0205 0xdf2691c6a11a45 0x732223c4470896 0x352e1228d49847e))) (q (q (w 0xfbc49e85550add 0x2baa6a6c49f16aa 0x1a3c3488d4f8776 0xde457586949aa3) (w 0x354e6a886750936 0xada228c37b08a1 0x17418e4d558462 0x1b24149829d1516)) (q (w 0x3566212858c9aaf 0x356e1bc8a4b16c9 0x35363608d4d0d89 0x1b020aac05f02a9) (w 0x357634e8669068a 0x1a3a6afca4b0b45 0x358633486c7052a 0x1b242d2849f1a61))))))) (q (q (q (q (q (q (w 0x53c35185329ac7 0x359e1ab86c29acb 0x1a2c0ff83bb0be1 0x35ae2f185ca9ad3) (w 0xdf23ddc4d90f75 0x17c0ae4d6d8bc2 0x110404484189adf 0xfa45604d718af6)) (q (w 0x1b24565839d1ae7 0x30ee22e8c3a9aeb 0x35de002802f1955 0x1faa6bcc2e10d29) (w 0x22226bdc4d109b2 0x35f66bd87f509a6 0x35fe43384df0fcd 0x36061db86210bd9))) (q (q (w 0x360e1bc837b08a5 0x35f66be8d7f10dd 0x7346c2c293056d 0x362607f800a9b0f) (w 0x362e26083b11591 0x363644184d30fdd 0x2e41404d8f90d6 0xf26c8c2bb056e)) (q (w 0x22c65d4d938772 0x1441fc80729977 0x36560ba817b0d8a 0x365e1bb8a850f29) (w 0x33966728d810835 0x22aa609c3771825 0x2f3a6ccc37707aa 0x1a6469b4d9b830e)))) (q (q (q (w 0x367621387d49a6f 0xdc23aec7190eb9 0xdf26cfc2f3067e 0x9345b64da18cd6) (w 0x243e2a9890e96db 0x368e2d384e302b5 0xf26d2ca2b0b51 0x35409740218042)) (q (w 0x97432582a09b4f 0x59418386af018a 0xcd437b87370f72 0x36a6336837c818b) (w 0x24be19481a1125d 0x141250fc4e9143d 0x187a6d5c37706f6 0x12d4588461f8452))) (q (q (w 0x33fe05f8cfe9b5b 0x251a62ec05518b9 0x1a745d749478afa 0x28762c08a1c975f) (w 0x35fa647c1ab191d 0x1a7c6594d7b9af6 0x35fe0d58d9e9967 0x305257fc58115fd)) (q (w 0x16045124c158d42 0x324e1a18c92944b 0x33aa64cc6a11931 0x4046944d9f8876) (w 0xdce2c083729a53 0x2c825fbc58117ed 0xed461b4b21830e 0x2a562c08a94986f))))) (q (q (q (q (w 0x32ea5d8c4d31761 0x16044814cbb800a 0x24362c0890c9207 0x241a632c1a118c9) (w 0x15fc5e9490786ee 0x41c003810897a7 0x42634e8b74820f 0x34fa5bac4ef17ed)) (q (w 0x160465d4d3f84f6 0x32d60048cb49977 0x241a259c4b10965 0x6945b749078afe) (w 0x28be2c08a2e96df 0x1822672caa119c9 0x1b940414daf8446 0x14941ea4db18006))) (q (q (w 0x19dc321452580be 0x77c5cc4db39522 0xd4612083509b6b 0x14e42994db786e2) (w 0x36ee0fe81cc9b73 0x325e01785c5192d 0x36f643184270fb5 0x36fe3e284270ffd)) (q (w 0xaea6e0c39b098d 0xb6c5de4dc3804a 0x371e0f08d509b8b 0xf0c6454dc98576) (w 0x17c26e5c41906fe 0x16a26e6c5cb16e6 0x373e52885a71442 0xdec24984530b45)))) (q (q (q (w 0x15fc20d445386f2 0x374e14e868e9ba3 0x27ba6eac08b0015 0x341c2e84dd7804a) (w 0x21cc61888669a0f 0x1a645b04867910e 0x188c1fc8b08910f 0x1e2e20f878a96c3)) (q (w 0x55a6ecc4950985 0x24b43574ddb816e 0x51c005492d9696 0x377e07e82b89bbb) (w 0x1b126f0c6a10635 0x7742d84de38bfe 0x379613b8b931b66 0x2f6e2ff8a0f17b5))) (q (q (w 0x7126f3c02d0209 0x7846e643398672 0x37ae13581cc9bd3 0x22726f6c4950ce9) (w 0x21f26f7c8a10c9a 0x27026f8c80f0a86 0x39c61849c18462 0x17b41db8c069be7)) (q (w 0x4d409986d8980f 0x2396472800a9beb 0x37aa576caed0d21 0x37de190831f068e) (w 0x37e61a1826b0631 0xc626f0c2771bc1 0xb415d4dfb828e 0x2e4c01582b89bfb)))))) (q (q (q (q (q (w 0x1a743604dff84ee 0x380e25d81049c03 0x3802651c0251945 0xebc5104a0f941e) (w 0x30c2702c4c30992 0x34a46c44e0789b2 0x16c41cb85ce9b13 0x370e0138dc29c13)) (q (w 0x18b21c6c38d082d 0x9ac33a4c299852 0x77c11c4e0b84ee 0x383e0a58df89c1b) (w 0x2e52708c2250635 0x2dc15c4b95868a 0x385613a83191c27 0xada70bc0ff0571))) (q (q (w 0x115c6dc4e1983c2 0x386e3b28c309b73 0xae415d81dd1bd5 0x145458f86ae9c3b) (w 0x316662c8d78963f 0x1b2a70fc57d0d95 0x315c34a4e218b02 0x7ec0b74e238d1e)) (q (w 0x1a3a0fdc1b90b4a 0x98c1534e2585e2 0x38a668489d69c4f 0x34b63478e251a59) (w 0x389634e83450639 0x2fbe3508bef1555 0x1a42611cc230015 0x1a6c3614e2b85ee)))) (q (q (q (w 0x38be0eb82ba9c5b 0x81c64d4e3185c6 0x38d613682b69c67 0x23c471bc1371005) (w 0x1e6c3814e3982fe 0x38f609b88089c77 0x38da71fc65b0d1d 0xd047004e378286)) (q (w 0x28d651a8abc9c83 0x1f9e07980e50fcd 0x202255ec2990399 0x1440394e438a82) (w 0x2f3a722c17b02ea 0x1b246bb4bcf8286 0x391e09c87fa9aef 0x39263f080e7105d))) (q (q (w 0x1f9c3ef80e71031 0x63c0c987d08fcf 0x299470285329033 0x251a532c57d08e2) (w 0x251a725c3b10776 0xaa2726c3ad076a 0x4dc6cd4e4f81e6 0x394e24d89009ca3)) (q (w 0x3956163819106c9 0x2a72bc2e1056d 0x178c6274e5981f6 0xbb416d8102989f) (w 0x15b272dc009000a 0x39760ba817100e2 0x1e8a664c45d1991 0xa1413386550e3e))))) (q (q (q (q (w 0x1c7e3258b9a84cf 0x212a5cdc3831119 0x358a72fc89b11fe 0x358e36485a50d66) (w 0x1fb2730c5651509 0x270415b4e638322 0x8ec12081cd1bd6 0x150c4964e658d92)) (q (w 0xbb468a492d866e 0x399e13b86449a2b 0x452519c1cb1465 0x90c0e641158192) (w 0x15143ab4e69847a 0x137455a4e6b8a8e 0x39b63128d90956b 0x2a573c1e315cd))) (q (q (w 0x9c418e4e6f82a6 0x172c0fe8dcc9ce3 0x39d6070817c9ce7 0x16324e4c0871391) (w 0x333c6834e778a7e 0x39ee36c8e6a9cf3 0x2daa73ec08d13dd 0xf3c20c4e7f879e)) (q (w 0x4fc3664e81810a 0x3a162ed868e9d07 0x35aa743c4ff0d21 0x11042d44d6b83b2) (w 0x15842234e898af6 0x2c5c54285a90b4a 0x3a362bf86ca9d17 0x3a3e3248a9108f5)))) (q (q (q (w 0x292a748c1cf0555 0x263458f4e939652 0x153c5f04b1f8f72 0x1a425f0c57706f6) (w 0x39da74ac65f05d6 0x3bc3664e77885e 0x541d2874c9d2f 0xf8c020848f013e)) (q (w 0x5f42c5858d0d5e 0x1edc0b3816502fe 0x1cd437d86df0f0a 0x4dc2a483070e76) (w 0x14fc5be4041866a 0xa340e646fb8286 0x3a6e2f185b09d33 0x317a74ec15b0b45))) (q (q (w 0x122432c4e9f8a82 0x3a862bb85328cb3 0x16942d384f7088d 0x1a6432d86c29d47) (w 0x1d0439a8a069d4b 0x22ac22a84189d4f 0x2b161748ac488ab 0xc1a754c70911e1)) (q (w 0x4f47414eab8286 0x3a5e0758e969d07 0x1aba2c4c4dd0b11 0x249c54f4ead8a7e) (w 0x56c51885a89d5f 0x28c2758c5610aca 0x3ace2d385a90aca 0x18ba75ac66713e9))))))))) (q (q (q (q (q (q (q (q (w 0x1e8c2d7862b0cb2 0x196636986db0e16 0x30623d1c44d1629 0x132c2d14b158376) (w 0x3ae649e85a49d6f 0x3aee29f8143163d 0x3aea681cd030571 0x13824a9c14312a6)) (q (w 0x22ca270c3750ede 0xa4c6a9476f81c2 0x23bc1834ebb9aa2 0x1d0437f87351166) (w 0x1b02477c14306ce 0x2a75ec299052a 0x7fc5704ebf81ea 0x1a0c245865695c3))) (q (q (w 0xa5415b448b8cfe 0x75c6c84657851e 0x3b0e5258b009d83 0x3a8a762ca310b49) (w 0xb646d34ea3836e 0x26f44464ec7812e 0x3b2e16483649d93 0x2262766c2c90ff1)) (q (w 0x11744f54ecf89a2 0x1c7638e82689da3 0x3b4e453853f10f9 0x1e9c1b286a90d01) (w 0x267e2e9899e8d53 0x3b563a086ff17f9 0x163a76bc45d0c59 0x8345c04ed9919a)))) (q (q (q (w 0x2a76dc6c91703 0xb244104edd82a2 0x3b8663288089dbf 0x5121f1c3e31261) (w 0x225a0a2c0030dea 0x37fc00546f584ee 0x3b8e0f08d069263 0x1c72772c8ad02fd)) (q (w 0x3cc41040a98152 0x3b9e16283688e3b 0x2ab60798aad15a9 0x2b52774c08b1541) (w 0x15245be4eeb8e12 0x3bbe19b87fe9ddb 0x2ff2778c76519d9 0x108c5404ef394c2))) (q (q (w 0x202277ac381099e 0x355c0e64ef7866e 0x3be604682389aaf 0x228a77dc6dd1d21) (w 0x232c64f4efd88ba 0x3c06268858a9dff 0xf2781cd170fa9 0x17a40e64f05877e)) (q (w 0x355e6ab800a9e0f 0x298a67cc13919f1 0x4741504a638272 0x25e63648978823b) (w 0x2082784c5e30b9d 0x2262779c4cb1de6 0x5ac18e4f0b8592 0x21520b5c6c902da))))) (q (q (q (q (w 0x162c2c7853f084e 0x12641dd850482db 0x1da2786c6910d1e 0x183c44a4f0f8a7e) (w 0x1f7a789c85b1e23 0x1f8a633c9f118ce 0x1fba4f8c9f11432 0xb1c3f74a1981d2)) (q (w 0x2b6e0eb8ada9e2b 0x1a4278bc65b112d 0x3c6e3348f1985da 0x2c4a2a5c4870a95) (w 0x15045304f1d8cb6 0xdfc6194f1f934a 0x347668e82b89e43 0x378a531c54114c5))) (q (q (w 0x1f1a6f1c6c90692 0x2d9a791c7d90592 0x14fc3e74b6780c2 0x4e443c4f258fb6) (w 0x1b343c74f279016 0xe6c262478f8bf6 0x3cae3848c9e9e53 0x202268ecdeb1a39)) (q (w 0x314c5d04f2d8652 0x3cc60ee8d909e5f 0x1a52567c53f159d 0x3cc40d4f338bb6) (w 0xf843c84f3590ca 0x393a3c8c6ab0d5e 0xbb40e64f37929e 0x2b1e563876c9e73)))) (q (q (q (w 0x202279dce250399 0x3cdc1b44f3d8272 0x37ac79d4f3f8332 0x2ede3648bb69e77) (w 0x55a037c06f02ed 0x3b727a0c005000e 0x36843484edd82a6 0x3d0e33386909b43)) (q (w 0x1a52037c35900dd 0x15ac66c4f458bd2 0xaea1acc3590d92 0x30b40e641f583ea) (w 0xb641378dde99b3 0x2d8e1718b629e8f 0x1a427a4c06b0135 0x69c3e24e0b9c16))) (q (q (w 0x108c2c441a78342 0x162617a8f448847 0x3d16176865f0d21 0x203a7a5cc690ffd) (w 0xb244304ecd9d9a 0x14fc43b4f4d902e 0x8ac0b94f4f9136 0x197c742422b86ba)) (q (w 0xc6c31b8e009ea3 0xb8c0fa812c9c03 0x3d4e32f868e83eb 0x1ff2685c1cf1a15) (w 0x17f45804f55831a 0x216c5c6888c9eaf 0x3d6609b817e971b 0x2252795cf2b0ef1)))))) (q (q (q (q (q (w 0x65c3ea4f5b8492 0x6340cb87c49ebb 0x72c1a7845e9ebf 0xa3c14e86429ec3) (w 0x3b3c43546438d92 0x3d960c68a929ec7 0x3afa7b3c1891009 0x225a7b4c2b9160a)) (q (w 0x3c7a4a9c73712a6 0x198c22f4f1f831a 0x3db636481cb1ed7 0x21dc4108f1f1011) (w 0x3dbe435889909a2 0x3dc618e897902ad 0x1f8a7b9cf0d0d85 0x152a7bac1990326))) (q (q (w 0x38fc6c8454b87be 0x1f727bbc1dd0bc6 0x21827bcc193031a 0x1f0a7bdc7e509be) (w 0x3dec21387d909be 0x31027bec58b0b1a 0x3d3c2c54f7f85b6 0x1fdc26f88a69f03)) (q (w 0x35f42be8d209f07 0x33cc5334f858b0a 0x15244314f878fca 0x14fc6de4f898ffe) (w 0x3e027c5c58f0b16 0xf541c64f8d8a16 0x3df429f8f82871b 0x39c3f74f8f9f16)))) (q (q (q (w 0x7f45c98c589f23 0xb7616e81c903e2 0x31660cb81930f85 0x36427c9cd33063d) (w 0x128406e4f958cae 0x22ca06ec17102ee 0x20b442a853f14c2 0x31e42f585049f2f)) (q (w 0x22ca2f5ce3f12e2 0x29327cccc3112b2 0x1a642f54f9b804a 0x3e7635186ca8bd7) (w 0x3c9443f8d2102d9 0x3e5a0b6cf7d1f1e 0x2c1a690c8631ef6 0x2f26319863d1792))) (q (q (w 0x3e3e34785c30c8d 0x3e5e26086850b91 0x3e5c25d85c51af1 0xae472b8f8f0c62) (w 0x12ec2e846319792 0x17142644f8f8566 0x2c1c3478f8f0576 0x2f24318863b0c6a)) (q (w 0x2f2661384c68c63 0x23327c7c3ef0ad9 0xdec28448cd80ee 0x3e5e0a685308a13) (w 0x20f44538041101d 0x2f261c88bc89f3f 0x2bfc5c78e7f126d 0x2f7461388d711aa))))) (q (q (q (q (w 0x3cc25c7cdcd0722 0xe442634e7f8392 0x117e62a845e9e63 0x20c27d0c39111bd) (w 0x37643394d259a4a 0x12ec52b467392ca 0x323c0e64965805a 0x96612c87d494af)) (q (w 0x37663fd81391061 0x130a536c0f514d9 0x3e8e07e8ddf0c7a 0x26d27d2c4d110d5) (w 0x377c2618129092e 0x354c6c84fa781fa 0x203c0c68f9e9aa7 0x2a4c45988029f53))) (q (q (w 0xcf416e81cc9f57 0x7f42e542dd8676 0x134c436433d83ba 0x17842824fad8fe2) (w 0x3ec612781cc9f5f 0x399a292c3e90a49 0x1a845554e678d42 0x2f663508bd89557)) (q (w 0x2c5270fc69f1c3d 0xbbc0fd4b158af6 0x2fbe1358bee83f7 0x2f6a7d0c5811f41) (w 0x12442294bdb8396 0x283e34e8a0e88a7 0x3dda745c1a91d15 0xb843184f7785ca)))) (q (q (q (w 0x1060c680408c63 0x2f22758c57b1d61 0x7246f24bc98b02 0x2e3e2c08b8e9bcb) (w 0x3dda532c69f14c9 0x1b243184f778392 0x298e0c68a628c63 0x37920d0c1a114f5)) (q (w 0xde42284a7b8d42 0x124c1bd83d288a3 0x1f521e9c7c108fa 0x4ec63b47c1885e) (w 0x20242a0887698ef 0x381667f8e049bcb 0x226a7d9c6e1060d 0x13643f74fb58c9a))) (q (q (w 0x14bc13c81549f6f 0x2a4a7dcc6490a66 0x12442984fbb81ce 0x1fa27dfc5a51f7b) (w 0x1f127e0c7cf031e 0x61c4054fc3831e 0x169c46e8b869f8b 0x2e1e54285a891bb)) (q (w 0x2a6654c81871f85 0x13de2d284f71711 0x29442d48c351b9d 0x373e7db886a986b) (w 0x3b227dbc5510b4d 0x3f0e12085b31bd2 0x3f1e41784d11065 0x2164447861110b9))))))) (q (q (q (q (q (q (w 0x223e05c810490b3 0x3f263f88fbb1015 0x215a7e1c2491f85 0x218a7e5c8810c22) (w 0xb5c1b84fcd8c22 0x8ec12081cd06d6 0x3d7c7b387d09f9f 0x3f3e7e78ec89ecf)) (q (w 0x364e2d48d93025d 0x37a27e8c60d1121 0x18ec15b4fd38b66 0x3b243658de903c2) (w 0x3f0e7e1836f0482 0x3f264368fc91071 0x21c27eac4d11105 0x162a7ebc88b09a2))) (q (q (w 0x87c0e64fd98a7e 0x36de5358db69fb7 0x3f3a7e2cfc50fe1 0x6027e1c2491f86) (w 0x61c4024fcf8e12 0xaec13589989fbb 0x3c927efc23b0572 0x347c4024f25885e)) (q (w 0x3e7e7cf88889a3f 0x3b027f0c2330831 0x7dc5c74ec18392 0x2e3e5ee8cc11792) (w 0x14ba5e4c33d1bd1 0xc1a7f1c4710d3e 0x3f9e19a8fe5826e 0x3fa63f981871019)))) (q (q (q (w 0x21da7f5c1870fdd 0x3fbe4c68fed8a2a 0xdf264ac2d71929 0x15342a78ff19ab6) (w 0x3ee452d8af29fe7 0x2232579c4710d3e 0x3fd642d8fb98c22 0x224a7fbc1d7056d)) (q (w 0x323454c4fcd9f9a 0x22143068880991b 0x21b426888849ff3 0x3f1c41e4ffb913e) (w 0x3ffe6e788989ffb 0x216a800c2491d91 0x9d470b50038c1e 0x401e0cb8572a00b))) (q (q (w 0x25fa804c2791c2d 0x1834426497f81fe 0x2fbc6d9500b9092 0x2fbe13b86a10b62) (w 0x1dee29f877b1d59 0x403615e80c11731 0x3cea5f9c14d17e5 0x403e34e831f0692)) (q (w 0x1da2808cfc31095 0x7e45c950138a82 0xd141a481cd03ae 0x3cea80ac20d1bc2) (w 0x251279dd00f0416 0x261c18e49458712 0x405e16887f2a01f 0x21aa80cc1991095))))) (q (q (q (q (w 0x406e26584d10986 0x191280ec0fd0fdd 0x6a40b8501f88d2 0x106c3bf8afca043) (w 0x322c28c837f124e 0x322e36783c315fb 0x2c6a811c8b90f11 0x4096811858f0c32)) (q (w 0x21027aac1991ea9 0x157429950278332 0x1a741a5900ea053 0x40ae7e19018a01f) (w 0x2772816c0370135 0x145c34180150092 0x249c45f88f31166 0x1e0c19383250e12))) (q (q (w 0x162c5b787890efe 0x1ec24eec2d10286 0x1bcc08a502f9172 0x163c46387890ca2) (w 0x1b6403c80310862 0x1d5c3b086e30dd2 0x175438783750daa 0x22cc00a8b1b0bae)) (q (w 0x14ec29e82d111e6 0x30245fb403193ba 0x4564dd84f106fa 0x2ae21bac6a114a5) (w 0x14541be8927079a 0x131c22b84690712 0x11dc65344318986 0x47c18045d584f2)))) (q (q (q (w 0xaf406181d7052e 0x9e423a90091812 0x1a64729411f81fe 0x37022ebc6490c8e) (w 0x194623f83790922 0xf0c2028c8110b5 0x249c619851306fe 0x11742c5877f0eca)) (q (w 0x1d621a80748dc7 0x3ba479d8b311135 0x2234106861110b6 0x3f0c44b88091096) (w 0x16603080588e1f 0x184442d8ee91a91 0x834707888d041a 0x21dc54b870f1d92))) (q (q (w 0x18a42de888c8e1f 0x1dfc3b287971866 0x14fc326845d0b16 0x3e94435889b112e) (w 0x225c67c88088b7b 0x16f48078e4310d6 0x349a3b0cfa50e1e 0x23ce44d88970a7e)) (q (w 0x14fc32687910b19 0x1ee43c2889b112e 0x212c1b487430e8e 0x184c47984db09ba) (w 0x2c61f9005057e 0x1c3c7648fc30ec2 0x286a387c877152e 0x13447cc46518ca2)))))) (q (q (q (q (q (w 0x22c5548afc8ec3 0x216c07880ed0286 0x1d84446803f0c22 0x225c371845d0a7a) (w 0x1b8e43584d1106e 0x22ca167c2cf06d1 0x3f43f787619682 0x5e24ddc84b01c2)) (q (w 0x226c1ab80db0ad2 0x2d4463181cd1012 0x1541e6823f06fa 0x31f22b4c08b0832) (w 0x1fba529c89b1e9e 0x118c26189dd09e2 0x118e0a18aa708ae 0x20241ab861f0d8d))) (q (q (w 0x19b423185390a82 0x1ee4529823f039a 0x10d44fa858f0f02 0x22344818569083e) (w 0x26ec3288b9903ae 0x20dc76486e30012 0x225c7e1884b0e1e 0x8fc68d812a8ad3)) (q (w 0x75c328c24b007a 0x406c5cc847f092e 0x1fbc42d80fd1206 0x137c26580090c22) (w 0x1c3c3718569111a 0x29f41be45699d92 0x277612281cc8dc7 0x226c529cc631095)))) (q (q (q (w 0x10c257ec4d11573 0x18440a1885b0116 0x14fc3f780fd111a 0x2ae444d84df0996) (w 0x3f0c41b8afd10d6 0x10c62b4870f198a 0x226c326832b0ef5 0xddc1f58a288ad3)) (q (w 0x2e343bdcac1082a 0x163c20f8c3306fe 0x1c0c37f89570efe 0x50c645807711e2) (w 0x1344764861110b6 0x1c3c435845d106e 0x285a55cc897111a 0x19f434085b7057e))) (q (q (w 0x1dfc3c18797117e 0x20fc29f864d0b16 0x212a2dbc8351076 0x3fc7e185b70ad2) (w 0x10d43714569912e 0x2d0401845b786f6 0x118c08a85410fde 0x184442d89030b6e)) (q (w 0x212c07f809d0c26 0x20dc44b888d1f86 0x2c764870f0ad2 0x1fba018cab90862) (w 0x385c0eb823f1a36 0x137c80d80c1201a 0x2ae400580ff0062 0xc676484310e1e))))) (q (q (q (q (w 0x1c3c41b8afd10d5 0x118e7e18031198a 0xc4231811f0015 0x1b1a018cfc30862) (w 0x47e1408293051e 0xc82018c03110ed 0x914140cd111bd6 0x2457b843180c2)) (q (w 0x8c415a44638d46 0x2ec4a68321057e 0x14cc005889704ea 0x1a8c48b83232022) (w 0x34bc48c45698062 0x245c19185690a72 0x118c44d80310d46 0x2462231c0311d92))) (q (q (w 0x15a644b889b0c9a 0x14d423984310015 0xc8c2b485390a66 0xc43518ec9122e) (w 0x834140443188c6 0x25fc00586a3048a 0x132c0188ec910d6 0x2772140c43109a2)) (q (w 0x8fc48b8431868a 0x3b2401886a30502 0x20d4308882c8503 0x106423389f488c7) (w 0x30456e470f8d9e 0x216c045870e9207 0x1c3e005888d0c22 0x352248bc5311206)))) (q (q (q (w 0x1fbc42d898514da 0x3b0448b888d0c22 0x253429c82bf05a2 0x20dc44b832b0ad2) (w 0x3b2401882811096 0x377a48bc89b1f86 0x1d0416c879719a2 0x91411f8ba9039a)) (q (w 0x1fbc07e901b08ae 0x21ac41b88971136 0x212c48b84d109be 0xa061408ec91f86) (w 0xa0248bc293190d 0x340a140c0311312 0x1d04137876516e2 0x226c11f8ba9039a))) (q (q (w 0xf3c23185b11096 0x2c435869f048a 0x11c45f7886b09a2 0x14cc29a845708ee) (w 0xa0434f8ec91f86 0x2ea444d4a178062 0xf3c231884b1573 0x2c13c8cac95bb)) (q (w 0x162c3c4874915ba 0x14dc7e1853917de 0x21aa29bc0310d3e 0x137c80d8adda03a) (w 0x1c3a29bc53709a2 0x285c29b84770a3e 0x262401882811d92 0x27d420a40318062)))))))) (q (q (q (q (q (q (q (w 0x226c77b884a8503 0x3f0c0a58d190ad2 0x16f443b44778062 0xafc47988768a6f) (w 0x11dc29b800b200a 0x347c59887e288ef 0x3f43f48f830fe6 0x3f0c0a58fa50986)) (q (w 0x137c26580310b0a 0x27dc261456988ee 0x132c01885690a6e 0x2cc4404447788ee) (w 0x21dc44b889b0a6f 0x2fc005814b1096 0x11de0188fc308ee 0x11de23b86a50d95))) (q (q (w 0x212a2b4c41f1545 0x16f60a6889b1dc2 0x202432689a718b5 0x225c44d88371096) (w 0x3b742de800b0292 0x70415f8fa68b7b 0xcac2a4824b1302 0x212c40487ef0c9a)) (q (w 0x53444b889b106e 0x134443584df0b0a 0x25fc00584cb1f86 0x16f426584d110d6) (w 0x3b247e184771dba 0x16f661f84778062 0x47a15ac2bf0569 0xda415f82b91c0a)))) (q (q (q (w 0x26ec2c787890e92 0x1b3c20f84350c3e 0x20dc4258ff51546 0x35bc0ae805710ee) (w 0x3b2423b80311f86 0x354328470f8b7a 0x3f411f8245039a 0x15c7fa87ef1156)) (q (w 0x21ac0ac8d6f02ba 0x1c3c26584d109be 0x19462de80311d92 0x8d43a482b506d1) (w 0x1dec1bf84a90eda 0x163c7548788856b 0x322c03b82b5083e 0x20dc4258ff508ba))) (q (q (w 0x4c44358877112e 0x3f0c2de80bf2036 0xc432880bd016e 0x70c72242b59d92) (w 0x1adc12581150e1f 0x1b2c58e85fd0d6a 0x107c811858e822b 0x8fc70b82bf022a)) (q (w 0x56415a8a1b1096 0x2dc05880bf2036 0x16147e18651017a 0x16f423b80311d92) (w 0x17c02b86ce8163 0x2c44c48476822b 0x2a2c6628db28163 0x2aac05f800b00ba))))) (q (q (q (q (w 0xc413b86a114d2 0x3fd215ac5b10162 0x1e2a23bc00b022a 0x2404463837906f6) (w 0x191c15c864b057e 0x11dc05e80b7017e 0x3b2443584d1198a 0x11de2d880b10062)) (q (w 0x21dc44d8a53106d 0x7347a38f828b7b 0x3fd42b4891e8ca3 0x194443b88371096) (w 0x2c122823f0b7a 0x2c466284770062 0xad67e182b51d92 0x2fc60485d71c2d))) (q (q (w 0xc423b82b5017a 0x192215ac5b10162 0x2bca05ec0bd017e 0x39bc23b800b029a) (w 0xad434f80bd1312 0x40ac05880310b62 0x2c634d90288063 0x69c3fe819f0f95)) (q (w 0xad60188898834f 0xc1a23bc4431d01 0x1d1c39d836511a6 0x1a8c6eb8b988ad3) (w 0x1b2c003800518fe 0x175e1e58a308b7b 0x1f52328c1df1cf9 0x6443f246b7832a)))) (q (q (q (w 0x231e34d8c2a8f17 0x2baa469c20d0641 0x6cc6bc8e571a7a 0x247e330901e91e7) (w 0x19224bfc05b0835 0x2bda4ddc27908ea 0x1b8a4fbc00902a6 0x10fc27584e309d2)) (q (w 0x285e2a88ff28dc7 0x286e1fa86b51611 0x13ac51583f114a9 0x2956233815a94a7) (w 0x39fa575c46915fd 0x272c5034ae195c2 0x2bce1e58a2a9397 0x27da57bc0e50fdd))) (q (q (w 0x46408149f7879e 0x2c6e0708a9c95fb 0x105a5a8c2cd0fdd 0xfa454a451f8a3e) (w 0xe2449e4b71926e 0x2fbe1688b1c971b 0xf525fbca390b45 0x330c4a34c5b800a)) (q (w 0xafc3258980928f 0x208a631c6950d1a 0x2e7a63ec8170c1e 0x2aec3634b9f8bb6) (w 0x124c24f864698ff 0x322e1068c84990f 0x49c096829701bd 0x1d044938fec994f)))))) (q (q (q (q (q (w 0x330e4f88814995b 0xf42668cb511041 0x2d4444c43d187d2 0x33e664b8caa96a3) (w 0x1c0c45f867f1131 0x32bc323864b1f56 0xb425e839b0b82 0x3842e986991a7a)) (q (w 0x174456b8a289a07 0x130424986390aea 0x130634c8d3d0d92 0x61444c8cd11a05) (w 0x167c544800b01ee 0x130441b802d0d32 0x1b2434c8a8919f2 0x2a260c6a10b3e))) (q (q (w 0x15d456b8a2916f2 0x1b2426184750926 0x167c26086991a7a 0x18e65918ff48983) (w 0x13062cf86990982 0x31442d860f1015 0x6147d58e370e02 0x291c48086771136)) (q (w 0x3846578647190e 0xe6c23a85c70986 0x27bc6558d770016 0x1a6469e86c90a72) (w 0x2ae2062c4c10d42 0x130671c86ff0e82 0x171e34c86a1106e 0xa60148025098d)))) (q (q (q (w 0x171c42581bb011e 0x1b2441b80c500ee 0x27ba062c1850d42 0x6143648c6319f2) (w 0x1a5233bc89b134e 0x1b244f78cf906de 0x1a6433b884b0d42 0x1d045d446778d42)) (q (w 0x2ae671c8a298dfe 0x23c0dd84c11095 0x1b2433b80770052 0x31441b81850d32) (w 0x15d2047c6a10a72 0x1a42062c2030e7e 0xe6c31984c715fa 0x1a643648b231592))) (q (q (w 0x3d3403e8f228983 0x115c7f7874306ca 0x28a47d580e10986 0x32b233bc9a71c6e) (w 0x319c6a3836508ae 0x269c2e38677036e 0x38dc0c286990d92 0x1cec3bb8fec8cef)) (q (w 0x1f43e24ad78612 0x38e456b83350ffe 0x1cfc1018fef0e02 0x351c22b84930aea) (w 0x19dc42581b90376 0x1a8434c86c90a72 0x15d671b8009030a 0x6e47f784571a8d))))) (q (q (q (q (w 0x171c71c884b0e02 0x14e471b857500ee 0x226c00481850d92 0x27ec56b45758d32) (w 0x130c2638457192e 0x38dc5148fab01c2 0x31456b45c7934e 0x318a062c4570926)) (q (w 0x1b2429c89a70b8e 0x171e2ba81850d32 0xdbe319836f0d21 0x2436481b91a8e) (w 0x2ae403b85c68cef 0x15d40c286771096 0x23c41b86991136 0x23f415e408f8d42))) (q (q (w 0x1b2426184c70c7a 0x18f46bb82bc8aeb 0x302459284c30016 0x9240de45c78d92) (w 0x3f433bc24b0c7b 0x3f40de473f8aea 0x18cc2638251160e 0x17a4564839b039a)) (q (w 0x143648b23176a 0x1cfc2cf86991512 0x167c34c8d3d1512 0x130a1cdc08f0b8e) (w 0x28a47d580e1018a 0x14e44d38ab900ee 0x38dc35086990d92 0x167e3648fc2818b)))) (q (q (q (w 0x18c4583863511e5 0x1a64062884b0b3e 0xe6c44d81850b8e 0x1a8441b808f0d32) (w 0x316124884a811f 0x3eac37f87411752 0x34c424984c301c2 0xe6e364808f0d32)) (q (w 0x167e0ca818b0f89 0x7ec6c982e91f61 0xe6c54c859f1096 0x11345278a350942) (w 0x23c6988d3d0b52 0x1a6444d86c90d32 0x2ea4425408f9e26 0xe6e7f5880885d3))) (q (q (w 0x23e350808f106d 0x1a646378d5b1fe9 0x1452047cf13011e 0x22cc3b985c78286) (w 0x1fbc1958b6e8c63 0x18d6441884b1132 0x23fa39fc4511f1d 0xb9c2ba48f38e82)) (q (w 0x15d636480fd1f46 0xb2458186ff11e5 0x22643ea88f38286 0x23f643b88211096) (w 0x146bb802913dd 0x179c6c584750982 0x15d442d88fd1646 0x61435086c91512))))))) (q (q (q (q (q (q (w 0xa604781c30d32 0x18c459184571b15 0x130642a85391a42 0x205c3198b071f85) (w 0x130407080e50986 0x1a8436488570fca 0x130634c8a89011e 0x1c243ea81431605)) (q (w 0x21dc4418f7d0f12 0x2c8c1b78d8a8c67 0x18cc34c8a890d92 0x61401481ab0982) (w 0x23c39f85710a72 0x18e447e40298d32 0xdbe47a873f10b6 0x3522260c5750c69))) (q (q (w 0xdbc26085e9176a 0x23c39f8a890a72 0xbac319436f8d32 0x2cdc1a68c8f06e2) (w 0x20643f544c190b6 0x323c59b457598b2 0xa41b784c10aea 0x1a6404785710a72)) (q (w 0xa612586991136 0x220a1b7d02710ad 0x2d247f744c1a032 0x35645be878101c2) (w 0x21dc44a8143084a 0x130444186c910b6 0x18ce04780290a72 0x130c49384570b8d)))) (q (q (q (w 0x1bec2c680e10efe 0x21dc44a84250d92 0x109629c885b1106 0x73401a82ef02dd) (w 0x1fbc3ea8c8f049a 0x6144418193032e 0x226c34c8571084a 0x1a6404780290c66)) (q (w 0x2fba014c6a1106e 0x28ac44c87ef07ea 0x212c2ce84eb09da 0xd601484cb1106) (w 0x3c4a047c7491751 0x66c4044035806a 0x31bc212c84b0fde 0x220c01484ed09d2))) (q (q (w 0x62c4014035806a 0x18ce0c5880889d3 0xd678982490069 0x162c3c4874905d1) (w 0x14e444d85850982 0xd401484cb0d32 0xda2014cf130492 0xa441b40358ee2)) (q (w 0xb344f640298d42 0x18d62bc86ca85d3 0x39445746398052 0xde42b647719caa) (w 0x197c574456d86ee 0x22be01486ca9033 0x23f621387251605 0x212247fc2bf15d9))))) (q (q (q (q (w 0x3ca24fdc8410c22 0x1eb251ac0070172 0xb9c6ef47ad8172 0x1a342e08640949f) (w 0x2b260d98eb29573 0x2bc2178c2f11485 0x220a569c19915a6 0x9040e64ad78332)) (q (w 0x2bf6647897295db 0x16a2583c44b0b51 0x1f32592c44b036e 0x220a59bc841032a) (w 0x3d544414b799eea 0x302612587d497df 0x14e4441885b11fa 0x22bc78985790286))) (q (q (w 0x23d41258f1298b3 0x3dc0934c638af2 0x318c62c40cb8196 0x2fea62cc877115e) (w 0x3ecc3c44bfb86ee 0x2ae655c84c498c7 0x2c1a643c2250399 0x92462c41bb8376)) (q (w 0x91c2ba4b079e26 0x325e1248f1298b3 0x21e2656cc6706d1 0x18d42b84cd18c1e) (w 0x3bbc4314cf98052 0x3466319884a9a07 0x20da68dc2d10fd1 0x4e46cd4b07960e)))) (q (q (q (w 0x1fd440788271a3f 0x15842b28ff09a43 0x33ee1398cfa8ac3 0x27e261ccb811871) (w 0x5b6430816d1ef6 0x131422b80350a29 0x51c005839701f6 0xd629c81310296)) (q (w 0x3ee18f8cfb0639 0xd407d83471e95 0xa42e985df02da 0x1cfc7a68a8902be) (w 0x163201accf90ac2 0xb24213816da046 0x177e44c87d51042 0xd426590231f15))) (q (q (w 0x212c44185df1e9a 0x33e42b08b070a72 0x28cc1068e28806b 0x2e4c07f80fd0016) (w 0x9dc0f08d29057a 0x2c8c0148b07006a 0x92c67c85610e7e 0xd412588f4806b)) (q (w 0xd643b8cf90ac2 0x15860f281011499 0x37845eb805d1bb9 0x92401a8ff48bbf) (w 0x2e046ee8c38806b 0xd601a8f128e7f 0x17424fcc1d91e11 0x7321cbc39703c6)))))) (q (q (q (q (q (w 0x249418e4a339ad6 0x37140ee82b69703 0x6545814c3984ee 0x2f6452f8e2a99f3) (w 0x1f2224fc493093e 0x3ac36c4cfb80fa 0x5f43ab807f0102 0x4e426d84dd193e)) (q (w 0xda43a088830dfe 0xf5c1f783f5163a 0x3ac21040818592 0x327c211858d01de) (w 0x1d1c37f878502fa 0x220c1b481390e82 0x14e4040856f0906 0x212c44c88090592))) (q (q (w 0x20642d863917de 0x95e21382570f9d 0x1e14245858d0506 0x1d143a387a1117e) (w 0x137426d83690e96 0xfd43118b1d0ba6 0x108629c83d707de 0x1d1c3c282570b19)) (q (w 0x247c1b4827310e6 0x21cc16484210ade 0x216c040887d108a 0xa4312853917de) (w 0x18e458380350d4e 0x22548118d588103 0x212c44c82c91106 0x14e4040885b17de)))) (q (q (q (w 0x3802040c8210c72 0x3db40e682070452 0xe5c70485dd0bca 0x3fd41a5873f03c6) (w 0x20401a88af16aa 0x220a040c029160e 0x3db44b942578b1a 0x2c1c04083410492)) (q (w 0x127a040c8af006a 0x27e42d844218932 0x297c25884b70c82 0x331c1a28349039a) (w 0x15e432d80290842 0xd241148d368843 0x13cc78d8a5f039a 0x196c58388af0842))) (q (q (w 0x332a210c0350102 0x15e449e8f410206 0x2ae47a081028847 0x2fec6638a410926) (w 0x32c40848c9b0846 0x1a3452f82eb05e6 0x39041fa8b7712e2 0xa421082490682)) (q (w 0xd4040865b160e 0x1a342f3845e8213 0x15ac32d834b16ee 0x2c1c040810916aa) (w 0x2102040c0350052 0x1ed46f041099362 0x26ec5558a4717ae 0x2f5c02e8de08843))))) (q (q (q (q (w 0x40545938a4c8847 0x16c4210448383c2 0x2c1c01a80290906 0x34a42ef44218102) (w 0x2c1c13b84210696 0x108604080350052 0xd141a48c390399 0x11d42b0800b0846)) (q (w 0xae2211c65b1cce 0x108c2d844839b5a 0x2042108b0719d2 0x2182014c029006a) (w 0xff456640359422 0x100c2c64081880e 0x249c384877f02fe 0x20604085170ef2))) (q (q (w 0x27521fecd890579 0x32dc15e82bf04ba 0x94706442183c2 0x122e11289b28847) (w 0x145a24fcc531461 0x175c5ef44b18ee6 0x15862bb84eb087e 0x15ae3b680771f9d)) (q (w 0x37f2241c4830c8d 0x20640e6456f805e 0x1a5432f89d68baf 0x33ac2f382290d1a) (w 0x18e65cd84ae8bcb 0x35d4565800519c1 0x1ed64ac84ae8c8f 0x292c49e8a310bc9)))) (q (q (q (w 0x391a2f2c55f0ac6 0x144a40cc17d1166 0x1f40c048af8786 0x26ce5d7889a923f) (w 0x34324ddc3cb126d 0xa646f649d58d3a 0x5ca508cae91e66 0x16cc56f4a4180d6)) (q (w 0x2aae14c82f6948f 0x2ae62ed81f11a45 0x924566c1f905ed 0x11147ab4adf8532) (w 0x2e6e4568ba6960f 0x36143484bfb91e2 0x3b9465e4c3985b6 0x2ddc6d04cc7826e))) (q (q (w 0x9b61368e169997 0x31824dcc0ff1371 0x2f8a630c5810202 0x2f8e34a86910bce) (w 0x28d651a85810985 0x37ea674c09504b5 0x53c6fb4d0d84ea 0x34be0fc8ec09a4f)) (q (w 0x34c616d8d851d09 0x34f600280090209 0x2ae24380ab0e99 0x123624680a10e99) (w 0x2ba26a3c4731539 0x8a45804d6f8cce 0x36162c08f309aef 0x38c08880a102f9)))))))))) (q (q (q (q (q (q (q (w 0x38e6bc8fc28143 0x2aa6bcc0851e91 0x2a142d54d898032 0xa644ec4d8b836e) (w 0x368661888449b27 0x37526d9c4571ccd 0x2dc1904dc19df2 0x63c3f1427584ea)) (q (w 0x10726eec7cb1baf 0x1d40314ded939a 0x77c4c340758832 0x34326fdc2bb0572) (w 0x257451d4d0d868e 0x36ca4aece070c9a 0x7842e84db38c96 0x380621f8d769bfb))) (q (q (w 0x2f5c15c821f16fd 0x1a8413b8a4d06ea 0x38163268a3a96ff 0x160a703c2d90571) (w 0x1ed40c14e0982a2 0xaac68584ae9c1b 0x2202685c6dd12ae 0xe0e1bf83830b9e)) (q (w 0x2ab267bc5e919ed 0x38a61318e0f826e 0x1a52715c2631559 0x17a45df868d15be) (w 0x16442cb849e95bf 0x30ca24fc6c915be 0x117428c4adf8ed6 0x19a475e8690977f)))) (q (q (q (w 0x272c6644e418d92 0x127c27f85889397 0x390e3b98518893f 0x391e02c83d51fc1) (w 0x3f6a729c6670d19 0x39be348829514be 0x1b1a66eccdd1581 0x187434386c10c8e)) (q (w 0x2f7a323c5e70bb6 0x2b045bb8ce718b6 0x316e1dd868e8d0f 0xc2273fc0091939) (w 0x330a10cc219042e 0x158c6154cc398ce 0x3b7634c8f1c9d03 0x4c4255895902f9))) (q (q (w 0xfac5e8853508ae 0x1e563ca8eb897a3 0x145275cc55110ed 0x4c43168b4d969a) (w 0x1f43ea4ee184ba 0x2eee2ff8bba9dcb 0x291e2f48997148d 0x186c0e686690d19)) (q (w 0x50c72188f08c37 0x3b0e6b78ec29ddf 0x216c4fa8d770399 0x2ba46b78a470cd2) (w 0x17fc0fc8bc09adf 0x2f0631186950d1a 0x357277bc23f1e0e 0x3c1e77b8bc10c3a))))) (q (q (q (q (w 0x38b2784c61d1781 0x1dc4f74e2d8aaa 0x1d0437f8e391976 0x109441b884b06d2) (w 0x79c78486c716aa 0x3c6c2f4864706e6 0xa5471682db057e 0x179c77b86690d22)) (q (w 0x39020f3cf071782 0x2f0477b81e70c3a 0x1e1412b41e79ade 0x321c6a642578e8e) (w 0x297c3488abb1d7a 0x10ec36489f50cce 0x1a404f8aa88c8f 0x594578801500f2))) (q (q (w 0x20cc40c8c9f02ce 0x21cc40287d1136e 0x1bdc3c2858d172a 0x1d0c3a386ff124e) (w 0x23d442583650e82 0x10ec20f8b450646 0x79c221843f086a 0x186e2ff861a813f)) (q (w 0x79c30d8bc5013d 0xafc7a189f4813f 0x212a04fc1e7013e 0x20dc666861b9e5a) (w 0x1a743488257057e 0x17fc4fa8d4d0cce 0x10fc47a843b083e 0x31fa12bc1cd0886)))) (q (q (q (w 0x10ec4fa8b550cce 0x79c04f82571553 0x27d43338a5e813f 0x20c204fc1e7013e) (w 0xa5434842579032 0x3eac12b46678cd2 0x95c55d8d5c84af 0x16343c487090cd2)) (q (w 0x288c3f34abb883e 0x2aec4414a2381c2 0x124c17682db1446 0x2aa47168c7f0d22) (w 0x27c33489f50cce 0x110c21f88f50876 0x1dc204fc1e70c8e 0x211c40e87eb136e))) (q (q (w 0xa5452f8c868c8f 0x14e475a8c7f0d22 0x336a04fc1e7013e 0x27c42d41e7800a) (w 0x1dc60c887708ccf 0x3c4a4dbc57b10b5 0x31bc2d54a238af6 0x24064808e669553)) (q (w 0x12aa55dcf4d1081 0x2ab25a2c4d901ce 0x1d741024bc184ba 0x1341ed83c98792) (w 0xc1c2e385190426 0x1e7437087770616 0xf6e0a1862f0f3e 0x299a3aec263102d)))))) (q (q (q (q (q (w 0xd9445e879d8322 0x64436487490e12 0x2f160c587fe917b 0x1dc07381910211) (w 0xb9c4d188410fca 0x3412084c2bf05c2 0x384c4984c7f8d92 0x15dc43b493184ee)) (q (w 0xa7414786449977 0x39c48f428f8d92 0x240c0824ccd8fba 0x2f5e3508bd699b7) (w 0x13de6cb8c6f09ed 0x2ada682c69d0d89 0x93452b4ab785de 0x37e25080de9a9b))) (q (q (w 0x3d4a250c2951ba5 0x2aac34a4d5d85d6 0x14a423d4aab8d1a 0xc743248a91017e) (w 0x190e35082730c86 0x3282548c2931ec1 0x10f420c841b0796 0x365e060827e9adf)) (q (w 0x2c926e9c42f0b19 0x2c9649e84fd89fa 0x15fc5f44e419d46 0x3ad60f18ef897d3) (w 0x230a27bc1ad09ed 0x3cca461c6230ba6 0x106a62bce8518ae 0x350c3224ef7846a)))) (q (q (q (w 0x1a840e4827301f6 0x2fc23d4d439a7e 0x3322783c4930a42 0x3cc6768e270cf6) (w 0x1e6c4ab87790e52 0x2cf2784c45d0eea 0x28e42d24b3d8922 0x23b647688449e3b)) (q (w 0x1d5e26684cf0ead 0xdc2794c5791989 0x28ac5094f2d9a6a 0x163c4b48c309e63) (w 0x1934595496989a6 0x10ac216896e9657 0x106c1d78c049e83 0x3c9c28b4f478832))) (q (q (w 0x3c9e29c855110f2 0x7327a4c701131a 0x14ca7a9c29d05e2 0xea0aac52f02aa) (w 0x7cc048801f0242 0x1a541e085cf0836 0x13ec2f0838b0b52 0x2d2428a401f8af6)) (q (w 0x2460c587b28077 0x2112090cccf1345 0x397c41b43c189d2 0x2247a38e8889d3) (w 0x11042d3857b0882 0x150c404452f8af6 0xb244154b499136 0xf044764e5f907a))))) (q (q (q (q (w 0xcec56248ed9062 0x50c41c4f55839a 0x189c2554f5790f2 0x1c0c45f89570d02) (w 0x13640728aad1b36 0xb7616e8c009ec3 0x389a7bac92b1fcd 0x3a47c5c4ad12aa)) (q (w 0x60a7d1c4d91f1f 0x3e9e7f381371256 0x3ec6713894f174d 0x12b4257848508c9) (w 0x3ece20484ac890b 0x7127e7c7b502f9 0x2dc5f54fdb864a 0x113e4cd844e97d7))) (q (q (w 0x31124cdc0f91d7d 0x288275fc2c70322 0x4960928129077a 0x2ff21dec7651669) (w 0x2162510c0f30f6a 0x35aa7f3c08b048a 0x3f9e13b8fe70b66 0x315e0458c571e25)) (q (w 0x17b41bc83bb1c15 0x382e13582771c46 0x3f9c62b8d49055e 0x315e157826b04ee) (w 0x8e27f3c26b1a95 0x12aa7f5c6cb062a 0x9147644c299852 0x16cc699833d1fdb)))) (q (q (q (w 0x261c13582770846 0x2c5c0d88ec49fdf 0x117443b4ec598de 0x24d46268c429fe3) (w 0x56c62688d8a00b 0x36866d0884291b3 0x40265bb8ba10209 0x270a6fbc14b1bed)) (q (w 0x22122d0c41b0b42 0x3fc43164fad9f5a 0x403e7f38f129fe3 0x382a808c49508fd) (w 0x388c62b89a303fa 0x3f9c157826b04ee 0x174262bcfef041a 0x3d0a25fcd07097e))) (q (q (w 0x52c5204e0b89ea 0x3d0e0c28bef11ea 0x4012677ccef108d 0x1c447f750058af6) (w 0x3cea388c69d0566 0x1c44186830f1dd2 0xc3662b8fef201e 0x1c4617285e91c45)) (q (w 0x1c4415d8e1d1d75 0x9ac13b81cd05ca 0x29ac7324711861a 0xa4c70c900094d7) (w 0x315e36486c11d7a 0x1b2470f8e210051 0x90462b896c9c3b 0x190428d8b1298af))))))) (q (q (q (w 0x2bb2320c6c914b6 0x315e62b8353069e 0xb5c15b82491521 0x7847644a918d92) (w 0x9040e682491522 0x3886307882c9523 0x8a45484e659072 0x39c4594a9198ae)) (q (w 0x1f6262bc57f10fa 0x4dc0c688fd048e 0x21f42bf88610a92 0x1f40738ed89d77) (w 0x1f643fa8f85084e 0x36dc0c281af0356 0x21844378ebb101e 0x3aee43e857f0afa))) (q (q (w 0x21bc6be8a6118ad 0x50c47e88610b02 0x6bc0d587d90fea 0x3aec29f8db7030a) (w 0x2a444538a6b107a 0x10ac22c875a94c3 0x29bc3188a63074a 0xfc43780e116fa)) (q (w 0xb7c7b485810572 0x23f40df825d10c2 0x203c09d853f1f52 0x2a444538ebb14c2) (w 0x1f640c28a6b107a 0x7f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,218254266155014),(13,846849518089030855946956030024),(15,9187519003930297753801),(16,900812294585450633),(17,900812295659192457),(20,1094496220117393614),(24,74961887318280646809296993),(26,9298276038911934242894),(29,856721610538433558381347954714),(31,5030592246247949826477353662873697),(32,563003283695091741),(37,2332729673507802052770283804803104),(44,999913480378474635),(55,76472675437228434505547921),(58,328069091987626677916016112658617287688331),(64,3579082731498452025370),(71,1950127362490720288),(72,1441187618846343197),(79,76473745654660274002067534),(80,86448526675474819022266387),(82,133056410730662),(84,34456525915544701768908806),(85,28110587807869520008265734),(87,534854176828936409132123234440),(88,9335052420824926757018),(94,1126033512673271955),(98,1974336),(101,65289927079803932852248712),(110,465519862336850895076083253388),(111,995394484165582994),(113,1044957173837734071),(125,9224466514930870583450),(131,117659959230615),(132,616563962631093946650725113934),(138,69521425946094034700296326),(142,604180330333784201347477020825),(143,76473487377727441545355410),(144,1040455771018838151),(146,66800678634040638034854036),(162,27202970889757340920266758),(170,619037123143232545580559597714),(172,119859250954395),(173,123709286916303),(181,8228243255208392794269),(182,3579082725450198745120),(183,66801121396443998319747208),(208,4612122915974116999197),(209,12987016787981636935697),(211,864776900026572833),(221,8302034751047320739985),(226,222104838832168),(243,67103426701385342901141639),(247,931039717331005828323848421448),(250,7969817691493806317718),(253,8302034751046783672473),(268,1414190210337841178),(277,41875144472763757057525538908229812372),(299,10552519497145680920598),(300,16174817296),(307,36272091640008663909163026),(310,968375087236817043),(314,9224214310601817776275),(318,73450582456316567458594962),(320,8892330559207405863110),(325,14020088496554242416693),(327,1094497319091937461),(338,11437499272096421175334),(342,75564800543960885636735110),(346,9150621010532305518689),(359,1441218405574451232),(366,9298280515572252205216),(372,571996609764109550677863374870),(376,136903694753961),(381,1116998273120780440),(382,74960522106096258303393944),(383,75566792796825545340256426),(390,1121499123834839191),(412,14905532195049333653533),(414,127008761110697),(424,12953559197),(428,1139533315029967005),(431,76169447916704787734986908),(437,127006546567351),(439,1008919579114192929),(441,972895730972352647),(442,1094477526070542490),(449,70125962426643834552836167),(454,539804728908916651923290013831),(459,127008761372807),(461,10470228001),(478,15237447501882203758617),(480,981890282352754721),(482,27506272503543844001349638),(483,999901932754788494),(484,2878034390305009393674),(488,121510666289355),(489,5071201630995395356439648268337290),(493,34760233285631687147348018),(497,25390430908734917042307085),(507,995390085313699978),(510,968374537145335946),(520,544759813907237043329574289551),(528,571983612040409045366091284506),(529,100616723685511),(530,105563586494497),(536,1139543209560989868),(539,549711271611549216140074008714),(542,116562259992721),(547,123709286916241),(551,4868328015543697124120356732862621),(552,1008923428546789520),(553,72543851211627149206864016),(554,594278926894230729243063615630),(559,1139548161054736572),(561,126457663143994),(571,8892330563055696093323),(577,604188189753717388217981264050),(578,846853145309220564801958363154),(581,1004405532852011147),(582,28110329535413350150782982),(591,9335174030110500839593),(592,136904768463029),(600,1292583676697722906),(601,977399330801049742),(607,69823805015482129299202182),(608,15033958433),(624,36271058496239748084465688),(628,1441290432110084152),(632,119311441690777),(635,1085491220153868441),(638,1013431975439179921),(641,1117015867454570701),(644,9150593986187239162008),(655,66801232157986431163744398),(658,14832722075),(663,123708950970513),(667,47152719195987748139311136),(677,37480131907820816024797212),(682,139103053766856),(688,75264524637605818181296335),(692,1059731987518848873676346228762),(693,188575840993302),(694,1135030266232520905),(695,109413756493959),(696,1135030266232520860),(697,12987016787981636993041),(698,123155504037921),(708,1121528812863299737),(719,85771571175457),(720,594278322246790425846043771022),(731,76473708761179823164465352),(734,999919526081773703),(739,1558296054712647739),(746,1094498968963309715),(747,75264598474125007253766312),(751,75566829690313692826280070),(754,9335174031211086225629),(757,5132066197314019215469570044534936),(762,37783101318056363772248104),(763,157240564908054),(781,105563585749051),(783,1941713),(792,3394610782212584636438),(793,10469515297),(794,16779059415),(796,12618608822165887901718),(798,1085456031352553616),(800,9003105606939493245142),(801,8966135555948537143477),(803,4543799551110257259754182165364768),(807,13872496542212319518776),(808,932347389729128583),(811,103916131229862),(812,7504798598752878630140239046606888),(819,9335174030109896605774),(825,74962440810696296556298390),(827,132501956952216),(835,616563660990083490834089107660),(852,8357145076113027251948350610014240),(859,9664208929),(870,213856219643910),(871,69521425946094037854437510),(872,216055242899462),(873,213308745809960),(874,220457719136328),(875,222652312666118),(876,224851335921670),(877,224853617901608),(878,3449143),(879,3514655),(880,3547451),(881,76473450457220447221768399),(885,3350805),(887,3449113),(888,3514649),(889,3547417),(890,102816619585650),(891,3416349),(893,37782510941179011878092822),(894,3547421),(895,3383583),(899,1121530462063755417),(900,3547423),(901,3187043),(902,36270136028414079079350296),(903,37222846517228019213326997614924824720),(904,9298280512273448853676),(906,1819510327235371014),(907,234211372765085706),(908,3350827),(909,3186995),(910,12214525975),(911,136901546647641),(912,3383607),(914,1292586425543950368),(916,3547447),(918,1121496924475826326),(921,3350841),(922,3383611),(923,3416379),(926,13872496542762679066649),(927,9224466514930870493318),(932,3547457),(933,222656742391880),(934,3099395317538511470598),(935,67103279131938002254094475),(936,436897547668373521),(937,869296444452176025),(938,436896997308579865),(939,1837521980254511180),(941,3099404326940615180298),(942,7600878276727670267955),(943,3481935),(944,36573363643530361193046038),(946,3383639),(948,284755528881373903497283764246),(949,3514711),(951,1288112512663248928),(952,292766964819116057),(953,2842911),(955,3514715),(957,614091105752682590642139422918),(958,8377184874557362683904043621482583),(962,3514721),(963,76171477306276165937881288),(965,927825091357057057),(967,33853944681715447718035462),(968,940872213068901044927098134600),(970,9335137992517187469472),(971,3383667),(972,3416435),(973,3449203),(974,1288077326546059289),(977,8892344075504718160017),(978,11585118278274758623261),(980,37783396492999085485949016),(981,36574286124867380446691360),(982,102266997989527),(985,11806208973589243494429),(986,1292580927314640918),(988,3416445),(989,4464634531228745654297),(992,79172421296209),(1011,117659959230487),(1036,10552375365460568571926),(1068,16108011726),(1075,846824135148410040490903928854),(1091,1139544311555596466),(1095,963868736749756550),(1108,14832836817),(1109,999912930287362190),(1110,2629919),(1111,1558357077675171922),(1112,1396163716999209010),(1113,1288079525166710806),(1114,708176663915671775896394014742),(1115,999912930488696977),(1116,238048629948448),(1117,157784281120800),(1118,1072123478535466805773294043161),(1119,3449209),(1120,3088705),(1121,596758433233301089616807788576),(1122,4464503924086947323918),(1123,76473708765689470978318541),(1124,1585320401054597185),(1125,2892063),(1126,194073399132182),(1127,3088695),(1128,8855473062466563088465),(1129,1126002723126460555),(1130,1117024664621293736),(1131,9150666051479267770566),(1132,76473745650164372164190415),(1133,111610229284998),(1134,41543283768542825911450101554345574560),(1135,8191331766408306016398),(1136,119860392173706),(1137,954876934080757899),(1138,828762947018965130),(1139,10551947485560669921312),(1140,86441775180671684853588023),(1141,999913480377655311),(1142,96722109214379864847237176),(1143,55617339620467223978008608),(1144,1288079525166710798),(1145,2535600809451943139582806895886353),(1146,123158188392481),(1147,1094477525801844870),(1148,8302034746099316695182),(1149,11437526296992653131814),(1151,114857140314784724117061689),(1152,623996742166720263963106812087),(1153,116010826260627),(1154,1288082823433101326),(1155,8486488679886492393677),(1156,2629947),(1157,37782510824073876493189162),(1158,1040449725315334286),(1159,9224385467178196115610),(1160,127558852821175),(1161,292766963275579406),(1162,102815814008966),(1163,1139548159443640499),(1164,37783211944482009621430304),(1165,1139513522008596634),(1166,2892097),(1167,1288072926284922897),(1168,37782916774043986845720608),(1169,209461327659040),(1170,102814874558598),(1171,3383643),(1172,29319845736440270149992480),(1173,2580767),(1174,4612208486017445404701),(1175,3579082725450198769693),(1176,8965959894120512315530),(1177,8302034752697594929312),(1178,1139534415280070816),(1179,1040449725382910154),(1180,986406530055225478),(1181,1139534414675706009),(1182,139103322218696),(1183,1139548159443697837),(1184,1139548159443738797),(1185,106115288629401),(1186,76472638732920062094139546),(1187,73450766923757856256327884),(1188,8302034753246746378393),(1189,36574286156372784414244886),(1190,309521584070535900715876286496),(1191,2629943),(1192,2398324448454615703574),(1193,1032517555239932545706618224699),(1194,2810167),(1195,3449175),(1196,2810143),(1197,3247018808625516986390),(1198,309521584070549423609117614102),(1199,2547999),(1200,1292563332980850710),(1201,127005875388566),(1202,119310837670039),(1203,9150593984536427307062),(1204,284755528844462396549617623062),(1205,9150593972441799458873),(1206,12953485480),(1207,213310893555784),(1208,1139547611231617208),(1209,1581236),(1210,1126006022265520301),(1211,106115557187752),(1212,1004406083547447435),(1213,56826413423925238221193362),(1214,3579082729848245288992),(1215,8191291231262612177035),(1216,37783211921949166198521888),(1217,34758831188952051053969430),(1218,986402131471908998),(1219,842273747645841542),(1220,16980361435),(1221,16779059407),(1222,3416411),(1223,2842967),(1224,34760011924706101771681818),(1225,12765664863547799822362),(1226,138551418126448),(1227,1139547611231748312),(1228,100617394946215),(1229,100615582834826),(1230,3247018808625516978190),(1231,1292661194280861752),(1232,127558852591799),(1233,127005875323022),(1234,10551947485560401297437),(1235,1134992872366907451),(1236,8929061886975671803965),(1237,102815478431883),(1238,9261130318940826394688),(1239,138548934615101),(1240,292764764252323854),(1241,1121517266045149308),(1242,116560246309013),(1243,15101321294),(1244,8191327264458348617875),(1245,8523382168583667310797),(1246,1966183),(1247,1035930179346415643),(1248,9224241334399477915815),(1249,594278926894212714844285698190),(1250,1135030266030686301),(1251,1080987070167130256),(1252,8523395675534191108231),(1253,287236849089221411937397956634),(1254,67103426701384793145327754),(1255,986406530055766216),(1256,3039543),(1257,1126002723596443802),(1258,76473487157030168680571050),(1259,12416614572),(1260,842274847224807566),(1261,1135043461982617789),(1262,16174710956),(1263,1441218405574565920),(1264,1670866251771428886),(1265,455616342022563348727372857480),(1266,105561236906039),(1267,136352327213111),(1268,8191291231259122057351),(1269,13651153631026661179442),(1270,571996609764109550677930729494),(1271,102265722617994),(1272,1116998270905163831),(1273,4611978784841578840090),(1274,132505379938511),(1275,619043167846117597221704130699),(1276,136904701427881),(1277,126457663193152),(1278,9529810983),(1279,1139548159443116093),(1280,968387732693991562),(1281,1139548160517701813),(1282,76473782579687914410311892),(1283,11585073225236054728730),(1284,1103514963975757970),(1285,1103514961828012178),(1286,1085497268072218825),(1287,76473708765686720051503284),(1288,76171514204273961841918163),(1289,1085491220020134095),(1290,9335178535359059861691),(1291,1085494518890602715),(1292,83568722632727),(1293,9261351022820090159312),(1294,1040449725315760270),(1295,1013431426891849943),(1296,3210102802481504583694),(1297,16107970783),(1298,1085485721589465289),(1299,1080969475833266320),(1300,1292601816894627872),(1301,123709622509772),(1302,864795044787683484),(1303,968387729405624455),(1304,136904298930380),(1305,1121523315976339628),(1306,569517707998579934009062768787),(1307,623997044361407791259610415304),(1308,123709890977992),(1309,13872496542762007986201),(1310,9335178535360402260177),(1311,76473782584190413452181704),(1312,66496823744058005491163275),(1313,136903694680233),(1314,1085491219147604166),(1315,9335174030110903435433),(1316,66801195268999683409158331),(1317,132506252378321),(1318,1094477526070509718),(1319,1121514516997619865),(1320,74961702850856956909060248),(1321,626473226671365895974800777425),(1322,8302021239699354034383),(1323,869289297358069913),(1324,8191286722711960797323),(1325,1126033512673812693),(1326,1139544861244612796),(1327,136905573990569),(1328,614085967559564187802142703713),(1329,436899197539819542),(1330,1094495120403939478),(1331,1288077324331466777),(1332,1094498968359362743),(1333,122608500039863),(1334,828762948898070675),(1335,3394610777814538125334),(1336,27506161805062804009533446),(1337,1292566082363932698),(1338,9187491980683735875734),(1339,75566055071195379099353292),(1340,2066283061724913516558),(1341,76171477315259724081848489),(1342,76473708761179823231574216),(1343,138554371711148),(1344,29319698144468883111936022),(1345,1139516820946133145),(1346,123709622419609),(1347,1855549571292463129),(1348,1135039612819579088),(1349,1126034609567867050),(1350,1292586425275514912),(1351,3579064711049474424846),(1352,139103187771575),(1353,1288061931168702486),(1354,8523377664984039940300),(1355,16309272763),(1356,85772108693537),(1357,1139547611231781084),(1358,1040449725517127830),(1359,12765709902292852490266),(1360,11409891470),(1361,999913480378343563),(1362,1562802403186245664),(1363,29319845736440270149648410),(1364,8302007725051442626717),(1365,75264192533143952200892568),(1366,3209985700644520198170),(1367,3579064711049474424854),(1368,3247018808627060539418),(1369,1085494518957400233),(1370,12987052816778052313120),(1371,869297543762387097),(1372,9261387053816064991401),(1373,9150512907648506642489),(1374,134702590951592),(1375,999913480378728583),(1376,8191336267808910180550),(1377,1085491219147604103),(1378,1013416031648391321),(1379,1544764912113598486),(1380,9187491980683265974429),(1381,69521425946094587946287304),(1382,864792845495992472),(1383,12987485177736650776608),(1384,1121520017039089872),(1385,29319845736435871566536763),(1386,1288077325875019802),(1387,15032918049),(1388,37481017459623294560436276),(1389,12282306710),(1390,100615448084504),(1391,15827824379233628250182),(1392,8929264587446643253417),(1393,1121523315976364201),(1394,8560329705974331457736),(1395,127008761307271),(1396,1121530463808970968),(1397,8966158070098450620623),(1398,12953485484),(1399,9224493566766748197045),(1400,1558296054712582203),(1401,8302021240799134081227),(1402,1121530461929537689),(1403,10200997911),(1404,73752592536779443454320793),(1405,9224241334399142174874),(1406,12953297049),(1407,1040450275608510671),(1408,1121528814205984976),(1409,1288072926284955665),(1410,101167352135815),(1411,9335174030110903509197),(1412,1135039612819472588),(1413,66497229585940075653529739),(1414,9187573055923462799573),(1415,5050916748228279694518374927663136),(1416,981904030141407383),(1417,75566866831521262576779476),(1418,1013430876330533009),(1419,1013431975707648145),(1420,226503757889568),(1421,1040449725517127703),(1422,596758433233301074223644999712),(1423,8458383848191200402402953375744026),(1424,1288079527045734425),(1425,9298280541963484373200),(1426,9335065933273814474897),(1427,118209782145162),(1428,9187573055923462873301),(1429,37783396492986989851140125),(1430,1292583676697788442),(1431,569519521350406864456052703371),(1432,37783396492986988710068253),(1433,9335178535359059812509),(1434,12618009843415447429145),(1435,927847086018904097),(1436,6957492967278382196123699555794976),(1437,13651113095330674655303),(1438,619038029837597260402543673548),(1439,1288077323928805393),(1440,1292599617871151129),(1441,869298643475431581),(1442,1540297598853333017),(1443,75264524642109967228846280),(1444,138548934844507),(1445,1558314196654506013),(1446,1670886045396910106),(1447,544757697290793403921059741836),(1448,136349642858551),(1449,127008760471591),(1450,139103053611165),(1451,73148203422957272563351750),(1452,1085494518957547718),(1453,1085494518957662409),(1454,132506990485703),(1455,7626493056676983223126425174900808),(1456,1135039612819472525),(1457,1040432130579177622),(1458,1135039612752363721),(1459,130305953980587),(1460,1094475326778867880),(1461,116009685147786),(1462,12953485457),(1463,4464548965583463874585),(1464,8523391177432659263695),(1465,127008761258150),(1466,9187568539678377894089),(1467,136903762043084),(1468,123158188458017),(1469,75566792792319196128297106),(1470,3579082725447983906838),(1471,1094477526070411414),(1472,9224218816401005322374),(1473,968358042658750598),(1474,118207768879242),(1475,8302034746649475285145),(1476,8892344075504718610592),(1477,6369280803736230665563365718851643),(1478,9335065932723656450247),(1479,74962330121229603585056975),(1480,5071201630995432272450195763609804),(1481,1094477526137757862),(1482,139100906021032),(1483,121510733349021),(1484,8929061901822569136274),(1485,10588994084000791724064),(1486,1121523315976560841),(1487,75264524642109967430238414),(1488,136903761952921),(1489,76171514204273961841959128),(1490,9298280542513911234761),(1491,11806479192865622130720),(1492,1441220604597854240),(1493,1139547610493149365),(1494,9335178535359059812533),(1495,1139547609687875765),(1496,436896997980028953),(1497,842273746773524627),(1498,1121529912375042229),(1499,8228090130622240235674),(1500,623997044361322215168565248160),(1501,9335178533709792256157),(1502,1121498024323219628),(1503,12765664862997775466522),(1504,6604326222345617539098),(1505,113809252540554),(1506,927827290380312609),(1507,37782510945687009954848800),(1508,1117024664487215287),(1509,5050916748228279694518374927654944),(1510,9335178535360200933549),(1511,10551947470167238508569),(1512,41543182349066562917519283384880463894),(1513,9224358438986180673678),(1514,1121530462130856089),(1515,1094478076094898330),(1516,1121529911972421813),(1517,76473782579687914745594029),(1518,1044962122311327951),(1519,69521425959608685430431946),(1520,75566792963476325886714061),(1521,9187564034978970435768),(1522,932325396946477190),(1523,1139547611365736648),(1524,75566792940958327749861581),(1525,1126003273486229651),(1526,279803768429039435723697618954),(1527,123158188490785),(1528,1126034609567867034),(1529,75566055066682432951656587),(1530,93696068076206599713513494),(1531,8302034752697594937544),(1532,14020088512500852293692),(1533,37782289463144991978422286),(1534,1288077325875019790),(1535,999912926259847243),(1536,1121502422705299616),(1537,36272091640008665385730100),(1538,121510599155912),(1539,72544146395566073112510632),(1540,1974288),(1541,9224493566767822184658),(1542,1135039612819472587),(1543,9187564043225576104141),(1544,9298280541962209190092),(1545,9298244502719494168718),(1546,1094477525197996179),(1547,121510196502728),(1548,8302034753246746378385),(1549,12987052816778589241376),(1550,1040455772629557383),(1551,1044962121035997319),(1552,1089990971155439762),(1553,8523368657784717525126),(1554,1040449725315375251),(1555,9150666051479267909830),(1556,35063091916325800731099158),(1557,76473782579687914745856205),(1558,1121523315305160857),(1559,130306356682952),(1560,12618090910408166268950),(1561,12618090910408166268998),(1562,5030594721826719419175362844950680),(1563,999918978607997129),(1564,1121515066753458342),(1565,34760011924705551143452694),(1566,1288077324331458574),(1567,16980361403),(1568,1139547609419415733),(1569,9335174021314206367904),(1570,2066283061724913541134),(1571,9335178534809304006837),(1572,8892375600151817486536),(1573,1121528813870399686),(1574,1121520016837714127),(1575,1121523315305357481),(1576,9335137992516986142927),(1577,626473226929692370600772370637),(1578,1139548161054310573),(1580,123158255566881),(1581,1121530462198112440),(1582,111611974123661),(1583,12765561280206010277917),(1584,972895730905047175),(1585,1589803657770450970),(1586,563003285641371677),(1587,1116992773347090489),(1588,851283145454321821),(1589,103916399558813),(1590,224854087524358),(1591,123709890822301),(1592,8302034751047790559389),(1593,1126002723327918234),(1594,1855518784564232221),(1595,29319808829438023770046493),(1596,1126033512673779925),(1597,3579078226249557434385),(1598,131955221250102),(1599,1004405533187612826),(1600,999912930287337611),(1601,981904030141407378),(1602,1035927981263011974),(1603,12685050024),(1604,127558852821161),(1605,8486344547101800751238),(1606,7121253952754260574241),(1607,106115020071065),(1608,1094478076094660755),(1609,8117409665079062012051),(1610,869295345544462493),(1611,1687745),(1612,1121529913046163637),(1613,1126003273486385299),(1614,544755278406032920444406988938),(1615,1288079523354746894),(1616,1040448076048335047),(1617,10403111055),(1618,9335052420824927109274),(1619,534854175943384603354314457224),(1620,13892731023),(1621,8191327264457341853834),(1622,11807033199947460124704),(1623,98416425255046),(1624,130304208887976),(1625,1094498968963571890),(1626,9224462010781151740043),(1627,127005942538390),(1628,67103463608387038451679386),(1629,15101321306),(1630,1441187618846122001),(1631,1040450824424702118),(1632,1040455773166624934),(1633,1116998272919207993),(1634,16980533470),(1635,2398342459554388910094),(1636,111829918476942290041921591),(1637,9187446934790850674869),(1638,708148856186404542788254531601),(1639,127008760782983),(1640,131956025802831),(1641,1121528813870399654),(1642,68010268703105896915665053),(1643,8302034751047723122845),(1644,9187518998980616093849),(1645,64685316704144713229459590),(1646,5132021626032291166052654465540300),(1647,75263934305763913543311520),(1648,121510666264714),(1649,1859699),(1650,576949579732933302138698842246),(1651,1035947225669755014),(1652,8855378513267365576845),(1653,1121528814205796553),(1654,1540279456911474743),(1655,8265006121920630620221),(1656,3209985700644520198158),(1657,927843788289327131),(1658,12987070831177165439005),(1659,136905574195369),(1660,1288072928499548177),(1661,837748700830187535),(1662,9224218816399394619526),(1663,133055739748507),(1664,100617260572807),(1665,9298086840439994327101),(1666,1139540462862303419),(1667,8523413693231168536710),(1668,1126002723596443818),(1669,1042415336882693115867868577814),(1670,6899906537418346700947),(1671,995415378779332754),(1672,137451504246938),(1673,1126002723260792986),(1674,136901614207129),(1675,1080977166776803345),(1676,12886179873),(1677,8043465029807218630713),(1678,6899906536868456636566),(1679,1288079524898250777),(1680,86447346507247450219020379),(1681,1130531065322496166),(1682,8265123232005697019962),(1683,75565944242092355244851357),(1684,118209782366343),(1685,9187577554024525258919),(1686,1121530463204679852),(1687,133053390708905),(1688,9187564043223428407462),(1689,12080996520),(1690,12416614571),(1691,1139547611231781052),(1692,56826413423925238221193367),(1693,869297544769216672),(1694,117657945956491),(1695,1099011912359174291),(1696,9335151511560124850348),(1697,73753441109525380510212277),(1698,1013432525933666450),(1699,8523382168583599734931),(1700,16174710952),(1701,1974452),(1702,869287097596584081),(1703,1080992019110371495),(1704,9187577558973266985127),(1705,5111783787408652625982233968566452),(1706,101167352135851),(1707,74054934541520611004530822),(1708,12987016787981905813536),(1709,1135039612752502985),(1710,1121529913448865973),(1711,8892344075504718643412),(1712,9335174027362191507637),(1713,75869135098843875815719068),(1714,8191345281055680061597),(1715,9335178535359059763357),(1716,131957033476281),(1717,136904701657257),(1718,1121524415823773900),(1719,69823657423518442399604878),(1720,123708951314577),(1721,67103537431391580687261894),(1722,5091454329735835829346296296702086),(1723,1121528813870252205),(1724,62871780292669494613074056),(1725,1008923974476701785),(1726,1117015867252736089),(1727,1121502422637977753),(1728,128108541386920),(1729,1080981022584717456),(1730,1040450275608486038),(1731,9039733359065974505638),(1732,230281935322067132098109628426),(1733,8302025739450220486801),(1734,123155503587415),(1735,123159664853081),(1736,8929061902373466046630),(1737,1103484725459468430),(1738,5132068666241372136679530912972944),(1739,1089987120515678387),(1740,8191336267258751205514),(1741,1288059731944095769),(1742,79171347423311),(1743,1121528814205788361),(1744,846816881224440323224990384150),(1745,68010268698602847581364384),(1746,8302034750498034778272),(1747,65288783476248604570755208),(1748,1139545409590984885),(1749,1008925627905581208),(1750,119861331779735),(1751,131957301805227),(1752,2877773149089082458118),(1753,1094477526070108243),(1754,8929061901821495361671),(1755,106115154313373),(1756,9224371956378910826579),(1757,15637840044),(1758,9298086833846011830353),(1759,7600761199081552486428),(1760,932338592495321231),(1761,101167351849095),(1762,136901614297260),(1763,9187577558970179969191),(1764,9187577558970179969174),(1765,36890296136796300583487281444680253466),(1766,9150666051479267508390),(1767,117657945710681),(1768,986402681496584334),(1769,12987016787981905428497),(1770,113809252540550),(1771,864774695634083857),(1772,981886983817609243),(1773,981870491076845706),(1774,864774701003046945),(1775,968375087236792473),(1776,1094478076094898346),(1777,9335137991417541386413),(1778,119857237205085),(1779,963879731866034322),(1780,9150666051479267631272),(1781,842273747646120104),(1782,8191336267258549878922),(1783,9298249016208954138736),(1784,9150566931049000927325),(1785,12618090910408166268953),(1786,224852074258438),(1787,75564763632450092364177547),(1788,6899906541816393212058),(1789,842274297670189194),(1790,127008761233591),(1791,1094477526137757831),(1792,9187564043226247192749),(1793,8006783227888810475654),(1794,113643639274792352479641625),(1795,824258249557745814),(1796,67708074110159690749141139),(1797,1139547610023633080),(1798,3210102802479558344718),(1799,26296313544650701335167005),(1800,1126002723126616234),(1801,828762948696760467),(1802,6936818046012461760659),(1803,968375087236792467),(1804,127005942538418),(1805,15237528568874922598422),(1806,133605629862103),(1807,16309248215),(1808,113262180835386),(1809,9298280542513306992820),(1810,1139513522210095258),(1811,11437499272096421175318),(1812,34759827313132582266470429),(1813,34759827313132582266470426),(1814,1139544860841803964),(1815,101167352062102),(1816,100616656593046),(1817,1126003273486409875),(1818,828762948898177171),(1819,119857236893723),(1820,10552519480646496944142),(1821,3039519),(1822,10469466139),(1823,1139547611231748280),(1824,1139534415682281617),(1825,1292583126337929242),(1826,544755279439118145865691332752),(1827,8191336267808910180523),(1828,963872585039691799),(1829,1094502817254269129),(1830,1094495120404390089),(1831,1396163716999208998),(1832,1288061932712206361),(1833,1139547610493419733),(1834,1441187618913443865),(1835,1121502422369714342),(1836,968358042658816138),(1837,1121498024188764299),(1838,41875225666782005104206695762565955729),(1839,9150449853946866901047),(1840,1013431426757140633),(1841,1035911484024561697),(1842,131955221282874),(1843,1099011913835569335),(1844,1474705),(1845,1837537373954220104),(1846,6863017558368784269427),(1847,1121530462130905259),(1848,9224218816401206624403),(1849,1117024664487215270),(1850,157240296472602),(1851,106390084321065885076029457),(1852,8523413693231168536719),(1853,37782510950181810334679046),(1854,932347388588277895),(1855,544755278406032920444407013520),(1856,76473782579687914745897165),(1857,213858971246598),(1858,1121530463808970936),(1859,1121530462734844057),(1860,1013428677307007121),(1861,1013431972486389905),(1862,16779010255),(1863,75566829861467523177136274),(1864,1396207697397170198),(1865,9187573055923462873297),(1866,1121529912375124149),(1867,213858702778378),(1868,101716839465128),(1869,136904835883177),(1870,8302034753247350784207),(1871,12765583798204147130397),(1872,9224385467731911786650),(1873,1013431976714248337),(1874,1139547611231649980),(1875,11843327642267988451354),(1876,1950108670390173710),(1877,1414180314800414770),(1878,14020088509750865256508),(1879,15237573608169932406810),(1880,9187491980133442781341),(1881,9187491980683265704093),(1882,127007485935751),(1883,1013431976714698841),(1884,139103322218586),(1885,5030589761300558412494289333076027),(1887,292764215704494094),(1888,1089973376754573481),(1889,76473745654671270729228504),(1890,9187491980682728808593),(1891,534853270097682713612517580945),(1892,1966310),(1893,11806461178467179749408),(1894,9150404801458388541468),(1895,136345952133207),(1896,111830250545370408986271794),(1897,9298276025712023183453),(1898,1445703312832987150),(1899,13651113095329869389874),(1901,1004406083547275403),(1902,76473745663672971553325268),(1903,100063678832697),(1904,54105149440898290397438034),(1905,8523413693231168675974),(1906,9664323599),(1907,1441187618577784864),(1908,113810863366283),(1909,1950106471098482714),(1910,37782510891613025684635670),(1911,3357676757270472687630),(1912,1860035030454779959),(1913,65590940765836210233147406),(1914,3579060206902842753046),(1915,999913480378695847),(1916,113810863341703),(1917,1896107256035295254),(1918,9150674997646566547539),(1919,1589820698388570126),(1920,12987052816778924843040),(1921,1080977169931051089),(1922,1049431081818857606),(1923,121510397894811),(1924,104878779481598909382877239),(1925,136343804387383),(1926,75264635291046463315312792),(1927,309519770017737215563647942678),(1928,1966159),(1929,1966286),(1930,83567246254135),(1931,139104933027954),(1932,1121530462130839705),(1933,1139547609419391129),(1934,8302034752697594871968),(1935,3579078226250094272541),(1936,12618469225971206258775),(1937,9150404794861318774800),(1938,76170370064718250629636177),(1939,856730980599024362328742035530),(1940,139104530211031),(1941,1562799100624347150),(1942,869298094256513184),(1943,626473226929692370600772370585),(1944,8892344074404871397580),(1945,1121528813870317752),(1946,981902378725490711),(1947,1445703312900284454),(1948,1121498023584923801),(1950,10469728283),(1951,3579060199205120696358),(1952,1747449987371507729),(1953,67707963330605608711839777),(1954,1121529912375025817),(1955,8191349783555661750414),(1956,710654055963349489890645377098),(1957,62266653421680964301078556),(1958,9150512902143969075257),(1959,138553095626845),(1960,9187573055923462537397),(1961,9187582049376271835308),(1962,8301904130713262031001),(1963,1080983769819512859),(1964,1288061931168702478),(1965,1581168),(1966,9664471073),(1967,85771571437601),(1968,2454456314547090618430857861611545),(1969,136353803935833),(1970,1288082823701569558),(1971,123155772473377),(1973,76473782557168813540286636),(1974,9335147007962846298293),(1975,9150566962938663632993),(1976,619037425300760848709645992082),(1977,5132068675008150598438717417259160),(1978,1292601816491900957),(1979,9335174024610325127337),(1980,85772108308513),(1981,9150512885652569923662),(1982,871584748658467005220858331168),(1983,1139547609419407541),(1984,12987642854850899410976),(1985,9298275989428407902297),(1987,708163969013839111175342243872),(1988,9298086840441269624910),(1989,284752808613717738307371589654),(1990,12987642788330043277344),(1991,284752808613717738307371589657),(1992,10201260055),(1993,9224218816401139630234),(1994,8929075414271926919334),(1995,67103500542408132071235723),(1996,34759975017706603835293718),(1997,8965959893569615552647),(1998,14899962043),(1999,623996741465626865880520867872),(2000,8523373161384681005198),(2001,299616249334424700353090347033),(2002,117655865139289),(2003,4611951758295139794958),(2005,10552519480646496944150),(2006,8855446079355061403737),(2007,616564568016516616730908983448),(2008,309519768837001462063827255318),(2009,12617969311018599497743),(2010,138546586230899),(2011,9335065933273680707744),(2012,1884239),(2013,10551929455767185498137),(2014,67103500542411981100499098),(2015,557140121178963533485944602778),(2016,981868291314892833),(2017,136354341593271),(2018,1080949682677350433),(2019,8265105217604838694970),(2020,708174245916458613843268861984),(2021,126458871267424),(2022,138553901826172),(2023,3210102802479961030678),(2024,136354877866097),(2025,9150675063626660241576),(2026,123153423212631),(2027,9298167937122211668057),(2028,12987070831177367224352),(2029,14905261979072161218600),(2030,1008892084880678937),(2031,869297544769233046),(2032,999913480378728619),(2033,8966117539901095993546),(2034,1414163272303001629),(2035,132503702003891),(2036,1089956881932107809),(2037,999901933627293838),(2038,1884329),(2040,13651572463043227607090),(2041,9298244507668504617179),(2042,1884366),(2043,101167352135849),(2044,131956832206944),(2045,9150666047630171045977),(2046,9150593984536695742522),(2047,136353804386393),(2048,1884353),(2049,1687665),(2050,1139547610023583904),(2051,1585329197751664657),(2052,9187455941986816770182),(2053,131956831944768),(2054,8929174493463661822102),(2056,1103514964244193426),(2057,284755528844466903997535723542),(2059,8928908745346887721017),(2060,12885696545),(2061,8191300207120281772121),(2064,56825306493165181198278796),(2065,194068164837408),(2066,36574175444400737622622240),(2070,62871558931738411075223692),(2071,207262304370720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b4244862704cd 0xcd429f8c771232 0x16040408860815b 0x3e7c05681bf9afa) (w 0xa8c0c2803f036a 0x2984407813b0a7e 0x20f454888a71d76 0x43c3fa403f94d6)) (q (w 0x1bf415c816505be 0x3a7c318877901c2 0x3bf4437410f8276 0xdc41af8ddf051e) (w 0x43c0df845705be 0xcd429f8f9f04ba 0x20f4407813b114e 0x2b4631410f94d6))) (q (q (w 0xcd4151810f19ea 0x20f4407813b114e 0x203c01f818d14d6 0x20f44538ebb14c2) (w 0x3d7a01fca9114d6 0x32544b640ad848e 0x2b60c28241015a 0x3f41248cb710b1)) (q (w 0x2032087c2d70b02 0x6fe12e826f0f4a 0x1b840df8e750571 0x2a9c3c4845d0e12) (w 0xb5c43584d10b16 0x9bc70341bf8286 0x298c22e80e1114a 0x3f5c4088871154e)))) (q (q (q (w 0x323c0878143037e 0x4002087ca91007e 0x22cc07081bf996e 0x162c3c4870905ae) (w 0x50c0408f7a84cf 0xfc1338d7b0b02 0xfe0568aed021e 0x2abc2c080e710e1)) (q (w 0x50c3a88f2510c6 0x1fdc7c187db132a 0x27146db8c8f035e 0x2bb4285803f0a7e) (w 0x29ac41b8a91015a 0x30f43f4403f8476 0x2b62bf858110ca 0x386461c826f1fa5))) (q (q (w 0x6fa087c2d703c2 0x15fc43c41bf85ae 0x2162133c8590c1a 0xb7e43a828f8afe) (w 0x924441803f04ce 0x99e124828e807f 0x249c6478b4b0ff5 0x39dc4b4877f0fc2)) (q (w 0x1f24417845d085e 0x20e441d883f1062 0x117429f8630851f 0x21e444e886d06bf) (w 0xa3e147860d132a 0xa3c5778b111769 0x3844418a6b0d92 0x6140df82470492))))) (q (q (q (q (w 0xa3c2c08858851f 0x99e01f824904ce 0x19a425c811b1ee5 0xb7a147c6c91efe) (w 0x20d444988d10df6 0x91c01f828f04ce 0x220c535836d0492 0x6140df80e105ae)) (q (w 0xa3e2688cf484cf 0x6fc0e4811b021d 0x27ba16fc2670492 0x29ac0828d3d1b86) (w 0x7840df82df1c6a 0x43a16fc2d704ce 0x99c12482df0972 0xfa087c1c9037e))) (q (q (w 0x195c14e836b1aa2 0xb5c087824906e2 0x3a4c6bb403f92e6 0x6fe0458cae821f) (w 0x6c44db84411d65 0xb6c7a8426787f6 0x197c2418bb485af 0x1a5216fc2db04de)) (q (w 0x27ba1b5c2e709fe 0x7846838005199e 0x120e07484ac86db 0xd0416e44b989a6) (w 0x268c08a42dd9802 0x380c2d0411580ba 0x2dd467247518236 0x91c3a880e3146e)))) (q (q (q (w 0x3f0c01581e1046a 0x20be25d8ce68f4b 0x25b241ac0251ba9 0xae46e481d70526) (w 0x22767e182e10576 0x33940718ce711bd 0x1e944c28c06914b 0x229470b875101c6)) (q (w 0x354c14e866b1802 0x7846e38231046a 0x3f0c170802b0566 0x1d42071c241048e) (w 0x30e441a85a1005a 0x3e546c880b91802 0x3f0c17080e31cae 0x33046f340e3848e))) (q (q (w 0x46c1dd85ed0ba2 0x2e46008c391756 0xb8472b8f951b22 0x25ca3a8c5b31f86) (w 0x38c3a88dc70cd2 0x38e1208fc305c2 0x395c6e3865f12e5 0x90411d80e316d2)) (q (w 0x3f0c170889d10b6 0x10741f3841a81c7 0x1a6432d845e87cf 0x20d67ba8a928ea3) (w 0x3a546ae8d4f1cad 0x30dc49e489d84de 0x10fc49a8fb70b4e 0x38e12480e2914b)))))) (q (q (q (q (q (w 0xfe07189b7007d 0x38e01f8a6b187d 0x1a8c70a87a510b5 0x270444e866b0462) (w 0x371c0f081cd0676 0x3f7c38882b703ae 0x3f0c17082dd0476 0xfe01f8a6b01c6)) (q (w 0xfa071c30d0575 0x3fc264403f8492 0x3e6a16ec39108ea 0x87c5f542e1804e) (w 0x167c425421f84ea 0x13262ac8be884eb 0x18242cfc1cb13a9 0x38c15b47119b5e))) (q (q (w 0xde42338ca481c7 0x22762bb86ca8f4b 0x76e0ed82e501c5 0x3edc24d8a5311b9) (w 0x2ddc04f449b8b4a 0x3afc3f748d187f6 0x23f622b8ef091bb 0x220a49ac29905f9)) (q (w 0x15fc23b4969831a 0x26162be8fe288ef 0x199a4cac69d1429 0x10e400f49c18492) (w 0x190670e8640803f 0x29b24eac1871f75 0x15644634a1585b2 0x231e2bb8fb68ab3)))) (q (q (q (w 0x27da264c69b0991 0x323421249f78afe 0x1cfe350873e946f 0x3ea2efc6a10bbd) (w 0x13d472940fb8d42 0x294e3518d2689eb 0x2292297c1b70a5d 0x2cbc56548a58af6)) (q (w 0x29ae7e28fc894c3 0x28d22dec1df0b79 0x15e46d240c18182 0x29b60c58cc6946b) (w 0x452548c2cd1f45 0x1c44302411580ae 0x113e1bc844e8c0b 0x20ba1fac3f517a1))) (q (q (w 0x19e40184711805a 0x20be35189f68063 0x3023d2c57d0f49 0x1408a40c18172) (w 0x113e1bd844e822b 0x27de0a2804517f9 0x12aa588c37f095d 0x3c1c3224b2f9672)) (q (w 0x26561a0831d132a 0x234a59cc4d10f55 0x70409748d382a6 0x2f465ca86c296d3) (w 0x10625f4c8a9126d 0x1692600c8ab185e 0x111459e4c078366 0x231c2bb869b1712))))) (q (q (q (q (w 0x2e267948896967b 0x311a617c0e70fd1 0x9247884c3d869e 0x317a01fc03f188f) (w 0x6244014c5788ba 0x3236070825698c7 0x1f5a44ec69f1139 0x117459647d78c1e)) (q (w 0x1eb63d68644992b 0x1faa652cd1b10f9 0x202663cf791fba 0x202673c8771e7a) (w 0x245c0e64d1b8272 0x353e11f8f129a4f 0x202426085411a35 0x198c3618357069e))) (q (q (w 0x20dc1a180fa9aa3 0x20467381310286 0x9242604ce790ee 0x7346a88f4f19ce) (w 0x21dc4418d4f048a 0x15e42be86c91e26 0x5fa673c5811c3a 0x216a6a8c5150ee6)) (q (w 0x5ea673c58119ce 0x1460ae815900a2 0x20f20acc22b02e9 0x220a0aec7e105a2) (w 0xd2c39f422b8af2 0x35ee0fe8c889aa7 0x364642a81431059 0x212a35fcbcd0d7d)))) (q (q (q (w 0x5fa4d3c837134e 0x19225e6ce391bb2 0x8e213dc47504f6 0x204a324c9ef0412) (w 0xb2444f4da59cbe 0x3dc26dbc823109a 0x8b454d4dc78d92 0xb245d3422d9d4a)) (q (w 0x1f9419587709537 0x205c6c8882d1082 0x377e0fe86229b93 0x218a4f1c1c113c5) (w 0x64c3f74de78a7e 0x17de2fb81789c07 0xcec70acd3f1b8d 0xa5470a4e1784e6))) (q (q (w 0x30a70ac2730532 0x198c6b340f781ee 0x14602881749acf 0x215270eca870fed) (w 0x370411c4de79bce 0x38e627987ee9b83 0x15d62ba8c8f1ecd 0xce2490c32b1241)) (q (w 0xf3c5f94339850e 0xaac4aa84ae97e7 0x394e12e8962991f 0x239616c8a1511c9) (w 0x312272bc039015d 0x1f42624c4991152 0x69c4028847033a 0x69e5188694833b))))))) (q (q (q (q (q (q (w 0x289272fc24111e9 0x25fe1c489f512fe 0x3b12487c14f121d 0x301273aceb30896) (w 0x35c47448ea309fa 0x11342274e778af6 0x28d45158441088e 0x293c0de444f962e)) (q (w 0x293e2b08bf69457 0x1a9250dca1b0c45 0x31245d14bf78052 0x11743dd4ba38bb6) (w 0x2c8409c84b09d27 0x21d440388690fda 0x3c9c3b98b208963 0x202c43688790fe2))) (q (q (w 0xf0c1c484b10c1a 0x2246b884fd0836 0x15ec2a885670a72 0xe2642c893d0872) (w 0x159c1e886771149 0x12c6764810d0aa2 0xd9c194831f106d 0x4e428b87790e92)) (q (w 0x21dc40485251096 0x2d7435e86b51c8e 0x22940c281b9127a 0x3b241e8857b087e) (w 0x159c29c84b10fde 0xf461e185510ac6 0x326c37f8c75106d 0x924005884b193e)))) (q (q (q (w 0x391c43b88090116 0x24f45ae86bd0d6a 0x2b0c20c818500ee 0x159c2bd843f114a) (w 0x3b241e885510ac6 0x3cac28b43d19fea 0x12c643a88070272 0x3fd42bd843f1581)) (q (w 0x14961e885510ac6 0x202c43c8f49193d 0x159c29c84b10c1a 0x1dc20a83c30aa2) (w 0xf4449e84390836 0xf4629288590af6 0xf440c2893b1531 0x159c29288590712))) (q (q (w 0xf461a78ac48713 0xbbc5428e571279 0x158c2af85670392 0x12c662081cc85df) (w 0x1b242d184331e25 0x10ce11282290d8a 0x71c1db8be711a9 0x6f43f385f68a4b)) (q (w 0x323409545f7830a 0x17de0c285f7035a 0x212c41089df1131 0x1bfc35ac7410cef) (w 0xbe401e81850bee 0x3b2457f823b1d6a 0x12546c184f50946 0x89c0e381cb06f2))))) (q (q (q (q (w 0x26434d8d05043a 0x168c21985250b4a 0x8a436386c50d92 0x56c78944a3844a) (w 0x1b1436485a30946 0x3b22251c2250452 0x10cc29284a31222 0x168c34c85b30d8e)) (q (w 0x89411486c50d92 0x157c6b64433847e 0xc7a251c4330ac6 0x4c409d88370d3a) (w 0x10cc251838889eb 0x4ec5a68cc88947 0x20b43ff881708ba 0x34dc44b452590aa))) (q (q (w 0x1dce11282290bef 0x1dd43cd8cc91041 0x21a643b845d18be 0x3a413189e11991) (w 0x21a43ee88030ff2 0xafc179868d0c96 0x10cc2a885670a72 0x206a434c03f0946)) (q (w 0x21a434a49df9c52 0x208a434c7730946 0x149430788791992 0x1e5c1c48ec3200a) (w 0x1a5415f83630e82 0x10cc2a885670a72 0x278618182290946 0x1a5415f8c5713bd)))) (q (q (q (w 0x6141b38741124e 0x154429c832913c2 0x192c42584a30866 0x14924f0c4a30d1a) (w 0x3b0c00f880b0c1e 0x14e44f0893d0712 0x192c21985510ace 0xc0c11484a30d1a)) (q (w 0x28dc07386308a4b 0x72c401845d0fba 0x15442b38539038e 0x128c292836b0866) (w 0x183c00f810893c3 0x1c247618a6b127a 0x117462f87790712 0xdac18185670a72))) (q (q (w 0x1bfc4ea41098d2a 0x21140cd87b30e82 0xafc4f081090fd2 0x21a4292836b0d2a) (w 0x8a43b984a3043a 0x10ca084c4330aa2 0xc6c41b419b9d72 0x14521b5c62d04ba)) (q (w 0x1e6c1b544f589ea 0x66c22e84f50eea 0x1acc3258539043a 0x128c11284330d1a) (w 0xc6c22e8ee08337 0x66c3fd8803063e 0x15442b38539043a 0x128c34686b30c96)))))) (q (q (q (q (q (w 0x1dcc08482250866 0xe3c1c4410990d6 0x4242bc8b57127a 0x157c11282291a6e) (w 0x3db2084c4330aa2 0x3346e3419b868a 0xdae057812f136a 0xe3e0968297024d)) (q (w 0x327c22e840710bd 0x4e40c585150a2e 0x15ec40489270dfe 0x2022219c5670a72) (w 0x89c4eb44a38ace 0x38404d812d071e 0x62c64f817d00ee 0x16542c984a30272))) (q (q (w 0x212c37f8cbb0b22 0x4b65f58dc68137 0x1fec4e98b951f25 0x1b2409881390286) (w 0x62c1b444a383f2 0x159c404884b09eb 0x26e15f809b0e82 0x1b040e5824b0c11)) (q (w 0x4bc057829b053e 0x157c2b386c90136 0x26e2c885950ac6 0xca41b5860f1071) (w 0x13d41b382bf0646 0x3b9464f86ff0e82 0x9d42c885950abe 0x26c2bb8cbb0ace)))) (q (q (q (w 0x20da057c84b136e 0xafc191832906d6 0x1bfc3a084f506ce 0x33ec4164525993e) (w 0xafc191832906d6 0x1bfc3a084f506ce 0x7341c780e102fa 0x212c2928245047e)) (q (w 0x15dc2bd8139015e 0x32ec2c885950abe 0x202404d856704ea 0x1b24096409b8ace) (w 0x4b63a087b2815f 0xdae09c81430ff5 0x24f2096c4330259 0x29b440444f5806e))) (q (q (w 0xdc2b387d500fa 0x24f441b89b70136 0x13d413a40379096 0xd2471944f58ace) (w 0xe4019800b039a 0x1b2404d8037127a 0x18b63a083688a4b 0xa6478386450866)) (q (w 0x21ac094831d057e 0xd14066827117d6 0x15e4364800b0a4a 0xdc65d85910b2a) (w 0x26c49e803309ea 0xa3408581248867 0xd146e389b51bd6 0x2f6c51144f58396))))) (q (q (q (q (w 0x49434a810b1bc2 0xd2406f83bf0b22 0x2427a81cd0416 0x157c2b185950066) (w 0xe42bb86c90af2 0x26c01b893d0ace 0xd2401982ac81bf 0x24f401c86c9039a)) (q (w 0xbe2092c09b006e 0x37c092859f132e 0x2427a81cd0416 0x159c2bb85790866) (w 0x16442ca85630abe 0xcc1df8039006e 0xce425809b127a 0xf440e6824f1445))) (q (q (w 0xcc1778033006f 0x38dc6ec40338b2a 0x26e0c488088073 0x42417e40df8faa) (w 0x42601f81cb06a6 0x1c240be82471531 0x1f9c29c85150ef2 0x15e42b38033007e)) (q (w 0x145c1c083c4824b 0x1c04558898d070a 0x20943f98ad509b2 0x49422e8fe910be) (w 0xcc01f886b0a72 0x82e2bd85790ace 0x82c4518c951a41 0xbac01f886b0a72)))) (q (q (q (w 0xcc1a783710946 0xab62b385950af2 0x1fd441e81870c61 0x115c09242f9901e) (w 0x1b2425182ad0c8a 0xdc414c828d0ace 0x2d12092c595069e 0x115c12b82ad92b2)) (q (w 0xe064358645132a 0x20c418e81311ec1 0x61c1c0887b13be 0x200c40d887d0fd2) (w 0xbac1468299024a 0x1b241a78371057e 0xcc01f87e710d6 0x15e42bb85670b2a))) (q (q (w 0x21ec12e8380824b 0xb3441889df1c1e 0xbf443e86bb1492 0x7343f482f1030e) (w 0x1f9c43588031036 0xb34458434f807e 0x1cdc36e8eab1026 0xe04380870304ba)) (q (w 0xe0601f886b04ae 0x1f9c1c0860f0fe1 0x227a1c0ca99007e 0x26dc12983810c1e) (w 0x1aec35e8a491bbe 0x73417882fd0646 0x164c092834f007e 0x16542c880330212)))))))) (q (q (q (q (q (q (q (w 0x15dc2b3855f0ac6 0xbe21c0c6c90af2 0xdac10588a308ba 0x14e417882fd1492) (w 0xd3c01f87e710d6 0x16440198109024a 0x159c2af85630b2a 0xe0436485790aee)) (q (w 0x16540848125039a 0xd9a084c0330b22 0x145422e884f1352 0x1c0437f898d0e82) (w 0x15e4435836b04ae 0xcc08484250a72 0x5f2092c5770ace 0xbc679e820b965a))) (q (q (w 0x3c4a17cc89708ba 0xdae2bd834f9a92 0xdac1c0c2451445 0xe1632d8a5e86d7) (w 0x21ac3f382f910ed 0x258c1c442f9884a 0x15e417c826b015e 0xcc08485390aee)) (q (w 0x2be1b583450ace 0xd1405786631a85 0xbea057c36b0af2 0x2ec05a82a112c6) (w 0x2c4c2d8864508f6 0x22b465642f98cc6 0x9bc3f3884b04ae 0x10947b685e505f2)))) (q (q (q (w 0x2bc2b380330212 0x157c2bb857906d6 0x283451142f98d92 0x164c2d882f90d7a) (w 0x157c2bb85791626 0xdac3648663127a 0x206c714883085f3 0xafc092880310f6)) (q (w 0x15dc7bf8c410fce 0xcc08484250b22 0x2bc435836b0ace 0x206a1dfc2f90af2) (w 0x1fa443d887d1ec2 0x330c01c81251006 0x42421285770fce 0x2bc43585670066))) (q (q (w 0xf161df82f90af2 0x49412b88ad11d9 0xcc08484250aee 0xf4617c80af0ace) (w 0x1fa43f1812d0fb9 0x15dc1e880e71c92 0x159c0198109084a 0xbe42bc80af10d6)) (q (w 0xca43bb8568825b 0x1f8c3ee845d0a2a 0x3840738e490fd2 0xf4601c886b084a) (w 0xf440928ca51089 0x159c29c8579025a 0xbe405781090066 0x2be1e283bf0aee))))) (q (q (q (q (w 0x2bc4519017109d 0x42417c83bf025a 0xca41b340338066 0x1d040ae880f015f) (w 0xe44358a670dfe 0x31d2084c2d1084a 0x21ac53381258dfe 0x170c62985ec825b)) (q (w 0x165c51884fb03ee 0x38fc76e835b0cae 0x5761168ea512e2 0xcc2bb85791076) (w 0x20320fbce0b0d92 0xcc0fb812d02ba 0x382c21280390d92 0xafc2bc85770212))) (q (q (w 0x28c46298c7c825b 0x15ec41289710b2e 0x42409686c90066 0x15dc2bc82bf058e) (w 0x203c048883c8213 0x1b0c752864b1476 0x4241b283231352 0x1c0c45f80330d92)) (q (w 0x21ac53386ff0e82 0x10942bb80390af2 0x12bc20289b68213 0x20c2096c45d0a32) (w 0x4240968803015e 0x255c380898d01ce 0x299c37f87410e06 0x15dc01c857910d6)))) (q (q (q (w 0x39c0964109884a 0x1c0c4ab8701131a 0x5762bc886b14ce 0x4263f781091095) (w 0x15ec0fbc9dd1e25 0x272c70c882085f3 0xa6443b88971fea 0x21ac2bb82f9122e)) (q (w 0x15ec361864b0af2 0xe430d86c90066 0x3c4a1adc8370aee 0x1b24362835b0bfe) (w 0x1ce21adc0330af6 0x3cc50382631a16 0x108407c8d06877f 0xefc0c5882103c2))) (q (q (w 0x21dc44b845d1012 0xc8c4358ff50b66 0x15dc01c85790af6 0x212c41b835b0212) (w 0xf162238d8a86b7 0x205a1e8c44d1b15 0x2f3456a8519080e 0xd92203c6df0eee)) (q (w 0x212c20387471dbe 0x9d470c88771132 0x2a1422b8be307a2 0x19142d88323052a) (w 0x349c33188870d86 0x15ec2fe85ff039a 0x15e443586c90066 0xd6c08485770072)))))) (q (q (q (q (q (w 0x28b2084c3811446 0xcc08486c51406 0x292c6ef41098d92 0x1b24019893e86b7) (w 0x73412a8f1287a3 0xcc61e857b07a2 0x3c4a1e8c1090d92 0xd4c35c81cd06b6)) (q (w 0x30f42bd866107a2 0xd4e36480330212 0x30f41a986bf15d9 0xd4e36480330212) (w 0x4221adc2410211 0x18e201bc35b006e 0x117438189571a16 0x202443b8d9b04c6))) (q (q (w 0x15dc01c87ef112e 0x42401f87e710d6 0x16cc01b89b70af2 0x42401f882106a6) (w 0x281c4ff8cc8806f 0x20da084c7990e6e 0x4b443b4037806e 0x15e44358577112e)) (q (w 0x1c0c4ab8701131a 0x4b40a18876825b 0xa7c0ba412d8aee 0x1bc0e683570d86) (w 0x247c3e781b10486 0x206c01f88450322 0x1b240988d910286 0xdc01985770af6)))) (q (q (q (w 0x5d4709881480df 0xa6414f837100a2 0x349c0e683570d86 0xd6e4a0884a86a7) (w 0x1f1a1e8c2430f95 0x7241e8803f16da 0x2cfc0c2835b06a6 0x4b4037879d02fa)) (q (w 0x21ac01985770d92 0x5d2037c0370af2 0xa7c15c8051016e 0x349c1ab86c30532) (w 0x1f0c121823d039a 0x1fa44598185032a 0x12ba05bc03f0fc6 0x26344ab8519080a))) (q (q (w 0x117405b87010e06 0x1fa43ef87f30286 0x15ec364806f0fca 0x21ac2bb80370066) (w 0x15e44358f910af2 0x2de1228f1280df 0x734096cbbb1e25 0x15ec0378d670702)) (q (w 0x1be01b86c90066 0xcc2bd86c90259 0x359c096c2f9006e 0xa7e01b86c90066) (w 0x1c8a1a9c1911095 0x1fcc0a18e270212 0x2a4443e41098fd2 0x2ab462281430812))))) (q (q (q (q (w 0x15dc1a9889704c6 0x217c0c8815c86b7 0xd6c42a88411b22 0x27c401986c90212) (w 0x15e44358a19053e 0x4262bd857700de 0x6cc1b889350d85 0xcc364810906aa)) (q (w 0x42603782a3006e 0x1b0c344861f0b55 0xd540d983710d8a 0x2b320aec0330d92) (w 0xb1c422435b8546 0x2d1c7fa43d18fd2 0x15ec2d98f13080f 0xa7e084829f0af2))) (q (q (w 0x69c2f385e110b1 0x15ec1ad829f06ee 0x19a401b815d00de 0x3d5c3b841a78212) (w 0x26dc307884d0fe2 0x3a147fa429f8aee 0xd5c1ad8323053e 0xcc36481a70d86)) (q (w 0x1bc01b810902ba 0xf12037c8370af6 0xcc0bd8d9500e2 0xdc03781ad0d92) (w 0x21140ca87ce8213 0x1b0c336810882bb 0x1b240e5835701aa 0x4b401b806f0066)))) (q (q (q (w 0x1be0ee80e2806f 0x2ebc0e6849f1445 0x2dca084c0370066 0xc6c336837d0462) (w 0x349c0e683450d86 0x30ac7fa85b3048a 0xdc36480330af6 0x4262bd8f130212)) (q (w 0x4b65118431006d 0x4b4361866305f1 0x42601981090d92 0xdc0848de31e25) (w 0x1b2c019c57b0066 0x16c61140378d3a 0x4261b989370836 0x2322096c78b1081))) (q (q (w 0x1c0c4ab84ad07fe 0x2c620d3c6ff0efe 0x263c62f41dd8dfe 0x347214fc45d1862) (w 0x18945d242f99c62 0xc7c1398f2c86b7 0x12aa1e2c6a1063a 0x10c63b2872117ea)) (q (w 0x1232219caad1039 0x13f451c449f8752 0x8061008f048947 0x13d63e584f71bad) (w 0x6440ca84f70f85 0x3c242e344f589ea 0x193466444fb88ba 0x164601f884a8a4b))))))) (q (q (q (q (q (q (w 0x146622e81430a31 0x1c3a2cac2d91a65 0x125c70a865706f6 0x262c4ec847b0926) (w 0x9dc3508e671a02 0x23401f8a971bfe 0x364c0ef8ef9040e 0x17960ef808d1bfe)) (q (w 0xc022f6c79d0fdd 0x1244093461b84d6 0x17b62f6886a8c73 0xe3232dc57f1f39) (w 0xe360028377076e 0x1f3c3ec8ed10fb5 0x19b601f88f48cc3 0x37b40168feb0579))) (q (q (w 0x196c002808d03be 0xaf411f8dea8d67 0x276235cc1df03b6 0x9401580e305b6) (w 0x81c12d46b98d72 0x1ae401f81df1df2 0x352c76441db83b6 0x1aee582826b0d73)) (q (w 0x21dc4358e1b0e81 0xabc1b48e8f112e 0x1c07086bb057e 0xabe6be85b10d92) (w 0x2b6c6fd861b0579 0x77c002803f055e 0xabc07c82f8855f 0x17942d942af840e)))) (q (q (q (w 0x77c77c82af183a 0x196c003859103b6 0x76e359857b0cda 0xaec15e81ff1bd5) (w 0x21f46f987f4855f 0x17c22f2c86f1146 0x307c764438d871a 0x21c121824b071a)) (q (w 0x39a2043c65b03b6 0x21c0ef80e305b6 0x2540b8408783b6 0x21c73e40958132) (w 0x2afa0edc00503be 0x22ca1c6c3ef07d2 0x3e6230dcba7115a 0x1c6da465b8996))) (q (q (w 0x194600286508cdb 0x28ba359c02513d1 0x76c08086bb811a 0x1af64fa877a8203) (w 0x211c3e585731099 0x18e624b86388ae7 0x3a3c05f80bb16fd 0x322a35fc27714d2)) (q (w 0x10523b9c0050116 0x14bc13a47759ae6 0xfc3c5c42517de 0x1b402c80628fbf) (w 0x1b60428aa3079a 0x13f62bb84fd1e39 0x289a3f9c0331c81 0x78c739480d8392))))) (q (q (q (q (w 0x172c0ff8dcc904b 0x1d943a486a89073 0x3e433646a98eda 0x213e48e8ba69077) (w 0x2f7466086211ded 0xf9c1be485f8722 0x21ee5b8802890d3 0x21ec4fa88a915d5)) (q (w 0x13ac2d4487b8052 0x17a40fc8694910f 0x21a61c888688bd3 0x228e6738aff08d2) (w 0xaf23d6c7ad0d25 0x1c0168b99062a 0x1e2d980a51a0e 0x3fd2464c26f1d1d))) (q (q (w 0x1ec74148ed8bb6 0x113a49ac18102fa 0x53c57d444f8362 0xb34154493f8d46) (w 0x17ec38c87929283 0x1a41e44205840a 0xc2428b82150086 0x1bdc39b898d02ce)) (q (w 0x1a626c84828087 0x252210ac2ed0541 0x16a21e4c57b0372 0x381a241c57b1e8e) (w 0xa344b145fb9a4e 0x10740308dec8e33 0x256611d8a568f27 0x163a4b8c1e11765)))) (q (q (q (w 0x25f43c285451e82 0x15165d4832b0e8e 0x85c02683dd0409 0x1d0449389210a2e) (w 0x6e45c342059752 0x263e1bb8a7c842f 0x265670c826f1a95 0xd72462c4571189)) (q (w 0x27dc0be49a9844a 0xc8c32586c6936b 0x25fe1bc897e93ab 0x38624efc3910211) (w 0x159c2d249e184ba 0xcac47f8ba693d3 0x27c60f080e291ff 0x2faa2b6c3570ad9))) (q (q (w 0x25ba4fbc6c90686 0x225a4ffc53b0a7a 0x1f440b4a039966 0x1f44304a0d8f8e) (w 0x3dac0e64a278fb2 0x1a7412482410476 0xd046a04a2d8682 0x373476443418492)) (q (w 0x2a2c33485b30462 0x92412081cd0682 0x167a1a0ca2d0d3a 0xfc5168341040e) (w 0x28b616688208683 0x3372517c03f1041 0x21f251bc5510066 0x12bc22e87e909b2)))))) (q (q (q (q (q (w 0x3a44334a49895a 0x2cf43ca47eb8fd6 0x1e562a88033114a 0x225a350c6a1112d) (w 0x15447504867952e 0x295e07287e0914b 0x1af252fc43f0831 0xec62f783790762)) (q (w 0x225a2f7ccc5112d 0xcc66246bd8ea2 0x11042418b148ea3 0xcb4130830694d3) (w 0x13ac618886a84c3 0x39dc3ec432d8996 0x6340c487f51112 0x1fd64078185030e))) (q (q (w 0x324a535cc15112d 0xd0c068817107ee 0x28da1fbc1cb028e 0xa47514a378ac6) (w 0x15e42768e8909fa 0x175e6bb85d689fb 0x2ff2536cbc51081 0x1dfc38487651f66)) (q (w 0x302253ec0f30f12 0x77440481391606 0x3c4c43b885b135e 0x15dc2bd884b1a32) (w 0x2e5462a41dd8066 0x4062545c6c9039a 0x160a548cf5d048e 0x11347894a978112)))) (q (q (q (w 0x3fd2566c57b157f 0x16cc2034adb8af6 0x15ec6c183790af2 0x101c5948ff4880f) (w 0x2122203c57b1b06 0x288a424c7d3032a 0x2b342038aeb9496 0x89c1128b4e880f)) (q (w 0x5ec1f98e44959b 0x4a20bdc297052a 0x369c06a83b90042 0x6443e140218392) (w 0x10147064129832a 0x120405f8e7e87e7 0x36c722829d094a 0xefa202c37b0396))) (q (q (w 0x212c2d988210656 0xe040e6823b1fea 0x15dc20288970af6 0x2bac2cd85970b26) (w 0x21ac44b845d0286 0xfcc5df43bf8af2 0x1f1478480f300fa 0x11740a18b2b0ff2)) (q (w 0x3cc1318fa687e7 0xfcc413880f144e 0x101c2bd8897077e 0x7721dfc57910d6) (w 0x15ec5758d830492 0x1f540ca88f287e7 0x93c42588991042 0x129446287ee8f87))))) (q (q (q (q (w 0x36c0bd86650042 0x22643ea81cd00fa 0x165c2c9857b016e 0x15e443584070b36) (w 0xefc1f987c315d6 0x15ec5758d83080e 0x841ae8e44877f 0xd341bd8dc901ae)) (q (w 0x73406d817b1c8a 0xcc2bb857b016e 0xdec2cd85970b26 0x2e6c0be434d95d6) (w 0xd7659b8abb1082 0x2bac6c1824f0699 0x3cc1ae83f30af6 0xefc2bc886b102e))) (q (q (w 0x21dc2bd84070286 0xd36019889b0aee 0x15ec7fa85b306d9 0xd7641b834d0af2) (w 0x19145828cdb0571 0x1994137817b0042 0xd740ee823f039a 0x164c2bc86c9048a)) (q (w 0x2bac6c1859b0b2e 0x20dc1a6803f0af6 0x49c01182bc8043 0x22ec5fe402383ea) (w 0x92442581950592 0x1f44358f131042 0x22642bc857b0faa 0x28ea1a6c9b7080e)))) (q (q (q (w 0x1db43d88b451b66 0xd7644b8277117a 0xdb607382d112ba 0x2be40ba80bf0901) (w 0x164c1a38aeb01ae 0x15dc010859b0b2e 0x101c0e586710af2 0x24b440443bf8066)) (q (w 0x37c409c8d5087e7 0xfcc3268a27101e 0x15ec1df83f384ea 0x101c2bb834d007e) (w 0xfca1dfc89708ba 0x15dc1a6803f0af6 0xfce44b845d080e 0x12940fa80f50901))) (q (q (w 0x101406b81cd0ce2 0x164c2bc80330aee 0xd34203859b0b2e 0x288c1df83f31496) (w 0xdd20fac0331136 0x3d400589251616 0x292c06b802301f2 0x166c2cb85930892)) (q (w 0x8413b803f03ba 0x35147334023869a 0x2dfc5eb80f513b6 0x351448042778066) (w 0x9dc0a3814b1262 0x15ec0ee80231b06 0xfc01084070066 0x7d443b4023869a))))))))) (q (q (q (q (q (q (q (q (w 0x15e443580230aee 0x8e1a6803f1096 0xdb444c41f58fde 0xd342c8802103ea) (w 0x21ac019889b080e 0x39c4d840218af2 0x1f3c3f482d100fa 0x4a4010886510fa)) (q (w 0x15e42bb80230b22 0x864db834d080e 0x8e0a1832b060d 0x862bd8abf0041) (w 0x60420484031501 0x7d607384d3034e 0x9de2138725123d 0xf3c2bf8b971f2d))) (q (q (w 0xdb61758d3a860f 0xefe01a8f890f55 0x225a1f9c471112d 0x9bc44b44058d3e) (w 0x9ce139889684df 0x225a203c65f112d 0x191444b44498cc6 0x164e312866e88e3)) (q (w 0x225a2cbc6250ce9 0x18dc44b459b91ee 0x18de31f88968b67 0x9fa31dc63b112d) (w 0x189423f427f8c4a 0x18fe34c889688ff 0x225a234c469112d 0x189423c446d88da)))) (q (q (q (w 0x11f6312847c88f3 0x225a240c6250901 0x1894352447588ea 0x197632e88968c8b) (w 0x282213cc279112d 0x293444b465f8c4a 0x199657788968cc7 0x2d5a337c6251409)) (q (w 0x2c3444b46718c4a 0x1a6659488968ceb 0x2e4234fca5b112d 0x2e2c44b46a58c4a) (w 0x22f658988968f87 0x225a462cbb5112d 0x18945ba48f398f2 0x24063128bb891ef))) (q (q (w 0x2e6213ec27d112d 0x326444b49318c4a 0x28163128cb493b7 0x225a504c62519fd) (w 0x34fc44b4a3b9922 0x296e3128dee949b 0x225a55fcb93112d 0x18945074a7b94f6)) (q (w 0x2bae7338896941f 0x225a577ce3f112d 0x387c44b4afb97b2 0x2c2e7268896960b) (w 0x225a532ca65112d 0x3a9444b4b0d9c96 0x2c5674788969627 0x2f8258ccb1f112d))))) (q (q (q (q (w 0x3db444b4b1f8c4a 0x2cae3128b8e9653 0x3e52339c6250ce5 0x17ac44b4b2d8c4a) (w 0x2cf63128ec08bd7 0x15622eac5d5112d 0x189480645598c4a 0x47e312811e967f)) (q (w 0x20ba570c62515c1 0x2f444b482f8c4a 0xa60148896817b 0x225a39fc73f112d) (w 0x177c44b4985930a 0x3ee07d88968bbf 0xd24a3c947112d 0x189450840358c4a))) (q (q (w 0x2d363128e809423 0x34ba1bac375112d 0x18941e94b4f8c4a 0xbfe31282fe87a7) (w 0x225a5abcedd112d 0x18945054997932e 0x190e32188969417 0x225a5b6cd5d112d)) (q (w 0x18943024b719a86 0xb5e16b88968c0b 0x225a44ec89d112d 0x189471146418c82) (w 0x43e087889696eb 0x13225bfcb7f112d 0x18945bd44c98c4a 0x2e1e3128c2096f7)))) (q (q (q (w 0x225a24dc6250935 0x189480842e185c2 0xb7e16f88969717 0x167a16ec2dd112d) (w 0x302c44b459f8c4a 0x8b61168896971f 0x225a0cdc19b112d 0x30f444b4b919aa6)) (q (w 0x2e566b388969727 0x225a1e2c3c5112d 0xe1444b4b999c2e 0x2e6e6738896870b) (w 0x225a13dc27b112d 0x18945d1487b90f6 0x232646488969747 0x19b22f2c6250bc9))) (q (q (w 0x1eb444b466d8c4a 0x20ee312883a8f5b 0x365a451c8a3112d 0x1afc44b4ba58c4a) (w 0x1e31280068d7f 0x2924cac995112d 0x18943f540a58c4a 0x1d463a888968fd7)) (q (w 0x225a27ec4fd112d 0x3d1444b45d78bae 0xefe31283be912f 0x3a8a312cf230f95) (w 0xd342d544a38946 0xa646c3434d8b4a 0x11fa5d9c1cb0392 0x28ec67e445388a6)))))) (q (q (q (q (q (w 0x23b47894a3b8d42 0x3d3401a867e91db 0x25443f74bb59082 0x1d043908e2692a3) (w 0x245c18e4bb9906e 0x245e0e5820f0d3a 0x1b1436185fd1b51 0x1e0f080069777)) (q (w 0x2efe43984d110f9 0x182c298837b08f9 0x88c364869b14fe 0x30225e2c05d0012) (w 0xc2c39d86df19f2 0x216c10182631e26 0x37a25e6c69d106e 0x12ec658861d1872))) (q (q (w 0x24446fe8ae11262 0x2f5e0048ce303c2 0x50c5eb8bcd1041 0x2f6634e88371fea) (w 0x208441b81431799 0x1a747fa8bd9000e 0x2f3464b884a979b 0x8343224bcd90ee)) (q (w 0x3440bc4bcd979a 0x2f6e30e85ca97b3 0x83c34e860719c6 0x8c47fa8bcd0446) (w 0x1fbc2798a10979b 0x1d044f58e551132 0xc1439c87350f36 0x98c124884b0656)))) (q (q (q (w 0x14c45eb84571042 0x181c44d805d178a 0x1a6c107883714fe 0x80c3648bcd0d46) (w 0xc167fa8b670446 0x172a39cc23119a5 0x36c0bc479b8462 0x32c41378d5493d7)) (q (w 0x88c31f8607048a 0xc14202887694ff 0x1d0412484e896cf 0x88c31f86070d42) (w 0x50c1844bc5860a 0x80c124884b0656 0x1a8441b82230c0e 0x1cd4182863f1136))) (q (q (w 0x2d9e5b38bc5179b 0x181c41082c90189 0xafc53f863f0446 0x29fe44c830516ce) (w 0xb5e16b85b105bd 0xafc2748bcd0e81 0x101c2ed8e851a5a 0x181c53f82451962)) (q (w 0xc14350863f0446 0xc1420288771fea 0x3844b18f3485bf 0x10d41f58fe0860b) (w 0xb7c11186c90c16 0x83c30f805889d3 0x88c36484e90d3a 0x16410744e985be))))) (q (q (q (q (w 0x36bc30383f10d3a 0x1b2411182df09d2 0x117438e8e0c841f 0x96c4358143007e) (w 0x21dc45b8d7b126e 0x1dc6718ec9106e 0x3004364841506fe 0x180c1f886c906f6)) (q (w 0x1a7431f869b07d6 0xb7e34d88768447 0x18221f8cfd51131 0x1b1a111c2230452) (w 0x32bc3a7861f1152 0xadc596856f12ca 0x17445b986c90576 0xaee34e863f19c6))) (q (q (w 0x14e45aa8e370a29 0xb7c0a18a0689d3 0x145634e88370c7e 0x145419182230d8d) (w 0x20dc789882109d2 0xaec16f869b0d3a 0x1db43b386e1131a 0x2dcc342837f1866)) (q (w 0x132c67185cb0ba2 0x18fc16f886b08ba 0x172c76442239d92 0x18fc67182231ad2) (w 0x3b246608f128447 0x88e31f8ce30446 0xab6533845d0559 0x1f9a15dc3770a11)))) (q (q (q (w 0xd0441444e98372 0x145627f88968a13 0x113a05fc0bf1a89 0x368c603444f8af2) (w 0x10e451a46038366 0x6cc3018c6f0aca 0x180e66a834c8acb 0x181e3a187b90d59)) (q (w 0x180a305c32306cd 0x15ec0d98ac9189a 0xa62a980288c07 0x17da1e2c33f0789) (w 0x2c2c31145f7844a 0x279459c461f961a 0x1b0432588991106 0x9441278225033a))) (q (q (w 0x157429c869b0bfe 0x155430f886b0aa2 0x894362419d8bfe 0x17dc2ff869b033a) (w 0xd24507419d8bfe 0x16c458a424f8396 0x17de5ae8b588aab 0x20c44198fc71e3d)) (q (w 0x3a9a2ffc86b0ff6 0x20dc09d87b30652 0x4ee43b88091096 0x187e33f88c106c9) (w 0x187a342c3fb1a9d 0x17e435847b38592 0x15d62ba88f48bf3 0x265a4b2c27308e1))))))) (q (q (q (q (q (q (w 0xebc65f49978bc2 0x159c62c8b7893cb 0x1fec27d880e941f 0xa7c3f44a7f9006) (w 0x132c53f81870fc2 0x61422581bb1886 0x208457b80331532 0xd044358cc7007e)) (q (w 0x154429c893d084a 0x111c51a41bb998e 0x331c2af85630376 0x6ee50781851532) (w 0x5ba14fc23b04e9 0x61417783b90ea6 0x167414f82750376 0x9d449e82171ece))) (q (q (w 0x6ec7b380330ac6 0xcc59281ba82df 0x2e453241bb82de 0x101413e8a03017a) (w 0x9f667185c8842f 0x5d414880b304fd 0x124423c429f863a 0x111e6718d0685df)) (q (w 0x2182225c64d0f75 0x67c2c643bf877e 0x67e44587db1b7a 0x11e22afcce31cf1) (w 0x15b401e45638926 0x3546d3817102e6 0x15b60298209039a 0x20846188263158d)))) (q (q (q (w 0x2af457447538996 0x1eee122823f1e66 0x1dac3c2858b0fd5 0x1fae5238aaa8fb7) (w 0x12b2501ced31111 0xd9c3a087651b1e 0x21dc8098882941f 0x291e1bd8592946b)) (q (w 0xd6a532cce315cd 0x264a53fcb47173e 0x247478049938a86 0x154c6b2491d9d96) (w 0x19440184abd8aee 0xb2426890248063 0x2b265f288f4958f 0x2c2e433882f0901))) (q (q (w 0x16044bf88e30501 0x21421e841691c7 0x2c560458b26961b 0x2c960c2817304e9) (w 0x2c562c08b150839 0x3772593c1431c85 0x2c9c4594b2d8252 0x2f8c15a8882964f)) (q (w 0x268c1588ec9087e 0xf9c00580610472 0x12d46308b150836 0x2ec46d80bb0b02) (w 0xf9e58a84b518c2 0xf9c05d81db0209 0x147c2d148db9336 0x15fc2a989488a3f))))) (q (q (q (q (w 0x266c564841c9337 0xfc2bf83cf0fbe 0x5ca4cdc185000a 0x2b2447a806b14b2) (w 0xfc68c8185000a 0x15c0278b24962b 0x15402f8172809f 0x6142d28b14964b)) (q (w 0x89476381cc962b 0x3d0c121841700a2 0x2c542bd8ac911ea 0x11ec24b8d19164a) (w 0x6144cd8c831a1e 0x4ba028c005007e 0x266e734809705b2 0x734464c5b11191))) (q (q (w 0x266e4cd8d3c9593 0xac44ec86490399 0x91401e812f05b2 0x320c002899b138e) (w 0x2ec23d849706f2 0x15ec1f38d3d0116 0x8fc564499b91b6 0x1b244e38245132a)) (q (w 0xace15985549593 0x266c08c80991591 0x2ec240847b082e 0x15ec1f38d3d0116) (w 0xacc11c455591b6 0x22c2aa80611346 0xf9c24088db0d92 0x2c9c41942b38176)))) (q (q (q (w 0x284c764455590e6 0xac434982b50aaa 0x268c11c8ee91b02 0x1422b80e10e9e) (w 0x343c6418d3d00a2 0x2c2c23d849506f2 0xf0c05d83e70566 0x14646d805b00c2)) (q (w 0x21da02dc1ad1649 0xf9e41b82b1964e 0x236c15980511901 0x15fc1e78c8080a3) (w 0x12ba028c8db00a2 0xdfc22b8bd30ad6 0x1484202886b079e 0xecc6bc88f48567))) (q (q (w 0x1f7c5f98553075a 0x15fc01f82b3030a 0x34647e742b3880a 0xacc29a8131029a) (w 0xdfc01f8457080a 0xace43583cf0afe 0x2b8448886211bd1 0x1dc20c8ce317aa)) (q (w 0xf3c2bf80e10302 0x6142d288f48767 0xece2bf803f0766 0x2f54290cae11bd1) (w 0x1c241d9847719c6 0x124c257839d0eda 0x11f432f83790922 0x15fc585886b0566)))))) (q (q (q (q (q (w 0x4141bf845701c2 0x14425e80bb005a 0xece0d48a408567 0xecc12b891506e9) (w 0x16aa2b5c17d0262 0x15aa0dbc441036e 0x12bc3b687090982 0x125c64181b7007e)) (q (w 0x11ec435845706fe 0x16420dbcd0f0902 0x268a2b5c7d5032a 0x1dc0d6817300a6) (w 0x5f40c082570262 0x2c2c435856b0f6a 0x125c68784570af6 0x7e470c417388f6))) (q (q (w 0x824739825b0c6e 0xfc20989a303c2 0x7e61bc89c70e9e 0x268c12285951329) (w 0x5cc5ea81f90116 0xde424a839d036e 0xacc641847b0902 0xb4082837f01c2)) (q (w 0x2c02884bd0176 0x14605d8051005a 0x15fc20e852b0d95 0x2ec0858025005a) (w 0x3f5c453417380a2 0x1f540cb8882836f 0x10742bd89c683f3 0x183443a4257882e)))) (q (q (q (w 0xf5412b42b390f2 0x42c012802d000a 0x5cc23d837b00a2 0x22d442842578176) (w 0x15ae2d886428a57 0x9143108d330b9e 0x107420b8ef91cfa 0xb4015800507aa)) (q (w 0x1440858257004a 0x5cc23d837b0902 0xb40f342578176 0x5cc23d837b004a) (w 0x79e02880bb0216 0x173c002856b1cf9 0x90c73488970be2 0xde412b824b03ce))) (q (q (w 0x5cc641847b0902 0x42c083802b005a 0x2df20b9c0510176 0x3b220f3c5550072) (w 0x338c12bcb6b1982 0x12f4233828107e6 0x160464081730b02 0x95a2aac173097a)) (q (w 0xfcc6718555079e 0x1acc005425782e6 0x160405d825713ea 0x5cc2aa83cf08ce) (w 0x206c593881284af 0x15ae2c0885e8aab 0x1e4c642459599c6 0x160465585950116))))) (q (q (q (q (w 0x79c1588d248cbf 0x73472d870683cf 0x1dcc0ec823d1656 0x79c1238bee8563) (w 0xf0c02f83b30562 0x197c4e38085083a 0xac0818ac1083e 0x14422b80e11956)) (q (w 0xdec67180bb1716 0x12f43388493092e 0x95c0b98581096a 0x22c3c982388057) (w 0xac12b8581097a 0x9420e402b82e6 0x19c41bd83d50016 0x5cc2c084b5097a))) (q (q (w 0xae12b80bb0056 0xedc5ee86370641 0x1a8420e88a300c2 0x42604585810212) (w 0x3b24084805714b1 0x11a447184b50b02 0x4260b984bd0056 0xf9a0f3c9df1d91)) (q (w 0x160422b8c810786 0x12f412b80e10212 0x10f40fc410982e6 0x4240b9802b08d2) (w 0x154816837c8213 0x2160428b0d079a 0x12d42c0810903cd 0x12f4015846911c6)))) (q (q (q (w 0x10f4042402b82e6 0x16040128dec810b 0xac12b84bd0016 0x32a2015c0bb02e6) (w 0x295420d41098176 0x12f42c081091bda 0x147a084c02b02e6 0x79e2c0846702b6)) (q (w 0x13c13a805b0839 0x2cac3b983e6809f 0x13c1a681190e0e 0x125c24a83c919c6) (w 0x56c21f8c1708d2 0x106c1e184390882 0x40c0458c8103ce 0x12f40158109000a))) (q (q (w 0x1440b98581096a 0xae05d845701c2 0x11f41e7840517a5 0x182c2b9404f88f6) (w 0xdec1e5847a80a3 0x91c120856c80b7 0x321402e82091286 0x6ac002803f15fe)) (q (w 0x22c2c085650056 0x12ec27388de8177 0xc1c05d41098b02 0x2bfc64280611156) (w 0x1401f808b0212 0x353205dc5810056 0x2ec085411984a6 0x3c4c01f80050206)))))))) (q (q (q (q (q (q (q (w 0x6da05dce590492 0x5ce33f86830c9a 0x79e43b8f4f0095 0x277212bc0e91281) (w 0xc8418e82070686 0x2a4a158c8b104ba 0x62c0798091115a 0x44424f81128767)) (q (w 0xcd402143e787be 0x3612021c5431c6e 0x2ddc23dcaff0056 0x5d224bcc0f08fb) (w 0x11ea24fcb970292 0xe4c46f44b589d6 0x28dc2d144bb811a 0x23cc45e44bd8af6))) (q (q (w 0x147e56788fe89cf 0x11ea2b6c3291fc9 0x1dc4d8457397d2 0x11ec27188de8c17) (w 0x211a271c57b0722 0x39c231bc88b0682 0x338c350465f8686 0x1a4e63480fa8ce3)) (q (w 0x1c1e2f182e516e9 0xd923dacb9b0b05 0x5fa42fc17d115a 0x29cc0be48759176) (w 0x1afe2d886be9147 0x22b612082431659 0x22d645682f51485 0x22d427f82431cbd)))) (q (q (q (w 0x14451d48ad915a 0x1d9441b87490efe 0x12b409881430eda 0x132c41080f31562) (w 0xdfc1ca8e1910d6 0x3b246b589f90b66 0x90c0fe86950d1e 0x22b443b82450482)) (q (w 0x14617a87b51736 0xbd402884ff1485 0x17ac74d8aee80a3 0x126467b8a3e85eb) (w 0xe146d589e50a0a 0xbd40f986c91e2e 0xbd65cd80510702 0x2e6c36488f316ad))) (q (q (w 0x17ac17a85b08bd7 0x1b2427342f5870a 0x1f9c25643859736 0x173c1bf876510d6) (w 0x2e6c26580510b62 0x1a241c281f303fe 0x1dfc7c0888283e7 0xe0417a84cb03e6)) (q (w 0x3f6441441f3915a 0x139e4fc8ec883ff 0x17cc1da8ceb075e 0x192c32e86ab0a0a) (w 0x3a6c34743b59736 0x1e043dc83b5070a 0x7cc265853f1fb2 0x21dc45680510702))))) (q (q (q (q (w 0x18341228884876b 0xebc4fc45eb9102 0x178c347865d0a0a 0x7cc1da85eb1103) (w 0xed65cd80510702 0xe040f98b9b1101 0x91445041f380a2 0xed40f988930c1a)) (q (w 0x41471741f385ea 0x2e6c02882e504f2 0x7cc1c087b50202 0x7ce0f982e51fee) (w 0xed65cd86c90d7d 0x17ae0f982e51485 0x139a17ac2f51135 0x1d9441084b906fe))) (q (q (w 0x21ac2698fd90efe 0x1aaa35fc7ef1736 0x17a435f48818f72 0x22b402881f30bd6) (w 0xe04441887705ea 0x6dc812885280a3 0x7ce16488a11116 0xdfc17ac1fd0b9d)) (q (w 0x7643bf8765095a 0x7cc42946bf81e6 0x134441086bf1fb2 0x7ce0288b9b10d6) (w 0x3c4c3d48b2b1f49 0x1afe67186131d92 0x1ea629e853b15b1 0x2a9a07fc0ff1a8d)))) (q (q (q (w 0x224e42388450a7e 0x228643580e11219 0x344448a865f0399 0x338c53f48ad863e) (w 0x19062d88640916b 0x177a45ecf17045a 0x15dc44148db98d6 0x23ce2bf8f1291c7)) (q (w 0x1f44048f59106d 0x38419484209283 0x3d9409b899b8b22 0x1f243e287d30f8e) (w 0x1c243088a7d1282 0x15dc7b3858f0f12 0x21ac44c88e309a2 0x266c3e349418afa))) (q (q (w 0xffc3e98ab112b6 0x25023e9c1370c22 0x15fc42d88e31b3a 0x9742b688409283) (w 0x38440b872d007e 0x1c243708f6515aa 0x132c4e08f889337 0x19524efc58f0b1a)) (q (w 0x192c1428bd50eba 0x1e8419a86af0082 0x161c4e0874b033e 0x10ac33c84cb099a) (w 0x27020cfc7cd085a 0x162c43185391e5e 0x277c20f819f19ea 0x1efc78987ff0d92)))))) (q (q (q (q (q (w 0x1ffc679899b0f12 0x15f4435857f105a 0x250447185771ece 0xcd63dd888c833f) (w 0x36fc21387d30f91 0x184419a84cb0b1e 0x3d9c2be886b0afe 0x67c4a088e30aee)) (q (w 0x15b219ac19f1e22 0xfc39687cb04ba 0x3d6456a80e1141a 0x1f243e281371eca) (w 0x161e1738cb6885b 0x18440708813137e 0x2c0c48f8bfd1eb2 0x1b84216819f00fa))) (q (q (w 0x250419a87890e12 0x21ac2bb8f6711c6 0x1fe232ac57f0afa 0x18444df80e10b0e) (w 0x1f4581891f17fa 0x1c24370842d0caa 0x25040cf83350f12 0x15f4435857f11c6)) (q (w 0x39220cfc5771ece 0x333403e891f1eb2 0x15f4435857f1f0e 0xcd62bb819f1ece) (w 0x220c216c4d30b1d 0x1d0465e44d390d6 0x109c44145878dfe 0x1fbc37f877f09a6)))) (q (q (q (w 0x15f47b3819f066a 0x92442044d38aee 0x20b42168f030b0e 0x15fc26988570fca) (w 0x15dc7b3857d10d6 0xcd437f877f033e 0x36fc21687dc89a7 0x1bfc3bf84d3100a)) (q (w 0x15f4435857f066a 0x1f540cf85771ece 0x255c1ff84b8866b 0x29f42c743ff8e06) (w 0x161e71a8e6c89a7 0x1956153895f02f9 0x309a357c9cd1439 0x13cc595472d8722))) (q (q (w 0x91c426475d88f6 0x12410d878e8f43 0x1ac4053801507ba 0x5f45a5851702ce) (w 0x1bfc49386f70f72 0x562a187410e86 0x3d02053c5770945 0x232c780421b926a)) (q (w 0x1c6038902087bb 0x66443681f50fe1 0x296c44f44a3910a 0x3940c88fb08f1f) (w 0x154c1e447c5858e 0xffc20189048f97 0xfc41183ff89a6 0x128c7d68193109a))))) (q (q (q (q (w 0x2214436885d0fe2 0x134e3c285688947 0x3b5476547d38b16 0x21b6730894890bb) (w 0x335a471cb190e85 0x26f40ea486d90da 0x21b60d6886c83ab 0x32724a0c7991991)) (q (w 0x15ec60c40d381a6 0x266e131865492bf 0x26fe789872d1d91 0x162c7ec82850f51) (w 0xe8445f877f0d02 0x2abc55687030dfe 0x27360798ad51562 0x208c4268db70332))) (q (q (w 0xe9c3d449df913e 0x1a0c2c58fd9050a 0x1bfc45f877f0d02 0x5f455786550e06) (w 0x279619f80fa8f53 0x375251bc25d054d 0x11d64868a9d08ea 0x190a51dc57914e9)) (q (w 0x1a8413d46439736 0x229634d88a484f7 0xb72333c03f0ccd 0x18fc5c942dd8b02) (w 0x290631f8b94947f 0xfda521c69d1665 0x16044bf43f78012 0x65e0cb827692ff)))) (q (q (q (w 0x13a213bc5790ac9 0xfc17e44e9807e 0x159612488d085fb 0x243a468c18d1a35) (w 0x1a745e8490f8d46 0x29662bd8e9c94ab 0x5ea4a4c57b1291 0x72c566417b8396)) (q (w 0x7d60c981f494b7 0x236201dc6c90075 0x331c32348d9887e 0x293e2bf8a4e8c8f) (w 0x1f6a24dc69b0935 0x2e1c54e47db894e 0xfcc08a4a7388f6 0x22c5e94a758afe))) (q (q (w 0x22aa564c405079e 0x15fc5648057079e 0x5541f78aa2959b 0x219c53a84050012) (w 0x2b3e564814d0afe 0x2b3c1be85b10d3d 0x240a68155159a 0x10144338ac914ea)) (q (w 0x17402b89a30afe 0x188420c41559592 0x554671808b1222 0x1b3a34fc57f079e) (w 0x142bf84a70116 0x13d413a4a75879e 0x152449744f591ea 0x212c44d88091106))))))) (q (q (q (q (w 0x27d42338307106e 0x15fc52f8419083e 0x29d44358a25007e 0x3e7404583cf0d3e) (w 0x82412d469f8afe 0x268c0f08e7315c6 0x2d3c12d4a25807e 0x28947644a75807e)) (q (w 0x22c34f815519c6 0x24c48048c38944b 0x7846f48209039a 0x22dc1218ec91346) (w 0x15fc0458ce3144a 0x5541e78009000a 0x15cc76449318d3e 0xf3c35185350d3e))) (q (q (w 0x24c4417857f02a6 0x5562bf898902aa 0x28740aa805d1909 0x15ce0458005079e) (w 0x212c404892f1105 0xc1c2988539106e 0x22ac4fa824908ce 0x1dcc2bf8419083e)) (q (w 0xf3c50e81550ae6 0xf3c50e8ec90116 0x119c298469f8116 0x10644558a3902b6) (w 0x1a7c1e7808b0afe 0x3cc4c145738ae6 0x5344d388371042 0x17411c81cf0d36)))) (q (q (w 0x4c40a98e8d080a 0x22c0aa857310d6 0x98c4b0817c8d3f 0x21ac38e88371042) (w 0x15d44a48a98905f 0x91c4b9882f030a 0x101411c81cf0d3e 0x5340a98e8d0a4e)) (w 0x22c0aa813100ba 0x5d8ae6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,218254266155014),(3,75868618540463616762929267),(10,6510963001635288078020396248678415),(13,846849518089030855946956030024),(15,1121523315909451977),(16,15101321425),(17,11585118278275161350194),(20,8302030246898272804978),(21,14161666199),(24,69521425914557294315511905),(25,16980386015),(26,9298276019114752237646),(27,16980385979),(28,119859250954267),(29,856730375250625764442864574490),(31,1581239),(32,563003283695091741),(33,69290431231857410485823701071943671825),(37,2332729673507802052770283804803104),(39,529902417668040661903575466123),(40,1121518917392867442),(44,999913480378474635),(45,7896156836882275721362),(46,120410416046219),(52,12618117929805699014681),(54,8191291231262745960587),(55,9187518983037966016681),(56,61964384938171274156474513),(58,328069091987626677916016112658617287688331),(64,3579082731498452025370),(66,64080706283422559432220811),(67,963884132261617799),(71,1950127362490720288),(72,1441187618846343197),(74,7711585785862536986769),(77,10469253137),(79,76473745654660274002067534),(80,86448526675474819022266387),(82,127006881923187),(83,123709756219537),(84,34456525915544701768908806),(85,28110587807869520008265734),(86,86446424282631552240975886),(87,1441187618846146589),(88,9335052420824926757018),(91,1687721),(93,7932969232745121374354),(94,1126024162059640946),(95,1013432525933666459),(96,8486475169636828995731),(98,1974336),(101,65289927079803932852248712),(105,4462657536921223530864991035064458),(110,465519862336850895076083253388),(111,10470162465),(113,1121499123901980838),(123,64987511238522682488291475),(125,846779545558401138),(127,8523382168583600005267),(128,13893034119),(131,117659959230615),(132,8006855315719552426126),(135,9187564043226246914162),(138,8191318252859033870475),(140,106113409425553),(142,604180330333784201347477020825),(143,76473265944722270825103475),(144,1040455771018838151),(146,1292568831142920221),(148,83572547919905),(150,927847086555775009),(157,539799892430658722243904200736),(162,27202970889757340920266758),(170,120410416275595),(172,5111711971772808855189187672096916),(173,123709286916303),(174,981890281547448353),(181,8228243255208392794269),(182,3579082725450198745120),(183,9335047882586253582369),(185,7626810007714493832351594782195768),(189,66498631651092862805975184),(203,436899746691596305),(205,9335133487815699374194),(206,9335137989215363416119),(207,8228234247457905778832),(208,4612122915974116999197),(209,12987016787981636935697),(211,86744006622064544204726294),(219,9298276029016866521177),(221,9335065932719696273441),(223,932343539290988678),(226,222104838832168),(234,1324190234526932998),(237,117661637206151),(238,123710024974492),(243,5111706996737730259243737069240352),(247,931039717331005828323848421448),(249,188590712355583382149785844061628555981555139892437024),(250,436896997912879129),(251,13825900716),(252,15033565217),(253,8302034751046783672473),(255,871585956698595177194806755360),(256,128102769434758),(258,2535578526833910179499284229259290),(261,3394610782210772647958),(263,16846266539),(266,75264635128894884081246356),(267,8338914727845095194738),(268,1414190210337841178),(269,708131022021781000390548045841),(271,9224214310602019102867),(273,9335183041708808675494),(277,14967038048),(278,1139547609687761010),(295,9335169523759543853171),(299,11437526309087280939033),(300,16174817296),(304,11585073224685896048666),(307,1121520016166199441),(310,968375087236817043),(311,100617462112370),(313,102816485367922),(314,105563586428961),(315,1013428127551463581),(316,100617327632498),(317,1017931725836279922),(318,127558852591731),(319,819754100241612915),(320,8892330559207405863110),(325,14020088496554242416693),(327,106390084357094681826557981),(335,5071147151356616597222010668662899),(338,11437499272096421175334),(342,36574249204354882725953561),(343,8597025012095827361942),(344,6288166019996340942775882340565047),(345,131956832157786),(346,9150621010532305518689),(349,1117015867454496920),(359,1441218405574451232),(363,9187564036076602826866),(366,8523364149785433104498),(367,16980598874),(368,842273745229897842),(372,571996609764109550677863374870),(375,981904030141407347),(376,5755798532196380442646),(378,127006881947814),(380,842273747176202390),(381,1116998273120780440),(382,9150454358654194024600),(383,75564800543959236167942259),(386,8523377664432269901847),(387,8080619774019407945867),(390,1121499123834839191),(406,103372345069028722682322966),(410,1004423125910388880),(412,14905532195049669197853),(414,127008761110697),(416,16980123835),(422,8302025743846790660240),(423,13825900712),(424,12953559197),(425,12885172249),(428,1139533315029967005),(429,9298280541962477576307),(430,4523440386501836109656362402119705),(431,309519770017737215012013080598),(437,15101321396),(438,1121502422638174368),(439,1008919579114192929),(441,972895730972352647),(442,842273747041992818),(448,15101321385),(449,70125962426643834552836167),(450,9003029044096224927858),(452,139103657795805),(454,999920627204333703),(455,7969808679346279465096),(459,127008761372807),(461,10470228001),(472,614091105863399086081110040744),(473,3210026235240592629789),(474,8486506696482615648370),(478,15237447501882203758617),(479,41875712414885004146464739614200889376),(480,981890282352754721),(482,7121285473553672781938),(483,999901932754788494),(484,1013430876330533017),(488,8043645190834743615543),(489,5071152112486945073019558468599923),(493,34760233285631687147348018),(494,10588976087196683132960),(497,25390430908734917042307085),(499,381131705011954687059855483829009095147526),(504,136354474958935),(505,120410953375858),(506,5071189251595002462039626947493910),(507,6899897523071393882256),(510,968374537145335946),(511,29319698144468332349489177),(514,16846119026),(515,136905640812658),(520,544759813907237043329574289551),(528,571983612040409045366091284506),(529,100616723685511),(530,105563586494497),(534,12986944724889504055321),(536,1022573837773095336522956595222),(537,554652147266809534891753209882),(539,549711271611549216140074008714),(542,116562259992721),(547,8523359645634908962931),(548,139104664068210),(549,37783396492984790827851801),(551,123709487816849),(552,1008923428546789520),(553,4868335444997506042271882347151475),(554,594278926894230729243063615630),(559,1139548161054736572),(561,126457663143994),(564,118211795902578),(566,120410819158130),(568,1126034061355532402),(570,8523364149783218405490),(571,1085487920612253835),(572,981902380739747955),(573,127008090284239),(574,1121523315238363340),(575,981901281160478835),(576,981902380672106611),(577,8302030243050049241230),(578,846853145309220564801958363154),(581,1004405532852011147),(582,28110329535413350150782982),(587,1121528813870309583),(589,626471714886888568383459295347),(591,66196068168295132548989075),(592,136904768463029),(593,8855446079358685610096),(600,9335174016363853611176),(601,977399330801049742),(602,1121523315909517519),(604,12618009843414642122777),(605,8191331768057909076103),(606,9335092956520511045839),(607,69823805015482129299202182),(608,15033958433),(612,9335038907277064642675),(617,874040981626041832441477595162),(624,36271058496239748084465688),(625,1040455223410811022),(627,136905305407657),(628,1013427576855863319),(632,119311441690777),(634,1085489568873054241),(635,1085491220153868441),(637,36574249208860685067837495),(638,8302003195060381950066),(641,1117015867454570701),(644,869297544634531894),(650,1121520014421336178),(652,12765664862997775466555),(655,517287690242628605853346771535619414253600),(656,74962256293718160636829811),(658,916113412467674390415538610231),(661,708176663915698833779585720342),(663,123708950913169),(667,47152719195987748139311136),(674,960679252996382753288379170833),(677,37480131907820816024797212),(682,539798078894022058797917536278),(684,9335169526510470668403),(687,8523359645634909036659),(688,75264524637605818181296335),(689,995415378779332723),(690,9335174030109829619916),(692,1059731987518848873676346228762),(693,1085494518957662415),(694,1414166021082071069),(695,109413756493959),(696,1135030266232520860),(697,120410953343115),(698,123157450194977),(707,6863017558367844589683),(708,1121528812863299737),(712,1499200),(713,1135043461982617715),(714,1085494518219399283),(715,1135041810500321395),(717,842271545871089778),(719,9334894774494520754291),(720,594278322246790425846043771022),(729,134705409581170),(731,76473708761179823164465352),(734,122060489023623),(739,1558296054712647739),(746,1017933924591100018),(747,75264524642104469267742834),(751,6936818045460960821362),(754,846825948315760485068392259672),(756,136905372663977),(757,9187482971283310059634),(758,1288147151373213722),(759,16980361330),(762,37783101318056363772248104),(763,1085497268072366281),(764,14020088496555383291949),(765,5132068666241187709777788271796374),(767,554663031953063579293235757111),(769,75263934238195073376559248),(770,8855504620655008465011),(771,1445724207648178236),(773,644050484600242198),(781,37782289463144991978422294),(783,36574286156377732552261664),(786,9150449851753615007760),(790,226503757856800),(792,3394610782212584636438),(793,10469515297),(794,16779059415),(795,1008909129190473792),(796,7859263322892843270280),(797,138003944464498),(798,1085456031352553616),(799,16980598898),(800,1099004767882682482),(801,1017936123883069554),(802,1135045109437907059),(803,554663031141388825653586690108),(804,102266192576654),(807,13872496542212319518776),(808,113811937222791),(810,2066283061724913549334),(811,103916131229862),(812,7504798598752878630140239046606888),(813,65588468875105984730890262),(814,136905641074802),(815,9224214309501433757843),(816,7505115550092362133623752429551632),(817,842273746773524594),(818,9224493548622994382962),(819,9335174030109896532046),(822,837770146072289395),(823,76473782579684614801621107),(824,16846184635),(825,74962440720620453369135219),(826,9187564043225643262066),(827,1441288233086795808),(834,1417295),(835,616563660990083490834089107660),(841,6899856995072794116210),(844,9187564043226247241842),(848,16845856882),(850,5071152112789361031424639741034611),(852,849264650346164774728439889952),(855,571995401576583102792582938762),(857,999913480378310791),(858,1855619398804881440),(859,9664208929),(860,1884340),(861,118211392749703),(862,1139547611030061170),(863,74958013047124220634210396),(870,213856219643910),(871,69521425946094037854437510),(872,216055242899462),(873,213308745809960),(874,220457719136328),(875,222652312666118),(876,224851335921670),(877,224853617901608),(878,3449143),(879,3514655),(880,3547451),(881,76473450457220447221768399),(885,3350805),(887,3449113),(888,3514649),(889,3547417),(890,102816619585650),(891,3416349),(893,37782510941179011878092822),(894,3547421),(895,3383583),(899,76171514154702476680700019),(900,3547423),(901,3187043),(902,36270136028414079079350296),(903,37222846517228019213326997614924824720),(904,126458401448087),(906,1819510327235371014),(907,234211372765085706),(908,1040433231030558870),(909,3186995),(910,12214525975),(911,136901546647641),(912,3383607),(914,1292586425543950368),(916,3547447),(918,74962256293718162717466831),(921,3350841),(922,3383611),(923,3416379),(924,1121528813870399659),(926,13872496542762679066649),(927,846779544820039794),(932,3547457),(933,222656742391880),(934,3099395317538511470598),(935,67103279131938002254094475),(936,16980385906),(937,537320987417808517285672173590),(938,436896997308579865),(939,1837521980254511180),(941,3099404326940615180298),(942,72544072590571531473723507),(943,3481935),(944,36573363643530361193046038),(946,3383639),(948,284755528881373903497283764246),(949,3514711),(951,1288112512663248928),(952,292766964819116057),(953,1035941726299537547),(954,8191349784105417564358),(955,3514715),(957,614091105752682590642139422918),(958,8377184874557362683904043621482583),(962,3514721),(963,76171477306276165937881288),(965,113812339654689),(967,9298276037806449909872),(968,940872213068901044927098134600),(969,8191336267258550116494),(970,1139543211977171104),(971,3383667),(972,3416435),(973,127558852821163),(974,1288077326546059289),(976,131951127035968),(977,8892344075504718160017),(978,1139531116678127770),(980,20106885871129542798737606708272775190),(981,36574286124867380446691360),(982,5071218968805516983999274190823538),(985,36574286156377732552253472),(986,1008928926708908146),(988,3416445),(989,136905372786904),(992,79172421296209),(993,6369280797389296321101713841291323),(994,4612203968122623287321),(997,8302021235300099137689),(1001,30409133005208674505372812331022811162),(1003,131951059656720),(1005,71284395073505132211378290059744043040),(1007,113811735674913),(1011,117659959230487),(1013,5132066196709777698117437411999896),(1017,139103321661585),(1018,1117006517511323681),(1030,131954281717904),(1036,10552375365460568571926),(1042,1117024664487215239),(1050,4611951758295341178902),(1052,9150666051479267647654),(1053,837770146273615987),(1060,1035933477075992609),(1063,13023964301730452537376),(1068,16108011726),(1070,36573216069578322816008206),(1071,2398346976348357214230),(1075,14899699826),(1076,69823657405504043890573454),(1078,1013431975841865881),(1082,292764764252356622),(1085,8892371096552592826482),(1088,1878069771875745884),(1091,9187491980683735859360),(1095,963868736749756550),(1097,4543799551108154024646519560601626),(1099,1121515066619011186),(1102,15101288562),(1104,1040445322906222615),(1105,2213875024315052933142),(1106,1139534415481421978),(1108,14832836817),(1109,999912930287362190),(1110,75564800543951538042912902),(1111,1558357077675171922),(1112,1396163716999209010),(1113,1288079525166710806),(1114,76171514199764863515476083),(1115,999912930488696977),(1116,238048629948448),(1117,157784281120800),(1118,9335174024063052259442),(1119,3449209),(1120,3088705),(1121,596758433233301089616807788576),(1122,1121515066753458290),(1123,1139534415481405600),(1124,619039540921062265702191349874),(1125,2892063),(1126,194073399132182),(1127,3088695),(1128,436899747497369629),(1129,1126020315916681355),(1130,1117024664621293736),(1131,9150666051479267770566),(1132,9335174024063186772175),(1133,6899906534668695027826),(1134,684582881179615246),(1135,8191331766408306016398),(1136,119860392173706),(1137,6511272506593640068554884049764378),(1138,100617461899402),(1139,10551947485560669921312),(1140,86441775180671684853588023),(1141,999913480377655311),(1142,16712016078),(1143,55617339620467223978008608),(1144,1288079525166710798),(1145,16107954395),(1146,123158188392481),(1147,9187460451637516640371),(1148,8302034746099316695182),(1149,11437526296992653131814),(1150,1860102650487038007),(1151,7708108006276379231926934898696224),(1152,623997043586536433429639331955),(1153,116010826260627),(1154,1288082823433101326),(1155,8486488679886492393677),(1156,2629947),(1157,37782510824073876493189162),(1158,1040449725315334286),(1159,1013430325232271517),(1160,127558852821175),(1161,292766963275579406),(1162,102815814008966),(1163,76472675504793974727721098),(1164,37783211944482009621430304),(1165,1139513522008596634),(1166,299610809352780439751368302624),(1167,1288072926284922897),(1168,4612172457769041354784),(1169,209461327659040),(1170,102814874558598),(1171,3383643),(1172,29319845736440270149992480),(1173,2580767),(1174,4612208486017445404701),(1177,8302034752697594929312),(1178,14352854951277199802385),(1179,1040449725382910154),(1180,986406530055225478),(1181,1139534414675706009),(1182,139103322218696),(1183,986394433817034909),(1184,126034796857414182844719159),(1185,106115288629401),(1186,76472638732920062094139546),(1187,69823546729544850863652978),(1189,36574286156372784414244886),(1190,309521584070535900715876286496),(1191,2629943),(1192,5608102962622602936342),(1193,1032517555239932545706618224699),(1194,2810167),(1195,3449175),(1196,106114147655833),(1197,3247018808625516986390),(1198,309521584070549423609117614102),(1199,1013430876330262673),(1201,127005875388566),(1202,9224471030625125965938),(1203,9150593984536427307062),(1204,15032655901),(1205,9150593972441799458873),(1206,12953485480),(1207,213310893555784),(1208,1040434330541932691),(1209,1581236),(1210,1126006022265520301),(1211,106115557187752),(1212,1004406083547447435),(1213,56826413423925238221193362),(1214,3579082729848245288992),(1215,1085485721589457035),(1216,37783211921949166198521888),(1218,990912328974811250),(1219,842273747645841542),(1220,16980361435),(1221,16779059407),(1222,3416411),(1223,9335169526511208890573),(1224,34760011924706101771681818),(1225,104576695600647841765367834),(1226,1085494516138827890),(1227,9335174024612338540658),(1228,100617394946215),(1229,34758794281953104350101526),(1230,3247018808625516978190),(1231,1292661194280861752),(1232,127558852591799),(1233,127005875323022),(1234,10551947485560401297437),(1235,1135012671697158205),(1236,1135012671898730676),(1237,102815478431883),(1238,9261130318940826394688),(1239,138548934615101),(1240,292764764252323854),(1241,1121517266045149308),(1242,47521726481594169395975816303884779526),(1243,15101321294),(1244,8191327264458348617875),(1245,8523382168583667310797),(1246,1966183),(1247,1117024664151597271),(1248,1139547611097399374),(1249,594278926894212714844285698190),(1250,1135030266030686301),(1251,1080987070167130256),(1252,8523395675534191108231),(1253,287236849089221411937397956634),(1254,20106885871129542798877218848020627482),(1255,986406530055766216),(1256,3039543),(1257,1126002723596443802),(1258,1139540462861721661),(1259,12416614572),(1260,842274847224807566),(1261,1121520564580032626),(1262,16174710956),(1263,337599988720117791765793691190697963216922),(1264,127005942538291),(1265,37222278560237887437003879249375002760),(1266,7121285477951719293042),(1267,136352327213111),(1268,9335065933273478987933),(1269,66498779238556251163148428),(1270,571996609764109550677930729494),(1271,102265722617994),(1272,1121523313359126711),(1273,4611978784841578840090),(1274,132505379938511),(1275,8228090129521117946003),(1276,136904701427881),(1277,126457663193152),(1278,9529810983),(1279,1747449987975569480),(1280,968387732693991562),(1281,9298276029017134923869),(1282,9224214310050988122227),(1283,11585073225236054728730),(1284,121510196109427),(1285,1103481976277581939),(1286,927841588460568591),(1287,4543789635497179511834287284682774),(1288,76171514199764863649734771),(1289,1085491220020134095),(1290,100617461899411),(1291,1085494518890602715),(1292,83568722632727),(1293,1130536013192208592),(1294,1040449725315760270),(1295,1013431426891849943),(1296,3210102802481504583694),(1297,16107970783),(1299,1117005966950203407),(1300,1292601816894627872),(1301,616559126411297644121521619088),(1302,100063678767129),(1303,1581110),(1304,136904298930380),(1305,1121523315976339628),(1306,554663028300166861996138143766),(1307,1396214294534086678),(1308,123709890977992),(1309,1121520016703504534),(1310,9335178535360402260177),(1311,1139531664957284466),(1312,1139531664151781490),(1313,1139544860908806301),(1314,1085491219147604166),(1315,1135043461982560371),(1316,846825948315481241548315213846),(1317,132506252378321),(1318,1098981675721973874),(1319,616566985831266862540575596744),(1320,74961702850856956909060248),(1321,8080516178031825715357),(1322,1139544860908806312),(1323,837753097467387927),(1324,1013430876934668495),(1325,8117522250671699763352),(1326,1139544861244612796),(1327,8892344075503846113422),(1328,69521425946094587946270859),(1329,436899197539819542),(1330,127007485649011),(1331,1288077324331466777),(1332,8301967184405774606478),(1333,842266599142613106),(1334,927847086824210465),(1335,3394610777814538125334),(1336,27506161805062804009533446),(1337,69823509831548701609443443),(1338,8855274925528133533811),(1339,75566055071195379099353292),(1340,2066283061724913516558),(1341,76171477063056495614435442),(1342,13023797680640209903648),(1343,623997044324473768516387455091),(1344,29319698144468883111936022),(1345,1139516820946133145),(1346,123709622419609),(1347,1855549571292463129),(1348,1135039612819579088),(1349,9335151502214208848040),(1350,1292586425275514912),(1351,3579064711049474424846),(1352,794657),(1353,1288061931168702486),(1354,8523377664984039940300),(1355,8265145767599912657039),(1356,85772108693537),(1357,96718677800160054364004384),(1358,1040449725517127830),(1359,12765709902292852490266),(1360,11409891470),(1361,999913480378343563),(1362,1562802403186245664),(1363,29319845736440270149648410),(1364,8302007725051442626717),(1365,75264192533143952200892568),(1366,3209985700644520198170),(1367,3579064711049474424854),(1368,3247018808627060539418),(1369,1085494518957400233),(1370,12987052816778052313120),(1371,869297543762387097),(1372,9261387053816064991401),(1373,9150512907648506642489),(1374,1013430326775996573),(1375,842274297670320242),(1376,8191336267808910180550),(1377,1085491219147604103),(1378,1013416031648391321),(1379,36574175444400187866800160),(1381,69521425946094587946287304),(1384,1121520017039089872),(1385,29319845736435871566536763),(1386,1288077325875019802),(1387,15032918049),(1389,15436882143),(1390,100615448084504),(1391,15827824379233628250182),(1392,8523413677836462268531),(1394,8560329705974331457736),(1395,127008761307271),(1396,1121530463808970968),(1397,1098993770350174322),(1398,12953485484),(1400,1558296054712582203),(1401,8302021240799134081227),(1402,1121530461929537689),(1403,10200997911),(1404,73752592536779443454320793),(1405,1121511768487010418),(1406,12953297049),(1408,1121528814205984976),(1410,14698602610),(1411,9335174030110903509197),(1412,1135039612819472588),(1415,5050916748228279694518374927663136),(1416,1540340479806816278),(1417,1139547609687883890),(1419,1013431975707648145),(1421,1040449725517127703),(1422,596758433233301074223644999712),(1423,75566165747153472748888179),(1424,1288079527045734425),(1425,9298280541963484373200),(1426,8117481711128026448011),(1427,3357676757270472687638),(1428,9335133487815766483058),(1429,74962256293718162583183475),(1430,105563317993505),(1431,344407298161287724538416036308078697906198),(1432,37783396492986988710068253),(1434,12618009843415447429145),(1435,927847086018904097),(1436,36574286124867380379582496),(1437,13651113095330674655303),(1438,837770698042974323),(1439,7785363769252576936051),(1440,1292599617871151129),(1441,869298643475431581),(1442,1540297598853333017),(1443,75264524642109967228846280),(1444,138548934844507),(1446,76473782579687363916177523),(1447,102266863689843),(1448,136349642858551),(1449,127008760471591),(1450,139103053611165),(1453,1085494518957662409),(1455,7626493056676983223126425174900808),(1456,1135039612819472525),(1457,1040432130579177622),(1458,1135039612752363721),(1460,4543794599350173905209930653237384),(1462,1121523863517569138),(1463,4464548965583463874585),(1464,73752629421246646180028530),(1465,127008761258150),(1466,9298280537012527595635),(1467,136903762043084),(1468,123158188458017),(1469,75564763627946491797192819),(1470,3579082725447983906838),(1471,842273745968218226),(1472,9224218816401005322374),(1473,968358042658750598),(1474,118207768879242),(1476,139103322169458),(1478,9335065932723656450247),(1479,9224493557421100908658),(1480,1139513520599122034),(1482,9335178522162302787698),(1483,121510733349021),(1484,604182144829358803409194680434),(1486,1121523315976560841),(1487,75264524642109967430238414),(1488,136903761952921),(1489,76171514199764863985188979),(1490,950359589014364275),(1491,11806479192865622130720),(1492,1441220604597854240),(1493,1139547610493149365),(1494,9335178535359059812533),(1495,1139547609687875765),(1496,436896997980028953),(1497,134702456807590),(1498,62478827583191692497053982257784356942),(1499,8228090130622240235674),(1500,11843647428077900193814),(1501,76473782548150619974631605),(1502,1121498024323219628),(1503,9150593986729276547159),(1504,6604326222345617539098),(1505,113809252540554),(1507,37782510945687009954848800),(1508,1117024664487215287),(1509,5050916748228279694518374927654944),(1511,10551947470167238508569),(1513,9224358438986180673678),(1514,1121530462130856089),(1516,66497856869814173953056908),(1517,1085497817828180134),(1518,1044962122311327951),(1519,69521425959608685430431946),(1523,1139547611365736648),(1525,1126003273486229651),(1526,279803768429039435723697618954),(1527,123158188490785),(1528,1126034609567867034),(1530,93696068076206599713513494),(1531,76171587896662019047801018),(1532,14020088512500852293692),(1533,37782289463144991978422286),(1534,1288077325875019790),(1535,999912926259847243),(1537,36272091640008665385730100),(1538,121510599155912),(1542,1135039612819472587),(1544,9298280541962209190092),(1545,9298244502719494168718),(1547,121510196502728),(1549,12987052816778589241376),(1550,1040455772629557383),(1554,1040449725315375251),(1556,35063091916325800731099158),(1558,1121523315305160857),(1559,981868287690989591),(1560,12618090910408166268950),(1561,12618090910408166268998),(1562,5030594721826719419175362844950680),(1563,999918978607997129),(1564,1121515066753458342),(1565,34760011924705551143452694),(1567,16980361403),(1570,2066283061724913541134),(1571,1581135),(1572,1085495068377948360),(1573,1121528813870399686),(1575,1121523315305357481),(1576,9335137992516986142927),(1581,1121530462198112440),(1582,111611974123661),(1585,981870486713802769),(1586,563003285641371677),(1587,1116992773347090489),(1589,103916399558813),(1590,224854087524358),(1591,123709890822301),(1592,8302034751047790559389),(1593,1126002723327918234),(1595,29319808829438023770046493),(1597,3579078226249557434385),(1599,1004405533187612826),(1600,999912930287337611),(1601,981904030141407378),(1602,1035927981263011974),(1603,12685050024),(1604,127558852821161),(1607,26297162157928486757777430),(1611,1687745),(1613,1126003273486385299),(1614,544755278406032920444406988938),(1616,1040448076048335047),(1617,10403111055),(1619,534854175943384603354314457224),(1620,13892731023),(1627,127005942538390),(1628,67103463608387038451679386),(1632,1040455773166624934),(1633,1116998272919207993),(1637,9187446934790850674869),(1639,127008760782983),(1640,131956025802831),(1641,1121528813870399654),(1643,8302034751047723122845),(1644,9187518998980616093849),(1647,75263934305763913543311520),(1648,121510666264714),(1649,1859699),(1650,576949579732933302138698842246),(1652,8855378513267365576845),(1654,1540279456911474743),(1655,8265006121920630620221),(1656,3209985700644520198158),(1657,927843788289327131),(1658,12987070831177165439005),(1664,100617260572807),(1665,9298086840439994327101),(1666,1139540462862303419),(1667,8523413693231168536710),(1668,1126002723596443818),(1669,1042415336882693115867868577814),(1670,6899906537418346700947),(1672,137451504246938),(1673,1126002723260792986),(1674,136901614207129),(1675,1080977166776803345),(1676,12886179873),(1679,1288079524898250777),(1681,1130531065322496166),(1683,9335178522162168692904),(1684,118209782366343),(1685,9187577554024525258919),(1688,9187564043223428407462),(1689,12080996520),(1690,12416614571),(1692,56826413423925238221193367),(1694,117657945956491),(1700,16174710952),(1701,1974452),(1704,3394610782210772647950),(1707,74054934541520611004530822),(1708,12987016787981905813536),(1709,1135039612752502985),(1711,8892344075504718643412),(1712,9335174027362191507637),(1713,75869135098843875815719068),(1717,136904701657257),(1719,69823657423518442399604878),(1720,123708951314577),(1722,5091454329735835829346296296702086),(1723,1121528813870252205),(1725,15503999145),(1727,1121502422637977753),(1732,230281935322067132098109628426),(1734,123155503587415),(1735,123159664853081),(1736,981897980947316763),(1740,8191336267258751205514),(1743,1121528814205788361),(1744,846816881224440323224990384150),(1746,9150449853955188408377),(1749,1008925627905581208),(1750,119861331779735),(1752,2877773149089082458118),(1755,9150666030035837517881),(1756,9224371956378910826579),(1757,15637840044),(1760,113810863341714),(1761,101167351849095),(1762,136901614297260),(1765,36890296136796300583487281444680253466),(1766,9150666051479267508390),(1767,117657945710681),(1768,986402681496584334),(1769,12987016787981905428497),(1770,113809252540550),(1773,981870491076845706),(1778,119857237205085),(1779,9298140911124588765262),(1781,842273747646120104),(1782,8191336267258549878922),(1786,224852074258438),(1787,75564763632450092364177547),(1788,6899906541816393212058),(1790,127008761233591),(1792,9187564043226247192749),(1793,10201341985),(1794,113643639274792352479641625),(1796,67708074110159690749141139),(1798,3210102802479558344718),(1800,1126002723126616234),(1804,127005942538418),(1806,124528657263935275810693152),(1808,113262180835386),(1810,1139513522210095258),(1811,11437499272096421175318),(1812,34759827313132582266470429),(1813,34759827313132582266470426),(1814,1139544860841803964),(1817,1126003273486409875),(1818,828762948898177171),(1820,136903762042904),(1821,3039519),(1822,10469466139),(1826,544755279439118145865691332752),(1831,1396163716999208998),(1832,1288061932712206361),(1833,127005875159091),(1834,1441187618913443865),(1838,41875225666782005104206695762565955729),(1841,1035911484024561697),(1842,131955221282874),(1844,1474705),(1845,1837537373954220104),(1846,6863017558368784269427),(1847,1121530462130905259),(1849,1117024664487215270),(1850,9187491980680044454033),(1853,37782510950181810334679046),(1854,932347388588277895),(1858,1121530463808970936),(1859,1121530462734844057),(1860,1013428677307007121),(1861,1013431972486389905),(1862,16779010255),(1864,1396207697397170198),(1865,36574286205931623916429337),(1867,213858702778378),(1868,101716839465128),(1872,9224385467731911786650),(1875,11843327642267988451354),(1876,1950108670390173710),(1878,14020088509750865256508),(1879,15237573608169932406810),(1880,9187491980133442781341),(1882,127007485935751),(1883,1013431976714698841),(1887,292764215704494094),(1892,1966310),(1893,11806461178467179749408),(1894,9150404801458388541468),(1895,136345952133207),(1899,13651113095329869389874),(1901,1004406083547275403),(1903,100063678832697),(1905,8523413693231168675974),(1907,1441187618577784864),(1908,113810863366283),(1909,1950106471098482714),(1910,37782510891613025684635670),(1911,3357676757270472687630),(1913,65590940765836210233147406),(1914,3579060206902842753046),(1917,1896107256035295254),(1919,1589820698388570126),(1920,12987052816778924843040),(1925,136343804387383),(1926,75264635291046463315312792),(1927,309519770017737215563647942678),(1928,1966159),(1929,1966286),(1930,83567246254135),(1931,139104933027954),(1932,1121530462130839705),(1933,1139547609419391129),(1935,3579078226250094272541),(1936,12618469225971206258775),(1944,8892344074404871397580),(1945,1121528813870317752),(1946,981902378725490711),(1947,1445703312900284454),(1948,1121498023584923801),(1951,3579060199205120696358),(1957,62266653421680964301078556),(1959,138553095626845),(1961,9187582049376271835308),(1962,8301904130713262031001),(1963,1080983769819512859),(1965,1581168),(1966,9664471073),(1967,85771571437601),(1969,136353803935833),(1970,1288082823701569558),(1975,9150566962938663632993),(1977,5132068675008150598438717417259160),(1979,9335174024610325127337),(1982,871584748658467005220858331168),(1983,1139547609419407541),(1987,708163969013839111175342243872),(1988,9298086840441269624910),(1989,284752808613717738307371589654),(1990,12987642788330043277344),(1991,284752808613717738307371589657),(1996,34759975017706603835293718),(1998,14899962043),(2000,8523373161384681005198),(2005,10552519480646496944150),(2007,616564568016516616730908983448),(2008,309519768837001462063827255318),(2010,138546586230899),(2012,1884239),(2014,67103500542411981100499098),(2015,557140121178963533485944602778),(2016,981868291314892833),(2021,126458871267424),(2022,138553901826172),(2024,136354877866097),(2026,123153423212631),(2028,12987070831177367224352),(2029,14905261979072161218600),(2035,132503702003891),(2038,1884329),(2040,13651572463043227607090),(2041,9298244507668504617179),(2042,1884366),(2044,131956832206944),(2045,9150666047630171045977),(2046,9150593984536695742522),(2047,136353804386393),(2048,1884353),(2049,1687665),(2051,1585329197751664657),(2053,131956831944768),(2057,284755528844466903997535723542),(2060,12885696545),(2061,8191300207120281772121),(2065,194068164837408),(2066,36574175444400737622622240),(2071,207262304370720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ac51c8fbf02b5 0xf3c02e857f0832 0x15d44b945278116 0x614293869f848e) (w 0x11540278530905f 0x15fc20c8009138e 0x1742b983cf0116 0x2a4c404404f848e)) (q (w 0x12bc41b876d0e12 0x14c43f381b308ae 0x13c51c83c90a4e 0x15fc640837f1156) (w 0xf3c02e8bd30d46 0x5542b9886b0116 0x2052027c249105e 0x1d2439483691c9e))) (q (q (w 0x12bc07989668a4f 0x12a6435876d0952 0x149c15f812b1985 0xac2488a110952) (w 0x73c18380db08ae 0x18843cd85cb00ea 0x21ac640837f039a 0x1014671869b02aa)) (q (w 0x91401e841913ea 0x1445585730d9e 0x13c2bf8a5f11ea 0xf3c02e8bd308ee) (w 0x18a03ac23f0116 0x33a206dc209044e 0x22c06d80631542 0xc1e4548fbc80c7)))) (q (q (q (w 0x10944d38a0f1095 0xe3c14b87e702e2 0x42c1838e6f0d22 0x10f404c80970cd6) (w 0x178c6dd825b1ae2 0x14c11885cb1ce6 0xdfc00480db00c6 0x1436784191902)) (q (w 0x21ac351869b0afe 0x101467181550ae6 0x22c02e83cf17a6 0x2262027c075009e) (w 0x208442588371536 0xa9c40a405d9136 0x1db43a4872906ca 0x115c5104063895e))) (q (q (w 0x36e7ea8ab080eb 0x55620283f30a65 0x1d3214bc2cd07cd 0xc1e153864f04ca) (w 0x320a1e7c27b042d 0x199416d84779206 0x78469844a9918a 0x15ce2bd89328a4f)) (q (w 0x178e1648bf50d01 0xa344eb823f1445 0x9c0128dc3057a 0x79400289ee804b) (w 0x27cc7e64027804a 0x34cc4728b2d13f6 0x8e41258203048a 0xfc43b814303be))))) (q (q (q (q (w 0xcc2bb857b000a 0x118c0138a23004a 0x292012c57b004e 0x292013c1e50ade) (w 0x27620efc1e5005a 0x77c15e826b0abe 0x942bc857b004e 0x1bfc2f6402783ca)) (q (w 0x16ac0c283690e82 0x4c42388b711b5a 0x276432b8bb71766 0x1bd42c880210d92) (w 0xafc33180f905c2 0x15e42bb81e5157e 0xfc01381dd004a 0x253c1b4402595b6))) (q (q (w 0x3e67538366804f 0x3a5a023c0470e2d 0x86435841df80f2 0x36e42c541e58666) (w 0x1d1c3b287850956 0x4c4da42198e82 0x1dac08980a1095a 0x22c439386f10dbe)) (q (w 0x3c0a2401381ca 0x28602281130142 0xea4007853d0919 0x44c088858b0b1e) (w 0x11439386f10f0a 0x64c62282a70caa 0x5041f3414581ca 0x24142c5858f001e)))) (q (q (q (w 0x1b7c3c2811302fa 0x3e07281930de2 0x50429e8627154d 0x1c6c36686d504d2) (w 0x123c06486e70dd2 0x4441d580110146 0x28e14281930226 0x14f41d383070151)) (q (w 0x162c2c78141002e 0x1bfc3c4817d120a 0xa1405186ed0de6 0x1c9c39e86830552) (w 0x3940a2800f0f5e 0x169a051c4df0326 0x92c3d040a98aee 0x5062688a8c8193))) (q (q (w 0x9a629f872511e1 0x1e9c12b8b530d05 0x12b43b687650e52 0x3a467182e906fe) (w 0x3e7441b4257859a 0x3ed434042859c4e 0xa14170c7210f4e 0xa160728989059a)) (q (w 0xc1e01a860f0f1d 0x19521d4ccd110a9 0x160478943ab81ca 0x123637f817c88c7) (w 0x9f2247c6c91a21 0x16043da87bb096e 0x3fd42ed85790afa 0xeaa13ec58108c6)))))) (q (q (q (q (q (w 0x1c6465b43ab859a 0x23ec4fe830a896f 0x1dc5138a0d04c6 0x1bfc390873502fe) (w 0x78425f84b68abf 0x12fc2af86b4897f 0x3fd442583970286 0x92c0e68ce310ee)) (q (w 0x1ed411f82450492 0x9f42bc857d0b02 0x2aec2af862c897f 0x1dc43a455f9082) (w 0x34cc15f89a30adf 0x17b60f08b4f1cda 0x12fe2c084bf1e25 0x3b2a1d5c2630755))) (q (q (w 0x1ffa313ca071212 0x2022316cf4b1702 0xd0c1a28b4911a2 0x1bb41cb88ac8ddb) (w 0x9140e68ce31012 0x23442bc87b50d92 0x20dc0408131091e 0x16042be822b097e)) (q (w 0x1c662c08fb91e26 0xc6c4bc823107f9 0x18b45988863068a 0x9140e68deb1a52) (w 0x15e43da86c9047e 0x21842be84bf106e 0x160401f884104fa 0x1c6e2c08f130e32)))) (q (q (q (w 0xc6c492829116d1 0x2ed2392cc731a12 0x18740e0816b1a0a 0x9c406681270ba6) (w 0x83448a8b850b96 0x1ed436487250462 0x160443085790afa 0xe5c5ad803d0492)) (q (w 0x218a093c2450496 0x49c191834517f2 0x3df42658ce31fea 0x1ee445f87850b16) (w 0xda43a187450e8e 0x9240e68abb1082 0x1ed411f82450496 0x8ac25f88370af2))) (q (q (w 0x9f438c88610afa 0x21dc231871b0b02 0x2d6c5dd41278afa 0x338c7fa86ed1e9e) (w 0x1ed411f8245039a 0x21dc09385390af2 0x15f411584bf106e 0x160478986c90b02)) (q (w 0x3fd41cb862c82d7 0x3c4c1228d2719c6 0x1ffc1a58d050452 0x21dc2a0816b1bce) (w 0x12fc41b81270a72 0x16043da86c90456 0x2eea093c5790afa 0x1ba0b5c35716aa))))) (q (q (q (q (w 0x7343838f7705ca 0x9f632f800a80df 0x40641238afd1ebd 0x8aa231c1270456) (w 0x49e09384631c06 0x8ae14c828d08e1 0x1f5a14cc44f0735 0x9dc0c787cd0492)) (q (w 0x220c14c8a990fde 0x2ec26242999c06 0xeb41dc80cb08a6 0x9dc27b8c6f0052) (w 0x13b42d285530b52 0x61414c80df024e 0x2ee1268f548053 0x7ec05d8bf70d95))) (q (q (w 0x13b42d28e89014e 0x49c2d281bb024e 0xa64276802909fa 0x49c0148e8b030a) (w 0x46414c40298532 0x32e01489688177 0x2ee06580bb1011 0x32e486810908f5)) (q (w 0xa601480bb03f1 0x34d411c40bb8982 0x466265847a8213 0x34620ddc0291095) (w 0xa635b8029089e 0x221a0fdc1eb0e19 0x1644661424d824e 0xd0c0b8429985a2)))) (q (q (q (w 0xa405d417181aa 0x65431240298376 0x27241ca84368177 0x7c417a4005800a) (w 0xdc47a986908377 0x400423d8c9683e3 0x22543ae900285eb 0xe6e800824919c6)) (q (w 0x9a21d6c4050d95 0x1dc044889b0f82 0x225478980cb0bde 0x40041cd81271522) (w 0xe6c58288770492 0xe6c0938867106e 0x2b5409883c484d3 0x226c7ec87890e12))) (q (q (w 0x20240d58a910682 0x21ac079887714c6 0xe6e01f882104d2 0x192c5af861903dd) (w 0x1e3458986c31132 0x14f43a5863f06aa 0x3f6424385391e9e 0x1dfc1d084ab0b16)) (q (w 0x2abc55888bf12ae 0x239c0a187030dfe 0x298c404839b106e 0x9a443580f31522) (w 0x7be43b803f1042 0x1bec38086171101 0x25b21cdc0f311ce 0x134444c8c4f112e))))))) (q (q (q (q (q (q (w 0x21ac2da81ef0996 0x20220f7d00104d2 0x134409c88991afe 0xd047a787690416) (w 0xfc41080f31522 0x21ac43b81ef08ba 0x2a0c40443b984d2 0x2ab47a78541057e)) (q (w 0x20dc13181430c62 0x21dc0f7845d0772 0x9a443580f31522 0xfd20f7c03f1042) (w 0x924268860911e6 0x7ac362870d0476 0xaac19182870426 0x1cdc36e8a070616))) (q (q (w 0x2b5455687010e06 0x3cc08683611522 0x20dc131826910d6 0x7bc34d803f1042) (w 0xfe412486088773 0xd540bb86c5045e 0x4c409b88090356 0x7bc34d88370772)) (q (w 0x3c0419881fa845f 0x1dfc50382610556 0x1c0c37f87370dba 0x4dc7b28e290e02) (w 0x8bc29c855d1012 0x3cc08683611522 0x98c0f7826910d6 0x8be01f8821106e)))) (q (q (q (w 0xaac780832f03f5 0x1b743bf8a0703ca 0x1c0c37f87370f72 0x3cc56a8aad0e02) (w 0x17e436a41e584c6 0xb54386872f0666 0x7ec143828a83f7 0x7ac26684cf03f7)) (q (w 0x389c1558f010b16 0x1bfc3dc86dd0efe 0x98613187010e06 0x116c32984cd1851) (w 0xaac0e789ee8663 0x216c3c4804f0e52 0x2a442678ef50b16 0x2084134886b01e6))) (q (q (w 0xd5603b81ef007e 0x5c201821b1b61 0x1ca43c282ab0b1a 0x1f521dcc7bf0f7a) (w 0x163410d83c5848e 0xaac10dc7270f0a 0xee41aa81fb03d6 0x4f409f826117fa)) (q (w 0xcc41b0810d03ca 0x20dc131822f1136 0x2084134886b01e6 0x1b5a0fdca91007e) (w 0x1ca40e282ab002e 0xb0c5fc87890666 0xee40fd8f010596 0x4f409f826117fa))))) (q (q (q (q (w 0xcc41b0810d03ca 0x20dc131822f1136 0x2084134886b01e6 0x22c20e2ca91007e) (w 0x2a4413081c50436 0x226c198810d06c2 0x3cc41b8263045e 0x9a4435803f1042)) (q (w 0x25bc49a83c4838b 0x21ac0798a91099e 0x79601f882104d2 0x7ee2c783a11b11) (w 0x1140798f8b19da 0x1e143b58aad19e2 0x86e13188b10e4e 0x22c439386df03ca))) (q (q (w 0x20dc13183311522 0x21ac01f882101e6 0x226c0e2854704d2 0xa0c4b94261845e) (w 0x1b7415581eb05aa 0x1d5c39981e50e06 0xcc4086836109a2 0x2084079883704c6)) (q (w 0x151c134886b007e 0x984117889b038a 0x107c6e8885a83cb 0x12b42c7837f0802) (w 0x1c0c37f89570efe 0x752161c0771522 0x5c36882490e26 0x75639382ab03d6)))) (q (q (q (w 0x1e1467681fb0959 0x4f409f81d50ed6 0x2a440f282c315aa 0x7bc134886b01e6) (w 0xfc410883704c6 0x8bc44d81c50a8e 0xe842c741d584c2 0x151c7358757095a)) (q (w 0x226411d81f083cb 0x7425684cb09a2 0x2084134886b01e6 0x1b6a0f8c1ab007e) (w 0x31b45038333065e 0xaac0f581e503e2 0x1cdc36e89570efe 0x2ff438087030dfe))) (q (q (w 0x71413082bf03aa 0x8bc44d80411012 0x3cc548883704c6 0xfc410826910d6) (w 0xa7c29c8f00838b 0x35fc19f814f1132 0x21ac01f8a910356 0x7bc0e286a304d2)) (q (w 0xa24143816483ab 0x2ab415581eb05aa 0x1b7438086f701e6 0x1f520f8cad50e06) (w 0xc8c0328371036a 0x1b64063816502c6 0x1ccc0f8826504be 0x1bdc08683610dd6)))))) (q (q (q (q (q (w 0xfc4108ad50e02 0x2252032c89905e6 0x58e214842b04b2 0xc7418d81511229) (w 0x97c06381650646 0x7c4006800104ba 0x1d5c39886e900ca 0x13340b1874b0daa)) (q (w 0xa3c2a484cf16fa 0x1dfc0ea880919ea 0x2b5438086ff0dee 0x3cc08683611522) (w 0x1a8c01f882110d6 0x7141a0889b03de 0x1b7437c400184d2 0x19c0e981691c9e))) (q (q (w 0xb5436d888d0faa 0x7340f48c2d04a6 0xc7406383230676 0xd8412e825f12ea) (w 0x1bac086803f1042 0x22646bf88090e66 0x2ff400b82aa801b 0x19607986ff0e42)) (q (w 0x7ac16a83390515 0x19e07988b10556 0x19a0b2c07b0789 0x1c0c0b186dd0e96) (w 0x5943bf8bfd0b1a 0x37d400680650f6e 0x22646bf88090266 0x132c26684d1099e)))) (q (q (q (w 0xfc41083611522 0x7bc351886b021a 0x9a40e283411136 0x3639980010262) (w 0x11423080190db1 0x1d945fe8ced095a 0x162c3c4877f0e12 0x2084548800d01e6)) (q (w 0x4134886b007e 0x19e435f8f5a801b 0x1160e283411136 0x162c53e8e8d10b5) (w 0x21ac01f88211522 0x71413481ef0d46 0x5a41f286b0836b 0x97c18e80c70646))) (q (q (w 0x1b9c395806704ba 0x2ff40b286cd0dae 0x1c2437e87290f72 0x58c2c687890f02) (w 0x4cc0da84cd0eae 0x22646bf8809026a 0xd84548800d008a 0x21ac086803f1042)) (q (w 0xd0444d81ef0d46 0x40988269038a 0x6ac19f829e801b 0x3429c85491012) (w 0x1a8c44d80010262 0x7bc01f81c50682 0x88455b81cc8003 0x53c139831f02ee))))) (q (q (q (q (w 0x6ac202893f067e 0x5d406a8972801b 0x14e42a488090356 0x1162a4880906a2) (w 0x3c4c76481e31cf9 0x5340a4800b0492 0x1524404800d008a 0x3629c800103de)) (q (w 0x226c0008a3f12e5 0xf12006c539001a 0x3cc2bf885b032e 0xfc410826910d6) (w 0x1014365800d03de 0x363a006c1ef0002 0x1614006804585ea 0x13c64b40678996))) (q (q (w 0x1ca474880a4818f 0x68c540878906fe 0x225412387d5085e 0x20dc13190010492) (w 0x19c54886cb0d46 0x343f7886b01d2 0x3561d6803f1042 0xf2c2398c251971)) (q (w 0x2b9c23e800b1376 0x2254307885b1d92 0x1b2c2028ce3018e 0x2412063c24901aa) (w 0x28dc23840d580ee 0x2ce43c4864b0e52 0xa141d6410d8b16 0x1fbc03380c71132)))) (q (q (q (w 0x19e01f8821001a 0x21ac6c783ff10b5 0x1614033857d0afe 0x1fbc01f88211522) (w 0x2a441ff4067801a 0x208400687ef10d6 0x184c7ad40c7807e 0x202409889e48267)) (q (w 0x2f3c5908ad5106e 0x1d9425c837f09ce 0x79c3c4877f0e12 0x208454886a71fb2) (w 0x21dc00687ef007e 0x4cc4de889900ce 0x10bc1e2413590d6 0x21dc5488143155e))) (q (q (w 0x343f780e900ce 0xd0441b803f1042 0x4cc44a81351136 0x50c4e6413390d6) (w 0x3c05187271c4e 0x2a4409982cd1e3e 0x21ac074806710ee 0xfc410800d0fde)) (q (w 0x10bc7ad400f818e 0x2082063c2470faa 0x343f7803f01aa 0x37b40d78b2481ab) (w 0x237c4e18499093a 0x3b2423d8391143a 0x1e2438480d50492 0x2a442c280c70b1e)))))))) (q (q (q (q (q (q (q (w 0x216c007812700ce 0x1e243848d1e801f 0x3c40485410b16 0x1fbc01f88211522) (w 0x311c0338877001a 0x3c2658044801f 0x2802007c00d0b0a 0x49c26184c708e6)) (q (w 0x1c8435a4045809e 0x19e415180679c4e 0x2eb2063c00f1522 0x16ec2ec40d58d3a) (w 0x35441b82a503da 0x8fc3c68245039a 0xe9c1ef889b0e96 0x193c2c7864b0c9a))) (q (q (w 0x22fc3c286810d06 0x1d043a287470e42 0x2a4481288950a72 0x19da06ac00f1096) (w 0x2a4406a86790546 0x356c57240d5801e 0xcc0938ce31fea 0x98c15541338af6)) (q (w 0x21fc6328872826b 0x21aa0a6c803108a 0x5966c68163824e 0x18c43bb80e10ad1) (w 0x5a60a185c70656 0x101c29489d30d21 0x14920bac6c915f6 0x3ffa0cbc8e71c76)))) (q (q (q (w 0x2fc434841a3824e 0x4ca0d5c6c913a6 0x15ec307889511da 0x68c0b281af936e) (w 0x6d630789b68347 0x22641c085d71fe9 0x3c4c01084cb09b2 0x1fbc093857b10d6)) (q (w 0x21f20b2c1a302ca 0x192c76b41a39862 0x203c48d8a4304ba 0x14ac09885391406) (w 0x299c3cc87692026 0x1db43b380e70e12 0x49c444887d0bca 0x7160b28163007e))) (q (q (w 0x11743b48539165d 0x408c21641d38d92 0x79e0e9887683ab 0x7b62c881e985a2) (w 0x38720f7c41f1639 0x594618895d0eca 0xcac4a641f185a2 0xb440f8883110fe)) (q (w 0x7b442581fb82ca 0x714073803f02ca 0x5940f441ed82c6 0x7140b1803f1096) (w 0x2b40508a6683d3 0x6843d887090de6 0xb440f8887f1c0a 0x3c3c42940ad82ca))))) (q (q (q (q (w 0xfc0f480ad108a 0xc0c0e2816502c6 0x39c093858303da 0x22e43b641a182c6) (w 0x39c16884ab03d3 0x684439884708ba 0x5940b1803f038a 0x21440fa88608343)) (q (w 0x3fd41bf8dfc838b 0x2a1c3b284ad19c6 0xfc2bf81c50afe 0x5940b181a101ce) (w 0x1a0c2e9838283db 0x22e43b687b1095a 0x3f2c07382d103c2 0x16440f6888910ae))) (q (q (w 0x5940b181a10afe 0x97466181448343 0x4c441e891b0682 0x203c5018ad51166) (w 0x1db478f87690e12 0x21f441385e501d2 0x49c0d0886b02ca 0x7b63b28a86828b)) (q (w 0x79e09381e710d5 0x79c0fd83030159 0x1f9c435816518ce 0x142440940ad824e) (w 0xab43b481430a7e 0x21ac1668cc31036 0x28c2aa41e78fce 0x404c15685110286)))) (q (q (q (w 0x86a0f8c45d0ed2 0x1e143ed842d07be 0x206c4188e270e4e 0x404c05141f183e2) (w 0x20a20fdc845102a 0x86e809895d0146 0x88656a80a117f9 0x1eac38486f30a92)) (q (w 0x21fc702864d0f62 0x7ec1a0821b1036 0x2b40f381f10606 0x21ac0b285830fce) (w 0x2b60a281270342 0x20cc3a083690c6d 0xb3422581430862 0x11741568e930fce))) (q (q (w 0x2b44398889103a 0x49c0d0886b02ca 0x209c1ff8860815b 0x2b42bf8a2d028b) (w 0x59409381a110d6 0x204c1ff882c83cf 0x10b41f3858a83e3 0x4fc37887850032)) (q (w 0x98c1d5872714f2 0x7c44108f8f1c4e 0x2b42bf81450fce 0x59409381a110d6) (w 0x7b425c41fb83ce 0xba47fa41ed86fe 0x205c2bf8ce303da 0x15fc0a287e703ea)))))) (q (q (q (q (q (w 0x49c0d0886b015a 0x97400941ed82ca 0xd041df815f127e 0x7b441083ff1082) (w 0x21ac0b281fb0606 0x15fc28581270342 0x4e44181e7015a 0x4c056c1931105)) (q (w 0x64e1a585de8027 0x1d820d0c84f1fb1 0x49c435883701ce 0x79e44c859110ee) (w 0x2a9c325845715d5 0x7b62a081390f56 0x21c4191853f16dd 0x7b440081930bbe))) (q (q (w 0xfc421886505a2 0x7b6168835c8327 0x49c3da80870326 0x226401f81e71096) (w 0x21ba0c9c1650026 0x122459c41c5838a 0x1b643b18465090e 0x4f45a284ad0032)) (q (w 0x299c0c08765027e 0x7b44168b41150e 0xb440b180e703ea 0x142c2bf8591038a) (w 0x4c0b281270326 0x220a0c9c883007e 0x64e0c98591034a 0x204c2ff815f0145)))) (q (q (q (w 0x7167ab89de834b 0x4343bf84570779 0x37920f3c6c90b16 0x17620f6c5391482) (w 0x2d7c3c686190b72 0x3f6422c853d0e96 0x1dfc1d084ab0b16 0x1d5455788bf12ae)) (q (w 0x22cc0a187030dfe 0xb34169881b1026 0x86e0a187a883f7 0xaa42c58011052d) (w 0x1bcc394877f0226 0x2ec43b68765027e 0x692008c4b91562 0x21ac0fd88210436))) (q (q (w 0x1f9c44c8877024e 0x49c0c9801302ca 0x7ee0c98820834b 0x79c18185410145) (w 0x7ec43b812710d6 0x4c0b287e71132 0x64c63381a5024e 0x212c1a0889a8147)) (q (w 0x226416681e70a7e 0x4c0b2882101d2 0x694093819310d6 0x28e44188770146) (w 0x44405081610b15 0x1d9438486f30efe 0x2ac44ce80110eda 0x2cd2008c2cd0972))))) (q (q (q (q (w 0x1d9409f80190156 0x2d045438ad517fa 0xb340ea83a107be 0x79c78981f1018a) (w 0x514166850b0022 0x28c3f388210afe 0x4c093819310d6 0x11240e6401182ca)) (q (w 0x3ea050c19d14aa 0x53c062c693068e 0x14e400880a11f12 0xb3405b8f1303ce) (w 0x5940a2882107fe 0x1f9c2bf886b0026 0x220c0c981270146 0x2572008c8831522))) (q (q (w 0x226443b889b0532 0xb344ae401381ce 0x1f9c41088771136 0x49c44c8013007e) (w 0x440b180330aee 0x236c30d88368027 0x21dc05b889b1096 0x15dc019857b004a)) (q (w 0x4c415840a183ba 0x186c3ce8721106e 0x226c4258b41150e 0x2844108f1310ee) (w 0x1b242bb857b0532 0x7740b188990066 0x39c1a980110026 0x15ec64b401382c6)))) (q (q (q (w 0x4600880130143 0x4e2a083290fa5 0x19340258b3b1865 0x1e5c3b2853f08ba) (w 0x163a025cfd90efe 0x69c53e81810806 0x255c2f184aa8147 0x1fba088c8bf0dba)) (q (w 0x274c78640118022 0x1b245d786690a3a 0x5162bb8011024e 0x22e43c4858b1105) (w 0x8b429c8f0d057e 0x440b281271e2e 0x231423b8664829f 0x49c36481cd1b8a))) (q (q (w 0xeec1be41618bd6 0xb6c6d5868f08da 0x73446284070cca 0x15dc00881270d92) (w 0x11444548a5a8327 0x35dc79983350386 0x15dc2bf801104a2 0x41410e8422833b)) (q (w 0x49c65b8e190172 0x6962368b8e8173 0x69e09386c90951 0x1b2478b83491ee5) (w 0x316a0f3c011024e 0x1244294850513a6 0x1b24203817515f6 0x5d62bb8011024e))))))) (q (q (q (q (q (q (w 0x7c64188f0f107d 0x7ee25b888f1c31 0x59443b8f99106d 0x8be093886b01ce) (w 0x784128c60b0211 0x94e2c882bf0396 0x226a12ccf9910ed 0x3f642c58539045a)) (q (w 0x22cc465801102ca 0x20dc441887701ce 0x4402881a7039a 0x3fd212fc12710d6) (w 0x9862bd8f13021e 0x1440d381cd04be 0xda2117c011045e 0x204c4158749058e))) (q (q (w 0x39c6188f990eda 0xb1c0138e2684bf 0x97c422881b1062 0xb1c153425f81ce) (w 0x115c238825d1042 0x1b2436e89570956 0x996008840702ca 0x21ac07388b3106d)) (q (w 0xf441b44269824e 0x1d1438182691036 0x97c073884b04ca 0x594093886b045e) (w 0x220c0a78f8c84d3 0x22cc37f877f1096 0x73441b816510ee 0x9a4073801100a2)))) (q (q (q (w 0x49c435822f04be 0x9a40e6826102ca 0x21ac117825f00a2 0x53e0088165024e) (w 0x40409382db03f5 0x1be008806f0022 0x2e20fdc21f0209 0x1bc0b180e704a6)) (q (w 0x2022037c1270b06 0xae408289f7146a 0x4040b282db04d6 0x2e600881270b06) (w 0x2e45de899901c5 0x58c073801102c6 0x41611f8ec88173 0x6bc0a7806f0172))) (q (q (w 0x9c4061406f8022 0x2c1778505093a 0x49c36481ab140a 0x30c443b40b98022) (w 0x4c4533870312ae 0x5946718b9d0172 0x41c3f3886b0022 0x160c0a78a6500de)) (q (w 0x338c51940b9824e 0x26ca05cc0110172 0x220c3b485390a7e 0x53c008816510ee) (w 0x49c03787e710d6 0x87c4ee8ec8843f 0x89417f40b98172 0x2e40e586c9040e))))) (q (q (q (q (w 0x440d7806f029e 0x258c0fd81cc80df 0x1b2437a81a70202 0x2e60088051024e) (w 0x274c2488faf0d1d 0x1c2453381310356 0x2bec22b84ab0eda 0x440b286c9080e)) (q (w 0x69e09387e710d6 0x1b24245859b1c21 0x1dc442541fb840e 0x31fc18d81310646) (w 0x7ec2e1868f0b66 0x174210fc2070d92 0x299c1bf87031df6 0xc6c098825d12b6))) (q (q (w 0x25f207dc6c901f6 0xd1c323884b138a 0x3ad410f80fb0646 0xbdc10381e71042) (w 0x21ac3f381a7039a 0x1440a781650172 0x49c2c1801100de 0x3ee2d889da8173)) (q (w 0x4c418d82c71781 0x123c112900b1042 0x3ec0e68207047e 0x49c36483b510d6) (w 0x440378051029e 0x2fc57d40b98172 0xfe40e684a102ee 0x1a642ed85991462)))) (q (q (q (w 0x175c5808b23021e 0x3c4c019802100a2 0x7747fa80bf8af6 0x53c03780b90af6) (w 0x149c789406f8022 0x36c205cc57f0022 0x4fc09e8d170032 0xb1c55681d51f1e)) (q (w 0x98c42088571d7e 0x128c4108e650c1e 0x338c5cf401990d6 0x2e400c85db1556) (w 0x15fc00881650392 0x2e6093806f0aee 0x78473682bf04a1 0xbdc0ce40fb8b22))) (q (q (w 0x3ec00c8245039a 0x15dc2bf81650172 0x49c43580e700de 0x3c4c09388b48033) (w 0x2e600881450afe 0x3ee2bf8d4b1e25 0x3fd403780190172 0x226a00cc06f0afe)) (q (w 0x146c5d38f871482 0xb1c11587450e06 0x2084347826503ea 0x23b442588371106) (w 0x7240e584070326 0x15dc2bf80110d92 0x21ac073801900de 0x4603780fb024e)))))) (q (q (q (q (q (w 0x1bc008817501f5 0x6605680118032 0x6d459681910191 0x3c008c0110032) (w 0x7c441940199106 0x2b6007888280df 0x1fbc00880a10031 0x6641d84468023)) (q (w 0x386205cc3f102c5 0x326008826b05b2 0x3ee3078d4b1129 0x24620a2c229049d) (w 0x294c44d8f891a06 0x8fc1038145060e 0x164407d81f7038e 0x160c41b80c90172))) (q (q (w 0xc0c00c40b9824e 0x660f08011024e 0x6600c80b91105 0x1d141b440b99042) (w 0x218455d80c98222 0x28e43580f30146 0x2e41f8884b024e 0x220c093801910d6)) (q (w 0x338c5a38f128033 0x1eec78940b98a02 0x6409380110172 0x2e67fe806e8033) (w 0x3844d586c110d6 0x12dc4728bb30cae 0x37344d1861d1a66 0x24446fe81fd0826)))) (q (q (q (w 0x49c36481e119c6 0x1ba07dc57f0022 0x369440980f303a6 0x20c47fe883d1056) (w 0x82a037c12710d6 0x49c7b141458272 0x6407d8820829f 0x255c08881a282cb)) (q (w 0x281448b8c7282eb 0x5f42c581310a72 0xd1436487030f06 0x255c0ba8da082ef) (w 0x5dc13e89c482eb 0x4c450287830b16 0x64e364870302fa 0x5f4098819d9a26))) (q (q (w 0x59407981750e06 0x21ac3648245029e 0x1bc6718ae7024e 0x59600c857f01f6) (w 0x39cc09881d91a25 0x5d4381819302fa 0x594410871d1d9e 0x21ac6718ae700de)) (q (w 0x15fc09386c901f6 0x23c3b6406f8032 0x1b047cc84ad10fe 0x12dc5d9865701c2) (w 0x18741bf823f039a 0x338c4888dfd15c2 0x49c435857f0d92 0x148207dc30303c2))))) (q (q (q (q (w 0x53c07d816599c6 0x1c0a07dc3030b22 0x98c22e88e71a16 0x5d65638878829f) (w 0x3ec767871d04b1 0x15fc093806f10d6 0x20da037c8830032 0x21ac61c88770cb6)) (q (w 0x32dc0718e6d01c2 0x4409382e703c2 0x3d3c10540fb8afe 0x440d58f1b0262) (w 0x3d3c1a382f08327 0x734103859f05fe 0x21ac22e86c90326 0x15fc41b8193824e))) (q (q (w 0x20840798ce31ad6 0x6403780fb10d6 0x67441b41a3824e 0x255c384817d0262) (w 0x68c2658c310eda 0x35ac573857f0d92 0x21ac41080f319c6 0x49c00c806f01f6)) (q (w 0x220c00c857f10ee 0x1c740a7887682fb 0x338c093886b1042 0x15fc03780fb02fa) (w 0x51c32f40198032 0x1a0c46782a480df 0xb9c4f840fb8ba6 0x662608018829f)))) (q (q (q (w 0x12a09ac0f30269 0xb8c59e404b89a2 0x3f447fd417d8022 0x3cc7cc419d89a2) (w 0x69e00c8ff48347 0x226c29c80e10bf5 0x13440258aa71f32 0x11740e680110d92)) (q (w 0x3d3c0b4404b8286 0x20220b4c8771136 0x179c265816b18ee 0x22640b48bab013e) (w 0x21dc0e6845d0096 0x21ac364884b106e 0x15fc1fd817d024e 0x12e441823f034e))) (q (q (w 0x22642c48d5717a9 0xbe407a84cb09a2 0x37dc40441698022 0x2c809820d1dd2) (w 0x38407a816910ee 0x76c2bf86c905f2 0x440938ff502c6 0x640258883047e)) (q (w 0x226c04f88988097 0x3e641af84cb09a2 0xfec2bf88770e3a 0x49c4358ff5106e) (w 0x5a6441804b0032 0x134444c85890325 0x220c0b480110996 0x3fd42bf88770e3a))))))))) (q (q (q (q (q (q (q (q (w 0x49c025886b0032 0x226c0bb89dc82fb 0x1da4618853f12ae 0x15fc43b871d02fa) (w 0x5a411f88831fea 0x49c00c804b10d6 0x20da00cc0191d92 0x21dc410884b11d2)) (q (w 0x220c80c80188097 0x20a4473883e8033 0x94771416990fe 0x20820bbc57b024e) (w 0x5da0bec32b0c4e 0x15ec7fa801919c6 0xcac4e541778032 0x1d9458885d08327))) (q (q (w 0x19fc4a587a7039e 0x4cc32682c90ba6 0x226c4258f131132 0x15ec0198ce3035e) (w 0x5dc41080f30032 0x15ec7fa816308ba 0x642bb88770032 0x4400088828033)) (q (w 0x600c80a10032 0x66411860d103d 0x78416c826f056d 0x3702099c0010022) (w 0x38640e68279043a 0x225a0b1c2e700a2 0x1fec41e8f1f0996 0x20cc41888130bfe)))) (q (q (q (w 0x49c43580010022 0xca42a0897c82ef 0x69e09387f912ce 0x3b3440784d10435) (w 0x1bfc3a080af01e6 0x21ac00081a715aa 0x3a12057c039024e 0x400882ed080e)) (q (w 0x21f416483b2834f 0x20120d5c81b1006 0x2bc40e896b0766 0x2be093886b0356) (w 0xd9c19186bd134d 0x208456a86ff0e82 0x4cc0bb80af034e 0xe4425812710d6))) (q (q (w 0xb8c6a441ab8002 0x6be0008011132a 0x133c7fd804d17d9 0x228c5378b7d099a) (w 0x150421080e114c6 0x49c43588090652 0x20dc01c884b07f6 0x43da81ab035e)) (q (w 0x1d04070848c836b 0x201419483670842 0x74c0da887683a7 0x58c4258039106e) (w 0x43da801103c2 0x17fc41e41638356 0x49c0dac0af1026 0xf8a0e9c1631096))))) (q (q (q (q (w 0x59c5be84cd099e 0x1c0437b85411e3e 0xb04162888315aa 0x1c7440483b30652) (w 0x84441b882110ee 0x58c0e98051039a 0x212c093886b0356 0x23220b1c0390002)) (q (w 0x4409386c9142a 0x183440541678002 0x1343ad41ab900e 0x228c1d283d908b2) (w 0x2df41058a6314de 0x3b3c009404d8a82 0x49c435804d01c2 0xe40d582b30652))) (q (q (w 0xfec41b8d4b1ff2 0x13608281cc8027 0x59c009810580a2 0x16c41c240138002) (w 0x2bc0d5c897080e 0x58c009801102ee 0x2be00087b51096 0x212c0b180130369)) (q (w 0x41409380010f6a 0x4e0008163015e 0x258a057c109196d 0x22c005827901ea) (w 0x40e686510c92 0x41600881e10266 0xc8c767845f1115 0xdfc0a1895b13e6)))) (q (q (q (w 0x21dc10188ef0b66 0x38646e0833d0376 0x2d8c17180e101ea 0x43648837020a) (w 0x7842c8812710d6 0x4160088133035e 0x32dc0e681bf0c91 0xb9c08080511c32)) (q (w 0x40f08133020a 0x59c35c41058022 0x41600087b5020a 0x290429c90231e01) (w 0x23f43bf41638002 0x20fc29f8fd9021a 0x20f400086c902c6 0x436093886b01e6))) (q (q (w 0x352a0b3d0231fb1 0x3ff456381c5021a 0x204c415883d1b4a 0x414093886b1066) (w 0x105a086c0010026 0x2bc42e783c3046a 0x14e41c5843b0bba 0x43648a4102d6)) (q (w 0x5de195895282d7 0x1c044c6816b036e 0x49c364896711d2 0x14e455241af8002) (w 0x6d60008a4102d6 0x6fe4538a03178d 0x1e04384817702d1 0x21ac00086c90f12)))))) (q (q (q (q (q (w 0xb243d44177824e 0x3f640e2c82901e6 0x6d40df817703a7 0x49c4358001035e) (w 0x3f6442941af8286 0x134437f81b50efe 0x6bc40a885111ce 0x2ca20d7c12710d6)) (q (w 0x7fa0dac00106ae 0x277c0df8177158e 0x4093886b1d9e 0xf7447341d58286) (w 0x205442881d98a7e 0x6d40ea81db90a6 0x6be093886b035e 0x222c4c6816b0369))) (q (q (w 0x3cc473861b0e02 0x6bc423881d12d6 0x1c020b5c12710d6 0x6dc474832b12a6) (w 0x409386c912ce 0x6bc0e981be835f 0x49c435800102ee 0x49c43581db0286)) (q (w 0x2264563884a82ef 0x352c4108ecf13be 0x50c000812710d6 0x414086888302d6) (w 0x43600087b50026 0x163c1d0801d0155 0x1e142568ced0552 0x1aa42a3813f0e42)))) (q (q (q (w 0x247442f87410e8e 0x76164832b1536 0x7443f81631a95 0x2efc56382c910f2) (w 0x206c79a883110fa 0x4c086884510e6 0x2ae082812710d6 0x452084490c81)) (q (w 0x33b42878f00821b 0x273445c876d0f12 0x20ac41e8da51ffa 0x21ac00088331026) (w 0x2b1c4484163824e 0x277c00c900b0c1a 0x5dc0868d4b033a 0x49c43580010026))) (q (q (w 0x4140b181430156 0xe842a540199106 0x12b4676858f1e02 0x7445c876d0f12) (w 0x20c443e8bbf0592 0x2114439881b1e6a 0x57c093886b0032 0x4200cc1050026)) (q (w 0x352200ec0010356 0x402880ab834e 0x2a5c04289ee821b 0x17042e1880d0352) (w 0xbb427c83850d1e 0x4340938897080e 0x21600880010f6a 0xd645aa8ba1132d))))) (q (q (q (q (w 0x57e0008011045a 0xcbc601839b1099 0xe9426683d90656 0x1bec7ec8a9f12a6) (w 0x26343bf889b0a7e 0x3cc47387010dfe 0x19e400086c91042 0x58e44188770286)) (q (w 0x43404281cd02be 0x20dc028812710d6 0x400981050032 0x58c00088bc8027) (w 0x4c00e81cd047e 0x41400c8051106e 0x1304000812710d6 0x3600680108027))) (q (q (w 0x3dba009c0131106 0x25640084019824e 0x42407a8dd4803b 0x4cc0438abf0cc6) (w 0x4008812703c2 0x11245b88a54810b 0x21e0008127068a 0x1ed400cc0850031)) (q (w 0x4a082c0010026 0x3bac3bc40198032 0x21ac5df89670a2e 0x145c33e887c82bf) (w 0x1dfc3c18927117e 0x20a20afc15f0b16 0xb243d3881b1d5e 0x280c2688b1d0cfa)))) (q (q (q (w 0x16c238864b02be 0x23d420b83c307aa 0x92c30e86210ba6 0xe5404681e30b9e) (w 0x31476d873f0262 0x1bc04383431096 0x21443586c904e6 0x91408281270026)) (q (w 0x9146a480010f6a 0x17c4470841680b7 0x2340f185cf11aa 0xd0c76d873f072a) (w 0x1cfa043c0010392 0x81c1a380c59d6a 0x57e0438001039a 0x206a0b1c3950375))) (q (q (w 0x22640f9884502ea 0x39a447a81631722 0x41402d808702be 0x49c3da808510d6) (w 0x25f202dc0130002 0x320c4e28a4d0646 0x225c203819b0996 0x3464009812715f6)) (q (w 0x16c000810d1096 0x3c5c54540858022 0x3842043c00100a2 0x1b24346810d8b66) (w 0x1a3a0afc2070002 0x1d241b482bf021a 0x57c265858b0f12 0x212c68c81fb0b86))))))) (q (q (q (q (q (q (w 0x1b240e682071d6a 0x271400087b500a2 0x4c02d8085010e 0x329c31c8b8e810f) (w 0x4409386c90216 0x2f4535410d8002 0xe1205ec0010d92 0xf408689e30d12)) (q (w 0x81c05e810b0382 0x440008051039a 0x2e7411e81270026 0x7341038eb5010e) (w 0x4c0a787b5010a 0x402d80510022 0x1bc6418896810b 0x4409386c915f6))) (q (q (w 0x3143da406f8002 0x1bc0e68347040e 0x16c0288013010a 0x16c4321405b8002) (w 0x41da406f8002 0x8947198156810b 0x7340428773091e 0x43da806f0d92)) (q (w 0x1bc02640858026 0x16c7f6801300b6 0x101c082404d9106 0x13400980011732) (w 0x734028801880b7 0x43da823b00b6 0x2adc00e4019809a 0x64441401d8022)))) (q (q (q (w 0x66009804d003a 0x7400c82410109 0x67a009c013009a 0x3c4c00980110496) (w 0x3c4a00cc0130afe 0x15745ca401d834e 0x792026c0010d92 0x5c636876d0f12)) (q (w 0x3cfc42f88b912fa 0xb24079832b1362 0x212c44c8821106e 0x226c093886b07e2) (w 0x64026813311ea 0x4a00cc24b0026 0x15fc00e801911e6 0xd3a00cc8830026))) (q (q (w 0x6600c80130afe 0x4c00c857f016d 0x66009857f1fea 0x2c07a8e0916fd) (w 0x1b2437a88d31a02 0x15fc0088001024e 0x9cc6a5401d8026 0x1a0422b864b08e2)) (q (w 0x22e43b687b10956 0x208444c80f30592 0x1b241f88f131096 0x21ac009857f0002) (w 0x6600c801d024e 0x762138141123d 0x15fc05b80ab1e25 0x3fd200cc0190026))))) (q (q (q (q (w 0x130400c80130afe 0xdac006c883001a 0xb2430d40138266 0x21dc42588991136) (w 0x4c41080f3106e 0x15dc093886b0066 0x175c7894013801a 0x8400984ff00a2)) (q (w 0x4400085770af6 0x4e0068adb001a 0x4c00cc0a10019 0x5841718a7a8027) (w 0x1bd44928c7f11b6 0x15dc0198011004a 0x732012c001001a 0x115c300864b12ca))) (q (q (w 0x1ec42558b1d0d02 0x22e42658a850eda 0x226463782c90b56 0x1b245b280bf016e) (w 0x212c78980330042 0x20840798011035a 0x6400981dd004a 0x342bb857b10d6)) (q (w 0x15ec7fa81270002 0x179c6374001801a 0x212c12586b68023 0x15ec78980010027) (w 0x2ba000c019001a 0x281a006c1e1096e 0x214441388a70656 0x8600085ee8033)))) (q (q (q (w 0x21aa012c0e10841 0x19fa019c8e71712 0x3f4729404d93aa 0x21ac28687ef0c5e) (w 0x1f400e840b09be 0x1c043cc842718f6 0x1c2c2d787050ebe 0x1bfc3bf8ab512de)) (q (w 0x20429e853b1166 0x406a00ec5b50286 0x31ec00e80e1167e 0x17441bf824b0faa) (w 0x78467188831132 0x278200ec001106e 0x1cdc30d8023057e 0x202028c8b30e02))) (q (q (w 0x3bba02dc8831e9e 0x130c74b845700fe 0x132c26e8a7113fe 0x38407580ef10d6) (w 0x14ec32a8aad01aa 0x208404082630592 0x212c00081431106 0x7600e88371132)) (q (w 0x13d2037c32b0c4d 0x400e807d8496 0x136026885e803b 0x38647368e35023d) (w 0x1ec4026407f83c2 0x19cc363404d9172 0x108425b8d070646 0xafc02680e10cda)))))) (q (q (q (q (q (w 0x2f6c2e9893d00fe 0x338c44c891116e6 0x142026c00103c2 0x960a1832b004a) (w 0x20dc0a1804d0c89 0x741fd85910d96 0x13dc3f7404d8002 0x20844f383ab0276)) (q (w 0x20dc0a180011132 0x403e801d009a 0x136012889a803b 0x42c885ef106e) (w 0x2040f681f680a3 0xfec00e86851106 0x50c02d88370286 0x1bfc019407f906e))) (q (q (w 0x7da019c0910e82 0xcc4048567172a 0xce41b863f047e 0x2bdc00a84f71011) (w 0x174195861b17f6 0x279c0a180331136 0x1fc42588371042 0x741fd861300a2)) (q (w 0x21dc000807d0002 0x21aa00ec85b002b 0x3f425b40338232 0x23c45a087e50bda) (w 0x2d043f24051905a 0x3407080fd1166 0x2184416805100ee 0x1c211866c80a3)))) (q (q (q (w 0x78436580511a0e 0x546c8884119c6 0xe446fe40078002 0x27bc310805880a3) (w 0x17600081e11346 0x383407084b70bd9 0x16441bf805d00ee 0x1766718dfd1222)) (q (w 0x107c4ab8f210829 0x3bbc54787030786 0x422e814311e2 0x21ac22e805c80fb) (w 0x338c41b814300a2 0x92c2af4007800e 0x14600a882d1b22 0x32202ec4f71031))) (q (q (w 0x21ac079883d1ffa 0x1c0c02e87e080ff 0x12f4265811104be 0x21ac079807f087e) (w 0x20f44098da50ad6 0x338c00380511056 0xb24219405d8002 0x1fe4b384d104c6)) (q (w 0x2060008dcb0835 0xd9c16783271fb5 0x1e2403c87490dae 0x107c2218c1b0f8e) (w 0x3c403e80770102 0x68c7cc881d01da 0x1f622e814300fe 0x211c042c4d10345))))) (q (q (q (q (w 0x1f644c807d102a 0x12f426581a31041 0x1654435807d087e 0x146003805100ba) (w 0xcac0128627102d 0x20b46c8886110c6 0x134425405d9082 0x13dc05c404d906e)) (q (w 0x3cc49687e10ff6 0x15ac435845d1d26 0x204c41f864d19c6 0x14402e882b107a) (w 0x1f60008007002a 0x239c043c0771141 0x1cec36f88f11166 0x660a188270032))) (q (q (w 0x20a413182c91559 0x214a048c14302fa 0x21ac0488815032e 0xb2417088fa8123) (w 0x1dc75487b08143 0x1f8c32680cb0cfa 0x73c2e980a110a6 0x98c1d58cc117ba)) (q (w 0x11ec265882119c6 0x1f40a180190122 0x54028805d000e 0x1460008774800f) (w 0x208202ec0070041 0x1f61bf889901b6 0x24604587931345 0x2864198ffd1fb1)))) (q (q (q (w 0x43a7860b13dd 0x1944048800a8157 0x38425b40918002 0x13602e804c815f) (w 0x2c7205bc4cb02cd 0x10fc7988a4507d6 0x20fc6d280b71066 0x2de265882b107a)) (q (w 0x3bbc22b8b851539 0xaec1e683c300ee 0x11ec54a89370836 0x222a05cc0010722) (w 0x2a740708aaf0c36 0x27d427884691986 0x132c05c841f086a 0x21d205ec14308f6))) (q (q (w 0x138c27680771986 0x2f60a1847b017a 0x115c20f8b1b16f9 0x211c44980b90a7e) (w 0x214c0a1847b0996 0x30344cf8bce8173 0x13b452287ef1986 0x205442880b9087e)) (q (w 0x21ec26580b7017a 0x174003847b0722 0x28205bc04d003a 0x132c58e40a1a046) (w 0x29145608a1307d6 0x146000843f00a2 0x2e601c89a710bd 0x1f84543876500d1)))))))) (q (q (q (q (w 0x1441bf80b909ee 0x204c6d280f30142 0x174415883d107e 0x4026886b003a) (w 0x6dc0e2888a80a3 0x2fec54f896a80d3 0x26345788a0300d2 0x1dc1e188f10e02)) (q (w 0x40a1841b082a 0x1a603488a68143 0x1f60a1807d0141 0x214c42881d9108d) (w 0x1fda03ec07d102a 0x3cc54380b909ee 0x5a441486ff0592 0x186a050c001114e))) (q (q (w 0x28441080f313ce 0x21ac02e807d1096 0x7405b8051009a 0x1bec4b5407d800e) (w 0x1a441080f30c36 0x134455740698286 0x2054428884701e6 0x1f420f843f00d2)) (q (w 0x2dc43580510286 0x13400e805d000e 0x230433e400790ee 0x193431185d31752) (w 0x13604787be803b 0xcac00e85f30d5a 0xb74048401d8c9a 0x73c07d40518722)))) (q (w 0x11ec6608bdd0996 0xdbc27b8a6c80bb 0x30d2034c001025a 0x130400084430a5e) (w 0xa427a801500d2 0x1e0008007030a 0x15912a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,223),(1,218254266155014),(2,69823657419012089832390791),(3,9150670555078358204602),(6,127005875159182),(7,1581153),(8,9187564044325758935197),(9,16174809121),(10,9150625511933514039408),(12,343045836609924487218096134515928305459232),(13,846849518089030855946956030024),(14,4888575735319791783350985038454816),(15,1121523315909451977),(16,2072690),(17,11585118278275161350194),(18,69822218154075798098108448),(19,170978420654112),(20,1761313),(21,14161666199),(24,69521425914557294315511905),(25,127007485272150),(26,9298276019114752237646),(27,16980385979),(28,119859250954267),(29,856730375250625764442864574490),(31,1581239),(32,563003283695091741),(33,69290431231857410485823701071943671825),(34,986407080080040086),(35,234211372765085711),(37,86446239747655518607122519),(38,1715940181867454496),(39,14698537099),(40,69823509831548704025665650),(44,999913480378474635),(45,76170591758901411733307418),(46,4685796232328693161147684136353847),(49,31905163512812197951481212663652155414),(50,15237402448291596337159),(51,5030513005691067660510228260323350),(52,1085480772779491361),(54,8191291231262745960587),(55,309521584070432314625576140826),(56,61964384938171274156474513),(58,7784917850759610236942),(63,2765597333179099015824305861938894093622181914),(64,515045623493168444301780860954),(66,299616249703454172812820275232),(67,1040445319147610127),(71,1950127362490720288),(74,7711585785862536986769),(77,10469253137),(79,76473745654660274002067534),(81,337595669013110004592965461269998968692768),(82,127006881923187),(83,123709756219537),(84,1013430877135962272),(85,291316270211167752730756960856711893352470),(86,1835201),(87,127005875413015),(88,9335052420824926757018),(93,74960485185565614680776737),(96,8486475169636828995731),(99,36574249231361088938237974),(101,1040449725315358862),(105,4462657536921223530864991035064458),(106,36574249231379782783402039),(110,465519862336850895076083253388),(111,10470162465),(113,1121499123901980838),(123,64987511238522682488291475),(124,34759015660898587941011482),(127,8523382168583600005267),(128,13893034119),(131,117659959230615),(132,101716906524814),(135,9187564043226246914162),(136,1042382087327481035551121268758),(138,8191318252859033870475),(142,604180330333784201347477020825),(144,1040455771018838151),(146,1292568831142920221),(148,83572547919905),(150,927847086555775009),(154,11437499287489785290790),(162,3394610782210772672534),(166,76170591758956942238367832),(170,8191345281056015335538),(172,5111711971772808855189187672096916),(173,123709286916303),(174,981890281547448353),(178,9150666051476583276659),(179,37782510941183410327453728),(182,3579082725450198745120),(183,9335047882586253582369),(184,56523960509000859153277068),(185,7626810007714493832351594782195768),(189,66498631651092862805975184),(201,2535588437305548024408092587778074),(208,309514329630174497402702463008),(209,34759975017706603835482144),(210,9224493557421503586418),(239,1751930493160529935),(244,188570606698528),(247,596758430023418982762189094944),(251,13825900716),(252,15033565217),(256,128102769434758),(258,2535578526833910179499284229259290),(261,3394610782210772647958),(263,16846266539),(266,75264635128894884081246356),(267,8338914727845095194738),(268,53340344482982234131238060359843840022),(269,20106885871129542798751118058454253590),(272,3189387694596430580363209936037807846540386326),(273,9335183041708808675494),(294,1121520016703488160),(299,69819930712773014048923673),(307,1121520016166199441),(310,968375087236817043),(311,100617462112370),(314,105563586428961),(315,1013428127551463581),(316,100617327632498),(317,1017931725836279922),(319,819754100241612915),(320,8892330559207405863110),(332,9150449835259397087257),(338,11437499272096421175334),(343,8597025012095827361942),(346,9150621010532305518689),(353,86748507668151476273987599),(359,1441218405574451232),(363,9187564036076602826866),(367,16980598874),(381,1116998273120780440),(382,9150454358654194024600),(386,8523377664432269901847),(390,1121499123834839191),(406,103372345069028722682322966),(422,8302025743846790660240),(424,12953559197),(429,9298280541962477576307),(431,309519770017737215012013080598),(438,1121502422638174368),(441,972895730972352647),(442,842273747041992818),(452,139103657795805),(454,999920627204333703),(455,7969808679346279465096),(459,127008761372807),(468,131956026753114),(469,36574249060222102464053273),(470,14899961970),(472,614091105863399086081110040744),(480,981890282352754721),(483,999901932754788494),(484,1013430876330533017),(487,8338914727844826472562),(489,5071152112486945073019558468599923),(493,34760233285631687147348018),(504,136354474958935),(505,120410953375858),(507,6899897523071393882256),(510,968374537145335946),(514,16846119026),(515,136905640812658),(520,544759813907237043329574289551),(530,105563586494497),(542,116562259992721),(549,37783396492984790827851801),(551,123709487816849),(553,4868335444997506042271882347151475),(554,594278926894230729243063615630),(566,120410819158130),(568,1126034061355532402),(570,8523364149783218405490),(572,981902380739747955),(573,127008090284239),(574,1121523315238363340),(575,981901281160478835),(576,981902380672106611),(577,8302030243050049241230),(578,846853145309220564801958363154),(587,1121528813870309583),(589,626471714886888568383459295347),(591,66196068168295132548989075),(592,136904768463029),(600,9335174016363853611176),(601,977399330801049742),(602,1121523315909517519),(604,12618009843414642122777),(605,8191331768057909076103),(608,15033958433),(612,9335038907277064642675),(617,874040981626041832441477595162),(624,36271058496239748084465688),(625,1040455223410811022),(628,1013427576855863319),(632,119311441690777),(634,1085489568873054241),(635,1085491220153868441),(637,36574249208860685067837495),(641,1117015867454570701),(650,1121520014421336178),(652,12765664862997775466555),(655,517287690242628605853346771535619414253600),(656,74962256293718160636829811),(659,1121528813870047413),(663,123708950913169),(667,47152719195987748139311136),(674,960679252996382753288379170833),(684,9335169526510470668403),(688,75264524637605818181296335),(689,995415378779332723),(690,9335174030109829619916),(693,1085494518957662415),(694,1414166021082071069),(695,644050484600242202),(696,1135030266232520860),(697,1013430327178813600),(698,123157450194977),(707,6863017558367844589683),(712,1499200),(713,1135043461982617715),(715,1135041810500321395),(717,842271545871089778),(719,9334894774494520754291),(720,594278322246790425846043771022),(729,134705409581170),(731,76473708761179823164465352),(734,122060489023623),(746,1017933924591100018),(747,75264524642104469267742834),(756,136905372663977),(758,571984519952776809396922744858),(759,16980361330),(762,37783101318056363772248104),(763,1085497268072366281),(769,75263934238195073376559248),(770,8855504620655008465011),(771,1445724207648178236),(781,37782289463144991978422294),(783,36574286156377732552261664),(787,299616248522722925113529073690),(793,10469515297),(794,16779059415),(797,138003944464498),(798,1085456031352553616),(802,1135045109437907059),(803,554663031141388825653586690108),(808,113811937222791),(810,2066283061724913549334),(811,103916131229862),(812,7504798598752878630140239046606888),(814,136905641074802),(816,7505115550092362133623752429551632),(819,9335174030109896532046),(823,76473782579684614801621107),(824,16846184635),(826,9187564043225643262066),(835,616563660990083490834089107660),(844,9187564043226247241842),(847,15033966625),(848,16845856882),(850,5071152112789361031424639741034611),(855,571995401576583102792582938762),(857,999913480378310791),(859,9664208929),(861,118211392749703),(871,69521425946094037854437510),(873,213308745809960),(875,222652312666118),(876,224851335921670),(878,3449143),(879,3514655),(880,3547451),(881,76473450457220447221768399),(887,3449113),(889,3547417),(893,37782510941179011878092822),(895,3383583),(900,3547423),(903,37222846517228019213326997614924824720),(904,126458401448087),(906,1819510327235371014),(907,234211372765085706),(910,12214525975),(911,136901546647641),(912,3383607),(916,3547447),(918,74962256293718162717466831),(922,3383611),(924,1121528813870399659),(932,3547457),(935,67103279131938002254094475),(936,16980385906),(937,537320987417808517285672173590),(942,72544072590571531473723507),(946,3383639),(948,284755528881373903497283764246),(949,3514711),(951,1288112512663248928),(952,292766964819116057),(953,1035941726299537547),(957,614091105752682590642139422918),(958,8377184874557362683904043621482583),(962,3514721),(963,76171477306276165937881288),(965,113812339654689),(968,940872213068901044927098134600),(969,8191336267258550116494),(970,1139543211977171104),(971,3383667),(972,3416435),(977,8892344075504718160017),(978,1139531116678127770),(981,36574286124867380446691360),(982,5071218968805516983999274190823538),(985,36574286156377732552253472),(988,3416445),(989,136905372786904),(993,6369280797389296321101713841291323),(994,4612203968122623287321),(997,8302021235300099137689),(1007,113811735674913),(1011,117659959230487),(1013,5132066196709777698117437411999896),(1017,139103321661585),(1018,1117006517511323681),(1030,131954281717904),(1042,1117024664487215239),(1050,4611951758295341178902),(1052,9150666051479267647654),(1060,1035933477075992609),(1068,16108011726),(1070,36573216069578322816008206),(1071,2398346976348357214230),(1075,14899699826),(1076,69823657405504043890573454),(1078,1013431975841865881),(1082,292764764252356622),(1102,15101288562),(1105,2213875024315052933142),(1106,1139534415481421978),(1111,1558357077675171922),(1112,1396163716999209010),(1113,1288079525166710806),(1115,999912930488696977),(1116,238048629948448),(1117,157784281120800),(1119,3449209),(1121,596758433233301089616807788576),(1123,1139534415481405600),(1126,194073399132182),(1131,9150666051479267770566),(1132,9335174024063186772175),(1134,684582881179615246),(1135,8191331766408306016398),(1137,6511272506593640068554884049764378),(1139,10551947485560669921312),(1141,999913480377655311),(1144,1288079525166710798),(1146,123158188392481),(1147,9187460451637516640371),(1148,8302034746099316695182),(1149,11437526296992653131814),(1151,7708108006276379231926934898696224),(1152,623997043586536433429639331955),(1154,1288082823433101326),(1155,8486488679886492393677),(1157,37782510824073876493189162),(1158,1040449725315334286),(1159,1013430325232271517),(1160,127558852821175),(1161,292766963275579406),(1162,102815814008966),(1165,1139513522008596634),(1166,299610809352780439751368302624),(1168,4612172457769041354784),(1169,209461327659040),(1170,102814874558598),(1171,3383643),(1172,29319845736440270149992480),(1173,2580767),(1174,4612208486017445404701),(1178,14352854951277199802385),(1180,986406530055225478),(1181,1139534414675706009),(1182,139103322218696),(1184,126034796857414182844719159),(1185,106115288629401),(1186,76472638732920062094139546),(1187,69823546729544850863652978),(1190,309521584070535900715876286496),(1191,2629943),(1192,5608102962622602936342),(1193,1032517555239932545706618224699),(1194,2810167),(1198,309521584070549423609117614102),(1199,1013430876330262673),(1201,127005875388566),(1203,9150593984536427307062),(1206,12953485480),(1208,1040434330541932691),(1211,106115557187752),(1213,56826413423925238221193362),(1214,3579082729848245288992),(1215,1085485721589457035),(1216,37783211921949166198521888),(1218,990912328974811250),(1219,842273747645841542),(1220,16980361435),(1221,16779059407),(1222,3416411),(1223,9335169526511208890573),(1224,34760011924706101771681818),(1225,104576695600647841765367834),(1226,1085494516138827890),(1229,34758794281953104350101526),(1232,127558852591799),(1233,127005875323022),(1234,10551947485560401297437),(1235,1135012671697158205),(1236,1135012671898730676),(1238,9261130318940826394688),(1239,138548934615101),(1240,292764764252323854),(1244,8191327264458348617875),(1245,8523382168583667310797),(1246,1966183),(1247,1117024664151597271),(1248,1139547611097399374),(1249,594278926894212714844285698190),(1250,1135030266030686301),(1255,986406530055766216),(1256,3039543),(1263,337599988720117791765793691190697963216922),(1268,9335065933273478987933),(1269,66498779238556251163148428),(1270,571996609764109550677930729494),(1271,102265722617994),(1274,132505379938511),(1276,136904701427881),(1279,1747449987975569480),(1280,968387732693991562),(1283,11585073225236054728730),(1284,121510196109427),(1285,1103481976277581939),(1289,1085491220020134095),(1290,100617461899411),(1291,1085494518890602715),(1292,83568722632727),(1293,1130536013192208592),(1295,1013431426891849943),(1296,3210102802481504583694),(1300,1292601816894627872),(1301,616559126411297644121521619088),(1303,1581110),(1304,136904298930380),(1308,123709890977992),(1309,1121520016703504534),(1310,9335178535360402260177),(1314,1085491219147604166),(1315,1135043461982560371),(1316,846825948315481241548315213846),(1317,132506252378321),(1319,616566985831266862540575596744),(1320,74961702850856956909060248),(1323,837753097467387927),(1324,1013430876934668495),(1326,1139544861244612796),(1327,8892344075503846113422),(1328,69521425946094587946270859),(1331,1288077324331466777),(1332,8301967184405774606478),(1333,842266599142613106),(1335,3394610777814538125334),(1337,69823509831548701609443443),(1338,8855274925528133533811),(1339,75566055071195379099353292),(1343,623997044324473768516387455091),(1346,123709622419609),(1347,1855549571292463129),(1348,1135039612819579088),(1352,794657),(1353,1288061931168702486),(1356,85772108693537),(1357,96718677800160054364004384),(1358,1040449725517127830),(1359,12765709902292852490266),(1360,11409891470),(1361,999913480378343563),(1364,8302007725051442626717),(1365,75264192533143952200892568),(1366,3209985700644520198170),(1367,3579064711049474424854),(1368,3247018808627060539418),(1369,1085494518957400233),(1372,9261387053816064991401),(1374,1013430326775996573),(1376,8191336267808910180550),(1377,1085491219147604103),(1378,1013416031648391321),(1379,36574175444400187866800160),(1381,69521425946094587946287304),(1384,1121520017039089872),(1385,29319845736435871566536763),(1386,1288077325875019802),(1387,15032918049),(1390,100615448084504),(1391,15827824379233628250182),(1394,8560329705974331457736),(1395,127008761307271),(1396,1121530463808970968),(1398,12953485484),(1401,8302021240799134081227),(1402,1121530461929537689),(1403,10200997911),(1404,73752592536779443454320793),(1408,1121528814205984976),(1411,9335174030110903509197),(1412,1135039612819472588),(1415,5050916748228279694518374927663136),(1419,1013431975707648145),(1423,75566165747153472748888179),(1425,9298280541963484373200),(1427,3357676757270472687638),(1429,74962256293718162583183475),(1430,105563317993505),(1435,927847086018904097),(1438,837770698042974323),(1440,1292599617871151129),(1441,869298643475431581),(1444,138548934844507),(1446,76473782579687363916177523),(1448,136349642858551),(1450,139103053611165),(1453,1085494518957662409),(1456,1135039612819472525),(1462,1121523863517569138),(1465,127008761258150),(1466,9298280537012527595635),(1467,136903762043084),(1468,123158188458017),(1469,75564763627946491797192819),(1473,968358042658750598),(1474,118207768879242),(1478,9335065932723656450247),(1483,121510733349021),(1486,1121523315976560841),(1488,136903761952921),(1489,76171514199764863985188979),(1490,950359589014364275),(1491,11806479192865622130720),(1492,1441220604597854240),(1493,1139547610493149365),(1500,11843647428077900193814),(1503,9150593986729276547159),(1505,113809252540554),(1508,1117024664487215287),(1509,5050916748228279694518374927654944),(1514,1121530462130856089),(1516,66497856869814173953056908),(1519,69521425959608685430431946),(1523,1139547611365736648),(1525,1126003273486229651),(1527,123158188490785),(1532,14020088512500852293692),(1534,1288077325875019790),(1535,999912926259847243),(1537,36272091640008665385730100),(1538,121510599155912),(1542,1135039612819472587),(1544,9298280541962209190092),(1545,9298244502719494168718),(1547,121510196502728),(1549,12987052816778589241376),(1550,1040455772629557383),(1554,1040449725315375251),(1558,1121523315305160857),(1559,981868287690989591),(1560,12618090910408166268950),(1562,5030594721826719419175362844950680),(1563,999918978607997129),(1565,34760011924705551143452694),(1567,16980361403),(1572,1085495068377948360),(1573,1121528813870399686),(1576,9335137992516986142927),(1582,111611974123661),(1585,981870486713802769),(1586,563003285641371677),(1589,103916399558813),(1590,224854087524358),(1591,123709890822301),(1592,8302034751047790559389),(1593,1126002723327918234),(1600,999912930287337611),(1602,1035927981263011974),(1603,12685050024),(1604,127558852821161),(1607,26297162157928486757777430),(1611,1687745),(1613,1126003273486385299),(1614,544755278406032920444406988938),(1616,1040448076048335047),(1617,10403111055),(1620,13892731023),(1627,127005942538390),(1632,1040455773166624934),(1633,1116998272919207993),(1637,9187446934790850674869),(1639,127008760782983),(1641,1121528813870399654),(1643,8302034751047723122845),(1644,9187518998980616093849),(1647,75263934305763913543311520),(1648,121510666264714),(1649,1859699),(1650,576949579732933302138698842246),(1654,1540279456911474743),(1655,8265006121920630620221),(1656,3209985700644520198158),(1657,927843788289327131),(1665,9298086840439994327101),(1667,8523413693231168536710),(1670,6899906537418346700947),(1672,137451504246938),(1674,136901614207129),(1676,12886179873),(1681,1130531065322496166),(1685,9187577554024525258919),(1689,12080996520),(1692,56826413423925238221193367),(1694,117657945956491),(1700,16174710952),(1701,1974452),(1704,3394610782210772647950),(1708,12987016787981905813536),(1709,1135039612752502985),(1711,8892344075504718643412),(1712,9335174027362191507637),(1713,75869135098843875815719068),(1717,136904701657257),(1719,69823657423518442399604878),(1720,123708951314577),(1722,5091454329735835829346296296702086),(1723,1121528813870252205),(1725,15503999145),(1727,1121502422637977753),(1735,123159664853081),(1740,8191336267258751205514),(1743,1121528814205788361),(1746,9150449853955188408377),(1749,1008925627905581208),(1755,9150666030035837517881),(1757,15637840044),(1760,113810863341714),(1762,136901614297260),(1766,9150666051479267508390),(1767,117657945710681),(1769,12987016787981905428497),(1773,981870491076845706),(1781,842273747646120104),(1782,8191336267258549878922),(1788,6899906541816393212058),(1790,127008761233591),(1792,9187564043226247192749),(1804,127005942538418),(1806,124528657263935275810693152),(1808,113262180835386),(1810,1139513522210095258),(1811,11437499272096421175318),(1813,34759827313132582266470426),(1814,1139544860841803964),(1820,136903762042904),(1822,10469466139),(1826,544755279439118145865691332752),(1831,1396163716999208998),(1832,1288061932712206361),(1834,1441187618913443865),(1838,41875225666782005104206695762565955729),(1841,1035911484024561697),(1844,1474705),(1845,1837537373954220104),(1850,9187491980680044454033),(1853,37782510950181810334679046),(1858,1121530463808970936),(1859,1121530462734844057),(1861,1013431972486389905),(1867,213858702778378),(1868,101716839465128),(1872,9224385467731911786650),(1878,14020088509750865256508),(1880,9187491980133442781341),(1882,127007485935751),(1883,1013431976714698841),(1892,1966310),(1893,11806461178467179749408),(1894,9150404801458388541468),(1903,100063678832697),(1907,1441187618577784864),(1910,37782510891613025684635670),(1913,65590940765836210233147406),(1919,1589820698388570126),(1925,136343804387383),(1927,309519770017737215563647942678),(1928,1966159),(1929,1966286),(1930,83567246254135),(1932,1121530462130839705),(1944,8892344074404871397580),(1945,1121528813870317752),(1947,1445703312900284454),(1948,1121498023584923801),(1959,138553095626845),(1966,9664471073),(1983,1139547609419407541),(1989,284752808613717738307371589654),(1991,284752808613717738307371589657),(1998,14899962043),(2000,8523373161384681005198),(2005,10552519480646496944150),(2008,309519768837001462063827255318),(2016,981868291314892833),(2028,12987070831177367224352),(2035,132503702003891),(2040,13651572463043227607090),(2041,9298244507668504617179),(2042,1884366),(2045,9150666047630171045977),(2046,9150593984536695742522),(2048,1884353),(2051,1585329197751664657),(2066,36574175444400737622622240),(2071,207262304370720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3ff203ec0071e25 0x32048c4cb08f6 0x1d0403b86ff0ede 0x2860a1836910ea) (w 0x20ca05bc00702c9 0x24441e8da5204a 0x23c40ef88b28123 0x1b4c32c879f0e12)) (q (w 0x21c43a40b984c6 0x2e41628aad0caa 0x16d407c8327064a 0x4092043c2630286) (w 0x1f4456380338066 0x401c40e40b98f8e 0x2434435807f01e6 0x1bfc3c288b301c2))) (q (q (w 0x21d43a0874700ee 0x50c76f80b906d2 0x3844cd40b98122 0x207205ec90d1042) (w 0x21ac03f81a3204a 0x2e40448edf017a 0x5404881431132 0xca03fc0b700fa)) (q (w 0x21cc40d8ac70592 0x1c03f887d10f2 0x20f2019c0b700fa 0x195203fc827010e) (w 0x1fcc661809195ee 0x98c353807f0fb2 0x20f441380190286 0x98c04840199dbe)))) (q (q (q (w 0x1fe23d882109da 0x1fc4358e2b1041 0x1f441b81430032 0x6643b8033016e) (w 0xafc1b140338982 0x9743cf8e190e92 0x218c1ed86290656 0x14843f985ad006a)) (q (w 0x3884307812d166e 0xa4435800708ba 0x1fe01980150032 0xf040ae8e8b0fd1) (w 0x640c8807f0123 0x218a03fc0010066 0x2cdc3f980350326 0x38840a1860f025a))) (q (q (w 0x20841d4802910d6 0x1c00a803300fe 0x3a2c3f040158032 0x198201ac0010f92) (w 0x2ec49d8e2713a2 0xa44358185165a 0x2aa203fc82104c6 0x20420d84cb0716)) (q (w 0x50c03f84410112 0x20840798809006a 0x21ac0c2845d016e 0xa40c8818b032a) (w 0x401980150032 0x640c880330122 0x19ec4a040158002 0x68c4738aad0e02))))) (q (q (q (q (w 0x54425401990d6 0xce396847a802b 0x9400085ef1135 0xd643b8015106e) (w 0x32c35780090205 0x40448005121a 0x20744b39024800b 0x384046847480ff)) (q (w 0x132c002821b1386 0x221444f847b0722 0x277a002c0011046 0x36dc002886b1ff6) (w 0x1f400a8007110a 0x1641b8143006a 0x132c76f90251105 0x2b1c441400788f6))) (q (q (w 0x21ac76f807f002b 0x1f40028899000e 0x3b7c2b74005806a 0x239a003c14309c6) (w 0x21ac76f88211176 0x20dc0028899000e 0x212c43b803500fa 0x1adc74587ee800b)) (q (w 0x130400081911a32 0x24d2002c84b000a 0x137473d40079d2e 0x260409f813d01de) (w 0xd60378fb1129a 0x3ec2037c32b0c9a 0x3cc088407d81e6 0x3b3403e881080ff)))) (q (q (q (w 0x1134054407d8ff2 0x206000818509ea 0x2fe2048c0011311 0x269c44c889b1246) (w 0x2de29c80050122 0x208444183f10145 0x177448840b990d6 0x338c5ad80b919c6)) (q (w 0x1405b8b971e26 0x1844f740b78982 0x273c53b40b99346 0x2d6c000869b0ab2) (w 0x23c3d840bb99c6 0x134456e8cb6811f 0x19fc33e82bf05a2 0x338c48885d3011e))) (q (q (w 0x22644c4889b0c9a 0x28a047c001106e 0x226a051c86b09a2 0xb2405180bb00de) (w 0x220c41b808f1042 0x2dc0028f131132 0x2a037c84b0982 0x23e60e804f01fe)) (q (w 0x17641082c900b9 0x784051c5870015 0x307402782bf016f 0x40bc0b940bd99c6) (w 0x23c48889890ba6 0x226405e800119c6 0x1b5c38a8134817b 0x1d0409f872100ca)))))) (q (q (q (q (q (w 0x196131836701f2 0xe442788a5713d9 0x3b7a05fc9bb08f6 0x140378899017a) (w 0x208407980c6818b 0x21ac06280c79106 0x1405e883700ba 0x1304671806f1132)) (q (w 0xdfc03b807480bb 0x156c14084190a62 0x41bd83cb086a 0x17602e884a80df) (w 0xeb203ac3870909 0xeb400240bd8002 0x1aca02ec00100ba 0x3094557800b083e))) (q (q (w 0x38423d84cb0262 0x119c52540c58002 0x13b407e85a30986 0xa6430f40c98002) (w 0xcac32680c90fde 0x226c68385d31472 0x26242de891116e6 0x3c4c44c883703c2)) (q (w 0x4671805d000a 0x287c4a340c99096 0x1b2a065c54d0a9e 0x32405e40db8002) (w 0x28f446340c9800a 0x1a6c2a887950936 0x3fcc04040eb8002 0x17400280eb1e26)))) (q (q (q (w 0x1405e80c9030a 0x32434d898a8193 0x2aa075c00500ba 0xafc0918301015e) (w 0x307402781e1016e 0x284c671808f1566 0x3ac6ad8a390152 0x32402e843f000a)) (q (w 0x1f52047c1651096 0x154c0ca85a70882 0x212c00081850fbe 0x324002805d011e) (w 0x12047c005017a 0x18a054c05d142e 0x21740798cf30812 0x208413182c90c4e))) (q (q (w 0x29741918899106e 0x1a944358457092a 0x1a6c2ac80bb14ee 0x2a402e808f000a) (w 0x38f431340638002 0x269c44c88371042 0xd92031c08f00c6 0x125435240ab9772)) (q (w 0x156405d8a5d14ee 0x226a057c0010d36 0x2bc41b80bb9f62 0x330c57b80ab0646) (w 0x14031882109ee 0x4054808f00ba 0x400283ad1e26 0x23ac67840639096))))) (q (q (q (q (w 0x2bdc41b82631f16 0x132c542886b1986 0x15646288f311042 0x142a88063087e) (w 0x2a6000808f00ba 0x3cc44c82c900cd 0x2cac43588371042 0x23c0318ce30152)) (q (w 0x40448d6e80cf 0x2ae57989848153 0x19e00080670bdd 0x1c0c3f086f30441) (w 0x1fc07984f70f62 0x21ac4d383370d02 0x20fc05f894d0c9a 0x338c285883d1b4a))) (q (q (w 0x284c41084cb087e 0x140338d5b1472 0x4047805d00c6 0xa9c4a7836480ff) (w 0x2ac2057ccc315ee 0x105403e837f026e 0x2a1427683cb10d6 0x132c21f89a7015e)) (q (w 0x284c410807f04c6 0x140338d5b1472 0x4047805d00c6 0x1c8470e88a680fb) (w 0x330c57b82a71f62 0x1fc131807d09ee 0x23c033805d1042 0x23c410407d8002)))) (q (q (q (w 0x20dc78580ba80ff 0x2cac435807f01e6 0x19c0318ce300fa 0x11ec06580aa80fb) (w 0x217c71e8836811f 0x13541c340ab934e 0x31b467684af0eb2 0x393c750801708ae)) (q (w 0x217439087650262 0x2a6c195874110be 0x154c41b88991136 0x21ac0798f0b0156) (w 0x1f4202807f011e 0x17400285b500ce 0x5e425806307f6 0x34642a980811e25))) (q (q (w 0x18e002805d002e 0x614436895f1659 0x154c03180678002 0x1402e80171a32) (w 0x5e00082b4800b 0x226202ec0051fe9 0x402e80050062 0x15ba031c8831042)) (q (w 0x21d203ec1430592 0x13744ff8e9700f2 0x110c56987d501aa 0x195403e8419083e) (w 0x40a182630592 0xc2c0e8804680f3 0x11e390873511f6 0x15402f80d702f1))))))) (q (q (q (q (q (q (w 0x16dc5aa83d506fa 0x17c4bf8d9880bf 0xeac3f7807900fa 0x40a186270646) (w 0x50c31383291012 0x50c43a405f90ee 0x3a5c16786d280f3 0x1e402380490e82)) (q (w 0xc941648263111a 0x17c0a18627064e 0x50c042865510d6 0x1444c82c910ee) (w 0x20dc031826300ba 0x401840479106 0x106c2398bc28063 0x20244fa89450162))) (q (q (w 0x13c09881370f4a 0x13c4022405f8002 0xeac32a87ef01c2 0x98c063886b00be) (w 0x1401888210592 0x20dc02388990ab2 0x14764888300ba 0xc47fa40479136)) (q (w 0x208416480348063 0xcac44c864d0062 0x220c0028837008e 0x201c27b87ec806b) (w 0x43d140478002 0x21dc22b88a480bf 0x1d9409881430956 0x2a1c5a08a6701ce)))) (q (q (q (w 0xe247fa8a130996 0x1b8c542886b0fde 0xe2421f8a13131e 0xd40028ff5106e) (w 0x14764889b1132 0x1e6303836480c7 0x760008eb70039 0x2fe203ec00109ed)) (q (w 0x10fc00e8539009a 0x226441b832b1fea 0x3b240318035000a 0x1e4200ec84b000a) (w 0xd62c6858b074a 0x297a026c6510015 0x35c2031c0010f0e 0x304c031407f8786))) (q (q (w 0x21aa031c001087e 0x74010408190ba 0x4c410c40859136 0x2c6092817e815f) (w 0x254c07084cb0075 0x1d0c30d81a1124e 0x208454d82c90e82 0x220c0a1853f0062)) (q (w 0x74002889910ee 0xee41b80850656 0x14fc018891d1041 0x21ac44c88771106) (w 0x21419580050076 0x28a4478403b906e 0xec43b806300ee 0x20dc04286a700ba))))) (q (q (q (q (w 0xee0028ec9000a 0x134438e80af10bd 0x85c54d82c910d6 0x16c444180311042) (w 0x21419580051132 0x7401d8405106e 0x20441040318002 0x23400585d5079e)) (q (w 0x3fd4031804f00ee 0x1401885b11132 0x21419586a7003a 0x14764803b106e) (w 0x1bec5ff8a6e803b 0x212a018c0010a7e 0xee56b801d803a 0x21640348611008d))) (q (q (w 0x398a023c1910316 0x11e02388490a5e 0x176596824b0fe1 0x183402e807d1129) (w 0x1468c803b008e 0x76425801d0322 0x1a3a01dc5e90bad 0x9b2023c40705da)) (q (w 0x384269405d85b6 0x56401c40698b1a 0x13bc1ad40398262 0x2161728b3c8103) (w 0x5e2057c1371dd9 0x338c66740bb87da 0x180c0d98e74817f 0x139443440c78002)))) (q (q (q (w 0x15ca064c00108f6 0xe7c1be40cb8372 0xf2c22b846d0036 0x31b429a85330eb2) (w 0x420283fb0262 0x35632e8af48037 0x12642c588cd1f41 0x13c06281550a72)) (q (w 0x2a74070847b0996 0x2b2062c00107e6 0x2d4206bc47b09d6 0x2941c58a390792) (w 0x1c0c36e8135039e 0x28bc1318bfd19e2 0x296007888310d6 0x106c21c843f11ad))) (q (q (w 0x1c9c3b584ad06fe 0x13c4f781cf026a 0x220c6718a2f01e6 0x3c435800100ee) (w 0x13643ee40eb814a 0x1c9c36f8a93101e 0x6cc4f781cf026a 0x3ac26580cb0ae6)) (q (w 0x13c44180a500ee 0x21ac0078a2f01e6 0x132c0658dce814b 0x220a065c00f1106) (w 0x20dc052800f113a 0x338c2b589be814b 0x220a075c0a508f6 0x294075808f018a)))))) (q (q (q (q (q (w 0x98c00c408f992e 0x20dc44c81431656 0x23c517887719c6 0x2d0c72240198492) (w 0x9040ad859d093a 0x294411d8247186a 0x23c0d9886d19ae 0x1fc3ea40a58002)) (q (w 0x2024021854314de 0x1c04021c87707f6 0x226c47380a500ff 0x21ac05680f310ee) (w 0xfc04788210bde 0x3942052c0010032 0x202457b87ef00fe 0x220c44d827709da))) (q (q (w 0x20842f780a508f6 0x6401f808f001e 0x92478988370002 0xf2457b8834801f) (w 0x98c0638a391012 0x262441b88211136 0x3c01f80ad003e 0x12c200ccf130002)) (q (w 0x2ab426582bf0476 0x98c6b581430346 0x21dc67188210c8a 0x21ac3658019007e) (w 0x400780ad096a 0x661248f13106e 0x1c0405680c70085 0x2f443b871d11ce)))) (q (q (q (w 0x226c01f8821106e 0x400c800f0bde 0x1fc06b886a80ff 0x73203fcf13001e) (w 0x2db40568255021e 0x3c03f80190bb6 0x665488882801f 0x28e466f407f801e)) (q (w 0x23e5ce80010ae6 0x2963e582570fdd 0x37c0c380a70fdd 0x226406580a51012) (w 0xfc410802910d6 0x338c047800f00fe 0x23e007818500fe 0x26a052c08914d1))) (q (q (w 0x47e087cf10da 0x29e000886c8137 0x7ac14382130e2d 0x281c18585190092) (w 0x1b844c681831c4e 0x1db43b387090e52 0x3cc26587531862 0x2084131802910d6)) (q (w 0x61466b40498286 0x13ec3fa40c58002 0x1241a680c50a72 0x2084014886b030a) (w 0x21b43fd40cb807e 0x1f240c781890fc2 0x32c04d40d78002 0x61405280d7011e))))) (q (q (q (q (w 0x318a04dc00f00fe 0x32e01f87cf018e 0x5bc54c82f31201 0x32c024834d018a) (w 0x1fc05280d70136 0x3c01f8185011e 0x5ea024c2491e26 0x31c61a82fd0b3a)) (q (w 0x29c062835106e2 0x61401f80a501be 0x1fc44e800f0052 0x92478980010092) (w 0x35646e98082801f 0xc36c86e51cd6 0x9240078ec88007 0xf2c1f78984801f))) (q (q (w 0x42d440499376 0x20e00085a280ff 0x169a047c0010835 0x4298409b8002) (w 0x32e0008418818b 0x1d3a06bc0010985 0x445b40eb8002 0x3be000886681db)) (q (w 0x2b2a078c0011545 0x458b40fb8002 0x3fe0008c3e81fb 0x1df2082c00114c1) (w 0x43e1410b8002 0x4460008bde821b 0x2b0208cc001186d 0x4638411f8002)))) (q (q (q (w 0x49e0008d5e824b 0x304a096c001078d 0x46cc41338002 0x5060008ce48277) (w 0x11520a7c0010d9d 0x461a41558002 0x576000877a82b3 0x1620afc0011901)) (q (w 0x41e940598002 0x58e000868682c3 0x3e720b2c0011bd9 0x44dc41698002) (w 0x456000811482d7 0x39d20b7c0010b41 0x46b741758002 0x5f6000838c82ef))) (q (q (w 0x1b20bfc0010839 0x41d8406d8002 0x61e00087928307 0x114a0c4c00114bd) (w 0x446f418b8002 0x64600084ba831f 0x13d20c9c00119ad 0x447c41978002)) (q (w 0x67600082188337 0x2a22000c00113d1 0x158452780830bce 0x2f9c348419f887e) (w 0x7bc60d41a18bc2 0x468c41a789a2 0x120c04d4001830a 0x2cb407e84248353)))))))) (q (q (q (q (q (q (q (w 0x600084ff1462 0x19a07ec1b102e9 0x6ae68c81851d62 0x1dc1bf83c302fd) (w 0x249c0c084af0a26 0x1e243bf87090eca 0x211c1af884482ff 0x239c4958022835b)) (q (w 0x6b607981ac835f 0x1e143a087b70a3d 0x1da20d8c73b0e6a 0x21ac2658ba10fce) (w 0x6f40088aaa8367 0xd944a788b08023 0x676098819c836b 0x19620dbc9550551))) (q (q (w 0x68434a41bb9dce 0x24f404141a19742 0x7165d08f18837f 0x2f2a0e4c45d1441) (w 0x30b479c41d18a7e 0x212a0e9cba11e66 0x3c00e41d5801e 0x3c000801c83b3)) (q (w 0x3c0d5801c83b7 0x6540ba87d483bb 0x212c0bac1851a32 0x3b20cac1d9001e) (w 0x3c00240ed8786 0x1dc46e41df9d92 0x3c4c5ce875d0192 0x1d040dd41e599c6)))) (q (q (q (w 0x1c8419283270f32 0x98c45881b50e46 0x2c9c07687d48377 0x132443b845d010e) (w 0x1c7433c8f130d4e 0x98c0ef81e510d6 0xa8c76481d5106e 0xb1c0d087ee810f)) (q (w 0x16d40dd82bf010e 0x79443586790d4e 0x75441b826303be 0x3b600c80879d92) (w 0x3c07680010009 0x192000c0871d92 0x6d4162800b013a 0x1fba002c2630656))) (q (q (w 0x13c0024065814e 0x79443581af10ee 0x16d4671801d15ce 0x444d8f131d92) (w 0x3c425883704c6 0x77a002c0190003 0x3c00281d502ea 0x13cc23d40018002)) (q (w 0x760008020800b 0x155c27c846d15f1 0x226a043c0a90cba 0x186c43b409d803a) (w 0x1fbc02482c701ca 0x126789800508fa 0x1f545fe807b0005 0x4fc04386ff0f0a))))) (q (q (q (q (w 0x2ac3a08747027a 0xcac0078ba710be 0x21ac079801d1e26 0x754764809d0092) (w 0xe000883703b2 0x2024238825d0081 0x5dc043865d08da 0x2b52043c4050112)) (q (w 0x1ec73586ff18da 0x2ea448989210e82 0xb142fa80870faa 0xcac26784cd0006) (w 0x12443580f31e26 0x7640ea8ec9013a 0x217a076c001106e 0x5de1958ba7033a))) (q (q (w 0x244c2a282c31269 0x21e19580870faa 0x133c07682c10005 0x21ac0798f13010e) (w 0x754764809d0092 0xe000883703b2 0xa8c0078a290095 0x1fbc16381768097)) (q (w 0x12c20280031b1e 0x274024886b01e6 0x20dc0ec81d51d92 0x6444188950002) (w 0x10c51c8a588007 0x2a4c15f870101aa 0x13fc05388090156 0x3c4c00f889b001e)))) (q (q (q (w 0x135c03a40439d92 0x31b400d87590ec6 0x4f403d88770eca 0x1dc4489861b0e82) (w 0x1fbc3ea82c71caa 0xcac4de8f131e22 0x7c1338c6f1136 0x12d4435871d0086)) (q (w 0x7641518ec91e26 0x20dc00181d5003a 0x3c54055401b8002 0x21ac38e80430036) (w 0x3c7898ec9096a 0xc41b80010546 0x60ec801d03aa 0x600081950005))) (q (q (w 0x19a415282bf1d09 0x35ac2e581cd039e 0xe2ed823f19c6 0x22c40728e3910d5) (w 0x212c01382631c4e 0x18444e08837001e 0x40ec888d0042 0x13240d188768037)) (q (w 0x1fbc2798ba110d6 0x132c010801b058e 0x20dc7fa86111382 0x4007884b111a) (w 0x6dc25c401b83b2 0x7641987e101d2 0x3e3c3938adf0fd1 0x2ddc435801d0006)))))) (q (q (q (q (q (w 0x38b46248d610bfa 0x132c1d782bf05da 0x19a42508ae91d0a 0x32240e7837f039a) (w 0x8fc67185cb0b92 0x8400081d90bb6 0x74c3f540038036 0x6c2ed8b071462)) (q (w 0x8fc151800f0006 0x64001c1d90002 0x8e2001c00303b6 0x13c49c8b970822) (w 0x20435d81cf0262 0x281c40488770406 0x8c485886b054a 0x1c7439087350ada))) (q (q (w 0x2e9c7d8874101c2 0xcac7fa80010546 0x3c42580031136 0x6e0ec883704c6) (w 0x21ac07084cb0089 0x21dc09a82ab0a8a 0x50c37f8721000e 0x2ea407c8741027e)) (q (w 0x76131832b1fea 0x1c315871f0a89 0x4fc2df86ff0f2e 0x2ea407c801d0e82) (w 0x98c195888d0faa 0x4125801b057e 0x3c425883703b2 0x6444180031136)))) (q (q (q (w 0x2b4429c88fe800f 0x21ac3a087b709d6 0x21dc01181af0e6a 0xc44d81d9033e) (w 0x20dc131800f1096 0x40038ff5087e 0x4007824b032e 0x6e20281a4800f)) (q (w 0x764fa89071821 0x415182170036 0x3fd400385b10006 0x814184401b83b2) (w 0x21dc7a781b10286 0x226c19586130036 0x3c42588370006 0x352200dc00103b2))) (q (q (w 0x1dc412287ef0a2a 0x220c0cf88770286 0x226c1958ff50036 0x3c42588370006) (w 0x1e00381d90002 0x1c7ae81ab1105 0x3c7fa81d90496 0xf2c06540078002)) (q (w 0x2c2420680c48037 0x524647806f08ae 0x2c1bf8ba30ffa 0x2e74020804f039e) (w 0x6b46698ae70b92 0x214c2ed8ce304c6 0x125c43580f3108e 0x107c779803a8047))))) (q (q (q (q (w 0x14fc01886fb00ee 0x2112018c49710d6 0x3cc0118031017a 0x3c4158853108e) (w 0xa8c24b886b0006 0x8e003800103b2 0x1dac25684cb0f75 0x73c07981350e4e)) (q (w 0x338c2e4837f19a6 0x8d406540318bb6 0x20da020c5db181a 0x76424b886b0062) (w 0x2c3a018c001000e 0x20fc41987fb0a92 0x269c0ec80070002 0x36aa021c00f0006))) (q (q (w 0x91458481cd008e 0xee2ed8d770076 0x26a417b81c70e1d 0x70c00182a302f6) (w 0x4347d54045801e 0xd943a086ff0e6a 0xafc02289a70086 0x12742488e851432)) (q (w 0x19d432e849909f2 0xc401d843513ea 0x125c125886b0046 0x40ec8003001e) (w 0x13cc3dd4023800e 0x338c3e28a7f0fde 0x226c000800703b2 0x20dc007884b0006)))) (q (q (q (w 0x20dc0e88877017a 0x8c44d884b1106 0x1c0018001001e 0x2ac2011c01903b2) (w 0x2c2508bd90262 0x91431e808b039a 0x2d8424b886b1c02 0x13fc2658ac3030a)) (q (w 0x26c0c480930106 0x3034522837f1646 0xc011843f0bb6 0xc60ec80070002) (w 0x338c53f84eb0f75 0x12241d18c028077 0x12ac3568113095a 0x1d143b287b90dde))) (q (q (w 0xcac5d487410e86 0x1fbc16380e9030a 0x13fc14185f310d6 0x26c1eb84cb09d6) (w 0x1eec0fb8b011646 0x43c34c8a4b06fa 0x226c42588370076 0x19e40118d5b0062)) (q (w 0x4001800703b2 0xe4108001801e 0x20dc2c881430bd9 0x36c16f82231efe) (w 0x3b2400181e103b2 0x26427c812e800f 0x10f417380d9012e 0x16469e8d3314ea))))))) (q (q (q (q (q (q (w 0x344d189ef0412 0x7846718cc1010a 0x1fbc07389128047 0x2dc173889b0656) (w 0x8c03b808b106e 0x1c6718cc110d6 0xc08081e10b22 0x322003c1d91d92)) (q (w 0x228a018c47d06ee 0x46c01c8179134e 0x18ec2d987ad022e 0x26a46dd8d6b02aa) (w 0x386413781cd1cd2 0x4540298d3d05ce 0x38401582030412 0x344d189ef0172))) (q (q (w 0x2f40288837001e 0x3b24001802103c2 0x226a015c1d9000e 0x60437f8741174e) (w 0x38644b182bf01c2 0xac03b8ca904f2 0x1c0108591106e 0x1e00c8ec90006)) (q (w 0x13ac47b88d9037d 0x59409d839c8043 0x6044788c2e8057 0x4940de807e8073) (w 0x103c05b82e70d16 0x37f448880890116 0x19440078ce30046 0x1c0ec801f0006)))) (q (q (q (w 0x13fc66c401f9d92 0x27bc69e82090a2a 0x360f0800d1346 0x9e405082bf1c31) (w 0x8e2c8887f0016 0x2c13c83051225 0x164401180250656 0x20dc00680770116)) (q (w 0x12d400f80bd0ea2 0x1944764800703b2 0x774003400d8006 0x2046654007801a) (w 0x2ddc0b5837c801b 0x33c095401f8102 0x3d45ba85970402 0xb9c5d08bd5142a))) (q (q (w 0x5045d581cc8047 0x53c0158061047e 0x9600380910ca2 0x7341e6805d0015) (w 0x159421a823f0196 0x963288007004a 0x1bfc3bf858f1105 0x2e84435841f0072)) (q (w 0x132c048856502c6 0x27c0128077106e 0x2141fd8007001e 0x28a01cc00303b2) (w 0x10e31182350d16 0x22c01c85fd086a 0xc0428651004a 0x764003800f013e))))) (q (q (q (q (w 0x17f4021403987f6 0x840b18025020a 0x24408c8039087e 0x19441fd800f013e) (w 0xc0ec8085000e 0x152403480ae8043 0x226c4258809026e 0x20dc06989a71106)) (q (w 0x107c22180230386 0xe74291852d011e 0x3c608801f029e 0x1914027800b0266) (w 0x1c0ec80db0042 0x6a00fc0030ca2 0x84322801f086a 0x34a00dc00701b6))) (q (q (w 0x7e1bc8149172e 0x84322804f0099 0x2c2012c00301b6 0x3c4258809026e) (w 0x8c0e1801f106e 0x7e027800f1822 0x8e11f805d0399 0x9400f837b003a)) (q (w 0x194400d80770112 0x36c0108645010a 0x67c001800703b2 0x76406d80210c8a) (w 0x5c441401b800e 0x101416b8d4a802f 0x1c00d81d901b6 0x338c669401b8006)))) (q (q (q (w 0x6c0f0800703b2 0x103c6bb401d8006 0x149c6e289a10212 0x744ca81d90bb6) (w 0x1c001801b03c2 0x1e21f81a88007 0x76400781ab0981 0x10e404740038006)) (q (w 0x1b4650400f91ae 0xd6a00dc43d011e 0xfec2b08a4f0cce 0xf34065401d887e) (w 0x860018f12803f 0x732001c0031fe9 0x8fc12288210a4e 0xc0ec80210002))) (q (q (w 0x2001c0ff0003 0x9c4000402182d2 0xe619d8000804b 0x2021c3430001) (w 0x54c00040458b36 0x1260a88000808f 0x2025c30f0001 0xc5c000404d8296)) (q (w 0x1460a38000809f 0x2029c31b0001 0xc740004059863e 0x18634e800080bb) (w 0x2034c3210001 0x1a8c000406d8632 0x1d6350800080df 0x203dc3130001)))))) (q (q (q (q (q (w 0x834000407f840e 0x20e18a80008103 0x2042c3110001 0x26b40004087868e) (w 0x24e07780008123 0x204bca6b0001 0x25dc00040999936 0x27609680008137)) (q (w 0x204fcd390001 0x344400040a192f6 0x2ae69180008147 0x2057cdeb0001) (w 0x35fc00040b19bf2 0x2e67128000816f 0x205ec9250001 0xdd400040c598d6))) (q (q (w 0x33e55c80008193 0x2069cd0d0001 0x181400040d597d6 0x38e071800081b3) (w 0x2072c30d0001 0x2dec00040e79fce 0x3b62cf800081d3 0x201bc0370001)) (q (w 0x9ec00040ef921e 0x3fe157800081f3 0x2086c7730001 0xfdc000410f92e2) (w 0x45e1b680008227 0x208ccc730001 0x2af4000411b922a 0x4be4c38000825b)))) (q (q (q (w 0x209ac6710001 0x5c400041379236 0x4ee55081cc8003 0x75c07140a38146) (w 0xb2443a413d85ca 0x5e0808016827f 0x28a0a1c02f02c9 0x25c08c800b011a)) (q (w 0x1aec08d409780ea 0x50a07ccb8501f2 0x2640228dc1011a 0x230a022c07500a6) (w 0x1aac2c685f3083e 0x1d0c3a387b90f0a 0x14fc42582c906d2 0x21dc44d82490c9a))) (q (q (w 0x840018ec91132 0x3e43f740539042 0x16c426884df10d6 0x59c43b40999132) (w 0x12c47140f98592 0x25c1b483230262 0xb2407c8099008a 0x226c124853f1096)) (q (w 0x3b24010889910ee 0x14c03a8003021a 0x14403640459042 0x10c5ec8a008097) (w 0x4e422e880910d6 0x2a7c28983e90262 0x32c1e183d518ba 0x14fc0e6823302ca))))) (q (q (q (q (w 0x1dc642405390ee 0x21ac270890506e6 0x1d626588210cf2 0x129c22e88af01f5) (w 0x17cc1f08d9f00ea 0x24c75686b10ca6 0x1d61d2841f0a7e 0xdcc00580c10095)) (q (w 0x974036404b91ee 0x21ac56a88b10262 0xc8c19b88090096 0x163420f805300ea) (w 0x1c8449387b90f0a 0x1d043a187470dfe 0x92c086824506d2 0x92442588210126))) (q (q (w 0x21dc44d853f047e 0x19ac34b40978996 0x73402989f50c42 0x5fa04cc2450126) (w 0x12c43580f308ba 0x202404c86950c42 0x249c1b38323066e 0x4343c4877f0e92)) (q (w 0x2084049823f0496 0x2a04cc8770a7e 0x2761c9809d17b2 0x27443580f31875) (w 0xd9c19183371012 0xf5462e874907d2 0x32c3bc837f0786 0x8cc118805302ca)))) (q (q (q (w 0x14fc410810d039a 0x1ee403a405390ee 0x1d043a186ff124e 0xa446a5407586ce) (w 0xfa4098806d02f2 0x11741ea8c5d0416 0x12c43580fb01e6 0xcdc34a88090bce)) (q (w 0x107c02980750646 0xafc12280990b1a 0x92c08684cb012e 0x92442588210126) (w 0x21dc44d853f047e 0x14e5bb81b28097 0x70c0e681130015 0x42c43584f30322))) (q (q (w 0x264029837b086a 0xda463282bf1012 0x1e243bf8749048a 0x212c29f804b1fb2) (w 0x92404988771136 0x8fc125810d008a 0x220c01080031d92 0x11412488f4808b)) (q (w 0x1167fa8ec90496 0x128200bcff5002e 0x20408a806d0282 0x8f40e6802b015e) (w 0x23d4080813d0112 0x8a025c03f0052 0x10d400f4023827a 0x8fc0e682db001a))))))))) (q (q (q (q (q (q (q (w 0x360458003027a 0x7e08080230016 0x73433581c51b1d 0xf3411f89f51252) (w 0x53c09981050786 0x3b24080813d0056 0x11740018f4f0096 0x11400b887710d6)) (q (w 0xb6c07140238042 0x4f403f8237039a 0x34c05881cc80a7 0x4c409c880900a6) (w 0x1dc0458d510016 0x7c435845d0046 0x40409e88771e9e 0x5c0258ec90006))) (q (q (w 0x3fd44418021008a 0x1bc4c580178126 0x464051401f9fea 0x3cc45c6811e8047) (w 0x116030843f169a 0x56c52c8c170195 0x2922025c46b0966 0x73203ac86b0fce)) (q (w 0x2bdc4d840978232 0x4442768cc31096 0x1dc6068a131042 0x10fc03181831512) (w 0x92400182451fea 0x7e00f80171d92 0x23a027c04f01b5 0x73204cc08d0726)))) (q (q (q (w 0xbc11c409d8072 0xbe0868c8502ca 0x262a051c18b01ad 0x8cc00340b180de) (w 0x5c00f81851d92 0x9d40538b2c800f 0x4004003802f0112 0x1e00b801f0162)) (q (w 0x64c053859d02b1 0x3464014818500ce 0x1e0038ff4803f 0xa603f811715d9) (w 0x20c066804b01ed 0xbe11981cd0236 0x2d403682950255 0x124c23f80c1039a))) (q (q (w 0x5c0178b8301ae 0x376c51d402f821a 0x49401e802f1412 0x93404c86350022) (w 0x400427588f715a2 0x92c086823f0042 0x1c00b843f048a 0x5f41ea40119d92)) (q (w 0xd6c5098d7501f6 0xb1c0f4402f887e 0x21dc42587ef065a 0x208427f886b01e6) (w 0x84800898b005e 0x5c003810d0006 0x24c7fa80111d92 0x461248012800f))))) (q (q (q (q (w 0x19ba003cec9000e 0x1bc2a888a508de 0x11411b80628097 0x4bc049801707fa) (w 0x11600381010102 0x20402282330055 0xaf2022c0070202 0x18c50982350e22)) (q (w 0x2bc03480611436 0x1141228183047e 0x10fc003802102ba 0x4bc5154045802e) (w 0x23dc006824d024a 0x10fc080803f09d6 0x24c00b801d0496 0x1a2c071400d800e))) (q (q (w 0xbc0888c0d046a 0x36c21f81010056 0x24c00b801d0006 0x4cc075401d800e) (w 0xc006801d0116 0x5c764843f008a 0x8f4057402b800e 0xac7fa402f8486)) (q (w 0x14429b88768057 0x18c02b800b0092 0x3fd4425889b0202 0x4c01580371132) (w 0x5c7648093007e 0x11c0054007800e 0x3c400e40138092 0xac00b843f001a)))) (q (q (q (w 0x1e7fa8ec9000e 0x226400a80ad1095 0x1c595886b1042 0x3644a801919c6) (w 0x2741b840178162 0x1fbc0dc89430482 0x21dc44d845d0896 0xc00b88211132)) (q (w 0x1c595886b00fe 0x1eca00bc00d19c6 0xb2432680790c2a 0x208442588991136) (w 0x2c7c19180d90096 0x1c595806f00ba 0x21f200ec89519c6 0x208442589a51d96))) (q (q (w 0x20544d288448057 0x20a44d2887e806f 0x20240158037066e 0xc8c09c885e8057) (w 0x18409b805d1012 0x25740328808806f 0xdc44d864d125a 0x21dc42582c908ba)) (q (w 0x7441088990e3a 0x1c595886b002e 0x2bb200bc00d19c6 0x7603f805d0072) (w 0x1ec1b882311071 0x1e2a00ec185003a 0x327201bc18501de 0x4b423780b50152)))))) (q (q (q (q (q (w 0x212c31980070aa6 0x1c595806f163e 0x7400f818519c6 0x5c040800719c6) (w 0x7f42f8400d801a 0x23404785cd076e 0x3408d81e3072a 0x3c4c049800719c6)) (q (w 0xb2479b886a801b 0x73c44c80331d96 0x5e7898d7b1b9a 0x212c00b80c50c65) (w 0xc8c6bd88210136 0x34034806d026a 0x724410400d800e 0x20c06d401790ee))) (q (q (w 0xdc00f401d801a 0x90408c896c803f 0x226c78788768067 0x208201bc4d10e3a) (w 0x1d43b687290556 0x2b1400784e906fe 0xa341b880371106 0x974005827f0116)) (q (w 0x2094006808500de 0x22640198dcd039e 0x9046718b2b10d6 0x3e00e80070006) (w 0x904007802512d9 0x3a62007cf13001a 0x3c0c283710476 0x341208033010a)))) (q (q (q (w 0x2174425400f803a 0x8c19180771042 0x2072011c89900b2 0x564238885002a) (w 0xac42580a712a1 0x1c9c39086df0e82 0xdc00a80f30556 0x20846718b2b10d6)) (q (w 0x1bc6bd8dcd039e 0x2cac435802300c2 0x3412e80071132 0x36671800f003a) (w 0x5603080ed012d 0x62006c00d1e25 0x3c4c006800f003e 0x3e124800d8126))) (q (q (w 0xe446608237030d 0x765df814c8033 0x30ec070838f0fcd 0x140c0e089c5003a) (w 0x48c08e401d90d6 0x740d481270a0e 0xdec1f4859317b2 0x32c1e183d507da)) (q (w 0x61c055837f0c42 0x6401e82330462 0x1bc107807b0bee 0x3c04080b901b6) (w 0x1fc12281cd0496 0x346718ae70236 0x2b9c08d8025000e 0x340038245039a))))) (q (q (q (q (w 0x58200ccce300fe 0x204003811b072e 0x2d245fc401d99c6 0x1d0c3dc88771136) (w 0x1ca00fc84b1d96 0xbec5ec82a1148e 0x344227807d18de 0x21dc29f816c8047)) (q (w 0x1934461841f1106 0x8c42582c91136 0x20403d820f0bee 0x46c03f8245039a) (w 0xc06d806f072e 0x3c003800d19c6 0x7a011c8211132 0x8c425802b935e))) (q (q (w 0x3c00180db00de 0x220a011c8211132 0x5cc3d78785034e 0x27aa019c84b0592) (w 0x230c2228a4b00e6 0x17c44d864d1096 0xde03e8c6f1986 0x21ac01b80331041)) (q (w 0x212c01588208067 0x2b942e988990066 0x83c03d85f70046 0x9140e680db00de) (w 0x1fc00680070006 0x640078ce30102 0x22e43cf8ff08047 0x193442588210592)))) (q (q (q (w 0x226412e800f1136 0x7408d839710d6 0x338c12281cd004a 0x20c03f8007001a) (w 0x4400c80030046 0x7c4104019801a 0x26c44c8323018a 0x150c0a2401d848a)) (q (w 0x214c3fe88450122 0x1bc00e401f80de 0x91400a806900da 0x352200ec019001a) (w 0x8e122806f0232 0x1e143d584db0069 0x1d1c29f864d0f72 0x220c43b889b0e86))) (q (q (w 0x208430982c906d2 0x9c42540339096 0x20846618af7054e 0xcc44c402780fa) (w 0x9741228015004e 0x7400c800f0046 0xac44c401d801a 0x74013c84b1042)) (q (w 0x3c0118245002a 0x7a007c00d0032 0x3a00ac81501e6 0x36049800d0022) (w 0x226c43b898d1325 0x2084007cad50e02 0x7600180199012 0x2a00fc04f0019))))))) (q (q (q (q (q (q (w 0x209400540239d6a 0x340038049008e 0x134011402b99c6 0x2cac435801d00a2) (w 0x7c0068131000e 0x76789802b19c6 0x1dc44c813f1041 0x2c0f182391096)) (q (w 0x9240138051009a 0x1c00e80210006 0x7600f800d0262 0x63444180a501bd) (w 0x3ad40c280bd1012 0x3400e801f000e 0x8c05e878a8047 0x7c00680071d6a))) (q (q (w 0x740088f13003a 0x4d406d400d8126 0x46003800d1792 0x141c093817310dd) (w 0x22fc1bd83e91492 0x1d043a283d50eca 0x8cc31083690196 0xafc125806f032e)) (q (w 0x38468380d501ea 0x195c0058e1907fa 0x174c07f837f005a 0x37f45b981cd015e) (w 0x2046718ab30b96 0x7842c8803f00fe 0x1c00680110006 0x38415f89b0803b)))) (q (q (q (w 0x92c4b18e19032e 0x744d180e700ee 0x340088591007e 0x11e2006c093000e) (w 0x9415080c30cd6 0x17441bf80168023 0xdf4038880c802f 0xa84083866b016e)) (q (w 0x4606880250022 0x32c2b180bb07a9 0x203408380950186 0x34400882eb1a2a) (w 0x4603d806f004a 0x3e4048139001d 0x76435882110ee 0x36c00880db00de))) (q (q (w 0x46c01280b90102 0x2dcc03f8d6b039a 0x340188ce30462 0x4678980070466) (w 0x338c0038ae71e25 0x39743358214803f 0x23d40688043093e 0x6ac5ce8bef16f2)) (q (w 0x94003800d0006 0x5d44414023830a 0x614014884b0332 0x13c006801f0022) (w 0x29cc3ae81028023 0x35ec64380a0803f 0x1c00880e9026a 0x15460289ea804f))))) (q (q (q (q (w 0x1a442e2815f031e 0x1b4505828d0d1e 0x4d45ce8d7b018a 0xa6045823901d2) (w 0x1a3c34885c502dd 0xbac123806d1416 0xae11c81170072 0x191c25284cb12f9)) (q (w 0x532016c3230536 0x12942658821001e 0x54016806d0522 0x19ac4358571138a) (w 0x66c5188d2a801f 0xdec33581c5001e 0xa4015825b0036 0x72c005808b0472))) (q (q (w 0x35ec00f8481004e 0x3400180e9026a 0x3e0108011000e 0x1b404f8ba51539) (w 0xe444fc81cd010e 0x1dc11a8016802b 0x89c0bc8ce102aa 0x338c6bd80c5047a)) (q (w 0x89c0bc401790d6 0x1b4059801718de 0x35ec5ce81cd018a 0x1c006801519c6) (w 0x3c00480210022 0x21dc77f88088013 0x33bc32340158b16 0x1dc11d80151116)))) (q (q (q (w 0xc400289c50996 0x3400184b508f6 0x35ec0e6801d000e 0x24003800319c6) (w 0x5432340098042 0xc400289c500ee 0x1c0068003096a 0xa7434884cb003a)) (q (w 0xc8c0218039052a 0x3c004802500da 0x84008800d0006 0x2605e80059e26) (w 0x21aa007cc25003d 0x4c004800f0032 0x4c4003800319c6 0x8e2002cf13000a))) (q (q (w 0x4ea004c1e3017e 0x2402007c23d0112 0x2a6417983c909fe 0x3c0fc81ab018e) (w 0x3e0c2800d0006 0x3c4a00ac69f17dd 0x440048005001e 0x1ac000400f800e)) (q (w 0x1e2c0058b7911ea 0x61408b80230356 0x140078f13001a 0x338c00380110012) (w 0x36c6b18e868003 0x5421282ed09fe 0x45c0008013017a 0x240028185001e)))))) (q (q (q (q (w 0x24c003800d0022 0x36c0678d488003 0xa347424005800e 0x27144c840098526) (w 0x10421f886b029a 0x16c681400b892e 0x15d44e2888312fa 0x2c01d884b029a)) (q (w 0x240368131017a 0x9243dd824b0996 0xdfc0f180050942 0x1bc62580ab0e72) (w 0x24c2ed80db19c6 0x1c00680030002 0xe6405181c28003 0x2146e0822701ba))) (q (q (w 0x43c15e80ff005e 0x37f409082e7007e 0x8406d868b16e6 0x14c0648ce31222) (w 0x78407182db0212 0xe0008007001a 0xc07280c500d9 0xb6c0848053027a)) (q (w 0x1c00681e101c6 0x370478940038002 0x10944d880e1021e 0xafc2c8803f0006) (w 0x424029807705ce 0x78400680e305b6 0x4a2001c001000e 0xfc2b78b7901fa)))) (q (q (w 0x4c417382bf0b22 0x38c16d81090006 0x1c00081e1001a 0x43c0108156800b) (w 0xc02b80051946 0x3407182db0212 0x3524003800103c2 0x78409e80e305b6)) (w 0x3800d0002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u24 := (R u88 Z1182 88)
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
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3950,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1012 82),Z1965,Z2795⟩,⟨⟨(R u15 Z318 15),Z4135,(R u15 Z318 15),(R u15 Z318 15)⟩,(R Z1286 u81 81),(R Z2116 u97 97),(R (R Z3094 u59 59) u64 64)⟩,⟨Z558,Z1446,Z2269,Z3462⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1751,(R u127 Z2425 127),Z3759⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4045 u53 53) u117 117),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1108 82),Z2013,(R u88 Z2904 88)⟩,⟨⟨(R u1 Z411 1),Z4164,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1337,(R u98 Z2161 98),(R u127 Z3163 127)⟩,⟨Z608,(R Z1499 u95 95),Z2309,Z3572⟩,⟨Z793,(R u34 Z1800 34),Z2479,Z3848⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4067,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u88 (R u87 Z1213 87) 88),Z2046,(R Z2959 u123 123)⟩,⟨(R u65 Z452 65),Z1395,(R Z2217 u123 123),(R Z3225 u128 128)⟩,⟨(R u15 Z633 15),Z1530,Z2333,Z3614⟩,⟨(R Z827 u79 79),Z1850,Z2623,Z3881⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4112,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1242,Z2080,Z2997⟩,⟨Z512,Z1427,Z2247,Z3339⟩,⟨Z678,Z1606,Z2368,Z3691⟩,⟨(R u87 Z961 87),(R u34 Z1917 34),Z2681,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3956 u53 53) u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u87 Z1052 87),(R u55 Z1977 55),(R (R Z2802 u114 114) u117 117)⟩,⟨⟨(R u87 Z336 87),Z4139,(R u87 Z336 87),(R u87 Z336 87)⟩,(R u18 Z1302 18),(R u34 Z2125 34),Z3113⟩,⟨(R Z563 u79 79),(R (R Z1471 u31 31) u61 61),Z2275,Z3467⟩,⟨(R u15 Z779 15),Z1777,(R (R Z2456 u47 47) u64 64),Z3764⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4049,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u88 (R u82 Z1115 82) 88),Z2025,(R (R Z2933 u59 59) u61 61)⟩,⟨(R u1 Z423 1),(R (R Z1366 u31 31) u59 59),(R (R Z2191 u47 47) u59 59),Z3196⟩,⟨Z614,Z1503,Z2315,Z3579⟩,⟨Z814,(R u34 Z1812 34),(R Z2486 u128 128),Z3859⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4073,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u88 (R u87 Z1217 87) 88),Z2054,(R Z2964 u123 123)⟩,⟨(R Z484 u2 2),Z1401,(R Z2222 u123 123),(R u127 Z3255 127)⟩,⟨Z651,Z1535,Z2345,Z3619⟩,⟨(R u82 Z907 82),(R (R Z1875 u33 33) u53 53),(R (R Z2641 u119 119) u123 123),Z3902⟩⟩,⟨⟨⟨Z262,Z4118,Z262,Z262⟩,(R Z1260 u17 17),Z2093,Z3004⟩,⟨Z522,Z1432,Z2254,Z3417⟩,⟨Z697,(R (R (R Z1631 u24 24) u31 31) u64 64),Z2374,Z3719⟩,⟨Z970,(R u98 Z1936 98),Z2691,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3960,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1076,Z1997,(R u63 (R u55 Z2823 55) 63)⟩,⟨⟨Z384,Z4156,Z384,Z384⟩,(R u82 Z1322 82),(R u98 Z2145 98),(R (R Z3120 u123 123) u128 128)⟩,⟨Z588,Z1480,Z2285,Z3496⟩,⟨(R u15 Z783 15),Z1789,Z2462,Z3816⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4055,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u88 (R u87 Z1156 87) 88),Z2034,Z2943⟩,⟨(R u65 Z437 65),Z1375,Z2197,(R (R Z3201 u61 61) u64 64)⟩,⟨Z618,Z1508,Z2324,Z3586⟩,⟨Z818,(R u98 Z1828 98),(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3864⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4077,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u88 Z1224 88),Z2059,Z2969⟩,⟨Z491,Z1413,Z2229,Z3319⟩,⟨Z663,Z1540,Z2358,Z3635⟩,⟨Z926,(R (R Z1899 u97 97) u117 117),(R (R Z2646 u119 119) u123 123),Z3909⟩⟩,⟨⟨⟨Z288,Z4123,Z288,Z288⟩,Z1267,Z2102,(R Z3013 u114 114)⟩,⟨(R u15 Z530 15),Z1438,Z2258,Z3437⟩,⟨Z718,(R (R Z1655 u95 95) u128 128),Z2378,Z3733⟩,⟨(R u88 (R u82 Z997 82) 88),(R u98 Z1943 98),(R Z2699 u114 114),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4039,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1094 18),(R Z2008 u119 119),(R u55 Z2865 55)⟩,⟨⟨(R u88 Z399 88),(R (R Z4160 u53 53) u117 117),(R u88 Z399 88),(R u88 Z399 88)⟩,(R u82 Z1329 82),(R u98 Z2154 98),(R u127 Z3151 127)⟩,⟨Z597,(R Z1494 u95 95),(R (R Z2302 u47 47) u61 61),Z3525⟩,⟨(R u15 Z787 15),(R Z1794 u97 97),Z2468,Z3835⟩⟩,⟨⟨⟨Z187,Z4061,Z187,Z187⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2042,Z2955⟩,⟨(R u65 Z446 65),(R (R Z1390 u95 95) u123 123),Z2203,Z3221⟩,⟨(R u15 Z622 15),Z1520,Z2329,Z3593⟩,⟨Z822,(R u98 Z1838 98),(R u55 Z2600 55),Z3874⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4108,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u88 Z1228 88),Z2065,(R Z2991 u50 50)⟩,⟨Z501,Z1423,Z2233,Z3327⟩,⟨(R Z667 u79 79),Z1546,Z2363,Z3651⟩,⟨(R u87 Z950 87),(R u34 Z1906 34),(R Z2670 u50 50),Z3916⟩⟩,⟨⟨⟨(R u15 Z302 15),Z4129,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1277,(R Z2111 u97 97),Z3071⟩,⟨Z546,Z1442,Z2265,Z3454⟩,⟨Z722,(R u98 Z1736 98),(R u127 Z2414 127),Z3741⟩,⟨(R u88 (R u82 Z1007 82) 88),(R u98 Z1950 98),Z2773,Z3944⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3951,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1023,(R u55 Z1968 55),Z2799⟩,⟨⟨(R Z323 u23 23),(R (R Z4136 u53 53) u117 117),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1288,Z2117,(R (R Z3096 u59 59) u64 64)⟩,⟨(R Z559 u79 79),Z1447,Z2270,Z3463⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z1763,(R Z2430 u79 79),Z3760⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4046,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1109 82),Z2016,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4165,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1341,(R u98 Z2163 98),(R u127 Z3166 127)⟩,⟨Z610,Z1500,Z2310,Z3574⟩,⟨Z795,(R u34 Z1803 34),(R Z2482 u128 128),Z3849⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4068,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u88 (R u87 Z1214 87) 88),Z2047,(R Z2960 u123 123)⟩,⟨Z455,Z1398,(R Z2219 u123 123),(R Z3226 u128 128)⟩,⟨(R u15 Z634 15),Z1532,Z2339,Z3615⟩,⟨(R Z828 u79 79),Z1852,Z2624,Z3895⟩⟩,⟨⟨⟨Z244,Z4113,Z244,Z244⟩,Z1248,Z2083,Z2998⟩,⟨(R u15 Z513 15),Z1428,Z2250,Z3352⟩,⟨Z693,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2369,Z3706⟩,⟨(R u87 Z962 87),(R u34 Z1918 34),Z2682,Z3925⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3957,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,Z1057,(R Z1980 u47 47),(R (R Z2804 u114 114) u117 117)⟩,⟨⟨(R u87 Z342 87),Z4140,(R u87 Z342 87),(R u87 Z342 87)⟩,(R u18 Z1303 18),(R u34 Z2131 34),Z3117⟩,⟨(R Z564 u79 79),(R (R Z1473 u31 31) u61 61),Z2276,Z3488⟩,⟨(R u15 Z780 15),Z1778,(R (R Z2458 u47 47) u64 64),Z3765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4050,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1119 82),Z2026,(R (R Z2934 u59 59) u61 61)⟩,⟨(R u1 Z424 1),(R (R Z1367 u31 31) u59 59),(R (R Z2193 u47 47) u59 59),(R (R Z3198 u61 61) u64 64)⟩,⟨Z615,Z1504,Z2319,Z3581⟩,⟨Z815,(R u34 Z1815 34),(R Z2487 u128 128),Z3860⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4074 u53 53) u117 117),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u88 (R u87 Z1218 87) 88),Z2055,Z2965⟩,⟨Z486,Z1403,Z2223,(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128)⟩,⟨Z652,Z1536,Z2354,Z3620⟩,⟨(R u82 Z910 82),Z1880,(R (R Z2642 u119 119) u123 123),Z3903⟩⟩,⟨⟨⟨Z275,(R (R Z4119 u53 53) u117 117),Z275,Z275⟩,Z1262,Z2094,Z3007⟩,⟨(R u15 Z524 15),Z1433,Z2255,Z3420⟩,⟨Z701,(R u88 Z1643 88),Z2375,Z3722⟩,⟨(R u18 Z972 18),(R u98 Z1937 98),Z2693,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4034,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1081 18),Z2002,Z2859⟩,⟨⟨(R u88 Z387 88),Z4157,(R u88 Z387 88),(R u88 Z387 88)⟩,(R u82 Z1323 82),(R u98 Z2148 98),(R Z3121 u123 123)⟩,⟨Z590,Z1482,(R (R Z2297 u47 47) u61 61),Z3500⟩,⟨(R u15 Z784 15),Z1790,Z2463,Z3817⟩⟩,⟨⟨⟨Z176,Z4056,Z176,Z176⟩,(R u88 (R u87 Z1158 87) 88),Z2039,Z2944⟩,⟨(R u65 Z440 65),Z1381,Z2198,Z3209⟩,⟨(R u15 Z619 15),Z1509,Z2325,Z3587⟩,⟨Z819,(R u98 Z1829 98),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3866⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4078,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u88 Z1225 88),Z2060,Z2971⟩,⟨Z492,Z1414,Z2230,Z3321⟩,⟨Z664,Z1541,Z2359,Z3637⟩,⟨Z937,(R (R Z1901 u97 97) u117 117),Z2647,Z3912⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4124,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1268,Z2103,(R Z3015 u114 114)⟩,⟨(R u15 Z531 15),Z1439,Z2259,Z3439⟩,⟨Z719,(R u34 Z1719 34),Z2379,Z3735⟩,⟨(R u82 Z998 82),(R u98 Z1944 98),Z2753,Z3937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4040,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z1095 18),(R Z2009 u119 119),Z2897⟩,⟨⟨Z401,(R (R Z4161 u53 53) u117 117),Z401,Z401⟩,(R u82 Z1331 82),(R u98 Z2157 98),(R u127 Z3153 127)⟩,⟨Z598,(R Z1495 u95 95),Z2303,Z3553⟩,⟨Z789,(R Z1795 u97 97),Z2470,Z3837⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4062,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u88 (R u87 Z1210 87) 88),Z2043,Z2956⟩,⟨(R u65 Z447 65),(R (R Z1392 u95 95) u123 123),Z2205,Z3222⟩,⟨Z628,Z1527,Z2330,Z3595⟩,⟨Z823,(R u98 Z1839 98),(R u55 Z2601 55),Z3875⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z4109 u53 53) u117 117),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u88 Z1234 88),Z2067,Z2992⟩,⟨Z504,Z1424,Z2235,Z3328⟩,⟨(R Z668 u79 79),Z1547,Z2364,Z3661⟩,⟨Z951,(R u34 Z1910 34),Z2678,Z3917⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4130,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1280,(R Z2112 u97 97),Z3087⟩,⟨Z547,Z1443,Z2266,Z3456⟩,⟨Z723,(R u98 Z1739 98),(R u127 Z2416 127),Z3745⟩,⟨(R u88 (R u82 Z1008 82) 88),Z1958,(R (R Z2776 u50 50) u53 53),Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3952,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z1046 u17 17) u23 23) u53 53),(R u55 Z1970 55),(R (R Z2800 u114 114) u117 117)⟩,⟨⟨Z330,Z4137,Z330,Z330⟩,(R u18 Z1297 18),(R u34 Z2119 34),Z3111⟩,⟨(R Z560 u79 79),(R (R Z1469 u31 31) u61 61),Z2271,Z3464⟩,⟨Z777,Z1764,Z2435,Z3762⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4047,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u88 (R u82 Z1113 82) 88),Z2019,Z2912⟩,⟨⟨(R u1 Z417 1),Z4166,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1363 u31 31) u59 59),Z2166,(R Z3175 u117 117)⟩,⟨Z612,Z1501,Z2311,Z3575⟩,⟨Z796,(R u34 Z1810 34),(R Z2484 u128 128),Z3854⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4069,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u88 (R u87 Z1215 87) 88),Z2051,(R Z2961 u123 123)⟩,⟨Z459,Z1399,(R Z2220 u123 123),(R Z3227 u128 128)⟩,⟨Z643,Z1533,Z2341,Z3616⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1854,Z2630,Z3896⟩⟩,⟨⟨⟨Z249,Z4114,Z249,Z249⟩,Z1251,(R Z2089 u33 33),Z3001⟩,⟨(R u15 Z518 15),Z1429,Z2252,Z3385⟩,⟨Z694,(R (R Z1629 u31 31) u64 64),Z2370,Z3716⟩,⟨Z963,(R u34 Z1924 34),Z2683,Z3928⟩⟩⟩,⟨⟨⟨⟨Z88,Z3958,Z88,Z88⟩,(R u87 Z1063 87),Z1985,(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u87 Z345 87),(R (R Z4153 u53 53) u117 117),(R u87 Z345 87),(R u87 Z345 87)⟩,(R u82 Z1316 82),(R u34 Z2135 34),(R (R Z3118 u123 123) u128 128)⟩,⟨Z565,Z1478,Z2281,Z3489⟩,⟨(R u15 Z781 15),Z1779,(R (R Z2459 u47 47) u64 64),Z3799⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4053,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1120 82),Z2029,(R (R Z2935 u59 59) u61 61)⟩,⟨(R u1 Z426 1),Z1369,(R (R Z2195 u47 47) u59 59),(R (R Z3199 u61 61) u64 64)⟩,⟨Z616,Z1506,Z2322,Z3582⟩,⟨Z816,(R u98 Z1826 98),Z2488,Z3861⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4075,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u88 Z1222 88),Z2057,Z2966⟩,⟨Z488,Z1404,Z2224,Z3317⟩,⟨Z653,Z1538,Z2356,Z3632⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1882,(R Z2643 u119 119),Z3906⟩⟩,⟨⟨⟨Z277,Z4120,Z277,Z277⟩,Z1264,Z2096,Z3010⟩,⟨(R u15 Z525 15),Z1436,Z2256,Z3432⟩,⟨Z713,(R u88 Z1646 88),Z2376,Z3724⟩,⟨(R u18 Z974 18),(R u98 Z1938 98),(R Z2696 u114 114),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4035,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1082 18),(R Z2005 u119 119),(R u55 Z2860 55)⟩,⟨⟨(R u88 Z395 88),(R (R Z4158 u53 53) u117 117),(R u88 Z395 88),(R u88 Z395 88)⟩,(R u82 Z1325 82),(R u98 Z2151 98),(R (R Z3122 u123 123) u128 128)⟩,⟨Z591,Z1491,(R (R Z2299 u47 47) u61 61),Z3505⟩,⟨(R u15 Z785 15),Z1791,Z2465,Z3830⟩⟩,⟨⟨⟨Z184,Z4059,Z184,Z184⟩,(R u88 (R u87 Z1161 87) 88),Z2040,Z2945⟩,⟨(R u65 Z441 65),(R Z1388 u95 95),Z2200,Z3211⟩,⟨(R u15 Z620 15),Z1510,Z2326,Z3589⟩,⟨Z820,(R u98 Z1836 98),Z2594,Z3868⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4104,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u88 Z1226 88),Z2063,(R Z2989 u50 50)⟩,⟨Z497,Z1420,Z2231,Z3324⟩,⟨(R Z665 u79 79),Z1542,Z2361,Z3639⟩,⟨(R (R Z940 u17 17) u23 23),(R (R Z1903 u97 97) u117 117),Z2655,(R (R Z3913 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4127,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1273,Z2106,(R Z3016 u114 114)⟩,⟨Z541,Z1440,Z2261,Z3445⟩,⟨Z720,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2380,Z3737⟩,⟨(R u82 Z999 82),(R u98 Z1948 98),Z2767,Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4041,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u88 (R u82 Z1103 82) 88),(R Z2010 u119 119),(R u88 Z2898 88)⟩,⟨⟨Z406,Z4162,Z406,Z406⟩,(R u82 Z1332 82),(R u98 Z2158 98),(R u127 Z3154 127)⟩,⟨Z604,(R Z1496 u95 95),Z2306,Z3560⟩,⟨Z791,(R Z1796 u97 97),Z2472,Z3840⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4063,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u88 (R u87 Z1211 87) 88),Z2044,Z2957⟩,⟨(R u65 Z449 65),(R (R Z1393 u95 95) u123 123),Z2211,Z3223⟩,⟨(R u15 Z630 15),Z1528,Z2331,Z3596⟩,⟨(R Z824 u79 79),(R u98 Z1840 98),(R u55 Z2606 55),Z3878⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4110,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1235,Z2076,Z2994⟩,⟨(R Z509 u66 66),Z1425,Z2240,Z3333⟩,⟨(R Z670 u79 79),Z1548,Z2365,Z3670⟩,⟨Z952,(R u34 Z1911 34),Z2679,Z3918⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4131,(R u15 Z309 15),(R u15 Z309 15)⟩,(R Z1282 u81 81),(R Z2114 u97 97),(R (R Z3092 u59 59) u64 64)⟩,⟨Z548,Z1444,Z2267,Z3458⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u127 Z2420 127),Z3756⟩,⟨(R u88 (R u82 Z1009 82) 88),(R u55 Z1961 55),Z2793,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3955,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u87 Z1051 87),(R u55 Z1974 55),(R (R Z2801 u114 114) u117 117)⟩,⟨⟨Z333,Z4138,Z333,Z333⟩,(R u18 Z1299 18),(R u34 Z2122 34),Z3112⟩,⟨(R Z561 u79 79),(R (R Z1470 u31 31) u61 61),Z2273,Z3465⟩,⟨(R u15 Z778 15),(R Z1769 u33 33),Z2446,Z3763⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u88 (R u82 Z1114 82) 88),Z2020,Z2922⟩,⟨⟨(R u1 Z421 1),Z4167,(R u1 Z421 1),(R u1 Z421 1)⟩,(R (R Z1364 u31 31) u59 59),Z2170,Z3177⟩,⟨Z613,Z1502,Z2312,Z3578⟩,⟨Z797,(R u34 Z1811 34),(R Z2485 u128 128),Z3858⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4070,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u88 (R u87 Z1216 87) 88),Z2052,(R Z2962 u123 123)⟩,⟨(R Z483 u2 2),Z1400,(R Z2221 u123 123),(R Z3229 u128 128)⟩,⟨Z650,Z1534,Z2343,Z3618⟩,⟨(R u82 Z906 82),Z1867,Z2636,Z3901⟩⟩,⟨⟨⟨Z261,Z4115,Z261,Z261⟩,(R Z1259 u17 17),Z2091,Z3003⟩,⟨(R u15 Z519 15),Z1430,Z2253,Z3412⟩,⟨Z695,(R (R (R Z1630 u24 24) u31 31) u64 64),Z2371,Z3718⟩,⟨(R Z967 u81 81),(R u98 Z1932 98),Z2690,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3959,(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1074 u81 81) u117 117),Z1991,(R u63 (R u55 Z2814 55) 63)⟩,⟨⟨(R Z348 u79 79),Z4154,(R Z348 u79 79),(R Z348 u79 79)⟩,(R u82 Z1319 82),(R u34 Z2137 34),(R (R Z3119 u123 123) u128 128)⟩,⟨Z569,Z1479,Z2283,Z3495⟩,⟨(R u15 Z782 15),Z1780,(R (R Z2460 u47 47) u64 64),Z3810⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4054,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1121 82),Z2031,(R (R Z2938 u59 59) u61 61)⟩,⟨(R u65 Z434 65),Z1370,(R (R Z2196 u47 47) u59 59),(R (R Z3200 u61 61) u64 64)⟩,⟨Z617,Z1507,Z2323,Z3585⟩,⟨Z817,(R u98 Z1827 98),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3863⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4076,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u88 Z1223 88),Z2058,Z2968⟩,⟨Z489,Z1412,Z2228,Z3318⟩,⟨Z654,Z1539,Z2357,Z3633⟩,⟨Z917,Z1893,(R (R Z2645 u119 119) u123 123),Z3908⟩⟩,⟨⟨⟨Z287,Z4122,Z287,Z287⟩,Z1265,Z2097,(R Z3012 u114 114)⟩,⟨(R u15 Z529 15),Z1437,Z2257,Z3434⟩,⟨Z716,(R u88 Z1649 88),Z2377,Z3726⟩,⟨(R u18 Z985 18),(R u98 Z1942 98),(R Z2697 u114 114),(R (R Z3935 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4038,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1083 18),(R Z2007 u119 119),(R u55 Z2862 55)⟩,⟨⟨(R u88 Z398 88),(R (R Z4159 u53 53) u117 117),(R u88 Z398 88),(R u88 Z398 88)⟩,(R u82 Z1328 82),(R u98 Z2152 98),(R Z3123 u128 128)⟩,⟨Z595,Z1493,(R (R Z2300 u47 47) u61 61),Z3517⟩,⟨(R u15 Z786 15),Z1792,Z2466,Z3833⟩⟩,⟨⟨⟨Z185,(R (R Z4060 u53 53) u117 117),Z185,Z185⟩,(R u87 Z1167 87),Z2041,Z2947⟩,⟨(R u65 Z443 65),(R (R Z1389 u95 95) u123 123),Z2201,Z3212⟩,⟨(R u15 Z621 15),Z1516,Z2328,Z3591⟩,⟨Z821,(R u98 Z1837 98),(R u55 Z2595 55),Z3873⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4105,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u88 Z1227 88),Z2064,(R Z2990 u50 50)⟩,⟨Z498,Z1421,Z2232,Z3325⟩,⟨(R Z666 u79 79),Z1545,Z2362,Z3641⟩,⟨(R u87 Z948 87),Z1905,Z2656,Z3914⟩⟩,⟨⟨⟨Z300,(R (R Z4128 u53 53) u117 117),Z300,Z300⟩,Z1274,Z2109,(R Z3017 u114 114)⟩,⟨Z542,Z1441,Z2262,Z3452⟩,⟨Z721,(R u98 Z1735 98),(R u127 Z2411 127),Z3739⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),Z2768,Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4044,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1107 82),Z2011,(R u88 Z2901 88)⟩,⟨⟨(R u1 Z408 1),Z4163,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1334 82),(R u98 Z2160 98),(R u127 Z3162 127)⟩,⟨Z607,(R Z1497 u95 95),Z2307,Z3561⟩,⟨Z792,Z1799,Z2476,Z3841⟩⟩,⟨⟨⟨Z194,Z4064,Z194,Z194⟩,(R u88 (R u87 Z1212 87) 88),Z2045,Z2958⟩,⟨(R u65 Z450 65),Z1394,Z2214,(R Z3224 u128 128)⟩,⟨(R u15 Z632 15),Z1529,Z2332,Z3613⟩,⟨(R Z825 u79 79),(R u98 Z1841 98),(R u55 Z2607 55),Z3879⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4111,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1239,Z2077,Z2995⟩,⟨(R Z510 u66 66),Z1426,Z2242,Z3337⟩,⟨Z671,Z1551,Z2367,Z3684⟩,⟨(R u87 Z960 87),(R u34 Z1916 34),Z2680,Z3923⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4132,(R u15 Z315 15),(R u15 Z315 15)⟩,(R Z1285 u81 81),(R Z2115 u97 97),(R (R Z3093 u59 59) u64 64)⟩,⟨Z554,Z1445,Z2268,Z3460⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),Z1746,(R u127 Z2422 127),Z3758⟩,⟨(R u82 Z1011 82),(R u55 Z1964 55),Z2794,Z3949⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
