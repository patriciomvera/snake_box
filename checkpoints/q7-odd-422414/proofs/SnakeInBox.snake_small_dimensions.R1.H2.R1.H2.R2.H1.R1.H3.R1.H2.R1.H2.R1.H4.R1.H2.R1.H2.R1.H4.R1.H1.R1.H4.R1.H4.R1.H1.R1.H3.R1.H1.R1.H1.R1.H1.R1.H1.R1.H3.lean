import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s1314897 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15369355310) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005338443943) (lf 114912858316945) (lf 134706483716307)) (node (node (lf 25840603750407) (lf 128657491050586) (lf 25840603750407) (lf 25840603750407)) (lf 1071953480082866342) (lf 1008925627771322520) (lf 3547567)) (node (lf 1253401) (lf 103366643826842) (lf 1585320401054597152) (lf 3342691)) (node (lf 1288047087694561294) (lf 15638012103) (lf 1630362445917274154) (lf 86871887822876))) (node (node (node (lf 11208302727) (lf 131953878499386) (lf 11208302727) (lf 11208302727)) (lf 15637815465) (lf 50033618231379) (lf 139104664576181)) (node (node (lf 7600842271574581174410) (lf 15705350250) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 11879702673) (lf 999920078253867210) (lf 3309861)) (node (lf 50029859676187) (lf 12684992669) (lf 63229100089443) (lf 3252619)) (node (lf 53328528793629) (lf 129206375243915) (lf 68727060930667) (lf 10603487262))) (node (node (node (lf 1006739467) (lf 16107044931) (lf 1006739467) (lf 1006739467)) (lf 8633913991695816810658) (lf 14564368595) (lf 8121131097)) (node (node (lf 3422740499) (lf 133057014022256) (lf 3422740499) (lf 3422740499)) (lf 16308986035) (lf 123709890978005) (lf 3522875)) (node (lf 120409073885339) (lf 1630403) (lf 7047274535) (lf 13087408144)) (node (lf 15100813471) (lf 14832738507) (lf 9298240007367613317292) (lf 138549069316126))) (node (node (node (lf 24740957921293) (lf 136353267253326) (lf 24740957921293) (lf 24740957921293)) (lf 15906218125) (lf 12617969311018801217558) (lf 139104664395965)) (node (lf 29139004497941) (lf 1458342) (lf 9298154428528259072156) (lf 3359063)) (node (lf 85837127663781805736280076) (lf 1630279) (lf 132506789404873) (lf 95667712540696)) (node (lf 1859747) (lf 8191291231262545068174) (lf 1657386792527724592) (lf 15704809578)))) (node (node (node (node (lf 1597575) (lf 133052584837166) (lf 1597575) (lf 1597575)) (lf 11745419399) (lf 132506252353741) (lf 134156727894226)) (node (node (lf 96216999387275) (lf 138553095848026) (lf 96216999387275) (lf 96216999387275)) (lf 1450033) (lf 50033349713947) (lf 3490065)) (node (lf 119307280507029) (lf 68723570860061) (lf 123710025179297) (lf 3457387)) (node (lf 88521357582479) (lf 14564270217) (lf 131407546245291) (lf 13087506460))) (node (node (node (lf 11208417415) (lf 13825065027) (lf 11208417415) (lf 11208417415)) (lf 58827831894059) (lf 133605361361107) (lf 9298276040563618513076)) (node (node (lf 26940249612303) (lf 16643981413) (lf 26940249612303) (lf 26940249612303)) (lf 16174686381) (lf 990912328639266970) (lf 3309867)) (node (lf 32437673615379) (lf 139100905906333) (lf 8929260084949279064226) (lf 3391869)) (node (lf 18143888220177) (lf 129207314768011) (lf 132507057873101) (lf 13087522846))) (node (node (node (lf 9597722763) (lf 16643981379) (lf 9597722763) (lf 9597722763)) (lf 3020251149) (lf 14832836821) (lf 16712106216)) (node (node (lf 10134659219) (lf 138554706460786) (lf 10134659219) (lf 10134659219)) (lf 1482805) (lf 139103053766861) (lf 3195205)) (node (lf 120409073901723) (lf 696393) (lf 131407277777063) (lf 123154966773776)) (node (lf 15100813469) (lf 15906513101) (lf 16175194287) (lf 1597603))) (node (node (node (lf 95118293049483) (lf 827478) (lf 95118293049483) (lf 95118293049483)) (lf 1360113478899417126) (lf 66526963769431) (lf 139104597278908)) (node (lf 1237015) (lf 1531963) (lf 15101321375) (lf 3490139)) (node (lf 121506840682645) (lf 98531217785703672605851654) (lf 136905372803273) (lf 113259898847256)) (node (lf 1482915) (lf 8781650092016033906830) (lf 132507057856689) (lf 16241680498)))) (node (node (node (node (lf 1335443) (lf 113262180548666) (lf 1335443) (lf 1335443)) (lf 1384489) (lf 123709085524113) (lf 133605831098546)) (node (node (lf 96217938911371) (lf 128657893703776) (lf 96217938911371) (lf 96217938911371)) (lf 62125695688745) (lf 1558295504352788506) (lf 3522845)) (node (lf 119307817394313) (lf 16980091067) (lf 123709890896033) (lf 3375473)) (node (lf 720663361889681550) (lf 58829174317131) (lf 129207851638955) (lf 123155772080156))) (node (node (node (lf 92918464454791) (lf 14630469699) (lf 92918464454791) (lf 92918464454791)) (lf 129204361732267) (lf 981901281160872082) (lf 991347)) (node (node (lf 97317584773263) (lf 131956831289446) (lf 97317584773263) (lf 97317584773263)) (lf 8855234388183685070992) (lf 53332555816989) (lf 3506479)) (node (lf 50031738740763) (lf 1540272) (lf 893029) (lf 3539325)) (node (lf 88521357631641) (lf 1679437) (lf 130307900154029) (lf 123155906297886))) (node (node (node (lf 11476787339) (lf 119860592590926) (lf 11476787339) (lf 11476787339)) (lf 11879686315) (lf 14832803989) (lf 2072701)) (node (lf 12013723795) (lf 12685058227) (lf 139103322218701) (lf 3211591)) (node (lf 8043492070650799079562) (lf 1745091) (lf 1071984270166999206) (lf 131951059927056)) (node (lf 8264866511433774596240) (lf 15906480269) (lf 16040911055) (lf 1335382))) (node (node (node (lf 1171471) (lf 16107044950) (lf 1171471) (lf 1171471)) (lf 1360112928808026126) (lf 53332287234073) (lf 3162371)) (node (lf 87421443301523) (lf 1414163272303001626) (lf 1008928926708908190) (lf 3408225)) (node (lf 8117414157133615939724) (lf 127007486173319) (lf 9150666052579048063176) (lf 10201374744)) (node (lf 1482925) (lf 62128917192783) (lf 1085498367919390896) (lf 102266258800686)))) (node (node (node (node (lf 1543626759) (lf 12483076154) (lf 1543626759) (lf 1543626759)) (lf 11879653543) (lf 8855446076609906966672) (lf 139104933028083)) (node (node (lf 113811198697607) (lf 138553498501216) (lf 113811198697607) (lf 113811198697607)) (lf 11879702701) (lf 121510733439131) (lf 3490079)) (node (lf 972865490711134344) (lf 139100906021037) (lf 1013431976714698912) (lf 3506545)) (node (lf 999886538786652302) (lf 120410416455883) (lf 1071986469458493610) (lf 131951865233436))) (node (node (node (lf 756688309946753158) (lf 15435874371) (lf 756688309946753158) (lf 756688309946753158)) (lf 102816082649227) (lf 7852433491) (lf 942167)) (node (node (lf 7674638256168252850316) (lf 131957099724906) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12550840499) (lf 68725987057749) (lf 3359035)) (node (lf 102814874558611) (lf 581699) (lf 1941733) (lf 86871082516496)) (node (lf 88521357598865) (lf 7315529805) (lf 139104127393965) (lf 128653464518686))) (node (node (node (lf 13624500363) (lf 126457662455886) (lf 13624500363) (lf 13624500363)) (lf 11879686285) (lf 5973401623) (lf 1711436585662906428)) (node (lf 14161436819) (lf 16443220149) (lf 9298167940976811344076) (lf 3457359)) (node (lf 1286173) (lf 1745101) (lf 1908841) (lf 85772107743256)) (node (lf 811043) (lf 1504246261309063182) (lf 1974385) (lf 1876131))) (node (node (node (lf 43432789811215) (lf 123159932829786) (lf 43432789811215) (lf 43432789811215)) (lf 97318524477583) (lf 136904298930377) (lf 3350935)) (node (lf 10268893319) (lf 103916399648923) (lf 1585320401323098192) (lf 3539297)) (node (lf 18144022454287) (lf 5973286983) (lf 1925227) (lf 131951596797976)) (node (lf 1368103) (lf 62128917192777) (lf 7852679267) (lf 11677646894))))) (node (node (node (node (node (lf 1138823) (lf 126455514972206) (lf 1138823) (lf 1138823)) (lf 11342766215) (lf 132505178595529) (lf 134706483716275)) (node (node (lf 43432789794823) (lf 131956025983066) (lf 43432789794823) (lf 43432789794823)) (lf 1071953480082866318) (lf 1117015867454554264) (lf 3383707)) (node (lf 48929945346069) (lf 103366643761306) (lf 12986944727638820388896) (lf 3342697)) (node (lf 1288046537603203086) (lf 14564335817) (lf 1630361895557480490) (lf 10940022812))) (node (node (node (lf 10134610055) (lf 133053390143546) (lf 10134610055) (lf 10134610055)) (lf 15637749897) (lf 63228026216531) (lf 134706483601589)) (node (node (lf 7600842271574581174406) (lf 16107044965) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 16174686383) (lf 8191345281055680184474) (lf 3326245)) (node (lf 32437539397651) (lf 16980091053) (lf 106994141352965631956762658) (lf 3187075)) (node (lf 18144022437905) (lf 129207314800843) (lf 68726792478765) (lf 10940039198))) (node (node (node (lf 2885787659) (lf 16107724912) (lf 2885787659) (lf 2885787659)) (lf 8633859947400709554314) (lf 14832804051) (lf 8121032793)) (node (node (lf 3422773267) (lf 136355548954736) (lf 3422773267) (lf 3422773267)) (lf 16308920467) (lf 123709890977997) (lf 3350935)) (node (lf 102815008776339) (lf 1663171) (lf 6912794663) (lf 113259361976336)) (node (lf 10805813401) (lf 15906480331) (lf 16175194347) (lf 11677319203))) (node (node (node (lf 9887797121270329483274) (lf 138552290541646) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 8707709976289488486540) (lf 1777753) (lf 139104127525053)) (node (lf 99516339626131) (lf 1458326) (lf 9298167940976408625308) (lf 3359067)) (node (lf 103914654638235) (lf 47834058006599) (lf 132506789404841) (lf 102264782405656)) (node (lf 10773348927599370633250) (lf 8781587041621250719886) (lf 1657386792259289136) (lf 16107044899)))) (node (node (node (node (lf 1204363) (lf 136351119769646) (lf 1204363) (lf 1204363)) (lf 15503581351) (lf 123709085556881) (lf 134156727894194)) (node (node (lf 113809185431691) (lf 15033213024) (lf 113809185431691) (lf 113809185431691)) (lf 26941189365777) (lf 1558296054712647754) (lf 3522833)) (node (lf 88520954929289) (lf 12685107381) (lf 123710025113761) (lf 3506539)) (node (lf 122606352326807) (lf 15638012041) (lf 130307900334283) (lf 113260167282716))) (node (node (node (lf 13355901063) (lf 13826023502) (lf 13355901063) (lf 13355901063)) (lf 90067113590792198824411146) (lf 133604958691475) (lf 9150688575524852891828)) (node (node (lf 82209907429036952849072140) (lf 16644874360) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 11879653521) (lf 999919527894007962) (lf 3359023)) (node (lf 50029859659795) (lf 9298010295745849426076) (lf 8929278099347788546210) (lf 3416479)) (node (lf 53328528777241) (lf 8043708269824413548682) (lf 132507057873069) (lf 113260301500446))) (node (node (node (lf 10403029131) (lf 16644595832) (lf 10403029131) (lf 10403029131)) (lf 7315234859) (lf 16443449557) (lf 16712106200)) (node (node (lf 10403094675) (lf 138555109113976) (lf 10403094675) (lf 10403094675)) (lf 4094074931) (lf 139103053766813) (lf 3227973)) (node (lf 120409073868947) (lf 11953940565911115726914) (lf 128108608413863) (lf 15369109520)) (node (lf 10805780625) (lf 14027432077) (lf 16040943847) (lf 13825064995))) (node (node (node (lf 112711552966797) (lf 1876054) (lf 112711552966797) (lf 112711552966797)) (lf 11142049619144025096206) (lf 53332287348761) (lf 139104060407996)) (node (lf 17044108140563) (lf 33539064487979) (lf 14967070927) (lf 3539291)) (node (lf 121508719763613) (lf 127007486189767) (lf 136905372803241) (lf 10201251864)) (node (lf 1417385) (lf 1712209) (lf 132506789224625) (lf 16643981347)))) (node (node (node (node (lf 1597587) (lf 12482953274) (lf 1597587) (lf 1597587)) (lf 3288670247) (lf 132505178546321) (lf 2007157)) (node (node (lf 113810124955787) (lf 131956428636256) (lf 113810124955787) (lf 113810124955787)) (lf 62125695688721) (lf 122610379350227) (lf 3359007)) (node (lf 720660063086346376) (lf 103916399665309) (lf 123709622460577) (lf 3408241)) (node (lf 999887088878043286) (lf 58829979639883) (lf 1071986469458690250) (lf 15369207836))) (node (node (node (lf 92919001325703) (lf 14631329882) (lf 92919001325703) (lf 92919001325703)) (lf 102815948431499) (lf 1089987672217763986) (lf 991335)) (node (node (lf 114910844690577) (lf 133056342933606) (lf 114910844690577) (lf 114910844690577)) (lf 1466419) (lf 51133398294557) (lf 3522863)) (node (lf 87421711769747) (lf 1540256) (lf 958565) (lf 3383707)) (node (lf 88521357631633) (lf 5436448843) (lf 139104396091597) (lf 10604027934))) (node (node (node (lf 13624270987) (lf 123159127523406) (lf 13624270987) (lf 13624270987)) (lf 12684992683) (lf 16443416725) (lf 68726792364093)) (node (lf 14161207443) (lf 12148170901) (lf 123709890863261) (lf 3244363)) (node (lf 8043618172539944263826) (lf 1679561) (lf 1044962122311188646) (lf 133050571571216)) (node (lf 319523) (lf 8707854109071898132620) (lf 16040911023) (lf 14630469667))) (node (node (node (lf 25839664226315) (lf 16241279062) (lf 25839664226315) (lf 25839664226315)) (lf 97318524510375) (lf 66526963769369) (lf 3227907)) (node (lf 10268893331) (lf 1414163272302936090) (lf 1843297) (lf 3473761)) (node (lf 8117414155484147122316) (lf 927851487757353094) (lf 8855486620552901755048) (lf 15369175064)) (node (lf 1876141) (lf 53331750412305) (lf 1085498367650955440) (lf 11677491246)))) (node (node (node (node (lf 4764852231) (lf 15369453626) (lf 4764852231) (lf 4764852231)) (lf 11342766217) (lf 8855446076609906933904) (lf 136905641320661)) (node (node (lf 113811198828687) (lf 15435874405) (lf 113811198828687) (lf 113811198828687)) (lf 132503030849709) (lf 121510733373595) (lf 3522847)) (node (lf 972865490711117960) (lf 139100906021021) (lf 1013431976446263456) (lf 3539313)) (node (lf 1318945) (lf 129206509478091) (lf 1062978719843958954) (lf 133051376877596))) (node (node (node (lf 900812294115631238) (lf 15436636262) (lf 900812294115631238) (lf 900812294115631238)) (lf 129204361715851) (lf 5704933397) (lf 843863)) (node (node (lf 1204243) (lf 133056611369066) (lf 1204243) (lf 1204243)) (lf 12148170899) (lf 68725987057741) (lf 3391803)) (node (lf 120407060603027) (lf 614467) (lf 2007269) (lf 10939924496)) (node (lf 10805829785) (lf 5436448781) (lf 9298240007368016167084) (lf 131951999451166))) (node (node (node (lf 7453250302387237781643) (lf 128656685744206) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906250925) (lf 5839151175) (lf 1711436585126035516)) (node (lf 7748434236364146507923) (lf 1098981675319574676) (lf 8265136760400524181660) (lf 3490127)) (node (lf 33537051025421) (lf 1876173) (lf 66528037642343) (lf 86871619387416)) (node (lf 1368227) (lf 1504246261309030414) (lf 1657386792527921232) (lf 15435874339))) (node (node (node (lf 43433863553039) (lf 14630559834) (lf 43433863553039) (lf 43433863553039)) (lf 131403519221927) (lf 136904298930329) (lf 3416479)) (node (lf 10671546515) (lf 102816351084699) (lf 12986944727638820388896) (lf 3162467)) (node (lf 10551681742394114621454) (lf 5973352521) (lf 59930564976683) (lf 133051108442136)) (node (lf 10847144904496058220550) (lf 62128917192721) (lf 7852679219) (lf 119858445107246))))) (node (node (node (node (node (lf 1204359) (lf 128654538260526) (lf 1204359) (lf 1204359)) (lf 15503532199) (lf 132506252353743) (lf 134706483585203)) (node (node (lf 43433863667727) (lf 133055537627226) (lf 43433863667727) (lf 43433863667727)) (lf 1071953480082833550) (lf 1117015867454455960) (lf 3244301)) (node (lf 48929945346057) (lf 102816283967642) (lf 123710025212065) (lf 3359083)) (node (lf 88521357615255) (lf 15638077641) (lf 131407546245347) (lf 95667980976156))) (node (node (node (lf 11208351879) (lf 136351925076026) (lf 11208351879) (lf 11208351879)) (lf 1044931881915957384) (lf 50033618214931) (lf 139104933028053)) (node (node (lf 1187857) (lf 16108003440) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 999920078253867162) (lf 3309863)) (node (lf 50029725442067) (lf 16980091037) (lf 133606435250403) (lf 3219847)) (node (lf 53328528793625) (lf 120410416439435) (lf 110016824881924623227781164) (lf 95668115193886))) (node (node (node (lf 1812062219) (lf 16241279043) (lf 1812062219) (lf 1812062219)) (lf 8633913990596238000266) (lf 16443416787) (lf 136905641238745)) (node (node (lf 5570256915) (lf 138554572243056) (lf 5570256915) (lf 5570256915)) (lf 133603213598867) (lf 139103322218715) (lf 3547567)) (node (lf 102815008776331) (lf 1728707) (lf 131407277777123) (lf 9664380944)) (node (lf 10805813393) (lf 13758980237) (lf 16175194343) (lf 11678277678))) (node (node (node (lf 9887797121271134789642) (lf 14630469718) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 1433647) (lf 53332287348821) (lf 139104597410012)) (node (lf 954862087250813074) (lf 1360022) (lf 15101321435) (lf 3391835)) (node (lf 121506840682651) (lf 56630687948871) (lf 136904835915977) (lf 10201096216)) (node (lf 1384611) (lf 8781650092566125297806) (lf 132507192107217) (lf 16107462768)))) (node (node (node (node (lf 1335435) (lf 138550143057966) (lf 1335435) (lf 1335435)) (lf 15503515783) (lf 132505178579089) (lf 134156727763122)) (node (node (lf 87420906365063) (lf 15369764960) (lf 87420906365063) (lf 87420906365063)) (lf 62125695688749) (lf 1558296054712647706) (lf 3391773)) (node (lf 119307817394327) (lf 12685107373) (lf 123709890961617) (lf 3539307)) (node (lf 122606352326799) (lf 8560262142083443769480) (lf 131407411962059) (lf 10469687324))) (node (node (node (lf 13356032135) (lf 704579) (lf 13356032135) (lf 13356032135)) (lf 90068884478223274941366282) (lf 133605361344659) (lf 9298262528114529304756)) (node (node (lf 82209907429036952849072136) (lf 16913309820) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 16174686377) (lf 1810525) (lf 3408175)) (node (lf 32437673615371) (lf 12685025441) (lf 827491) (lf 3473789)) (node (lf 53328528777233) (lf 8634004080183119200394) (lf 139104127639757) (lf 10603905054))) (node (node (node (lf 11476770955) (lf 16913031292) (lf 11476770955) (lf 11476770955)) (lf 4094042157) (lf 14564368533) (lf 16712007896)) (node (lf 12013707411) (lf 7852171315) (lf 139103322218709) (lf 3293509)) (node (lf 120409073868939) (lf 1646787) (lf 131407143526567) (lf 126453501706256)) (node (lf 15100813465) (lf 15906611405) (lf 16040943823) (lf 13825761358))) (node (node (node (lf 918828891648401546) (lf 15435874390) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360113478899417102) (lf 66526426882073) (lf 1958111)) (node (lf 17044108140551) (lf 11584825526706189451290) (lf 14967070879) (lf 3318163)) (node (lf 121508719730837) (lf 113812943986823) (lf 132506789159081) (lf 119856968712216)) (node (lf 1482921) (lf 62127843434569) (lf 1085498367919587536) (lf 16644333688)))) (node (node (node (node (lf 873787397950750854) (lf 119859250413626) (lf 873787397950750854) (lf 873787397950750854)) (lf 2751782921) (lf 8265082710607389065360) (lf 68727597867123)) (node (node (lf 113811198697611) (lf 133055940280416) (lf 113811198697611) (lf 113811198697611)) (lf 62125695672337) (lf 122610379350219) (lf 3408159)) (node (lf 972865490711134356) (lf 139100906021045) (lf 1013431976714764496) (lf 3457393)) (node (lf 999887088878043278) (lf 58829174300683) (lf 1071986469458690218) (lf 126454307012636))) (node (node (node (lf 110512261111943) (lf 15033983072) (lf 110512261111943) (lf 110512261111943)) (lf 129205167038635) (lf 8929206032956583854226) (lf 991319)) (node (node (lf 7674566190327676371080) (lf 136354877866086) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32439150206995) (lf 51133398229021) (lf 3162419)) (node (lf 87421711769739) (lf 12617908384) (lf 1876195) (lf 83572547584016)) (node (lf 10805829789) (lf 6241755211) (lf 139104396091565) (lf 15369224222))) (node (node (node (lf 11476885643) (lf 13825253454) (lf 11476885643) (lf 11476885643)) (lf 15906218155) (lf 5973401683) (lf 1711436585663037532)) (node (lf 12013756563) (lf 16443154611) (lf 139103053717661) (lf 3359055)) (node (lf 8043618172539944263818) (lf 1745097) (lf 1071984270166769830) (lf 136349106503696)) (node (lf 352291) (lf 1695823) (lf 16040714415) (lf 14631067738))) (node (node (node (lf 43431850270727) (lf 16643981398) (lf 43431850270727) (lf 43431850270727)) (lf 97318524510351) (lf 136904298930389) (lf 3293443)) (node (lf 87421443301511) (lf 1414162721943142426) (lf 53332555800657) (lf 3490145)) (node (lf 8117414157133615890572) (lf 1035941177349128326) (lf 9150634525732254580904) (lf 126454038577176)) (node (lf 1876149) (lf 62127843434513) (lf 1085497268139327664) (lf 13087653934)))) (node (node (node (node (lf 9597689991) (lf 126456320278586) (lf 9597689991) (lf 9597689991)) (lf 15637749927) (lf 8855446076609772716176) (lf 136905641320629)) (node (node (lf 6420178585566483398790) (lf 15436914790) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11879702697) (lf 122610245066955) (lf 3178789)) (node (lf 1269787) (lf 12685058205) (lf 1013430876934635680) (lf 3309941)) (node (lf 18144022470681) (lf 129207314784459) (lf 1071985919098699946) (lf 136349911810076))) (node (node (node (lf 900812294652502150) (lf 15704342595) (lf 900812294652502150) (lf 900812294652502150)) (lf 129205167022219) (lf 6241853525) (lf 2039929)) (node (node (lf 1543675923) (lf 136355146301546) (lf 1543675923) (lf 1543675923)) (lf 16308936883) (lf 68725987057693) (lf 3473723)) (node (lf 102814874558603) (lf 680003) (lf 1892455) (lf 95667175669776)) (node (lf 10805829777) (lf 7315496973) (lf 8855504637150434525356) (lf 133051511095326))) (node (node (node (lf 1155085) (lf 131955220676686) (lf 1155085) (lf 1155085)) (lf 12684992653) (lf 5839151127) (lf 139104664527069)) (node (lf 1220629) (lf 12013854871) (lf 9298167940976811344028) (lf 3539279)) (node (lf 85835946946058649289785356) (lf 1876181) (lf 108807751456828358694338600) (lf 10200834072)) (node (lf 1400995) (lf 1504245711217672206) (lf 1657386792527921200) (lf 15436374118))) (node (node (node (lf 25840603750411) (lf 15369715802) (lf 25840603750411) (lf 25840603750411)) (lf 131403384971431) (lf 136903761928345) (lf 3482023)) (node (lf 10671546503) (lf 846779546229620890) (lf 1585320401323098144) (lf 3195235)) (node (lf 1288047087694594070) (lf 14027399367) (lf 1630362445917470794) (lf 136349643374616)) (node (lf 11745435815) (lf 123709085573325) (lf 64329148555315) (lf 123156980039726))))) (node (node (node (node (node (lf 1335431) (lf 131953073193006) (lf 1335431) (lf 1335431)) (lf 127004935774343) (lf 132505178595473) (lf 133605898215603)) (node (node (lf 87420906365067) (lf 136354072559706) (lf 87420906365067) (lf 87420906365067)) (lf 1071952929991475342) (lf 1794139) (lf 3293453)) (node (lf 88520954929301) (lf 1548349) (lf 123710025179345) (lf 3391851)) (node (lf 122606352326811) (lf 15638143177) (lf 131407546245323) (lf 102265050841116))) (node (node (node (lf 13355835527) (lf 138550948364346) (lf 13355835527) (lf 13355835527)) (lf 1400875) (lf 102158438002440724053245970) (lf 139104933028021)) (node (node (lf 26939175854093) (lf 16242221170) (lf 26939175854093) (lf 26939175854093)) (lf 11879686289) (lf 999920078253801626) (lf 3244331)) (node (lf 50031738724379) (lf 139100905971869) (lf 8634112179769926238370) (lf 3375485)) (node (lf 53328528793617) (lf 129206509461643) (lf 139104396091627) (lf 102265185058846))) (node (node (node (lf 5033517067) (lf 16241942642) (lf 5033517067) (lf 5033517067)) (lf 1417261) (lf 14295916693) (lf 136905574121688)) (node (node (lf 5570453523) (lf 136355683172466) (lf 5570453523) (lf 5570453523)) (lf 8929061900174174208146) (lf 139103053766869) (lf 3178821)) (node (lf 120407194820747) (lf 1859779) (lf 128108608643239) (lf 119856431841296)) (node (lf 123705863938193) (lf 14832771277) (lf 16175194319) (lf 12483584058))) (node (node (node (lf 95117487743115) (lf 15033172054) (lf 95117487743115) (lf 95117487743115)) (lf 11142049619144025096206) (lf 53332287348809) (lf 139104597409980)) (node (lf 954862087519248530) (lf 11946737814) (lf 15101321423) (lf 3473755)) (node (lf 103914386186389) (lf 56630151012359) (lf 136904835915945) (lf 13087473688)) (node (lf 1417379) (lf 8781650092566125265038) (lf 132507192074417) (lf 16241279011)))) (node (node (node (node (lf 1597579) (lf 13087752250) (lf 1597579) (lf 1597579)) (lf 8486285992611741450374) (lf 132506252353737) (lf 1099011914909499570)) (node (node (lf 113810124972175) (lf 126458870415456) (lf 113810124972175) (lf 113810124972175)) (lf 26941189333009) (lf 1558296054712582170) (lf 3490077)) (node (lf 119307817394325) (lf 12685107357) (lf 123709890961569) (lf 3309933)) (node (lf 122606218043535) (lf 1663051) (lf 131407411962027) (lf 119857237147676))) (node (node (node (lf 84122371432583) (lf 1597526) (lf 84122371432583) (lf 84122371432583)) (lf 96218878664843) (lf 1089990970819895490) (lf 9298276040562678857908)) (node (node (lf 97316511015049) (lf 128658296356966) (lf 97316511015049) (lf 97316511015049)) (lf 16174686353) (lf 68725987057755) (lf 3457327)) (node (lf 50029859659787) (lf 12617908384) (lf 860261) (lf 3506557)) (node (lf 53328528744465) (lf 8634058123378647646346) (lf 139104127639725) (lf 119857371365406))) (node (node (node (lf 10403045515) (lf 13825130574) (lf 10403045515) (lf 10403045515)) (lf 7315234829) (lf 16443482325) (lf 136905574121688)) (node (lf 10403111059) (lf 7852236853) (lf 123709890928797) (lf 3342661)) (node (lf 6862900449933387776138) (lf 1679555) (lf 1071984270166999238) (lf 128652524994576)) (node (lf 15100813457) (lf 14832738445) (lf 16040943791) (lf 704547))) (node (node (node (lf 918828892453707914) (lf 15704342614) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360113478899384334) (lf 53332287332377) (lf 1949918)) (node (lf 47830836387863) (lf 1414163272303001642) (lf 14966972575) (lf 3375457)) (node (lf 8117288054694580748428) (lf 127007083520135) (lf 136904835670185) (lf 123155503644696)) (node (lf 1876137) (lf 44535523123217) (lf 1085498367919587504) (lf 16912769148)))) (node (node (node (node (lf 1105927) (lf 123157785346106) (lf 1105927) (lf 1105927)) (lf 7046832169) (lf 8855378520966094717072) (lf 112434528969722038816768052)) (node (node (lf 113810124955783) (lf 136354475212896) (lf 113810124955783) (lf 113810124955783)) (lf 62125695639569) (lf 122610379350171) (lf 3473695)) (node (lf 972861642219094152) (lf 103916399599773) (lf 1013431976714764448) (lf 3482023)) (node (lf 999887088878010510) (lf 99740291233316286277107722) (lf 8781713157805590528170) (lf 128653330300956))) (node (node (node (lf 110512261177481) (lf 1876163) (lf 110512261177481) (lf 110512261177481)) (lf 129204227498123) (lf 1744981) (lf 942183)) (node (node (lf 7674638247921714299016) (lf 138553901154406) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11289920812058490978322) (lf 68725718605853) (lf 3326259)) (node (lf 120407194837147) (lf 1441952) (lf 1908965) (lf 85771570872336)) (node (lf 123705863954589) (lf 5167996941) (lf 132507057627309) (lf 126454441230366))) (node (node (node (lf 13624369291) (lf 15369617486) (lf 13624369291) (lf 13624369291)) (lf 12685025453) (lf 5973401671) (lf 1711436585663037500)) (node (lf 14161240211) (lf 12685058197) (lf 139103053652125) (lf 3408207)) (node (lf 8043618171440365453450) (lf 1876169) (lf 1071983720075411622) (lf 138548129792016)) (node (lf 417827) (lf 1504246261309063238) (lf 8855513644349823500462) (lf 15033720928))) (node (node (node (lf 25840603766799) (lf 16912449622) (lf 25840603766799) (lf 25840603766799)) (lf 131403519221931) (lf 136903762026649) (lf 3326211)) (node (lf 10671562903) (lf 103916399648939) (lf 53332555735073) (lf 3514795)) (node (lf 1302559) (lf 1646665) (lf 9150666052578913616040) (lf 128653061865496)) (node (lf 1026919682631073954) (lf 62128917192781) (lf 1990771) (lf 113261375242286)))) (node (node (node (node (lf 10134560903) (lf 128655343566906) (lf 10134560903) (lf 10134560903)) (lf 11879653513) (lf 1728595) (lf 139104664576213)) (node (node (lf 7600770206283894702214) (lf 15704342629) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 132503030849705) (lf 122610245001371) (lf 3227941)) (node (lf 32437673631771) (lf 16980091061) (lf 1859683) (lf 3342709)) (node (lf 18144022470673) (lf 120410282221707) (lf 1941613) (lf 138548935098396))) (node (node (node (lf 1138699) (lf 15705071722) (lf 1138699) (lf 1138699)) (lf 6862972516324592599178) (lf 7852433429) (lf 8121131113)) (node (node (lf 3422724115) (lf 138554169589866) (lf 3422724115) (lf 3422724115)) (lf 12550824083) (lf 68725718556701) (lf 3506491)) (node (lf 120407060603019) (lf 811075) (lf 7047274567) (lf 102264245534736)) (node (lf 123705863954577) (lf 14027432139) (lf 9298226494919463764140) (lf 136350046027806))) (node (node (node (lf 15944059559947) (lf 133054732320846) (lf 15944059559947) (lf 15944059559947)) (lf 15906349229) (lf 5839052823) (lf 139104664527037)) (node (lf 15944596496403) (lf 11946737814) (lf 9298167940976811278492) (lf 3162451)) (node (lf 85837127663781805736280084) (lf 1026937276964864194) (lf 136905372803303) (lf 10939990040)) (node (lf 1466531) (lf 8781650092566125297862) (lf 13577312604388730732592) (lf 15704342563))) (node (node (node (lf 43432789794827) (lf 126458467762266) (lf 43432789794827) (lf 43432789794827)) (lf 792729753094504590) (lf 1117015867454554312) (lf 3514795)) (node (lf 711652314142883974) (lf 103366643826858) (lf 1585320401323032608) (lf 3309923)) (node (lf 1288047087694594062) (lf 14564270279) (lf 1630362445917470762) (lf 138548666662936)) (node (lf 96218610196615) (lf 132505178595533) (lf 64329148424243) (lf 11677769774))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23363a482930ff9 0xd7a467c3f107ad 0x1dc13648d18706 0x2356399869291a7) (w 0x230c44984730ef1 0x2366028809c91af 0x1aaa46dc5250a9d 0x235437746ab8e66)) (q (w 0x1ae246fc18111bb 0xfec3a646b98e66 0xefc46848e19162 0x2396399871091c7) (w 0x1a22473c6810d35 0x89c18146898dee 0x23ae16082e291d3 0x23b607c820905c9))) (q (q (w 0xbfa477c6ab0e21 0x12c43cc48f18582 0x1c5c34b48f39106 0x3a417148f58d5e) (w 0xd0c1a3859291ef 0xfec0d7850091f3 0x18cc31a886c91f7 0x22d431d887491fb)) (q (w 0x4c40bf48ff91fa 0x202c31a87f89203 0x2416114826c9207 0x52483c7a50f4e) (w 0x1ad2484c1df058a 0x78c15b869d0e46 0x242e47a817e8d6b 0x243612982550ccd)))) (q (q (q (w 0x243e27481c1032d 0x1542488c5a70bd9 0xc3c41349138416 0x1cac3784915864a) (w 0x3dc0c949178e52 0x20bc3e880149233 0x203404880149237 0x1c9a48ec7ef109a)) (q (w 0x1bdc37a46838d06 0x248638b86d8923f 0x14ec455847b0c9d 0xab419b464f8a6e) (w 0x1b6e37b86da9247 0x1a0c34949258d62 0x249e46e84fe8d07 0x24a609d813f0029))) (q (q (w 0x1bbc371c7330dc5 0x24b633f86be9257 0x1a54497c72b0d75 0x24b649686e89263) (w 0x203c3e389291029 0x20cc3ea80149253 0x50409c813d0fab 0x1b8c39349299252)) (q (w 0x1fbc42680149267 0x1f5c41a8014926b 0x203c3e380148faf 0x24de12b832a8f8f) (w 0xd7a49cc333066e 0xcd2266c4d1099a 0x24ee191866b04b6 0x1aba49ec399094d))))) (q (q (q (q (w 0x24fe13786af8cfa 0x54e0aa800b02a5 0x12820aac7d90029 0xbc23ecc343068a) (w 0x14ec33249418566 0x1ccc37049438a72 0x21dc31a88ca8dc3 0x1a4e4728692928b)) (q (w 0x251e2f186810e35 0x1aca4a4c0f70225 0x8bc141494b8d02 0x253e14c8334929b) (w 0x1ca24a8c4c906bd 0x19fc34c47298e56 0x255610e81f692a7 0x255e4338635112d))) (q (q (w 0x7da4acc0930329 0x19fc358495b8532 0x7da33fc69904de 0x199a34cc86b0fa2) (w 0x7da3e8c5390a76 0x20923f7c8ad0fde 0x1efa4aec8130c6a 0x1a8a4afc7ad0c6a)) (q (w 0xa1a33cc1e30cf2 0x2440ca46a3809e 0x258e078819292c3 0x256a4b2c6190c95) (w 0x94417f495b853a 0x25524b3c30d0662 0x192c326853b0c3a 0x6ec4a4495583b6)))) (q (q (q (w 0xc0402a82fe92d3 0x25b635586ee92d7 0x25c627f896f84de 0x25ce3fe82390fad) (w 0x25d60a280910331 0xcc24bbc5d50cdd 0x245c28149798546 0x25f630c860a92f7)) (q (w 0x16524bfc5e30ef1 0x139c33749818a4a 0x261639986d49307 0x26261ed89878dde) (w 0x1a5a4c5c72b0dc9 0x263e1ed898d9242 0x2646438855f10d9 0x7da4c9c5b30be1))) (q (q (w 0x192c32682d90442 0xaa419a499584ae 0xb824ccc323132f 0x26544cdc1db03be) (w 0xcdc31e847b0c9e 0x39a327c1cd0666 0x5b616b845102da 0x272228c98f0301)) (q (w 0x263e1f383df00a6 0x5b24cac2d105c1 0x46428b816d8192 0x26544ad499d8236) (w 0x21aa4adc99b0416 0x39a4cdc8ab0c6a 0x113416b80cb02ce 0x3dc4a4899d0326)))))) (q (q (q (q (q (w 0x32e0e6833309d2 0x252610585d30aa9 0x155a4cec20b050d 0xc0a4cfc341068e) (w 0x1a8e33682390d46 0x26863e287f50029 0x1f3641587cd0029 0x21e2073c2d301cd)) (q (w 0x18224d1c7910242 0xa0a4d2c5350a76 0x6024d3c0950472 0x83a4d4c26f11ea) (w 0xe142ba49ab83b6 0xa122bac5f10bde 0x21ca4d6c1fd053a 0x1e524d7c63b0c6e))) (q (q (w 0x26c640e87b7023e 0x26ce18582b905fd 0x26d629b853b0c91 0x26de07982bf05c5) (w 0x26e61c183870be5 0x202a33ec67d0e29 0x21e238ac7f908d2 0x26ee3c88899096e)) (q (w 0x26f6129825f0b31 0x26fe29c83c90b81 0x10761aa83590839 0xf9a382c7330e09) (w 0x8a4179473386e2 0x23bc2ee49c18612 0x27161f583e69387 0x19c24e3c5390b7d)))) (q (q (q (w 0x434e86718e46 0xe2401d469d83c6 0x272e12883309393 0x195a4e6c7290e25) (w 0x82414349cf8c26 0x274e128824493a3 0x275635d872b0d59 0xab44ebc32b0661)) (q (w 0x276e0f581ed13b3 0x277641282291015 0x1b02201c40306bd 0x14d429446818d02) (w 0x1ae4393452983c2 0x17c41c284148d83 0x14c2ce49df8bde 0x169c2ca49e180a2))) (q (q (w 0x1b5647286d493c7 0x1992472c44f09b5 0x1440ca49e58b4e 0x131c4a849e780aa) (w 0x19a24a8c4a1098f 0x1c5c38449e985aa 0x19ac16c86648e13 0x94c12b828293d7)) (q (w 0x27be10c828293db 0x1c1a4f8c2290b01 0x111421947078e56 0xc1c35d82f293e7) (w 0x167c335467b8cf6 0x27de34082ee93eb 0x9b24fcc5610bd9 0xc4418148ef91de))))) (q (q (q (q (w 0x27f6227866a93f7 0x27fe1a183450955 0x1b7e36387230dbd 0x25e04b809b1341) (w 0x178204dc5a10cb5 0x270c1374a018b42 0x280e261835e9387 0x2816012802d07c1)) (q (w 0x280a503c47906bd 0x1cac36b44c18982 0x156432646bb8d76 0x2826110864c9407) (w 0x1aca505c23b050d 0x35417146b3928e 0x524a3c0fb0326 0xcda3afc7670ebe))) (q (q (w 0x28360f681f10562 0x2e4155803d0169 0x19c436340b5810e 0x149a338c34b0002) (w 0x52507c5d30b9e 0x103c1af41e583ca 0x28460438194881f 0x145a509c51f0c15)) (q (w 0x64a50ac51b078e 0xb041824a1781f6 0x286e19583329433 0x83e0f6820f05c1) (w 0xc0a50ec2570665 0x287419b4a1f861a 0x14641c18516943b 0x287411082b09443)))) (q (q (q (w 0x289619b86491447 0x289e43281270f19 0x6fe04381bf0329 0xd7a293c5350a4d) (w 0xdca01bc1ef006e 0xd6426f4a2986fe 0xfec28044dd89ba 0x28ae274819289bf)) (q (w 0x28aa516c6f70e31 0x113c3044a2b8382 0x28c621484a5145f 0x13f2519c23d1431) (w 0x13143344a3588d6 0x26062e58980946f 0x5f451cc8dd09f9 0x12ac1e084a49477))) (q (q (w 0x35417c814e947b 0x2906077817c947f 0xb8a521c2c10c21 0x1cac34a4a458576) (w 0x2926498817e948f 0x292e0e7840b0a31 0xdf61c2837d0aa9 0x47c520893105e5)) (q (w 0x293e12f8664949b 0x129425080570759 0xb54302862a94a3 0x16fe1e685be94a7) (w 0x15f252ac2ad0bdd 0x157c2f94a578b42 0x5f252dc66d14b3 0x70c1994a5d8262))))))) (q (q (q (q (q (q (w 0x1b9652386e494bf 0x291e098848f14ba 0x109621284210ce1 0x103a503c475140d) (w 0x484247440f8812 0x96c2df4a618726 0xd7a2dfc5f30bda 0x16de4dc85ef0b6e)) (q (w 0x298e16a82d905fd 0x5fc532c8dd0a01 0x29a603c83f314cf 0x1d62535c11f02f9) (w 0x123a536c735033e 0x27bc1434a6f895e 0x944c749ef8baa 0x13c1f2498f87ce))) (q (q (w 0x24ac27e4a7180ae 0x28b437a4a73891a 0x28b6160860a8deb 0x18ba53ac1370329) (w 0x7dc3268a778b5e 0x182430882d5040a 0xd541c084310aa2 0x19b42ca83731452)) (q (w 0x16ac2bb4a798a4a 0x188c30d81f714f7 0x7dc3258a7a94fb 0x18243058441057a) (w 0x29ee10e835f14fa 0x7da53fc7f50861 0x182430882d514ee 0x29ec1aa856514fe)))) (q (q (q (w 0x1f142a78557043a 0x149433687f51002 0xe9c1d483a114f2 0x20043e2859d0b2a) (w 0x2c292866d0fea 0xf644c681808743 0x29e6532817c94ef 0x154253dc3f10bb5)) (q (w 0x17041028a7f8ac6 0x8dc311861f03ee 0x1f1429283a10c12 0xe8633683591002) (w 0x642540c2ab066d 0x26aa541c087037a 0xc941994a858432 0x2a260e680fe950f))) (q (q (w 0x2a2e401863b0ff1 0x18cc40543a18742 0x95411f480b8c36 0x19b4308859d1212) (w 0x2a3e06782e2951b 0x200c161880b0c19 0xe8400a8a8d0a4a 0x52405c7c50fea)) (q (w 0x18443e28a8d8586 0xe8440587f50b16 0xc6e18d87848743 0xb92405c63b1005) (w 0xc3c52f4a918406 0x1b3e367834a9527 0x297a54ac02905c1 0x81c53f4a97864a))))) (q (q (q (q (w 0x1542103c1f70b82 0x29f42a78a7f805a 0x188c30f820703d6 0x2a2c1ac85250c12) (w 0x20043e2866d0742 0xe862e6866e840f 0x1922311c3eb09fd 0x23740be4a7d8ad6)) (q (w 0x2a6e0e583369533 0xf7e1f2802707bd 0xbc254ec61b0c95 0x1bd427c4a9f8612) (w 0x10141ef4aa18bb6 0x2a960e683329547 0xc1c18482ff0fe1 0x2aa61568330954f))) (q (q (w 0x19ba555c2050aa1 0x81e54585cb040e 0x66c14480b90e79 0x5fa054c0710152) (w 0xac17240b991ba 0xb8c01489aa955b 0x159c5554aaf85c2 0xb540fb862f1557)) (q (w 0x14942e586090c22 0xd7c2d685b11516 0x1fd440087c5040e 0x2ac62e1866e840f) (w 0xd2c37d87230d8d 0x1bee30282e28d8f 0x192a391c6130c95 0xabc19b4ab38882)))) (q (q (q (w 0x2ade06982e2956b 0x2a2c55cc5cb0cdd 0x2af62b3864c9577 0x18741af85b103ed) (w 0x2afe55e864b088a 0x16c4005823f0b39 0x2b061af84310786 0x10c456080d311d5)) (q (w 0x2afa560c5cb0a4a 0x182a55fcac10882 0x2b0e30e8ac1857a 0xd7c2d88aab03ee) (w 0x1fd440087c50852 0x2a2c2e58525040e 0x2b1455f8a8a958b 0x1f1440087f5040e))) (q (q (w 0x1b2e365834a840f 0x2afe2ed89cd0ca9 0x153c2a8802d06e5 0x240a563c559158b) (w 0x157c3234207840e 0x2b2e30c86649593 0x2b36113838f0b31 0x146a567c13105e9)) (q (w 0x70428b4ad18382 0x1282568cad1078e 0x15ca569c39d0986 0x2b5e3268ad5843a) (w 0x146456cc1c70e79 0x183256dc3eb07ea 0x195256ec61d057a 0x184c3244adf8c26)))))) (q (q (q (q (q (w 0x123a571c65515c3 0x2b6428e4ae58262 0xd2a56cc3eb07ea 0xb5431746cd8d9a) (w 0x602573c6090c22 0x1a6e36280e90d36 0x1e41ec898709fd 0x2bae30e864a95d3)) (q (w 0x2bb60fc80e905c9 0x4c4090831b0fe1 0x1c5c34b817e8637 0x1e41ed86d98db2) (w 0x1b7e36f834a8e2f 0x1ba24c4c9890a01 0x281c32546e98dee 0x2bc60a684aa95df))) (q (q (w 0x192a579c4630c95 0x1641d54af58892 0x203257bc5950b26 0x2be625684af0cca) (w 0x199257dc30f0601 0x94c11f4afd899a 0x272c0fb4aff85ee 0x186c48149cb8ace)) (q (w 0x2c0654585250c12 0xb5440087c51395 0x15440168a8c9397 0x19ac57389cb0a9e) (w 0x184402c8aff0c12 0xd7c1e087c51302 0x164c40087f51602 0x2a2c2e582070a4a)))) (q (q (q (w 0x272e2af85ec8f8b 0x2a3606980d905c5 0x19aa57fc07902fd 0x2a541714b018622) (w 0x14a61a38528952b 0x149a066c0cd01cd 0x77c16340e783c2 0x10c61a28430858f)) (q (w 0x18b2293c53b0c55 0x784295462b8a76 0xdd61a083748a57 0x10d21b9c34106e5) (w 0x77411f4435868a 0x9060ee8240847f 0x90a122c1dd0489 0xd0c1d5424383ba))) (q (q (w 0x10be1a2842e8757 0x18a2219c3450865 0x14ec31746298a76 0xebe1a183ae8c5b) (w 0xeb22dec5390b79 0xd0c47143ad8686 0x15c629b85708c5f 0x15da2b9c5370ae5)) (q (w 0x14e42e045778a6e 0x16ee29c85ba8b83 0x27ca04bc093012d 0x7744e948e3868a) (w 0x27ce0f08a0e93a7 0x294a507c3411451 0x13a45684a298a76 0x8b60ea822c94a7))))) (q (q (q (q (w 0x15721cbc33b072d 0x14cc30b455d8a5e 0xade0eb82b68c2f 0x109a2d2c5310b49) (w 0x7541154427867a 0x74e0e981fa8457 0x148a0fdc33906d1 0x17544d341d983b2)) (q (w 0x6fe27481be86d3 0x2a8a291c0911415 0x3e454849a789ce 0x75e0eb86b49523) (w 0x1092107c1e9041d 0x19d40004425867a 0x19de33b80008ceb 0x78a000c6730001))) (q (q (w 0x1a840f146738d3e 0xd2e364834a83c7 0x1a3a346c72b0d19 0x1b14345468f8dee) (w 0x1a4636286908d17 0xd2a34fc7250df9 0x1c84000434b8e4a 0x19ce39086728003)) (q (w 0x1a1a350c7210d95 0x1bb433a46878dda 0x1ad637686cc8ceb 0x19da35bc6c30d6d) (w 0x76c00a46778d86 0x7a60f4801483b7 0x520f0c1e10029 0x77c00a41dd83ba)))) (q (q (q (w 0x79e0f3801483bf 0x52361c7a30029 0x1fa400a46c58fba 0x1b2e3f280148d93) (w 0x52366c7830029 0x1f8400a46ed8fda 0x5639d80148def 0x7da003c00703ed)) (q (w 0x440fb400d801a 0x7de3e481f68023 0x766296833f03b1 0x39a0aac83702a9) (w 0x14d429540e7868e 0x14ae29a89f2867f 0x782296c4451451 0x20dc0fb41e1868e))) (q (q (w 0x148e2e7852283ef 0x1b0a37ec5c7134d 0x20ec36246c38f52 0x1b2642386c88d8b) (w 0x1b32365c8430d95 0x212c37646cd8f12 0x1bde41f86f68ddb 0x293200ac7410029)) (q (w 0x69c5344721833a 0x1cae4d582e68e4b 0xdc439dc20d0aad 0xd6454684308e83) (w 0x2aec27384e50756 0x26042e5859300b2 0x81c3e28a8b0a4a 0x1e2649782f08f07)))))))) (q (q (q (q (q (q (q (w 0x1e123d1c127153d 0x1b0432b47c98392 0x10c406c860a8fbb 0x3400381de8fc3) (w 0x7c402a82428fcb 0x90a3f4c30105fe 0xc143f6c30104a6 0x269e00580d7106f)) (q (w 0x1a524f9c39f094d 0xbe41994a298f12 0x28be2218a2e949b 0x29a630584450c21) (w 0x12b42698a610f09 0x13a43d284e70fee 0xf7254fc4e50ff6 0x17443374aa38db2))) (q (q (w 0x19ba568c7f71577 0x5fc3d24b038b8a 0x2c1e5038902960b 0x17b42f9825b138d) (w 0x19a412f85bc9613 0x196c499848e9617 0x24ce18484b7024e 0x5ba586c61b1591)) (q (w 0x2c3e09a81950092 0x20041af8a9d1205 0x12dc5304b118fea 0x1fd45838b109627) (w 0x19f42f04b079002 0xfd403c83d89623 0x73c373873d1242 0x1e1452987a514c2)))) (q (q (q (w 0xe4c50a84ad09a6 0x12dc4c58a60962b 0x7241ec87850dae 0x1cf452987a500f2) (w 0x2c5428a83eb0816 0x17143fb88070726 0x201450a866f0ba2 0x28565838a8b0f06)) (q (w 0x196c11382c1154d 0x1c2439387f10b02 0x160637386e31266 0x12b42698a9f0f0a) (w 0x294e27387f70726 0xe4c25b858114c1 0x176c28f8ac68b03 0x2614383871114ae))) (q (q (w 0x147236bc5a10dae 0x1e439e840b038e 0x1e1456c86d707b2 0x1fd42d08a530b02) (w 0x1e943368b071516 0x139c3fb839309d2 0x1b5e3c18805142a 0x240a529c0d30861)) (q (w 0x20042df8a9f8abe 0x17b2553c4090cda 0x1f242c0859f153e 0x201c2048aa70a3a) (w 0x13a43fb87a50dae 0x2a2c50a866d09ce 0x19443c18805160e 0x1f2628f8a568daf))))) (q (q (q (q (w 0x5c406482d701c9 0xb9250ac19302de 0x19dc3804a9f841a 0x1fc0758aa783b2) (w 0x5fc0be8a570106 0x1bac37388e70e12 0x12dc0908a61033a 0x71c28c4a618726)) (q (w 0x29da0e3c4d30816 0x71c39e80790346 0x29843c284d315b6 0x11ec3b087f901de) (w 0x17dc3e187f31206 0x29864028393100e 0xc1418680510485 0x1f2253bc1950602))) (q (q (w 0x10c437386110e12 0x29dc08e8143091e 0x1fc425b84870582 0xd6440285a11266) (w 0x7043c18807160e 0x29843d288050726 0x2a2c29e8b070dae 0x273432b47c98f06)) (q (w 0xa2430985e114ef 0x5d41838337144a 0x28540998a0d01ca 0x240c0db880708f6) (w 0x6dc0e385190796 0x1f243c284d315b6 0x2a2c29e8a610f4a 0x168436b8b0706b2)))) (q (q (q (w 0x2b443c18805100e 0xfb421241b79516 0x12442f0807f0106 0x239c37487130306) (w 0x1fe386870b0e0e 0x20e00884310c11 0x147c5628aab0c8a 0x1fc4098807f14ae)) (q (w 0xa2412b830f063a 0x20043fa83370666 0x121c1d887c30ffe 0x16043c283930a12) (w 0x3bc40288070b42 0x1fdc481847b0ec2 0x2c1c1ac866d09ce 0x1fe436b87831516))) (q (q (w 0x1fe0db84e90f4a 0x2a2a0dbca4905e5 0x26820e3c07f1606 0xec60068011000e) (w 0xacc1f6c41f0c19 0x1c344738180884b 0x3bc2be81a300f2 0x1d842cf851f0e7a)) (q (w 0x11ec2f68ac5055e 0x1fd4481855f14b6 0x139c3fb83930ff2 0x1e9458384090dae) (w 0x1fc2e281c709d2 0x1fe3c188051516 0x32a0e3c1f90aa9 0x159c0414581803a)))))) (q (q (q (q (q (w 0xc7c33786490a8a 0x2b2c33485b90c32 0x2a2c40089030c32 0x2034268848706b2) (w 0xf62041cb0700fe 0x1b5e03c83f50db2 0x284a36cc1211481 0x1c1c178857d0566)) (q (w 0x6745208695125e 0xc4419287f10f0a 0x147423d8761060e 0x139c3fb83930ff2) (w 0xf242cf8783100a 0x1e9430c86690636 0x240c565808309d2 0x1fc4068b0709a2))) (q (q (w 0x1ba6284864a89a3 0x20c481861909a2 0x1b5a03fc07f101a 0x3ec17140838346) (w 0x157c2df44d18586 0x1f2610689a08b7f 0x8641704a0d85c2 0x289415886051427)) (q (w 0xb82512c337143a 0x193432585490c0a 0x12843378a250a26 0x130c52583bf0812) (w 0xe641f24a2589ca 0x1c403c87f70ba2 0x192418389ce9493 0x176c14485590662)))) (q (q (q (w 0x201c1fa85a10bc2 0x19bc2e885c50fee 0x1a5434b87290cfa 0x1d840778a490302) (w 0x66c0e081cd0f4a 0x292c39e8a250a32 0x289640284c309ca 0x1fb616087ed1431)) (q (w 0x3250cca251019 0x704324814f0ace 0x10b40b1831f0622 0x19a425084a70a32) (w 0x18641e183c90b72 0x240c3fc8a191596 0x1fc3fd84e50986 0x2c1c54587831002))) (q (q (w 0x130e23a8b0c80ff 0xf6a3c1c7290cb1 0x19ba03ac07506ce 0x1e0c34a4a198b8e) (w 0x2896372848c8f07 0x19643d185ff0919 0x176c36a83d69493 0x296e18783329497)) (q (w 0x29862ce82550b81 0x176a563c2890661 0x23da568c6650b3e 0x2340cb4ad98566) (w 0x2b6e1108336811b 0xcdc19982570561 0xaa41868334960f 0x2c562d085da961b))))) (q (q (q (q (w 0x192a58bc4e70741 0x2c2c3324b198c4a 0x49c5244b0b8c4a 0x12dc2464a49896e) (w 0xb643354b1b8242 0x19ac16c8526963b 0x2a1c3c24b1f8cca 0xec640083b09643)) (q (w 0xd7a213c6df084d 0x122a26ac4d509ae 0x172c20f8593071e 0xb9236fc7c50a4a) (w 0x6845904b23840a 0xe142f74b258336 0x172c46d4b278be2 0x2ca615785f291b7))) (q (q (w 0x11400d80c5154d 0xf64247848b0afa 0x2614371870507ae 0x6e1c984f90dde) (w 0x164a062c8e90fe1 0x23a62e583d78a4a 0xaf4553c6210c15 0x2cb618f86689657)) (q (w 0x1fd41af84290f89 0xc741d84b2f9002 0x2cce15583b09663 0x24ec1998337063e) (w 0x24ee0cd81ad0e7a 0x2cd62d4839d0b25 0x244259bc1c51569 0xe7459749118b86)))) (q (q (q (w 0x196448b84fc965f 0x2cee0cd83329673 0x170259ec38f07b1 0x1674103825506a6) (w 0x2cfe2e5852507ae 0x1cee4d0836f0e75 0x1cea5a0c6130c15 0x2d0e2e585250586)) (q (w 0xe062ab83810aa1 0x199a5a2c3c31601 0x249c0be4b47863e 0x8f409e83029693) (w 0x129c06b84329697 0x2d3e2078518969b 0x2d461d5800b0861 0x17024d3c0d9134d))) (q (q (w 0x2d4e2ce8593046a 0xccc08c816d0235 0xc3411a830282db 0x17142b08b0896ab) (w 0x16cc58f4b5786a6 0x2d6616082e0963f 0xf625a0c51f1681 0x28940be4b5b931a)) (q (w 0x2d7656385e2944b 0x19ba5afc4bd09fd 0x18e44044b6189da 0x19cc353822c96c7) (w 0x2d8e5b187f88ce7 0x2c860cd893b1641 0xc2427f89170cb5 0x17142df4b65897a))))))) (q (q (q (q (q (q (w 0x2d9e2d485928b7f 0x19325b4c5650a9d 0x119427c4b6b8abe 0xdfc5624b6d8972) (w 0x11dc1af4b6f8a9e 0x3bc53c4b7188fa 0x12a43b0811d034a 0x2dce231844108ee)) (q (w 0xcdc190831d1665 0xf1c4684b3394be 0x16a42f648d18892 0x2dde2b2864c96eb) (w 0x12825bcc62b0c95 0x26f43354b4d969a 0x4140c04b7b8b5e 0x4ec2524105815a))) (q (q (w 0x2dfe2af8b6e96fb 0x2b462ac864515a1 0x19aa5c0c6270c91 0x14a25c1c5af0632) (w 0xae41804b858b96 0xb6431543138626 0x2e262b5864c970f 0x2e2e2b981ed0c55)) (q (w 0x240a5c6c6270c95 0xca41d84b8f8c9a 0x151c1724b91864e 0x2ca62e28b289727) (w 0x12c43c28b910cd1 0xac5074b95895a 0x2dd62078b74972f 0x262c1f886f109f1)))) (q (q (q (w 0x81c2af86df100e 0x118c2578b999516 0x23a44014b9b870e 0x1fec1ce87f90c76) (w 0x81c220835f1736 0x20043fa83870f8a 0x14942e58b6e9737 0x240c5cd8a8b0fea)) (q (w 0x13fa5cdc3d516c6 0x1bc41ec85e30152 0xf141df89210cfa 0xe3c57b86e71316) (w 0x2cfc10386df07e2 0x172c2af8565100e 0x121c1ea87f50a4a 0x2a62ac880d095e))) (q (q (w 0x2a2a1e2c3eb0be1 0x19345b189030152 0x2a64068b9b1206 0x157c2b28b2f167d) (w 0x19343fc863b1006 0x20345cd80a90ff6 0x2a65b187fd1206 0xe1c1038af91731)) (q (w 0x192c30c864908c6 0x2b2a373c6190ffa 0x1fd41038af7898e 0x236c5454af99002) (w 0x2a2a597c37f070e 0x2cbc3238b998aca 0x186437387fb15f2 0x2a64818b630152))))) (q (q (q (q (w 0x1b9e1f885a11541 0x1b9c403855f1515 0x118c40289030ab2 0xaa42db4af9895e) (w 0x2e7632489029737 0x12bc1f885a10035 0x2d5e1c18b568037 0x13c417180f70902)) (q (w 0x2e7430d86031606 0x201c2e28b6f090e 0x17dc40284630036 0x2d8c57c87f30f86) (w 0x1fe431d88031206 0xf543fe80a9101a 0x175c337401b8fea 0x233c22d848a95f3))) (q (q (w 0x13e437789850dc6 0x201c5ca88cf87e2 0x18ec401855f0ace 0x20141c984630c92) (w 0x1fe44818b630c32 0x6e3fe80a90036 0x168446784571495 0x15642af880707e2)) (q (w 0x18ec40184af0726 0x240c40687f9171e 0x167c33348cf900a 0x2d8c4b288ce971f) (w 0x2a43fe801b1206 0x185c1a4855c8037 0x157c37388068693 0x1ca4571455d8ab2)))) (q (q (q (w 0xfc42d084f90de2 0x2e6c1d846e788c6 0x187430182e1040a 0x17145b786490c36) (w 0x20043fa86e7100e 0x20342ae8b6307aa 0x118c3fc863b1006 0x240c3fe80a9100a)) (q (w 0xfc42cf8aa08abb 0x157c26388071596 0x20043fa8559070e 0x157430c864908c6) (w 0x240c3fc863b1006 0x2d8c00d87fb0ffa 0x2dcc07c84808abb 0x4fc5c987a51342))) (q (q (w 0xe3c25084a909da 0x1824161851f14ae 0xe1c3fc87fd0c1a 0x1b1c0ec46e78c8a) (w 0x16845258a5706c6 0x1b1e07c8a9e86c7 0xc8459848cf9342 0x1b9c220848114be)) (q (w 0x159c2ed87110e0a 0x18ec4018559070e 0x12b425e87850ff2 0x2d8c00d87fb0aba) (w 0x16843fe83f11206 0x1202373c0a9100a 0xd4c09f813b119e 0x186c3fa8a51094a)))))) (q (q (q (q (q (w 0x4ec1d684a8919f 0x120407f83530016 0x1ac09f816e9497 0x424086835f1342) (w 0xec4525847d01e6 0xb8c1708205041a 0x19b42768b6f0c06 0x2b745ce861b119e)) (q (w 0x200c1ea88010fea 0x12f43c287f90c76 0x6c3fd855d095a 0x1ff44818b630152) (w 0x6d40b74a9f8dce 0xd7c23e80e501fe 0x4fc03484a7073e 0x81410683b11342))) (q (q (w 0x2dbc33682e305c2 0x192430e86010c0a 0x1fd454f8441085a 0x18ec40183d51002) (w 0x12b425e87850ff2 0x2d8c00d87fb0aba 0x5be37387fd1206 0x43412b825902e9)) (q (w 0xec452585b70212 0xb8c1708205041a 0x186c467860309da 0x2dbc4008add173a) (w 0x5bc403855f0b8a 0x1e143fc863b1006 0x1fec2ae84ad097a 0x2d8c3fe80a90036)))) (q (q (q (w 0x20343fa83d51206 0x42430086488213 0x201c2af85c516de 0x1fe431d880302de) (w 0x2d8c1ea87f5101a 0x247c28041099206 0x2b443c287191276 0x159c4038b9107e2)) (q (w 0x200c32484630abe 0x186433487f90c76 0x240c2ae84ad0212 0x2afa084cb630ffa) (w 0x16841f885590e46 0x155a0b7c55f100e 0xb94170802b0c06 0x4ec4d0820d0c96))) (q (q (w 0x1284254866d027e 0x1e141b1838f095a 0x1ffc0b784bd0976 0x1c145b185f70fe6) (w 0x1c6448f8b6d0e22 0xfc42ac85a10bb6 0x200c481855f100e 0x96609f8a0c82eb)) (q (w 0x5c4072810705c5 0x195c183825902e6 0x1ac32586130c0a 0xec425684bd0f0a) (w 0x1ca42b38aeb02de 0x10a41af842d0e26 0x176c3fa88010aca 0x201c1f885590b42))))) (q (q (q (q (w 0x2d8c48181750abe 0xb04180406b9006 0x18ec035864c82df 0x201440689030ff2) (w 0x6c3fd810912ca 0x1ff44818b630152 0x1ae1f88b148037 0x1822054c5b50ccd)) (q (w 0x2e6403f41098fc2 0x5d64818b630036 0x2aba12cc30d0661 0x11e432643638582) (w 0x240c5b1801b00fe 0xc24524401b82ea 0x5d6110857280ff 0x2c122aec5a906bd))) (q (q (w 0x8fa04bc071012e 0x157c4d545b784aa 0x2c5440346e78ad6 0x199a389c5590abe) (w 0x2c2c1af47198b5e 0x1f861c286468e47 0x1782467c2b305c1 0x3a40c0493b8dea)) (q (w 0x17341cd8b66941b 0x292e30a86589493 0x1b7a54fc35509b5 0x2d0c3084207840e) (w 0x1fec245841f0f8a 0x2cfc1c783a3074e 0x122e31d88030a4a 0x1f1436fc42b06bd)))) (q (q (q (w 0x1fd41b8836b1342 0xa242ee4aa19002 0x2b4632483310ab2 0x19e4381871f0691) (w 0x176c2f08217049a 0x7141994217859e 0x1ad438e8616849b 0x19bc2e8880a8693)) (q (w 0x19e600d87f70ff2 0xd22381c3a3167d 0x195410b82cf07ee 0x122c40285a10cb6) (w 0x1fdc3e187f30ffe 0x203440385f70036 0x1bcc33e86ef0dc6 0x1f22167c6f10e52))) (q (q (w 0x15943e2835f0856 0xe9c55088db0aae 0x1fd42928b3f0736 0x17b21a4c5d11002) (w 0x1914084448b8786 0xffe1ff84028e3b 0x100e31d8b6b1005 0x2c223e4c72915bd)) (q (w 0x158c52a448b8916 0xb1616283049543 0x1d8439e8b330f09 0x66c0d281a70342) (w 0x6c1a487f68ec3 0x15fa1a4c7f91016 0x147c08e8131018a 0x10dc21c810914e6))))))))) (q (q (q (q (q (q (q (q (w 0x184c10b83f9059e 0x1ca432d8655060e 0x1bc431d87050cfa 0x1ffc27e86ef0de6) (w 0x17dc3fd87f90f86 0x31640688070b42 0x5f42bf80450455 0x1c140ec818114ba)) (q (w 0x1c9c37f86a911ce 0x195435a82470e62 0x2bac30983f70762 0xb3c32584ff157a) (w 0x1ffc31d84591006 0x168431e85f70fe6 0x119c231880d100e 0xd2440280c508ca))) (q (q (w 0x13bc3d287f90c7a 0x6c3fb84eb0ff6 0x81c40140459206 0x1b8c31d8403165e) (w 0xd7a062c4fd0dde 0x192c30d86011492 0x118c32685690f8a 0x1fdc40087f5018a)) (q (w 0x89c2c140c58036 0xb0452183050a3e 0x5f43f8811d0912 0x239c20f845d14ba) (w 0x81e37787050df2 0x1e143f882c115f5 0x29cc58d811d0262 0x13f437786e3040e)))) (q (q (q (w 0x1140628805101a 0x1e9427587fb16c6 0x6c3fb87f909de 0x100a062c7fd0cf2) (w 0x1143fc80c508c6 0x240c3fe867916c6 0x13bc3d287fd0ec2 0x11600d87f70cf2)) (q (w 0x182408484411631 0x18ec30c88030a4a 0x23aa062c7f91206 0x3145b1421781d2) (w 0x31600d87f709d6 0x8ae23189650e29 0x31633c80c50089 0xc6c098816f0fe1))) (q (q (w 0x13f41038a73023a 0x1fe406288050456 0x13ac3fd84ef0f4a 0x1145b1801b0fee) (w 0x11459287fd0cf2 0x1fdc33c84ef0f4a 0x1402022c7fd0036 0x1402062c5db0dea)) (q (w 0x13ac337420788d2 0x1fdc381880a8457 0x12bc3fd8b630036 0x1fe43fe8045101a) (w 0x10b439d835e848f 0x129451883a50732 0x13ac40087f5094e 0x1d044d042cf8ba2))))) (q (q (q (q (w 0x1744167813f0276 0xdb41068554859f 0x10b41af89a10aca 0x12941d283990852) (w 0x13ac40087f5094e 0x2714280431b8ba2 0x1c2c473891f012e 0xd2600d87f70e1a)) (q (w 0xfa41f58a65012d 0xd2452b838f07be 0x4fc09d89a106e2 0xb3c28f831b023a) (w 0x240c31d88030ba2 0x13ac25e8785095a 0x11440684af0ff6 0x2d8c00d87f70ffa))) (q (q (w 0x91c40288070ff2 0x4ee2168b7c812f 0x268410683710aa9 0x25c2af831b027e) (w 0x1e14275813b1206 0x203425787fb097a 0x174402284ad0ffa 0x202c5b1801b0fee)) (q (w 0x19f438940978ff2 0x8340be85550d2e 0x20144d087a506e2 0x149408e813f026e) (w 0x200c2e882cf0636 0x13ac09d863b08b2 0x13d438a801b0fee 0x1e145b187f9012e)))) (q (q (q (w 0x203425784bd0ff6 0x25e02284ad0ffa 0x2da209bc359163d 0x192209fc5d106d6) (w 0x18645ca82478ace 0x11404b8b631206 0x1fec3fc880b0ffa 0xb3e1ac85bc812f)) (q (w 0x1fdc2e8822b012d 0x1bd42f140978036 0xd261fd84df0637 0x25e3fc80971015) (w 0x114257822b0ff5 0x203400d87f70ffa 0xec62e88a8a8457 0x2c8400d87f70456))) (q (q (w 0x1ff402284ad012e 0x11600d87f71306 0xbca04bc133142d 0x3bc0c0422b925a) (w 0x1fdc1d8804487bf 0x1894324401b8036 0xec616382e2808b 0x199a1f4c3fd140d)) (q (w 0x152433743f984b6 0x100e225862a87fb 0x24ec26f44378c92 0xb64324446587f6) (w 0x12f40d68b3888cf 0x147e04781968913 0x65c10f80af160d 0x49c24640af8232)))))) (q (q (q (q (q (w 0x1aa62ac85e28cf3 0x1c0e01480d303b5 0x1672385c05503b9 0xc2432d47138a4a) (w 0x4a409686768e77 0x134c267835e8253 0xee61dc85a4825b 0x29ca267c40d1325)) (q (w 0x110430445a58962 0xa6c14147418896 0x1e1622084308ec3 0x1f0e14289d3050d) (w 0x1f1625380d70941 0x1fc623a8b75140d 0xeaa3f9c44114a5 0x1fd62ce85950786))) (q (q (w 0x12123ffc98707b1 0xcca241c48306aa 0x14945304485863a 0x6f419b480187ae) (w 0xc0c06a82fe9007 0x202e12b85f081ab 0x2702406c29304d9 0x4840bf4903824e)) (q (w 0x264e0d68780925b 0x26a4e2c30705e5 0x274e18489c10d82 0x9ba50bc4c70949) (w 0x25ec04d4a4983f2 0x167c1e9497b87f6 0x2e2c325405d80ba 0x167c2f043d38c9a)))) (q (q (q (w 0x89c4a5826c94af 0x2a2e359826e94c3 0x23be500822911dd 0x77a56fc3bf0829) (w 0x17241414ae381a2 0x2c1610582e495f7 0x2c2e0ee81db050d 0x224258ac9d505e5)) (q (w 0x17443994b198742 0x2c7e4ea82ee8e67 0x16de2ce85b70b25 0xec2590c1470329) (w 0xec617289ab03da 0x140e50086f50a05 0x199c37ac3cd09b5 0x12f44e94b258cd2))) (q (q (w 0x2cc6149873e965f 0x1772570c55915c1 0x192c2ac861314ee 0x26d44554a778c9a) (w 0x2cfe16a86669667 0x9ba5a1c2a904b1 0x1a140314b6780f6 0x170c2db40638002)) (q (w 0x2da618487988d0b 0x166a5b6c661170d 0x2dce1ce84a7079a 0x155a5bacb1f04e1) (w 0x1be2013c025004e 0x18643244a6194c2 0x2e2e07e8ae296fb 0x2e4607e80fb1235))))) (q (q (q (q (w 0x129a5c9c02b0aad 0x2bc657884330886 0xbbc467c1f9119d 0x2e564a5868104d2) (w 0x2e2e1728b8b05c1 0x285a5ccc60d1129 0x9a250bc35f0852 0x275a5cdc28903f2)) (q (w 0x26ac0f681eb0432 0x2e7617182e101fa 0x15725cfc5b90cd5 0x168432b455d9372) (w 0x2e8e09a81949743 0x17e02f80610d39 0x18609280df02bd 0x4962ca83c30b39))) (q (q (w 0x2e9603d80850e71 0x2e943d580770e85 0x2ea61b283da974f 0x3125d5c3f50bc5) (w 0x1ffc28040c587e2 0x47c3c54bad87e2 0x1e625d7c8110f56 0x2ec641087bb023e)) (q (w 0x16525d9c4bd09f9 0xf625dac5c30b56 0xe0c3f04bb787e2 0x282e2e78a0a8fc3) (w 0x1b225dcc2a10ea5 0x2eee453800d000e 0x2ef614e8299000d 0x2efe14e82991775)))) (q (q (q (w 0x2f0614e82990fc9 0xa045e1c2530489 0x3400387c6978b 0x76c1404bc79036) (w 0x7dc006800703ba 0x2f2e2118a729793 0xc0a5e3c011178d 0x445e44bcd828a)) (q (w 0x126422184349793 0x1c00686c2886b 0x2f3e3da80110f6a 0x2f46333844f0a4d) (w 0xf244e34bd38cd6 0xdca1e4c5ef0be6 0x14942a84bd58702 0x16bc5e88b8297af))) (q (q (w 0x6e40464bd18632 0x27f64fe85268373 0x8c614382310f85 0x2172314c9fd0c51) (w 0x1e7a3e1c3f307f6 0x17ca4fec4af0962 0x174c3374bd9881e 0x2f762d385ee97b7)) (q (w 0x28f62558a3d0759 0xc0a5efc3f30a01 0x172c2aa4be18292 0x2f96119830297c7) (w 0x22225f3c58f01cd 0x2fa64fe878f097a 0xc0a5f5c6151175 0x2fb60a2819500a2))))))) (q (q (q (q (q (q (w 0x2fbe2e185c501cd 0x17025f8c6190ccd 0x2dcc4f0859b0b86 0xcca5b9c05300a2) (w 0xf342de4bf38616 0x2fde14e81f697eb 0x13821f6c61307d9 0x26ea270c35306aa)) (q (w 0x138451049bb97d2 0x28862d087b889c3 0x2fa63338bf50cd1 0x11925fac4e50861) (w 0xd7a5fcc473035e 0xa12208c40b0822 0x19b45fdc0230052 0x2ffe12a8bce97fb))) (q (q (w 0xb941708bfd15c5 0x192c1c38ad497fb 0xd5456b4c018c92 0x2b5e600862b0896) (w 0x106620c83530835 0xb6453180550601 0xfc427f441b85aa 0x300e301852894c7)) (q (w 0x2792602c3110661 0x27e258ec5a7163a 0xf1c26d49f98b8a 0x157c2e285ee980f) (w 0x302e2728a509813 0x17d2606c057029d 0x2344324865d055a 0x15ac3da87a91712)))) (q (q (q (w 0x303e1568c0491a3 0x30465c48b8d179d 0x2d1a596c6451659 0x2cb4224835f0b66) (w 0x15ac2b48645179e 0x2cb660887b50f52 0x2cb45c088d1179d 0x2d1e31b87b691a3)) (q (w 0x192430c87bd0b8a 0x304c15685f29827 0x16cc022835e9827 0x1ed43d482ad0bde) (w 0x1ef2022cc130706 0x1edc5658c158c6e 0x304c02285c50bca 0x23445968c11179e))) (q (q (w 0x123a022cb2d1702 0x157c3db45e58726 0x23463d6895f0c76 0x1eba2bfc2290afd) (w 0x8145e74b2d895e 0x304629286090c3a 0x1874609caab179d 0x304a60bc5250b96)) (q (w 0x172c60b860b057a 0xe6c36f4c138a4a 0x95411b83d70d86 0x172c3da87a91826) (w 0x1b0a1ebc36b06e2 0x4941d3835f0856 0x1ed43d483d70b3a 0xdac1b885250b96))))) (q (q (q (q (w 0x10ae2b3855087af 0x23a42d88c11179e 0x186c30e835f0736 0x1ed43d483d70c12) (w 0xdae1b585250b96 0x98412f81730f01 0x1f042cf85c11266 0x16c616186c287af)) (q (w 0x10c21b5c36b12bd 0xd7c1ce8373000a 0x10b41d486c2873b 0x249413746df96a2) (w 0x2e9c14480b696a3 0x1eea608c27104d2 0x2e941ed83f50be6 0x2f3a609c0b70e72))) (q (q (w 0x23a42ce8255157a 0xd4c1bf836f0dbe 0x186c1b585250b96 0x2ffa60bc95f0c3a) (w 0x2b1409288e90ace 0x1ea460b835f073a 0xdac29285cb0f6a 0x2ffe4af861d0c36)) (q (w 0x305e2a8802d0b61 0x305c2a58aad06e5 0x1494308836b0b96 0x2ab41b785b0955b) (w 0x16c62928bff0c22 0xeaa556c5251581 0x16dc1ce849d06b2 0x18242e582311572)))) (q (q (q (w 0x2ab45e782c10a4a 0x9c0168ac50ace 0x182c06c86c306de 0x1ed43d485b10c12) (w 0x257c1b585250b96 0x16bc4868980804f 0x182c15e8aab179e 0x8c629285cb0c32)) (q (w 0x1e14323856506e5 0xea400580030c12 0x9c11b85cb0b3a 0xdbe1b5852512be) (w 0x186c1af837f16ed 0x2f3c11b812506de 0x1ed43d482bd1556 0x14942e5895f004e))) (q (q (w 0x304c4928c1086df 0x26fc3d282190436 0x95411d804d179e 0xe760fc87ab044e) (w 0x172c2ce81250dbd 0x1844013800306d6 0x1276292836f14d2 0x27841b583610739)) (q (w 0x159c2a8805911d2 0x9c24e8237179e 0xdbc305861d0462 0x8c62e5852512be) (w 0x16a41af89b91579 0x159c2a882190462 0x16411b88e9179e 0x182c534861d093a)))))) (q (q (q (q (q (w 0x1ea44af802706de 0x9e29285cb0f6a 0x8c62d4856106bd 0x8c42bb83531001) (w 0x182c534861d0c42 0x8dc4748bcf057a 0x8743da87a900b2 0x236c29285cb0aae)) (q (w 0x1c0c37d436b804e 0x14942e580270aae 0x1b0a1b7c7a906d6 0x127606c839d841a) (w 0xdac24e836f0c15 0x9c29285cb0aae 0x155c161839c86df 0xe741b78610873b))) (q (q (w 0x9c29285cb06d6 0x16bc5958bce86d7 0x9c46d8557043a 0x172c292836b0b2a) (w 0x2e9c14989c286df 0x27841d380b70e72 0x7e446d8559073a 0x167c2ce80270aae)) (q (w 0x172c292836b0b2a 0x18b4305820b0f4a 0x15dc1aa83850716 0x9c46d8557043a) (w 0x98412d81f10f76 0x16541b781250b82 0x12762e5852506d6 0x1e9c1ce805707ad)))) (q (q (q (w 0x10a422387af0582 0x186c5178a690c12 0x1ea424e856506be 0x165401388db0f6a) (w 0xdac2ce838f024a 0xdbe1b785250b96 0x8c45e782bd14d1 0x1ed43d4836f176a)) (q (w 0x9c46d8557043a 0x172c292836b0b2a 0x8c655d87b6804f 0xdae1f0866d07c5) (w 0x15ca1b7c1db05c1 0x1ff21cec5c70ba2 0xa8c19b43d78e2a 0xf8e2e4866e87c3))) (q (q (w 0x111e44684691665 0x11b6234846d0edd 0x11b43be846b112d 0x219c239876a88db) (w 0xcda236c46d10ea 0x364163449d853a 0x2bea06cc2d50c0a 0x15861c285730bd6)) (q (w 0x105a2d4c67d1755 0x213a20bc35506b2 0xb822d8c76908d6 0x174c4ce45b785aa) (w 0x19bc13d83308dbf 0x1c5623587ac8df7 0x2436448846b0eed 0x267614c83230661))))) (q (q (q (q (w 0xb1a028c0510501 0x26fe17282e101a2 0x2d7a4e1c5cf0cdd 0x70c39c878107f6) (w 0x2f3a4f0c19b0396 0xa12517c321063a 0xf44036405180a2 0xf6456687b8955b)) (q (w 0x2e9c1f9890704da 0x2b063d287390f56 0x2b3615682a9179d 0x18c43db80270f79) (w 0x112c2ae4afb8c66 0x157632683c90c92 0x2dde110821d0509 0x11b25dac56b0791))) (q (q (w 0x191a5ffc4630c9a 0x14ec1ae85370902 0x8e45714c1186ae 0x26ea609c3010606) (w 0xac260bc4ad094a 0xb6a208c40f0822 0x196406e82b30c26 0x24bc394815f05e2)) (q (w 0x299a06ec3090d1a 0xcfa60cc08507e2 0xd1c295433f868e 0x1c0e1a287028a57) (w 0x10d25b6c44f16d9 0x14dc56a40d781ae 0x2b562e18b34886b 0x12124e5c5c51395)))) (q (q (q (w 0x72c5404b358386 0x2a862e28aa09837 0x1f9253ac4ed14e9 0x13ac1d047e58022) (w 0x6e607a81b8983b 0x1b625eec5c317b9 0x7c45e846d9833a 0x29463ec8a5097a3)) (q (w 0x109a4d2c9a515cd 0x170c3f8433d867a 0x1fc64da8c00884f 0x2d2573c1eb1769) (w 0x13c5b940b58006 0x28400180a296e7 0x165402c83aa8143 0x139456940a38b26))) (q (q (w 0x1f960fb87e495a7 0x2d2400c5cb1001 0x6ec4f040b5837a 0x2ed612a85bc93c3) (w 0xd941f9807b07b5 0x15c24d83ae9803 0x22640d0879e983f 0x2f1e40d8bc69843)) (q (w 0x308e534862d0c15 0x53e0018005029d 0x3096409863b1039 0xdca5e1cbc304fd) (w 0x29fe46d852514fe 0x12f4613c91f09f9 0x30ae18f83309853 0x30b643183f30ead)))))))) (q (q (q (q (q (q (q (w 0x30be39b83f30f15 0x2912618c0ff05c5 0xb441714c3381f6 0xd6c29c80a2986b) (w 0x219c5b28876986f 0x144d54c398f1a 0x14e42f74c3b858e 0x8c1724c3d8a6e)) (q (w 0x1bc4394809a987f 0x310e10587f09883 0x76a622c10d01fd 0x31260068c4783ee) (w 0xb92625c00301fd 0xe042bb4c4d9886 0x2b8c17043818aa2 0xa1402882e50046))) (q (q (w 0x1ce22bbc5d3133e 0x3fa627c7b1039e 0x30cc0084c518046 0x22dc2ad88ca98a7) (w 0x315e258874698ab 0x3c50b84c713e5 0x25de273897693e7 0x16542c98059047d)) (q (w 0x164128823e942f 0x2a1a62cc98111d2 0xcfc2a74c5b836a 0x317e2a6860a98bb) (w 0x1212630c219137d 0x12c05a4c63836a 0x319e2af864898cb 0x31a632485e70cdd)))) (q (q (q (w 0x31ae3a483f510a5 0xb8a636c2bb05c1 0xcca637c64905aa 0x19243df4c71945e) (w 0x292a639c5590ab6 0xaf41704c758612 0x31e6282866898ef 0x4962ca81250b81)) (q (w 0x34585c0111615 0xa6414e81f7177a 0x3400886c498f7 0x31f614e8299177a) (w 0x1c00680110dd9 0x2f542ab4c7f9156 0x32062d0846497ab 0x219a641c0091235))) (q (q (w 0x160a642c8950c72 0x33c0a84c878726 0x5ec1c98b5a9913 0x322e1c5803c96b7) (w 0x742646c4e5094d 0x2e1a202c407080a 0xcc432686490896 0x1f941568c050ad6)) (q (w 0x2d0c4da82b90582 0x323e0678300880f 0x3fa3f4c30b0fd1 0x1caa648c2e10052) (w 0x542395c005019e 0x187c6034a8f951e 0x144c2fa4c078be2 0x308c10280e69927))))) (q (q (q (q (w 0x325e1608b59192b 0x32662da86290151 0x326e1b1821916b1 0x22ac45386151159) (w 0x3400881e08c2b 0x1f9264ec535000e 0x440ed4c9f8572 0x962650c1f7001a)) (q (w 0x11143154ca38532 0x1d4c1fa885e994b 0x26cc1398330994f 0xa741984ca98616) (w 0xc0c02b81509957 0x113c1e94cad81aa 0xd0c1a78b52995f 0x38402f4cb1868e))) (q (q (w 0x17e0b0815f01be 0x962659cc9f0fd1 0x27345004cb584b6 0xa9414149cd8136) (w 0x19f450042a58b92 0xc0c18b8c9e996f 0xae45e04cb9860a 0x16645c2859a9977)) (q (w 0xa9c1558c9e970b 0x32fe07f82e4997b 0xb8c660c0cf0609 0xa41714cc3857e) (w 0xb8a662c2c116b2 0xa41018cc7993e 0x332e64f82e09993 0x192a666c1c50561)))) (q (q (q (w 0x19a2667c573070e 0x2f4206bc52d01ae 0x14b6186823511e2 0x149a5e8c3f51401) (w 0xb3e5f48bd3059e 0x1b0a293c49b1959 0x2bd2656c009001e 0x8846024af58c4a)) (q (w 0x16e62dc8c9f19a3 0x30fa669c59d0b79 0xe0c3264025804a 0xdb41b54c3f870a) (w 0x3356015837286db 0x18aa66bc47b01fd 0x14266cc2c10572 0x173c2ce4cdb84ae))) (q (q (w 0x337e0e6833699bb 0x3386167825b17a5 0x96c2ca4ce3980a 0xa4c39c4ce5824a) (w 0x33a610582e099cf 0x327a675c2f70661 0x33b617182e5040a 0x2f52677c7111401)) (q (w 0x31141724bd5840a 0x327c11082190c9a 0x33c618083310666 0x3fa679c63b0f59) (w 0x33cc3db4cf58016 0xc2c5e7820519ef 0xfb432c4cf9861a 0x18cc3db43ed891a)))))) (q (q (q (q (q (w 0x13f448b8a4a99f7 0x33e667c82e0922f 0x33f63de86390f59 0x193267cccf90582) (w 0x34062b58cff886e 0x10de2b384371579 0x5b2681c0270f71 0x73419b8517043e)) (q (w 0x260e2e889828a2f 0x9542e985890485 0xc5618a83009a0b 0x1dcc00680110ebd) (w 0x6023afc773000e 0x293c334445f88be 0x3400386f6949f 0xb92683c8a10022))) (q (q (w 0x14fc5d54d0983fa 0x4c434b87170cfa 0x342e03c83f51202 0x3436008800703b9) (w 0x1f32687cc9d1845 0x215c008800d000e 0x17240ff82809a23 0x1dc0db41ff855a)) (q (w 0x6de40887ab175e 0x17bc2f985b30829 0x240fc8b8a9a27 0x38406f869c9a2b) (w 0x9c403980a702ba 0x1af435f86af0d1e 0x17d2039c28b05e6 0x2f741d685b3077e)))) (q (q (q (w 0x19843f085f4814f 0x13b42538663098e 0x1cc08e812710a2 0xcdc0dd87691a2a) (w 0x1f2c42b8743036e 0x1e2c183882910aa 0x240538211064a 0x7fc3fb8229002e)) (q (w 0x15ac5ee885b048a 0xc8c18f8d11055a 0x2c5200bc3111022 0x34540cc8269023a) (w 0x5c68981b70cda 0xd400e801f064a 0x80c11280310e86 0x7fc3fb88110452))) (q (q (w 0xc445ee885b048a 0x1f342b582ad060e 0x5e191831f1a22 0xc9400b890f036d) (w 0xc43a1801d003e 0x20441148203044a 0x216c12281ff0fee 0xab4183831117ba)) (q (w 0xc7c68887cd0ad6 0x1da43a181a90646 0x80c11280330062 0x15ac192878b0f9a) (w 0xc8c18f8d11055a 0xe4c3ff84fa802f 0x3e40e8403180f6 0x1e3a019cb8b05ca))))) (q (q (q (q (w 0x5fc4808035823e 0x199c2f4864880e7 0x7dc1b740a78662 0x4400680070552) (w 0x29c29d86270fca 0x29e19882a91552 0x3406fc00706dd 0x7dc0aec01101c3)) (q (w 0x4406f41998fca 0x18f4599800d0fca 0xc7c19180df83ee 0x47c3cb41b7814e) (w 0xbbc178822903ff 0xefe0398695125e 0x198e41186371039 0x10bc06d82b3077e))) (q (q (w 0x43c0228153174e 0x103424081bb021a 0x30fc3e2801b06be 0xffc317866d0b92) (w 0x295455085f5081e 0x198432f86190c4a 0xc1c00986490c9a 0x7bc19283230622)) (q (w 0x15ac19b819b17ba 0x36e0db82ad014e 0x22bc4488c0110dd 0x248413882290e9e) (w 0x198c03986970d5e 0x66c0a9805b002e 0x2a840228b7d01b6 0x2f74191824115be)))) (q (q (q (w 0x172400d8ba70142 0x30fc20a83cb0622 0x44411281f90bea 0x192432f8a550c9a) (w 0x29c19b832503a2 0x5e0db856b055a 0x5c471866d12a1 0x30fc56f8415069e)) (q (w 0x192432f8a550bea 0x15ac5be80db03de 0x5e05381b7055a 0x171c2f7865f0c91) (w 0x15ac15680a7002e 0x12c40184017836e 0x205c40a873f1022 0x21fa018c81f0f0e))) (q (q (w 0x160c09388850a42 0x1bbc340870505e6 0x12c427d40458df2 0xe4c43c4045808a) (w 0x1204326411190a6 0x197c31285f5187e 0xcdc00b81bb0c92 0x6dc2b582ad014e)) (q (w 0x30fc206835e802f 0x29c32f86250bea 0x6dc2b582ad03de 0x2f7441f864902a7) (w 0x6dc156856b002e 0xd609880348483 0x1121dfca7d036d 0x6c1c984630452))))))) (q (q (q (q (q (q (w 0x1f1c36687d70c9a 0xfac52887cd0faa 0xd3c33685c90b8e 0x17d40048345001e) (w 0x197c0a98a551542 0x5c12083bf0cc2 0x2f741928311060e 0xab405383370336)) (q (w 0x6dc2b58b7d01b6 0x193432f8c92802f 0x15ac19b80170c92 0x5e05381b7055a) (w 0x278a022c31105fd 0x1ec42f40a78b86 0x4400387d681b7 0x6ac39a4153801a))) (q (q (w 0x4c43c041b7835a 0x4843c34241824e 0x1e9c0778812877f 0x6943a443cb8ec6) (w 0x23d448043ff8346 0x3400a440d84da 0x54e4468152885f 0x1b1227dc96d04d9)) (q (w 0x22740068011000e 0x160e18f83328a43 0xf62317c0111775 0x1ee2330c26d124a) (w 0x198e114874f00ee 0xc2206c0770819 0x6b4279881107e6 0x237a018c7870e7e)))) (q (q (q (w 0xf7234eca63010a 0xcd2362c365010a 0x8d447847c5837a 0xf461e885c0846b) (w 0xa2413982690035 0x76a3f0c1f9044e 0xa416c841b191e 0x1ffe16a82e105c6)) (q (w 0x255c31c861d1129 0x2144d4495190ce 0x1006200836a92db 0x1c7a4f1c18b0665) (w 0xb3415b86170d6e 0x13f43098af2856f 0x14dc32346178cb2 0x16842bf46478a76))) (q (q (w 0xd141a889a48d6f 0x8cc478471f868e 0x163c12149a5861a 0xa9c19a452b8a56) (w 0x8ae115848e94ab 0x9a40f581f90701 0x260402c8227047e 0x99429285cb11d2)) (q (w 0x2a8603b817e94fb 0x7040ca4af38262 0x8a42064c9389d2 0x345603b87ac9a27) (w 0x345e0ca81351235 0x167227bc4f70135 0x2143d64d198752 0x3476214835e9a37))))) (q (q (q (q (w 0x21ca68fc0e902f9 0x21d447f86310a4a 0xb0c55b86109a43 0x13fc08e80b8956f) (w 0x349625784fe9a47 0x26c693c4bd0f19 0x5fa694c307061e 0x4d45084d2b810a)) (q (w 0x34b623d864a9423 0x1662697c11f0f19 0x4cc0c84d318736 0x29a421840f181e2) (w 0x262c1f641918c22 0xc8434c43ed8e52 0x34d60e183369a67 0x273269bc2d90655))) (q (q (w 0xa6434c4d3987f6 0x34ee69a8b35053a 0xcca699c31d1a65 0x24c40c14d3d8392) (w 0x34961fd8d249a7f 0x2f400c837b0ce1 0x19641dd8041087e 0x5fc0be84fd09fe)) (q (w 0x247c393816102be 0x1afc35c868f12a6 0xc2408f84bd05e2 0x4c42578b488033) (w 0x2f616889788083 0x27221ddc56317b9 0xb5c08a81130042 0x10fe30c866885af)))) (q (q (q (w 0xcda338c6230be1 0x159c5be468f8376 0x2f7619186989393 0x195a6a0c13105e1) (w 0x1d125a0c57f1682 0x12bc32c4d43838a 0x351e1498a009a8b 0x146428d84d3140d)) (q (w 0x146e18f8bdc89a7 0x19a25eec28904dd 0x170c2f84d49898e 0x1c445d54d4b8b4e) (w 0x2f8c19f85529a9b 0x354647a826c9a9f 0x354e257813107d9 0x354a6aac3930455))) (q (q (w 0x4a26abc1311282 0x2b8432b4d5981da 0x94412d85989ab7 0x357e52482e49abb) (w 0x2b8a6b0c22905dd 0x2c14170805117f6 0xb5456b4bfb8416 0x110c5294d638fe2)) (q (w 0x188430682e30926 0x1445fe4443857a 0x294e31888728927 0x25945be838702e9) (w 0x10fc1c384d482eb 0x333a5fec96516fa 0x2caa667cb810c4e 0x11f43264d658a4a)))))) (q (q (q (q (q (w 0x280c2f1447d8aca 0x359e04289009407 0x26fa4f8c39313e1 0x189c4df4d6983fa) (w 0x2bb657681809ad7 0x1afc357895304e2 0x15041374d6d8d7a 0x8a458a89049adf)) (q (w 0x7b416b82de962b 0x28e457942df85a2 0x15742f74d71895e 0x10c12780628abb) (w 0x196c07580ed077a 0x1ca4535816105e6 0x1bc447386910d02 0x10e08f83090df2))) (q (q (w 0xccc19b82ab1a65 0x157c1518aae80c7 0xcdc155851a849f 0x1ec13643bd8666) (w 0x18d431c88c69ae7 0x2ab655681729aeb 0x124a6bbc8df0a01 0x21826bcc0090412)) (q (w 0x13f427f846907e6 0xb8c17d82829af7 0x5f40bf80e900e2 0x23d41384d7d823a) (w 0x3a41138d7f8302 0xb84171830503f2 0x292c1f688949b03 0x53439489bb10f2)))) (q (q (q (w 0x3e40be87d70d2a 0x47444c82e301d2 0x1ca430b4a4b936e 0x185e46a86ef0d2a) (w 0x1dc5d384eb0e8d 0x36162b585f29b07 0x2a626c3c4330951 0x117653984fd08ba)) (q (w 0x117422a84591449 0x261422f83da88bb 0x117e37c86ef11ce 0x140422c845708a1) (w 0xa6c64f445188be 0x35f458281fd1ac6 0x1dc074801b05ca 0x4744da817f02fa))) (q (q (w 0x1b1c364429b8582 0x117e31d86391166 0x15724f7c09513dd 0x118c2444a258ad6) (w 0x19243268a738c26 0x1e04276878e9533 0x30226bec9fd097a 0xa1a604c25f04ae)) (q (w 0x262c58d40998132 0x180c2a8445588aa 0x18e43de4d8998ce 0x363621188c69b17) (w 0x35ec27e84690ea9 0x1e7461782069b1f 0x232c61682069b23 0x81e6c78d91097a))))) (q (q (q (q (w 0x1d42512c2ad1449 0x1f0e3e1874307e2 0x363e42c83f30e99 0x36465a1856b193d) (w 0x18e44424d938c9a 0x18e44604d958582 0x366631c87529b2f 0x34942318d931b2d)) (q (w 0x366e16089b509fa 0x19641fd830716b9 0x15646c886131b2e 0xb044da864d0c96) (w 0x1bc439486f30cfa 0x94450f4b5d9b36 0x365e64f8d9184b2 0x100c1728649043a))) (q (q (w 0x239c14d8b5d021a 0x36546cc8d9b0df2 0x72c0cd82c10572 0x106c0064b5d936a) (w 0xc0418581f68837 0x87420d815103b6 0x43407c864d0c96 0x70c17182e112ce)) (q (w 0x36564da89b70376 0x2d746cdc6391191 0x70c4dd8d950582 0x1f0c2318d9296bb) (w 0xb926c9c4ff09fa 0x192c324810d043a 0x33c418386590c26 0x6ec6c88c9f1522)))) (q (q (q (w 0x6a6cec9b5136e 0xcc400a8ba7177a 0xbe414d814d02fe 0x239c3948d9d023a) (w 0x66c6c986f90de2 0x26d44db81bb0396 0x1e6a14dc2b909d6 0xa6c25e8d938c72)) (q (w 0xb046cd82c10386 0x87420d845e8537 0x434326864b12aa 0xa6c17182e112ce) (w 0xa6e4da89b716ba 0x328c4d68c7b1791 0x117e03880770036 0x1d4c23481211795))) (q (q (w 0x2d763aa87370e8e 0x1a525e4c2c11ae9 0x221c090817d08aa 0x327222ac4690f3a) (w 0x6440ed8a33192e 0x2d725e5c2e10e3e 0x19645e5861508be 0x47418083070616)) (q (w 0x239c394818102fa 0x115427e86f90de2 0x115617180e912ce 0x311a30acbc91376) (w 0xc144d68ca90472 0x1c45d3811d0036 0x1be4473818102fa 0x3a44b382e1040e)))))))))) (q (q (w 0x48451d4b5d85c6 0x232c44484691477 0x13ac4dd86150f3e 0xb8c07480f916ba) (w 0x70c0cd829b1792 0xa6e4db81bb0396 0x1c2a30ac2c11b15 0xb8c18082ff01f2)) (q (w 0xa6c67c87a90c2a 0x230a14dc9b70376 0x13f41fd8b5d88d2 0x157c6c44c4789fe) (w 0x366e29286109b13 0x367616086391129 0x1934325821d0835 0x837))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,16980582641),(12,20771215915279992755492794126762762269),(13,1425454),(18,1171591),(19,1094503917570736158),(24,38884340952089902338810253204984905775),(25,554655776627145870452930461831),(26,981870484633411611),(27,7822338328240803946633),(32,309514329630138465305336471574),(33,480499473145944359174848778923432426545168),(34,139100771729578),(40,1071953480082833547),(46,8117504253868194504717),(47,25942769225118331704186684376394212782683042488326),(48,703177750965524787600633831443),(49,87971467501654),(53,111225787599529900205940815),(57,86446239585456102966550542),(58,12322888955985366491143),(63,940939013525403965817992208413),(65,34155069322960336895287313),(70,8191075032088662122631),(75,999887088878067859),(76,8781582520427289559175),(77,14020088508102268911676),(80,927837191354318991),(81,71939794188743398680805580),(83,1139543212648317098),(84,1139544862318100653),(87,4868328015542368800895770899456150),(90,62871522033746114272919691),(92,1589788262728417294),(94,132503299317935),(98,34156139369260888915304480),(101,123705729687688),(102,116560246309013),(106,103366643761299),(107,76473708765672976156090523),(108,134704335896755),(109,8929151935873978343439),(110,8458230324886023307713366859161626),(111,136901278662824),(112,68915929865480263269941394),(115,15705358563),(120,5903674262249740066958),(130,47525417885100442990887960881211252750),(132,1099011914909565140),(136,8265123242997524987979),(146,76171182144862937689718954),(148,123615100291544634567647238),(150,8412728729037172129949),(155,9335169527061703000269),(157,8966117539901095518355),(159,1121523315976560841),(167,837756402579759239),(169,1008905284121591904),(170,125903880405126),(174,8412589094907258699944),(182,995414275643351176),(183,133603280773274),(186,9335174031211019157681),(200,1094498968896159890),(204,125356406571176),(219,684626314707345437),(220,999886538719502471),(223,1013397337668722827),(227,1071984270166769703),(233,1324114368224616454),(235,34458075442046894512341010),(236,194621209362531),(237,873790146729820294),(238,873792345753075846),(239,873796743799586950),(240,124804368777350),(241,14905419600110310195234),(242,873791246241448070),(243,873793445264703622),(244,873797843311214726),(251,107214464712872),(253,12027736546106405347334),(255,8633778846316015902747),(259,7140032177226189398194071995605024),(263,1035927432044331142),(267,16308985879),(277,27808651491857247890653210),(278,10994736874783114616842),(280,999912927333761054),(282,1094503914685292717),(287,837765199746654346),(288,711654509138894875),(289,1053937981860438154),(290,1053944578930204810),(291,136905574113449),(294,12617752721),(295,9187564044322604458152),(300,12550799533),(333,5111756547286994776383318823542871),(338,1085463728873414798),(347,4427745561524495081490),(354,1094477525197996179),(355,1089973376486105234),(359,626472622208523650349258932396),(363,467996044942069503757403734160),(367,6973684499365963677840),(393,102816485187738),(394,1139513522210095258),(397,1589832797848731696),(414,282280555275775397087943393298),(415,16242262243),(420,34155991763778151360233489),(421,14499591248083033849922),(433,1094501165839007912),(436,932347939015483531),(437,936862535504150670),(438,7674777890850203615367),(439,873796194043773062),(441,113263121064070),(442,126457663250566),(446,1071983718934585510),(448,74962256325246109491724454),(459,12175328519691929477130),(462,1076488417939357864),(464,15772401871),(469,981897982156300426),(470,1053955576194228362),(471,1053962173263995018),(472,73148498426724169733521542),(476,13429788193594314203180),(477,9335137998015349260457),(478,139098959519830),(479,6862891406993494630427),(482,1085498367919128657),(484,76171219038350535755694252),(485,837756402310529047),(488,1135039063398908045),(489,623997044361407791259610415304),(491,1117015864567865390),(495,10551929440923711381518),(496,16174669984),(497,16175055023),(500,75264044999737504878420162),(502,1032515441575152628765896966170),(508,1139544858761240749),(510,128108608602279),(511,1008885483583037465),(512,7637875395503328469134),(513,1135041812513890484),(514,72845492303137862524829848),(515,136905372426419),(518,225322920576877649162462814225),(519,8892357587952331268290),(520,4624946526731039330177480918401192),(523,1080981022584717456),(524,1080987069898670224),(525,75264044959188613074313355),(526,1080987070167130256),(530,134156726722611),(531,616566986015765833424005963970),(533,9187550532427431878822),(535,564555065922452710034360025104),(536,119860996235410),(537,133055135768722),(538,1080992019110232231),(539,9298280542513239851177),(543,1139547611231649980),(545,1139544311354597557),(547,125909114495063),(552,29319661219454985995280398),(554,12656157512228745945405565541094810877696829353359444596228127),(558,29319845736439717038383130),(559,71939498824640135895851023),(562,34156139337730741036646417),(563,136904768463029),(566,136354475475033),(574,136904701452441),(577,136354476007576),(578,12148015261),(580,37783211944479808718872593),(581,76171219038350535755956427),(585,8781654588467090677926),(590,11745435808),(608,8412728729038447247554),(609,9187573055923462873301),(611,9335079443522806939842),(614,9335079445721964413122),(615,9335137999662871871633),(616,16308756627),(617,616563056637872157411526312093),(618,9335079443521531822237),(622,1135030266232520860),(623,12987016787981636993041),(624,76170628670473784838586524),(635,940872212958198065235281543201),(637,1589797059895312398),(641,2535581007247682056356713288040480),(651,1013431976445943961),(653,139100905865302),(655,8191286701821508370577),(656,1035926881885814886),(657,1058442130840871051),(659,547230857286301562250231775387),(660,16242229475),(661,1076485117055426698),(662,1139547060938694829),(686,5111783787106347393132571506639020),(688,70428415436174596618125454),(696,1117024664621465800),(697,1080992019110232232),(698,614091106047893552814687125672),(699,127005405601958),(703,13355929156955920621615),(704,1013397337601597575),(705,16980025504),(722,29319808829438021958082586),(724,15680241426590918377489),(728,927825092632322126),(731,16443154598),(732,76473302896780304889372851),(733,1135039063399415980),(734,1080994218401956012),(735,623997044324487282064988283088),(736,1135039063399170220),(754,12765628834750780792858),(778,842271547212881950),(779,86749614598901636551639072),(785,1585381974309830688),(788,9150688575525389566132),(789,1135041812513849524),(790,1135043461982617780),(791,8929251051358054056050),(803,16711983320),(807,16711950489),(816,24181431311148993462222862),(817,70727990267133884027461647),(824,871582634219252620298099064864),(825,2150183021712667094620374800023562),(826,14942159955973048975366),(827,15089733908562725388294),(828,12765561280206010277917),(829,1878104952422088730),(830,3481969),(831,1292559484488826894),(832,3547451),(833,3121439),(834,72846451619420630209118346),(835,3318029),(836,3514641),(837,3547409),(838,3416349),(839,11812462745),(840,3547421),(841,3023135),(844,98967590600790),(845,1950141653927059470),(846,279803768724178316658479456278),(847,3219811),(848,14647165200672710262850),(849,8228094636420488282251),(852,1657452763560935472),(853,3383599),(855,3481903),(857,1364652816480206896),(858,14942313105852063088706),(859,109412398870107956040917039),(860,3383611),(861,2744635),(864,3121467),(865,711649014735487006),(866,100949106358957323512569887),(867,15503401095),(868,1089951383434608754),(869,1080944184179867760),(870,702641815480746012),(871,15052993570294320398402),(874,3023183),(875,34155069322960886986653713),(876,10551947485558790660121),(877,3514703),(879,127005338452110),(880,3383639),(881,3383643),(882,2842911),(883,9187564044322335940742),(884,1121530462735163553),(886,1116972981198831736),(890,8744765618765524795548),(891,1053922586415644778),(893,122058408583335),(894,1085491219147604103),(897,116009685147786),(898,3383659),(899,3416427),(900,3481963),(901,873792346357121158),(905,8966189605742276329642),(906,711622073411420185),(907,24181431293125797785845777),(908,1139544861915447469),(910,75264598438093461590319316),(911,138555110088899),(912,26296350451642499535708185),(913,5132066196407620016681475903127746),(914,3579064710499651502097),(916,3416445),(917,8486304010308852867219),(921,8523395675534191083655),(925,14020088505352482938909),(928,133605831155925),(943,810742502202212376),(944,8892402596458196713614),(961,1292601820317450300),(962,119861331779730),(964,1878034033922162714),(977,11585118278274758623261),(993,1080977169931051089),(994,103365905473681),(995,837749804301860922),(996,1878135743177392220),(998,927821796849270862),(1000,16980418748),(1002,981864992377716826),(1003,1008886590141939808),(1004,122060556427459),(1006,1418702609883955260),(1008,166038135464103),(1010,1026919683100868776),(1012,1053945129290055854),(1014,8966171564951662182538),(1015,1135006073687965820),(1016,1121530463741853863),(1017,119861331779735),(1018,71939757254718455763255434),(1023,134703195054261),(1024,76171292834334579537576138),(1025,11812462737),(1029,8892402629995650326701),(1030,11142342353119804006414),(1051,8633918497494601515146),(1126,8264925050529462878257),(1127,417831),(1128,132506788806686),(1129,11142049619144025038865),(1130,3383583),(1131,9150666047626010296409),(1132,6420237140058287759494),(1133,1094503917638443206),(1134,2892063),(1135,1589788262728384526),(1136,8855473062466563088465),(1137,134706416476306),(1138,9039913523944877555868),(1139,3547423),(1140,1094504467595583690),(1141,16308986006),(1142,11745304711),(1143,309519165923712734181814820878),(1144,133603280773290),(1145,8855419025868775497821),(1146,2482463),(1147,1458199),(1148,130857723322563),(1149,12987016787981636935697),(1150,1884281),(1151,2031846),(1152,10551947470165694996494),(1153,94905289007702009469853725),(1154,11142315338119512449038),(1155,747772005199160331514836926478),(1156,8965991420966902775942),(1157,1364608281359892494),(1158,8634085116382599127127),(1159,123705729663118),(1160,1139543212648366288),(1161,1071984270166999215),(1162,103914385932346),(1163,309521584070576447957808676896),(1164,999887088878043289),(1165,80273610948694),(1166,76168193357941247314985006),(1167,3514721),(1168,3481935),(1169,16174620832),(1170,2744623),(1171,1292586425543950368),(1172,707150362641645626),(1173,2892123),(1174,10551947455322220896270),(1175,3416379),(1176,2580767),(1177,4612172457219889520669),(1178,1134987379708313724),(1179,9298010295745849467036),(1180,1135009372759654556),(1181,1589832798117167152),(1182,8191345281055478882458),(1183,1914056233065955342),(1184,1414228693312036890),(1185,16980418780),(1186,16913465468),(1187,122056529404051),(1188,127558852591791),(1189,3547439),(1190,8781442908839042203787),(1191,103365838479520),(1192,134705208270944),(1193,3514655),(1194,1121529912374952103),(1195,16644833376),(1196,8191286701821508403339),(1197,1040456870933176495),(1198,16644522042),(1199,16644292638),(1200,8191142586633432547467),(1201,8191075032088930623635),(1202,139104933011672),(1203,12550815917),(1204,87421443276936),(1205,103366643826827),(1206,23878056036510077672480790),(1207,1589797059895279630),(1208,240188175866910160218164035598),(1209,67706745750898610778406958),(1210,8191196638075298168971),(1211,15101190319),(1212,16174776495),(1213,2535581007247682056356711945732113),(1214,1139547611231699122),(1215,111230030526305587991805976),(1216,1094504467595583658),(1217,15503990991),(1218,3383631),(1219,2892111),(1220,29319698112943135964528654),(1221,3416411),(1222,2744607),(1223,4827763193918320733557128795766928),(1224,1121524407836917846),(1225,5829873742162616893457),(1226,12685058214),(1227,132503769030816),(1228,139104395567264),(1229,2031845),(1230,16979976365),(1231,130857387450534),(1232,783706608773414958),(1233,8265123215508995563547),(1234,133603213549707),(1235,1053958323832209555),(1236,14508844000472858901004302),(1237,1035923583082487942),(1238,130853629141134),(1239,1982567),(1240,8486340030308973068315),(1241,12550840490),(1242,2040037),(1243,12550611091),(1244,1085498366644265136),(1245,1135030266030686301),(1246,1071985917487980717),(1247,133053390684326),(1248,94905289007684416478355482),(1249,15772401839),(1250,1414234190802927642),(1251,1135037413930401964),(1252,1139547611231740073),(1253,1121528814205984976),(1254,37783101309053563100954672),(1255,1711502556964683836),(1256,1071952929991278727),(1257,309519165923766777377276010522),(1258,2580783),(1259,9297996781648163995804),(1260,76171218804133664291889308),(1261,1135039609732145308),(1262,9150422825756194070571),(1263,596759038729692485308101558416),(1264,106391412666798571898282014),(1265,122608164266135),(1266,1139544862318485724),(1267,999893136259145867),(1268,1139531664621740211),(1269,139104060407989),(1270,1071960626908471438),(1271,932341341543014539),(1272,109411771653779054783848495),(1273,626471110534659224960098320523),(1274,139102986403949),(1275,1950091627960090666),(1276,1085497268072218825),(1277,139100771664026),(1278,1134992874514653275),(1279,122060489121946),(1280,13577366650333239574576),(1281,13577925153312284999728),(1282,8191291231262544814215),(1283,9187505493132019597506),(1284,136903694622889),(1285,1058442130840731787),(1286,1288112508703596558),(1287,119310837670022),(1288,8191075032089131884683),(1289,11946827945),(1290,4503239689706928515274841466798220),(1291,71939794188743396533059756),(1292,16175055055),(1293,9297996781647895462044),(1294,1417376),(1295,102815948423322),(1296,8633787863964255625246),(1297,8855486591412219412624),(1298,623997044324505294811948220585),(1299,981870486445580315),(1300,1292566082363998234),(1301,123705729695894),(1302,134156727894203),(1303,851272699154243614),(1304,8966135555399117086874),(1305,1094503914617913483),(1306,12986944727638752886809),(1307,1139544861244612796),(1308,1292586425544015904),(1309,240188176272918665578061996054),(1310,70730351788228314701971594),(1311,6973675491067398676618),(1312,10551929440923711389721),(1313,133605831098555),(1314,12147933331),(1315,27808651491856696322809878),(1316,1360178899908419598),(1317,2810198819089934733362765990261292598519136287),(1318,102816350994587),(1319,139104597278893),(1320,70730351792736862400528588),(1321,16241336406),(1322,103365704155281),(1323,1657454962584191024),(1324,9187564047074940551344),(1325,12550668445),(1326,10551947470165694996502),(1327,12617752729),(1328,1589864679927570446),(1329,12987016787981905813536),(1330,1292586425275514912),(1331,29319698112917294823981070),(1332,133605831123122),(1333,10551803340134145040406),(1334,5756068777307792465944),(1335,12765709902292852490266),(1336,8781650092566124912779),(1337,74054712901327310658183185),(1338,986376289995956366),(1339,75263601827462591728287792),(1340,29319698112917294823981078),(1341,13577312604388730871887),(1342,50183387480173683166177222504774762543),(1343,73451025250241279394693320),(1344,11342708881),(1345,716157013214765195),(1346,1035925232752582790),(1347,16979853469),(1348,8301759999580858105990),(1349,34155991687194967395319822),(1350,1728659),(1351,8043582143742925299850),(1352,11342651527),(1353,12550643865),(1354,1458311),(1355,16979828889),(1356,75264192123264151119437841),(1357,11812413585),(1358,136905506881749),(1359,8265136760399987286172),(1360,10551749296938616569873),(1361,23879015370781403396653070),(1362,15101034649),(1363,1139544311555596466),(1364,16174776489),(1365,1121527164602957993),(1366,4807475826508591366795195292188810),(1367,126455783997608),(1368,16175161566),(1369,136905573966035),(1370,16174547089),(1371,16309305491),(1372,15772475614),(1373,15503966415),(1374,136904701575337),(1375,37783212016548400826384464),(1376,3724635548803174591655555377533704620600590366),(1377,136905506963637),(1378,71939646596776409689555138),(1379,1540145),(1380,1121530463808970968),(1381,1139547611231781084),(1382,1085466478122352670),(1383,11584965138294637936671),(1384,13577925168710481223788),(1385,1058469622188753101),(1386,1085496717980950733),(1387,623997044361407791260415459495),(1388,417815),(1389,15637749920),(1390,136905506832565),(1391,8265082710607321956496),(1392,16711065705),(1393,873796744135131270),(1394,12765561280205473407007),(1395,76171514199768713148104873),(1396,240188175867049786649616834577),(1397,136905506881717),(1398,1288050936052441102),(1399,9187577552375861838018),(1400,599230082477696399194557923467),(1401,86441553675605619815735313),(1402,139104932831445),(1403,626472924476854024459007885506),(1404,8855491124152126521518),(1405,129203220455454),(1406,76473561164708137047490754),(1407,10551893412126692425745),(1408,139104060407995),(1409,16175128798),(1410,15503581334),(1411,1080959579356135568),(1412,76171219038350535755956428),(1413,39549157744366023161490262293113553030),(1414,132503701921952),(1415,67103500276667713489895563),(1416,1914091971287842864),(1417,104576695564619044209549341),(1418,32340979549718945017839630),(1419,15772426447),(1420,1008928376214077536),(1421,12765709898993713274909),(1422,1139543212648267957),(1423,1364623676401926186),(1424,8191340745017036750987),(1425,15503532182),(1426,76473561110659443088392348),(1427,1085498367919333552),(1428,1085495069048963217),(1429,139104530219189),(1430,8043492053604476100638),(1431,309519165923789295375412863002),(1432,6862837375892594237487),(1433,1876088),(1434,12147990681),(1435,16174522513),(1436,37783211944482009621430304),(1437,1540129),(1438,1504313881341321230),(1439,1139540460714762419),(1440,63145672633752686771464434882573721647),(1441,16174768301),(1442,1139531665762771131),(1443,126454441336862),(1444,29319845686869884500394006),(1445,1058449279075721355),(1446,8929224051753676865738),(1447,596756016009306079611418329248),(1448,1508732266602610702),(1449,623994324130717185556325417147),(1450,129205167038618),(1451,9298244509318174679241),(1452,16308986022),(1453,2170443156859309796560849382588430),(1454,9150665986049667965015),(1455,12987070831176628568093),(1456,15973703839),(1457,16241770542),(1458,37782916796570231252451357),(1459,11142189231282564939793),(1460,8855139785649448001595),(1461,136905372786904),(1462,134706416558269),(1463,71939646596776410427801794),(1464,9187505488733100589209),(1465,623992812530662258855233314955),(1466,18136064235225958058344462),(1467,1071984816164249742),(1468,9298280542512233480372),(1469,9335124487215729164461),(1470,139104933011688),(1471,616566986126441793166587314370),(1472,139104932921525),(1473,1139539913106481325),(1474,1090000867967975594),(1475,1135041812513849533),(1476,136905372663977),(1477,106663769268362),(1478,139104932790453),(1479,139104597016685),(1480,87421308977238),(1481,8781690634855624401031),(1482,15975150616248928559146),(1483,119310837670039),(1484,9003020029747459407968),(1485,1360184405452513322),(1486,76170812975762943304261788),(1487,1139531665762648237),(1488,14020088509751939129404),(1489,8191075032089131860107),(1490,711647911263723535),(1491,927828394320977935),(1492,12322888959833724805134),(1493,13577312602188029493265),(1494,34155733468823776722681870),(1495,7600896314770914394139),(1496,8855274911783164182555),(1497,12987070831177165439005),(1498,1080994218401956011),(1499,12322934001327489499150),(1500,1089968428347703312),(1501,8929034874177625145458),(1502,1026919682966675591),(1503,8929034876926873976946),(1504,68915929865480813361356946),(1505,579413066993516285054074077322),(1506,589330187833995492820373520522),(1507,837768498281513018),(1508,136351992668247),(1509,343045836853340635631549657714880492486790),(1510,846779545692659851),(1511,810742502202261534),(1512,111225787599529898527817745),(1513,9335169527061367193780),(1514,8781690634858308903046),(1515,8966189605742343676070),(1516,596759038582136557562832109744),(1517,15503966383),(1518,1360184397399375886),(1519,12986944725439192760337),(1520,986391685037899935),(1521,1058473471284658342),(1522,846779545893945483),(1523,131407076417707),(1524,9335151511563211866284),(1525,8929278042715825545322),(1526,8191201148272062488715),(1527,16175194339),(1528,1139547611231781052),(1529,12550840480),(1530,1013432525933666450),(1531,878300895263449260),(1532,36574175493945280184918033),(1533,1071983717927747759),(1534,76473745663674069454127261),(1535,127558382452825),(1536,100949106403997718168330257),(1537,134705611301043),(1538,16980074672),(1539,344406467860582930799628387324907956338844),(1540,1121528813870096557),(1541,579423948580465087757011222722),(1542,7490215850328657715346),(1543,139104395681961),(1544,136904567423128),(1545,58639839069350577686372486),(1546,133051511005214),(1547,76170591776981236353024093),(1548,279803768576604364068803043354),(1549,11342651537),(1550,15772377295),(1551,1053963822531436699),(1552,9298167905236373741599),(1553,9298276039463032750258),(1554,15436562490),(1555,1932097572630626336),(1556,15827869418528436387869),(1557,16980025520),(1558,9298086833846011830353),(1559,7600761199081552486428),(1560,801727605292286086),(1561,12148007059),(1562,12685058198),(1563,8781708650907428405454),(1564,623989485401600664824447459360),(1565,599232499111751435999570624679),(1566,132507124932784),(1567,16711819465),(1568,13023964328121953124412),(1569,1121530463741403303),(1570,8006612094401505280134),(1571,871584749912597875665628561425),(1572,68915413320611904489668742),(1573,711652314142883979),(1574,1121530463741403286),(1575,725166407867940880),(1576,711652314142883983),(1577,1026915284316053651),(1578,9298276032309361516649),(1579,8043428987816261165072),(1580,73450951463264431780536494),(1581,16979845277),(1582,8929296117045168758982),(1583,9003105614086855344295),(1584,1089973376486088873),(1585,12148007069),(1586,62871522033747764010164363),(1587,136905574195431),(1588,1121530463808897201),(1589,8265069165717538734161),(1590,12148064403),(1591,136904768397462),(1592,756692708932952094),(1593,9002722738840839970846),(1594,114852565094406981989916701),(1595,16308936870),(1596,9335151503316136460449),(1597,8781677098768713244814),(1598,8486529193589360418918),(1599,1116991675178483832),(1600,309519165923789311318398599185),(1601,107212182732886),(1602,16242180192),(1603,13355924648408021327914),(1604,8043492070650799120522),(1605,1049431082355728518),(1606,1013430877135913114),(1607,846779546229465235),(1608,801727605292327058),(1609,123705729695886),(1610,623996742166819326661630435495),(1611,76171477315285562806403241),(1612,76473708765689468830515373),(1613,1094501165839032494),(1614,124806650757288),(1615,1026923531391565992),(1616,8412526040113757872262),(1617,12550791341),(1618,1135041812513841332),(1619,8929151952371149840465),(1620,102816485335207),(1621,12617900201),(1622,107212988104734),(1623,5111783788315420822729688700616904),(1624,9298240007917838819515),(1625,70730573005026066074796200),(1626,15906332845),(1627,15680295474736128458800),(1628,8412557564211637756058),(1629,68915929897006010752950418),(1630,1026923531391606929),(1631,747684409763840134),(1632,842270998262898835),(1633,12550750355),(1634,16308985991),(1635,1026923530921771158),(1636,1026923530921762951),(1637,1026923530921771174),(1638,72542080108000748101705885),(1639,9335174029561080225960),(1640,139103858811049),(1641,594283158688024219005331275946),(1642,113263121064087),(1643,75263934283211826116313222),(1644,1135041810500378803),(1645,8781501455634198216843),(1646,1058470170803429546),(1647,15100936345),(1648,626472622208523650349258932401),(1649,626472622208523650349258989748),(1650,76171182144862937689759914),(1651,5829819707764255350814),(1652,15503605935),(1653,102816351125675),(1654,1040456870798917782),(1655,15200680128819680116784),(1656,5050884548793593447845365816639622),(1657,10604044318),(1658,711652314142826630),(1659,15436333086),(1660,103916399476766),(1661,126454441386014),(1662,16241639454),(1663,1135044011537268916),(1664,9298280542513910939817),(1665,1094501713648107550),(1666,1076490618572988554),(1667,1053941280395296874),(1668,11745435798),(1669,2292167328366708793777896890294289),(1670,68915929865476964667949194),(1671,76171477315255875388407976),(1672,927840490828922958),(1673,264946673646399610962649014289),(1674,711616023278788623),(1675,549693740342265188077213368406),(1676,8781708649257690808459),(1677,711616025426518031),(1678,73450656243290664481652930),(1679,1288112508703596570),(1680,136355214286934),(1681,46849454592792328503812110),(1682,106390084321065885076029457),(1683,702630267856855126),(1684,940891558501511095802221305942),(1685,10551893420373096783898),(1686,136905574064281),(1687,702608824829468699),(1688,8781713157804315484330),(1689,103915124400214),(1690,11812446361),(1691,9298262498974652268700),(1692,309519165923789313518227292177),(1693,96217804775510),(1694,15101034653),(1695,1418650926796947470),(1696,11584965138844997795871),(1697,88521222832144),(1698,14020088509750865256508),(1699,111225787599529898594918417),(1700,76473561128674390548431036),(1701,1139543212648169648),(1702,15200626080674470035473),(1703,1089998668676251814),(1704,1292559484488859662),(1705,8458366497383650357368226083987487),(1706,264946977058585754074440089626),(1707,8458542304514273450104985848602655),(1708,1012654901588333646378166329367),(1709,14020646961053199835196),(1710,1071985917487882413),(1711,1360169554059583502),(1712,11585037196439035723823),(1713,623997044361407791260415451303),(1714,1139544312159985845),(1715,86441553765684210439553055),(1716,1089973376486072489),(1717,9335174032310664642726),(1718,11621660458711395852302),(1719,11142306355109513519118),(1720,2535541388330389455694742132350993),(1721,11142189231282564972561),(1722,16644980823),(1723,29319698112917294823948302),(1724,1071979318673268871),(1725,871584748658219278653379051537),(1726,76170554586208780323364894),(1727,14206428078128464511811598),(1728,56523849801454337803935758),(1729,67403444263210696227151887),(1730,9187564047073396785321),(1731,73148129640482377456369810),(1732,75264598474128856551153830),(1733,133051510874142),(1734,9150674997646566547539),(1735,8486430094601315164241),(1736,12550774938),(1737,133051376656412),(1738,9187460436242407366809),(1739,1026923531391533210),(1740,133050571350032),(1741,1094503917571162290),(1742,1008909132881461335)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1314897,get4 s1314897 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1314897 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x117c1828d8112e5 0xc2c183888d1496 0xb8c07c87d712d6 0x1f5c20d8897136e) (w 0xb844b3810d01f2 0x1ec44db8d9d05c6 0x6ec14d888d0e92 0xa6e0cd81c30396)) (q (w 0x221a20dc5670aa9 0x13f46bd846909d6 0x113e2278cd888bf 0x21424b9cc0110fd) (w 0x13f428084af07e6 0x35ee1c384809497 0x360632586490892 0x367e4418c6710fd))) (q (q (w 0x368642d8bad1171 0x3bc6d1c0850301 0x7dc0068d0c9b4b 0x10fc37a8bf09a1b) (w 0x2dc42d68d308deb 0x4242b3834701ce 0x13ac336861916fa 0x542698c9b508ee)) (q (w 0x22f26d3c011001a 0x28ea6d4c8c30b4e 0x25ac1214a3b8962 0x229c3174dab85fe) (w 0x327468685948c5f 0xd1468e4dad8cda 0x15b42b180e70c12 0x19b41d485988adb)))) (q (q (q (w 0xd7426d89429b5f 0x8f41674db186b6 0xc6c5314db38606 0x12bc441431b87e2) (w 0x12bc3a34db5918a 0x114c0664db78eae 0x1a6e34d86f89b73 0x220a596cb2d0f81)) (q (w 0xc126ddc7990242 0x13fa6d3cd0d1b4e 0x7e44b84dbd895a 0x36fe08e816e92e3) (w 0x11726e0c8e71259 0x1d1c6db8dc38262 0xacc47b8a6a9b8b 0x15641a44dc78c2e))) (q (q (w 0x25945be84631b93 0x9bc4ea82f09b97 0x373610289be93ab 0x373e42e8d4b10b5) (w 0x2a5408686e70c99 0x2b7a6e8c2e305c2 0x169c2cc8d4b164e 0x25ac0f04dd38cda)) (q (w 0x37561608cc50322 0x153a6ebc20516b1 0x17721a0c3470682 0x13d4501454f8cfa) (w 0x11dc37a4a0388c6 0x7840c846f592ca 0x11720f0c2c1198a 0x3766442879b0242))))) (q (q (q (q (w 0x2aba6edc31917c9 0x140a84ddd993e 0x294c43a4ddf8006 0x44c22680cc94a7) (w 0x3e454a80cd8232 0x327c18a402f805e 0x1f946d34113801a 0x5340a587cc862b)) (q (w 0xc5e18b8be48f9b 0x10be0038011085d 0x1f925f2c4bd0f35 0x840664da785aa) (w 0x8607c8a9505ca 0x3365938adf0be1 0xd0c1a784e30951 0x2e7a6f0c34506a2))) (q (q (w 0x26fa194c32909ae 0x2e7e3268965043a 0xdba070c7e501c1 0x86c172436f83be) (w 0x378e2588dc28437 0x232c6f2c4af1b85 0x277445e4de7910e 0x37ae318885e9bd3)) (q (w 0xcee19c833b1545 0x1f5a267c66d099d 0x225436382c112d6 0x26dc31d8639111e) (w 0x25ac54a81dc8d8f 0x3cc0c84ded85fe 0x233c1384def85c6 0x14945ea48cf85de)))) (q (q (q (w 0x181c2544bd58cda 0xb8457183a90b3a 0x192a6f8c66d05ca 0x13bc3d74df399b2) (w 0x13b44284df589d6 0x1fd26fbcdf50f56 0x2cfc5e947f58cda 0x37b416087bc967f)) (q (w 0x37e63d687a90c72 0x21726bacd7514a5 0x1fd26fdc85b0b42 0x1c443544dfd993a) (w 0x34340068dfc8d53 0x1b326fec4ed09de 0x37fe00680070022 0x26bc43686391165))) (q (q (w 0x364e6c9878c9c03 0x18e43db89c90f79 0x1eb44af8bcf0c76 0x3816265866a9c07) (w 0x3400380110d95 0x382660187f09c0f 0x382e45f84af1101 0x19b42ca8253142d)) (q (w 0x383e093879c9c1b 0xd1c00783430d09 0x11dc2a381088d0b 0x19aa708c64b0c92) (w 0x19b470685930782 0x38564dd865a9c27 0x28a10dc21b0231 0xd7a051c66d1c26)))))) (q (q (q (q (q (w 0x18743244e138ade 0x383424a866a9c2f 0x2b3a70cc66d0b26 0x16cc4e54acf8452) (w 0x28e70c80a28b67 0x343270dc4db0cd5 0x2ea43db4e1d84a2 0x29844fd4e1f8f56)) (q (w 0x2986256849709fa 0x1f4416782ad0fc9 0xc8c64c42cf8622 0x7c416a8daa9c43) (w 0x192423b8403170e 0x47c0bf4b878c9a 0x2f1a712c1a11c47 0x297c19b82570556))) (q (q (w 0x1baa713c1c3166a 0x48436b4dc19b82 0x440c84e298726 0x2bcc3a74e2b8fca) (w 0x1d0a716c81f0f72 0x3892717c7ab15e6 0x216c3dc8797010a 0x6840394e25903e)) (q (w 0x21443d7878f010a 0x300439f4e31902a 0xc7c64e4c01903a 0x249c4964e338646) (w 0x178c3a84e358962 0x6840d387369c6f 0xc8c18f8c7e9c73 0x7c418f8be89c77)))) (q (q (q (w 0xaa43f28daa9c7b 0x387c3d64e3f855a 0x239c4c2817f1c83 0x1eea721c6f90dde) (w 0x9bc0bf8ce799ce 0x642722c94b11ce 0x13b47154e478fca 0xb4416c860a9c57)) (q (w 0x1e7448188869c93 0x392e41288bd1196 0x1e743df811f1381 0x38c2726c8251196) (w 0x157c0e34e31925a 0x2044482885a838f 0x308661087c09c9f 0x394641082291171))) (q (q (w 0x1d3c3ab88ef0ea1 0x24043e04e538e7e 0x10545844e55904e 0xd5c1ad85371613) (w 0x38ae64e8e2a9caf 0x1a62687c7e51a1d 0x39663368ae704b2 0x23ba72dc71b1401)) (q (w 0x214c3a48c6b00f6 0x397e15381529cbb 0x1e4a6e0cdc11625 0x3cc5e780e1023e) (w 0xbbc15982e301ee 0xb92730c1f705e6 0x7e45e78e6381ee 0x1abc1368269010a))))) (q (q (q (q (w 0x2f1c1148e610d7a 0x160c54b8d111a0e 0xa241998323060e 0x47c3924e61866e) (w 0x1d3c437879708d2 0x207c42d88bd0f72 0x8a458f89049ccb 0x2e9c7328b1f92ba)) (q (w 0x26fc07b82b316fa 0x88410c82e505c2 0xc1c1448e611502 0x2a5c19983370b06) (w 0x158c08582249ccf 0x23fa734c2051646 0x6647348e6b802e 0x30f41988323063e))) (q (q (w 0x39b600d8e670cda 0x35d431084430cd1 0x39be4cd81988887 0xaa41568e718886) (w 0x399c00b8e6d065a 0x280c5314e6d8036 0x2354392867d0dde 0x3994149811f0d2e)) (q (w 0x1ee43a787971c4a 0x1c9640f885b1172 0x2ec45db838f0951 0x2db406c811d175e) (w 0x1fc472189850c32 0x2c8c17182e50dde 0x118c086850109e2 0x66c4da8199173e)))) (q (q (q (w 0x60449882ee9ce7 0xb8407482b31ceb 0x257c0cc82051646 0x257447f82291336) (w 0xc1c0cd87250036 0x1f0c191831f1ce6 0x6ec0e58ba71cda 0x39ce54b801b1cce)) (q (w 0x27de37c822913ed 0x39de0f681f10561 0x2fa4158861918c1 0x25c44df4e799cee) (w 0x96c3358bf1095a 0x39dc144801b1cf2 0x47c22c878c92e3 0x247c0bf81810a02))) (q (q (w 0x257c48286b112a6 0x1c9422cc01b12ba 0xcc44b88289152e 0x2e9c73687c31ce6) (w 0x399c0cd81cb0376 0x36f433547258036 0x1ac412d891f12e3 0x399e48589049b7b)) (q (w 0x185a736c1cb1569 0x1e5c7128e65097a 0x35b44684e65917e 0x1e9a6b6c22905de) (w 0x35b4408881308a2 0x17bc1f58d6d8036 0xb440cc825f0be2 0x30f46e88ae70566))))))) (q (q (q (q (q (q (w 0xc1c7328ba70cda 0x66c0e181bb0662 0x1c9400d8e6d066e 0x26542a38e4895cf) (w 0x19b461e83c90332 0xb842a38c228793 0x39cc1598d6c9ce7 0x97c2f885ef07d6)) (q (w 0x35d473483c903e2 0xc1c0cd866d11fe 0x66c3928e6515ce 0x2e9c19883070386) (w 0x6c73683370376 0x35b63368e5695cf 0x264e71c89930e71 0x319c4c989a912bd))) (q (q (w 0x3a407b8aaf174e 0xb7c16c82d103f2 0xa2400d832d132a 0x39b46b68199166a) (w 0x2b9c15682a90e4a 0x1e5c1848e649caf 0x3802732c81f117e 0xb5415e8e7998ce)) (q (w 0x283273ecdd11cf7 0xaf435882e312a6 0x25746ba895f120a 0x2e9c0cd8e651cfa) (w 0x395c19981bb0036 0xab46b68199166a 0x39b457382890552 0xfc472d4a0d8e4a)))) (q (q (q (w 0x1fbc11488a5172a 0x389c0cc8d111a0e 0x95c1838a81166a 0x72c19b82890666) (w 0x1e5c0d0896c95cf 0x1e9a713c85b0f72 0x1f0272bc811010a 0x2ec40bc83f11402)) (q (w 0x1ab449782f3175e 0x8a45ca82690e36 0xfc450041799cae 0x1e9a72dcbaf1762) (w 0x308472d8b150306 0x1ac435589530e22 0x1f020bcc17904de 0xbcc5d78e5b010a))) (q (q (w 0x9a438d86ad125e 0x308672b8229172a 0x1f043888e5b1629 0x9bc4d486ab0f4e) (w 0x3dc71381791842 0x26540fc8c3501d2 0x95c1448ae70656 0x72c1998337060e)) (q (w 0x5e650687250036 0x1ee443781a708a1 0x23bc3dd4ae790b6 0x35da610c7a70f82) (w 0x19342318c21034e 0x2e9c7298ae7163e 0xb8407480f70566 0xa24110821905ca))))) (q (q (q (q (w 0x297c19b8b07060e 0x2b9e3e1801b0386 0x2c1c58fc21905c9 0x389e0dd80f7066e) (w 0x1a544978229119d 0x204a467c6970d5e 0x604467881108a2 0x8a45ba4e7d81d2)) (q (w 0x2cc6598882096eb 0xb9415981f916ea 0x1f0c6738e7d05c6 0x33bc4104e7f974e) (w 0x9bc5ba86ab104e 0xb8c17282b303f2 0x1f0c73f8c211cfa 0x2eac4104cef974e))) (q (q (w 0x15644828e4f1cfb 0x1a5c326867d0d5e 0x3a4086818108b2 0xa246108e530666) (w 0x2e9c67783070662 0x2b9c71389931cca 0x1c9450681790f86 0x56c3cf44598036)) (q (w 0x1c44055817f1cb6 0x1ac4355868912a6 0x116417281f904de 0xcc41448e531842) (w 0x264c7328cef060e 0x1f0c5738e27174e 0x6c3928a0d02f2 0x38fc15c8daa82b7)))) (q (q (q (w 0xc4460287d10552 0x66464b8d7482f3 0xcc414d830b1cb2 0x35b4336833704b2) (w 0x1fa40cc44599cda 0x116415482ad193e 0x56c73681791ada 0x5346ed8cf088b3)) (q (w 0x6ec3e880f915c6 0x26dc1888ded0666 0x1a241608ce08d13 0x301418889b71bda) (w 0x32b4228882a8d13 0x26dc2788689105e 0x6ec5d387c30336 0x1c9618883330396))) (q (q (w 0x12b43d58a630f75 0x247c08e8b0102fe 0x1ac46c8825b12a6 0x7e410c826f193e) (w 0x2e9c39282e305ca 0x66c0e581bb1cee 0x30143e883330512 0x11640ad801b0622)) (q (w 0x32f454181548e4b 0xcdc01082e305f2 0x6ec07b8e270666 0x2732506ca93136e) (w 0x1e4c45284bd07e2 0x6643f78d071a22 0xcdc183830d0512 0x72c5408bf30666)))))) (q (q (q (q (q (w 0x12f434e4a839526 0x21c443b878d109e 0x18dc4574ae781d2 0x228445d8ced1843) (w 0x21c414987449143 0x21741498742992f 0x21c46948876995b 0x325c13786ad0e52)) (q (w 0xb9416081f91142 0xa6c67c8ae705c6 0x19b419b82590662 0x2a4c5418993174e) (w 0x2e1c5e48ae69143 0x8645ac82e505c2 0xc3467c82b10442 0x22845498a831326))) (q (q (w 0x56c22c8725141a 0x2b9c3d64b878036 0x5fc6be87c0992f 0x254c48f811d09fe) (w 0x9bc15886b11b22 0x325c17281f90432 0xa245c383330536 0x1f0c5d389931142)) (q (w 0x11643928a0d1506 0x6c336815b1526 0xc1c563890482b7 0x1a5c46786af08b3) (w 0x1ec408f8afe8e4b 0x66c0e181bb0f22 0x3dc08f87b09143 0x54c59a82df0f22)))) (q (q (q (w 0x95c14482ad162a 0x22841998337060e 0x39b43a4807b0e4a 0xcdc14d88669507) (w 0x54a677c66d170f 0x33bc15482ad1966 0x6c541881702f2 0x22820bcc891111a)) (q (w 0xc1c3a48ba7119e 0xcdc19881cb0376 0x17e444a48cf90a6 0x1cc42bf8b410cae) (w 0x22645ca85a10e1a 0x54c730830705a2 0x72c54082a70666 0x205c46782890452))) (q (q (w 0x47c4e245f99122 0x1ab43c88333125e 0x1c944828a971142 0x397403d87b11132) (w 0xa242fc87491c4e 0x224440b8229119e 0x6c42981791126 0x30145c345f982b6)) (q (w 0x2fcc0a9470d8cda 0x233e0e58a81054e 0x2c1c10c8d9d05c1 0x125c58049c5919e) (w 0x8640a98d9104b6 0x271414d868905ca 0x67c714887910ce 0x1c3446787491cee))))) (q (q (q (q (w 0x2a4c50687910f62 0x22440bc88930bf2 0x19b40ad883510a6 0x5e610c819882b7) (w 0x327424bc5391c19 0x14e468645f99bfa 0x19b464e8e0d024a 0x1c361f88e348d13)) (q (w 0x12a2467c1a114d5 0x279409b80550c02 0x94c2638415047e 0x352c1988b270b22) (w 0x5c342866d1ba6 0x4de2d380a30a6a 0x19b42d580cd1379 0x16ae1498baa819b))) (q (q (w 0x177a300ce310f0d 0x14e450b45df8ab2 0x27163368c9d1bfa 0x2836336882f1449) (w 0x2fcc6fe8c9d186d 0x2a0e33681bb09da 0x1d2a5a0c8dd040d 0xc341994b87834e)) (q (w 0x2a0e0dd8a83186f 0x27d2659c4bd14c5 0x1eb4234846514c2 0x29863dd87bf0e72) (w 0xb8c12b82d10bf1 0x6ec07b83370666 0x30f4066819899df 0x125c3f240cd8cda)))) (q (q (q (w 0xb440668257193a 0x33c67248d74892f 0x33c667885251ae9 0x33c25a0cb410301) (w 0x2abc19b80cd1ba2 0x3360ad8e6d092e 0x2cd45178b8701c1 0x9c6c540e19326)) (q (w 0x33c64d48b878f5a 0x26f47368ba701c2 0x67c3c840e18cda 0x54c3a4896d166a) (w 0xa2407088530f62 0x76c1d489bd019a 0x13c407480f303f2 0xb8c1708aaf152a))) (q (q (w 0x19b43428e6d092e 0x3360ad8cef0036 0x38cc70c85390331 0x167c62c40e1863e) (w 0x1aac38885e11b26 0x1e6404283f104de 0x6c5c381a10f16 0x18d443044978512)) (q (w 0x29ac25e86171a53 0x2e1c4b688630f16 0x125c64b8cf11cae 0x3a4144801b02b6) (w 0x9bc47a8182892f 0x1ec43c88085023e 0x3a424b8853102e 0xb440fc82e3155e)))))))) (q (q (q (q (q (q (q (w 0x3843448b35132a 0xc1c0ad8cef09e2 0x95c144801b019a 0x38619180e0892f) (w 0x33c43258b4119cd 0x2abc074810d192e 0xb6416881f905c6 0x2e9c0e1819b132a)) (q (w 0x23d600d8cef0396 0x1eec1ec898713c1 0x72c3e187ab0f82 0x2a5407981da930f) (w 0x2b8a4f0c2e305c2 0x1cda019c2e50066 0x2ec4149873f023e 0xf6417888109683))) (q (q (w 0x391434a86dd125e 0xf626cecba702fe 0x36745d78b4116a2 0x2784159803303f2) (w 0x36bc1c78343130e 0x1a2412f8253137a 0xc1c33687c311ea 0x2e9c0e1819b019a)) (q (w 0x6c24b83370396 0x56c67784f101c2 0x15640fc8be291eb 0xd842f1826f111e) (w 0x1c5c33e86af0c76 0x31ac450811f0d2e 0x1d244338791119a 0x214c40b87b11126)))) (q (q (q (w 0x70c0cd80cd11ea 0x125c19b81cb174e 0x33600d815b19de 0x125e43180190f15) (w 0x23d60ad8cef09e1 0xfac358891f09fd 0x89c4fc81f904ce 0xb542cc852905c2)) (q (w 0x125426389510c42 0x199c29a8c9d095a 0x19b42d380a30cd6 0xa24199819b0036) (w 0x28e19882a90d0a 0x33c2133c96d0f61 0xb8455780e903f2 0xcc4144819b05c6))) (q (q (w 0x6c19981cb174e 0x2d460ad8cef019a 0xb5415e864b1ae9 0x19346ba4be3979e) (w 0x36bc64e85e9057a 0x19b413682270b3a 0x1abc1d482a90512 0x66c5f181810d2e)) (q (w 0x43415481cb174e 0x72c172803301d2 0x1eb415e8d8a8bd3 0x14a456a4be3979e) (w 0x2b56633864b16e2 0x2b52678cd2f1025 0x26d43f282d5057a 0x5fc1038cf095ab))))) (q (q (q (q (w 0x125a103c953123e 0x9ba24bc82910aa 0x2e9c5f182070d62 0x17a40fc8ad512ae) (w 0x1a1415480a316a2 0xcc4144819b14be 0x33419981cb174e 0x23d400d815b19de)) (q (w 0x81c501885c8147 0x261c27f850107b2 0x72c5d3819b0f86 0x1d22103c91f0db6) (w 0x81c42988171142 0x1ac435589530e22 0xcc33581f904de 0xe3c1a1849513c2))) (q (q (w 0x94412d8d5d1b5e 0x2e9c47a80a30562 0x297c19881cb0512 0x6c67780cd0666) (w 0x2aba019c15b0cda 0x14e4562859505ee 0x32740fb83570a6e 0x19b4185830d0332)) (q (w 0x26844b686c28147 0x25ac07481f90f9a 0xb8c1708a950602 0x1a643e8829a819b) (w 0x81e15c866d193e 0x81c5aa849f1ab9 0x66c14484f1019a 0x2a0c05183330662)))) (q (q (q (w 0x56c3368033136e 0x1a3c1568e268067 0xcc27880a39836 0x125631d87b6840f) (w 0x1d1424fc63b0e99 0x33dc347c1a70bd3 0x1f3631d888e8d87 0x59c6f848f590ce)) (q (w 0x118c092811b068e 0x13fc2808227095a 0x235435786ef04da 0x33dc36181810d2e) (w 0x3a45ea88f50f86 0x87c10c82e5137e 0xc9419b8289055a 0x7ac0f6866d0386))) (q (q (w 0x46e60d8ba71522 0x197c2d68d1d0c19 0x16742cc83470a52 0xea40f2459d8cda) (w 0x60472046c38686 0x9c435889530db6 0xe34361859d044e 0x7e410e820506ea)) (q (w 0x3a4079810d0216 0x2a440f782e305c2 0x11a41a443758336 0x1eec39c87ad0f7e) (w 0x29ec451459d99ce 0xe5c36986a10a62 0x261e19d83d9076a 0x1f0c5d38b41195a)))))) (q (q (q (q (q (w 0x21745d8898694f7 0x140421e8a7b0bc6 0x19f449086ef09fe 0x16740c0869711aa) (w 0xd341bb8ae3007e 0x2e7c11285590ae2 0x3a4086810b17aa 0x7b42bc82e5137e)) (q (w 0x1f0c0cd8ba71522 0x9bc4928e1e807f 0x42e5d38ce70f5a 0x29ec369852f0d41) (w 0xf6c1da8379072e 0x1f0c5d3833b07b2 0x13fc280843d1682 0x9c465683d9008e))) (q (q (w 0x1a5c36e871b0d5e 0x2d040bf8e451c86 0x1f0c0858ba70af2 0x33c45d489b086f3) (w 0x254c36d817f175e 0x42c1bc826f0d62 0xdd401f81f9040a 0xcac2438ba70f86)) (q (w 0x10640cd81ed03d6 0x1a541598788807f 0x31ac450811f06ea 0x1ec444987490f22) (w 0x106401f8853102e 0x306c5d38337026e 0x81c08d832b060e 0x7ac0ad80a30036)))) (q (q (q (w 0x23fa01fc03303da 0x8644df8bd516fa 0x46c195803f0442 0x7ac0f6815b040e) (w 0x6c01980a31522 0x2f5432688fe807f 0x86417289bf021a 0xfc19983310442)) (q (w 0xcc54881ed02b6 0x39a450688fe807f 0x19b415683370536 0x42e18881ef03d6) (w 0x8f46d783d100b5 0x42c65881e5029a 0x1b0c0f5866d0622 0x42e54889b709e2))) (q (q (w 0x17842808b5d10e1 0x1a5c46a867d0dde 0x1f0c5d38a610302 0x201c1eb84648237) (w 0x46e278811b0e7a 0x46c3eb814d1b65 0x46e2788b3f0b3e 0xa6c00d8c9710cd)) (q (w 0x3a4086864d0236 0x8640668b5905ca 0x66c14482ad0442 0x13c408583330662) (w 0x28401f89b71526 0x7ac5488c1b0146 0x19b40ad803303da 0x1e0412089d28067))))) (q (q (q (q (w 0x13bc6fa87b90f4e 0x1d2201fc4ef0f82 0x67c19a85831cbe 0xe6c47240a18336) (w 0x96c6ae866b0cce 0xccc19881cb0562 0x1a22051c4eb0cda 0x18845f4410b8642)) (q (w 0x2c3418a411b83e2 0x95c18a413797e6 0x26d45f983370666 0xfec03b8e3482b7) (w 0x1e343d6886510e2 0x72c14d81e58e8a 0x2952103c66d0336 0x34c46424375861a))) (q (q (w 0xa6c1954379957a 0x19b419b83310386 0xc8c18f8198872f 0xcc41548e708737) (w 0x13ac54b8db10736 0x37621dac033002e 0x1bd46c583d78c72 0x370c1df845c887b)) (q (w 0x22043928072877f 0x257c1df88151b06 0x66c21e862911e2 0x199c25683330396) (w 0x2a5c6d8839b0cd6 0x94473b84ef0036 0xcc4158825b0146 0xe6c19981cb076a)))) (q (q (q (w 0xcc2758a971b62 0x7960f287f8887b 0xed40cd81cb087a 0x36c4277839b0666) (w 0xed601984eb152e 0x5c19b8e6911fd 0x380a21ec3b5055a 0x27243cd445d89de)) (q (w 0x18e431d84b10f2a 0x2374039452f877e 0x360c2cec4df0ae3 0x14bc40a88830e8e) (w 0x264c0f68b9f08c6 0x18a608682e48a5f 0xccc11082190c9a 0x2a5c2978311180a))) (q (q (w 0x12c43ce452f9836 0x1672344c3bf0c6a 0x221c3a38d8308d2 0x13ac34488151106) (w 0x35d22cec4ef1326 0x16744db83111baa 0x7b4275845d0a5e 0x13bc54b8c1b03d6)) (q (w 0x6c019843d076a 0x306c4c9843d03ca 0xcc27784eb076a 0x5c4ab41e5952e) (w 0x205a21ec1e5076b 0x28c4488d130d8e 0x72c1448749087a 0xe6c19983310142))))))) (q (q (q (q (q (q (w 0x21e443387b11b62 0x1ff454b879109d6 0x28601984ef03ca 0x89c43383790f99) (w 0xed444988cd04da 0x67c49686970d5e 0x2a5c3c884eb10f2 0x1ec460d874900ee)) (q (w 0x7943fe803309de 0x2860f289570142 0x2a62051ca2f14bd 0x7963c0830911a2) (w 0xde6336829b026d 0x7941dac4ef12bd 0x39b439c83790f4e 0x1f043d687b509d6))) (q (q (w 0xcc27780a30142 0x362c013849483cb 0x1eb42758b2d007e 0x10f627787bb0146) (w 0x10f422ec29b02b5 0x1eb405181e5076a 0xcc27784eb0cda 0x4246ba40a38142)) (q (w 0x327429d835d136a 0x2cd452f83210332 0x2bcc184861683cb 0x1e3443b87451026) (w 0x13bc7368993077e 0xc2430b8072887b 0x20543c788891b06 0x39b44c984eb087a)))) (q (q (q (w 0x327c6ca407389de 0x26d403981371686 0x1ce27584ef03ca 0x2bcc1598d530d29) (w 0x204c52980190612 0x1f3c41688690e8a 0x4de1df878d10ee 0x1d1c6c1857108bd)) (q (w 0x264c09b881510ca 0x22b40108454826f 0x19b41bc829b1792 0x26dc73689931376) (w 0x375418383ec8537 0x5fc34a8a530582 0x1dc43b878d0242 0xa6c3a2837990ca))) (q (q (w 0x264c0398137136e 0x7944dd80a31cda 0xcc27580a109de 0x26ac7088d9280e7) (w 0xa9c0cc899505b2 0x264c19b83330042 0x794051819b0342 0xcc27589b509de)) (q (w 0xa6e07488ce8043 0x10f600c83091b8d 0x228c42087991042 0x10f222ac8c50fc6) (w 0x222443d87d31062 0x204a22fc8150f1e 0x1f3c4168869087a 0x117c1df878d10ee))))) (q (q (q (q (w 0x7944dd80a30042 0x8601984eb0142 0x794010820702b5 0xcc27580a109de) (w 0x18d43ce402180e6 0x10f60d0815b8f1a 0x221a297c1e5077d 0x14be29785718c6a)) (q (w 0x294c1598d211bdd 0x33c4597801910de 0x20b443488711026 0x14bc3c688770f9e) (w 0x7944dd80a3087a 0x1cc01984eb0142 0xa9c73740a38042 0x81c19b8bf3160e))) (q (q (w 0x79403980210146 0xcc27780a109d6 0x1ce2778cf68043 0x207445b892f1aad) (w 0x1dc0c0863b0d2a 0x21fa051c49f034e 0x28e05181e58c76 0x1d1421ec1a71ae1)) (q (w 0x28c43b88651026 0x118c3018aab00e6 0x13ac336864d0c92 0x28e31a875480e7) (w 0x311c2578d41104d 0x1a5446a892f0dde 0x28c0d380770302 0x69c020449f8ae2)))) (q (q (q (w 0x21c4409874507f6 0x257c24f887710ca 0x26fc07482b300e6 0x88410c82e505c2) (w 0x297c19b8307055a 0x13bc27581c31526 0xcca039cc1b03da 0x19341728307021a)) (q (w 0xe5c11082191532 0x1f0439c83b50f02 0x306c0f581ed0f5a 0x2d6450d449f89de) (w 0x19241728403021a 0x7b411082190c9a 0x2834103452f83d6 0xcc419b83970656))) (q (q (w 0x7bc0f581ed0a5e 0xb845e48136840f 0x7ac0f683970432 0x81c24f8c1b1376) (w 0xde22cec4eb09de 0x16743a28137136e 0x26ec4c9849f040e 0x13ac0108c1b00e6)) (q (w 0x8601984ef0142 0x60a039c2a90661 0x1dc07482b31452 0x8643a482e505c2) (w 0xc8409881531836 0x297c19b8817060e 0x4de59a81c31526 0x196405f843b056d)))))) (q (q (q (q (q (w 0x57c3d18b1b00fe 0x1a34497898b0e52 0x1dc0cf892d0d2a 0xe9c20040bf8612) (w 0x27845b8854b0116 0xb444d5864b0c92 0x54c448899505b2 0xccc44982a713a6)) (q (w 0x72c736802f066e 0x20d444680bf0e92 0x4dc3c889a31376 0x1ec427588791132) (w 0x13bc050801b0042 0x205a017c63d0066 0x219c336802f08ba 0x1ec42758879026e))) (q (q (w 0x13bc050801b0042 0x6c01089570066 0xe5c2978956805f 0x219c01781ed03d6) (w 0x1ec42758879026e 0x13bc050801b0042 0x360433440218066 0xc9c019c627005f)) (q (w 0x18646c0843e8143 0x23ec03b88de817f 0x11ac31c88c10ea6 0x140450184fe826f) (w 0x1a5c46a867d0dde 0x21c403b83fb0302 0x1a62103c1370e8a 0x1dc1fd826f1b7a)))) (q (q (q (w 0x1d1443881f9040a 0x81c07480ef05ca 0x99401080bf1c02 0x1dea103c28909e6) (w 0xde63b583278c72 0x28405f81c5040e 0x8400b83310666 0x28619284f304ca)) (q (w 0x16d43108aa918fd 0x12b4461866b0cd2 0x239c37c84fd11f6 0x9343aa80770302) (w 0x81e19280ef0c6a 0x1a621cbc1c50779 0x19a42da86211552 0x23ec25688710cd6))) (q (q (w 0x36fc409440189fa 0x1be4473890102fe 0xe5c3a280770802 0xc946ba820710ca) (w 0x13cc132802108da 0x4464e8e46840f 0x3400387d4872f 0x18d43be44018022)) (q (w 0x81c22ec76b0877 0x13cc13280210142 0x2fc3de40a189d6 0x81e3d6895f0c72) (w 0x13cc13280210142 0x2861928b3b064a 0x20743ca8de310fd 0x159c5be89be893f))))) (q (q (q (q (w 0x18ec4d8452f840a 0x2dc1f58a7919e2 0xd64001802300de 0x74416180e901fe) (w 0xcdc17082e50902 0x5d43f883870446 0x14bc700861916fa 0xc8c18f8b9f08c6)) (q (w 0x5c279839b0622 0xa9c01981988b3b 0xcc419981d10556 0x1e72019c4f30b3a) (w 0x21922cec8871476 0x167431a878d1476 0x23fc591839a8b3b 0x7441538e708d13))) (q (q (w 0xb941988333040a 0x3bc3be46a191fe 0x1a2435046c78c6a 0xcc236859d01d2) (w 0x13cc6d882650042 0xc044b58a8e8b3b 0xcc419981d1197a 0x13ac050859c8d43)) (q (w 0xe6c29787b68b3b 0x81c31d8cf9063e 0x1674103c7ad12be 0x2846d882650042) (w 0x1d622cec4f309d6 0x1e02369c1a50342 0x1bd6369875b0356 0x99401080a10b3a)))) (q (q (q (w 0xabc0e840a189e6 0x6622cec3330662 0x229470347898fa2 0x25744ee87208fa7) (w 0xfc453247d58c6a 0x1f543c547e39b4a 0x201e3f18d288fab 0x201c418c6351185)) (q (w 0xfc408f8a66900f 0x1de43b48763010a 0x11b440388418eb2 0x201e27982650042) (w 0x213c4388cf11831 0x994010846d100e 0x1c944ae480789e6 0x10ec3ea80851b4a))) (q (q (w 0x1f5627982650042 0x197c10e856d137d 0x19b42f885f31a96 0xab40f7831f0622) (w 0x14a430f89e48adb 0x1a1470684c706be 0xeee0f783bb0b4e 0x213c30fccf11a55)) (q (w 0x239c1dd8e250faa 0xfac20985010df2 0xcdc0e884cf0ada 0x11b42788807055a) (w 0xc1c27982650042 0x1c946d243bb8622 0x1d7c0428d070827 0x344428d80e1178e))))))))) (q (q (q (q (q (q (q (q (w 0xc44191831f0776 0x13cc27882650042 0xb8c64780cc81c3 0x3361988289197a) (w 0x74415382ab1ce1 0x8407083330662 0x1402070c4f304ca 0xeee04283f11c86)) (q (w 0x840708c110065 0x2182019c4f304ca 0x1c32070c76908e6 0x1ed410344cf810a) (w 0x13cc13280210066 0x13cc13280210dea 0x21d43f188c28067 0x81e279846d0efa))) (q (q (w 0x29522b6c1c50f85 0x21f42004685838a 0x16d415489de8803 0xc9433683290d0a) (w 0x1a1623988248653 0x3644386c1650cd5 0xccc3e8819904b6 0x9ba3eac3250662)) (q (w 0x201e4a588e715da 0x21ee12d87c312e1 0xca619284f30652 0x1cd23c4c3250f11) (w 0x3841f9875508e6 0x1e22440c4fd09fe 0x99415880170886 0xccc0e286f90652)))) (q (q (q (w 0x235a221c3250662 0x12b4326866b14ae 0x1f0c28084ff08c6 0x1c6c22182ad0442) (w 0xa245d388070df2 0x841998331038a 0xcc19284f304ca 0x110e01983251676)) (q (w 0x1bbc4a589851581 0x1f5412d83290df2 0x7143da866d0332 0xc9419882890666) (w 0x1f564fa84648f13 0x8842788bff0996 0x8456687bb0f12 0x1ce4198828909e6))) (q (q (w 0x1e261928333038a 0xedc032868703c5 0xf640238249042a 0x9bc13680ad0156) (w 0x1bbc4a5868b130a 0x1efc23985010df2 0x1e241648e77002e 0xa245d3873907e6)) (q (w 0x5641998331038a 0x843ad8033064a 0x1ecc3d084f304ca 0xc9459d84430f56) (w 0x1a2c08240338066 0x284019406591ce 0x3264603866a8067 0x19b42da80a90552))))) (q (q (q (q (w 0xa9c3e240a18646 0x62c1448d5e8153 0xc8c055c3330662 0x2eea056c6f91296) (w 0x1a6471580110c72 0x28c05f8d98820b 0x2b4054807b0e8a 0x316c6d881050646)) (q (w 0x13b427982650042 0x6d41948334815b 0x41619180a909de 0x11b405087c30a01) (w 0x21ec19840a189e6 0x2a408280a1002e 0x28627784ed0646 0x13f425689430331))) (q (q (w 0x2843af869908d6 0x13cc1328021015a 0x2b631c885e8143 0x213c1918d29017e) (w 0x99401080a11a22 0x39c2050c4ef09e6 0xccc0de8e77002e 0x2840f8831f0662)) (q (w 0x62c58f40a184ca 0x1d1a05fc3330662 0x289c178410592e6 0x383a10ac81303c7) (w 0x1be434082f10c6a 0xc45ea8c008493 0x15c2194c4ef09da 0xacc10a83290492)))) (q (q (q (w 0xcdc10c82e1137e 0x13b4344818b01fa 0xc1c62d81ef03da 0x1a0405080bf0622) (w 0xca637789850df2 0xca41dbc1bd1501 0x34a442743298142 0x30ba2b8c4ef0887)) (q (w 0x220428083f318ae 0x316c27685710652 0x8427780a1076e 0x17a194c4f304ca) (w 0x1d1443684b100ea 0x20b44348813144e 0x17e3b5878d0f9e 0x22c43a685590b55))) (q (q (w 0x17c700863b16fa 0x261427982650042 0x17c082886480bf 0x372c4d7405f930a) (w 0x1d0c42e8cad10b2 0x1bcc348867d00be 0x1f0c28086f90dde 0x13b419480170a5e)) (q (w 0xc1c62d821103da 0x2841db80bf0622 0x2e7c236405f89de 0x2fc188805f08c6) (w 0x99401080a103da 0x6bc3a2405f89e6 0x1d2c21740758ed6 0x1d640d787368143)))))) (q (q (q (q (q (w 0x6ac6ff4105836e 0xc8c05441b78ebe 0xccc6d8839a8153 0x66c27684f318b6) (w 0xedc082421180be 0x8402f821118b6 0x375202fc4f304ca 0xca108c4ed09a2)) (q (w 0x2bcc3a2403380be 0xca671783b500bf 0xe6e31a8de712b9 0x15c60c080770e7d) (w 0x1a1e3bf84731195 0x17943df8afb1c49 0x1be447382411ace 0x1802344c6ef0dc6))) (q (q (w 0x13c2300c7a71cae 0x10a345c48709e6 0x1f3c416878d15e6 0xed4409876b10ee) (w 0x13cc4dd82650042 0x1a2c37c88e7090e 0x121c27989bb09fa 0x1a2447386008d17)) (q (w 0x1d8a344c4870df2 0x8423646858d0a 0x1df23c4c4f304ca 0x1e8631a895f1b4a) (w 0x1ece3bf8da50f81 0x11b23e2c24d0ea9 0x187c3d6485d89e6 0x349c43b461f909e)))) (q (q (q (w 0x187c275886490f7 0x13f437c88e70c3f 0x239c3d048a390f6 0x2ebc52048e58df2) (w 0x3bc46748fb8ed2 0x13ac3b688150f1e 0x239c4728df711f6 0x8442e88a30df2)) (q (w 0x1d62492c4f304ca 0x1ecc25e8d7d1b4a 0x25c627982650042 0x25ce4a284bd0f39) (w 0x12f443149878c6a 0x2bec71649c98f16 0x2e9440387bf120e 0x1be4473894b04ca))) (q (q (w 0x2774194881293bb 0x21da194c6f911ce 0xca619484fd095e 0x4c45798a410e69) (w 0x277e03b818093bb 0x15c64ee83cb0ae1 0xca4278839b0769 0x84236848709e6)) (q (w 0x1eb2194c4f304ca 0x1eea02fc81300be 0x7e41708d891902 0x9c3dc822904d2) (w 0x18e431d87bd0f6e 0x1d6c3d3873908d6 0x239c02f85710f82 0x8433686f91296))))) (q (q (q (q (w 0xa2419484f304ca 0x13f42578c2c93bb 0x369c12749e18a02 0x192c32689b50552) (w 0x27d6231887113cb 0x21dc3a2843d1a4a 0x2aba506c8130f5a 0x1fbc56182bd0a4a)) (q (w 0x231470588c90552 0x209c26f8d130c72 0x13f42578b2d1b6e 0x286e243828904ca) (w 0x1de43bf8d250e69 0x286c231846b13ca 0x8419489dd141a 0xca614484f304ca))) (q (q (w 0x1da24eec8070f59 0x27744728df707be 0x283637c88e7174e 0x1db44328d8307bd) (w 0x283427583b51437 0x239c27982650042 0xd840e34a0d8df2 0xf6c70f82b104de)) (q (w 0x2b043d583f304b6 0x2e9c4ee88070e72 0x252c14482650cda 0x13ac50d8df4838f) (w 0x239c4c28a0d038e 0x99401086f90dde 0x1d120e3c28909e6 0x1f12506c84f07e6)))) (q (q (q (w 0x283469483f30c6a 0x21742808333038a 0x66c27982650042 0x280c4fa47c58666) (w 0x283438d850109fe 0x27765d3828913ba 0x18ec30e8c670e99 0x27d61f986390ea6)) (q (w 0x26a442f81f918ed 0x27d43b480ef0c72 0x14043e182a90332 0x9940108289136a) (w 0x1f0c4bf49f589e6 0x11ac5ff89e50ab2 0x201c38d89f508c6 0xa2427982650042))) (q (q (w 0x1eac2358bde92ff 0x27744bf875b0e72 0x9940108ba70f8a 0x71419481c709e6) (w 0x1f1619883330336 0x221431d861d1b3d 0xaa40cc839b0c72 0x219423584df1106)) (q (w 0x37d443e876d0e8e 0xca40e387c509d6 0x13cc1328021038a 0x71e19883330336) (w 0xca646284bd0f31 0x13f442089c90fc6 0x11ac57583268f8b 0x99401087c508c6))))))) (q (q (q (q (q (q (w 0x35f4531432789e6 0x25fe3e087ab0f76 0x11b423583270ebd 0x13cc13280210f8a) (w 0x1f4c06e8798864f 0x1a544628bb11042 0x21ec30f884f14c6 0x2192193c97f064e)) (q (w 0x13ac3b689bb146a 0x13cc1328021064e 0x201c04288fa864f 0x31643db49dd91ce) (w 0x18ec2cf8e250f7a 0xfc42f085030c72 0x1eac3dd8d7d08d6 0x844ee87c10eb6))) (q (q (w 0x239c14484f304ca 0x117e4dd845e93bb 0x187c4ee84eb1bea 0x1bcc49288e70cfa) (w 0xc9e27983270df2 0x218c184861714b9 0x26a44b68e570f16 0x1d6a4eec9fd12fe)) (q (w 0x1eb24fac3bf08d6 0xe3c4fa8813148e 0x152c07489dd06d6 0xb841718aaf03f2) (w 0x1934325819905aa 0x13f423187890c8e 0x27f427982650042 0x33c406e869893bb)))) (q (q (q (w 0xefc40988770f1a 0x90406e4a0393fa 0x1f043d38781179e 0x27f44ee86f11406) (w 0xa9c05880b3064e 0xa240e3859d03a2 0x8419983310336 0x21720e3c4f304ca)) (q (w 0x99401084630c9a 0x137c6da432789e6 0x13f43e184eb1b6e 0x167c23249dd8a02) (w 0x201c39c87bb1582 0x252c3368265174e 0x30fc1d7836c9407 0x180c2408ce506a6))) (q (q (w 0x23fc324864d0896 0x94015823f0aaa 0x280c27580ff0006 0x277437c86ef130a) (w 0xb844df80d1064e 0xab410c822105ca 0xcc40cd82890556 0x71c0f681eb0666)) (q (w 0x13cc13280210cda 0x34441f9874a838f 0x13c40a083130332 0x279442e432789e6) (w 0xaa4193850108c6 0x36440a084f0864f 0x840e883270562 0x2292193c4f304ca))))) (q (q (q (q (w 0x26ec4e480cd07e2 0x714279850109fa 0xdb619882af0666 0x191c066c0cd0d41) (w 0x7141b6846310ba 0x13cc1328021064e 0xc9e1988333038e 0xdb644084af0d0d)) (q (w 0x327c18981391bd9 0x27741548401075f 0x2194350846b038a 0x13cc43e88330eda) (w 0x1fba343c3310666 0xebe456884d075e 0x13f423189e508d9 0x13cc15483af095e))) (q (q (w 0x11ac43b43af8662 0x5f46fc48818efe 0x220453786eb11ce 0xb941b580e9071e) (w 0x77c106802506e2 0xd541a8841d0ae6 0x47409e864b0c56 0x2ffc23682bf0582)) (q (w 0x27744b38d9108c6 0x7441d78e770562 0x13ac34383310666 0x99401081c7064e) (w 0x111c435437189e6 0x7144fe86a109fa 0xc9c275868706e2 0x13cc13280210666)))) (q (q (q (w 0xabc3e94327838e 0xdb44f04371854e 0x3644189819886db 0x201c27887b50282) (w 0x9940108ba703a2 0x71401080cc8283 0x21440340cd8666 0x99406687b510ae)) (q (w 0x13c2066c3310512 0x3340a043af890e 0x33619882890666 0x3bc0e28d830301) (w 0x21f43b688650d42 0xccc13280211bea 0x3244171414189d6 0x4e618982b90272))) (q (q (w 0x1d2c189c0ef13bd 0x1a640cc8acd0ebe 0x1dc39a44478552 0x1bae0bf86879482) (w 0x21f63a28aa10f59 0x47443e86eb0c29 0x111c15889671b22 0x99401081d10272)) (q (w 0x1b64435413989e6 0x1a843da87730f26 0x13ac0a08139038a 0x841998331019a) (w 0x33647384f304ca 0x1d7c6888da50d31 0x3bc4274139979e 0x5f404281418ed2)))))) (q (q (q (q (q (w 0x33437c444782fe 0x35d2066c1c7064e 0x8641108b5919fe 0x71c06681ed0662) (w 0x285c1d640cd9676 0x2c06785c10952 0x3fc6c083590882 0x319c2b2848109e2)) (q (w 0x2a5432586490a8e 0xb644ca82e3155e 0x71e33681f105a2 0xc9e2d889c909f9) (w 0x228c28083c50f89 0x13cc13280210cda 0x1d646598778875b 0x21c443d8a62878b))) (q (q (w 0xf1644083c508d6 0x13fc1ed845710f5 0x2141e285f107d6 0x994010866d064e) (w 0x13cc22f461589e6 0x187c4b8862288bf 0x1b741e288e70be2 0x19b41d68615064e)) (q (w 0xeb627982650042 0x1f044bf8d7d0ce1 0x1d8a1d6c66d075a 0x23ec6d28759023e) (w 0x26c7124615888e 0x30244c086238f76 0x18e431d87bd0f6e 0x187c30a87c11afa)))) (q (q (q (w 0x1be437888e70e52 0x13cc1328021075a 0x97c12b8321060e 0x19da1d6c0cd04a6) (w 0x1b3c03e80810182 0x11bc4808019119e 0x20a4408878b0c2e 0x218c42a87690f96)) (q (w 0x25fc22a8a6307ee 0x13fc1f5837b0be2 0x994010866d09fa 0x389203ec9fd09e6) (w 0x123c114838f137a 0x1b8c300824105e6 0x1be437788e70d02 0xeb424389fd00fa))) (q (q (w 0x664190825704be 0x8433689b5038e 0x33418384f304ca 0x228c4c384fc80fb) (w 0x99401080c190ba 0x1e2427e41c789e6 0x1eaa0e3c1c713fa 0x27f43008a5d0d12)) (q (w 0x1be449288e7090e 0xb4417180e9038e 0x4e20e3c0cd063a 0x2147068d070e4a) (w 0x32745e38d110a72 0x4e61328199179e 0x99401089250181 0x4e419083af09e6))))) (q (q (q (q (w 0x994010807d038e 0x37d203ec0cd09e6 0x1eea060c4eb08be 0x364c0608a3b007e) (w 0x319c2318547024a 0x26ec336864b0c92 0x18346ba84eb09e6 0x3fc00580d3047e)) (q (w 0xb8c5578a9501d2 0xc7416882d9132a 0x13cc132802103e2 0x57a01fc07d019a) (w 0x1e346788a5d0206 0x844fa876b1026 0x1d6a081c4f304ca 0x1a4408181258e2a))) (q (q (w 0x185c30986590e62 0x13f423188810c96 0xc1c27982650042 0x10142f84103819a) (w 0x204c021878c8273 0x1dac43b87cf105a 0x13cc1328021077e 0x18421c82b68087)) (q (w 0x196403f86790f46 0x1f043ad87a70f02 0x1a0437187290086 0x1be437786f10d22) (w 0xcdc0e880a50206 0xc8412b89bb0182 0x8431e89b50332 0x33418384f304ca)))) (q (q (q (w 0x10e01f807d09d6 0xc844dd892509f9 0x34ca060c4f30802 0xefc34541038736) (w 0x11b406081031376 0x13ac01f8043076a 0x13cc132802100fa 0x245c453403f819a)) (q (w 0x2ccc51684bd08e6 0x1d7c64e853b0f26 0xc3c18681990fde 0x994010803f0616) (w 0xfe066830709e6 0x28bc19081a50ebd 0x8401f86f5063a 0xfe06684f304ca))) (q (q (w 0x19b4021c2ad1b09 0x3060e2833680fb 0xfac02141038556 0x10e336850113ba) (w 0x1b0c4dc8b751b41 0x12a41e58481071e 0x5ac278866d09e6 0xcdc22580d90586)) (q (w 0xacc326864919fe 0x7e410e82030432 0x47407482e505c6 0x99401084470302) (w 0xc3c0f6830709e6 0x280a0afc103174e 0x57c3d48a2519ce 0x1be437788e7130a)))))))) (q (q (q (q (q (w 0x7bc0f5866d0086 0xfc08180cd061e 0x12a459e85b082bf 0x1d1c2d58882838f) (w 0x19f449081c710a2 0x1f0c27982650042 0x1a5c0c08124838f 0x58c07480d9038e)) (q (w 0xcdc17282e102d6 0x1564110821d0ad6 0x57c231864b0c9a 0xc3c27982650042) (w 0xfc0818ba7019a 0x1ca46a28e54824b 0x57e37c86f111ce 0x49627983af0249))) (q (q (w 0xab42f9856311fd 0x14041f5803f0cda 0x994010812510ba 0xfc08189dd09e6) (w 0x994010812510ba 0x81447f41c789e6 0x239c0c080e905ca 0x2e9c09281c70df2)) (q (w 0x4944af803f0206 0x3bc46f89dc824b 0x1db44328a2508d6 0x19b46fa8d831066) (w 0x7ac27982650042 0x17a0e3c4eb03de 0x12bc30b437b8ae2 0x235437780431102)))) (q (q (q (w 0x362c68187b68087 0x1eec31d83fb139a 0x1ce45968a2519ce 0x17c1bd87c10f52) (w 0x8433681c70086 0x7bc0f584f304ca 0xe6c432404389d6 0x13f4257894480bf)) (q (w 0x17c1bd88d50dde 0x13ac02183b508da 0x841878103024a 0x33418384f304ca) (w 0x2d6467f4043807e 0x17e0f682190442 0xfc41f5807d0651 0x1f619384fd0a02))) (q (q (w 0x49643d89711391 0x1fc40e3cb591c01 0x1ecc4314247848e 0x184c123432990ee) (w 0x358c17242478cb2 0x494123832886f7 0x111c08e8de1144a 0x1be437888e70e52)) (q (w 0x994010866d00fa 0xcac67c81ef060e 0xfc0f581ed0086 0xb9203ec0cd09e6) (w 0x15ac1e280850d36 0x1f45ff85b1043a 0xcac67c82650042 0xfc0f581ed0086))))) (q (q (q (w 0x358a03ec0cd09e6 0xb941718ced0582 0x2894441869d01d2 0x1f442889bb1066) (w 0xcac67c81ef0cda 0xfc0f581ed0086 0x33fa03ec0cd09e6 0x15ac1a383451486)) (q (w 0x7ac0f6866d144a 0xebc03e412583de 0x1ca4123407d89e6 0x219423584fd0de2) (w 0x99401088890eda 0x71a194c4f31376 0x118c5ff8abd043a 0x1b643cf41c789e6))) (q (q (w 0x1ca4123877f10ee 0x13f437c86f111ce 0x13ac4dd8329038e 0x994010812500fa) (w 0x10c1958cf9060e 0x13cc01f81eb03da 0x375c47f407d819a 0x10c19581c79aea)) (q (w 0x33401f81eb03da 0xfc446b404380fa 0x13cc27e84ff01c2 0x69c0d7875a80fb) (w 0x1ce40d28734819b 0x1bd40818247819a 0x994010803f0086 0x3f89e6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,16980582641),(12,20771215915279992755492794126762762269),(13,1425454),(16,123160269013145),(18,1171591),(19,1094503917570736158),(23,9335174031759700885656),(24,38884340952089902338810253204984905775),(25,139103186985007),(26,981870484633411611),(27,7822338328240803946633),(31,1135029712247857199),(32,309514329630138465305336471574),(34,139100771729578),(40,1071953480082833547),(46,8117504253868194504717),(47,1135044007845830825),(48,703177750965524787600633831443),(49,87971467501654),(50,8782503735888453515113983645982734),(53,111225787599529900205940815),(57,16174776493),(58,684626314707779617),(62,871584749913088801011032358944),(63,940939013525403965817992208413),(65,34155069322960336895287313),(70,8191075032088662122631),(75,999887088878067859),(76,8781582520427289559175),(77,14020088508102268911676),(80,810742502202146832),(81,136349106233360),(83,1139543212648317098),(84,139099832049809),(85,11142837826602236502030),(86,133054732099662),(87,4868328015542368800895770899456150),(90,62871522033746114272919691),(92,1589788262728417294),(94,132503299317935),(95,122608164348063),(96,11812446353),(98,34156139369260888915304480),(101,123705729687688),(102,711652310518079505),(106,103366643761299),(107,76473708765672976156090523),(108,134704335896755),(109,8929151935873978343439),(110,8458230324886023307713366859161626),(111,136901278662824),(112,9150512885652569923662),(115,15705358563),(120,5903674262249740066958),(129,11342684305),(130,702645114417979425),(132,1099011914909565140),(133,41875550227428949449650942878843994269),(136,8265123242997524987979),(137,76472970648190606449524875),(141,9335147007963584495797),(146,9298280541962947223721),(148,123615100291544634567647238),(150,8412728729037172129949),(155,40214015007354632531502240444438487062),(156,4888650045273013515213832312815768),(157,8966117539901095518355),(159,1121523315976560841),(160,927825091356778519),(167,837756402579759239),(169,1008905284121591904),(170,125903880405126),(173,16644276252),(174,8412589094907258699944),(175,58657296941790984576945085653346156558),(182,995414275643351176),(183,133603280773274),(186,9335174031211019157681),(188,1026919682966651047),(200,1094498968896159890),(204,125356406571176),(219,564555065922452715532454731809),(220,999886538719502471),(223,1013397337668722827),(227,16644530345),(233,1324114368224616454),(235,34458075442046894512341010),(236,194621209362531),(237,873790146729820294),(238,873792345753075846),(239,873796743799586950),(240,1094494568769011850),(241,94908720322773352475746354),(242,126458467663959),(243,873793445264703622),(244,873797843311214726),(251,107214464712872),(253,12027736546106405347334),(255,8633778846316015902747),(259,5030631838868080048497066548396063),(263,1035927432044331142),(264,1094497317615526047),(266,94908720457919825948672050),(267,16308985879),(269,972870438983245974),(277,27808651491857247890653210),(278,10994736874783114616842),(280,999912927333761054),(282,1094503914685292717),(287,837765199746654346),(288,711654509138894875),(289,1053937981860438154),(290,1053944578930204810),(291,711652313672720417),(292,874060626892088607483867127858),(294,12617752721),(295,9187564044322604458152),(300,12550799533),(307,4543650969287522827644421900861462),(333,10552217707035870093341),(338,1085463728873414798),(347,4427745561524495081490),(354,1094477525197996179),(355,1089973376486105234),(359,5132063721132004171058664059576492),(363,467996044942069503757403734160),(367,6973684499365963677840),(393,86441406047601588206510097),(394,564566551271195428713596698780),(395,842268248611438731),(397,34155991763780352463994912),(403,871585957584304638646588915744),(413,2914887322415409610766),(414,282280555275775397087943393298),(415,16242262243),(416,130857454854339),(420,34155991763778151360233489),(421,14499591248083033849922),(433,1094501165839007912),(436,932347939015483531),(437,936862535504150670),(438,7140032177226189380179673486155808),(439,106662426919046),(440,810745250981224560),(441,113263121064070),(442,102815948341393),(444,16241590296),(445,623997044361407791260415451286),(446,1071983718934585510),(448,74962256325246109491724454),(459,8966144560396730990760),(462,1076488417939357864),(464,15772401871),(469,981897982156300426),(472,73148498426724169733521542),(475,11342700689),(476,13429788193594314203180),(477,313094008393055369115572443216763479646234),(478,139098959519830),(479,460560846300209164299276648479),(482,7140032174806493066517205121359904),(484,41875611089516366971783858575369404584),(485,837756402310529047),(488,1135039063398908045),(489,623997044361407791259610415304),(491,599228871227114101085806264351),(495,10551929440923711381518),(496,16174669984),(497,16175055023),(500,75264044999737504878420162),(502,1032515441575152628765896966170),(508,1139544858761240749),(510,128108608602279),(511,1008885483583037465),(512,981883686357368922),(513,1135041812513890484),(515,136905372426419),(518,225322920576877649162462814225),(519,8892357587952331268290),(520,4624946526731039330177480918401192),(521,2170433253036026256406589015793678),(523,1080981022584717456),(524,1080987069898670224),(525,9187550532425552830630),(526,1080987070167130256),(530,134156726722611),(531,616566986015765833424005963970),(533,9187550532427431878822),(535,8412526040113757683728),(536,119860996235410),(537,133055135768722),(538,1080992019110232231),(539,9298280542513239851177),(541,136349643104280),(542,309514329630174494103362068497),(543,1139547611231649980),(545,16644685902),(551,1135041811104358579),(552,29319661219454985995280398),(556,11142315339219762274318),(558,16644243480),(562,34156139337730741036646417),(563,136904768463029),(566,136354475475033),(574,136904701452441),(577,136354476007576),(578,12148015261),(580,37783211944479808718872593),(581,76171219038350535755956427),(585,8781654588467090677926),(586,126454441107486),(587,41874860429869813826699371425386725407),(590,11745435808),(591,4665494006917819078959471962357791),(608,8412728729038447247554),(609,9187573055923462873301),(611,9335079443522806939842),(614,9335079445721964413122),(615,279803768687284828511060353053),(616,16308756627),(617,616563056637872157411526312093),(618,9335079443521531822237),(622,1135030266232520860),(623,12987016787981636993041),(624,76170628670473784838586524),(635,940872212958198065235281543201),(637,1589797059895312398),(641,2535581007247682056356713288040480),(651,1013431976445943961),(653,139100905865302),(655,8191286701821508370577),(656,1035926881885814886),(657,1058442130840871051),(659,547230857286301562250231775387),(660,16242229475),(661,1076485117055426698),(662,1139547060938694829),(663,9335174024610325102761),(679,1914091971288039472),(686,5111783787106347393132571506639020),(688,70428415436174596618125454),(694,8855364985425046020177),(696,47523673768732018575407647996875374623),(697,1080992019110232232),(698,614091106047893552814687125672),(699,127005405601958),(703,13355929156955920621615),(704,1013397337601597575),(705,16980025504),(718,8892339553209232359576),(722,29319808829438021958082586),(724,15680241426590918377489),(728,927825092632322126),(729,9335174030110903369933),(731,16443154598),(732,76473302896780304889372851),(733,1135039063399415980),(734,1080994218401956012),(735,623997044324487282064988283088),(736,1135039063399170220),(751,13577853039093062697008),(754,12765628834750780792858),(756,15436218384),(764,4766918435244271805560459502092447),(779,86749614598901636551639072),(785,284375885577275724005878398189820810453535670818693150),(788,119308153004185),(789,1135041812513849524),(790,1135043461982617780),(791,1089970077414260850),(803,16711983320),(807,16711950489),(816,24181431311148993462222862),(817,70727990267133884027461647),(825,2150183021712667094620374800023562),(826,14942159955973048975366),(827,15089733908562725388294),(828,12765561280206010277917),(829,1878104952422088730),(830,3481969),(831,1292559484488826894),(832,3547451),(833,3121439),(834,9150422813660022513722),(835,5801145523940859948134735706013711),(838,3416349),(839,1035907085642244127),(841,3023135),(844,98967590600790),(846,279803768724178316658479456278),(847,3219811),(849,8228094636420488282251),(852,1855611147165237296),(853,3383599),(855,3481903),(857,1364652816480206896),(858,14942313105852063088706),(859,109412398870107956040917039),(860,3383611),(861,2744635),(864,3121467),(866,100949106358957323512569887),(867,1116976276310319127),(868,1089951383434608754),(869,1080944184179867760),(870,702641815480746012),(871,15052993570294320398402),(873,702645111263338527),(874,3023183),(875,34155069322960886986653713),(877,3514703),(879,127005338452110),(880,3383639),(881,3383643),(882,2842911),(883,9187564044322335940742),(884,1121530462735163553),(885,708147646965437005387540979738),(886,1116972981198831736),(890,711654513232846881),(891,1053922586415644778),(893,122058408583335),(894,1085491219147604103),(897,116009685147786),(898,3383659),(899,3416427),(900,3481963),(901,873792346357121158),(902,9335115454173991379099),(905,8966189605742276329642),(906,711622073411420185),(907,24181431293125797785845777),(908,1139544861915447469),(910,75264598438093461590319316),(911,138555110088899),(912,26296350451642499535708185),(913,5132066196407620016681475903127746),(914,1292591920887226382),(916,3416445),(917,8486304010308852867219),(921,8523395675534191083655),(925,14020088505352482938909),(928,133605831155925),(943,810742502202212376),(944,8892402596458196713614),(961,1292601820317450300),(962,119861331779730),(976,708176661701909346520767258656),(977,11585118278274758623261),(993,1080977169931051089),(994,32155846241880182696903755843055423863044647944223),(995,837749804301860922),(996,1878135743177392220),(998,126458870366295),(1000,16980418748),(1001,1080962878159519856),(1002,5131994380164841107525385347923985),(1003,1008886590141939808),(1004,122060556427459),(1006,1418702609883955260),(1008,166038135464103),(1009,2292152472179838242480248364195865),(1010,1026919683100868776),(1012,1053945129290055854),(1014,8966171564951662182538),(1015,1135006073687965820),(1016,1121530463741853863),(1017,119861331779735),(1018,71032730835103358228185226),(1023,134703195054261),(1024,76171292834334579537576138),(1025,11812462737),(1027,15975096566455256473614),(1029,8892402629995650326701),(1030,11142342353119804006414),(1048,136355548889175),(1051,8633918497494601515146),(1056,326705303637906856022794843715073139269656),(1070,136349643186265),(1085,1134992874514653270),(1086,86444025922138906705526810),(1088,1134990677303369817),(1104,708169408257676631735406125073),(1126,8264925050529462878257),(1127,10551974491763392094230),(1128,132506788806686),(1129,11142049619144025038865),(1130,3383583),(1131,9150666047626010296409),(1132,6420237140058287759494),(1133,1094503917638443206),(1134,2892063),(1136,8855473062466563088465),(1137,134706416476306),(1138,874060626966150303357249904672),(1139,3547423),(1140,1094504467595583690),(1141,16308986006),(1142,11745304711),(1143,309519165923712734181814820878),(1144,133603280773290),(1145,8855419025868775497821),(1146,15436873824),(1147,1458199),(1148,130857723322563),(1149,47524079486250547640523421628393324575),(1150,1884281),(1151,2031846),(1153,94905289007702009469853725),(1154,11142315338119512449038),(1155,747772005199160331514836926478),(1156,8965991420966902775942),(1157,1364608281359892494),(1158,8634085116382599127127),(1159,123705729663118),(1160,1139543212648366288),(1161,1071984270166999215),(1162,103914385932346),(1164,999887088878043289),(1165,80273610948694),(1166,76168193357941247314985006),(1167,3514721),(1168,3481935),(1169,16174620832),(1171,1292586425543950368),(1172,707150362641645626),(1173,2892123),(1174,10551947455322220896270),(1175,3416379),(1176,2580767),(1177,4612172457219889520669),(1178,1134987379708313724),(1179,9298010295745849467036),(1180,1135009372759654556),(1181,1589832798117167152),(1182,8191345281055478882458),(1183,1914056233065955342),(1184,1414228693312036890),(1185,16980418780),(1186,16913465468),(1187,122056529404051),(1188,127558852591791),(1189,3547439),(1190,8781442908839042203787),(1191,103365838479520),(1192,134705208270944),(1193,3514655),(1194,1121529912374952103),(1195,16644833376),(1196,8191286701821508403339),(1197,1040456870933176495),(1198,16644522042),(1199,16644292638),(1200,8191142586633432547467),(1201,8191075032088930623635),(1202,139104933011672),(1203,12550815917),(1204,87421443276936),(1205,103366643826827),(1206,23878056036510077672480790),(1207,1589797059895279630),(1209,9298275991627162722397),(1210,8191196638075298168971),(1211,15101190319),(1212,16174776495),(1213,2535581007247682056356711945732113),(1214,1139547611231699122),(1216,1094504467595583658),(1217,15503990991),(1218,3383631),(1220,29319698112943135964528654),(1221,3416411),(1222,2744607),(1223,4827763193918320733557128795766928),(1224,1121524407836917846),(1225,711654512695975969),(1226,12685058214),(1227,132503769030816),(1228,139104395567264),(1229,2031845),(1230,16979976365),(1231,130857387450534),(1232,783706608773414958),(1233,8265123215508995563547),(1234,133603213549707),(1235,1053958323832209555),(1236,14508844000472858901004302),(1237,1035923583082487942),(1238,130853629141134),(1239,1982567),(1240,8486340030308973068315),(1241,12550840490),(1242,2040037),(1243,12550611091),(1244,1085498366644265136),(1245,1135030266030686301),(1246,1071985917487980717),(1247,133053390684326),(1248,94905289007684416478355482),(1249,15772401839),(1250,581899222941571783801013862559),(1251,1135037413930401964),(1252,9298086840441269624910),(1253,1121528814205984976),(1255,1711502556964683836),(1256,1071952929991278727),(1257,309519165923766777377276010522),(1258,148570638214975554762364370958),(1259,9297996781648163995804),(1260,76171218804133664291889308),(1261,1135039609732145308),(1262,871585958838984972435825819680),(1265,122608164266135),(1266,1121528812863365288),(1267,999893136259145867),(1268,1139531664621740211),(1269,139104060407989),(1270,1071960626908471438),(1271,932341341543014539),(1272,109411771653779054783848495),(1273,626471110534659224960098320523),(1275,13023883234188380749871),(1276,1085497268072218825),(1277,139100771664026),(1279,122060489121946),(1280,13577366650333239574576),(1282,8191291231262544814215),(1283,9187505493132019597506),(1284,136903694622889),(1285,1058442130840731787),(1287,119310837670022),(1288,8191075032089131884683),(1289,11946827945),(1290,4503239689706928515274841466798220),(1291,71939794188743396533059756),(1292,16175055055),(1294,1417376),(1295,102815948423322),(1296,8633787863964255625246),(1297,8855486591412219412624),(1298,623997044324505294811948220585),(1299,981870486445580315),(1300,1292566082363998234),(1301,123705729695894),(1302,134156727894203),(1303,851272699154243614),(1304,8966135555399117086874),(1305,1094503914617913483),(1307,1139544861244612796),(1308,1292586425544015904),(1309,29319808829410534100279318),(1310,70730351788228314701971594),(1311,6973675491067398676618),(1312,10551929440923711389721),(1313,133605831098555),(1314,12147933331),(1315,27808651491856696322809878),(1316,1360178899908419598),(1317,871575681714698272472981307409),(1318,102816350994587),(1319,139104597278893),(1320,70730351792736862400528588),(1322,103365704155281),(1324,9187564047074940551344),(1325,12550668445),(1326,10551947470165694996502),(1327,12617752729),(1329,12987016787981905813536),(1332,133605831123122),(1333,10551803340134145040406),(1334,5756068777307792465944),(1336,8781650092566124912779),(1337,74054712901327310658183185),(1338,986376289995956366),(1339,75263601827462591728287792),(1342,50183387480173683166177222504774762543),(1343,73451025250241279394693320),(1344,11342708881),(1346,1035925232752582790),(1347,16979853469),(1348,8301759999580858105990),(1349,34155991687194967395319822),(1350,1728659),(1352,11342651527),(1353,12550643865),(1354,1458311),(1357,11812413585),(1358,136905506881749),(1359,8265136760399987286172),(1361,23879015370781403396653070),(1362,15101034649),(1363,1139544311555596466),(1364,16174776489),(1366,4807475826508591366795195292188810),(1367,126455783997608),(1368,16175161566),(1369,136905573966035),(1370,16174547089),(1371,16309305491),(1372,15772475614),(1373,15503966415),(1374,136904701575337),(1375,37783212016548400826384464),(1377,136905506963637),(1378,71939646596776409689555138),(1379,1540145),(1380,1121530463808970968),(1381,1139547611231781084),(1382,1085466478122352670),(1383,94904624852840169098043423),(1384,13577925168710481223788),(1385,1058469622188753101),(1387,623997044361407791260415459495),(1388,417815),(1389,15637749920),(1390,136905506832565),(1391,8265082710607321956496),(1392,16711065705),(1393,873796744135131270),(1394,12765561280205473407007),(1395,41875550155608176261266920241686118431),(1396,240188175867049786649616834577),(1397,136905506881717),(1399,9187577552375861838018),(1400,599230082477696399194557923467),(1401,86441553675605619815735313),(1402,139104932831445),(1403,626472924476854024459007885506),(1404,8855491124152126521518),(1406,76473561164708137047490754),(1407,10551893412126692425745),(1408,139104060407995),(1409,16175128798),(1410,15503581334),(1411,1080959579356135568),(1412,41875570517269519469628730126246674576),(1413,39549157744366023161490262293113553030),(1414,132503701921952),(1415,67103500276667713489895563),(1416,1914091971287842864),(1417,104576695564619044209549341),(1418,32340979549718945017839630),(1419,15772426447),(1420,1008928376214077536),(1421,12765709898993713274909),(1422,1139543212648267957),(1424,8191340745017036750987),(1426,76473561110659443088392348),(1427,1085498367919333552),(1428,1085495069048963217),(1429,139104530219189),(1431,309519165923789295375412863002),(1432,8855274904080005603375),(1433,1876088),(1434,12147990681),(1435,16174522513),(1436,37783211944482009621430304),(1437,1540129),(1438,1504313881341321230),(1440,4868238866329340970683740094455835),(1441,16174768301),(1442,1139531665762771131),(1443,126454441336862),(1444,29319845686869884500394006),(1445,1058449279075721355),(1446,8929224051753676865738),(1447,596756016009306079611418329248),(1449,623994324130717185556325417147),(1450,129205167038618),(1451,9298244509318174679241),(1452,16308986022),(1453,2170443156859309796560849382588430),(1455,12987070831176628568093),(1456,15973703839),(1457,16241770542),(1458,37782916796570231252451357),(1459,11142189231282564939793),(1460,8855139785649448001595),(1461,136905372786904),(1462,134706416558269),(1463,71939646596776410427801794),(1464,9187505488733100589209),(1465,623992812530662258855233314955),(1466,32340979549720044529565710),(1467,1071984816164249742),(1468,9298280542512233480372),(1469,9335124487215729164461),(1470,139104933011688),(1471,616566986126441793166587314370),(1472,139104932921525),(1473,1139539913106481325),(1474,1090000867967975594),(1475,129208119705630),(1476,136905372663977),(1477,106663769268362),(1478,139104932790453),(1479,139104597016685),(1480,87421308977238),(1481,8781690634855624401031),(1482,15975150616248928559146),(1483,119310837670039),(1484,9003020029747459407968),(1485,1360184405452513322),(1486,76170812975762943304261788),(1487,9335174016363987894441),(1488,14020088509751939129404),(1489,8191075032089131860107),(1491,927828394320977935),(1492,12322888959833724805134),(1493,13577312602188029493265),(1494,34155733468823776722681870),(1495,7600896314770914394139),(1496,8855274911783164182555),(1497,12987070831177165439005),(1498,1080994218401956011),(1499,12322934001327489499150),(1500,1089968428347703312),(1502,1026919682966675591),(1503,8929034876926873976946),(1504,68915929865480813361356946),(1505,579413066993516285054074077322),(1506,589330187833995492820373520522),(1507,837768498281513018),(1509,343045836853340635631549657714880492486790),(1510,846779545692659851),(1511,810742502202261534),(1512,111225787599529898527817745),(1513,9335169527061367193780),(1514,73450914551757489147551878),(1515,8966189605742343676070),(1516,596759038582136557562832109744),(1517,15503966383),(1518,1360184397399375886),(1520,986391685037899935),(1522,8928926761944420720733),(1523,131407076417707),(1524,9335151511563211866284),(1525,8929278042715825545322),(1526,8191201148272062488715),(1527,16175194339),(1528,1139547611231781052),(1529,12550840480),(1530,1013432525933666450),(1531,878300895263449260),(1532,36574175493945280184918033),(1533,1071983717927747759),(1534,76473745663674069454127261),(1535,127558382452825),(1536,6774894316258092907795318414196783),(1537,134705611301043),(1538,16980074672),(1540,1121528813870096557),(1541,579423948580465087757011222722),(1542,7490215850328657715346),(1543,139104395681961),(1544,136904567423128),(1545,58639839069350577686372486),(1546,133051511005214),(1547,76170591776981236353024093),(1550,15772377295),(1551,1053963822531436699),(1552,128658296430698),(1553,9298276039463032750258),(1554,15436562490),(1555,1932097572630626336),(1556,15827869418528436387869),(1557,16980025520),(1560,801727605292286086),(1561,12148007059),(1562,12685058198),(1563,12550774944),(1564,623989485401600664824447459360),(1565,599232499111751435999570624679),(1566,132507124932784),(1567,16711819465),(1568,13023964328121953124412),(1569,1121530463741403303),(1570,8006612094401505280134),(1572,68915413320611904489668742),(1573,711652314142883979),(1574,1121530463741403286),(1575,725166407867940880),(1576,711652314142883983),(1577,1026915284316053651),(1578,9298276032309361516649),(1580,73450951463264431780536494),(1581,16979845277),(1582,8929296117045168758982),(1583,9003105614086855344295),(1584,1089973376486088873),(1585,12148007069),(1586,62871522033747764010164363),(1587,136905574195431),(1588,1121530463808897201),(1589,8265069165717538734161),(1590,12148064403),(1591,136904768397462),(1592,756692708932952094),(1593,9002722738840839970846),(1594,114852565094406981989916701),(1596,9335151503316136460449),(1597,8781677098768713244814),(1598,8486529193589360418918),(1599,1116991675178483832),(1600,309519165923789311318398599185),(1601,107212182732886),(1602,16242180192),(1603,13355924648408021327914),(1604,8043492070650799120522),(1605,1049431082355728518),(1606,1013430877135913114),(1607,846779546229465235),(1609,123705729695886),(1610,623996742166819326661630435495),(1611,41875550155608780908887368723178315808),(1612,76473708765689468830515373),(1613,1094501165839032494),(1614,124806650757288),(1615,1026923531391565992),(1616,8412526040113757872262),(1617,12550791341),(1618,1135041812513841332),(1619,8929151952371149840465),(1620,102816485335207),(1621,12617900201),(1622,8855364976073895190575),(1623,5111783788315420822729688700616904),(1624,9298240007917838819515),(1626,15906332845),(1627,15680295474736128458800),(1628,8412557564211637756058),(1629,68915929897006010752950418),(1630,1026923531391606929),(1631,747684409763840134),(1632,842270998262898835),(1633,12550750355),(1634,16308985991),(1635,1026923530921771158),(1636,1026923530921762951),(1637,1026923530921771174),(1638,72542080108000748101705885),(1639,9335174029561080225960),(1640,139103858811049),(1641,594283158688024219005331275946),(1642,113263121064087),(1643,75263934283211826116313222),(1644,1135041810500378803),(1645,8781501455634198216843),(1646,1058470170803429546),(1647,15100936345),(1648,626472622208523650349258932401),(1649,626472622208523650349258989748),(1650,76171182144862937689759914),(1651,8855148803289835233310),(1652,15503605935),(1653,102816351125675),(1654,1040456870798917782),(1656,837755298369495067),(1657,10604044318),(1658,711652314142826630),(1659,15436333086),(1660,103916399476766),(1661,126454441386014),(1662,16241639454),(1663,1135044011537268916),(1664,9298280542513910939817),(1666,1076490618572988554),(1667,1053941280395296874),(1668,11745435798),(1669,2292167328366708793777896890294289),(1670,1026919682631098536),(1671,76171477315282263801692328),(1672,927840490828922958),(1673,264946673646399610962649014289),(1674,711616023278788623),(1675,549693740342265188077213368406),(1676,8781708649257690808459),(1677,711616025426518031),(1679,1288112508703596570),(1681,46849454592792328503812110),(1682,106390084321065885076029457),(1686,136905574064281),(1689,103915124400214),(1690,11812446361),(1691,9298262498974652268700),(1692,309519165923789313518227292177),(1693,96217804775510),(1694,15101034653),(1695,1418650926796947470),(1697,88521222832144),(1698,14020088509750865256508),(1699,111225787599529898594918417),(1700,76473561128674390548431036),(1701,1139543212648169648),(1702,15200626080674470035473),(1703,1089998668676251814),(1704,1292559484488859662),(1706,264946977058585754074440089626),(1708,1012654901588333646378166329367),(1709,14020646961053199835196),(1710,1071985917487882413),(1712,11585037196439035723823),(1713,623997044361407791260415451303),(1714,1139544312159985845),(1715,86441553765684210439553055),(1716,1089973376486072489),(1717,9335174032310664642726),(1718,623994626214571113927941931152),(1719,11142306355109513519118),(1721,11142189231282564972561),(1722,2031858),(1723,29319698112917294823948302),(1724,1071979318673268871),(1725,1049461873043996824),(1727,14206428078128464511811598),(1728,1121530462668038296),(1731,73148129640482377456369810),(1733,133051510874142),(1734,9150674997646566547539),(1735,8486430094601315164241),(1736,12550774938),(1737,16241623068),(1739,1026923531391533210),(1741,1094503917571162290),(1745,10551893420373096783894),(1746,86441406191725022686732313),(1748,9335169524304802873450),(1749,8633923006042299809964),(1750,71335294353921087464898728),(1755,9298140877039728304144),(1756,134702188167317),(1757,8855419025868774957083),(1760,309517351944682983435171766286),(1761,29319845736439718850330655),(1762,5111707005502257938957118606663696),(1764,70424098393610353373347857),(1766,1089998115900391593),(1767,76472232863998246252265550),(1774,8486529197437449765032),(1775,981871590655615111),(1778,37782510941182860168790047),(1780,9150639005139001606187),(1781,133054732378190),(1785,9298280528218313679027),(1789,8855491110951476633678),(1791,8412526040113757782044),(1792,1982694),(1794,1139540462795194525),(1796,9187559539076997996711),(1797,9298212975316300472413),(1798,71335294344913888814252206),(1801,75264229480686291741327529),(1802,940910600448647946072283250748),(1803,136905507012789),(1805,626468994766882928522834706588),(1806,1026919682966642856),(1808,9335169527061702672557),(1809,10551803340134145040398),(1812,279806791001833856837592784913),(1817,139103456174248),(1819,111230030490276790972842000),(1820,702640713216827423),(1821,1139547057851531384),(1822,1139544862251368629),(1825,874055188570876486348399919118),(1828,133605830926517),(1829,6369300612288459218998474782474287),(1830,6369300612286688061334925932847151),(1831,747786513489713412628992614414),(1832,8855491099955487432747),(1833,41875550224941885146564326238527291406),(1835,7600896314764337471503),(1838,37222562414920511100912505753277169711),(1841,11141374105),(1843,264937001834009812461609500686),(1845,16980517094),(1847,136351522848936),(1849,76171477315285016003379378),(1850,148570638214948524917793144846),(1851,1080963428250927248),(1852,136905574203633),(1853,136905372377267),(1854,911196411325873973292039536657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1314897 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x318c021c3210331 0xca60da89b50666 0xdc42fc8d6d0331 0x318c19b830f0642) (w 0x17640da84ef0666 0x248c01f84f304ca 0x140a1b8c03f036a 0x34441f88d07095e)) (q (w 0x42c14487ef0802 0xcdc18783210fa6 0x13bc276833318c6 0x25ec45e410b836a) (w 0x21c21cdc7551186 0x18d431f87451756 0x22f21d6c6590736 0x42a1d7c8c30a06))) (q (q (w 0x994010832908da 0x42e01f837109e6 0x22da0f2c1e510c9 0x35141dac8770c76) (w 0x283c309855503ca 0x382a202c64d0c92 0xbbc5ea83ad0452 0x257447f89450886)) (q (w 0x1a0433e8729080a 0x277437c86f30de2 0x26fc5ff80fd0566 0x86411082e505c2) (w 0xcdc183830f0512 0x42c0f680bf076e 0x8433681b506e2 0x13bc27684f304ca)))) (q (q (q (w 0x319c0f2410b807e 0x222418486590c26 0x1bc439488150f1e 0xdc627989bb09fa) (w 0xaa41718e7b0331 0x26d419983310316 0x17c40de8414875b 0xd641958257066e)) (q (w 0xe1c5ce848105a2 0x167c325864918ce 0xc1c32c865b0c26 0x23243898b9c888f) (w 0xacc113838f117e 0xbcc24785e50846 0x218c093867905e2 0x111c41388770f3e))) (q (q (w 0x1ca41b883ad060e 0x1bbc37886810dc6 0x8433684fd0df2 0x42c4dd84ef04ca) (w 0xdc601f84ed09e6 0x85431d846b0ee9 0x111c15987310d02 0x157c1988b9d060e)) (q (w 0x118c5ff888113ca 0x994010866d06e2 0x13cc08589bb09de 0x278a1b8c03f09da) (w 0x327c0cc82e30616 0xfc4da83711686 0x343c4e28d6c86e3 0x6f415482e3057a))))) (q (q (q (q (w 0x13bc19983310316 0xd541ac8b08875b 0x151c1e48431055e 0xb645ce85250c1a) (w 0x7c416889951c92 0x134427784ed0cda 0xacc31a81e28793 0x6f47398e4b0062)) (q (w 0xcdc2ba85ef1302 0x7cc12b825f04a6 0xeb418383c90656 0x1a04277866d1aea) (w 0xdc423684fd0df2 0x42c4dd82650042 0x78e01f84ed09e6 0x64418585350019))) (q (q (w 0xb0410881e112ce 0x78c108c4ed09a2 0x78e01f83711aea 0xdc6443863510c9) (w 0xeb63c6890310dd 0xf26428807b0e8d 0x8a445f87a30f2d 0x180c3f844318062)) (q (w 0x151c67f444798b2 0x3394223852908ab 0x96c13483c90862 0xac40fc87e10566) (w 0xa2417282e31cee 0xcc4055818b037a 0x13b433682650666 0x1e1456e444789de)))) (q (q (q (w 0x9ba22fc4ed15d6 0x220c3a383c90526 0xc421882ee8793 0x26047048e0c8863) (w 0x7e415983c90862 0x62c0de82e505c6 0x95c12f8253066e 0x994268845f0332)) (q (w 0xc1c4da84ef09da 0xc6c6fd88628ac7 0x9a46728e510bba 0x151c19b82890fc2) (w 0x7e4324818b0ab2 0x19b44ca82d9186a 0x13b4279810b1376 0x10c22bac03f09de))) (q (q (w 0x6f417183c90566 0x151c19b8e0d0316 0x33fc12b825f03f2 0x38042ba8199137e) (w 0x19f422383070ac6 0x1be4379894b0d02 0x42c4dd826509fa 0x26d427781e309e6)) (q (w 0x38da1e4c03f09da 0x6f4144807b0f86 0xc1c19983310156 0x252c33e87290cb2) (w 0x184c37c86f30de2 0x22043258559078a 0xf242318bff0b62 0x42c4dd82650042)))))) (q (q (q (q (q (w 0x13bc0f184ed09e6 0x364467643c5807e 0x6621e4c18b030e 0xac2218c30b061a) (w 0xcc40c381bd1b22 0x26d41e284310666 0xf160f1803f04ca 0xb8c39b82b30f45)) (q (w 0x2ac0c581bd00f6 0x92410a40ab8666 0x392a10ac6f90d02 0xfb42928a270c6a) (w 0xc1c10a82b30322 0x252c37884d10156 0x23fc4ae86f90d02 0xdc42778443128a))) (q (q (w 0x18d41d640ab89da 0xdc44a2895d1c96 0x1f40558d74842b 0x13b408589bb078a) (w 0x840f1803f09de 0x35d410884f304ca 0x2b5a03ec03f078a 0xf2417282e30582)) (q (w 0x49402f83370316 0x2f2a092c1ef03da 0xb0466281e1028a 0xcac0928d7509a2) (w 0x1f40f681eb017e 0x1f601f84ed0216 0x117c6c981ab06f1 0xcdc12b832b18a6)))) (q (q (q (w 0x844da83290666 0x1f40cd84f304ca 0x318c737410b807e 0x1abc728826883c3) (w 0x85427c86bd07e2 0xa2423684430156 0x41415784ed1376 0x7e427784f30042)) (q (w 0x2e747248525132a 0xcdc12b832b05a2 0x99403e819b0666 0x6ac3c540ab807e) (w 0x2ac6ba41e38ed2 0xccc19b825703c2 0xfc085807d0336 0x1db4257877e8157))) (q (q (w 0x1d52085cdb7035e 0x1d431a877d035e 0x846418887083c3 0x1afc48f84f907e2) (w 0x26ec47f8981042a 0x6ac3c9424989e6 0xc2c18681b70ebe 0x840558b3b061e)) (q (w 0x2ae03e84f304ca 0x78437887290809 0xb945ff84f901fa 0xab410c82210f86) (w 0xedc19b83070216 0x1f40cd80ab017e 0x19b401f84ed09de 0xfe27982650042))))) (q (q (q (q (w 0x207a03ec995137d 0x1a5468f40ab8136 0x42e08f80dd05c6 0x12042cf8c3f13f1) (w 0x1934309844b0caa 0x74a0d5c55f18ce 0xcc01f41b78426 0x287418e8d108067)) (q (w 0x1f0c01fc1c50666 0x74e19388591606 0x2fbc5578ac30fc9 0x71424242138b8a) (w 0x1eec3e287c30fa6 0x9944da866f0426 0x2c0c10342138a02 0xcc2103c7bf11fe))) (q (q (w 0x171415487950642 0x1eec2b687c4864f 0x84c3378a1d064e 0x74c1f88635040e) (w 0x2ca2109c5010c76 0x1d4c70088c10abe 0xfcc1f882131aea 0xfac31c863b03a6)) (q (w 0x83407f41d38a02 0x84e55782e105c6 0x74e25e810103a5 0x2e9a193c635040d) (w 0x23ec0778181007e 0x1ee201fc1010f56 0x2e9c3db89071572 0xccc14481c50c76)))) (q (q (q (w 0x36943c08a2f0662 0x239c4a58265007e 0x12f40e983298df2 0xeb659987e483a7) (w 0xcc42e882a711c1 0xaf41d683210cde 0x18ba09dc13b0426 0x7141998321063a)) (q (w 0x4ec3de80ef026e 0x18d431c810104ca 0x2aec3ca41378c76 0x12b431d8a19026e) (w 0x206209bc1d3097a 0x764298889f0afe 0x7ec368869f0696 0xeb40f9835f06ee))) (q (q (w 0x11841098339057a 0xe6420f842d0852 0x1f6425384a50746 0x18d431c83d504ca) (w 0x76435b413b8c76 0x4a460e87011176 0x208c42287e71182 0x20450c813b0253)) (q (w 0x3bc5208181023a 0x8c431d86390202 0x239c37087050c76 0x4dc28086f90dde) (w 0x74c25d84b9095a 0x4ee55d88fe826f 0x66c37a81a518e1 0x4de080813703a7))))))) (q (q (q (q (q (q (w 0x188a01fcda5007d 0x56418480270356 0x18ec19487bd0f6e 0x1e9c3d588e50c72) (w 0x239c08084f3007e 0x13f437887290df2 0x71450e403f826e 0x1d3415e87e502b3)) (q (w 0x19bc2e88aaf1362 0x18ec50c81291666 0x20413286390c6a 0x3bc520818100ee) (w 0x1bbc38286f911ce 0x4a601f813709fa 0xfc094863b0461 0x218a01fc10103a6))) (q (q (w 0x17142e888c50fc6 0x69431d88b70cde 0xfe01f87c10253 0x369209bcb0303c9) (w 0x13f440886f911ce 0x6ae0d284af1b86 0x214409b87e31105 0x100209bc1a50356)) (q (w 0x36da0d5c321063a 0xcc40e2828908ca 0x382c2d081ab0666 0x26ec0f288831572) (w 0x20820e9c4f3095e 0xcca0fdc8831b86 0x37143c781c50356 0x2aa0d5cdc3119e)))) (q (q (q (w 0x71419983071572 0x205440e873f077e 0x60403b81fb0356 0x1be437888e70e52) (w 0x4dc50c81d309fa 0x69401f863b01de 0xb845cd83308157 0x2b3c17982b3060e)) (q (w 0x382c49786af0452 0x4c455c86950d2e 0x222445b8dc314ba 0xfc31d80ab104e) (w 0x110a01fc0ef034a 0x1142055c033064e 0x2e9c42c874d07e6 0xcc41958b371606))) (q (q (w 0x7b431d8033055a 0x1f0c6bb41ab83d6 0x40c4eb41d3974e 0x74c118c2ab03f7) (w 0x6ae0f581ed0356 0x22bc193c2931901 0x19bc2e888b10e9a 0x307431d846b034a)) (q (w 0x28640f581ed0462 0x3bc0d281ab0ca2 0xcc2358651007e 0x382c19388828357) (w 0xca632884af1b6e 0x6042b880770e8d 0xca427e86f911ce 0x11ac0d281010742))))) (q (q (q (q (w 0x4dc50c823101de 0xfc0f681eb0356 0x4de23580330ca2 0x25f20d5c3250499) (w 0xc7c71982318fca 0x93630c843f149e 0x69442f87e31181 0x3604126432988d6)) (q (w 0x26d419483398c32 0x40427980ab002e 0xce2055c639034a 0x174447f8e01113a) (w 0xcc279866f0156 0x11ac01f863b0202 0x81c221403f8066 0x25941c3839c8157))) (q (q (w 0x4a2103c66f16fa 0x22c2094c46b0066 0x2df42b388590fc6 0x11ac0d280170652) (w 0x2ac19cc63b0c72 0x18d40d281010066 0xd2e09b803f0252 0x1d041bbc56f0901)) (q (w 0x39c1d1cb7d12ca 0x30742e88e01076f 0xc9424f43bf8cde 0x18641d085d117d2) (w 0x38021e2c63b0cde 0xf121e4c1ed1b9a 0x28642e888ff077e 0x4a41a583c90cde)))) (q (q (q (w 0x13cc09b803f03d6 0xfe0d281010066 0x84c2a68ac30021 0xb045ac836312ce) (w 0x2c0c1944129936a 0x99433781291c02 0xfc31c81010066 0x69408080330156)) (q (w 0x4a433740ab8c6a 0x4de55d8e008253 0x40401982650252 0xcc09d80ab007e) (w 0x163c3f640ab8156 0x2a3406782c51486 0x19bc17180ff0016 0xce2094c2c1198a))) (q (q (w 0x380421b866f0ba2 0x2ac0f681c70252 0x4040198265007e 0x12047198740807f) (w 0x25946c08387087e 0x742055c61916fa 0xcc4153825b1c0a 0x7c4710413b8666)) (q (w 0x170c2d38a16838f 0x8d618682348427 0x2aba162c0331431 0x5942ce4329997a) (w 0x34343f48b1d0666 0x71c64f82ff0602 0x71e18887d1002e 0x3fc54680cf0955)))))) (q (q (q (q (q (w 0xce617082e30406 0xd2e0f68dcd0a51 0x1844101842d01fd 0x1e321dfc2e105c6) (w 0xaa400c83310642 0x1f3c41688691026 0xaf41e2c69910ee 0x10165818aaf0566)) (q (w 0x180c3038d810941 0x19436e442d8b1a 0x1961c78bad07b2 0x94412d842d0b36) (w 0x71419887450512 0x2141f8878d1a66 0x23fc4388a1d0032 0x20b44348813109e))) (q (q (w 0x13cc34c88770f9e 0xacc55c81a50202 0x19bc55c8aaf057a 0xcc0d2803f080a) (w 0x34cc198443184ca 0xfc44778c390512 0x21bc43880850b42 0x13cc43b8813109e)) (q (w 0xb842a68610887f 0x5f40428bae888f 0x10c421f445f8302 0xcc0d2803f080a) (w 0x1aec1ec443184ca 0x8a415983f305de 0x213c43783bf0e8a 0x2e9c253838f1026)))) (q (q (q (w 0xcac59b816302d6 0xcdc19880e7060e 0x7b41568b031562 0x163419c416383d6) (w 0xddc324416b877e 0xce621480d90c96 0x4742568e4309fd 0x1941bbc4ab0942)) (q (w 0x40c3a282930672 0x694080803309e6 0xfc42783f1010a 0xacc00c878d11fe) (w 0x21dc0d28ab902d6 0x204c434882d0f9e 0x404218816310e2 0x196019803f0cde))) (q (q (w 0xa241498d43066d 0x21bc2d088ef1872 0x21c404283f100ca 0x13cc43b8813109e) (w 0xfc2188163034a 0x23ba032c0330202 0x1d14144807707f6 0x1e3469981c50662)) (q (w 0xaf43f28019143a 0x1f3c1328aaf0566 0x5ae4358869105a 0xfec19cc29311dd) (w 0x714031443180ee 0x1e34218874500c7 0x5ac1df82b30032 0x307455d886f01ce))))) (q (q (q (q (w 0x20b4434881310e2 0xcc50c88770f9e 0xcc415581d082d7 0x7ac0f6832b0666) (w 0x4040b58064877f 0x21c2032c03f034a 0x1794531886f1562 0x1a5446a898b0dde)) (q (w 0x213c09884af1ace 0x5ae43288771026 0x97c230c25b0661 0x1a7211bc2370b36) (w 0x1524326449f895e 0xcc466683328973 0x308c30581f105b2 0x12ee2e282e10a9a))) (q (q (w 0x158e32485470c1d 0x15b606c87f30c95 0xefa2b8c0d90c91 0x5aa1dfc2ab0182) (w 0x19401f81a50066 0x11bc238833c82d7 0x2b3c24684fd018e 0xecc497898b0dde)) (q (w 0x291c020869511aa 0x4c425781a514ba 0x247c6928744867b 0x1e3435f887102b2) (w 0x1f9400c8acf078a 0x3a417182b3057a 0x204c1d0886f067a 0x1f3c416886910d6)))) (q (q (q (w 0x694019886510ee 0xc7462443b38bee 0x15d60ac81c50666 0xeca281c2930a05) (w 0xece0b58065007e 0x21a4409833d10dd 0x2aea19ec86510ee 0x3a419e457f8066)) (q (w 0xe8403285f7007e 0x10f20b5c16b0066 0x21dc409874517fe 0xb9410e84f310ca) (w 0x40427983bf02d6 0x1961d98065007e 0x5ae0f68c9505c1 0x19219ec54d01cd))) (q (q (w 0x40401982650252 0x74418e833080cb 0xece0f88b070562 0x2abc21ec0331571) (w 0x2c0c21f458d84ca 0x99455780331576 0x12f408f89d28b3b 0x6942c6859c8b57)) (q (w 0x157c700458d807e 0x643c681c50766 0x1f3c41688691026 0x1924279826510ee) (w 0xb1c16882d50666 0x4042c682b301a2 0xece032803f034a 0x163631886331165)))))))) (q (q (q (q (q (q (q (w 0x2c0a2cecbe51191 0x18cc3aa45ef8066 0xecc6ba45f991c2 0x157c67f43b380ca) (w 0x182e6378cfe8c03 0x183e42f83f30ea5 0x140430786371b1d 0x2e9c13786b1123e)) (q (w 0x17ac2f38463131e 0xcc43258289055e 0xb416382d105aa 0x9942af86e7000a) (w 0x358a002c1f90066 0xb94305800507fa 0x179e01989b505c6 0x22a446580190f39))) (q (q (w 0x17ae41288490fd6 0x13f428083f11391 0x395c0ea84968c1f 0x125e1378269010a) (w 0x230a308c0851759 0x232c3aa88bd0862 0x8a445f4615904a 0x179c6ba461f904e)) (q (w 0xece03281a50766 0x179e46386371169 0x7b46e646238b1a 0x1941e483b28ce3) (w 0x26d45a18ddc8767 0x2d0c15c86988d13 0xecc2f7803f155e 0xfc46bb468b84ca)))) (q (q (q (w 0x1a46438884f010a 0x96234dc2b90fd1 0x33fa34ecc9f197a 0x2ae4337869b0a92) (w 0x1a42350c2e50d3f 0x69401f86bb81d2 0x2f7419846c38d16 0x1be4187894b0da3)) (q (w 0x1f0c583850103a2 0x1b662798265174e 0x1a745998631114d 0xb8c17281f90db2) (w 0x69403283b30d86 0xcc55d868b0202 0x26d434e82e08d87 0x26d41bd8aae8d3b))) (q (q (w 0xd541c38b7886f7 0x2abc15c8cff0ae6 0x1b86319889c8dbb 0x1b0c13286dd0c45) (w 0x1b0e1d980650d16 0x188c380c1ed1a01 0x230a382c0331606 0x21823c2c8c10c62)) (q (w 0x239c6d147899bd6 0x1e1430786f90f12 0x74c1558331061e 0x10dc67680e91576) (w 0x7bc0f581ed0066 0x230431b88b08f13 0x216431b885e8f1f 0x1be44738da30f67))))) (q (q (q (q (w 0x1f16074878f0c1e 0x1f6625e8c4109f9 0x1f8646488bb0f36 0x22dc45787d90f29) (w 0xe843c787e10c6e 0xb94183830f0f8a 0xcc02f8ad70662 0x1c143c481ef03da)) (q (w 0x1b0c38287890c46 0x1b0e0d280650766 0x1d12382c10110b9 0xa242d888710b52) (w 0x327c0c082590d2e 0x1a7c34e82e1174e 0x156401989b504ca 0x21c23c4c4630c9a))) (q (q (w 0x21dc2d88865093e 0x1a840748788893f 0x13cc236803304ca 0xecc03281a50202) (w 0x16c6345803f0d86 0x4ac09780810ced 0x239c367817d0302 0x195455f873107ee)) (q (w 0x219443885a1095e 0x1f3c416886910de 0x2aec2d8408190ee 0x1b74236412b8066) (w 0x13cc132868b0256 0x1b0c1d980650202 0x19438087048257 0x11b2097c12b0d86)))) (q (q (q (w 0xfde23184f3157a 0x2022d8cc211175 0x3a4252849f0742 0xb845b682f9088a) (w 0x1564309862b05ca 0x19343258ad70662 0x7b4231803300be 0x4bc1fb846d03de)) (q (w 0x1b0c23784710256 0x40427980650766 0x1ca032c03f034a 0x1b843f240738646) (w 0x19bc2e28e6a8103 0x377a097c0330257 0x27a21d9c1650932 0x17bc31143f7863e))) (q (q (w 0x19224cc017088b 0x303c0e3412f825e 0x2df42b380aa838f 0xcc55d86ba893f) (w 0x146c09d86988cab 0x81417182bd0cef 0xe4c308468b85ca 0x21c4437884f10ca)) (q (w 0x13cc32a868b0d43 0x19560198abb1572 0x21472b813110a1 0x9b2345c18102fa) (w 0x252c3528271036e 0x14041ca86f90cea 0x8a404283f10c22 0x21bc42780eb01da)))))) (q (q (q (q (q (w 0x20b443886911026 0x1952075c1a50f9e 0x4bc01f81a50202 0xe8c47f40ed80ca) (w 0x6de0738b2b0cee 0x1e3447f832517f9 0x21ac0db88651476 0x4ea0dbc4f3105e)) (q (w 0xfe45f4413b8646 0x25943f98608872b 0xe840db43f98c32 0x40407480330d76) (w 0x194097803f034a 0xc9467841b781da 0x86428083311c86 0x213c34c808507e2))) (q (q (w 0xb94279813b10e2 0xeea308c2e3057a 0x204c42788650262 0xc8c38c43bb90e2) (w 0x221c267879c8ceb 0xeea267c8611186 0xfc0d281010c22 0x6dc0768065025e)) (q (w 0x23fc1d18206836f 0x1fc2103c3a101ce 0x81c0db43bb8c32 0x194019810109e6) (w 0x259423640ed81da 0xcc20dbc46309e6 0x81e1708aaf0432 0x19408081b701d9)))) (q (q (q (w 0x192c2a48d6a81db 0x2ae407541b78c9a 0xfc097853d0066 0x1846019866e81d7) (w 0x3ae0198abb01d5 0x6de23181b70cdd 0x1b3c0c08d5902fd 0x1984358839112a6)) (q (w 0xfc41988289120a 0x22a46f488bd010a 0x38471d88490fd6 0x19c40db88d70d0a) (w 0x2ae40d2810109e6 0x11cc238846f04ca 0x19401980eb1576 0x3802070c0ed025e))) (q (q (w 0x1afa070c0e101da 0x21442740eb984e 0x13f437c88e702fe 0x19bc6828b01095a) (w 0xc0402a811d0066 0x3b618888f10582 0xd145468cc503b9 0x1542eb858f1486)) (q (w 0xc4447882c10602 0x3b45f8846c836f 0x13cc13281b71a0a 0xcc33781a50202) (w 0x23c4160830100aa 0xecc0ee40ed8622 0x6de5468b01066a 0x290c12a8251068a))))) (q (q (q (q (w 0xe842e880e70486 0x23c4180805501da 0xcc132866f0582 0x384188812f007e) (w 0x4ec67640ed80ca 0x13cc34886a101d2 0xcc55c83110fa2 0x32e40b28b008277)) (q (w 0x327c0e8825104b6 0x19342a482e10d3a 0x1f441988333157a 0x4ec2318ce30622) (w 0x99455c866f0d36 0x4ee188803309e6 0x32f40fc82190db1 0xca21c8c2e305ca))) (q (q (w 0xe4407481d30556 0xc443e88265180a 0x5945aa43298276 0x32f464f81d11706) (w 0xccc3268221155e 0xe4618887d10662 0xb8c1728219193d 0xece18887d1180a)) (q (w 0x19bc2eb83910c45 0x99409d832908c6 0x694080803309e6 0x194070812f007e) (w 0xcc09b403f81da 0x125201fc03f01da 0x19601f80331606 0x1e04070cc290d7d)))) (q (q (q (w 0xcc41838a2f1ac2 0x2abc15982bd159a 0xcc55887b904ca 0x184c0af8a4a81db) (w 0x1ce45d387af060e 0xefc0b183310c92 0x2c0c07682ad0ad6 0x1e9c080803309e6)) (q (w 0x19601f80650f82 0x1943de85ef168d 0x17bc67d4065807e 0x19601f80650f7e) (w 0xa2467380c10f01 0x1eec2d08a0116ca 0x3b60138cf68183 0x1ef431b8ab90f6d))) (q (q (w 0xcc06087b901da 0x1eec1f887c10f4e 0x1bcc33e803f0f56 0x1943dd83f10a02) (w 0x28ba032c03f0f56 0x28ba060c3330206 0x4042798333077e 0x1bd40668739007e)) (q (w 0xfc08080650336 0x3060e280c080cb 0x19601f871500c9 0x1bd406680c10e71) (w 0x3b61628064819b 0x1ce2097c57f00c9 0x4de3dd8ce708ca 0x12f418489f709f9))))))) (q (q (q (q (q (q (w 0x30455787810566 0x9942d08137077e 0x1e9c3e0810109e6 0x4bc01f80ed0f76) (w 0x3041d087b88183 0x1c54032803f0066 0x19601f8101019a 0x404032849f19f9)) (q (w 0xbc2060c03f09e6 0x1a043d780ed8482 0x14042cf86f915ee 0x1ea43da83f1018a) (w 0xe841db412f8f4e 0xacc09787ab026f 0xb842b98307064a 0x31cc23183870662))) (q (q (w 0x2df44b281750776 0x1eec06684f30c32 0x1edc60a87b7002e 0xfc08080330182) (w 0x19601f895f00ca 0xbfc17180cf0e15 0xb046628cf90602 0x1c0434440c18f52)) (q (w 0x3060608cfc819b 0x6da01fc03f00ca 0x290c180825104aa 0xc4416089a511e2) (w 0xaf425e810a80cb 0xa9c0e2875f0eb2 0x1d7a085c3310666 0x16ac3ac8159063a)))) (q (q (q (w 0x1de421887350216 0xfc3b1877f0eee 0xc2403b8b148217 0x22e45d887990ea2) (w 0x137a097c8c51042 0x1d3c08f80770172 0x1cda05cc81f0f2e 0x1684232873f0b56)) (q (w 0x1dc27d84de82bf 0x57c41387570452 0xa240e5812f0172 0x69652f83310666) (w 0x6de59a83210fa5 0x2ec43cc80e11381 0x231441088b9036e 0x2cd41908d0681c3))) (q (q (w 0xb8c473829a858b 0x6427e82b30df2 0x227c1628797097a 0x207c45f883d0fbe) (w 0x10e59a80428537 0x2654194c3fd0c91 0x2cbc39b43918c3a 0x57c1498b410e7e)) (q (w 0x1dc1498b1482bf 0x209c3cf8757023e 0xcdc0e583b782be 0x10c1c8832b04ae) (w 0x69418380e10536 0x2c0c55c89b50216 0x2e5c2a9410b8066 0xb8432486031576))))) (q (q (q (q (w 0x81455e856705ca 0x38e4021873487fb 0x11be0cd8333034e 0x11c63af831d0de9) (w 0x11c402183910655 0x66c199833704ae 0x42c239c3fd136a 0x42e01f803307fa)) (q (w 0x16ac39a81c50eb1 0xccc58187790862 0x114227dcab90eee 0x10fc33bc08507e2) (w 0x2c0c55d87790ed2 0x1a160198ab9007e 0x57c4a58905104d 0x183c5d380b90df2))) (q (q (w 0xa245818abb025e 0x297c19983310396 0x1f9205cc0331572 0x2cd425d83211336) (w 0x18d421f415f84ca 0x183c37c86811c9a 0x2c0c55d80e102be 0x1a1405c829b0cde)) (q (w 0x57e0198ab90216 0x1cd418380771ce9 0x1ddc1df822909f6 0x2ae427987630efe) (w 0xb8415982e501d2 0x2aec0e9443f840a 0x70c19b82ad0556 0x3a421f80b90656)))) (q (q (q (w 0x7b40f5820505ca 0x2e6019803f02be 0x13cc39a83bf08e1 0x66c199833704ae) (w 0x1d2c59a842e82bf 0x2802217c1a71c72 0x2e5438d873109ee 0x6dc5e387ef0452)) (q (w 0xa241838b35058a 0x66c199833704ae 0xcdc12b842f055e 0x1d120dbc19b0666) (w 0xaac30a82c58c6a 0x57c0ad81b7055a 0x66c0d081a7066e 0x2ae4085803f0172))) (q (q (w 0xa4c4b740b98066 0xac2085c07709be 0x16ac3ce41b784b6 0xcba217c8c3117a) (w 0x33c443e432f8656 0x11c61908332887f 0xc84317863118fd 0x1d7a25dcb3514be)) (q (w 0x5640e284f7890a 0x16ac39a84fb8eb2 0x1dfc3bc87770862 0x10c52f460f8ec6) (w 0xb641944685936a 0xa9c1958691932a 0x3841db81cb066e 0xcc0d283070536)))))) (q (q (q (q (q (w 0x10f42f7860f0d0a 0x38605c8671007e 0x1a1407081a11b25 0x19c421e85ef0c1e) (w 0x2e46ba803f0172 0x3860798a448173 0xa2434a867b0661 0x8a40d38d1315e6)) (q (w 0x219440981a58262 0x6214dc86f0e8a 0x204441488550f96 0xede15988630f16) (w 0x19ee34a892f1381 0x1a7673b82d90661 0xcdc19982571a6d 0x11441db46a18396))) (q (q (w 0x15245d387c305c2 0x1934019866f1576 0x118c55e860f0d0a 0x11cc21e85ef0172) (w 0x204a1dbc033007e 0x1d14239c8770862 0xedc352c99110de 0x118c21e864d0a7a)) (q (w 0xa9c19543b78172 0x72c19b83330d77 0x183c3428aeb076e 0x17bc05c8463157a) (w 0x32b21dbc03f087a 0x1f0c07489a908a2 0x263c3528117174e 0x152c229841d0076)))) (q (q (q (w 0x18ac0fc820d0a92 0x13cc237869d137e 0x26d4132853d0066 0x183c32685650c96) (w 0x17bc05c8463157a 0x1a841db803f087a 0x2af4325860f0d0a 0x17bc05c8463007e)) (q (w 0x10c439a43b7887a 0x1d8c3bf87790eee 0x1d14239887088df 0x1854234847390de) (w 0x13cc1df860e8a7b 0x17bc21e83b70a7a 0x195a2a5c03f0172 0x2e542d087310c82))) (q (q (w 0x1fbc3e98c7f0452 0xa241558d07178e 0x2cd452f8337060e 0x2092307c1590396) (w 0x204a217c8cb085e 0x21c43c688770b56 0x183c217846910de 0x17bc05c853d0a96)) (q (w 0xd2205cc3b7087a 0xa4c0d3810b0a82 0x9bc2a183da876f 0x1c6c388894b130a) (w 0x1da2217c2931756 0x19342ac842f0742 0x1de41fd83b708c6 0x1cd43ba80771562))))) (q (q (q (q (w 0x74a1dbc03f0066 0x86417280e90d1e 0x14f60e18685066e 0xacc0fc8b41092d) (w 0x239c17182e502fe 0x74c37c80e91296 0x2e429e89930a02 0x1a1224bc7c3174e)) (q (w 0x13fa29ec1c315b6 0x235402b86ef182e 0x3e4571845f046e 0xd341c5811701d2) (w 0x15cc06c8c031b72 0x26d42798aaf0fca 0x264c575864b0f86 0x125c231864d0a7a))) (q (q (w 0x9940198ab10742 0x275a08bc0b9076e 0x45c11bc1eb0442 0x118c3268aeb0a7a) (w 0xedc55883a1092e 0x33fa08bc0330172 0x26fa1c5cb350a7a 0x192a22fc9b515ae)) (q (w 0x1a741bd8b07021a 0x2ac408b845f03da 0x2e40198265076e 0xacc00c84fa822f) (w 0x1dfc0af83bf155e 0x1dc43ae87650ec6 0x2aba0afc0a509e6 0xa9c021832b05a2)))) (q (q (q (w 0x72c19b83330556 0x9944da811702be 0x1dd2021c0b9007e 0x10c47f41178c66) (w 0xb44d540438172 0x57e6308336805b 0x2b64467437b960e 0x1dc436987590032)) (q (w 0x13da1dbc7650eba 0xefe0e28159077e 0xcba24bc08118fd 0xcbe0f681eb0556) (w 0x13de5578c3b137d 0x2abc27b82d10665 0x18ec20244fb865e 0x69c05c877504ca))) (q (q (w 0xfc021846f0e6a 0x18ec0b144058066 0x6943b68a19080a 0x1d8c019846f0e6a) (w 0xfc3ba80430eee 0xfc27983bf0172 0xedc08f867a82c7 0x18dc3bd41a58eb2)) (q (w 0x1dd40d28163076f 0xfc3b1877f0eee 0x125a0b1c0b90086 0x1d320d2ca5f0642) (w 0x207445b88af0862 0xaf40d243bf9162 0x10161328685155e 0xab41df863b08e5))))))))) (q (q (q (q (q (q (q (q (w 0x10140e18337077f 0x1a140d28aae880b 0x99459a83370556 0x2041d641a58386) (w 0x99455782bd0103 0x2e40d284048863 0x1e520d2c1630086 0x1f6c41c889b0032)) (q (w 0x11ca00cc81d116e 0xaf4021863b078a 0x99455782b30032 0x6605c81a51326) (w 0x7ac19583bf0661 0x10c00c83bf83da 0x10c200cc1a50172 0x72c199833704ae))) (q (q (w 0x69400c81cb065e 0x2faa00cc1630172 0xe2c25d41a58b42 0xcbc0f6815e865f) (w 0x57e00c81630386 0x434158800505c9 0x192c32483310666 0x13dc16a81f105a2)) (q (w 0x2e413283bf155e 0x264c00c81630086 0x6405c862302be 0x140e584fa800b) (w 0x9940b1801902be 0xfec50040058172 0x2e543dd87390e36 0x28bc1448acd0556)))) (q (q (q (w 0x2cd452f8337060e 0xfc3ad81c30452 0x1e9c01387b90f82 0x29cc6334019800a) (w 0x339c69c404396d6 0x12f439c80430f76 0xcdc1c886ba8087 0x1ee402181cb0666)) (q (w 0x1e9c3c08309004e 0xcc00c895f0f82 0x33f4002803f0eb6 0x160028cf7000a) (w 0x1df433785c5022d 0x1401f8033002e 0x190c35989048033 0x1dd455c86550eee))) (q (q (w 0x1d8c01986330c6a 0xcc414483330336 0x1cd41fd875b00ee 0x1df400c87790356) (w 0xfc3b3877317fa 0x9e002832514be 0x118c35586a90c99 0x26fc0fc810b04de)) (q (w 0x1df2021c3fb00ee 0x9c3bd80430c62 0x66c14487351cee 0x99419983310356) (w 0x297c00c87790eb6 0x9e01f8005064a 0xe1c42081370ae5 0x2df44b2849f08c6))))) (q (q (q (q (w 0x1b4c002803309e6 0x64013803f0eb6 0xde200cc03f08ba 0xcda00cc019007e) (w 0x25940ba83bb0c52 0xd14263824c8087 0x151423b86090212 0x186402185670aca)) (q (w 0x21d2021cb7d12ca 0x218404283f108a2 0x23fc46180331576 0x19bc599812b0086) (w 0x10c3ce81a10066 0x2ccc019866f0256 0x2e60028019004e 0x42e0198ab911f9))) (q (q (w 0x24bc357845905e5 0x8a40bf86950d2e 0x110c4378cf1010a 0x42c47e8abb12ba) (w 0x18d431e8033004e 0x6843c6410b8172 0x2e401386350216 0x42e14983488173)) (q (w 0xc7c095c2ab1bfd 0xccc19b8a1d0f26 0x4de0cd81a11c72 0xf5c31c84b11109) (w 0xa6c0e583bc82bf 0x217a0afcd9302be 0x58e31c88c10cee 0xcc433581cb036d)))) (q (q (q (w 0x146c23e84c70666 0x19c46ba815f105e 0x58c13280331572 0x126459986110ba2) (w 0x1401380190172 0x35d20afc0b91c02 0x4dc0af80b90c7a 0x19ba013c027000a)) (q (w 0x362c05cc0170086 0x1400c87ad0f6a 0x9c4af80270066 0x1a6c4b3875e800b) (w 0xde455c82c107fa 0xfc019800504ca 0x1dd409483b68033 0xcc132877d0032))) (q (q (w 0x1c0a00cc005007e 0x259c34d8447001a 0xb8c55c8b330cde 0x9e5ac82050582) (w 0x9642ac82890635 0x213c25e8ced0c16 0x58c43b887115ce 0x2aec0028a931b26)) (q (w 0x2ccc5818d750066 0xcc0028019004e 0x534267413784ca 0x1bb41d085c31466) (w 0xcdc086864d02d6 0x19bc4db82e3043a 0x2d6466283631936 0x4dc01982650582)))))) (q (q (q (q (q (w 0x380400280191526 0x296c3694019826e 0x17c6ff41378336 0xccc19b830b061a) (w 0x1e720afca93136a 0x68409b815f1526 0x6600280190336 0x1d7a09bc6310ef5)) (q (w 0xb0434d896702d6 0xcc1328ab9026e 0xfc00c863d000a 0x45e00c803f022e) (w 0x19bc34d854d1845 0x4de55c82c116b2 0x64132863d1aea 0x32720afc033000a))) (q (q (w 0x1fa40ed8c23134a 0x2ae45ac871f02d6 0x8842a841638582 0x11a40e941db840a) (w 0xe842e181cb192e 0xb8c0b5833701d2 0xb041b18c9b0cde 0x6431e803304ca)) (q (w 0x1408b8a9302be 0x6431e815f0c46 0x57e485826c8033 0x264a0e9c7931bfd) (w 0x1408b80191526 0xc2c186812a849b 0x2a4c3c98333066e 0x640cd824d0342)))) (q (q (q (w 0x343200cc005022e 0x326c2a68aa712ce 0x19bc1608b5911e2 0x45e60283110fa2) (w 0x944580816513f5 0x45c0e382b1036e 0xc4419981d1180a 0x2aec31c813a8257)) (q (w 0xc44199819b0066 0xfc3bd80050032 0x4ec31b87748277 0x8641568b590ef6) (w 0xcc27982650256 0x1400c8c05007e 0x27ec2568d228257 0x1f0c5d382511602))) (q (q (w 0x2c0c55d82b1036e 0x66c602803304ca 0x1400c83110666 0xcc13281171c02) (w 0x2af208bc0050032 0x2ae46768ce1021a 0x7b418883330fa2 0x8645ac82ad03d6)) (q (w 0x2c44479413b980a 0x2d240bf83770d2e 0x1f0c5d3811d01ae 0x16242c383a113f6) (w 0x19345e98ce10b3e 0xecc17080e9021a 0xccc0cd82890cde 0x7ac0f68a930622))))) (q (q (q (q (w 0x4ec10c8b590442 0x45c15680330256 0x35e00c8005180a 0x2140a88c1d0ed1) (w 0x47455c815f0e56 0xc0434d8227047a 0xaac65e875f008a 0x35c0d581cb054e)) (q (w 0x301419982890336 0x1f4401f803304ca 0x6600c80050622 0x1600c80c10009) (w 0xccc326810d0765 0x11b407540198622 0xfe27989bb042a 0xc841568081155d))) (q (q (w 0x6d46318333066e 0x18ec437404584ca 0x15a42b84081915e 0xe7c271835f14a2) (w 0x28c44ff81e700b6 0x134407e8189030a 0x1ec5ba40c1936a 0x20743a6885901af)) (q (w 0x1d1406b884e81d7 0x3ae075863b1026 0x1e543a6846b0911 0x45e31d8775116e) (w 0x213c51382291aa9 0x182430981171026 0x3042b689bb03ca 0x20407581f905ca)))) (q (q (q (w 0xacc55880e709e6 0xc1c19b8265173a 0xaa4198825304ba 0xaf431e83ad1432) (w 0x9940198045173a 0x17bc47f80050bde 0x3040f589d88183 0x17bc0228b9d057a)) (q (w 0x1672022c00504ca 0x13da060c9730c62 0x6d46318337055a 0xb540198c68822f) (w 0x276c27b82d10662 0x141328117173a 0x1162f780450c46 0x37a408bc63510dd))) (q (q (w 0x252c5ca812b920a 0x14040ca86f900e2 0x2aec5c587c3026a 0xccc1838ab90e3e) (w 0x8144ae83370512 0x140da8b0707fa 0x1de209dc03304ca 0x1d8c3bf877711de)) (q (w 0x2ae4729813b035e 0x1f0c279846d0512 0x4d40ca80711576 0xff419b871f1716) (w 0x9940228b07040a 0x4ee0198005036a 0x12220b2c5a117f1 0xc2414985e315c2))))))) (q (q (q (q (q (q (w 0x22fc45c874f0f2e 0x1ec19c41ab903e 0x12f44e487370f32 0x28045b441af8f86) (w 0x75a0e3c229172a 0x30c3a885a3051e 0x26c32d8533059a 0xc1c32c8d6105e6)) (q (w 0x6bc0e382890662 0x1a043e185f70452 0x208425e85028187 0x1f0c061873f0f0e) (w 0x231403d880c8187 0x6be3ab861f10c6 0x19f439481ab0186 0x1be437986f11296))) (q (q (w 0x21c20f3c7c30a02 0x178c126c77908d6 0x196418383310512 0x1bcc378867d0e52) (w 0x3640c28c1709fe 0x15642a482e105ca 0xcc279888117fe 0x118c3258613000a)) (q (w 0x19bc55d87c303ce 0x2c1c09d81051572 0x994022803307fa 0x1d3c1fd81aa83cf) (w 0xfec3cc41ab9172 0x2434437429b8e6e 0xc2431f8658859b 0x1e5c45e810b097a)))) (q (q (q (w 0x30c40f88b90e9e 0x1ca4379867d0df2 0x6bc3e185010de2 0x1f0c28086f91296) (w 0x13cc0f3857f08da 0x4140198ab9008a 0x2dcc26c40c38276 0x2e2c09a8b0f032a)) (q (w 0x1204072834d06a6 0x1924326861b1806 0xccc1908c6309a2 0x30c01988ff036a) (w 0x884279821905c2 0x140da8b07066e 0x256209dc265008a 0xd342eb8b8b026a))) (q (q (w 0x193430d84810cde 0x4ec47f81b50c92 0xcdc58382210432 0x1401984f3036a) (w 0x4ee13280450186 0x6be458863b10e1 0x79e3ca863b0f19 0x166c3f883a91715)) (q (w 0x89c309842d13fe 0x19642cf81e5023a 0x2d943d182f105de 0x1a0415984f30612) (w 0x12f437887290df2 0x204c6008810865f 0x79c19783b48673 0x9945ce83390a02))))) (q (q (q (q (w 0x261433780050186 0xe843e185010dde 0x4ec08280450066 0x79c1978b5e8673) (w 0x1d8c2358812865f 0xce4440832f0693 0x1f0c3378b9d020a 0x30c09d83a1008a)) (q (w 0x23fc1328033000a 0x25ec3a2432f8186 0xc2404081af0c76 0xce6470829b097a) (w 0x79c1bbc5a116c9 0xce41bcc081035e 0x207c19388208673 0xc9e1da83390e7e))) (q (q (w 0x1cc43408d610101 0x13d414d83090cb2 0x1d64235878c8673 0x184c19c83788723) (w 0x118c44083490c96 0xacc0228105064e 0x30c132813b173a 0xc9a19cc32f000a)) (q (w 0xc9e08284f308da 0x1e5c3cc8293038d 0xa4c0b241c78e6e 0x1cfc40f8821104a) (w 0xce419341658ec6 0xcbc061813b008a 0x4ee4f3823e8187 0x9940da8c6306f5)))) (q (q (q (w 0x8fe0618045000a 0x2e7473b82d10661 0x99421e862308be 0x8fc0618045000a) (w 0x33fc34e8648864f 0x1cdc0858798865f 0x26c2fd88c08673 0x1ca40d586591ac2)) (q (w 0x1bcc37886810cfa 0x12f418484fd0df2 0x1d5c08588c48357 0x1cfc085882086f3) (w 0x6ae19c83790356 0xfec39a846b0e89 0x1964397891f09fe 0x9341c884bd0612))) (q (q (w 0x192c30983491102 0xcbc2ac81ab08c6 0x8fc193810504ca 0x71a0d5c0c3008a) (w 0x69432d41c78536 0x71c18486590736 0x1bcc378867d0e52 0x1e1406084fd0df2)) (q (w 0x2322060c10502ca 0x11b406088cb0c62 0x8fc19384f30356 0xdba022c0450186) (w 0x64c0cb8135004a 0x22f433e8d468183 0x18d437987551186 0xde2061c501128a)))))) (q (q (q (q (q (w 0xdba0b2c8c518aa 0x30626880c101fa 0xcdc63182ab03ed 0x6f40ac8a110182) (w 0x11042b28480834b 0xaf457586490ac6 0x71e62f8b608357 0x13e437c86810429)) (q (w 0x6540ab8a7107d6 0x9240f1808f0ba2 0x13cc4dd846d007e 0x2ae42dd81ab038e) (w 0xaf44ca82d9173a 0xa9c157832b0276 0x13cc1328333066e 0x1140d284d1037a))) (q (q (w 0x2c8201fc033000a 0x8345c54087810e 0x3f404641ab86de 0x40c63181f6811b) (w 0x234508836f02b2 0x1402281bd012e 0xca45ce41c78066 0xcac168899505b2)) (q (w 0x6f41998337054e 0x11401f81c71aea 0xfe1328033000a 0x1163428219066d) (w 0xee08c821b0075 0xccc19b8045126d 0xd341a8803b08fe 0xb94012836f057a)))) (q (q (q (w 0x65c02784d105c6 0xee0dd80f70326 0xd341a8847f0229 0x941b782c705a6) (w 0x64c0cb804f05c6 0x6ec1c5809701ee 0xcdc16f8936808b 0x6ec01d80450666)) (q (w 0x138c250403b81ee 0xd141a88343069e 0x13440d2836f02ae 0x45631c86c8808b) (w 0x65c02789471236 0xec0dc80450326 0x3dc0c98197009e 0xcc279803f0376))) (q (q (w 0x784061403b800a 0xfe279846d0f86 0x17d2022c321132d 0x12041a98c3f138e) (w 0xb8464d856b12aa 0x29a407b86891686 0x1a6c5f788eb1846 0xb043378b031562)) (q (w 0x33658180cc8187 0x4663aa807b10c1 0x307a06dc0db0ea5 0x88c64541578782) (w 0x6e613083d0834b 0xc5a0e3c5cb0e25 0x3c64141e1827a 0x85644e8c7c83c7))))) (q (q (q (q (w 0x3c210dc5d31225 0x175404c40f18362 0x88e3368d788133 0x21a0d9c1b31421) (w 0x172c53f408789da 0x9260688c8e847f 0x2fea130c1ed086d 0x15ac127429b8ba6)) (q (w 0xb5e0f682d6849f 0x1c0216fc66d0925 0x7c464c4317802e 0xca60cf8e28864f) (w 0x4e219ccb4119cd 0x149c18141398b8e 0xdee4da8ad686f3 0x28921c5c9b51ac5))) (q (q (w 0x30f42ae4391802e 0xe7e0da8a748737 0x2e7a0f1c01303c5 0x7b429743b783da) (w 0xf160e688a0877f 0x11121c8c1ef0721 0xcc01d80c3019a 0x30e00284f304ca)) (q (w 0x164066c36b0bad 0xdfc61f836f1466 0x1fc430d8481069a 0x331431e8955004e) (w 0xc04186830516b2 0x308a1bfc66f0582 0x19bc1bf813717ce 0x61418083050616)))) (q (q (q (w 0x6ec17184d10312 0x1a7c66543058582 0x30446c88e0104c2 0xec06183050376) (w 0x9942798033000a 0x30c1828d7486ff 0xdfc13280330076 0x22c21bfc00509e6)) (q (w 0xeba1e8c8c30c66 0x17e21d7c75507f6 0x156c45743d787f6 0xebc1eb8a010bc6) (w 0x594379867d07a2 0xcc4236828909fa 0xb8c17282f90716 0xc140dd81bd0336))) (q (q (w 0x5244dd81850066 0x13cc00281b50076 0x5961bf82650186 0xb940f1869f007d) (w 0x6f40b281ab1576 0x50c0a281850376 0xec061830506fe 0x9942798033000a)) (q (w 0x59655c8e00807f 0xec0618305007e 0x9942798033000a 0xcbc5118336807f) (w 0xfc06182651aea 0xc1600681aa83c7 0xc2c02f86dd03ee 0x26d41998947066e)))))))) (q (q (q (q (w 0x9940f183751aea 0x30c01d80050066 0x28cc0b540c3807e 0x58c1b78363028a) (w 0x134466282c10e3e 0x9c64d833682c7 0x99406181630c7a 0xfc01d80050066)) (q (w 0x2f4c2c4866e8077 0xc0412882b9059e 0xec188803313f6 0x90c16782fe807f) (w 0xc4434d8bd304b6 0x30c29683b28187 0x99401f8185028a 0xfe01d8c05000a))) (q (q (w 0x1645da84ab1c35 0xd341a98b8b047a 0x193447186250902 0xafc10c82210c92) (w 0x27ec1808d911a1a 0x6ec0da83110fa2 0x175a061c017180a 0x77c0d58b85140a)) (q (w 0x136c1a783c1078e 0x96c128866b15ea 0x50c1d982e505c6 0x30c0c28149028a) (w 0xfc00b866f1cee 0xcc2798265180a 0x6f40da803b0622 0xec1888333000a)))) (q (q (q (w 0x30e09385a4807f 0x58e41084650e7d 0x2ba0b5ce7718c1 0xcdc231846d01ee) (w 0x7dc6298304815f 0xf642bd826a83bf 0x120409f881100f6 0x2614324864d0c4a)) (q (w 0x1be437785591296 0x58c26f83fb0216 0x13cc40f88210e7e 0x36c31c886e827f) (w 0x252c134826f0452 0x2aec3e185010df2 0xcfc0dd81bd027e 0xa244df81f9002e))) (q (q (w 0x13dc0ef83230662 0x994019803f0792 0xec6ba8005136a 0x1d4c31c874481b7) (w 0x1c442f183fb027f 0xb3411482690d56 0xd241268bff0ab2 0xc8c198828901b6)) (q (w 0x26fc27b81f903be 0x6ec0de89b509e6 0xfc6ba83c9002e 0x36e13280050076) (w 0xc7c0b1ce770661 0x3c7 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647012050793696149510),(2,10603995183),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,16980582641),(12,9335174025160147959961),(13,1425454),(16,123160269013145),(18,1171591),(19,8966158073395106136184),(22,1035937327380496551),(23,9335174031759700885656),(24,38884340952089902338810253204984905775),(25,14966071343),(26,981870484633411611),(27,7822338328240803946633),(29,16912228399),(31,133053457113135),(32,309514329630138465305336471574),(33,76473745663680669544120473),(34,132502762291357),(40,1071953480082833547),(46,8117504253868194504717),(47,1135044007845830825),(48,703177750965524787600633831443),(49,10537279574),(50,76473524226165299106652318),(53,111225787599529900205940815),(57,16980517037),(58,684626314707779617),(62,133053592060070),(63,940939013525403965817992208413),(64,15705358442),(65,34155069322960336895287313),(67,986376289995858059),(70,999887088877969543),(75,999887088878067859),(76,932341341542989959),(77,14020088508102268911676),(80,810742502202146832),(81,136349106233360),(83,1139543212648317098),(84,139099832049809),(85,9335174031209944907928),(86,133054732099662),(87,614090803299866733907853697113),(90,62871522033746114272919691),(92,9335174031210213785753),(94,132503299317935),(95,122608164348063),(96,73450434769743748716011658),(97,29319808829438023770046493),(98,34156139369260888915304480),(101,123705729687688),(102,4868370110945826200108241660526734),(106,103366643761299),(107,264943046905883796468719206417),(108,134704335896755),(109,73148645973648011262550048),(110,8458230324886023307713366859161626),(111,136901278662824),(112,12147957907),(115,15705358563),(117,4665464296356433530472760042971174),(118,94906506713487256108621874),(120,716158662683549838),(129,11342684305),(130,702645114417979425),(132,1099011914909565140),(133,34155991763778151293124625),(136,8265123242997524987979),(137,76472970648190606449524875),(138,1089951383434608727),(139,15704465514),(140,9150512881256066572303),(141,9335147007963584495797),(146,9298280532064926507167),(148,8966117521756133769368),(149,50183387457874439672286580773688270862),(150,8412728729037172129949),(151,343044507442723927354699666677722037739551),(155,76171477315283915887829166),(156,596758433196655324194147631256),(157,67102245961128243788775583),(159,16241524752),(160,927825091356778519),(167,837756402579759239),(169,1008905284121591904),(170,125903880405126),(171,128657693171867),(172,11611119761),(173,16644276252),(174,8412589094907258699944),(175,14508844018487257410519054),(177,1080967276810059920),(178,16242270430),(181,73148867361607294802796688),(182,995414275643351176),(183,133603280773274),(186,9335174031211019157681),(188,1026919682966651047),(200,1094498968896159890),(204,125356406571176),(210,128103306305670),(213,1040438177221984394),(215,16108011632),(217,999886538987937931),(219,8855504605810728960144),(220,138554573168781),(223,1013397337668722827),(227,1094503917571096746),(233,810742502202245148),(235,34458075442046894512341010),(236,194621209362531),(237,1071983720075239593),(238,873792345753075846),(239,8523422681736443920543),(240,102815948316811),(241,1139542659268198544),(242,15436824666),(243,15436316700),(244,873797843311214726),(251,107214464712872),(253,76169189635261759453733009),(255,8633778846316015902747),(259,126456455119022),(263,1035927432044331142),(264,16644964464),(265,76473450479738993033724076),(266,1035926882221416550),(267,16308985879),(269,127558852821167),(273,122607359090823),(277,27808651491857247890653210),(278,10994736874783114616842),(280,626472924476817994559859818664),(282,133606434889901),(283,9298208454129453703324),(287,8966176093294126809288),(288,711654509138894875),(289,1053937981860438154),(290,1053944578930204810),(291,711652313672720417),(292,103366643605651),(295,1121528814004224177),(300,12550799533),(304,1135044011537260713),(307,4543650969287522827644421900861462),(333,127006613569711),(338,1085463728873414798),(347,4427745561524495081490),(354,9664667664),(355,1089973376486105234),(363,57128423450335020332531856),(367,1004409381344108710),(393,86441406047601588206510097),(394,564566551271195428713596698780),(395,136905439977641),(397,34155991763780352463994912),(403,9335169527061702738093),(404,34156102417216046910119953),(407,76171514204273412152869008),(412,594267439737468380210417491995),(413,2914887322415409610766),(414,131407344853159),(415,16242262243),(416,130857454854339),(421,133056142196905),(436,932347939015483531),(437,936862535504150670),(438,7140032177226189380179673486155808),(439,106662426919046),(440,16644784218),(441,113263121064070),(442,102815948341393),(443,309519165923789306921090285597),(444,66800641758581733673123996),(445,76171514204273412018700455),(446,1071983718934585510),(448,74962256325246109491724454),(453,76171514204273412018692263),(456,9187564047072457228457),(458,9335151511563211866289),(459,8966144560396730990760),(461,623997044324505297010971508908),(462,1076488417939357864),(463,120407194837134),(464,15772401871),(465,76473745663672971955609752),(469,981897982156300426),(470,810746350761476216),(472,73148498426724169733521542),(473,139100771680406),(474,16913318012),(475,1139547609419432105),(476,13429788193594314203180),(477,9335174031211019157671),(478,139098959519830),(479,1139547610426065065),(482,86444136643141245315014673),(485,837756402310529047),(488,136355549855856),(489,623997044361407791259610415304),(495,10551929440923711381518),(496,16174669984),(497,16175055023),(500,75264044999737504878420162),(502,1032515441575152628765896966170),(507,139102986346675),(508,9335174031210079535255),(510,1121529913381994665),(511,1008885483583037465),(512,981883686357368922),(513,1135041812513890484),(515,136905372426419),(518,225322920576877649162462814225),(519,8892357587952331268290),(520,4624946526731039330177480918401192),(521,2170433253036026256406589015793678),(523,1080981022584717456),(524,1080987069898670224),(525,9187550532425552830630),(526,1080987070167130256),(530,134156726722611),(531,616566986015765833424005963970),(533,9187550532427431878822),(535,279805884750195533073965260814),(537,133055135768722),(538,1080992019110232231),(541,136349643104280),(543,5801229708097317810205654618734623),(545,16644685902),(551,1135041811104358579),(554,76171514204268464015048871),(559,76171514204273412018749620),(560,15906341037),(563,136904768463029),(566,136354475475033),(568,11611144349),(577,136354476007576),(578,12148015261),(580,37783211944479808718872593),(581,76171219038350535755956427),(586,126454441107486),(590,11745435808),(591,9335174031210415128728),(604,1121527714358689959),(608,8412728729038447247554),(609,9187573055923462873301),(614,9335079445721964413122),(616,16308756627),(617,616563056637872157411526312093),(618,9335079443521531822237),(622,1135030266232520860),(624,76170628670473784838586524),(635,8929260061856380600488),(651,1013431976445943961),(653,139100905865302),(655,8191286701821508370577),(656,1035926881885814886),(657,1058442130840871051),(660,16242229475),(661,1076485117055426698),(679,1914091971288039472),(688,70428415436174596618125454),(697,1080992019110232232),(698,68914970576230088600330374),(699,127005405601958),(704,1013397337601597575),(705,16980025504),(710,16242229369),(724,15680241426590918377489),(728,133056612319338),(729,9335174030110903369933),(731,16443154598),(732,76473302896780304889372851),(734,1080994218401956012),(735,623997044324487282064988283088),(736,1135039063399170220),(751,13577853039093062697008),(754,12765628834750780792858),(755,136355684073592),(756,15436218384),(757,5111781294600513032167596247744543),(768,9298280542513911357620),(773,1135044011537268886),(779,86749614598901636551639072),(783,9298212957725321977899),(785,16644980966),(790,1135043461982617780),(791,1089970077414260850),(803,16711983320),(807,16711950489),(816,24181431311148993462222862),(817,70727990267133884027461647),(824,133056410632361),(825,2150183021712667094620374800023562),(826,139104597401773),(828,12765561280206010277917),(829,86745039725285669549088794),(830,3481969),(831,1292559484488826894),(832,3547451),(833,3121439),(835,5801145523940859948134735706013711),(836,9187564042673940971688),(837,5801308950768048777592174132060182),(838,3416349),(840,1121523315707977909),(841,3023135),(844,98967590600790),(845,128655411290286),(846,1103513862249234576),(849,8228094636420488282251),(853,3383599),(855,3481903),(858,14942313105852063088706),(859,109412398870107956040917039),(860,3383611),(864,3121467),(866,100949106358957323512569887),(867,1116976276310319127),(868,1089951383434608754),(869,1080944184179867760),(870,702641815480746012),(872,1360190444713328654),(874,3023183),(875,34155069322960886986653713),(877,3514703),(878,623997044361407791257663946920),(879,127005338452110),(880,15436914809),(881,3383643),(882,2842911),(883,9187564044322335940742),(884,1121530462735163553),(885,708147646965437005387540979738),(890,711654513232846881),(891,1053922586415644778),(893,122058408583335),(894,1085491219147604103),(897,116009685147786),(899,3416427),(900,3481963),(902,9335115454173991379099),(907,24181431293125797785845777),(910,75264598438093461590319316),(911,138555110088899),(912,26296350451642499535708185),(913,5132066196407620016681475903127746),(914,1292591920887226382),(916,3416445),(921,8523395675534191083655),(925,14020088505352482938909),(928,133605831155925),(944,8892402596458196713614),(961,1292601820317450300),(967,133057014972528),(976,708176661701909346520767258656),(977,11585118278274758623261),(985,133056343687246),(993,1080977169931051089),(995,837749804301860922),(996,1878135743177392220),(998,126458870366295),(1000,16980418748),(1002,5131994380164841107525385347923985),(1003,1008886590141939808),(1006,1418702609883955260),(1010,1026919683100868776),(1015,1135006073687965820),(1016,1121530463741853863),(1017,119861331779735),(1018,71032730835103358228185226),(1023,134703195054261),(1024,76171292834334579537576138),(1025,11812462737),(1027,15975096566455256473614),(1029,8892402629995650326701),(1051,8633918497494601515146),(1070,136349643186265),(1085,1134992874514653270),(1126,8264925050529462878257),(1128,132506788806686),(1129,11142049619144025038865),(1130,3383583),(1132,6420237140058287759494),(1133,1094503917638443206),(1134,2892063),(1136,8855473062466563088465),(1137,134706416476306),(1139,3547423),(1140,1094504467595583690),(1141,16308986006),(1142,11745304711),(1143,309519165923712734181814820878),(1144,133603280773290),(1146,15436873824),(1147,1458199),(1148,130857723322563),(1149,47524079486250547640523421628393324575),(1150,1884281),(1151,2031846),(1154,11142315338119512449038),(1156,8965991420966902775942),(1159,123705729663118),(1160,1139543212648366288),(1162,103914385932346),(1164,999887088878043289),(1165,80273610948694),(1166,76168193357941247314985006),(1167,3514721),(1168,3481935),(1169,16174620832),(1171,1292586425543950368),(1172,707150362641645626),(1173,2892123),(1174,10551947455322220896270),(1175,3416379),(1176,2580767),(1177,4612172457219889520669),(1178,1134987379708313724),(1180,1135009372759654556),(1181,1589832798117167152),(1182,8191345281055478882458),(1183,1914056233065955342),(1184,1414228693312036890),(1185,16980418780),(1186,16913465468),(1187,122056529404051),(1188,127558852591791),(1189,3547439),(1190,8781442908839042203787),(1191,103365838479520),(1192,134705208270944),(1193,3514655),(1194,1121529912374952103),(1195,16644833376),(1197,1040456870933176495),(1198,16644522042),(1199,16644292638),(1200,8191142586633432547467),(1201,8191075032088930623635),(1202,139104933011672),(1203,12550815917),(1204,87421443276936),(1205,103366643826827),(1206,23878056036510077672480790),(1210,8191196638075298168971),(1211,15101190319),(1212,16174776495),(1216,1094504467595583658),(1217,15503990991),(1218,3383631),(1220,29319698112943135964528654),(1221,3416411),(1222,2744607),(1225,711654512695975969),(1226,12685058214),(1228,139104395567264),(1229,2031845),(1230,16979976365),(1231,130857387450534),(1232,783706608773414958),(1233,8265123215508995563547),(1234,133603213549707),(1235,1053958323832209555),(1236,14508844000472858901004302),(1237,1035923583082487942),(1238,130853629141134),(1239,1982567),(1240,8486340030308973068315),(1241,12550840490),(1242,2040037),(1244,1085498366644265136),(1245,1135030266030686301),(1246,1071985917487980717),(1247,133053390684326),(1248,94905289007684416478355482),(1249,15772401839),(1251,1135037413930401964),(1252,9298086840441269624910),(1253,1121528814205984976),(1255,1711502556964683836),(1256,1071952929991278727),(1257,309519165923766777377276010522),(1258,148570638214975554762364370958),(1261,1135039609732145308),(1269,139104060407989),(1270,1071960626908471438),(1271,932341341543014539),(1272,109411771653779054783848495),(1273,626471110534659224960098320523),(1277,139100771664026),(1279,122060489121946),(1280,13577366650333239574576),(1283,9187505493132019597506),(1284,136903694622889),(1285,1058442130840731787),(1287,119310837670022),(1289,11946827945),(1290,4503239689706928515274841466798220),(1291,71939794188743396533059756),(1292,16175055055),(1295,102815948423322),(1296,8633787863964255625246),(1300,1292566082363998234),(1301,123705729695894),(1302,134156727894203),(1305,1094503914617913483),(1307,1139544861244612796),(1308,1292586425544015904),(1310,70730351788228314701971594),(1311,6973675491067398676618),(1312,10551929440923711389721),(1313,133605831098555),(1316,1360178899908419598),(1318,102816350994587),(1322,103365704155281),(1324,9187564047074940551344),(1326,10551947470165694996502),(1327,12617752729),(1329,12987016787981905813536),(1332,133605831123122),(1333,10551803340134145040406),(1334,5756068777307792465944),(1336,8781650092566124912779),(1339,75263601827462591728287792),(1342,50183387480173683166177222504774762543),(1344,11342708881),(1346,1035925232752582790),(1347,16979853469),(1348,8301759999580858105990),(1349,34155991687194967395319822),(1350,1728659),(1352,11342651527),(1353,12550643865),(1354,1458311),(1357,11812413585),(1358,136905506881749),(1359,8265136760399987286172),(1361,23879015370781403396653070),(1362,15101034649),(1364,16174776489),(1366,4807475826508591366795195292188810),(1367,126455783997608),(1368,16175161566),(1369,136905573966035),(1370,16174547089),(1371,16309305491),(1372,15772475614),(1373,15503966415),(1374,136904701575337),(1377,136905506963637),(1378,71939646596776409689555138),(1379,1540145),(1380,1121530463808970968),(1381,1139547611231781084),(1382,1085466478122352670),(1383,94904624852840169098043423),(1384,13577925168710481223788),(1385,1058469622188753101),(1390,136905506832565),(1391,8265082710607321956496),(1393,873796744135131270),(1394,12765561280205473407007),(1396,240188175867049786649616834577),(1397,136905506881717),(1399,9187577552375861838018),(1400,599230082477696399194557923467),(1402,139104932831445),(1404,8855491124152126521518),(1406,76473561164708137047490754),(1407,10551893412126692425745),(1408,139104060407995),(1409,16175128798),(1410,15503581334),(1411,1080959579356135568),(1413,39549157744366023161490262293113553030),(1414,132503701921952),(1415,67103500276667713489895563),(1417,104576695564619044209549341),(1418,32340979549718945017839630),(1419,15772426447),(1420,1008928376214077536),(1421,12765709898993713274909),(1422,1139543212648267957),(1426,76473561110659443088392348),(1427,1085498367919333552),(1432,8855274904080005603375),(1433,1876088),(1434,12147990681),(1436,37783211944482009621430304),(1437,1540129),(1438,1504313881341321230),(1441,16174768301),(1442,1139531665762771131),(1445,1058449279075721355),(1446,8929224051753676865738),(1447,596756016009306079611418329248),(1449,623994324130717185556325417147),(1450,129205167038618),(1451,9298244509318174679241),(1452,16308986022),(1453,2170443156859309796560849382588430),(1457,16241770542),(1458,37782916796570231252451357),(1459,11142189231282564939793),(1461,136905372786904),(1463,71939646596776410427801794),(1464,9187505488733100589209),(1466,32340979549720044529565710),(1467,1071984816164249742),(1469,9335124487215729164461),(1470,139104933011688),(1471,616566986126441793166587314370),(1472,139104932921525),(1473,1139539913106481325),(1474,1090000867967975594),(1475,129208119705630),(1476,136905372663977),(1477,106663769268362),(1478,139104932790453),(1479,139104597016685),(1480,87421308977238),(1481,8781690634855624401031),(1482,15975150616248928559146),(1483,119310837670039),(1484,9003020029747459407968),(1488,14020088509751939129404),(1489,8191075032089131860107),(1491,927828394320977935),(1492,12322888959833724805134),(1493,13577312602188029493265),(1494,34155733468823776722681870),(1495,7600896314770914394139),(1496,8855274911783164182555),(1497,12987070831177165439005),(1499,12322934001327489499150),(1500,1089968428347703312),(1502,1026919682966675591),(1503,8929034876926873976946),(1504,68915929865480813361356946),(1505,579413066993516285054074077322),(1506,589330187833995492820373520522),(1507,837768498281513018),(1510,846779545692659851),(1511,810742502202261534),(1512,111225787599529898527817745),(1513,9335169527061367193780),(1514,73450914551757489147551878),(1515,8966189605742343676070),(1516,596759038582136557562832109744),(1517,15503966383),(1520,986391685037899935),(1524,9335151511563211866284),(1526,8191201148272062488715),(1527,16175194339),(1528,1139547611231781052),(1529,12550840480),(1530,1013432525933666450),(1531,878300895263449260),(1537,134705611301043),(1538,16980074672),(1540,1121528813870096557),(1541,579423948580465087757011222722),(1542,7490215850328657715346),(1544,136904567423128),(1545,58639839069350577686372486),(1547,76170591776981236353024093),(1554,15436562490),(1557,16980025520),(1560,801727605292286086),(1561,12148007059),(1562,12685058198),(1563,12550774944),(1566,132507124932784),(1567,16711819465),(1569,1121530463741403303),(1570,8006612094401505280134),(1573,711652314142883979),(1574,1121530463741403286),(1575,725166407867940880),(1576,711652314142883983),(1581,16979845277),(1582,8929296117045168758982),(1583,9003105614086855344295),(1586,62871522033747764010164363),(1587,136905574195431),(1589,8265069165717538734161),(1590,12148064403),(1591,136904768397462),(1594,114852565094406981989916701),(1596,9335151503316136460449),(1597,8781677098768713244814),(1599,1116991675178483832),(1602,16242180192),(1603,13355924648408021327914),(1604,8043492070650799120522),(1606,1013430877135913114),(1609,123705729695886),(1613,1094501165839032494),(1614,124806650757288),(1615,1026923531391565992),(1616,8412526040113757872262),(1617,12550791341),(1618,1135041812513841332),(1619,8929151952371149840465),(1620,102816485335207),(1621,12617900201),(1622,8855364976073895190575),(1623,5111783788315420822729688700616904),(1624,9298240007917838819515),(1626,15906332845),(1627,15680295474736128458800),(1628,8412557564211637756058),(1629,68915929897006010752950418),(1630,1026923531391606929),(1631,747684409763840134),(1632,842270998262898835),(1633,12550750355),(1634,16308985991),(1635,1026923530921771158),(1636,1026923530921762951),(1639,9335174029561080225960),(1640,139103858811049),(1641,594283158688024219005331275946),(1642,113263121064087),(1643,75263934283211826116313222),(1644,1135041810500378803),(1645,8781501455634198216843),(1646,1058470170803429546),(1647,15100936345),(1651,8855148803289835233310),(1652,15503605935),(1653,102816351125675),(1654,1040456870798917782),(1656,837755298369495067),(1657,10604044318),(1658,711652314142826630),(1659,15436333086),(1660,103916399476766),(1662,16241639454),(1663,1135044011537268916),(1664,9298280542513910939817),(1667,1053941280395296874),(1668,11745435798),(1669,2292167328366708793777896890294289),(1672,927840490828922958),(1673,264946673646399610962649014289),(1674,711616023278788623),(1675,549693740342265188077213368406),(1676,8781708649257690808459),(1677,711616025426518031),(1686,136905574064281),(1689,103915124400214),(1690,11812446361),(1693,96217804775510),(1694,15101034653),(1695,1418650926796947470),(1700,76473561128674390548431036),(1701,1139543212648169648),(1702,15200626080674470035473),(1703,1089998668676251814),(1704,1292559484488859662),(1709,14020646961053199835196),(1710,1071985917487882413),(1712,11585037196439035723823),(1714,1139544312159985845),(1715,86441553765684210439553055),(1716,1089973376486072489),(1719,11142306355109513519118),(1721,11142189231282564972561),(1722,2031858),(1723,29319698112917294823948302),(1725,1049461873043996824),(1727,14206428078128464511811598),(1728,1121530462668038296),(1731,73148129640482377456369810),(1734,9150674997646566547539),(1736,12550774938),(1737,16241623068),(1739,1026923531391533210),(1741,1094503917571162290),(1745,10551893420373096783894),(1748,9335169524304802873450),(1749,8633923006042299809964),(1750,71335294353921087464898728),(1757,8855419025868774957083),(1760,309517351944682983435171766286),(1761,29319845736439718850330655),(1764,70424098393610353373347857),(1767,76472232863998246252265550),(1775,981871590655615111),(1778,37782510941182860168790047),(1780,9150639005139001606187),(1785,9298280528218313679027),(1789,8855491110951476633678),(1792,1982694),(1798,71335294344913888814252206),(1801,75264229480686291741327529),(1802,940910600448647946072283250748),(1803,136905507012789),(1806,1026919682966642856),(1809,10551803340134145040398),(1821,1139547057851531384),(1822,1139544862251368629),(1831,747786513489713412628992614414),(1832,8855491099955487432747),(1838,37222562414920511100912505753277169711),(1841,11141374105),(1843,264937001834009812461609500686),(1847,136351522848936),(1851,1080963428250927248),(1852,136905574203633),(1854,911196411325873973292039536657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1314897 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6f40f1816501b5 0x5c002803304ca 0x13da06dc03b1aea 0xc8c4df821903be) (w 0x26d41998337063e 0x5940cd80da82cb 0x14132803f1aea 0x163c19e403f8076)) (q (w 0x5240a182e70322 0xb044788301030a 0x1ec16240db8622 0x154a08cc4430232) (w 0xcc45f482210c06 0x45c45e414383d6 0x50c1838d610293 0x110c08c83db06c2))) (q (q (w 0x26140a1c2b312ba 0x140437c86ef0d02 0x81455d82e10f86 0x36c0de819b11fe) (w 0x11b401d80330cde 0xfc00284f30376 0xe41b0838c82cb 0x51c4f9855907b6)) (q (w 0x6ac085807b0006 0x1cfc41080311022 0x1064268881b101e 0x1404377898509e6) (w 0x4ac13640318f86 0x77c19183310512 0xc4132899b0232 0x1f0c28086f91296)))) (q (q (q (w 0x66c0b288ff1576 0x19bc06d81bd036a 0x120c01d803f0066 0x13cc00281bb08da) (w 0xe605187448063 0x21c4051c2931209 0x28c45e40db90de 0xe406d86351186)) (q (w 0x23fa051c95d0232 0x42e01980db9606 0x99408581e30061 0xc600281bd0076) (w 0xc4085cab911fd 0x161407340318066 0x2ac6c083a31596 0x6ec018849f0c32))) (q (q (w 0xfc337800509e6 0x90a018c0330076 0xcd45f680ab84a2 0x28a08cc31111e2) (w 0x1f0c28086f91296 0xc408c88ff1576 0xcc002803b007e 0x864731411984ca)) (q (w 0x316c19b8b07020a 0xc427980af0232 0x99401980050076 0x39ba057c03301b6) (w 0x1405780a91502 0x42c01d80310b06 0x127c0ba40af8066 0x5c4da83370086))))) (q (q (q (q (w 0xfc3378031015e 0xc601d803309e6 0x2242019c68105e1 0x1b545d4403f8b42) (w 0xc40e089568087 0x4660188956815f 0x2184095c29317a1 0x19f458189831186)) (q (w 0x1b1c45e81810d2e 0x59603b8ab90c6a 0x260c438812b109d 0x4ae55c886f1606) (w 0x23fc4a286970cfa 0x10fc10b818083bf 0xe403b816503be 0x73447f895f128a))) (q (q (w 0x35d408c81c9039e 0x4220b2c0af0336 0x10c5d541df898a 0x19419e82e68087) (w 0x13140a88013019e 0x15412182551602 0xc4416088f10602 0x254c3d0843e80cb)) (q (w 0x260c05184430d62 0x73433780651606 0x35d455c81c9039e 0x59447f895712be) (w 0x66c0188265015e 0x2be0778a6a80cb 0x224c4668abb1cb9 0x2ae444881bd1606)))) (q (q (q (w 0x18f41328027102e 0x23346a841659132 0x2c0c07788930302 0x2ae444882290ede) (w 0x18f41328027102e 0x5fa126c74900ee 0x70c3c8811f0cf6 0x66c3a48077049a)) (q (w 0x9c40b8ab91122 0x93644c863d04ca 0x1e4412ac3090e41 0x9340e581c50ede) (w 0x8a444c81650f62 0x9c40b8ab91122 0x127a013c63d04ca 0x225444780270172))) (q (q (w 0xc443386390c76 0x2daa013c065136a 0x5962af80b9884e 0x90c15f8c4b0765) (w 0xc444fd83011b22 0x9ae1a28608849b 0xa4c0c086930bb9 0x230407780770b42)) (q (w 0x1dec46487531176 0x201c38d426d8c72 0x1dc2d082930bba 0x21dc3a2886f10e2) (w 0x994197855904da 0x193c0e7819b1606 0x70467e8e0100ca 0x9b67008ab9004e)))))) (q (q (q (q (q (w 0x13145a68b451815 0xb9407f80091bbe 0x354137843303f2 0x57c34b82270d5e) (w 0x4745d3862502fe 0x9344c18289072a 0x193c1328311180a 0x26a2126cab9002e)) (q (w 0x230407780770526 0xb1631c877b0ea6 0x33c403b82931ccd 0x1d1443788711026) (w 0x9344df81f9058a 0x9b400b8ab903c6 0x66c1328e0119fa 0x19432781cf0392))) (q (q (w 0x1772126c0270382 0x2e5438d87311ab6 0x8a43dd8ce70b42 0x2f6430e8acc84db) (w 0x234463385c50986 0x1edc55c87b904da 0x1e043d3863b0612 0x26d43d687a90f82)) (q (w 0x9b6132864f0252 0x1dc14983091629 0x1d3440e89b1058b 0x33c416242cd916e) (w 0x21dc3a282c59026 0x6bc0f382cd0c76 0x9439942cd8102 0xfac1fa80ff1c9e)))) (q (q (q (w 0xb841728a010586 0x1a5c0fc867d0d5e 0x1cfc03b81811352 0x4a41e5881f104e) (w 0xf7c3ac42cf84ca 0x57c358811f12a6 0x1cd2173c229120a 0xb9c03b873704aa)) (q (w 0x250417043058452 0xcbe34a81f9125e 0xc2403b8a6b1352 0x1e5c3a780ef023e) (w 0xb9a182c3050eee 0xc143ab88bf00ee 0x994094812f059e 0x3944149874e825f))) (q (q (w 0x24bc17982cf8452 0xcc437583070d2a 0x4bc14483391662 0x21c2097c2650252) (w 0x1e343a2886f058a 0x4a4166812f10ee 0x3584612412f84ca 0x3a40c08695125e)) (q (w 0x2e9c07581f905ca 0xcc4183825f0272 0xacc15e83ad0552 0x66c1328081155e) (w 0x4bc4ed8b030c7a 0x3ae13281290336 0x3bc375832f12d9 0x26c442c83090526))))) (q (q (q (q (w 0x22dc3a6881d0eea 0x35bc217412f8c76 0xa4c34b83f50d5e 0x1d14436843f109e) (w 0x6bc0f38ba7025e 0x3ac5588ab90742 0x73c0e4819b04da 0x193c0e0824d0252)) (q (w 0x3ae1328065004e 0x281c2d683c30199 0x3fc004802b004a 0xeec17082e50586) (w 0x259400b864f136a 0xff42a28230819b 0x19943348323019a 0x18640f185130a1e))) (q (q (w 0x5c5be866f12ca 0x73c0e0824d01d6 0x99403289b5004e 0x1964a381aa804f) (w 0x2c1a066c671160d 0x1a62075c33702d6 0xcca094c62f0c72 0x68c39b412f804e)) (q (w 0x225c318889482d7 0x1dc0cf892c8357 0x1ef43a988850f36 0x93615383368463) (w 0x18ba136ca6d0eb5 0x29aa162c30d0616 0xc7463f42cd833a 0x9b40ce816a85cf)))) (q (q (q (w 0x7dc1d6815c82d7 0x26d431e830b00be 0x88467f405f84ae 0x442ba415d83da) (w 0xc1619589bf000e 0xc141688691155d 0x26d412b805f160e 0x9c19b815d0666)) (q (w 0x1922182cd7504ca 0xcbe16882d9049e 0xcbc67f855f09ed 0xcdc02f815d060a) (w 0x9c1328d750666 0xc8c0bc89be860b 0x26d419983370622 0x9c18285831aea))) (q (q (w 0xc161fa8ba882f3 0x326a19ec3f511dd 0x317c3374137826e 0xd2615e82d9132a) (w 0xbbc09586351bd1 0x1ab4355892f0e22 0xb841598abb0146 0x99454082190072)) (q (w 0x39ba095c95d11fe 0x255c4a2812b0692 0xc1c013803111fe 0x5e4097813704ae) (w 0xfd4021412b84ca 0x4ae085812a8087 0xcda09bc12713a5 0x36e06d80270256))))))) (q (q (q (q (q (q (w 0x1ac449786db0285 0x110c05183f50d5a 0x23fc10880391576 0xcdc188821905c2) (w 0x36c0138a810666 0xc8c73740a382f2 0x9c2c180a3025e 0x250a051c10b01b6)) (q (w 0x42e29d835d03be 0x29a40c884c5169d 0x7dc08587e50022 0x26644918bef02a6) (w 0x36c33785830146 0x9e0bc80270062 0x6a051cc5104fd 0xb8206dc66f0ba6))) (q (q (w 0xe02095c2ff04e6 0x6a097c20b0ba6 0x18cc29041439386 0x77e105857682f3) (w 0xcca17fc3e30035 0xa74097853512b6 0xd8e1f0801a8693 0x1dd43ca80af0f6d)) (q (w 0x23fa1bfc86d103a 0x9e013801b17b6 0xb9a1c0c2a1066d 0xcdc199829d0532) (w 0xebe190894e85cf 0x174c19a80511789 0x2d6a1a4c3490416 0xc7469e43c78242)))) (q (q (q (w 0xf5e2f588968793 0x1eec5d88aff0ea1 0xbc4212867887bf 0xf7a1f0c6b90dc6) (w 0xf7e0cd81c1039e 0xcc21fec1ed1ad1 0xcf2202c3210532 0x47c178433d8526)) (q (w 0x12dc09b44198612 0x1e9c3dc87810f5e 0x1dec0ce879a826f 0x4de09b87ba884b) (w 0x10b640b8e5d1121 0x2242218c29d0535 0xa2452444379562 0x10fe25b8c74887b))) (q (q (w 0x1ce2222ca13155d 0x5ac13687810352 0x298c49585e482d7 0xf7a136c1270962) (w 0x29ac3ca43df8392 0xc8c52a44478f6e 0x4ae64f812a88a3 0xb8414d82bf1975)) (q (w 0x7f402844598416 0xc0c18c811288bb 0x1194119811288cb 0xc0415f81dc8227) (w 0x8ec68c41dd8606 0x114e229817288cb 0xa920d8c1b11231 0xa7c22e42a58112))))) (q (q (q (q (w 0x11ae0fe828088bb 0x84a14fc5c9053e 0x2bc2053c0a704a6 0x77402cc0590016) (w 0xc0a109c9ff17c2 0x1664ff81dd00b2 0x2bf20eec399140d 0x321ccc3530b5a)) (q (w 0x2d32237cc7b129a 0x17b2239c3590786 0x1cea23bc5370a72 0x21443c58811096e) (w 0xe9453884a288fb 0x86c04e800b0866 0x7721d2c5d1067e 0x37ec23e41dd8686))) (q (q (w 0x1e2c20c881088fb 0xa4c49f447f8f56 0x124e657864a8907 0x1e7219ec07b0679) (w 0x22f446588c313a6 0x1b94098848c892f 0xffc3d8448d94ba 0x8aa123c2470ede)) (q (w 0x8aa120c3930482 0x902115c1270612 0x1b942f242418452 0xfcc4938afe87ff) (w 0x127e51087ba8933 0xcda258c03110a5 0xfc44944bb9412 0x130e2d089f0807f)))) (q (q (q (w 0x1ec20a1c0050285 0x2a7a263c8791ace 0x1b8445544cf86a6 0xce01986f889a3) (w 0xf8226cc93105e9 0x6743b443e1824e 0x15ac34444df8f16 0x2c6c3d544e38c9a)) (q (w 0xfcc57444f58f16 0xffe1ff817e89f3 0x106a27dc909106d 0x2262100c5d30402) (w 0x784006441b807e 0x13e60d384f88a07 0x1f92290c30f1a79 0x1544784527853a))) (q (q (w 0x1b043d1405582de 0xf5c3df416f887e 0x10fe6848cc687af 0x1a8a296c02313a1) (w 0x2c52297c66d19b6 0xd1c1354533824e 0x14f615e83ac84d7 0xcc2115c4b70455)) (q (w 0xcda2a1c5f104be 0x263436245458a16 0x1e54184881c8a97 0x156e29b8cfe8a9b) (w 0x1eac3b482551021 0x13d212ac8630f16 0x213c43188510846 0x1e8c498892c89eb)))))) (q (q (q (q (q (w 0x21943c687ad1026 0xc2c124455d90ee 0xb8466480ff0022 0xc5c4da8c9f05c6) (w 0x34543a240119686 0x15b603c81808ac7 0x15c61c982290cc1 0x7040e483a50461)) (q (w 0x9bc05886b112a6 0xf940fc851900e2 0xa2437e880909ce 0x122c10d8b7f0aa2) (w 0x102419f8bd90b7e 0x2dac503842708ea 0x157c2e28847114e 0x8c620485b28163))) (q (q (w 0x18bc20785b51395 0x281c5648b890c4a 0x157c0588b810462 0x2c67008847114e) (w 0x172118c29b0035 0x123c0b0865b071e 0x262c3468121096e 0xa4c118405d8e52)) (q (w 0x292440441618512 0xcc414d82c500fa 0x260c7004231908e 0xe96074856c858b) (w 0x2c121f2c5b70c95 0x2af4100847919aa 0x15642d486968403 0x1e40d186490302)))) (q (q (q (w 0x3a41448bb905aa 0x2c1414d89bf05c2 0x211c45384590416 0x1aac2ac8d4c8813) (w 0x39dc34e82310c92 0x230442380a502c2 0x10944b6423183da 0xa240fc8c3501d2)) (q (w 0xccc19b8485132a 0x2141188753039e 0x193c3bd84091012 0xb1442f80b11182) (w 0x95c31742318f7a 0x73c5408333066e 0x109e188805e884b 0xb92066c32d019a))) (q (q (w 0x1c6c0fc88e7074a 0xe960428bab1516 0xf1c44284730cd5 0x143c2848ab91176) (w 0x21419981c90f36 0x3bc4538a0719fe 0xe942ac864d10e6 0x329c42381610346)) (q (w 0x202411884250ea6 0x2304162885f0812 0x1ef4327877b0162 0x11cc188807c88e7) (w 0x21cc077896d03f2 0x68c1d2855919fe 0x10943a98ca702c2 0x1dec20488090462))))) (q (q (q (q (w 0x2c446088470c9e 0x3804162885f0f7a 0x243c02780648463 0x211c27481c11456) (w 0xada162ce010462 0x283c2a944098842 0x2d2210c567157a 0x2d62708aef0816)) (q (w 0x21c02582d9063e 0x3340d981bf084a 0x704199833712b6 0x3f407d80f70d92) (w 0x2c442388a7058a 0x2c6700823109d2 0x35d2066c33f0aad 0xf944df40b18162))) (q (q (w 0x6ce700820b08b2 0xb540cd8dc90c91 0x2ee44ad89bf0666 0xa6c22c82e10512) (w 0x6c42388a70416 0x380405888950062 0x229c0d9423188c6 0x2254018801b108e)) (q (w 0x6ce6ba82310162 0x2304151829b1c01 0x211c018801b0366 0x1d82058c0b1112a) (w 0x35440c041b38b92 0x16dc633423180ee 0x155c2c8833e858b 0xc67a440b86d6)))) (q (q (q (w 0x11662e28a58884b 0x392239c5b51015 0x5c422682d3021e 0xc0c180804d02e6) (w 0xf2245c13d0016 0xfc44c4403d8712 0x15de327802689c3 0x234a2bdc1bb0325)) (q (w 0x9cc205457f8526 0xde45c2440b84ea 0x163e4c6830486f3 0x12422c8c2bf1981) (w 0x14b407f44919316 0x167636a83d88a5b 0x55a210c2050841 0x14441f3836b0b9a))) (q (q (w 0x1bcc33e806a82af 0x1924231855909fa 0x108c5cc436b8c96 0x88463f43e7883e) (w 0x11ce23985ed0be2 0x2c2a27ec3c10755 0x1ec22d1c00d000e 0x16963a488911a26)) (q (w 0xd022d4c2b305e9 0x2bfa1a0c55f0b8a 0xf721ecc3d9131a 0x51408943dd871e) (w 0x16ce0fe82de8b57 0x110a2dbc1cf066d 0x2b4427444389ce 0x19322dfc4e70b77)))))))) (q (q (q (q (q (q (q (w 0x15ca2e1c3330a12 0x1736325864908f2 0xc8c33a83950669 0x12dc1f645e38c32) (w 0x2e9c14e87f68bcb 0x139c0e48103066e 0x31ec14245eb89d2 0xaac2db42858cda)) (q (w 0x2ddc5be832a8b6f 0x17ac5d387f71956 0x16dc274866d00e2 0x16ca2f5c4e71a22) (w 0x149421545b3853a 0x26a431d81f910b2 0x290434b86af1c9e 0x6c65681a301de))) (q (q (w 0x16dc3a185eb0b66 0x213c415866d1a22 0x1eac40881310886 0x1394273885109d2) (w 0x1a0c23e442b8b7e 0x149443184df11f6 0xccc084831f063a 0x2bac37485cd08ea)) (q (w 0x213c27281ed0c3a 0x110c27484e70f56 0x1ba42f1447d8b7e 0x72423845cd8c32) (w 0xacc17583ec88e3 0x2044098892f08fe 0xbae3c584b70f56 0xbac26f869511f5)))) (q (q (q (w 0x1734431847104aa 0x2144080847d0856 0x110c27487ab109e 0x4062df84e509ce) (w 0xcdc25d82571a21 0x11ec0e68aa50c3a 0x1da212ac4e71a5a 0x110c27382550202)) (q (w 0x18ec42c41018b7e 0xbae2738255909e 0x109407f80cf09f5 0x180c6628ce905c6) (w 0x2dbc31c885f047e 0x1934324847b08f2 0x213c415866d05d6 0x40422184e909ce))) (q (q (w 0x21642a38b58847f 0x213c080823f0c76 0x11d438e42eb89ce 0x2a345fa442b89ca) (w 0x10ac325861b1486 0x8fc080844305d6 0x2b6273884f015a 0x118433585050665)) (q (w 0xb4430641018632 0x4ac198423f85b2 0x27a095cca31956 0xbae4d681fd00a2) (w 0x10ae0fa830b0255 0x148418a89b51335 0x18ba18ac4e909ca 0x118634c83970c72))))) (q (q (q (q (w 0x14dc56281091c01 0x11841ab853b06ba 0x15b2084cc9d03ee 0x73439b875901de) (w 0x3fa0fbc19b039e 0x13a43278add151a 0xd7615e82e3152a 0xfb435783070da1)) (q (w 0x2140c186950d2e 0x48447e8ce90036 0xb840fc82e301d2 0xf243c684b7057a) (w 0x5dc278835d10ea 0x160a1aec3d5090e 0x21dc28d862118f2 0x121c0bb84f106ba))) (q (q (w 0x35d21aec1ed07aa 0x11862c18509171a 0xc0434a80dd1025 0x10940cd8c8902fa) (w 0xf243c68aa50666 0x3a41ea817709e2 0x310c00d40dd85c6 0x674144832f12da)) (q (w 0x193c374876b066e 0x37416c863110ea 0xb8c17080e903f2 0x5dc27883c90f1a) (w 0x1ba443a40dd87aa 0xb54409833302de 0x1e3415982b905a2 0x21dc25b80dd0792)))) (q (q (q (w 0x4841ae887308c2 0x5dc27883c90f1a 0x1f206ec3d5090e 0xccc34c830f0432) (w 0x5be0e48471066e 0xb94180cb970c99 0x11860cd8ab486bb 0x2b449c80dd10c9)) (q (w 0x219c3b5857709ca 0x1e340cd81a1033a 0xc41c0801a81bb 0x21c05a44718336) (w 0x246c16c81bf0096 0x23419989471272 0x219c27480270aee 0xef406e87ad08e2))) (q (q (w 0x66c435882f00c6 0x2fcc34c406388c2 0x66c03183751502 0x66c0788d1680c7) (w 0x34ec01081a70f5a 0x1d43a281ad0f1a 0x258a043c06310ce 0x13c0d8408d8266)) (q (w 0x8404680871236 0x1e340d387ad1a76 0x219c03a8745035a 0x297a043c19b00c6) (w 0x65c00e896902ce 0x8404380f50af6 0x69c3c687ad1a76 0x66c43381ad00ea)))))) (q (q (q (q (q (w 0x65a00ec0630e8a 0x9a03ac0f50b02 0x34ca043c01d08f6 0x1d2046ca5f1522) (w 0x1e340cf87ad09d2 0x18c3a2819b011a 0x940cb4075803a 0x68c3d684e91722)) (q (w 0x66c00180750ed6 0x1d600e80630e8a 0x193428684171429 0x124049802709a6) (w 0x25c48d8ba3009e 0x32c3b581a90f1a 0x18c3a2886b105e 0x87c4918075003a))) (q (q (w 0x1260cd83370442 0x68c3b580870a2d 0x18c3a280490f5a 0x15dc3b54049803a) (w 0x124699878d0352 0xccc00e80630e8a 0x2f5443640498336 0x21d458a863310de)) (q (w 0x193c1838d3302de 0x2a4c409813114be 0x2cd469a87f90512 0x1e43c6876b1a76) (w 0x2194427819f0346 0x13a427284e70f5a 0x7403187450092 0x15dc433401d80ea)))) (q (q (q (w 0x12669d87f90062 0x1202031c39309f1 0x73401040758042 0x2b42748d1a810f) (w 0x25e1fd84fe811b 0x9bc13882cf1661 0x167c1138598816b 0x32e184873b05e6)) (q (w 0xe3206ec07907b1 0x3c628884cd0a1e 0xcda07ac0ad0cdd 0x14943fa413380be) (w 0x128460684a482cf 0x4ce099833282df 0x34fa0cbc9310831 0x15ca0d3c419023e))) (q (q (w 0xe0c05b41a9870e 0x337201bc35f006e 0x17820dfc3a70476 0x269c51e423b8b3a) (w 0x90a0a5c00b0296 0x2ae18180ab04b2 0x90e6a582211221 0x2f321afc07702bd)) (q (w 0x24ec27f4375847a 0xe9e03b89a8871b 0x7f40e18b590655 0xed21dec7ef093a) (w 0xf6612b884d0536 0x6960d28561016d 0x2f041de81b50145 0x34419589bf093a))))) (q (q (q (q (w 0x26d43f281fd05ca 0x2bc444440a3909a 0x12743cf819b078e 0x14c3ab83f5122a) (w 0x247457187c10112 0x3a413280710046 0xba4462884d01a2 0x22fc33682f90582)) (q (w 0x9fc2ea88630b9e 0xb0467f82210502 0x7f4172829f0146 0x3fa051c9b50fca) (w 0x1f0c27f429f9a5a 0x239c48f817b1346 0x305c32c87310e5e 0xda420b851519f2))) (q (q (w 0xc1c03882df0112 0x14c2548351061e 0xda64d7888e82f7 0x2a221dec01b0076) (w 0x28a1e3c3bd0046 0xd4457183c702f6 0xf4c65282f705f2 0x66c60283310926)) (q (w 0x2af425d82210ade 0xafc16081eb062e 0x8c16e80e90572 0x28e32586130c9a) (w 0x32f404e804f0605 0x964651830d04a2 0xae4051817b8fca 0x5ea051c9b50046)))) (q (q (q (w 0x5ee4da80230572 0x9842b3801901fd 0x13c4fd435183d6 0x301465e88d9013a) (w 0x100c14f83bc813b 0xd444da82b9013a 0xafc01180a302f6 0x311424e409d8582)) (q (w 0xafc051817b013a 0xe1c6f9409d8046 0xb0467f857306aa 0x24404e40a38572) (w 0xafc16081148123 0x5ee04e81159722 0x3fa1a8ccd700e9 0x8407f43558c9e))) (q (q (w 0xa1415f8355078f 0xafc0aa82dd0572 0xc43eb43fb82f6 0xafc4d0846186aa) (w 0xbdc13b833088e3 0x9fc651852684ef 0xae4238866f04ee 0x5ec15f815505ba)) (q (w 0xc44d0415587f6 0x704526417b8fae 0x4540aa42779926 0xb7415c8284822b) (w 0x5564da8115004a 0x2c1c0db870d03a1 0xc6400b8d91180a 0x301411085c2850b))))))) (q (q (q (q (q (q (w 0xae408087e50622 0x18e44384101936a 0x1c6c2ee83198162 0x159c2948b5287f7) (w 0x36441ac87e50756 0x724374815119b2 0x3f415f80110266 0x13944da866d01f2)) (q (w 0x4540808cff09ce 0x10ba080c2b90582 0x155c70043ab87ea 0xb741608101067e) (w 0x40633681150056 0xb04217c0311909 0x55408084718036 0x329455984328203))) (q (q (w 0x10ce31c80b082ab 0x11ee5e08ceb04fd 0xeb467f85671c01 0xb0431e8259180a) (w 0x11ec238447d8572 0x4540048025136a 0x11c615f82b905ba 0x3874335822101e1)) (q (w 0x19bc4fd80ab0b12 0x96c2c385bc8157 0x3c633584a10786 0x1dfc3ab808310c5) (w 0x37ec1fd43c3918a 0xf0c18c813f0dae 0xe3c67e817d11ce 0x159408e84c10942)))) (q (q (q (w 0x28c6c889831572 0x5540ae8559000e 0x3f400880e919fe 0xafc15c800901f2) (w 0x32f414482c1022a 0x109c199819b136a 0x4fe238810108fa 0x28dc26288e301e1)) (q (w 0x40415f866f027e 0xb0407e84710022 0x11f4213811501f2 0x5746c8800681e3) (w 0x72407881510156 0x11ec23e84270666 0xb7415c82bf0582 0x7c01280fd0012))) (q (q (w 0x26d408081150056 0x2dc407f400788e2 0x7e09e8cb88013 0x2ae227845319b1) (w 0xb040498277085d 0x8e414340f1800e 0x2d8a049c0930baa 0xb0416e809301e2)) (q (w 0x5146cb4093800e 0x11ec57c40f1800e 0xae415f81330312 0x1084203800f05ba) (w 0xcfc003800301e2 0x304c2eb40f98582 0x3c07c866f0622 0x3c42108145080e))))) (q (q (q (q (w 0xb0419f80070006 0x49418880be81f3 0x3c607880f901fb 0x89422583890901) (w 0x1c8a07cc64d0c92 0x191403a8d8106b2 0x24c4da80f08203 0x1ec46680428127)) (q (w 0x214c44988670e92 0x704018888f0742 0x6c13080fd0ab2 0xeb467f81331006) (w 0xdd45aa89fb00be 0x18f4049823d0a46 0x101c16e82b90582 0x6a021c007028a))) (q (q (w 0xae415f809d08f6 0x10c003800f05ba 0x884051405f936a 0x33fc04886df04fe) (w 0x101c16e82b90582 0x392048c0070472 0x135433781730042 0x193455e856f0bae)) (q (w 0x135c2454093936a 0x1894049800901e3 0xc0c0f5804d17d2 0xc5a5813d0226) (w 0x2e12026c9b5001e 0x19146a785d7047a 0x13241e083cd164a 0x353c2eb409386b2)))) (q (q (q (w 0x19a433586450b5a 0xd641a8866f0126 0xc0048b9706a6 0x26d42dc4093801e) (w 0x32d42de40fd8c9a 0xae4026809301fa 0x10c4da805f04ca 0xafc16e8007080e)) (q (w 0x384c3f240fd8582 0x19ac07e8b830b5a 0x192c312864d001e 0x99415c804d0126) (w 0x101c02189b500be 0xb0415f82dd000e 0x45611e837881fb 0x220a092ccd10c99))) (q (q (w 0x4fe3dd88b907fe 0x1ec444883ff10f1 0x1ec209fc13f0636 0x4fc04287bb0636) (w 0x98c14484b1027f 0x53402581250fca 0x156459d8303023a 0x197408a84ad0c9a)) (q (w 0xb744da80930c96 0x17c132804d01fa 0x10c15f82b9080e 0x44a025c2c1000e) (w 0x193402582fb19a2 0xafc160804d0126 0x26d400382dd0572 0x101c02f804304ca)))))) (q (q (q (q (q (w 0xc0a680588097 0x1e3c1b588b6809b 0x1661b489af0b62 0x26d41108e1d1971) (w 0x4f415c82c119fe 0x8cc1314093800e 0x159c02c87b281fb 0x137404980fd0fca)) (q (w 0xf3c1e68351009a 0x192c00483870892 0xc15f84ad089e 0x9944da8007001e) (w 0x33fc59d805f0086 0xb0402584070572 0x43c22680e4809b 0x2ac0b981710c96))) (q (q (w 0xcc202cc2b9057e 0xae467f80938442 0x4fa055c2c10096 0x5344dd84b1158e) (w 0x8cc2ac8303023a 0x1a402c40fd99fe 0x2ac3f280fd027a 0x1c15c82c1009a)) (q (w 0x17c4da8043080e 0xcc2026c04b1676 0x159c2e587e51aba 0x24c0514059936a) (w 0x8f4181805700b2 0xb040258cff009a 0xd5420380070572 0xafc00380030086)))) (q (q (q (w 0xc15f83548097 0xef2026c043000e 0x33fc50f87e50ace 0x12c17c82f7136a) (w 0xb0415c805f04ca 0x12e026804b0622 0xd5400d800506d1 0x18f418683ad04c2)) (q (w 0x10c04e847b0006 0xb74003800f136a 0x13615c82c1057e 0x28c07f80871575) (w 0x4cc02683310442 0x101c00182c119fe 0x10c04e847b0096 0xb74003800f136a))) (q (q (w 0x19ba026c2bf0572 0x21c267864d073a 0x5340e8866b021a 0x44c70e801f036e) (w 0xc441998c05136a 0x2407881d0803f 0x7ac110864d0032 0x26d40078003003e)) (q (w 0xd541888333180a 0x11ec0268c05197a 0xb7415c82bf013a 0x101c003800f0006) (w 0x1e4da804b0086 0x846088cbd08f9 0x874281400989ce 0x6609982e503a2))))) (q (q (q (q (w 0x364c43285631259 0x6200fc43319fa 0x2427380211822 0xb0467f80070572) (w 0x1b7c05140098572 0x2411c809513de 0x6cc4da85a28013 0xae411c809508ba)) (q (w 0x18044d54019801e 0x84008404385ca 0xb0427380090032 0x1c02140098cda) (w 0xb0415c8d010006 0x11dc28384148023 0x19b41ab835b0c8e 0x645a1843e8033))) (q (q (w 0x1c0088239054a 0x82c1bd40118012 0x156c21f40198a5e 0x1c15c82c10032) (w 0x10e00382e48033 0x26d4025cced0715 0x13600382c10086 0x9bc3588953003d)) (q (w 0x32f40a6801b174e 0x96450f819b0512 0x2416081f90266 0x1340f0823303e6) (w 0x1c17280110032 0x340402582e48013 0x1c15c82c10fca 0x441198a1e8023)))) (q (q (q (w 0x260048145136a 0x1f5a00cc1871b21 0xb9400d820d0076 0x1c5a186dd0012) (w 0x328c0f582bf0582 0x241608d748013 0x32f41428bd28013 0xae4160825904b6)) (q (w 0x8418681f303d6 0x64199401f9946 0x261868009003e 0xb041d980071ae9) (w 0xec0d540198012 0x12e00c82c1003f 0x4ac5df86311155 0xafc160804b0036))) (q (q (w 0x219a025c3310572 0x18c41d6404d81de 0xa7423540578c5e 0xae4160866d00ae) (w 0x15c00f801a80af 0x24160804b05ee 0x2ccc008401f8032 0x2400c801f0c7a)) (q (w 0x10ac0fe81988013 0x7a41a08cb08033 0xc2c34d823d0492 0x19b40cc89ab1366) (w 0x7e31e8b330032 0x89c01b80711afd 0xd341a98cc300de 0x120407f842503a2))))))))) (q (q (q (q (q (q (q (q (w 0x81c30d830f19f2 0x86467f864d0c92 0x7c0f6821d040a 0x4cc0cd818b0036) (w 0xb8c07481f9152a 0x2ccc4b380190042 0xde00482e10c7a 0x12e4b5824902f5)) (q (w 0x2a5400c80370622 0xb84599896705c6 0xb8a01bc0090c7a 0x12e0048a950096) (w 0x15e44b8633111d 0x664102801b0076 0x6402583110616 0x241708967006e))) (q (q (w 0x28b4318862e8077 0x7bc0fa853b0a6a 0x2401d89671156 0x33a42c64009806e) (w 0xde333862105aa 0x32ac01b899d0331 0x23e412240378fa2 0x7f4028828105be)) (q (w 0x39ba01dc66d053a 0xc8c01d8323063e 0xb7a01bc009006e 0xa740fe83fd04d6) (w 0xc8c32f831f0332 0xaf46ba404b8a72 0x1f0c1c6405185c2 0xd0c1a78cd280b3)))) (q (q (q (w 0x2ab202fc66d068e 0x33c06482db0cba 0x30cc07082e303a2 0x1632034c36f0576) (w 0x14410585ad0236 0x14e4655819912f2 0x1be01b80090096 0x14a423281bf09e1)) (q (w 0x62c33686690c42 0x41c0e8408785c6 0x21c32e82db02d2 0x162043c2e30316) (w 0xfdc29484ad037e 0x1bc2de8087057a 0x1a410582890336 0x8244bc827300be))) (q (q (w 0x160c61582a100a2 0x14e42cf8cab0332 0xf4401b80090096 0x6644bc80510416) (w 0xdc0258cab0a72 0x138201bc99d0012 0x2972028c0c50a7e 0x13ac3df888701de)) (q (w 0x5f43df405989de 0x17e0cd80e90316 0xb8c582853d0bcd 0x25c37c88e700be) (w 0x25e415088c30eaa 0x31fc2c18c2b0336 0x17e4ce80371956 0x1be71d804b0075))))) (q (q (q (q (w 0x19a467486210c45 0x31fc02f84ad07ee 0x244ce806f1956 0x316c3ce405f806e) (w 0x17c09881270f7e 0x21e01b8009104a 0x2cd4265885d0fa9 0x1e7408f805e8127)) (q (w 0x221c27687bf0126 0xa844618755010e 0x30ac0cd89790512 0x1bc6558c7f0b06) (w 0x2401b8825133a 0x2bc46e8bb2806f 0x68443a877d10ba 0x2a6c44384ed0f7e))) (q (q (w 0x68424c87550542 0x13b43df84bd023e 0x17e44384eb10c2 0xfcc03c80ef1aed) (w 0x70c3aa877d10ba 0x1e74173819b038a 0x1efc430887500be 0x17e44384ed09d6)) (q (w 0x21d42368a3900b1 0x1efc098849910c2 0x70c0da87550efa 0x12bc173819b038a) (w 0x232c004882500be 0x370c43a4059806e 0xdc465805f095e 0x1be0cd8009104a)))) (q (q (q (w 0x108c30983e1118d 0xdb406184890dde 0x13bc0dd887508da 0x12bc3aa806f0f7e) (w 0x1643ce830900be 0xdc4658009104a 0x17fc15b406f8336 0x30c59c80c70872)) (q (w 0x11b4043c309095e 0x1bc0de81cb07ae 0x17c02c879d0336 0x2441280371196) (w 0x24e47b848c80df 0x24e411f8d8d10e9 0xacc049841f0666 0x232c25787bf07ae))) (q (q (w 0x24e2049c009104a 0x11b407b8333186a 0xca049c0090126 0xc240498bb3010e) (w 0x20943ce81271196 0xa8440140338012 0x6843aa87bf010f 0x1e740378033035a)) (q (w 0x2094465805f00b2 0x264a019c0370012 0xa8416882e301ee 0x66c19983371272) (w 0x41404386f480b3 0x4bc0bc405980b2 0xff438f82de80bf 0x1342037c29d03fa)))))) (q (q (q (q (q (w 0x32740cc85370436 0x1e8c3cd406f80de 0x27b2043c2b3057a 0x19b419b8331031a) (w 0xa6c47e40938532 0xa6431880b10e3e 0x66c1d78058812f 0xdc04b803280b3)) (q (w 0x26ec30b83d8812f 0x164183840509d6 0xa641988009133a 0x218c1f888c4813b) (w 0x22da055c65909fe 0x21ec31d81e7097a 0x82c62186130156 0x272422b83da8157))) (q (q (w 0xfac28084ff10f6 0x1c412f866d0be2 0x248434a87290156 0x101446a86ef0d2e) (w 0x244ce8059060e 0xcc4129828113da 0x25c04e82990cda 0x24c7118cf6812f)) (q (w 0x27633689ed00e2 0x1e9c0bf863b19e1 0x27b4038809d103a 0x79c20280930cda) (w 0x164140820b080a 0x19b4198899d04a6 0x16604b82990012 0x20d414c829b11e9)))) (q (q (q (w 0x33a447a405980b2 0x89c1c7822a8127 0x25e33685950b26 0x214a049c2bd0125) (w 0x29742b6887909d6 0x54c0498c84813b 0x24e00480590076 0x3852055c18b09e1)) (q (w 0xcc444c8307063a 0xcfc09740c39856 0x33a41f28a0b057a 0x25447a80c58416) (w 0x23b4070810d0fae 0x16441a85b302a6 0x6e41e68172818f 0x1a407180cf0b82))) (q (q (w 0x62c21281d101fe 0x2a5411385a880d3 0x1a204cc2090132 0x167c061832d018e) (w 0x2ac04c87290126 0x1a5449788790262 0x1ec40748749013a 0x16cc0a9819b0316)) (q (w 0x2440b8059106a 0x1e441f38b1a80d3 0x30ac18e82d91132 0x1a415180bd12f2) (w 0x16cc0a9887910ce 0x1a544c58059106a 0x1ec40748749013a 0x2440b819b0316))))) (q (q (q (q (w 0xa8c14d87cc80d3 0x177c4a44099906a 0xf6c447836102c2 0x2644498c6b060a) (w 0x13ac429886700f2 0x1a5c33e892100d2 0x2440b8749013a 0x3a441a80930b3e)) (q (w 0x1a60c587b10336 0x224381823f06d1 0x24bc17982270506 0xc1c08f8a6b0d2a) (w 0xcc414d82df0f22 0x1ec403482a1038a 0x205c336819b0316 0x20d42d981530012))) (q (q (w 0x15a034c0e900b2 0x265416c895b0fe2 0x9941b183370666 0x20d42d98153111a) (w 0xaf41b4405780b2 0x15c03482e3160a 0x16441a85b302a6 0xaf4626862280af)) (q (w 0xb8c58280bd05aa 0x15c47e803280d3 0x2660868d7a8127 0x2b745758e170852) (w 0x1a404989af0157 0x2b743f98aea8187 0x24c0618069135e 0x189c086802e8187)))) (q (q (q (w 0x2ac700402f971a 0x23843db804110fe 0xbc061881d116e 0xcb415182a10126) (w 0x62c07480570012 0x2eca017c19b00d2 0x185c377803308d2 0x111c43684bd11aa)) (q (w 0x2440e88b70f2a 0x8fc4d7404180ae 0x15a408684810882 0x23fc23387f10c96) (w 0x1a40c580e90082 0xc741838c2b0336 0xbc19882d9132a 0xd641e68d86805f))) (q (q (w 0xcfc27885990b82 0x4bc13a809500a6 0xf94062804f006e 0x164476810d03d2) (w 0x1a40c581ed00ae 0x267c14d82a318da 0x33a415e820b0cda 0x39f439f4041805e)) (q (w 0x1a0433e82f51022 0x47428086f90de6 0x1b420581730f86 0x118c2408359083a) (w 0x35d43258d810aca 0xac11389490ab2 0x2407f84250a5a 0x7d44ad805700b2))))))) (q (q (q (q (q (q (w 0xacc151828918da 0x33a415e82d305aa 0x1a40c5804103a2 0x267c14d82a10336) (w 0xae017820b0cda 0xb644ad87f10125 0xd8c19b8333132a 0xae13281f50056)) (q (w 0xbe015805901bd 0x3274017805f0065 0xac24e826506c6 0x1ba019c05700b2) (w 0x15c02c8009006e 0x70c07f40378056 0x88c172818f0026 0xec2d9804b0656))) (q (q (w 0x32ac14e81fd135a 0xac0198037005e 0xae004866d00b2 0xd4c1ac80750c99) (w 0xe4417085c1043a 0x19b407f801301a2 0x1702009c02b0042 0x186c24083531372)) (q (w 0x874326864919fe 0x84336801305ca 0x18f459981990056 0x1ec403b8b748027) (w 0x1444888170e92 0x192467f86031c1a 0xb9415981f9043a 0x24015801b05c6)))) (q (q (q (w 0x1447a402f860e 0x34417082050067 0x6c009802f01fe 0x2ccc0cc81030042) (w 0x2419581b50c7a 0xca009c3310056 0x4c10180f90ace 0x6c198832b036a)) (q (w 0x66401580210012 0x23d2009c63d1666 0x180c002802f83b6 0x57405f82e10c92) (w 0x4c19682190442 0x664015801b0cda 0xba002c63d1666 0xb8432480310c06))) (q (q (w 0xcdc10c822102ba 0xac00d866d000a 0x1631e8b330332 0x4e10c8175137d) (w 0x24c4076402f877e 0x1e443d88879015e 0xc440b876f10ce 0x181c565858b0952)) (q (w 0x9ac2b78101147e 0x2df421283a31b02 0x26fc159818b0c32 0x8400d82e105ca) (w 0xcdc0cd83b70056 0xbc1988325060e 0x18f45998199002e 0x3802017c0050012))))) (q (q (q (q (w 0xbc1dd8009077e 0x6640028017077e 0x1631e8b330012 0x35ca017c04d14b9) (w 0x22640548749119a 0x8a427788530986 0x1d240cd824c8067 0xcc3d8857f005e)) (q (w 0xce11480210ede 0x1c843a481590f21 0x13b43d888670afe 0x1c244a9803310f2) (w 0x358435e86bf0d5e 0xce010876f0452 0x1a5c6ae89211679 0x91c190809d0662))) (q (q (w 0x2c1c0e8874918d6 0x224c40b81eb0cda 0x6c2758853010a 0x1ec443380ef0012) (w 0xac010876f09da 0xc8c0d38898806f 0xa9c0ac83310f22 0x219c04280ef006e)) (q (w 0x13b427587b110a6 0xac010876f0036 0x91a020c009102e 0x254c017819b049a) (w 0x5dc09882f10d7e 0xa9c401404b8ede 0x49c0fc89d4809f 0x62c03d879105ca)))) (q (q (q (w 0x2c1c3a488cd036a 0x1ec42778853009e 0x224402088790096 0x205c0f580210066) (w 0x24015801b1126 0xf0431284da8067 0x22646ae86750cd6 0x1ec2b883091122)) (q (w 0x21e44298c6b0f22 0x19b427684ef036a 0x1d2412d8289060e 0x194c5684041854e) (w 0xb844df88990c06 0x9bc25681f90cd6 0x262c33e86af15ca 0x165434a8697071e))) (q (q (w 0x19b42d2802f1aba 0xa240cd80210ede 0x1ec403b825104b6 0x205c44983330082) (w 0x1d24004802b0036 0x141838331054e 0x219c2098890805f 0x21e4275803710a6)) (q (w 0x1043d88077005e 0xcc40cd82a70e92 0x1400d83070666 0x843b78009102e) (w 0xe9a017c8930056 0x5dc3a488cd048e 0x38344c08454806f 0x1a5449789c11122)))))) (q (q (q (q (q (w 0x97c08f8a6b1132 0x1e440cd832304a6 0xa9c0ac83370662 0x205c010801b006e) (w 0x7ac55788930012 0x3a417081f90056 0xbc01982b305c6 0x62c5834041800a)) (q (w 0xb8c02087b1009e 0xac01780330566 0x2242017c00503d6 0x1ec4de81f916ea) (w 0x214c56f874905ca 0x19b4277804f0316 0x2440b802b0036 0x254c7114033860e))) (q (q (w 0x106442986bf010a 0xacc01987b10272 0x1e4459385f1155e 0x66c190825f1812) (w 0x1cc19b83311132 0x19b440b802f0552 0xac01080090036 0x6c018800503d6)) (q (w 0x46400d40058056 0x35c448402f8056 0xba019c8170e92 0xaf46424041800a) (w 0x25444ab8c67155e 0xc4015804103da 0x26a2025c02b0036 0x2a340c8404f974e)))) (q (q (q (w 0x319a02bc2c11486 0x73c1c040598c3a 0x8542b98e1680bf 0x1a619b849d0546) (w 0x79c2a6851300b9 0x281c034850f0392 0x227441d843308f2 0x79a02ec8ff0c76)) (q (w 0xc1c0e48659096e 0x8543098331066e 0x10cc02e8aeb0c96 0x17639488ff0c76) (w 0x106458d84090cb1 0x79c2a684b700c2 0x18d431d863905d2 0x1ca44c5892f0d1a))) (q (q (w 0x1860988a410d2a 0xcdc18389410889 0x17403081c90666 0x1dd45208695125e) (w 0x223c09882e90c9e 0x1edc47f863b1bca 0x103c240405d8c76 0x2dac22c844b1372)) (q (w 0x1a62e28c3d18ce 0x1b619983110265 0x17544bb802b0cdd 0x328c0fe8c9e80df) (w 0x55a039c2e505c6 0x2a140168b01004a 0x1b455d8a1f0dba 0x952016c25903d6))))) (q (q (q (q (w 0x95203acb0500de 0x25614c809383be 0x344404ec2d90df5 0x25401381fd1886) (w 0xe1c5ed8572812b 0x2f041f282d50c92 0x34441589b5053a 0x254049802705c2)) (q (w 0x2e84437407580ea 0x1bc03a409390ee 0x200c0e088cc80eb 0xeec1b44095866e) (w 0x2ae1dd8e008153 0x7ac47a81c90656 0x81c5428aaf066e 0xc401385d1041e))) (q (q (w 0x2fe16e80290036 0x224c46689a90f61 0xcdc12b8ca08187 0x2fc33740c59502) (w 0x23c0458460817f 0x1182011c0d10046 0x72c212408b81a2 0xcdc12b800c811f)) (q (w 0x26d40478a810666 0x26540478332801b 0x36170808b001a 0xa9c199853d00f9) (w 0x18f440181bd0556 0x95c29e408b85c2 0x2a04199833700fa 0x2c62047c2e10c7a)))) (q (q (q (w 0x31e40b83071ac2 0xa9c399853d06d1 0x31c19880b30556 0x1e445358695125e) (w 0x73c0e28c4f102e 0x22c006808f0336 0xc431e80a50046 0x9c17082b301d2)) (q (w 0x8e30c8394801b 0x1c6c39889cf15a1 0x226420d8309172a 0x8c43d881b50f22) (w 0x1d2444988910452 0xa240cd8031102e 0x143c53b40b38662 0x127c3c0816f0612))) (q (q (w 0x29aa064c7bb026e 0x8a411840d7832e 0x32406b87370f2e 0x15042a740c98336) (w 0x1dc0c089a90d2e 0x207c39f87a70b42 0x66c0648821103a 0x1d5c11887c08193)) (q (w 0x53c49e40e18c3e 0xa7c577850f0fe6 0x3241a280d90c96 0x3a401389b51576) (w 0x7040e480d10566 0x2cc0e080c981c2 0x39dc4df83a10046 0xb8407483310512)))))))) (q (q (q (q (q (w 0x6c05f800d004e 0x13640be40b38336 0x339c5988339059e 0x66c15980e90192) (w 0x129a064c1c10392 0xa7c28781dd029e 0x32430c896507f2 0x7240e08abb01ce)) (q (w 0xe840688027136a 0x18ec55d888e8193 0x1f406480e390ce 0x3417080310166) (w 0x1f72059c01b017e 0xc406388990836 0xe8418382e10566 0x6bc2d08080818f))) (q (q (w 0x32635c87270cae 0xfa442185a1107d 0x196432b84ad0a32 0x203c1f584d281db) (w 0x6bc0408d611402 0x324076872d0cfa 0xcac55d80c7076a 0xe843248b7d0c26)) (q (w 0x265412b82890442 0x2c1c25d830700fa 0x340598333066e 0x26d405f82e10566) (w 0x158a006c01b004e 0x1dc39b8735015e 0x1afc357895304e2 0x2cc416782ef0d7a)))) (q (q (q (w 0x198c05a40b399ce 0x7fc3dc40bf84d2 0x1ab44978d6105e2 0xf2c4d440c7817e) (w 0x32639f87a700ee 0x7240e080b3018e 0xeb2059c19b039e 0xcdc10c80ed84ae)) (q (w 0x7e431e83070166 0xc4c3c640b38566 0x3c63c087370eb2 0x1dfc3e080af10ed) (w 0x254c07880c70612 0x70406480bf0d62 0xa240cd81cf0392 0x2be32783310666))) (q (q (w 0x6c05782d10165 0xb8c15982e503f2 0x2be00680270c9e 0x21c43a28293018d) (w 0x254c34382708167 0xbb435e86bf0d5e 0x31c67382cf0672 0x2a1a059c16b0166)) (q (w 0x2aec27b40bf8392 0xc1c19882190046 0x7e400d81e30166 0xb9432782e30566) (w 0x9c05780bf001a 0x11442c183ac8167 0x2c1a063c1cf1502 0x32207bc3370432))))) (q (q (q (q (w 0x70405980f99662 0x2bc06380f70336 0x7e4171801b0c7a 0x34013864f05ca) (w 0xc2444c40af962e 0x26bc49783bb05de 0x7e411482690d5a 0x1e4455d8b19111e)) (q (w 0xb9407b88cd036a 0x9c00682e30566 0xc40578893102e 0x6f428f40b38036) (w 0x3b2059c00d0166 0xccc19b8a8105a2 0xa9c1d640ed8c7a 0x13406b40fd8432))) (q (q (w 0xacc1d683231132 0x205c3d8879105c6 0x223c5be89ae8203 0x7ac102821d0656) (w 0x18f407e83310202 0x7140cd80b305ca 0xb8c07681cb0ede 0xc40578027001a)) (q (w 0x2aec3f840fd8036 0xb8c17280fd05aa 0x1dba07ec027001a 0x388c3c881c3009a) (w 0x26a413786b112a6 0x1d24466819b00ee 0x2cc3d880fd01ee 0x7e405788171126)))) (w 0x6c018800d05ca 0x1b 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14647012050793696149510),(2,136904231870644),(3,136901748482199),(4,15034212539),(6,1080985970252660910),(8,9298280534813705658540),(9,626472924366146515326624735401),(10,657604719695413264),(11,16980582641),(12,1026923531123130535),(13,1425454),(14,704545),(15,5111783781664299366722257042989190),(16,123160269013145),(17,76473745663680669208248497),(18,1171591),(19,2031838),(21,15034212527),(22,2776772210429869128907888152103029257834676391),(23,16644833503),(24,794671),(25,38884462597017226742409589121752621094),(26,981870484633411611),(27,37221913397625977273618626792856477718),(28,16644177936),(29,8707867607774138826921),(30,977373488317800582),(31,8855491120847081283680),(32,15034212532),(33,136901748482214),(34,132502762291357),(36,122056328028246),(37,16175071455),(39,4178567610927758892747803649630230),(40,279807093676091713846755196942),(42,133603280773259),(43,133605831164091),(44,1121529914053157045),(46,69519064361968456803246112),(47,15100928145),(48,4665340483914430798377818492493849),(49,32342344757422828875407377),(50,8523395667834455711882),(52,9187564043224166563992),(53,111225787599529900205940815),(54,16711639200),(55,1695919),(57,125356876357782),(58,131956294934606),(62,133053592060070),(63,940939013525403965817992208413),(64,15705358442),(65,34155069322960336895287313),(67,777481055169193383263822635067),(69,1121498572938010769),(70,8855450587898061381647),(71,1121498572938018961),(72,9298280512273180385431),(73,114857251076309013274214460),(74,6494037627699683131441),(75,584378731273534541975605698589),(76,8597191663976422056087),(77,14020088508102268911676),(78,1103503966644592807),(80,810742502202146832),(81,76171514195260712320131240),(83,76473450479738993235148974),(84,76473745650164372096737376),(85,1139547611030405287),(86,131956496654414),(88,1982578),(90,747788327911460538984306098190),(92,616566986015765835073474797762),(94,132503299317935),(95,16980385949),(96,73450434769743748716011658),(97,326708294157513406181957256344753058005006),(98,68915745398033478054977670),(99,1139534412796534904),(100,3772919421276118947905363673137184),(101,63144699065729541132234931429791997978),(102,8929296117045101379750),(106,103366643761299),(107,37781108803955435071840278),(108,134704335896755),(109,15503966254),(110,24181431311140196295327761),(111,136901278662824),(112,41875428411633556984606132144085139478),(113,123160202174560),(115,15705358563),(117,8929305097852251537552),(118,136901211455633),(120,708149460797181072403431948316),(122,131957369086030),(123,1080959579289026704),(124,4868238866329193396736098220425248),(132,8781632077066292002984),(133,1139544311757291745),(136,8265123242997524987979),(138,4908927502814793152104575720980619),(139,15704465514),(148,133052987965608),(150,8412728729037172129949),(151,9150666051479267565736),(157,67102245961128243788775583),(160,927825091356778519),(161,129207515725921),(164,16644915306),(165,70730351788226114403811475),(172,11611119761),(173,16644276252),(174,1135044011536818345),(175,14508844018487257410519054),(176,1040438174134181905),(177,1080967276810059920),(178,75264524660127115457077442),(179,601709892007997357696298074250),(181,711654513233231905),(182,995414275643351176),(183,549711876443407409131537268882),(186,9335174031211019157681),(189,1008901983841632390),(200,1094498968896159890),(204,125356406571176),(210,317181384845330884921201120547695771091078),(211,37781108803954885181751310),(212,1080992019110371496),(215,16108011632),(216,999886538988011673),(217,1085463729074946190),(219,8855504605810728960144),(227,1094503917571096746),(233,810742502202245148),(235,34458075442046894512341010),(236,194621209362531),(239,15503589551),(241,1139542659268198544),(242,15436824666),(243,15436316700),(251,708169710489145041243779358748),(253,76169189635261759453733009),(256,9187519003930163273897),(259,126456455119022),(264,16644964464),(265,599230082477633348800110346374),(266,1035926882221416550),(267,16308985879),(278,10994736874783114616842),(282,133606434889901),(283,9298208454129453703324),(285,34156139261164601313984526),(288,3205006987011381251101328037863471),(289,1139543212648169641),(290,1053944578930204810),(292,103366643605651),(295,1121528814004224177),(298,15436726350),(300,12550799533),(307,4543650969287522827644421900861462),(309,16376553667),(310,279806791223248854758038175773),(335,75264635295515424098238598),(347,4427745561524495081490),(354,1121528813870031014),(355,1089973376486105234),(358,10551803339584254976022),(363,57128423450335020332531856),(373,589321724873593301054369431686),(383,16175054894),(384,1121523864390131863),(386,100949475365900790123339790),(394,8302039238702620049576),(395,136905439977641),(396,16242311280),(403,9335169527061702738093),(404,34156102417216046910119953),(407,1121528811051458737),(413,2914887322415409610766),(414,37783101309046414865981457),(416,136905372786883),(420,74962256307231708297945248),(421,133056142196905),(430,1121523864390131878),(431,14508844018487257410519057),(433,16174546990),(436,133056343834720),(437,5050924143831538510193329028325408),(439,106662426919046),(440,16644784218),(441,113263121064070),(442,1058449279075737739),(443,309519165923789306921090285597),(445,76171514204273412018700455),(446,1071983718934585510),(447,708171222568765808353030750240),(453,76171514204273412018692263),(459,8966144560396730990760),(460,76473561160204537420161218),(461,623997044324505297010971508908),(463,120407194837134),(464,15772401871),(465,76473745663672971955609752),(466,2292169800922241311058070801211409),(469,34155991790794801254899726),(472,73148498426724169733521542),(473,139100771680406),(474,16913318012),(476,13429788193594314203180),(479,1139547610426065065),(482,86444136643141245315014673),(483,67708073929989314959261830),(484,15100977309),(485,837756402310529047),(489,623997044361407791259610415304),(494,1504313881274138638),(495,86447051553013548121456719),(496,1022612225890252600466699935773),(497,16175055023),(498,136903694655654),(499,73752739939530917873901651),(502,1032515441575152628765896966170),(507,139102986346675),(510,133053390643369),(511,264946977058585738679398121486),(512,981883686357368922),(513,1135041812513890484),(514,11745468573),(515,136905372426419),(518,225322920576877649162462814225),(519,8892357587952331268290),(520,4624946526731039330177480918401192),(523,1080981022584717456),(524,11585118260681968443421),(530,86871620378763),(531,136901882765489),(534,38884462646547523806025379523173154863),(535,16242180143),(536,127006613561513),(537,1982551),(538,1080992019110232231),(539,1085490670397636704),(541,136349643104280),(542,1360184405452513294),(545,136354543165518),(546,126455784022190),(552,139099832058001),(559,76171514204273412018749620),(563,136904768463029),(567,71939498793112198920126603),(569,5132063720829920510799372017369208),(575,777488611213829415970521333810),(577,15680241395252085268494),(578,12148015261),(582,27808651527885493341773846),(584,1878051077896093722),(586,126454441107486),(587,41875712499088502384089682609608974362),(590,11745435808),(591,8855491084563197567006),(600,123159127375919),(604,1121527714358689959),(605,136903694557344),(609,896306371543924372040243961903),(611,5801323809674264364125649811922976),(625,9187564042675887235246),(634,856730677555827116400691798094),(635,8929260061856380600488),(638,995415378242396298),(660,16242229475),(661,1076485117055426698),(665,264946673683342639256731623438),(670,1094473127285817464),(673,1085498366040080557),(674,123710025113776),(677,86744227978485430709772319),(686,5111707018198229858450936409882638),(694,10551893412126692392977),(697,1080992019110232232),(698,68914970576230088600330374),(705,16980025504),(711,86744596985428897320542222),(712,102815746941075),(725,9335079424827686379659),(729,122608567050409),(731,15100878993),(733,16242032718),(754,1032515441575152628214060523546),(756,15436218384),(773,1135044011537268886),(790,1135043461982617780),(807,16711950489),(824,133056410632361),(825,2150183021712667094620374800023562),(830,3481969),(831,1292559484488826894),(837,5801308950768048777592174132060182),(845,128655411290286),(846,1103513862249234576),(853,3383599),(855,3481903),(858,14942313105852063088706),(859,109412398870107956040917039),(869,1080944184179867760),(870,702641815480746012),(875,34155069322960886986653713),(877,3514703),(883,9187564044322335940742),(884,1121530462735163553),(891,1053922586415644778),(897,116009685147786),(899,3416427),(907,24181431293125797785845777),(914,1292591920887226382),(916,3416445),(928,133605831155925),(961,1292601820317450300),(993,1080977169931051089),(995,837749804301860922),(996,1878135743177392220),(1003,1008886590141939808),(1016,1121530463741853863),(1018,71032730835103358228185226),(1023,134703195054261),(1024,76171292834334579537576138),(1051,8633918497494601515146),(1126,8264925050529462878257),(1133,1094503917638443206),(1140,1094504467595583690),(1141,16308986006),(1144,133603280773290),(1146,15436873824),(1149,47524079486250547640523421628393324575),(1151,2031846),(1168,3481935),(1169,16174620832),(1172,707150362641645626),(1174,10551947455322220896270),(1175,3416379),(1177,4612172457219889520669),(1178,1134987379708313724),(1180,1135009372759654556),(1185,16980418780),(1186,16913465468),(1189,3547439),(1192,134705208270944),(1193,3514655),(1194,1121529912374952103),(1195,16644833376),(1198,16644522042),(1199,16644292638),(1200,8191142586633432547467),(1202,139104933011672),(1203,12550815917),(1206,23878056036510077672480790),(1210,8191196638075298168971),(1212,16174776495),(1218,3383631),(1221,3416411),(1226,12685058214),(1228,139104395567264),(1230,16979976365),(1234,133603213549707),(1237,1035923583082487942),(1240,8486340030308973068315),(1242,2040037),(1245,1135030266030686301),(1247,133053390684326),(1248,94905289007684416478355482),(1249,15772401839),(1251,1135037413930401964),(1261,1135039609732145308),(1269,139104060407989),(1270,1071960626908471438),(1277,139100771664026),(1280,13577366650333239574576),(1283,9187505493132019597506),(1291,71939794188743396533059756),(1292,16175055055),(1300,1292566082363998234),(1305,1094503914617913483),(1313,133605831098555),(1339,75263601827462591728287792),(1342,50183387480173683166177222504774762543),(1344,11342708881),(1346,1035925232752582790),(1347,16979853469),(1349,34155991687194967395319822),(1350,1728659),(1352,11342651527),(1358,136905506881749),(1361,23879015370781403396653070),(1362,15101034649),(1364,16174776489),(1367,126455783997608),(1368,16175161566),(1370,16174547089),(1371,16309305491),(1372,15772475614),(1373,15503966415),(1377,136905506963637),(1381,1139547611231781084),(1383,94904624852840169098043423),(1384,13577925168710481223788),(1385,1058469622188753101),(1397,136905506881717),(1399,9187577552375861838018),(1402,139104932831445),(1407,10551893412126692425745),(1408,139104060407995),(1411,1080959579356135568),(1414,132503701921952),(1415,67103500276667713489895563),(1417,104576695564619044209549341),(1421,12765709898993713274909),(1422,1139543212648267957),(1426,76473561110659443088392348),(1433,1876088),(1441,16174768301),(1445,1058449279075721355),(1451,9298244509318174679241),(1452,16308986022),(1458,37782916796570231252451357),(1459,11142189231282564939793),(1461,136905372786904),(1466,32340979549720044529565710),(1469,9335124487215729164461),(1470,139104933011688),(1472,139104932921525),(1474,1090000867967975594),(1475,129208119705630),(1477,106663769268362),(1478,139104932790453),(1479,139104597016685),(1481,8781690634855624401031),(1483,119310837670039),(1491,927828394320977935),(1493,13577312602188029493265),(1494,34155733468823776722681870),(1495,7600896314770914394139),(1496,8855274911783164182555),(1499,12322934001327489499150),(1502,1026919682966675591),(1504,68915929865480813361356946),(1505,579413066993516285054074077322),(1507,837768498281513018),(1511,810742502202261534),(1514,73450914551757489147551878),(1515,8966189605742343676070),(1517,15503966383),(1527,16175194339),(1528,1139547611231781052),(1529,12550840480),(1531,878300895263449260),(1537,134705611301043),(1538,16980074672),(1540,1121528813870096557),(1554,15436562490),(1557,16980025520),(1560,801727605292286086),(1563,12550774944),(1567,16711819465),(1569,1121530463741403303),(1575,725166407867940880),(1582,8929296117045168758982),(1586,62871522033747764010164363),(1587,136905574195431),(1589,8265069165717538734161),(1591,136904768397462),(1602,16242180192),(1603,13355924648408021327914),(1606,1013430877135913114),(1613,1094501165839032494),(1614,124806650757288),(1616,8412526040113757872262),(1617,12550791341),(1620,102816485335207),(1621,12617900201),(1622,8855364976073895190575),(1624,9298240007917838819515),(1627,15680295474736128458800),(1631,747684409763840134),(1634,16308985991),(1636,1026923530921762951),(1639,9335174029561080225960),(1643,75263934283211826116313222),(1644,1135041810500378803),(1647,15100936345),(1652,15503605935),(1656,837755298369495067),(1657,10604044318),(1659,15436333086),(1662,16241639454),(1663,1135044011537268916),(1667,1053941280395296874),(1669,2292167328366708793777896890294289),(1672,927840490828922958),(1673,264946673646399610962649014289),(1700,76473561128674390548431036),(1703,1089998668676251814),(1712,11585037196439035723823),(1714,1139544312159985845),(1722,2031858),(1727,14206428078128464511811598),(1728,1121530462668038296),(1737,16241623068),(1741,1094503917571162290),(1745,10551893420373096783894),(1748,9335169524304802873450),(1749,8633923006042299809964),(1750,71335294353921087464898728),(1757,8855419025868774957083),(1760,309517351944682983435171766286),(1767,76472232863998246252265550),(1775,981871590655615111),(1792,1982694),(1803,136905507012789),(1806,1026919682966642856),(1809,10551803340134145040398),(1822,1139544862251368629),(1831,747786513489713412628992614414),(1832,8855491099955487432747),(1847,136351522848936),(1851,1080963428250927248),(1852,136905574203633)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1314897 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2ae40ba847f10c5 0x216c13781f9137e 0x1a5c114892f0d5e 0x2e9c711815f0d2a) (w 0x7043c587ab175e 0x2044013819b0392 0x34656803110a6 0x952026c0750036)) (q (w 0x19245cb86030aa6 0x1f411084bb05ca 0x1341998b0701ee 0xacc0138075001a) (w 0x2e9c5148e22809b 0xc1c3c587ab175e 0xcc40cd81c90382 0x13203bc811066e))) (q (q (w 0x214c15980771cee 0x1d400d800d0062 0x70402787aa809b 0x7e407b819b009f) (w 0x13417182e101d2 0xc40068853195a 0x16ea026c0750036 0x344423385471586)) (q (w 0x2a040768257088a 0x73c1998337011e 0xc40068853009a 0x3601380750036) (w 0x26d42c180c50665 0xc8c1538330809b 0x214c656804e80eb 0x70466b404f8336)))) (q (q (q (w 0xcc40e4832a80ef 0x7b40fe821901ee 0x3a406b407d83d6 0x2be17082e50566) (w 0x267468886271c79 0xb841c384348167 0x3b615e8aeb1c2e 0x328207ec9950665)) (q (w 0xb8c55780291812 0x3c671180f08203 0x40e13786b112a6 0xf2a082ca190019) (w 0xd7a083c18101e2 0x344c437410f823e 0xc9a089c7ad0e8a 0x2ec0c84119802e))) (q (q (w 0x17dc33781d717de 0xb2c5548d110232 0xbcc1598c2b060e 0x2b3c144828b051e) (w 0x215442d8e4f0452 0x24bc5d78743001a 0x388c34b86af0d2a 0x7243c5819b0f56)) (q (w 0x73c0e08ba71022 0x46608288510036 0x2aa433585b51a21 0x13141798c2b060e) (w 0x1abc72781190512 0x388c34a8697125e 0x1e2c3d58baf174e 0x66c0e781c90382))))) (q (q (q (q (w 0x34558885b0452 0x46608288110036 0x248c4cc85831a21 0x466082800d0232) (w 0xcdc19782a91a21 0x2aba08dc9230666 0x2704159885b02ca 0x388c34a892f08fe)) (q (w 0x276c3d58baf174e 0x73c0e481c10f16 0x218c013811b0336 0x20ac00d800d0232) (w 0x12c4082881110ae 0x341f1801b020a 0x1a541f6885e801b 0x12dc43088fb0c62))) (q (q (w 0x66c37481cd060e 0xb4416c88630f16 0x30ac1e483370662 0x13944288131109e) (w 0x139c27487ab1022 0x15140254105801a 0x343368543001a 0xcac3928dce8233)) (q (w 0x142c0e488fb174e 0x337c2db801b0336 0x34442d98aa91246 0x1eac2ec81050232) (w 0x213c408882b09d2 0x416006804b09ce 0x12c2c185051639 0x217c04383ec8233)))) (q (q (q (w 0x218c27a8309096e 0x216c497898b0232 0x67c7118d130d2a 0x34445d383c90f16) (w 0xabc156801b0e86 0x41414482a30552 0x1eac40888510262 0x12c27484e709ca)) (q (w 0xacc1f34087801a 0x26ec0ce80d7091a 0x226407788790f22 0x12140e28162820b) (w 0x2bd44ab411b863a 0x41418f8b250cd2 0x13ac3d888670236 0x214c3b7895109de))) (q (q (w 0x6c0108031102e 0x21c056802b0082 0x2ae4222400d801a 0x30ac15c80090d36) (w 0x9c65580b2810f 0xc4400489c300de 0x326c1b4406f801a 0xc419888531576)) (q (w 0x6c00680090622 0x574051406f80de 0x28e19882071936 0x6c018800901c5) (w 0x3400d803110a6 0x6600c82e08167 0x26d40598ca30022 0x34004806f004e)))))) (q (q (q (q (q (w 0x1cc003801880df 0x9c00cc9b51946 0x1ce03780ad001a 0x2ce03780ad004d) (w 0xb82071c0f500dd 0x152430540438086 0x5043d540f58716 0x96c128802d009e)) (q (w 0x1c07a83b3180a 0x1cc00d80ad09e6 0x1b40e081cf0c9e 0x10c07181f900de) (w 0xdea003c00d0166 0x174434d8dab0622 0xb8c074804f0742 0x13cc071800712ce))) (q (q (w 0x73c039801b015a 0x10c0fc806f00da 0x20da003c00d0166 0x13c21280cf0742) (w 0xb8c4aa80e900ee 0x1c1608cc512ce 0x73c0e0804303f2 0x6c059806d0c9e)) (q (w 0x1bc27980ad00e6 0x171412a4007801a 0x22016c0070b8e 0x2554016866f0a12) (w 0x1c5a1804300da 0x25e434d402d801a 0x328400f830b1562 0x3324171802d062e)))) (q (q (q (w 0x5c0218b430022 0x1e003800d136a 0x110c004401f804e 0x1e003800d003e) (w 0x362c882530491 0x34c006852b1485 0x36475800b0b22 0xf1a00fc56f155d)) (q (w 0xb664684a709da 0x42a027c5cb17ad 0xd6c1cc406f8a6a 0xee0f5803a80e7) (w 0x1a2a047c06d011d 0x2dac27140ad82ee 0x34e0ea86728167 0x84a00fc565003d))) (q (q (w 0xa2404a40e3828a 0x41600e8112812b 0xeaa085cb4b0229 0x5ac081411380f6) (w 0xb9418085528207 0x159c10285510ba2 0x1ce1a78072822b 0x38a026c04d011d)) (q (w 0xa7417540e389da 0x42e1ba810a824b 0x2f6a093c55f0735 0x13146ef412b89ca) (w 0xbe01780268267 0x4de01784e5004d 0x4e601781c112bd 0x24b40e481f70f19))))) (q (q (q (q (w 0x290c4ae413d8336 0x35d447f85250196 0x123c20f838f0292 0x12dc0908b131636) (w 0x262c394894502b6 0x1e409e8695125e 0x4dc00383710072 0x19b409c81cf0392)) (q (w 0x1ad2065c02f004e 0xee209fc4b50966 0x36b20a0c57d0496 0x46433582430646) (w 0x169c55885050a16 0x4fa0a4c86b10e2 0xe4c1ff80dd07de 0x11cc335413f8242))) (q (q (w 0x19b44618da90232 0x19c46d641198af2 0x167c4f58b0111d2 0x22d45bd81610bc2) (w 0xfd436b8305071e 0x1a5c33e89210232 0x221c43a8121125a 0x1c425879d0eaa)) (q (w 0x73c0e4819b026e 0x250c285866d0272 0x9c065802f0a0a 0xd2c29288fe8233) (w 0xc8c0cc803b142e 0x250c3368b010cd6 0x9c065802f0a0a 0x14945c982e48077)))) (q (q (q (w 0xe5c47f820517aa 0x19b409b800707aa 0x9c01785051286 0x35d4065803b0b5e) (w 0x9cc29487f48077 0xb846748621084a 0x30ac1fb866905c6 0x176401d831f03c6)) (q (w 0x73409b800707aa 0x141406581cf0382 0x52201dc02f004e 0xbc08c803b0c6a) (w 0x504643403b8196 0x1c3c383863303b2 0x4fc34a80dd0dfe 0x21bc09e81210726))) (q (q (w 0x21943a288690f1a 0x4dc0038635105a 0x4e40e781c90336 0xec01780cb0ca2) (w 0x1242065c5d90bee 0xe4c34a8aa308b6 0x21d445e8121125a 0x21ba06ec79d110e)) (q (w 0xe40ad86350652 0x3740e783710422 0x374065819b0392 0xbc0e481390076) (w 0x35d400381370336 0xec03c80388077 0xbc0e78139000e 0x28403c8bce8077))))))) (q (q (q (q (q (q (w 0x3f410588fe8143 0x2e9c00d849d0142 0x9c00383d509d2 0xcd2050c03b005e) (w 0x6c050829913da 0xec00383d5174e 0x9c274866d00e2 0x17c01740a1805e)) (q (w 0x257a050c0a10197 0x1c050801b010a 0x286017802709d2 0x24e206ec03b1569) (w 0x7c40228999161a 0x40c4af40458076 0x3f414481f90192 0xd8c050832b066e))) (q (q (w 0x13a40b5803b008a 0xccc06e802f004e 0x15c09440c98076 0x46601d833280af) (w 0x4641858c9d00ad 0xec49181370192 0x2fcc18a4057808a 0x257401a81828193)) (q (w 0x9bc358895312be 0x3f416b81f901d2 0xcdc14480c90656 0x9c2748057154a) (w 0x248c0508137005e 0xec022836301ba 0x2f1c2998d0680af 0xc1c18880a70512)))) (q (q (q (w 0x32741328333066e 0x15c2c1840103a6 0xd8c49180a1026e 0x39ba02bc03b008a) (w 0x248c01780570792 0x30da022c0450076 0x2d646ba40578076 0x39bc540849d01ee)) (q (w 0x11401d8bf300ae 0x11401d80ea80af 0x29f2053c26500ae 0x130c45e85e10b3e) (w 0x19f435783f50526 0xe44ae86350e0e 0x1a5434b88ff0422 0x2b61ea80ad06e2))) (q (q (w 0x3bc05681a30071 0xe3c0e340ad8876 0x1b5c113886d0193 0x4c4082840d1a16) (w 0x21c4409801d0526 0x147200ec8650e8a 0x2e5c1b9816d06fa 0xb9447f866d0aaa)) (q (w 0x3dc110821f1522 0x740568337160e 0xbc274803b07aa 0x99409b8057008a) (w 0x13a44af80a7000e 0x149409740a7805e 0x127402b80450692 0x6c056c8ff0076))))) (q (q (q (q (w 0x32c053cd75014e 0xf240ac81088197 0x19b409b800707aa 0xec0538a81005e) (w 0xcdc21e80fc814f 0x125a050c0a10076 0xd6431640dd822e 0x252c1f088010142)) (q (w 0x24cc3988727071e 0x149404b859f0cb6 0xc2425b824101ba 0xdc44ae815b006a) (w 0x13a4003895f11fe 0x4dc3288045005e 0x29c02b80cb0036 0x160c4a240979aea))) (q (q (w 0xe5a050c0970076 0xec09b8a8108a2 0x22f2037c02f00de 0x7401c86350652) (w 0xdc4108815b00de 0x4dc050894512be 0xbc2748057008a 0x2866ba8007012e)) (q (w 0x43c36b82270191 0xd401c8293033e 0x25740ad8d6500de 0x23fc4a2895f0422) (w 0x13a402b8045026e 0x35d40038097005e 0x2b46ba402f8142 0x2512017c02f0036)))) (q (q (q (w 0xbc04b803b150e 0x7b40098027804e 0xbe1df80268027 0x4a01ac0df004d) (w 0x160c01a8013805e 0x9fc2eb4039866e 0x943378073048a 0xa7c3748aef0006)) (q (w 0x26fc068861904d6 0x1c1ea82e105ca 0xbc0e0863d1666 0xcc41918c2b006a) (w 0x264172403b804e 0x39c4b28b7d0e82 0xd401783fd03fa 0x116013899d1386))) (q (q (w 0xe8c2c28d811595 0x26fc30c866f0bae 0xbc013800707aa 0x139407a866e80af) (w 0x3a46dd82e311d6 0xf7c0c0817f0086 0x1d4403c819b004e 0x7043dd8007039e)) (q (w 0xcc40db8bf080df 0xc8c4ce8075137e 0x9c02181f103d6 0x2594086805680e7) (w 0xe417289bf006a 0x15e013804300e6 0xaf45cb85d30199 0xf540f68b8d199e)))))) (q (q (q (q (q (w 0x9c17282e1000e 0x1942088c64812f 0x2343d6882f032a 0x2ccc03880850866) (w 0xe1c003864f0c7a 0x310c583801b08ea 0x3f43f885471586 0xd416c864b08ce)) (q (w 0x9c199833704ae 0x1941d4859680e3 0x21bc43284e90276 0xb342d0807f19fa) (w 0x1dac43b882f1026 0x177405884330b3e 0x262c39489530e22 0x1ab435886ab125e))) (q (q (w 0x1524327807104de 0x1fc42a38ac31b26 0xb4417180e90036 0x119c2ac82d91886) (w 0xd41e480fd03f2 0xcdc144833304ae 0x2b0c18c802700da 0xb6423387f10a8e)) (q (w 0xcdc12b803501fa 0x302032c0270666 0x172038c4e9161e 0x21fc03887b70346) (w 0x281c09688af15a6 0x1d3441d8775067a 0x18f4599863b116e 0x1c01384790c9e)))) (q (q (q (w 0x2b4c00e87ac80ff 0x281c096886f00e2 0x21dc3a2882f067a 0x2a0431e8b3300fe) (w 0x11e424e801b1272 0x7b406880e501b2 0x4540d7864f08ea 0xb8411086490c06)) (q (w 0xcdc10c82e502ba 0x9c03680650976 0x180c08a8c25000e 0x57411082e10c92) (w 0x1b419b80650432 0x2bc3db401d804e 0x157431d8795116e 0x88432480d902de))) (q (q (w 0xb9419882b301a2 0x7ac03e832b05c2 0x73c0e0819b03da 0x142428780270392) (w 0x35c3db4065803a 0x18ec038c795116e 0x117c161816f0aba 0x192415980d905aa)) (q (w 0x2e9c0328573155e 0x66c00383d504ca 0x11e40e481cf0382 0x74284850f004e) (w 0x21dc06b87ac80cb 0x1f6038863b0f1a 0x1a5439489c30125 0x21dc3d68309059a))))) (q (q (q (q (w 0x21fa03fc78d0ed6 0x20c030838f0946 0x1d344d887750f6e 0x1fa030c63b116e) (w 0x33c03087f10c26 0xa421280770e06 0x1f415982e305c2 0x66c32780650036)) (q (w 0x1c0e481cf0382 0x74284850f004e 0x1eb403c855c80c3 0x18ec3ba40658e8a) (w 0x5bc032849501de 0xe2c3f882c30c0a 0x3a417182e50566 0x193c287850900c2))) (q (q (w 0x73c0e0819b004e 0x186003801d0392 0xf4c2b980ed046d 0x1c1ea8417070a) (w 0x1c2032c0270c9a 0xdfa038c77501de 0xc1c31d88b70f06 0x7040cd80270c9e)) (q (w 0x152c038407d8392 0x1fe1ea8ba701e2 0x1fc62781130f6d 0xacc601859b071e) (w 0xa6400d85d7003e 0x1f4198825104b6 0x8dc2b980350cde 0x66c32784f301da)))) (q (q (q (w 0x184c00383d50382 0x9c32685590c96 0x7240328515095a 0x7e030801d039e) (w 0x18ec45b805d10fd 0x66c700801f09ca 0x200fc01d0382 0x8b406986a7056a)) (q (w 0xbcc17881d5008e 0x14c42d08331060e 0x176c1448297052a 0xd9c497867d1756) (w 0xcec38b86950d2e 0x1e41fa8aff0dae 0x33c2000c0070226 0x443b40478392))) (q (q (w 0x19342ac819b008e 0x7c4368745004e 0x1eb400e81cf00c2 0x600e81c1003e) (w 0xf2c409858f0ad9 0x1cfc40e87a700f2 0x9c32780070002 0x740e781c10336)) (q (w 0x2a346cd4001835e 0xb8c43880ff0866 0x106417982b31ca2 0x834105892f0036) (w 0x2ec418480af0d2a 0x20841ef88c50f76 0x9c32780070f32 0x740e481c10336)))))))) (q (q (q (q (q (q (q (w 0x7045c3401f8002 0xcf428480da808f 0x11c24f87b914ee 0x1f043d4830902c2) (w 0x7240e080270f02 0x1c00f8001003a 0x1a5c241801a808f 0x2bc71181f90416)) (q (w 0x77a02ec00700f2 0x19f400d8a010512 0x7dc3cb8697067a 0x7240cd805d0f1a) (w 0x6a02ec00707ea 0xca407088890256 0x21dc45f816101de 0x174426879f0efe))) (q (q (w 0x7040cd80270c9e 0x17600381c9039e 0x10cc6c980af10ed 0x8040ef82990a7a) (w 0x1c1ea820b19d2 0x353a030c0270c7a 0x15640fc804f06ba 0x6c14983a50206)) (q (w 0x11c03c805d00c2 0x66c013864f07aa 0x740e481cf0382 0x1c00f83f50002) (w 0x1a5c65b881e808f 0x193428481071572 0x193c00d83a50ab2 0xfd40e481cf0336)))) (q (q (q (w 0x7c4078161104e 0x1e9c03c8001004e 0x7e003801d0382 0xa6429e84331025) (w 0x7c674843103be 0x9c31e8047101e 0x59c219401f8002 0x2ae42728745084a)) (q (w 0x2d4159822705c6 0x24bc357841905e6 0x2e9c71186950d2e 0x2bc0fc820b0036) (w 0x1d5c627811f0612 0x400f87370e7e 0x193c279800707aa 0x73c0e0819b004e))) (q (q (w 0x10ca000c01d0392 0x1d143ff8035046a 0x2ae42e586e91962 0x9c0008043040a) (w 0x33fa00fc01d039e 0x542a48035134a 0x13940a5866f0d36 0xf543a78dc10e8e)) (q (w 0x82c1068205000e 0x7c3ab80270086 0x1cdc627873d174e 0x66c279800707aa) (w 0x740e481cf0382 0x9c00080430416 0x33644b38034802b 0x1924326844b0d3a))))) (q (q (q (q (w 0x9c021820b040a 0x1c445d5806e803f 0x9bc35886ab12a6 0x156400a81f90392) (w 0x82c00d8ba7003e 0x73c01380010086 0x1c1ea801d0382 0xcc41858034802b)) (q (w 0xa2400a401f84b2 0x40218205003e 0x640514015804e 0x11e00a8001004e) (w 0x142403b800d0cdd 0xdec10e864d05c6 0xc2c00f8cc90022 0x54023832d061a))) (q (q (w 0x2ccc00e80010086 0xea000c0270c7a 0x419b8c050156 0x267427b4015804e) (w 0x5d40098ccf006a 0x4cc335401d804e 0x267412d89fb150a 0x70431380351c3a)) (q (w 0x1b418887f10432 0x2ccc00a801d0086 0x9c00080bf0c7a 0x143c25c866e802b) (w 0x73c0db866b0a0a 0x1b418882190416 0x5400080270086 0x1eb45f884328077)))) (q (q (q (w 0x3e45d38103036e 0x66c0e081cf065a 0x9c05f864f07aa 0x6c00080130512) (w 0x2c1a023c0070076 0x7e41068047009a 0xec0098015004e 0x31c15840478002)) (q (w 0x18f402382e100e6 0x401d8013004e 0x25c3748ab8808f 0x82c01c80350c4e) (w 0xec0098047133a 0xe600a8001004e 0x3014191802f0069 0x5401c83311856))) (q (q (w 0x23345b340018002 0xc405440158e92 0x4002801b00ae 0xcc41918035005e) (w 0x1140138c051856 0xcdc6158c05000a 0xd2017c001004e 0x82c01589c3012e)) (q (w 0x740098001133a 0x2e3c5684039805e 0x352426386970cfa 0x78c2b2819b037a) (w 0x189c5c08583063e 0x74013863d1666 0x20d44498007005e 0xe400d8031102e)))))) (q (q (q (q (q (w 0x8c642403b8002 0x1401a8ab90646 0xe400d80310076 0x40138013003a) (w 0x23c42174013805e 0x9ec0438e1d0622 0x2ccc00080090cde 0x9c02182190c7a)) (q (w 0x1fea00ec013005e 0x1cf440287a500c6 0x16ac0a6801d0ffa 0x2ae42568075000e) (w 0x27ec01a825b1602 0x19bc13d80871c3a 0x18f459980010012 0x9c01780430432))) (q (q (w 0x354106817b0026 0x19bc13d80871c3a 0x18f459980010012 0xbc01380430432) (w 0x13f200ec0130622 0x175c5c2810b0936 0x23c412d8b01003a 0x21c70e803513f6)) (q (w 0x2410c866f04f6 0xbc00980430622 0x18f4599800707aa 0x23d2009c001004e) (w 0x400ec01b0062 0x1d240e2808e8047 0x1455c8891067a 0x2140d387910236)))) (q (q (q (w 0xacc40b80e90f62 0xb8402182e51716 0x20d44498027000e 0x400d80311132) (w 0x3212017c0230026 0x400d80310586 0x1e4418e80c48073 0x2ccc0cd819d0666)) (q (w 0x10201dc0270c7a 0x22440eb8ab90592 0x205c3c882290832 0xcdc00f892f038a) (w 0xa3414886950bee 0x6046428d7f0512 0x21401b803b12da 0x3cc07d876f0f62))) (q (q (w 0x2ec01c82e301d2 0x7e4102820d0fae 0x222c44c8023005e 0x1c00d80311126) (w 0x270a011c0130002 0xbe01180010056 0xb541f281a90c91 0x2f6c009845f07fa)) (q (w 0xb8401180010056 0xcc201bc0270086 0xbc5de80399786 0x10c31e8b33004a) (w 0xac5ed803701da 0xbe01380230002 0xe601380430071 0x1b3201dc29917ed))))) (q (q (q (q (w 0x6245b2809f038a 0xec19b80390336 0x1b2c37b83f10b42 0xdbc3eb89350f8e) (w 0xdc076802f1386 0xb8402182e501a2 0x4c013800707aa 0x8c000802b17b6)) (q (w 0x1b341f88376805f 0x24d436586f70f8e 0x24e40cd8ab70fae 0x3b401a84051946) (w 0x7f40098027000e 0x2f6c073802f0412 0xde01180010056 0xdc1bd809d0fe1))) (q (q (w 0x8c000802b17b6 0x270c0138013005e 0x8e00080230056 0x9b400d89c310dd) (w 0x1c43388130062 0x270c457402f8002 0x2074018826d0036 0x1c017863b111e)) (q (w 0x401380ed000a 0x258400e402f835e 0xbc0f381b5026a 0x3b4002802303ca) (w 0xbe7008001004e 0x270c04083770769 0x6c61281af03ce 0xf5400980310f86)))) (q (q (q (w 0x23d401784ed000e 0x3646c040378002 0x14c222802d0956 0x6c419b89610326) (w 0x51c01b81b5073e 0x4013802f09da 0xb6011800b0006 0x32fa017c00111e9)) (q (w 0xd419b81fd0386 0x101470080ed042a 0x9c45b83770f2a 0x6c011800b0006) (w 0xdea01bc0130062 0xb8c17282d512aa 0x101423180ff0c96 0x16843c680510092))) (q (q (w 0xdc31d887706ee 0x8c0058003004e 0x6c1ea87c3005a 0x1e4009802f0062) (w 0x6c4e18081000e 0x17a40d7802f0062 0x207a01bc02d19ee 0x205425780630286)) (q (w 0x1e9c0038013104e 0x1c442ac806a8073 0x2edc23189850c9a 0xee0138007175a) (w 0x12f425389290f0d 0x1bc2022c487095a 0x11427f836b0f92 0x207c2d0803b071e))))))) (q (q (q (q (q (q (w 0x1e9c03c80391386 0xdc41088270e7e 0xbc01887c30036 0x4c013800707aa) (w 0xbe01680230006 0x8407684250761 0xb401780410056 0x2c0018001004e)) (q (w 0x85c06140218046 0x1a740188ba706f6 0x400383d50036 0x10c3f881f90026) (w 0xd2016c0270042 0xb465181fd1952 0xb601380210086 0x7f417e832d003d))) (q (q (w 0x4c4ba82390122 0x24013806d0086 0xbe01181450002 0xdec3378a330bad) (w 0xb40a2802f0d3a 0x8402180090fe2 0x4013800707aa 0x21e2010c0230026)) (q (w 0x4740a686950bca 0x175c0748a331b46 0xdec008866f11d6 0xc1c44c8c4f0f22) (w 0x28c01881ed03d6 0x1c1ea801b1356 0xc009863d1666 0x2402180a50046)))) (q (q (q (w 0x1b40de81c50002 0x7a016c021004e 0x10c01681fd0542 0x1202016c021004e) (w 0x193401e80b70706 0x186c13e8067034a 0xb6422f846f006a 0x18f459987f103fa)) (q (w 0xb400180130002 0x72c19880230112 0x8401382a1066e 0x9fc117832a805f) (w 0xcdc0e2802f132a 0x4c15080890662 0xbe01680210046 0x71462780d70f21))) (q (q (w 0x23c04582b301d2 0x29401382e105ca 0x7ac0fd4037902e 0xdc4d58a8503da) (w 0xbc00d80311132 0x4c0008021005a 0x11ba010c0230006 0x9ec13c821905b2)) (q (w 0x18f459987f1150a 0x2f0400e402d8006 0xcdc01682e101fa 0x2ccc010819b0666) (w 0x3c00080270c7a 0xda00ec0230016 0x9c021808f0336 0x160028ab88043))))) (q (q (q (q (w 0xf541448e77085a 0x9c021801d000e 0xc444c80211126 0xb600080130036) (w 0x10b419889950009 0x2264010802d119a 0xf5400d80311126 0x740098001000e)) (q (w 0x2f6a016c0270086 0x74000802d0056 0x1a7446d84028057 0xf6c324864d06c2) (w 0x1ac454586db0ab2 0x31ac216801500f6 0x9c1ea88cd0e92 0x2264449800703f2))) (q (q (w 0xac105801b0062 0x560008013003a 0x740008005004d 0x66c0de8266800b) (w 0xb64637833301d2 0x9c0038649000a 0x82c00d803103f2 0x16000801d0056)) (q (w 0x1ec4042867f1c45 0x3212016c19b037a 0x82c00d80311586 0x9c000802b003a) (w 0x142a3802d1272 0x1e4440b81f9000e 0xc10280150aea 0x18f459980230016)))) (q (q (q (w 0x82c00d8031004e 0x4009801d0056 0xacc21282e2800b 0x388c34a892f0832) (w 0x1ec40cd81cb010a 0x141448095066e 0x205c44c8893000e 0x81400a85750f22)) (q (w 0x2ccc011800b0006 0x6c01880270c7a 0x4c00e802b0416 0x17f415b40058002) (w 0x26c32b8123097e 0x1ca44e08d610d6e 0xb6184892f0e0e 0x9c404a80850f61))) (q (q (w 0x8a401686ad04d2 0x1e44002803f1122 0x2ccc40b80150aea 0x2c00180270c7a) (w 0x1c10281f90046 0x6c01888991126 0x400e802b0416 0x3d417140058026)) (q (w 0x1c4b680e90cde 0x24036819b03f2 0x4009820b0036 0x7c21380550512) (w 0x9c00e802b040a 0x8ea00ac0050046 0x1d24635811100f6 0x1c1ea81bd01c6)))))) (q (q (q (q (q (w 0xfc03688930006 0x2455c88911132 0x4c105801b0062 0x109c02a82890002) (w 0x740158205003e 0xe0028023004e 0xc400180150f61 0x74015820b0036)) (q (w 0x11142fa40018002 0xd4c61f8b57138e 0xe0138001002e 0x1202002c019004d) (w 0x43432480030896 0xb8c00280b30dce 0x1b46648ab10022 0x18f459980431686))) (q (q (w 0x40258027002e 0x4660481268013 0x1202009cab10001 0x43408081eb0006) (w 0x192432684670896 0x2ccc17180290dce 0xcdc19880010c7a 0x2145ba4003804e)) (q (w 0x22440de87b1102e 0x1c00182b30066 0xcc4183833704ca 0x4c00481f90062) (w 0x2ac2001c0010096 0x3172009c0010096 0x17145b58059172e 0xf541718445049e)))) (q (q (q (w 0xab401a8027000e 0xda200ac0010552 0x5429e82d518ce 0xd4132863d0026) (w 0xc00082a9055a 0x14f2001c031004e 0x9c31e82a9055a 0xd941ee40138002)) (q (w 0x94c12e888f00b6 0x624195886700d2 0x1ec45c581b5030a 0x24844a983c51b46) (w 0x66c6b086bd0d7e 0x4c1988337060e 0x3a417082b3057a 0x2440b883505ca))) (q (q (w 0x2264010874900f6 0xc0138001002e 0xda200cc0070062 0x2400c89bf058a) (w 0xc400180270002 0x40258031086e 0xe000804b05fe 0x17c42898a9d081d)) (q (w 0x2f4163803504be 0x1724001863d1666 0xa8c19b800512f2 0x2c61880270002) (w 0x704092809f001e 0x1724151805f066e 0x193c000800707aa 0x1601380250006))))) (q (q (q (q (w 0xd2004c1cf1569 0x248c19b8257065e 0x3e00080270666 0x93c00a83410171) (w 0x9c31e8b33088a 0x5600082a30006 0x5400982d51cf1 0x9c15482ad006a)) (q (w 0x140d940138002 0x4c19882530002 0xdfc0838cf2802b 0x204c67882f08033) (w 0x18ec038881c803b 0x1a544978cf7003a 0x6c1ea8ba70032 0x5c003832b002a))) (q (q (w 0x7240cd80090c9e 0x4001800f0382 0xcc416882b3060e 0x2003c0270026) (w 0x1c004c027080e 0xb44004832b1812 0x3c0e48001002e 0x9c00983310006)) (q (w 0xd042e28010800f 0xcac00685f28013 0x119c67f851300ee 0x72400080170c9a) (w 0x4c1988003001e 0x1c17182e10052 0x2ac4122400d804e 0xa0c374829f0016)))) (q (q (w 0xd42e4800505b2 0x342b586e7003e 0xc00781c10002 0xb8401480130662) (w 0xe013800705c6 0xc0f58015155d 0x4c19880070012 0x138001002e)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h55 h59 h61 h91 h92 h96 h107 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u95 := (R u127 (R u96 (R u91 Z1586 91) 96) 127)
  have good : Claims4 f s1314897 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4027,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z950,Z2041,Z2946⟩,⟨⟨Z317,Z4128,Z317,Z317⟩,(R Z1177 u95 95),(R Z2271 u107 107),Z3339⟩,⟨Z565,(R (R Z1496 u95 95) u125 125),(R (R Z2460 u47 47) u64 64),Z3774⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1828 98),(R (R Z2724 u55 55) u61 61),Z3940⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4061,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1009 82),Z2065,Z2998⟩,⟨⟨Z350,Z4144,Z350,Z350⟩,(R u96 Z1216 96),(R Z2323 u125 125),Z3495⟩,⟨Z622,(R u96 Z1540 96),Z2499,Z3854⟩,⟨Z781,Z1888,Z2755,Z3961⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4095,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1071,(R u98 Z2145 98),(R u59 Z3074 59)⟩,⟨⟨(R u1 Z420 1),Z4162,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u91 Z1274 91),Z2356,Z3596⟩,⟨Z654,(R u98 (R u65 Z1689 65) 98),(R u59 Z2603 59),Z3905⟩,⟨(R u96 Z813 96),(R u98 Z1936 98),Z2805,Z3980⟩⟩,⟨⟨⟨Z261,Z4112,Z261,Z261⟩,(R u82 Z1121 82),(R Z2192 u47 47),Z3222⟩,⟨Z471,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2380,Z3716⟩,⟨Z695,Z1746,Z2679,Z3922⟩,⟨(R u82 (R u65 Z866 65) 82),Z2006,(R (R Z2883 u55 55) u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4031,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u91 Z960 91),Z2051,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z329,Z4132,Z329,Z329⟩,Z1182,Z2294,Z3397⟩,⟨Z595,Z1510,Z2468,Z3806⟩,⟨Z755,(R u98 Z1840 98),Z2730,Z3948⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4079,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1038,Z2096,Z3013⟩,⟨⟨Z361,Z4149,Z361,Z361⟩,(R u96 Z1223 96),(R Z2327 u125 125),Z3524⟩,⟨Z630,Z1546,Z2538,Z3874⟩,⟨Z788,Z1898,Z2782,Z3968⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4099,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1082 18),(R u98 Z2154 98),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4166,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1288,Z2363,Z3633⟩,⟨Z660,(R u34 Z1720 34),Z2627,Z3909⟩,⟨(R u96 Z819 96),(R u98 Z1943 98),(R u127 Z2841 127),Z3992⟩⟩,⟨⟨⟨Z281,(R Z4116 u107 107),Z281,Z281⟩,(R (R Z1151 u31 31) u55 55),Z2229,(R (R Z3226 u125 125) u128 128)⟩,⟨Z512,Z1447,(R u127 Z2418 127),Z3739⟩,⟨Z710,Z1769,Z2690,Z3928⟩,⟨(R u82 Z903 82),Z2010,Z2898,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4053,(R u65 Z31 65),(R u65 Z31 65)⟩,Z970,Z2055,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z340,Z4136,Z340,Z340⟩,Z1189,(R (R Z2302 u47 47) u61 61),Z3458⟩,⟨Z609,(R u96 Z1530 96),Z2476,Z3826⟩,⟨(R Z771 u95 95),Z1855,Z2745,Z3952⟩⟩,⟨⟨⟨Z173,Z4083,Z173,Z173⟩,Z1053,(R Z2112 u107 107),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z387,Z4154,Z387,Z387⟩,Z1231,Z2333,Z3542⟩,⟨Z634,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R u34 (R u18 Z2560 18) 34),Z3879⟩,⟨Z804,Z1905,Z2789,Z3972⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4104,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1103 82),(R u98 Z2161 98),Z3177⟩,⟨(R u65 Z446 65),(R u82 Z1319 82),Z2369,Z3644⟩,⟨Z666,(R u98 Z1732 98),(R Z2642 u123 123),Z3914⟩,⟨Z825,(R u98 Z1950 98),(R u127 Z2849 127),(R Z3996 u107 107)⟩⟩,⟨⟨⟨Z300,(R Z4120 u107 107),Z300,Z300⟩,(R (R Z1155 u31 31) u55 55),Z2241,Z3317⟩,⟨Z539,(R (R Z1470 u31 31) u61 61),(R Z2430 u107 107),Z3759⟩,⟨Z721,Z1791,Z2694,Z3932⟩,⟨(R u82 Z910 82),Z2019,(R Z2909 u128 128),Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4057,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z997 82),Z2061,Z2992⟩,⟨⟨Z345,Z4140,Z345,Z345⟩,(R u96 Z1210 96),Z2309,Z3465⟩,⟨(R Z616 u92 92),Z1535,(R Z2485 u128 128),Z3831⟩,⟨(R Z776 u95 95),Z1880,(R Z2750 u125 125),Z3957⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4091,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1063,(R u34 Z2125 34),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z403,Z4158,Z403,Z403⟩,(R u91 Z1262 91),Z2341,Z3589⟩,⟨Z650,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2586 82) 98),Z3897⟩,⟨Z808,(R u34 Z1917 34),Z2799,Z3976⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4108,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1114 82),(R u59 Z2180 59),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u65 Z452 65),(R u82 Z1332 82),Z2376,Z3684⟩,⟨Z671,(R u98 Z1739 98),Z2647,Z3918⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1982 u47 47) u55 55),Z2859,Z4004⟩⟩,⟨⟨⟨Z309,Z4124,Z309,Z309⟩,Z1161,Z2266,Z3328⟩,⟨(R u91 Z546 91),Z1479,(R (R Z2456 u47 47) u64 64),Z3764⟩,⟨Z726,(R u34 Z1801 34),Z2700,Z3936⟩,⟨Z917,Z2028,(R u59 Z2914 59),(R Z4023 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4028,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u91 Z951 91),Z2043,Z2947⟩,⟨⟨Z318,Z4129,Z318,Z318⟩,(R Z1179 u95 95),(R Z2272 u107 107),Z3341⟩,⟨Z569,(R (R Z1497 u95 95) u125 125),(R Z2461 u64 64),Z3800⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1836 98),(R (R Z2726 u55 55) u61 61),Z3942⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4062,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1012 82),Z2076,Z3001⟩,⟨⟨Z351,Z4145,Z351,Z351⟩,(R u96 Z1217 96),Z2324,Z3496⟩,⟨Z624,(R u96 Z1541 96),Z2512,Z3866⟩,⟨Z782,Z1892,Z2762,Z3962⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4096,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1072,(R u98 Z2148 98),(R u59 Z3079 59)⟩,⟨⟨(R u1 Z423 1),Z4163,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u91 Z1277 91),Z2357,Z3613⟩,⟨Z656,(R u98 (R u65 Z1692 65) 98),(R u59 Z2614 59),Z3906⟩,⟨(R u96 Z815 96),(R u98 Z1937 98),(R u127 Z2834 127),Z3981⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4113,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1126,Z2223,Z3223⟩,⟨Z491,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),Z2381,Z3733⟩,⟨Z700,Z1751,Z2680,Z3924⟩,⟨(R u18 (R Z900 u2 2) 18),Z2007,(R (R Z2884 u55 55) u64 64),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4032,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u91 Z961 91),Z2052,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z330,Z4133,Z330,Z330⟩,Z1185,(R (R Z2297 u47 47) u61 61),Z3399⟩,⟨Z596,(R u96 Z1527 96),Z2470,Z3808⟩,⟨Z757,(R u98 Z1841 98),Z2732,Z3949⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4080,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1044,Z2100,Z3015⟩,⟨⟨Z377,Z4150,Z377,Z377⟩,(R u96 Z1225 96),(R Z2328 u125 125),Z3536⟩,⟨Z631,Z1551,Z2539,Z3875⟩,⟨Z790,Z1900,Z2783,Z3969⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4100,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1083 18),(R u98 Z2157 98),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4167,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u18 Z1293 18),Z2365,Z3635⟩,⟨Z663,(R u34 (R Z1729 u2 2) 34),Z2630,Z3911⟩,⟨(R u96 Z820 96),(R u98 Z1944 98),(R u127 Z2843 127),Z3993⟩⟩,⟨⟨⟨Z293,(R Z4117 u107 107),Z293,Z293⟩,(R Z1152 u55 55),Z2230,(R (R Z3227 u125 125) u128 128)⟩,⟨Z513,Z1452,(R u127 Z2422 127),Z3741⟩,⟨Z713,Z1778,Z2691,(R Z3929 u107 107)⟩,⟨(R u82 Z906 82),Z2011,Z2904,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4054 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z971 18),Z2056,Z2965⟩,⟨⟨Z341,Z4137,Z341,Z341⟩,Z1192,Z2303,Z3460⟩,⟨(R Z612 u92 92),Z1532,Z2479,Z3827⟩,⟨(R Z773 u95 95),Z1866,(R Z2747 u125 125),Z3954⟩⟩,⟨⟨⟨Z175,Z4084,Z175,Z175⟩,Z1057,(R Z2114 u107 107),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z399,Z4155,Z399,Z399⟩,Z1235,Z2336,Z3543⟩,⟨Z645,(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨Z805,(R u34 Z1906 34),Z2793,Z3973⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4105,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1107 82),(R u98 Z2163 98),Z3197⟩,⟨(R u65 Z447 65),(R u82 Z1322 82),Z2370,Z3665⟩,⟨Z667,(R u98 Z1735 98),(R Z2644 u123 123),Z3915⟩,⟨(R u18 (R u1 Z833 1) 18),Z1955,(R u127 Z2850 127),Z3997⟩⟩,⟨⟨⟨Z303,(R Z4121 u107 107),Z303,Z303⟩,Z1156,Z2242,Z3321⟩,⟨(R u91 Z541 91),(R (R Z1471 u31 31) u61 61),Z2435,Z3761⟩,⟨Z722,(R Z1794 u107 107),Z2696,Z3933⟩,⟨(R u82 Z912 82),Z2020,(R Z2910 u128 128),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4058,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z999 82),Z2062,Z2994⟩,⟨⟨Z346,Z4141,Z346,Z346⟩,Z1212,Z2311,Z3467⟩,⟨(R Z617 u92 92),Z1536,(R Z2486 u128 128),Z3832⟩,⟨Z777,Z1881,(R Z2751 u125 125),Z3958⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4092,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1065,(R u34 Z2126 34),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z406,Z4159,Z406,Z406⟩,(R u91 Z1264 91),Z2343,Z3591⟩,⟨Z651,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2587 82) 98),Z3899⟩,⟨(R u96 Z809 96),(R u34 Z1918 34),Z2801,Z3977⟩⟩,⟨⟨⟨Z244,Z4109,Z244,Z244⟩,(R u82 Z1115 82),(R u59 Z2184 59),(R (R Z3201 u61 61) u64 64)⟩,⟨Z455,(R Z1337 u92 92),Z2377,Z3686⟩,⟨Z679,(R u98 Z1740 98),Z2652,Z3919⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1983 u47 47) u55 55),(R (R Z2880 u55 55) u64 64),Z4005⟩⟩,⟨⟨⟨Z310,Z4125,Z310,Z310⟩,Z1162,Z2268,Z3331⟩,⟨(R u91 Z550 91),Z1490,(R Z2457 u47 47),Z3765⟩,⟨(R Z746 u47 47),(R u34 Z1810 34),Z2710,Z3937⟩,⟨(R Z941 u27 27),Z2031,(R u59 Z2916 59),Z4024⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4029,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z952 91),Z2045,Z2948⟩,⟨⟨Z320,Z4130,Z320,Z320⟩,(R Z1180 u95 95),(R Z2274 u107 107),Z3375⟩,⟨Z574,(R (R Z1499 u95 95) u125 125),Z2465,Z3801⟩,⟨Z751,(R u98 Z1837 98),Z2727,Z3943⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4063,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1021 u92 92),Z2077,Z3003⟩,⟨⟨Z353,Z4146,Z353,Z353⟩,Z1218,(R Z2325 u125 125),Z3505⟩,⟨Z625,(R u96 Z1542 96),Z2525,Z3868⟩,⟨Z784,Z1893,Z2779,Z3963⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4097,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1074,(R u98 Z2151 98),Z3111⟩,⟨⟨(R u1 Z424 1),Z4164,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1280,Z2358,Z3620⟩,⟨Z658,(R u98 (R u65 Z1694 65) 98),Z2621,(R Z3907 u107 107)⟩,⟨(R u96 Z817 96),(R u98 Z1938 98),(R u127 Z2837 127),Z3982⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4114 u107 107),(R Z272 u2 2),(R Z272 u2 2)⟩,Z1129,Z2224,(R (R Z3224 u125 125) u128 128)⟩,⟨(R Z509 u66 66),(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R u127 Z2411 127),Z3735⟩,⟨Z701,Z1763,Z2681,Z3926⟩,⟨(R u82 Z901 82),Z2008,Z2888,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4033,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u91 Z963 91),Z2053,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z331,Z4134,Z331,Z331⟩,Z1186,(R (R Z2299 u47 47) u61 61),Z3452⟩,⟨Z598,(R u96 Z1528 96),Z2472,Z3809⟩,⟨Z759,Z1850,Z2738,(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4081 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1046,Z2109,Z3016⟩,⟨⟨Z378,Z4152,Z378,Z378⟩,(R u96 Z1226 96),Z2329,Z3538⟩,⟨Z632,(R u96 Z1646 96),(R u34 (R u18 Z2551 18) 34),Z3877⟩,⟨Z792,Z1901,Z2787,(R Z3970 u107 107)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4102,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1087 18),(R u98 Z2158 98),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨(R u65 Z440 65),(R u18 Z1297 18),Z2367,Z3639⟩,⟨Z664,(R u98 Z1730 98),Z2633,Z3912⟩,⟨(R u96 Z822 96),(R u98 Z1948 98),(R u127 Z2846 127),Z3994⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4118 u107 107),(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1153 u31 31) u55 55),Z2233,(R u127 Z3260 127)⟩,⟨Z517,(R Z1468 u31 31),(R u127 Z2424 127),Z3756⟩,⟨Z716,Z1779,Z2692,Z3930⟩,⟨(R u82 Z907 82),Z2017,(R Z2906 u128 128),Z4014⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4055,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z973 18),Z2059,Z2966⟩,⟨⟨Z342,Z4138,Z342,Z342⟩,Z1198,Z2304,Z3462⟩,⟨(R Z614 u92 92),Z1533,(R Z2482 u128 128),Z3829⟩,⟨(R Z774 u95 95),Z1868,(R Z2748 u125 125),Z3955⟩⟩,⟨⟨⟨Z177,Z4086,Z177,Z177⟩,Z1058,Z2115,(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z401,Z4156,Z401,Z401⟩,Z1241,Z2338,Z3553⟩,⟨Z646,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R u98 (R u82 Z2577 82) 98),Z3895⟩,⟨(R u96 Z806 96),(R u34 Z1910 34),Z2794,Z3974⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4106,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1109 82),(R u59 Z2173 59),(R (R Z3198 u61 61) u64 64)⟩,⟨(R u65 Z449 65),(R u82 Z1323 82),Z2374,Z3680⟩,⟨Z668,(R u98 Z1736 98),(R Z2645 u123 123),Z3916⟩,⟨(R u18 (R u1 Z836 1) 18),Z1958,(R u127 Z2852 127),Z3998⟩⟩,⟨⟨⟨Z307,(R Z4122 u107 107),Z307,Z307⟩,Z1158,Z2261,Z3325⟩,⟨Z543,(R (R Z1473 u31 31) u61 61),Z2446,Z3762⟩,⟨Z723,(R Z1798 u107 107),Z2697,Z3934⟩,⟨(R u82 Z914 82),Z2021,(R Z2911 u128 128),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4059,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1000 82),Z2063,Z2995⟩,⟨⟨Z347,Z4142,Z347,Z347⟩,(R u96 Z1213 96),Z2313,Z3488⟩,⟨Z618,(R u96 Z1538 96),(R Z2487 u128 128),Z3848⟩,⟨Z778,Z1886,(R Z2752 u125 125),Z3959⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4093,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1069,(R u34 Z2128 34),Z3071⟩,⟨⟨(R u1 Z408 1),Z4160,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u91 Z1265 91),Z2345,Z3594⟩,⟨Z652,(R u34 (R u1 Z1668 1) 34),Z2594,Z3900⟩,⟨(R u96 Z811 96),(R u34 Z1924 34),Z2802,Z3978⟩⟩,⟨⟨⟨Z247,Z4110,Z247,Z247⟩,(R u82 Z1119 82),(R u59 Z2186 59),Z3220⟩,⟨Z459,(R u91 Z1381 91),Z2378,Z3688⟩,⟨Z692,(R u98 Z1742 98),Z2671,Z3920⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1984 u47 47) u55 55),(R (R Z2881 u55 55) u64 64),Z4006⟩⟩,⟨⟨⟨Z314,Z4126,Z314,Z314⟩,Z1168,Z2269,Z3335⟩,⟨(R u91 Z555 91),(R Z1494 u95 95),(R (R Z2458 u47 47) u64 64),Z3767⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1826 98),(R (R Z2721 u55 55) u61 61),Z3938⟩,⟨(R u91 Z948 91),Z2039,Z2921,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4030,(R u65 Z26 65),(R u65 Z26 65)⟩,Z953,Z2047,Z2958⟩,⟨⟨Z328,Z4131,Z328,Z328⟩,(R Z1181 u95 95),Z2276,Z3378⟩,⟨Z592,Z1500,Z2466,Z3803⟩,⟨Z754,(R u98 Z1839 98),Z2729,Z3945⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4064,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1023,Z2088,Z3004⟩,⟨⟨Z356,Z4148,Z356,Z356⟩,(R u96 Z1222 96),(R Z2326 u125 125),Z3521⟩,⟨Z628,Z1545,Z2537,Z3873⟩,⟨Z786,Z1894,Z2781,Z3965⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4098,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1076,(R u98 Z2152 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4165,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1286,Z2361,Z3632⟩,⟨Z659,(R u98 (R u65 Z1695 65) 98),Z2624,Z3908⟩,⟨Z818,(R u98 Z1942 98),(R u127 Z2840 127),Z3986⟩⟩,⟨⟨⟨Z276,(R Z4115 u107 107),Z276,Z276⟩,(R Z1150 u31 31),Z2228,(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z510 u66 66),(R (R (R u91 Z1393 91) u95 95) u123 123),(R u127 Z2416 127),Z3738⟩,⟨Z703,Z1765,Z2682,Z3927⟩,⟨(R u82 Z902 82),Z2009,Z2892,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4052,(R u65 Z30 65),(R u65 Z30 65)⟩,Z966,Z2054,(R Z2962 u123 123)⟩,⟨⟨Z335,Z4135,Z335,Z335⟩,Z1188,(R (R Z2300 u47 47) u61 61),Z3456⟩,⟨Z604,(R u96 Z1529 96),Z2474,Z3816⟩,⟨Z768,Z1852,Z2739,Z3951⟩⟩,⟨⟨⟨Z172,(R Z4082 u107 107),Z172,Z172⟩,Z1052,(R Z2111 u107 107),Z3017⟩,⟨⟨Z385,Z4153,Z385,Z385⟩,(R u96 Z1228 96),Z2332,Z3540⟩,⟨Z633,(R u96 (R (R Z1653 u92 92) u95 95) 96),(R u34 (R u18 Z2557 18) 34),Z3878⟩,⟨Z795,Z1903,Z2788,Z3971⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4103 u107 107),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1095 18),(R u98 Z2160 98),(R (R Z3123 u92 92) u128 128)⟩,⟨(R u65 Z443 65),(R u18 Z1306 18),Z2368,Z3641⟩,⟨Z665,(R u98 Z1731 98),(R Z2641 u123 123),Z3913⟩,⟨(R u96 Z823 96),(R u98 Z1949 98),(R u127 Z2847 127),(R Z3995 u107 107)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4119 u107 107),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1154 u31 31) u55 55),Z2236,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z519,(R (R Z1469 u31 31) u61 61),(R u127 Z2428 127),Z3758⟩,⟨Z719,Z1782,Z2693,Z3931⟩,⟨(R u82 Z909 82),Z2018,(R Z2907 u128 128),Z4016⟩⟩⟩,⟨⟨⟨⟨Z88,Z4056,Z88,Z88⟩,(R u18 Z983 18),Z2060,Z2989⟩,⟨⟨Z344,Z4139,Z344,Z344⟩,Z1201,Z2306,Z3464⟩,⟨(R Z615 u92 92),Z1534,(R Z2484 u128 128),Z3830⟩,⟨(R Z775 u95 95),Z1877,Z2749,Z3956⟩⟩,⟨⟨⟨Z186,Z4090,Z186,Z186⟩,Z1059,Z2117,(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z402,Z4157,Z402,Z402⟩,(R Z1259 u27 27),Z2339,Z3561⟩,⟨Z648,(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),(R u98 (R u82 Z2583 82) 98),Z3896⟩,⟨Z807,(R u34 Z1912 34),Z2795,Z3975⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4107,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1113 82),(R u59 Z2178 59),(R (R Z3199 u61 61) u64 64)⟩,⟨(R u65 Z450 65),(R u82 Z1331 82),Z2375,Z3682⟩,⟨Z669,(R u98 Z1737 98),(R Z2646 u123 123),Z3917⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1979 u47 47) u55 55),Z2855,Z4000⟩⟩,⟨⟨⟨Z308,(R Z4123 u107 107),Z308,Z308⟩,Z1159,Z2265,Z3327⟩,⟨(R u91 Z544 91),Z1478,Z2450,Z3763⟩,⟨Z724,Z1799,Z2699,Z3935⟩,⟨(R u82 (R Z916 u66 66) 82),Z2025,Z2912,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4060,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1008 82),Z2064,Z2997⟩,⟨⟨Z348,Z4143,Z348,Z348⟩,Z1215,Z2317,Z3491⟩,⟨Z621,(R u96 Z1539 96),Z2488,Z3849⟩,⟨Z779,Z1887,Z2753,Z3960⟩⟩,⟨⟨⟨Z194,Z4094,Z194,Z194⟩,Z1070,(R u34 Z2137 34),(R u59 Z3073 59)⟩,⟨⟨(R u1 Z414 1),Z4161,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u91 Z1273 91),Z2348,Z3595⟩,⟨Z653,(R u34 (R u1 Z1669 1) 34),(R u59 Z2602 59),Z3902⟩,⟨Z812,(R u98 Z1932 98),Z2804,Z3979⟩⟩,⟨⟨⟨Z249,Z4111,Z249,Z249⟩,(R u82 Z1120 82),(R u59 Z2190 59),Z3221⟩,⟨Z460,(R (R (R u91 Z1388 91) u92 92) u95 95),Z2379,Z3697⟩,⟨Z694,(R u98 (R Z1745 u66 66) 98),Z2678,Z3921⟩,⟨(R u82 (R u65 Z864 65) 82),Z2005,(R Z2882 u55 55),Z4007⟩⟩,⟨⟨⟨Z315,Z4127,Z315,Z315⟩,(R Z1176 u95 95),(R Z2270 u107 107),Z3337⟩,⟨(R Z560 u107 107),(R (R Z1495 u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3773⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1827 98),(R (R Z2722 u55 55) u61 61),Z3939⟩,⟨Z949,Z2040,Z2922,Z4026⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
