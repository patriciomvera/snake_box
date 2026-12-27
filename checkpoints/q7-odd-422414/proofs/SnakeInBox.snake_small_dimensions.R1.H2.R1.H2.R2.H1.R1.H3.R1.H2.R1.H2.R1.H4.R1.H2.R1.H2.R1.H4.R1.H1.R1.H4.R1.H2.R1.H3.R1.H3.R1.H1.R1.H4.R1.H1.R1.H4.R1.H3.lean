import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2565329 : Store4 := (node (node (node (node (node (lf 90119) (lf 62126769446953) (lf 1810637) (lf 113259361976336)) (node (lf 29139004497941) (lf 101716906541208) (lf 62129722695729) (lf 786467)) (node (lf 17044242358287) (lf 5973352521) (lf 3522833) (lf 917571)) (node (lf 3825541159) (lf 16309199059) (lf 3539279) (lf 3825541159))) (node (node (lf 1812062219) (lf 133603213631667) (lf 133056612303075) (lf 113259898847256)) (node (lf 100615985504407) (lf 1548349) (lf 134706483585203) (lf 126455514972206)) (node (lf 53328528793617) (lf 12175328511995280900106) (lf 3309861) (lf 128657222615126)) (node (lf 1400875) (lf 16443416787) (lf 3539297) (lf 1400875))) (node (node (lf 43433863536651) (lf 12416622741) (lf 128108608643239) (lf 117658213859356)) (node (lf 7969822186296669536392) (lf 1441187618913386528) (lf 1693419988130136120) (lf 133053121708086)) (node (lf 88521156264080) (lf 13758980237) (lf 3424567) (lf 1876080)) (node (lf 3288702989) (lf 118761685827734) (lf 3285391) (lf 3288702989))) (node (node (lf 6493974569610265067656) (lf 101167352037526) (lf 7315742763) (lf 117658348077086)) (node (lf 1286173) (lf 56630151028807) (lf 134156258083004) (lf 14362001472)) (node (lf 30239724216359) (lf 53331750412361) (lf 3195205) (lf 30239724216359)) (node (lf 1360113478899384334) (lf 119311441666201) (lf 3506553) (lf 1360113478899384334)))) (node (node (node (lf 2617319431) (lf 97318457409704) (lf 53332287299617) (lf 126453501706256)) (node (lf 954862087519273109) (lf 4094124059) (lf 1657386792527724592) (lf 917539)) (node (lf 87421577519247) (lf 7047028745) (lf 3244315) (lf 13825212494)) (node (lf 7046832169) (lf 16309215443) (lf 3424599) (lf 7046832169))) (node (node (lf 5033517067) (lf 3825639475) (lf 893029) (lf 126454038577176)) (node (lf 14429708439) (lf 35738221977629) (lf 134156727763122) (lf 11677925422)) (node (lf 35736342732817) (lf 15772278987) (lf 3326247) (lf 827488)) (node (lf 129204361732267) (lf 16443482325) (lf 3309923) (lf 129204361732267))) (node (node (lf 43433863667727) (lf 1499191) (lf 127558852591782) (lf 126454307012636)) (node (lf 17044376608779) (lf 680003) (lf 876603) (lf 113262180548666)) (node (lf 811043) (lf 1504246261309063238) (lf 3440955) (lf 1876088)) (node (lf 11879686315) (lf 66526426882133) (lf 3482023) (lf 11879686315))) (node (node (lf 7674638256168252850312) (lf 66524279136309) (lf 129207851638955) (lf 126454441230366)) (node (lf 85835946946058649289785356) (lf 98531217821732469624815622) (lf 3285391) (lf 15435874368)) (node (lf 88858040197222780681601030) (lf 62127843434513) (lf 3342661) (lf 88858040197222780681601030)) (node (lf 96768768688270) (lf 14832787611) (lf 3244411) (lf 96768768688270)))) (node (node (node (lf 2617434119) (lf 63225610018867) (lf 1585320401054597152) (lf 9664659472)) (node (lf 47832447000599) (lf 11584825526706189451290) (lf 7852679251) (lf 102266258800686)) (node (lf 87971601760398) (lf 13490512009) (lf 3440927) (lf 128656685744206)) (node (lf 11342766217) (lf 7852433491) (lf 3244381) (lf 11342766217))) (node (node (lf 112161729937549) (lf 3825639445) (lf 1941733) (lf 10201530392)) (node (lf 48930482233367) (lf 12685107373) (lf 66528306159669) (lf 113261912113206)) (node (lf 53328528744465) (lf 6241787981) (lf 3440943) (lf 917600)) (node (lf 128654538801323) (lf 1540279456911474758) (lf 3457383) (lf 128654538801323))) (node (node (lf 113811198828687) (lf 1396146674501730326) (lf 66528037642313) (lf 10469965852)) (node (lf 102815008792731) (lf 1679561) (lf 2007229) (lf 15369453626)) (node (lf 1417385) (lf 113813078204559) (lf 3375425) (lf 15436021862)) (node (lf 15906250925) (lf 66526426882121) (lf 3277173) (lf 15906250925))) (node (node (lf 1728661) (lf 66524279136297) (lf 129207784521898) (lf 10604183582)) (node (lf 103914654638229) (lf 127008023109831) (lf 3449251) (lf 983104)) (node (lf 127005338443943) (lf 114912858316945) (lf 3162443) (lf 127005338443943)) (node (lf 35737416622125) (lf 14765670554) (lf 83572547584016) (lf 35737416622125)))) (node (node (node (lf 110511187435657) (lf 133602945179827) (lf 106994141370980030466244642) (lf 100065759117336)) (node (lf 47832446984199) (lf 103366643826842) (lf 7718199347) (lf 117659421818926)) (node (lf 53328528793629) (lf 15638012041) (lf 3178789) (lf 14362083414)) (node (lf 15637815465) (lf 7852499029) (lf 3440993) (lf 15637815465))) (node (node (lf 43432789811215) (lf 12416622771) (lf 1612345848116297798) (lf 102265050841116)) (node (lf 119307817394325) (lf 851282596235411612) (lf 1103514964915290292) (lf 15369420854)) (node (lf 88521357631633) (lf 100344827939109294114947084) (lf 3277107) (lf 15436914790)) (node (lf 3288703019) (lf 118211661586583) (lf 3342697) (lf 3288703019))) (node (node (lf 113261375897743) (lf 828762948696850582) (lf 128108407095464) (lf 102265185058846)) (node (lf 12550660251) (lf 1876173) (lf 16443613405) (lf 133053390143546)) (node (lf 1876141) (lf 113813011087502) (lf 3506497) (lf 16241279088)) (node (lf 26941189316623) (lf 66526963769417) (lf 3375481) (lf 26941189316623))) (node (node (lf 1466523) (lf 66524816023577) (lf 15906726093) (lf 524323)) (node (lf 8117414157133615939732) (lf 126458200178887) (lf 3383707) (lf 827459)) (node (lf 126455515512999) (lf 1728595) (lf 3359055) (lf 126455515512999)) (node (lf 35737416622097) (lf 53332555767837) (lf 100065222246416) (lf 35737416622097))))) (node (node (node (node (lf 548875) (lf 62126769446929) (lf 1810589) (lf 117657408552976)) (node (lf 46731190542357) (lf 1531963) (lf 62129454063665) (lf 1876003)) (node (lf 1288047087694594070) (lf 7047094345) (lf 3326229) (lf 16241279043)) (node (lf 2751782921) (lf 1745107) (lf 3293523) (lf 2751782921))) (node (node (lf 2885804043) (lf 16308953267) (lf 1876069) (lf 117657945423896)) (node (lf 118208171548823) (lf 35738222026805) (lf 133605898215603) (lf 128654538260526)) (node (lf 53330676293663) (lf 13893214411) (lf 3326245) (lf 14362214486)) (node (lf 32438747504683) (lf 14832836821) (lf 3162467) (lf 32438747504683))) (node (node (lf 25840603750407) (lf 16443187381) (lf 127008828350631) (lf 10469769244)) (node (lf 7969822190145161576584) (lf 1441187618644951072) (lf 1693419987324829752) (lf 12214796342)) (node (lf 319523) (lf 14832771277) (lf 3473719) (lf 16241279077)) (node (lf 7315267629) (lf 118211594469526) (lf 3375473) (lf 7315267629))) (node (node (lf 7674566190327676371080) (lf 100617260679318) (lf 7181262891) (lf 10603986974)) (node (lf 33537051025429) (lf 56630687948871) (lf 3162371) (lf 786496)) (node (lf 30239724199943) (lf 62127843434569) (lf 3227973) (lf 30239724199943)) (node (lf 1360112928808026126) (lf 119311374647496) (lf 3539321) (lf 1360112928808026126)))) (node (node (node (lf 1543626759) (lf 97318323159184) (lf 1585320401323098192) (lf 128652524994576)) (node (lf 1237015) (lf 3959840811) (lf 1657386792259289136) (lf 16241279011)) (node (lf 720663361889681550) (lf 14027399367) (lf 3391773) (lf 13825253454)) (node (lf 7046897705) (lf 1990867) (lf 3473751) (lf 7046897705))) (node (node (lf 24740957888523) (lf 4094074931) (lf 958565) (lf 128653061865496)) (node (lf 14429905047) (lf 35738221912093) (lf 133605831098546) (lf 102266795671606)) (node (lf 53328528777233) (lf 128656686547147) (lf 3162411) (lf 1876064)) (node (lf 129205167038635) (lf 9003002018649834406036) (lf 3342691) (lf 129205167038635))) (node (node (lf 96217938927759) (lf 30239992635415) (lf 127008761233574) (lf 128653330300956)) (node (lf 32437673631771) (lf 811075) (lf 207815348928570) (lf 117660227125306)) (node (lf 434217) (lf 1504246261309063182) (lf 3473723) (lf 128658296356966)) (node (lf 12684992683) (lf 53332287348809) (lf 3506545) (lf 12684992683))) (node (node (lf 7674638256168252833928) (lf 35737953558569) (lf 129758144512202) (lf 128653464518686)) (node (lf 85837127663781805736280084) (lf 118211393167559) (lf 3293443) (lf 15704342592)) (node (lf 88859811084653856798556166) (lf 62128917192781) (lf 3162439) (lf 88859811084653856798556166)) (node (lf 96768768655502) (lf 14832722075) (lf 3342715) (lf 96768768655502)))) (node (node (node (lf 4765048839) (lf 63225878470707) (lf 1859683) (lf 85772107743256)) (node (lf 30238650327047) (lf 103916399583387) (lf 7852679219) (lf 11677466670)) (node (lf 87421510402190) (lf 14564335817) (lf 3473695) (lf 13825343566)) (node (lf 15637749927) (lf 6241853525) (lf 3318163) (lf 15637749927))) (node (node (lf 112161730035853) (lf 7852204085) (lf 2007269) (lf 86871887822876)) (node (lf 84628054252200188107210772) (lf 12685107357) (lf 13724904574675183108148) (lf 117659958689846)) (node (lf 53330676293657) (lf 7315529805) (lf 3457327) (lf 16241279072)) (node (lf 128655344107691) (lf 1540279456911474710) (lf 3506535) (lf 128655344107691))) (node (node (lf 95668115996815) (lf 1396146124410372118) (lf 66528037642281) (lf 10603487262)) (node (lf 10671595675) (lf 1745097) (lf 1941725) (lf 126456320278586)) (node (lf 1482921) (lf 114363102478534) (lf 3408193) (lf 15704391786)) (node (lf 15906218125) (lf 66526426882073) (lf 3309941) (lf 15906218125))) (node (node (lf 1269911) (lf 66524279136281) (lf 1941613) (lf 11677319203)) (node (lf 103914654638221) (lf 117661570236615) (lf 3482023) (lf 13825065027)) (node (lf 127005875314855) (lf 114912858284177) (lf 3244363) (lf 127005875314855)) (node (lf 62125695688749) (lf 14765605018) (lf 85771570872336) (lf 62125695688749)))) (node (node (node (lf 110512261177481) (lf 12550840499) (lf 133606435250403) (lf 102264782405656)) (node (lf 10671562903) (lf 103366643761306) (lf 63228563054643) (lf 11677728814)) (node (lf 35736342749209) (lf 8560262142083443769480) (lf 3195173) (lf 14362124374)) (node (lf 12416524425) (lf 7852433429) (lf 3473761) (lf 12416524425))) (node (node (lf 43433863553039) (lf 12685058227) (lf 1612345848116297766) (lf 10469507100)) (node (lf 119309428072601) (lf 35738222010417) (lf 66527500640313) (lf 126456051843126)) (node (lf 88521357598865) (lf 14027432139) (lf 3309875) (lf 15704342629)) (node (lf 4094009387) (lf 118761685926086) (lf 3244397) (lf 4094009387))) (node (node (lf 44532435656719) (lf 101167352135846) (lf 1925227) (lf 10603724830)) (node (lf 1302683) (lf 125358554317000) (lf 16443613373) (lf 12483231802)) (node (lf 1876149) (lf 1712209) (lf 3522881) (lf 983152)) (node (lf 25841409253391) (lf 53332287234073) (lf 3424633) (lf 25841409253391))) (node (node (lf 1728667) (lf 101717107974297) (lf 15906726061) (lf 548899)) (node (lf 8117414157133615939724) (lf 1646665) (lf 3326217) (lf 1876035)) (node (lf 126456052383911) (lf 1522279351851835458) (lf 3440975) (lf 126456052383911)) (node (lf 62126769446959) (lf 53332555702301) (lf 102264245534736) (lf 62126769446959))))) (node (node (node (node (lf 1161964990027087878) (lf 97318524526737) (lf 14832803997) (lf 9664462864)) (node (lf 1243039680132481045) (lf 4094124083) (lf 1657386792527921232) (lf 15435874339)) (node (lf 1288047087694594062) (lf 7047159881) (lf 3490073) (lf 983107)) (node (lf 3825606697) (lf 16309215443) (lf 3342675) (lf 3825606697))) (node (node (lf 5033287691) (lf 16308986035) (lf 827491) (lf 10201333784)) (node (lf 118209782161559) (lf 35738222026797) (lf 134156727894226) (lf 11677859886)) (node (lf 35736342732825) (lf 129206509478091) (lf 3162407) (lf 133055269191766)) (node (lf 90068884532266470469812234) (lf 16443449557) (lf 3228003) (lf 90068884532266470469812234))) (node (node (lf 43432789794823) (lf 12685058197) (lf 127558852821190) (lf 10469810204)) (node (lf 7969822190145161560200) (lf 581699) (lf 942187) (lf 12482773050)) (node (lf 352291) (lf 15906513101) (lf 3506487) (lf 16242221170)) (node (lf 7315365933) (lf 1777753) (lf 3441009) (lf 7315365933))) (node (node (lf 7674638247921714299016) (lf 1515577) (lf 130307900334283) (lf 10604027934)) (node (lf 51129237069837) (lf 47834057990151) (lf 3187075) (lf 827456)) (node (lf 56628540203047) (lf 62128917192783) (lf 3260741) (lf 56628540203047)) (node (lf 96218744414351) (lf 119311240331416) (lf 3187075) (lf 96218744414351)))) (node (node (node (lf 2617368583) (lf 1466419) (lf 1585320401323098144) (lf 9664593936)) (node (lf 30238650343447) (lf 3959840795) (lf 1990771) (lf 983075)) (node (lf 87971601793174) (lf 14564270279) (lf 3359007) (lf 15369617486)) (node (lf 11879653543) (lf 5973385299) (lf 3490135) (lf 11879653543))) (node (node (lf 42333143932939) (lf 7852171315) (lf 1876195) (lf 10201464856)) (node (lf 118209782210711) (lf 11658617006051033448476) (lf 2007157) (lf 12214337590)) (node (lf 53330676293661) (lf 6241755211) (lf 3326251) (lf 15435874400)) (node (lf 129205167055019) (lf 1761367) (lf 3359079) (lf 129205167055019))) (node (node (lf 113810124972175) (lf 1396146674501828646) (lf 1908841) (lf 10469900316)) (node (lf 1270046982634954762) (lf 696397) (lf 2007277) (lf 12483035194)) (node (lf 434221) (lf 1504246261309030414) (lf 3277117) (lf 15435956326)) (node (lf 15906218155) (lf 66526963769431) (lf 3539313) (lf 15906218155))) (node (node (lf 1237141) (lf 35737953558553) (lf 129758144512170) (lf 10604118046)) (node (lf 85837127663781805736280076) (lf 127007486189767) (lf 3326211) (lf 917568)) (node (lf 88859811120682653817520134) (lf 62128917192777) (lf 3211591) (lf 88859811120682653817520134)) (node (lf 96218677297294) (lf 14161633435) (lf 3416479) (lf 96218677297294)))) (node (node (node (lf 9740205152083657170950) (lf 11289920815357093109794) (lf 63229100089443) (lf 86871619387416)) (node (lf 47830836371463) (lf 102816351084699) (lf 64329148424243) (lf 11677491246)) (node (lf 1318945) (lf 15638077641) (lf 3490079) (lf 133054732320846)) (node (lf 12416589993) (lf 7852466261) (lf 3375457) (lf 12416589993))) (node (node (lf 1171471) (lf 4094074901) (lf 1892455) (lf 95667980976156)) (node (lf 84628054252200188107210760) (lf 12685058205) (lf 16443662549) (lf 12214599734)) (node (lf 53330676293649) (lf 5436448781) (lf 3506479) (lf 983136)) (node (lf 128655344124075) (lf 1540279456911376406) (lf 3539303) (lf 128655344124075))) (node (node (lf 113260302041231) (lf 101717107957911) (lf 108807456308923179341512744) (lf 95668115193886)) (node (lf 1286299) (lf 1876169) (lf 1941693) (lf 128655343566906)) (node (lf 1876137) (lf 114363102478478) (lf 3440961) (lf 133056611369066)) (node (lf 8707709976289488486540) (lf 66526963769429) (lf 3342709) (lf 8707709976289488486540))) (node (node (lf 1466519) (lf 66524816023605) (lf 62129722712141) (lf 12214255651)) (node (lf 103914386137229) (lf 126457663258823) (lf 3514795) (lf 14362001475)) (node (lf 127005875364007) (lf 114912791199944) (lf 3342667) (lf 127005875364007)) (node (lf 35737416622121) (lf 14094516378) (lf 86871082516496) (lf 35737416622121)))) (node (node (node (lf 2885787659) (lf 16308936883) (lf 128658297356515) (lf 10201071640)) (node (lf 12282175639) (lf 846779546229620890) (lf 13651113095330339110962) (lf 11677769774)) (node (lf 53328528793625) (lf 1663051) (lf 3227941) (lf 15369683030)) (node (lf 15637881001) (lf 14564368595) (lf 3490145) (lf 15637881001))) (node (node (lf 25840603750411) (lf 16443154611) (lf 1612345848116068390) (lf 10469531676)) (node (lf 6789122479188201341064) (lf 1441187618913452080) (lf 1693419988130267224) (lf 128655075131446)) (node (lf 88521223381137) (lf 14832738507) (lf 3326259) (lf 15705350250)) (node (lf 7315234859) (lf 972895731106496662) (lf 3309933) (lf 7315234859))) (node (node (lf 82209907429036952849072140) (lf 101167352135830) (lf 7315742819) (lf 10603749406)) (node (lf 12550660251) (lf 1630279) (lf 16443482301) (lf 548928)) (node (lf 125356406571176) (lf 53331750412365) (lf 3547567) (lf 16241328242)) (node (lf 1360113478899417126) (lf 66526963769369) (lf 3449251) (lf 1360113478899417126))) (node (node (lf 1728691) (lf 101717107875993) (lf 15906480301) (lf 13825064995)) (node (lf 8117414155484147122316) (lf 5436416071) (lf 3457297) (lf 15435874371)) (node (lf 1384489) (lf 14430150867) (lf 3457359) (lf 1384489)) (node (lf 62125695688721) (lf 1567303803253391388) (lf 9664200720) (lf 62125695688721))))) (node (node (node (node (lf 1006706695) (lf 97318524493969) (lf 14832738461) (lf 15369109520)) (node (lf 10537345173) (lf 4094124075) (lf 1657386792527921200) (lf 15704342563)) (node (lf 1288047087694561294) (lf 5973286921) (lf 3522841) (lf 117661569302606)) (node (lf 3288670217) (lf 1761491) (lf 3359063) (lf 3288670217))) (node (node (lf 2885902347) (lf 1482805) (lf 860261) (lf 15369175064)) (node (lf 12282224791) (lf 35738222026781) (lf 134156727894194) (lf 133052584837166)) (node (lf 53328528777241) (lf 15772262603) (lf 3211559) (lf 14362280022)) (node (lf 102816082665643) (lf 14564368533) (lf 3260771) (lf 102816082665643))) (node (node (lf 43433863536647) (lf 16443154581) (lf 127558852821158) (lf 15369207836)) (node (lf 1269787) (lf 614467) (lf 942139) (lf 12482797626)) (node (lf 417827) (lf 1695823) (lf 3522871) (lf 983141)) (node (lf 7315234829) (lf 53332287348821) (lf 3457393) (lf 7315234829))) (node (node (lf 7674638256168252850316) (lf 35737953558581) (lf 130307900137643) (lf 15369224222)) (node (lf 51131384569883) (lf 98530627489893313900199942) (lf 3227907) (lf 1876032)) (node (lf 56628003266567) (lf 53331750412305) (lf 3293509) (lf 56628003266567)) (node (lf 96768768688294) (lf 14832787659) (lf 3219847) (lf 96768768688294)))) (node (node (node (lf 4764852231) (lf 32439284441139) (lf 1585320401323032608) (lf 133050571571216)) (node (lf 47830836387863) (lf 3959775259) (lf 7852679267) (lf 100067235512366)) (node (lf 87971601793166) (lf 15638012103) (lf 3408159) (lf 126457662455886)) (node (lf 12416524455) (lf 6241820755) (lf 3539287) (lf 12416524455))) (node (node (lf 95118293082253) (lf 4094107701) (lf 1908965) (lf 133051108442136)) (node (lf 1253401) (lf 12685107381) (lf 66528306159701) (lf 12214362166)) (node (lf 35736342700049) (lf 7315497035) (lf 3359023) (lf 15704342624)) (node (lf 102266259734699) (lf 48934106488855) (lf 3424615) (lf 102266259734699))) (node (node (lf 113811198713999) (lf 1396146674501828630) (lf 66528037642343) (lf 133051376877596)) (node (lf 10671595675) (lf 11953940565911115726914) (lf 2007261) (lf 12483076154)) (node (lf 10773348927599370633250) (lf 1504245711217672206) (lf 3350935) (lf 133056342933606)) (node (lf 12685025453) (lf 53332287348761) (lf 3359091) (lf 12685025453))) (node (node (lf 1466517) (lf 66524816023607) (lf 129758144315562) (lf 133051511095326)) (node (lf 103914386186389) (lf 127008023060679) (lf 3350935) (lf 16241279040)) (node (lf 100617059377319) (lf 62128917192721) (lf 3342663) (lf 100617059377319)) (node (lf 1450033) (lf 14765670602) (lf 3383707) (lf 1450033)))) (node (node (node (lf 92919001391241) (lf 102816619602099) (lf 106993846205060452603936802) (lf 95667712540696)) (node (lf 47832447049751) (lf 103366643826858) (lf 7718330451) (lf 113261375242286)) (node (lf 35736342749213) (lf 15638143177) (lf 3522847) (lf 13825409102)) (node (lf 11879653513) (lf 5973385237) (lf 3408225) (lf 11879653513))) (node (node (lf 25840603766799) (lf 7852236853) (lf 57731273252903) (lf 100066027552796)) (node (lf 101715631349909) (lf 12684992669) (lf 16443662517) (lf 12214640694)) (node (lf 88521357631641) (lf 7315628109) (lf 3522863) (lf 15435874405)) (node (lf 1417261) (lf 1540278906820018198) (lf 3211625) (lf 1417261))) (node (node (lf 113261375783055) (lf 101717107859607) (lf 108807751456828358694338600) (lf 100066161770526)) (node (lf 12550643867) (lf 1745101) (lf 1810621) (lf 12483166266)) (node (lf 1482925) (lf 114363102445710) (lf 3473729) (lf 15704457322)) (node (lf 1433647) (lf 53332287332377) (lf 3252619) (lf 1433647))) (node (node (lf 1728663) (lf 66524816023593) (lf 13429720636300764741676) (lf 12482723875)) (node (lf 6936696433977169445004) (lf 126458200129735) (lf 3547567) (lf 786499)) (node (lf 100067236446375) (lf 114912656949392) (lf 3391821) (lf 100067236446375)) (node (lf 62125695688745) (lf 1810525) (lf 95667175669776) (lf 62125695688745)))) (node (node (node (lf 5033271307) (lf 12550856883) (lf 133056343867619) (lf 10201096216)) (node (lf 14429659287) (lf 102816283967642) (lf 134706483716307) (lf 15369355310)) (node (lf 35736342749201) (lf 43435877294091) (lf 3260709) (lf 126458199326806)) (node (lf 15637749897) (lf 14832804051) (lf 3514795) (lf 15637749897))) (node (node (lf 43432789794827) (lf 12685090997) (lf 1612345298024710182) (lf 113260167282716)) (node (lf 7969714099905612644488) (lf 1441187618913452064) (lf 1693419988130267192) (lf 12214730806)) (node (lf 88521290514584) (lf 15906480331) (lf 3359031) (lf 917605)) (node (lf 4094042157) (lf 118761685926038) (lf 3342701) (lf 4094042157))) (node (node (lf 82209907429036952849072136) (lf 828762948696850582) (lf 7315742795) (lf 113260301500446)) (node (lf 1532059) (lf 47834058006599) (lf 15906611389) (lf 13825065024)) (node (lf 1368103) (lf 62127843434573) (lf 3178821) (lf 1368103)) (node (lf 1360113478899417102) (lf 119311441764505) (lf 3473785) (lf 1360113478899417102))) (node (node (lf 945853788618670228) (lf 101717040857256) (lf 1067481769849749676) (lf 14362001443)) (node (lf 1302559) (lf 4899528713) (lf 3490065) (lf 15704342595)) (node (lf 3288670247) (lf 133605092925651) (lf 3490127) (lf 3288670247)) (node (lf 62126769446957) (lf 1810645) (lf 9664225296) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11da3afc3850775 0x80c34947618852 0x7ec2fe476383fa 0xd223b1c7630bee) (w 0xc4c16d476586ca 0xd6418583548ecf 0x1dae01b81de8ed3 0x15443b6c5ef0b59)) (q (w 0x14323b8c43f0edf 0x1dd62a887738bde 0x177429847778206 0x1cd23bdc5af0ef3) (w 0x18a23bec72d089e 0x1e06227877f87ba 0x18b23c1c5ef0aa1 0x1e163ad873107ba))) (q (q (w 0xd523c3c0730531 0x13cc2ef478986e2 0x156a3c5c5b1097e 0x1e36161855b89ee) (w 0x1e3e2d785dd0a21 0x1dfe3a8877f0e59 0x145416184f50ab1 0x11ac24f83ee8f23)) (q (w 0x1e562ee85da8f27 0x1e6625f87978aaa 0x1e6e2ed85dd0b89 0xb6a3cec41b0889) (w 0x17bc297479f87c2 0x176c2ee85988f43 0x13043d2c4110f47 0x10423d4c1230f4f)))) (q (q (q (w 0x113c25e47ab8246 0x1ebe3b985948f5b 0x17bc2ec47b1820e 0x1ed62f785948f67) (w 0x10e43dbc76d0bb1 0x18223dcc44f0f5a 0x1482304c74d06de 0x1eee0a785670b26)) (q (w 0x1e5c16147bd859e 0x13cc2d847bf8982 0x1f0e26783ee8f83 0x14fa3c1c7830a5d) (w 0xca423547c58f66 0xca41f747c7899a 0x1e2e3c5843a8f93 0x133c3e3849f0f91))) (q (q (w 0x1f2e0c984588f8f 0xfc23e6c38507dd 0xcec3b347cf80f2 0x1f463e784aa8677) (w 0x17bc2e147d3899e 0x1c841c287d28fab 0x1cc1f847d38f8e 0x107424f82f10786)) (q (w 0x10cc3e387210fa6 0x78435147d3899e 0x1af4224815f02ea 0x12f43a5826f089a) (w 0x14bc2ed87ad0982 0x16542cc84f909e2 0x14be09a82030822 0xdc61b8837305b5))))) (q (q (q (q (w 0x2743ebc22304b9 0x9bc3eb86bc8fb3 0x110c13147db84ca 0x12aa3eec2230956) (w 0xb6c176841d00f2 0x133c21983f10646 0x1ea23efc7c3096a 0x36c039866b0fb6)) (q (w 0x1f6a3d4c35b07e2 0x176c08384c10116 0x166427c84f10a1a 0x19ac09187ab0b2a) (w 0xd4297860b009a 0x18ac04e86bc89f3 0x1efc13c826f0fb6 0x1a8c33581fb0246))) (q (q (w 0xdbc305804f009a 0x1f7c3d4835709f2 0xf343a984cf095a 0xe2c3e9872f0eae) (w 0x143627b851689f3 0x147428bc5d70b75 0x158a28ec14f08ee 0x11de16784770a2e)) (q (w 0x172c27fc59f09fd 0x14be0d681ec8a2f 0x9722edc16503b9 0x1e842e147a98442) (w 0x1f4e0fd82c28f7f 0x1f6e29985c90a25 0x43a3efc2a70c99 0x13e23f0c11100e6)))) (q (q (q (w 0x1f1c37544f98f8e 0x36c1f844f989f2 0x11240ce825a8f8f 0x47c30247e382e6) (w 0x12ec24547e58246 0x170c16184110977 0x44a3f3c5510b2a 0x9bc12647e9815a)) (q (w 0x7dc22984868fd7 0xc2c18983c083ef 0x12143ea85ac8fdb 0x1e6e3cd84868b5b) (w 0x192a3f7c7db0209 0xcea3f8c63f0652 0x5d4223433b873a 0x1fd615986c48fe7))) (q (q (w 0x195434c80a30219 0x1fe6028810e8fef 0x1fee34780510d61 0x15643fec59f0b39) (w 0x15f2400c40f0fff 0x167c2bf48038b92 0x1502402c5350aff 0x1ebc207480789e2)) (q (w 0x200640082c09013 0xd4a405c4ef0ad1 0xc8c1f9480d85e2 0xf7c3cf480f8802) (w 0x14ce279853287bf 0x14fa3cfc55703c2 0x1e5c26048118bde 0x205640885509027)))))) (q (q (q (q (q (w 0x145412884f50a89 0x16262ee8588902f 0x206e1da88198a22 0x17642c3c5ef0b0d) (w 0x207e4038510903b 0x78427bc4f70a6d 0x20862c4857a8a6f 0x1b84359826f0e4d)) (q (w 0x20960ba82629047 0x1b0a413c40105b5 0x20a635a86b3079a 0x1452415c5870b29) (w 0x9bc39a44f589ea 0x14e228ac6b50dc6 0x13a628f821509d2 0xb3a29cc71d02b9))) (q (q (w 0x13bc291482d8abe 0x8c43dd44ef829e 0x1e414b4231859e 0x1eee0d385238536) (w 0x364417c09b0219 0x20ce21984a69063 0x1ffc1604835885a 0x20e61c383be906f)) (q (w 0x44a41dc1ad08dd 0x106c236483d80a2 0x21063cf82c0907f 0x15e2421c0db0219) (w 0x211e2ca88458bde 0x16bc21e4849869a 0x213640185129097 0x162a278c4f11095)))) (q (q (q (w 0x1de42a0484b8f82 0x1de640d81068a83 0x1122427c5dd0af5 0x5d40f6485182ea) (w 0x1b4c153864890a7 0x193c15386d890ab 0x2166227843c90af 0x129242dc791020d)) (q (w 0x41a42ec42d0866 0x97242fc1e10fb6 0x218e04e8861843e 0x1aa2432c4f30b8d) (w 0x173a433c699079a 0x55c13f45cf8bde 0xcf4195427f82a2 0xa5a2f7c3f107ea))) (q (q (w 0x33c0864869841a 0x8e411f829890d7 0x15062a081e290db 0x1428c85e509c5) (w 0x113425f486f829e 0x21ce25784c090e3 0x1b2432c804d0bf5 0x21de1ee84c090eb)) (q (w 0x21e60ef87830581 0x138e27284e30009 0x130a17bc30b05ed 0xd52272c2510f8a) (w 0x6ca17bc35905ee 0x9bc31841b38392 0x9bc34947c584da 0x3741f8487b8d1e))))) (q (q (q (q (w 0x21fe13984c090fb 0x21da440c7c50dbd 0x59421f487784e6 0x107e216841e9107) (w 0x11b2442c4f30a85 0xd62443c1a108e6 0x9bc16148898652 0x223622784c29117)) (q (w 0x122c3eac7d50af1 0x171c2798556911f 0x196a2e3c2c309e7 0x137c235489184de) (w 0x209e1ff88269127 0xe1c1fa489587de 0x2054127489781be 0xef244dc2bf1133))) (q (q (w 0xfc21dec3df013e 0xbac413489d81be 0x72c0e781e8913f 0x228e0c681e89143) (w 0x77a2d8c8850b61 0x37414f47bf8f7e 0x15c62f28570910b 0x130a452c32907e9)) (q (w 0x7e430648a7889a 0x75c0fd88a98d4a 0x22a63b188a89157 0xbd2456c2730de1) (w 0x22be1e183bf061a 0xfd2458c2eb0781 0x17742d748b3870a 0x22d617883588bbb)))) (q (q (q (w 0xefc45bc3a305b5 0x15e245cc3430fda 0xcec1e045798f66 0x1ece0a882808677) (w 0x16c621e85b104a1 0x5e23dfc7bf0911 0x22f612e88bb831e 0x43403c88bf84c6)) (q (w 0x201c12748c1814e 0x231620984a69187 0xa7a463c22104c5 0x10b420e48c98442) (w 0x55400d82da883b 0x20de41b840c8037 0x172a465c36f0821 0xe141df48cd8b3e))) (q (q (w 0x100419383f2919f 0x234e1d484a491a3 0xd4a46ac38107e2 0xf3c20648d78652) (w 0xf0c18683be91b3 0x13a6274814e91b7 0x237626383850eb1 0x237e08188190765)) (q (w 0xfc2470c7af0819 0x12aa471c3f5067a 0x110c20f48e58442 0xc54185844891cf) (w 0x23ae20d84a491d3 0x41a476c32b07dd 0x12e2477c24f103e 0xafa250c23d0942))))))) (q (q (q (q (q (q (w 0x37414c48139026 0x23ce234829e91e3 0xd941a588470815 0x23de415841091eb) (w 0xcac1fa48f9876a 0x1ebe3d7841091f7 0x32c08148fd820a 0xf743d284c291ff)) (q (w 0x4e43f047a5889e 0x240e17883c29203 0x7b2482c4f90951 0x11e423548a39146) (w 0x442484c325120f 0x23342ce490b8276 0x1e2619187888b3b 0x43a466c221094d))) (q (q (w 0x48c32a804d01a2 0x34c087490d822a 0x10444238348921f 0x244e40f824e9223) (w 0x1ebc08149158206 0x24661b28484922f 0x206e04b881b0205 0x104248dc4b50949)) (q (w 0x6340bc491d86c2 0x1196232891a923f 0xca490c2651025 0x248e0328069027a) (w 0x185a2b4c569059d 0x1ed429f4925814a 0x16b62d684388a7f 0x23e23dac2730985)))) (q (q (q (w 0x16b2493c0910266 0x16322d6c44f06ca 0xffc1f7458d8b3e 0x151e2ae85469253) (w 0x24a2495c35b06a5 0x1674205446588ca 0x1f542424929890a 0xeea496c3650eca)) (q (w 0x13432a42f585ea 0xd94244492f8bee 0x24ce23c82da9263 0x40a232c69f08ca) (w 0xe044994935812e 0x157a232c69f08ca 0x157e16785a30bca 0x174a499c38105b5))) (q (q (w 0xb3c25985670b26 0x24e62278438926f 0x11122b1c563059d 0x1f2c225493b85e6) (w 0x20ac20547cb888a 0x159c167493d876a 0x12b420984a48acf 0xb3c4058528927f)) (q (w 0xb6c19388949017 0x70c23b49418d3e 0x25163d184bc9287 0x24be0918135125d) (w 0xf741df809f0c2d 0x33c31a4947878a 0x48c09687f70caa 0x103a3fbc3ad022a))))) (q (q (q (q (w 0x252e1a58949908e 0x15f42e485130209 0x212642484108afb 0x93a486c90d0c69) (w 0x15e43d6494d812e 0x24e435245798eca 0x9e4492494f8d42 0xafa492c69310f6)) (q (w 0x24424a8c4c30f2e 0xb8c1b28635025a 0x1a4c18e869701de 0xfbc1f887c909c2) (w 0x119435283ff0756 0x1a6434d88670d42 0x3be4a084b51282 0x1d941d5c84f0b5d))) (q (q (w 0xb8c2d7c6a5129e 0x104c34d831d0d2e 0xe8c25283ef0f92 0x1a8434c80ef074a) (w 0xbd2077c6a91282 0xe8c3e7484f8f92 0x12a44a080ef05ea 0xbd41ff87c885eb)) (q (w 0xea442742f59282 0x250407782f5074a 0xbd61ad848a81df 0xb6a427c2e30ec9) (w 0x11ac34f891b064e 0x3be23280ef0836 0xec2232c2f10775 0xe4082491b903a)))) (q (q (q (w 0x254e16e834c9283 0x12e24aac26d0585 0x10c423f44b98866 0x1166217845888ff) (w 0x1152250c4330941 0x10ac2594455884e 0xba616282e88967 0x692190c2c70641)) (q (w 0x109c22b41a5828a 0x8560a3821488af 0xdea0b4c14302d1 0x50c0b6437b8592) (w 0x5ae0a1816a82db 0x105a173c2c505cd 0x52420c44178292 0x249e1e789268833))) (q (q (w 0x12275c4eb0009 0x139c00244ed89da 0x139e28c814e800b 0x53a28cc51b029d) (w 0x14840a7451b8a3e 0x147e2b082ce829f 0xce2167c565059d 0x17a426543398aee)) (q (w 0x132e2f584ca8a43 0xce2285c5ed0a15 0x172427e43398bda 0x14162cf850489fb) (w 0x141a280c55d0a01 0x17942d145078aba 0x15862f2856a8abb 0x14aa292c5e50a49)))))) (q (q (q (q (q (w 0x179c28c452b8bca 0x147e2f3851e8a33 0x122b2c5d70b49 0x175c2b140058bae) (w 0x15ae2e085a68ac7 0xb3a28dc5c10a35 0x164c2c142cf8b82 0x13ae2c984ea8aef)) (q (w 0x13ea2b3c5930acd 0x153c28144fb8a9e 0x14a62a785288a07 0x14f2296c54f0a59) (w 0x153c276453d8a9e 0x105e165841689db 0x105a20cc2cb0831 0x109420c4417884a))) (q (q (w 0x108621684208833 0x24ca212c3a10941 0x159a250c0ef0d3e 0x1eb22a7c3d10792) (w 0xa9c15f45839236 0x167e03b88be8b27 0xa7c14c81cb0361 0x12222d2c07b0b47)) (q (w 0x14ea2d3c2c109e6 0x20741d9453b89d6 0xe7c46945c18982 0x175e2be834e8b93) (w 0x16aa2f2c0d10531 0x1e5c26145e789da 0x57c22445e98586 0x17b616e844d0bd7)))) (q (q (q (w 0xda42bec57d0695 0xd408240398072 0x231610688c491a7 0x246e11180a704b9) (w 0x19522e0c0910b81 0x1dd415f4933815a 0x2566239846a92af 0x11522e0c2730b81)) (q (w 0xfca22ac5190b6e 0x257632a895b81ba 0x12fa4afc4c50d45 0x201c3ca824f0926) (w 0x258e03983be92c3 0x153c2d4496587e2 0x25a606383f292cf 0x25ae1bc831d07dd))) (q (q (w 0x25b616184f30915 0x5722cfc07d0b3d 0x4b441b496f8d3e 0x25ce00782e892e3) (w 0x25d61b2834b0eca 0x11344bbc15f088d 0x25ee05183be92f3 0x1016202840705b5)) (q (w 0xd9420787f70d25 0x25f62ad8580880f 0x185a4bfc133057d 0xd223fbc1330fee) (w 0x1a4a4b9c34b12e6 0x106c23547f78fee 0x130c11984b29303 0x12d41bf84a49307))))) (q (q (q (q (w 0x260e4c184bc86ff 0xd224c2c4b7094d 0x13b24c3c331065a 0xd341a480250016) (w 0xed41bd85851313 0xcfc195498b8762 0x158c2c883fc931b 0xd24012832087fb)) (q (w 0xcdc4a14563869a 0x164622784850916 0x16e24a1c38512c9 0x1ffc20645b989de) (w 0x209a4c7c2bf12cb 0xfdc44e499185de 0x265613288629327 0xfac4cbc21f0531))) (q (q (w 0x266e06f83f49333 0x131c34884d71332 0x11342f587ea9333 0x21ec26084c30926) (w 0x22744cc85eb8d1e 0x1e542d085470d26 0x1a444c9840b0b32 0x26663528365098e)) (q (w 0xb743b2831d1335 0x102c2ca88451332 0xd9426386911326 0x37408649998d4a) (w 0x1eac04581150caa 0x26763fe83b30822 0x267e2ec85e10b0e 0x1f8c11f81cb12dd)))) (q (q (q (w 0x1f44318299053e 0x16344ce47e380f6 0x17ae2f586928b1b 0x131c34886a90fc6) (w 0xfdc4ae47e38d4e 0x1d9420587ab063a 0x162c2c488030b32 0x15143f182dd0762)) (q (w 0x26641bc899f0b1a 0x1a6443386a506ca 0x131c34886930d52 0xb419c458d8d4e) (w 0xab427183fb063e 0xec42a6856705ca 0x1144273851b029e 0x6fc10084810922))) (q (q (w 0x13042618873046e 0x161c3ca82bf0586 0x16542cb85990ab6 0x4cc13c84110b42) (w 0xd94349858d0c2e 0x19cc34a869d0d4a 0x131c43386990d52 0x12443d6402d8d4e)) (q (w 0x16642c387950762 0x1f044a743398b2a 0xec42c1858b091e 0xce4205899306f2) (w 0x1a8417186a506ca 0x219c34c86a9005a 0xb635384c70d22 0xce62b189890ae9)))))))) (q (q (q (q (q (q (q (w 0x12aa240c4910765 0x106c3e8458d844a 0x111a2cbc02d0716 0x12923f1c44b061e) (w 0xe2c4aec41b099e 0x1a422cbc02d0b2e 0x165c35184c9113a 0x24d24b7c02d0716)) (q (w 0x37432a811911c2 0x88434788fb018e 0x1a641a384cf0952 0x1324348802d10ce) (w 0x100c31a840107ee 0x23862cb86a312de 0x23ee25484dd0531 0x8844c9c4d70531))) (q (q (w 0x21ec45482c29333 0x43408a813b0d26 0x24404b86170caa 0x156c2c383b30116) (w 0xd9420585a10b2a 0xfa44cc868f0d4a 0x25bc1fb88e106f2 0x165c35184c90d22)) (q (w 0xb443386990d52 0x16bc49f85788b2f 0x1a841f7831d0d4a 0xb42cb86a105c6) (w 0x15e6354869910ce 0x262c1d883910f59 0x166442285870f2a 0xb8c1b2840b0b2a)))) (q (q (q (w 0x24fe06b829891c3 0x1a924b7c2a712e1 0x1a542bc83f711c2 0x123443386a90ce6) (w 0x1a642cb86a1005a 0x15e41c5802c8af3 0xb7404583c2805b 0x195408c8911122e)) (q (w 0x35c06e831d0c6a 0x15e61f883ef018e 0x1a442cbc3871139 0x238601686a7098e) (w 0xc344b8c0730785 0x3be26486a301de 0xf142bc83650d49 0x3bc34883851286))) (q (q (w 0x23841c2894307e2 0xb344c140ef805a 0x13bc2df85d50ec2 0x130c0e181850466) (w 0x21943ca848b0f5a 0x102c494859b0b32 0x202408141c3889e 0x195406581190467)) (q (w 0xefc30b808b0146 0xd940e183c507ba 0x100c35086350d4a 0x1a9c351838512ba) (w 0x19cc34e84c70992 0x24cc2f5457987ee 0x1e9407186a1122e 0x249430b82bf0166))))) (q (q (q (q (w 0xf0c34983e10116 0x1a941b287f70776 0x1a8424787ac8b7f 0x16fc16e82ef129e) (w 0x141c2a3876d0f2a 0x16842ca85990ab6 0x16fe35283650816 0x101a1dec69f0779)) (q (w 0xc743b288030b36 0xef416e80df07ea 0x1a942df83dd0c2e 0x10042018635070e) (w 0xfdc34f86a7104e 0xb407785790d22 0x9cc12743bd8d52 0x101e10682210d1e))) (q (q (w 0x151c20384cf0951 0x22c20586170b42 0xeec1e183c507c2 0x16ba203c36507ee) (w 0x70c494845f08ba 0x113c1b286730d3a 0xbbc4a386a50d42 0x1a94413840705ba)) (q (w 0x1a441de848d070a 0x1a7c07783f70af2 0xfca016c02d0d52 0x1e412e40ef80f6) (w 0x113416e8444877b 0x117617183b0880f 0x16922bcc3790761 0x161c2bc45a580fa)))) (q (q (q (w 0x16be18e83f28af3 0x3122dfc22104b5 0x1a6a036c0c300da 0x15c4416402d805a) (w 0x1f5424440c58ac6 0x1f560bb84468bd7 0x44c1e0803512a5 0x20262ba83208fef)) (q (w 0x1d9e1d183430ecd 0xfc2470c0ef07dd 0xc9c483492581aa 0x24ce18e8958920f) (w 0x12aa4a3c21f04c5 0x1ffc20849538716 0x25761a182da92b3 0xa6a4ccc2210531))) (q (q (w 0x157c20c499d81ba 0x15762ae84e68abf 0xbc4222499f8832 0x268e1ce87c89343) (w 0x6ba191c32311c1 0xe843e449a5839a 0x24042fb49a78752 0x48c09a86350caa)) (q (w 0x1222480c92f025a 0x10141f9492f8b3a 0xbc403b83c09353 0xe8c4d149ab88ca) (w 0x26b621284e09347 0x11924d7c3870f91 0x1d9c3f689b180ee 0x203434f89af104e)))))) (q (q (q (q (q (w 0x1fb601686970652 0x11c40e68897035d 0x1fb420f832908d6 0x1f220e6c02d0d2e) (w 0x209c077c32901de 0xca41a987ed85da 0x26be01686970d3e 0x9e434888630c2d)) (q (w 0xb0c4b7826510f6 0x100c1b986350ec6 0x1a4c48080ef104e 0x102c2d0855b0d3e) (w 0x1a94016869706b6 0x134c0774617935e 0x107c43dc32908d6 0x1a5c0e688670c2e))) (q (q (w 0x736354869b005a 0x15b230bc7a30819 0x7344af47a38a3e 0x80427741cd8d4e) (w 0x1254127490183fe 0x26be04b8106892b 0x22da4d9c3850949 0xc541a9433d867a)) (q (w 0x241c25082ed0f3a 0x23ea250c41b0652 0x132434883f1044a 0x132434880df0716) (w 0x1a5c250c4a10d46 0x100c49249b5805a 0xe2c32a81190c6a 0x26d40e64655809a)))) (q (q (q (w 0xb7449581c2936b 0x10744a7845b0652 0x1eb425684a50826 0x16542cc876d0f2a) (w 0x1a9424686730d3a 0x4b448641c38d42 0xe2c0e146738d26 0x1a8a0e1c02d0d2e)) (q (w 0xd5434883290992 0xdbc2fb86550ce6 0x70c206840b06b6 0x26d4352802d0d2e) (w 0x70e0e6869b0d52 0x17de1c480ab077d 0x250a32ac38b1335 0x219c34f875f113e))) (q (q (w 0xb434b81c3078a 0x16820e1c1cd0d36 0xb5c1f141cd8f1a 0x89414f42d785a2) (w 0x19ce2b385d287c7 0x1214348c59d0821 0x1a7e1e684108d3b 0x70c350c3f701dd)) (q (w 0x2492351c02d0d2e 0x1cc48146a58716 0xc5c3e5478d80f6 0x25142084867888a) (w 0x1a9c351895e913f 0xd161a282da921b 0xb434b84a11219 0x232c2ce848a805b))))) (q (q (q (q (w 0xe2c3e844a186de 0x70c1fb86a3083a 0x42a016c02d121a 0x29c08641c3819e) (w 0xe1417583ba8d2f 0xdbc49788ca8777 0x195c04d86188d47 0xfd23e8c1230266)) (q (w 0x1654422834b063a 0xd9435f490d8822 0x1acc30c83cf121a 0x1ac403b80a90136) (w 0x1f4401a8109009a 0x243614d86aa8213 0x1042492c2870542 0x8c2495c279039a))) (q (q (w 0x6140e08335072e 0x21aa075c0ed01d6 0x48c31b86570fa2 0x77a076c115025a) (w 0x7e435641c18342 0xca41c583f48463 0xb040d08924866b 0x16843d0855b03be)) (q (w 0x1afc1b788cb0fce 0xeb401a86c31052 0x36c35a80ed0462 0xa9c0d0890c8463) (w 0x13dc16081df0542 0xf3c20885a10ab6 0x4ec09c86190c6e 0x3b40848365021a)))) (q (q (q (w 0x1ac406d86bf03f6 0x8c42fc8035009a 0x7c43741098d6a 0xb9413a8277038a) (w 0xd2c16182c100ba 0x21142ad8501069a 0x104435187e70b42 0x1ad41b7820301da)) (q (w 0x19d435786c30d7e 0xeb401a88290d6e 0x1a3c02585f90ff6 0x18da00fc6ad0212) (w 0x454095810d019e 0xf0c1a883f48213 0x9e43614231870e 0x9dc117814e85cb))) (q (q (w 0xb0c24484eb038a 0x219401480130582 0x7841a6834b0ab6 0x21142d0859b03be) (w 0xd943f384110f42 0x1adc33a86af0d62 0x24437435183f6 0x17c13b822f003a)) (q (w 0x6f416082c300ba 0x77c0f0855b0a02 0x1a8c46587a10b42 0x17e41b781fb0fce) (w 0x1ab40768351009a 0x19d435786c30d7e 0x20e200ec0350d6e 0x1acc05480ed878a))))))) (q (q (q (q (q (q (w 0x7635a801d003e 0x21221a8c0a30c31 0xefc1e183c505ba 0x13ae0d6829e872f) (w 0xd9c0848387072d 0x12c2fc87fb006a 0x1acc00e868f0152 0xd4200ec6b5003e)) (q (w 0x7e361882907ba 0x1f1a084c41b08e1 0x1654206835187ee 0x1acc1e783b50b0e) (w 0x26c03b80a90c32 0x43c08a81130116 0xd5c16e86b501b6 0xca41aa4501803a))) (q (q (w 0x111419484208bf3 0x12b435d83590952 0x13043d282dd089a 0x1e5413c88f90986) (w 0x2a42cc86190d66 0x104404d807700ea 0xd6c361801f0d7e 0x454089808b0a02)) (q (w 0x1ab400e80db021e 0x124436045018d6a 0xecc26084ad0952 0x16542cc85870f2a) (w 0x1afc13c83650822 0x43c08a808b0d86 0x1dc28086b10d5a 0x186435a801f00ea)))) (q (q (q (w 0x44c05486b30136 0x263a00ec01d01b6 0x77a00fc3dd04f2 0x7d427345018f06) (w 0x7d40a746a383e2 0x3741fa47d183e2 0xa6c11d829e8ff7 0x249635c815c921b)) (q (w 0xa6a497c27709dd 0xe74252494581ae 0x40447c439d874a 0x253e0d6829a8203) (w 0x44a1cec41b0739 0x1eaa4afc0db0136 0x6cc0f6499b9056 0x23c3bc41b383d6))) (q (q (w 0x1dbe3b7843a8ef3 0x260a4dac8470695 0x89414c46738ce6 0x26de02781ea9307) (w 0x17a60fd844f0bd1 0x1ede26187b70879 0x8944a949b9889e 0x26f60b881e69377)) (q (w 0x12ca4dfc5950819 0x12122e9c22d0ba6 0x15fc1af8349065e 0xcbe3b685c30b66) (w 0x13924e0c82707e1 0x1114225844d02be 0xb6c1d183f09387 0x2a406d81128747))))) (q (q (q (q (w 0xfcc1cf895c938b 0xcec1ab439f87ea 0x210e05488428677 0x21ba4aec3850955) (w 0x238c1d149c78376 0x27260ba82608747 0x1114225819302ed 0x11c44d2846a82ef)) (q (w 0x272e054810c934b 0xe7a4e6c2f10895 0xc2e1ac83550616 0x5da1acc2ef05b5) (w 0xca4238439f85e2 0xb143d182e6939f 0xdde1a183768f47 0x1ce2109c2130499))) (q (q (w 0x2686216842f1342 0x240a4aac1fb12a9 0xcee17888b50676 0x11223c1c78303b9) (w 0x204412648b585e2 0xbbc1d149d18aa2 0x21e21d1c3c3077e 0x1dc08949d38542)) (q (w 0x100c1f949d581b6 0x59439649d781a6 0x276e03b84a893b3 0x277616d83811381) (w 0x148a4efc0350225 0x12b440949e18342 0x2796171834c93c7 0x1ad234ec3650d39)))) (q (q (q (w 0x26d420849d993b2 0x25c1d949b586ca 0x196c09085fc93cf 0x23442d41218dc6) (w 0x27ae04b88ee93d3 0x1b7a4f6c3650695 0x13c42bd49ef83f6 0x27c6171884f09e3)) (q (w 0x27ce36f80490cb5 0xc7423985eb0ec9 0x17ae1b2847108da 0x1db41d884970871) (w 0x20ba21cc2e30b0e 0x199c0ae49f581b6 0x27e615887ba93ef 0x5724fdc1a702b9))) (q (q (w 0x185c26049fd8dce 0x27fe03e83f48c2f 0x112a500c7e305e5 0xb8c3704a038836) (w 0x106c2234a058dd2 0x282611f8296940f 0x282e0ca818f03cd 0x148a506c76d0875)) (q (w 0x11ec2364a0f8562 0x228414d4a118352 0x8e450448a1834e 0xd9c1b787129413) (w 0x19441ee86129427 0x285e422834a942b 0x272a50cc389115d 0x1d414c49cb81b2)))))) (q (q (q (q (q (w 0x287617186b09437 0x24ea50fc1ad08e1 0x5249dc2d5085e 0x103a004c3070012) (w 0x113c243401586ca 0xd22511c1fb1443 0x2512410c3b11042 0x131c33749458566)) (q (w 0x19bc262866a944b 0xc5c186879c944f 0xc9423c89809453 0x17241c087c8864b) (w 0x199c176832505b6 0xe8c17943258836 0x6bc0b887e30b93 0xc9420d866713ee))) (q (q (w 0x1f5418785c89303 0x1d44c081510352 0x1f410e822300f2 0x894192841b0cce) (w 0x78210ec41b12a6 0x13643e74325900a 0x13661c584a50956 0x87620d821d08da)) (q (w 0x129a2e0c3d30b81 0x172625b84a500fa 0x88c0bb47cf8836 0x1f3c4fb81a912a6) (w 0x1e7420d844b0326 0x75c0bb47cf843a 0x11ec2e489f69303 0x8743ce844b0326)))) (q (q (q (w 0x87620d87cf08da 0x172636d83d30c35 0x1f3e1e683d30c49 0x1f3c31883cf0e69) (w 0x1c641ee86229457 0x28be1ee8614945b 0x28c65158a2d0e4d 0x28ce31083cf0e0d)) (q (w 0x96a51ac41d0955 0x28e61308a3780ea 0x7aa10ec21d0cdd 0x198a51dc1990326) (w 0x17d63f285f5026a 0x1f9635f83650d61 0x104251ec0490d61 0x4b44004a3f86ca))) (q (q (w 0x17d40904801854e 0x17d63e78a2c8243 0x174a004c1830011 0x4cc00f41838926) (w 0x174e368815c803f 0xc2a3e7c2f30f39 0x4c0b44a2d8652 0x17cc1b3863e9483)) (q (w 0x2916171843c9487 0x1a5a11dc23b04b9 0x88c1314a47819e 0x49c31d4a49814e) (w 0x111c3f184589497 0x29c1de8696949b 0x293e050810c877b 0x115a0b4c52702d1))))) (q (q (q (q (w 0xda438445b98b72 0x113c3ae4a518c0a 0x113c3ab4a538e9e 0x1d240ae4a558e96) (w 0x2806500844a94af 0x17a52cc0a504b9 0x10b40ae45178a2e 0x146e28d854c94b7)) (q (w 0xa622a6c44f097d 0x148a4ffc0df13fe 0x3242764a5d835a 0x298606b83f294bf) (w 0x15a2531c221052d 0xc3445b4a659202 0xeda45bc3bf0786 0x14640b44a6785c6))) (q (q (w 0x29a6055825c82d3 0x197a535c17504b5 0xb8c4c54a6d85c6 0xf4c04884e49317) (w 0x282c52d44e584e6 0xabc14c4a099412 0x29c639e815c94df 0x29ce38781650d61)) (q (w 0x1c523bdc77b03c1 0x131436a4a758076 0x23431146d5898e 0x5942d84a77812e) (w 0x186404786b28b63 0x1cac0ae4a7794ee 0x1ce639c815c94f3 0x20160ef88050695)))) (q (q (q (w 0x29ee36181650ea1 0xe1447188b707e1 0xc3c18b875e94fb 0xea403a84a8861f) (w 0x238c53e830f05b6 0x1ec2187c38507e2 0xd3a18bc0150092 0x25c12843a98092)) (q (w 0x29fe03c895c8f63 0x10623e1c7c30949 0x24e43d6835f12ce 0x200c3e087950692) (w 0x1c642a5854905c6 0xc740d08a7f0522 0x13e43e1846d0e12 0x1ca437b84c90e5e))) (q (q (w 0x12b4255820d091a 0x1cd425284cd018e 0x57c51c42918e62 0x10f413285150a93) (w 0x1cd43ca85dd097e 0x152e21a87310efa 0xa94160811500d9 0x9d413b8901029e)) (q (w 0x1db42ec84bf04ca 0x15a42d484191272 0x17d41e4854f0032 0x1a0439486f7078a) (w 0x10d43be86e30e6a 0x12d419382db05f6 0x29441af85550e56 0x1cbc2a5857b0692))))))))) (q (q (q (q (q (q (q (q (w 0x1c2438c82e3095a 0x132427c8731063a 0x121a036c4c70e66 0xa8c15289010ec2) (w 0x16ac2b282910b76 0xde4209841907e2 0xd7c03685830f72 0x152c2bd85c50692)) (q (w 0x1cd43408729063a 0x10d4398877d0dc6 0x1c6417184cf095a 0x1ccc26484f90e12) (w 0xb744b8406d898e 0x12b439887350f72 0x104c036838507e2 0x1cbc26684cf0f26))) (q (q (w 0x29fc26387330992 0xe141f88963078a 0x1334267879300da 0x132439784c70e66) (w 0x1e403a8a7c80db 0x1ccc1c284a90e56 0x1a6a148c06d098e 0x7bc0fd815f03ce)) (q (w 0x156c2a382bd0fd6 0xb8c15389390b6a 0x11a420187090c86 0xfc435a85150652) (w 0x1cd403c822307ea 0x1cc437184c90e5e 0x129420982910e32 0x131c39984a9041a)))) (q (q (q (w 0x131c399838b00da 0x7ec2e38a2280db 0x1b411286cc8523 0x13ac1f6883a8a97) (w 0x5943b782bc87db 0x10741f6869b03f6 0x152c25384a90826 0x1cc422786e3086a)) (q (w 0xa8428a86b50e6a 0x1b436684d509a2 0x5943c182bc87db 0x6840d6869b03f6) (w 0x107c262872f08da 0xa8426a83ed0e66 0x1b8c03686cd086a 0xfb628a86b50e62))) (q (q (w 0x152e25f848f0875 0x121a2a7c7950bba 0x14c42e281dd110e 0x107c262872f0a9e) (w 0x1cd422784350e66 0x160e39886e303f6 0x1184209846d0e5d 0x1f04243843b08e6)) (q (w 0x834126854310ca 0x1b436681a1052e 0xfb428a8735089e 0x59439886e303f6) (w 0x12b446245bb8d6a 0x177425f87eb0876 0x14c42e3c795100e 0x5942c185bb03ba))))) (q (q (q (q (w 0x1cc422786e303f6 0x160e28a86b50e6a 0x131439980df1305 0x160c34d8a5d0e5e) (w 0xfb603686cd07da 0x1074399838b11c9 0x29e22c1c45b098a 0xac4131825d031e)) (q (w 0x13ac2918073055e 0x87c2c1872f035a 0x28c408d85e88b07 0x9e443186248b77) (w 0x46c331476f84ca 0x189451880a70bd2 0x1a6c4318a6904ba 0x87c21a87310b06))) (q (q (w 0x1cd437183ed0ede 0x198a3c9c06d0d9a 0x189405380ab0b76 0x1e4c45d8947013a) (w 0xfb42c1869b0ede 0x10d439a86e30e62 0x2392036c06d0d9a 0x19541c5829f08d2)) (q (w 0x7ec16043ed81be 0x9b408d82be8b07 0x88c4ed825c8b77 0x1dbe03a89da8d37) (w 0x217a3c9c0490e11 0x131c39947c38092 0x14f629e85d4910f 0x22ae45587630dd9)))) (q (q (q (w 0x822462c1950411 0x18e0338063032e 0x2552033c2210951 0x1eca0cbc26d1132) (w 0x25d4383420982ae 0x1c9c518892a8f67 0x1b8244cc6230e32 0x1c1a495c7231446)) (q (w 0x25c623589678652 0xaf24bac27912fd 0x157a3cbc4c30f2e 0x12fc245848f06d6) (w 0x15542ab879510ca 0x157e1ec83d5057a 0x6b420c84c70d95 0x11cc2b3846d0b52))) (q (q (w 0x2194245848706d6 0x104c38d86f50aae 0xef4330497f8e42 0xef616081150246) (w 0x157c132882312fe 0x1c6c37a83d507b2 0x1c8c393844f0e32 0xd94239897092ff)) (q (w 0x155c432848b090e 0x1c8c22787210826 0xef44b8c7190e4e 0x25fc3cb82651046) (w 0x1c643938723089e 0x25fe02587e0877b 0x48c09a86610c06 0x6b44a249db822a)))))) (q (q (q (q (q (w 0x131c152899e94d3 0x267c43186ca933f 0x267c52e86ca94ff 0x276c161827704ea) (w 0x1c641de82a112e2 0x1c9c390867f0e36 0x48c4608660877b 0x267e50d810c9183)) (q (w 0x157c3cb4a8181a2 0x1e5e08a88c08abf 0x208c3cb89710581 0x1c6c37a87190abe) (w 0x1c9c391844f086a 0x1e6c25f48c1877a 0x8c00585e68f37 0x7740f082510832))) (q (q (w 0x171427b85470a9e 0x1f82005c1650b9a 0x122c1b28707009a 0x180c3cb86b30016) (w 0x45409181350cc2 0x1bd438c89710586 0x1c8c22784350cfe 0x2e1de86990e4e)) (q (w 0x9e413a8a7f0c45 0x2c13282771046 0x1c9c33f871b1182 0xdac2c8840e8017) (w 0xf541ec8569077b 0x16a41de85668a9f 0xf541ec848f0832 0x21943fe84c3097e)))) (q (q (q (w 0x15542ab85590f2a 0x148a1dec44f057e 0x123e0d6846d09aa 0x13bc13a82a30779) (w 0x1b2c26384190b56 0x1a6438c89db091e 0x2c0fd81ff0402 0x104c33f871b0dea)) (q (w 0x1b8439187210e4e 0xb0c20484c28017 0x12cc48085d4877b 0x130c25f83d5046e) (w 0x2a0432045a9857e 0x454091812d0cc2 0x175615e82c30542 0x208c3d4807711c9))) (q (q (w 0x13cc2ea45e784ca 0x26ec36544f3890e 0x105439284130992 0x20c4330400b8016) (w 0x188c08a8123082b 0x6923f0c975057e 0x276c3cb40238046 0x77401181e08f2f)) (q (w 0x20c61ec891c8047 0x188a460ca470d65 0x4540998123082a 0x19844608640882b) (w 0x77c006816c9183 0x28dc4e4416d83ba 0x5d4526819d123b 0x1c7c20989718fe6))))) (q (q (q (q (w 0x6dc29c4a378016 0x834107898509de 0x111c0af81710fd6 0x157c392844d08a6) (w 0x19fc38d86f5098e 0x1c9c391871f0826 0x2c20b85ab0d66 0x208c16185511022)) (q (w 0x6de38c89db146e 0x57c1ea82130965 0x114c52684c3097e 0xa9415184ef02fa) (w 0x15544088795036e 0x19fc38d82c30aa2 0x1c9c391871f0826 0x208c359871913b6))) (q (q (w 0x15ac2e885ab146e 0x5aa0dbc00b082e 0x1fac12782138022 0x83c15f85511022) (w 0x6dc10089010546 0x1c6c20b85ab0a52 0x1c9c391800b0cfe 0x1acc38c89db03ae)) (q (w 0x1b2c2648a371046 0x11c42f58966836f 0x57c16e81dd0342 0x1c7c2098447088a) (w 0x111639187190016 0x13ba2b5c1bd0ec1 0x9bc13b816d0346 0x1114226855f04ea)))) (q (q (q (w 0x19fc38d86f50f42 0x7ec36587270e32 0x1c8439181b70d32 0x2c20b85ab0a52) (w 0x4b413788c08bd7 0xb0415e81150246 0x1c9c38c85eb0aa2 0x1c8c0db869903f6)) (q (w 0x170c1de848a8bd7 0x14c43d087950aa2 0x29340af828703ba 0x13bc0be827708a6) (w 0x16ac2f582a50546 0x104c33f871b082e 0x1c9c38c800b0e3e 0x6dc34c81fb0d96))) (q (q (w 0x6de36584c90e46 0x11122f5c413091d 0x1c6c37a855f089a 0x1a643d087270e32) (w 0x1c8c0db87210bd6 0x57c0be8a4c888b 0x157e296802309de 0x57c11b8871088d)) (q (w 0x8e29680230abe 0x6ec279897903b9 0x1e542228023038a 0x19fc38d82c30aaa) (w 0xa0c393871f0826 0x105c2d58719082a 0x1c842f586990016 0x2e3d08723036e))))))) (q (q (q (q (q (q (w 0x8e13c88630c45 0x2c20bc2651046 0x1752005c1b70e4e 0x2c2a88417882e) (w 0x2e38c81b70e4e 0x2c0fd848f0d31 0x6dc39184130e42 0x11164dd87248017)) (q (w 0x2c0db8413098a 0x48c09688c08017 0xa8c49741b7822a 0x7ec16087d3054a) (w 0x111c51d8a4c891f 0x9c413484ee8a5b 0x9c6024866084d3 0x111c526819d1471))) (q (q (w 0x2e00586e08abf 0xa9c19b83d507f9 0xb8416080150822 0x172c3b2855b0ffa) (w 0x1f9c24588450b9a 0x1b2c194870706ca 0x11b423581ad063a 0x113c38d86f508e6)) (q (w 0x15222d5c71913b6 0x1db4161843b04ca 0x121c2e685c30ab6 0x1c9c227800b0b56) (w 0x25c438f871913b6 0x175425687988a93 0x1b2c39285e7119a 0x152439084c9098a)))) (q (q (q (w 0x25c438f844f0e32 0x122a2a4c6e10e4e 0x1c1c1b28765080e 0xc742d5871f0652) (w 0x1544422847308d6 0x276c161855710ca 0x17e2203c7210e32 0xdbc3838603009e)) (q (w 0x12242d5c35b06ca 0x155c4328721080e 0x101e38c89db0586 0x111626284450d95) (w 0x208c20385e78992 0x101e37085490e4e 0x1c7a011c2650045 0x1d942af848b086e))) (q (q (w 0x774383815f06ca 0x11ac0d0831d0652 0x10de42287a108da 0x8642af81730a71) (w 0x133449584a70e3e 0x1c9421b847308f6 0x8663938719098e 0x10de34c84370e31)) (q (w 0x7842a4c0350bf1 0xd942af870702be 0x24ac244871f06b6 0x155c432843708e6) (w 0x1a6412481b70582 0x157e3d087270e32 0x57c0b28a4d0e3d 0x6840d781dd02a2))))) (q (q (q (q (w 0x13640d7c69908da 0x1acc36584c70e4a 0x2424491860289b3 0x1c1c518835b06de) (w 0x11343b284c30916 0x111c0cc819f05ba 0xd438f8a4d0896 0x7740ef815f02ca)) (q (w 0x11ac0d081ab063a 0x1e84393871908da 0x27840ee45eb908a 0x1c7c226844702be) (w 0x135449584870f33 0x219426c85eb08e6 0xaf42aa85570f2a 0x1b842af86b31046))) (q (q (w 0x101c34c87a10e4e 0x157e081866089b3 0x984311808b0142 0x156c3e9826504f2) (w 0x8640ee85cd02be 0x1dcc3938289050e 0x1c6412481b70f42 0x156c01185d48433)) (q (w 0x1c6421b80238b9a 0x3bc38344378e4e 0x1c6424483651183 0x10dc23984d30046) (w 0x1c6434c82190d96 0x1f8c16d40238e4e 0x57c0b283810e3e 0x133439287eb094a)))) (q (q (q (w 0x6bc263828508f2 0x1c9c34c871d0d96 0x13cc1488798835f 0x1e5443285eb08e6) (w 0x10542ea85550aae 0x8c3598823035e 0x1e8440884d90542 0x1c6420386990dc2)) (q (w 0xca44d240238e4e 0x1c1c3118863035f 0xb0c1b2826504f2 0x1c6412481b70fce) (w 0x20ba10cc5510e4e 0x19043118291819e 0x48c09681330cc2 0x86441187d3022a))) (q (q (w 0x1a6437080230aa2 0x8e3908719080e 0x1c7c22781650875 0x8e2f380228433) (w 0x13aa203c4c90d95 0x10de10f894700e6 0xd6c1b288d70e0d 0x9dc152816889b3)) (q (w 0x156c16182c104ea 0x4c26c848b0b9a 0x113c49c843b05ba 0x131c392841b0e3e) (w 0x276c005867f0e36 0x5d421b41698d32 0x57c50485be886f 0x113c531843b0562)))))) (q (q (q (q (q (w 0x6b421b871f083e 0x1c6439381690d96 0x1c843b6800b0492 0xf143d541698d32) (w 0xd5c027860289e7 0x1c7a2f3c35b06de 0x16ac20d848b089e 0x1eca2f5c4c70e4a)) (q (w 0x20ec2b0831d0652 0xfe42288473105a 0x122c244840f07f6 0x10d453485ab0c82) (w 0x1b2c38d86f5083e 0x17ae38c87270bd6 0xf641b583650f45 0x130c2458013072a))) (q (q (w 0x113c49c843b097e 0x1ff42f5841b0e3e 0x155c2ac879510ca 0x208c4ed82c30aaa) (w 0x1a640b487190e4e 0x8c370800b0e36 0x5a6390876d108a 0x1f2210cc41b0431)) (q (w 0x251c03b8395904e 0x136438382ed11ce 0x17ae20f871d06ca 0x14a42de856b02d9) (w 0xf5419b85690ace 0x1044207845308a2 0x21943fe848b0912 0xb0a2b5c5570ab2)))) (q (q (q (w 0x17ac44c856b132a 0x107c26384350d96 0x1c8438d86f50e4a 0x1c6412481b70e4e) (w 0xb9c05082708ad7 0x15bc1ec81df04c2 0x123c208828704ca 0x156c3fe82c10586)) (q (w 0x226424585cd0b96 0x1c9c33f871b09b2 0xb7438c8249036e 0x17a404e8a3084e3) (w 0x1b2c46385bf04ca 0x10ec009815f04e2 0x106c38f844f1272 0x2c12481b70ad6))) (q (q (w 0x1c64390876d0f42 0x31446041b78e4e 0x21e40ee800d05d2 0x15843b081c5037a) (w 0xcdc2b3882d0b7a 0x103c22883d507ee 0x1bd424584890822 0x1c8442287a10e36)) (q (w 0x1c1a138c415086a 0x9c41b284d90fda 0x155c2ac88650ffa 0x107c26386cb0baa) (w 0x1c64390871d0e4a 0x1acc41182190e4e 0x2c0b48727036e 0x1c843b680230dc2))))) (q (q (q (q (w 0x9f44fc853882d3 0x12b43b741b784f6 0x1e540db85f50982 0x16fc13282c30aaa) (w 0x10742108175118e 0x1b8420a87270046 0x202c0b641b78e32 0x1184229845107aa)) (q (w 0x1224245841108ea 0x155c2ac88650ffa 0x5b44ca85d482db 0x10d438d86f51132) (w 0x1c6420a8727083a 0x116c26486cb0492 0x78401a835682db 0x157a10cc15f0886))) (q (q (w 0x22c2d180c701ba 0xd943838219118e 0x6dc34c816d06b6 0x10843d087730442) (w 0x1054011845b083a 0x1b840b484c90d96 0xe2c44e416d8e32 0x108420783f70433)) (q (w 0x9c626486cb08b6 0x1e2417680df13b9 0x1c1c30185e7009e 0x1c74138836506de) (w 0x1c6422d841d0842 0x168a138c4c90d96 0x9c4210822501be 0x208c16185590ffa)))) (q (q (q (w 0x1324365841502da 0x5a422d86e10e32 0x1cc2d141698046 0xb04152851c82db) (w 0x208c13a82770f2e 0x122c243836b077a 0x1c9420d871f089e 0x1b8433f871b098e)) (q (w 0x17642e185510046 0x1c84393871902d2 0x9c420b86ca84e3 0x154437087190e4e) (w 0xef6203827182d2 0x1ea40db822102d9 0xef42ea82651046 0x5a42a886e10e32))) (q (q (w 0x8c138845b0842 0x5a6025810e8047 0x113c49c8a410875 0x57c4db870682db) (w 0x2c49c843b05c2 0xcdc23b41b7889e 0x13340d4883e84e3 0x8344c284a70a72)) (q (w 0x111c0af81710fd6 0xf641388485089a 0x1ff4207841107aa 0x155c2ac881110ca) (w 0x1c8438d86f50aa2 0x1a92170c71913b6 0xa9c32083bd8806 0x1c942d582e1057e)))))))) (q (q (q (q (q (q (q (w 0x25c43598823098e 0x1c644ed872703fe 0x1b840fd86990e42 0xf5413842e18046) (w 0x130c294854e880f 0x1e5443287fd02da 0x15542ab85590eda 0x5b220ac44f0aa2)) (q (w 0x1764273876d0a4a 0x105415f85a90546 0x113c10081fb03fe 0x105e2a78410882b) (w 0x16cc3b687fd0b86 0x2404273852502da 0x7ec0ff841504ea 0x101c207416d8402))) (q (q (w 0x1ff40db84c3090a 0x15643b6879510ca 0x1bd42a885550aae 0x105a203c44f0e36) (w 0x178448088650ffa 0xafc2d482a30bbe 0x16ac0b6826f080e 0xb8438f844f098e)) (q (w 0x2c33f871b0dea 0x80c30181ff03de 0x1c644ed87270e42 0x1b8401181fb0d32) (w 0x1056263872485c3 0x16ac20344178836 0x80c30181ff03de 0x7ec34c89db0e4e)))) (q (q (q (w 0x105c38f86e10046 0x11d6390871905c2 0x1044009836505cd 0x153c49c843b036e) (w 0x1db443287fd0ade 0x17642ef85e11202 0x11d415f85a90546 0x2c33f871b0dea)) (q (w 0x276c101860303de 0x1b8401181fb0d32 0x1c7c2638727089e 0x1c8438c82e1082e) (w 0x9bc2d5816c8027 0x105c38f84c70026 0x19fc38d86f505c2 0x276c39387210016))) (q (q (w 0x8c0fd86990e32 0x101c3f0400b8dc2 0x5bc1b2871f1046 0x13c29c870702e2) (w 0x7a415082b1055e 0x1b2c0d6852303ce 0x1c9c38c89db0016 0x7ec34c81ff03de)) (q (w 0x1b8401182030c06 0x4e264800b8e42 0x862011c00b088a 0xe2c0b6c0df11f6) (w 0x108400986cb044a 0x2e005845b0046 0x1c8a009c31d13d9 0xc9c237400b8016))))) (q (q (q (q (w 0x6de0af82528047 0x138a170c03503d5 0x12b443842e78126 0x105e2648720880f) (w 0x230a222c36b14c9 0x11d60818511050a 0x93223bc52509cd 0xddc1aa448f82be)) (q (w 0xd943d243778ed2 0x14962e884b289b3 0x19820d1c1a303b9 0x1f6c0ef452994ee) (w 0x157e20d8a008a9f 0x15ae0e481d108dd 0x1b2a2b7c1751239 0x88c4a94417882e))) (q (q (w 0x16ae0b78a388b53 0x18da2dec26f057d 0x14ec10a45cb84de 0x174640f87b08a77) (w 0x33600285090199 0x142608387db03c5 0xeda2eac7750209 0xb22f3c2c50592)) (q (w 0x7ac01645eb835a 0xd40af81d90beb 0x51c29d460383de 0x1dcc1e289be8a77) (w 0x25c48989348c47 0xab628d82ac8cff 0x33228dc2e31105 0x23e234cc03f008a)))) (q (q (q (w 0xd8616f83cb06c2 0x1ace2888807036d 0x1832383c3cd0819 0x1c6e509860106ca) (w 0x226a38ec53f049d 0x7a23b0c26d0122 0x28f432b4789840a 0x1f1417286188f2f)) (q (w 0x1f14456861c85cb 0x29dc04886148f33 0x12408347a3875a 0x7aa3d9c08f0f53) (w 0x16523edc20702de 0x21743a247e1941a 0x202e1fb86168fdb 0x208e38884c50e29))) (q (q (w 0x572417c4c50eb1 0x119c4c6485d8e8a 0x21c60fd893088cf 0x17f244cc4c50ddd) (w 0x1cf2456c6df0076 0x13143a548c1898a 0x239e17188c38e9e 0x167600a859d1231)) (q (w 0x1f4a47dc1fb13e5 0xab2484c0150ffe 0x244e11781bb0302 0x24761fd83f90ad1) (w 0x1c82491c3f7081d 0x1dec21e492b898a 0x59419289e4887b 0xf34137898e864b)))))) (q (q (q (q (q (w 0x24be1ad87aa8ef7 0x10ae21584270979 0xb0c0af826504c1 0x20543d8426183c2) (w 0x205609182c3097b 0x1c5207dc02f01f5 0xadc07d4931898e 0x15062a0825281f7)) (q (w 0x254e09681350be5 0x259e42285871315 0x130a4bcc1651489 0x10fa4c6c26f079a) (w 0x172c328499585c6 0x1ac413787168b97 0x24941378a56936f 0x263e096898e9377))) (q (q (w 0x26fe15b82b50ba5 0x1a2439f87010f79 0x276e0c880c28f7b 0x1baa4f0c1190c75) (w 0x131c36248999132 0x28360e4815c93f3 0x284e2e984c914e1 0x1b5436c84c90ea9)) (q (w 0x24ae4958724946f 0x28e636484c90e21 0x1b4c36b854d0db5 0x1b6c26487569477) (w 0x19ac2648658947b 0x1aac26486bc9483 0x1b240248658948b 0x299608c88fe94c7)))) (q (q (q (w 0x1efe0d084730f7d 0x29fe091811d0c39 0x2a0609181330c29 0x57215ac2b513f9) (w 0xd943d74a838e82 0x1d323d9c7b30f5f 0x1ecc3bc8a8585c6 0xf7438b47b38092)) (q (w 0xf7436d4a878c42 0x1b1426486ea9513 0x181e303815c9517 0x186a546c44f0dd1) (w 0xd943c24a899512 0x2a3e206840f150e 0x2a463a984c90dad 0x1ece1e7811d0f65))) (q (q (w 0x2a4e36984c90e95 0xf02221c4430785 0x26842518a9590ce 0x2a5e21a890305e2) (w 0x183a54cc35b1019 0x26d254dc71506ce 0x268454a4a9d8092 0x219c4d84a9585e2)) (q (w 0x219e21a82f11342 0x285a4d0c4351529 0xf024d8c59506ce 0x237436b4a1785e2) (w 0xf0c18683e491bb 0x10e42ca43e5877e 0x122a21cc3650822 0x2a56227836f03fa))))) (q (q (q (q (w 0x77a250c1fd0941 0x191c0ae47ef8fde 0x17cc1b7864c953f 0x2a8e06d86969543) (w 0x22aa53aca750c1d 0x10bc18748ab83ae 0xa4609b8290861f 0x26fa3d1c2490f45)) (q (w 0x1d43c349bf8566 0xfb611283ec8f0f 0x16e211dc23f0475 0x10a413845b9884e) (w 0x19ce215867284e3 0x235a552c3670695 0x29b43344aa785ba 0x2aa616e888894db))) (q (q (w 0x183c555c4c70bf5 0x2abe3e48714955b 0x18bc558c4c70c35 0x18ac264861a9567) (w 0x2ade2e486ca956b 0x18aa2f3c5e70de9 0x1b32390c72107a6 0x2682365c6cb079a)) (q (w 0x24c4364486790ce 0x295c1e68a789263 0x289432c49a18a72 0x174c263885c944b) (w 0x221e44386cc8ba7 0x1b5a53cc0351111 0x2aee3ac8ab9898e 0x1d6c39183cd0e61)))) (q (q (q (w 0x2afe26386da957b 0x10543654ac18eba 0x10564438ac1079a 0x1c82561c6cb0db5) (w 0x2ade55b8a3d0992 0x1b34562c4c90e5d 0x19ce3ca8672958f 0x2ac25483a507c9)) (q (w 0x2b261c485f70446 0x17a2565c0ab1071 0x2a0432d4acd84f2 0x4c42fe4acf94fe) (w 0x1a407980648263 0x77447d81e280cb 0x1f4c54684c281e7 0x16842cc855b0f2a))) (q (q (w 0x4cc30d48fb8822 0x22f44634ad18d8a 0x2ac45f48c78442 0x22ec4a34ad3843e) (w 0x242a45dc09d10c6 0x1f4131490b8096 0x22f645e894695ab 0x1dba56bc04b0281)) (q (w 0x1b7a56cc78709a2 0x168c37087b3114a 0x87c055807300ee 0xb430e80a70cb6) (w 0xca444988e08f67 0x1b7c06f85a30532 0x87c56986e10872 0x1ecc463841f0dde))))))) (q (q (q (q (q (q (w 0x18741ee86e9089e 0x364159899e8873 0x49c567863b0f67 0x49e30e8439022a) (w 0x49a21cc2b3132d 0x9e42f841279176 0x231e22785e90942 0x18a4304827911f5)) (q (w 0x1dc44e4609918e 0x66c03448c787ee 0x96409f88c50502 0x57c1ad88c70226) (w 0x1e843fe81dd0822 0x21e42a88559006a 0xacc30482c1106e 0xa640d581a10542))) (q (q (w 0x87c2d1829f14de 0x37c016812703f6 0x4fc5698a30827f 0x2b3c3d98612827f) (w 0x4fc08a812d0266 0x6844e94127824e 0x66e14f8299027f 0x49a304c2e31221)) (q (w 0x23043a241279176 0xfdc2cf83f09183 0x1e0c16048c5803e 0x231445d862c8f07) (w 0x49c37689970542 0x1a44245412781be 0x22ee26386ee8d23 0xfdc2018855106d)))) (q (q (q (w 0x231e54e870e918b 0x2a098c1310c39 0x17f425083cd0462 0x1bba47dc0a7009a) (w 0x1e9413284c71236 0x1b7c09d83650c3a 0x29c08988fb00ae 0x113c362802d0d2e)) (q (w 0x1874052883891f7 0xf141e683dd0016 0x1bac19a86ee814b 0x1bba41cc4c9098e) (w 0xc7426383f50716 0x20e44f986df136a 0x1b1401688fb014a 0x3ec15a80f8814b))) (q (q (w 0x1b9c00b8019080a 0xbc15b80f6802f 0x2f413d827d02ba 0x46431d8087002e) (w 0x2b3c090865b013a 0x1ba405281150d2e 0x2a00bc1270dce 0xbe1e283cd0bee)) (q (w 0x1882052c91b1559 0x44c052804d0276 0x9e41b280a7021a 0x17a4250869104ca) (w 0x25ea052c44f03f6 0xbc0058ab3070e 0x2941e283cd07ba 0x2acc19a8ab4814b))))) (q (q (q (q (w 0x6bc51b40bd8c42 0x3ee3eb80f7883e 0x247c18d80b900d1 0x1fc00c81790326) (w 0xe2c4ee825f05f2 0x1c544688a7d0446 0x180426484c70e22 0x3ec02c86c90e1a)) (q (w 0xd6c1b280bd013a 0x1284348826504f2 0x29422781fb0bd2 0x2b2c00540a5805a) (w 0x29605283c5079a 0xe2c1f8802f1189 0x29436984c70e9e 0xb400b81fb024e))) (q (q (w 0x1a5c1de8a24805f 0x48c34b8633014b 0x5c0178115025a 0xefc0054017824e) (w 0x1b7a017c3c5079a 0xd6c1b282dd11ae 0x104c256889f0f72 0x1bac37784ab0952)) (q (w 0x1ec01784c9098e 0x113c362807900e6 0x278432d40bd8dd2 0x2f406d80d501f7) (w 0x12b455387b8817b 0x12ac2548413083a 0x19cc2aa40f781ee 0xa9c4b782c107f2)))) (q (q (q (w 0x1b24379863f098e 0x113c03c807b01ee 0xd941b5836d01aa 0x7ec227869106b6) (w 0x19a418e88c681ef 0x1ec06d88e10f92 0x7ec07b8a93118a 0x1ec01740f7805a)) (q (w 0x5c05e80f700e6 0x35431940f7824e 0x3dc096812301b6 0x5e0938017017a) (w 0x12a405ec4cf07e1 0x46611180f78716 0x48636b84c70eb2 0xa9c409826504b9))) (q (q (w 0x354254864d095a 0x1ec01784c70eb2 0x1bb4090807900e6 0x49e00b81270dae) (w 0x48c3268a470cd9 0x49c0bcc115025a 0x251a00bc0170dda 0x87c14f41278156)) (q (w 0x57212fc1ad0327 0x1dc219894702de 0x18ba15ac8e5119a 0x7c17cc62b098a) (w 0x27403b889d07ee 0x9641328950866b 0x22641e6821f066a 0x24ac460815d02de)))))) (q (q (q (q (w 0x107415082b1056a 0x87c12f899714de 0x131c08c86ee84b3 0x16a451b43358d8a) (w 0x213c4984405883a 0xfdc2068595108a 0xfd41f8831d0652 0x24a2339c07d0446)) (q (w 0x13c2398aad06de 0x238417b846b07ee 0x24423ebc41f0652 0xd94171869d1266) (w 0x231626386c89073 0x107c3eb88391261 0x101433980f70faf 0x113c12c800b079a))) (q (q (w 0x57415a88c081ef 0x29bc20e82b102de 0x87c12f8997128e 0xca445742598156) (w 0x9641c3840507ea 0xad43a744058156 0x10743a582b1098a 0x87c12f899714de)) (q (w 0x131c08c874e8ce7 0x101407b86730da6 0x104c3c540f7802e 0x12ac256815f04ca) (w 0x466254826304ba 0x101651b87d70015 0xca43e484d308d5 0x107c51b8405115e)))) (w 0x466017844f0232 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1787965338231586822),(4,1188999232510689289),(5,1753174),(9,12323339334091253866510),(10,12987016787981905813536),(11,1035928531287089249),(13,954875282531164297),(14,12215115830),(15,4464548965583463874585),(17,129758144340138),(22,1425454),(23,945838393240854617),(28,34155069322960886986653713),(49,62870562861605474578579596),(50,62871116281940435107168392),(51,1099011913835569335),(54,843872),(82,6863013042123229577246),(94,16443392154),(98,55497419007051623021921723318199173186),(102,19949415999091713996046342),(117,212523165492200682788326650029407069528578917757329434),(118,14429634649),(119,15772385487),(121,91281500151093737711550502),(123,69519986829793025894129696),(125,711654509541589025),(128,1967611635298214628990811881299983),(132,1094503917571096746),(140,2564871565927498273302229161497638444567633952),(144,102266863566960),(147,118210050842790),(152,684626314707599393),(159,57128054056024804384047118),(167,14905419600110310195234),(180,788217906391629969),(181,10847144907794660253702),(182,133604757168306),(187,1040455772025569454),(188,824220310970048545),(193,222109201236019),(201,102816619511962),(203,279794095952431733781381193750),(205,463043377573595008880301309966),(209,11142099159290017587238),(210,10994736881380184383498),(215,1058470171139063982),(217,1053944579131490446),(219,1396207697397170198),(224,1360181098931675150),(225,720663362091008142),(230,1589806406348177440),(251,13577348635934796931113),(260,12416557208),(265,10847144907794660253719),(266,1378164162030895155),(268,16309256379),(270,1058472916629209118),(280,968387729674125455),(281,29319845686869884500394006),(285,103916131229846),(300,8486470650642897952922),(303,1058448729051619482),(304,6491118844266153468700924303376398),(308,123617129618052973334986786),(312,32947139713123221101887532),(319,12416630957),(328,10671595673),(342,247606446115881701997610811420),(346,73450582312183786793984172),(359,14794739153262386675778),(363,14564376781),(368,96768768655375),(370,100065759207481),(371,117570471175457090184601610),(372,12027736550504451858438),(378,1657439569421598768),(379,1035945575932575886),(380,133056611680280),(389,1026934528051200142),(391,133606300901530),(395,279803768724178316658479456278),(400,1486246156249423882),(401,14765646029),(402,255041945181199821217651351566),(407,13245271208861257801798),(410,102266863566912),(412,6774587275089417742384949163737111),(413,8523422700980246069390),(414,1026942225639629000),(418,1067478470241165512),(424,14094164061),(428,8523422700980582056135),(432,3579060206902842753046),(440,1026937277300465809),(443,995409330659524750),(445,185825116192851),(447,133605831139541),(458,1058471270852190408),(459,532377691032703401500782886926),(462,1094503917571219669),(463,8523413693780991590574),(465,8523422700980447428758),(468,12322780866295170981919),(469,2941263),(477,1094493471136932041),(478,1990813),(495,1026940026482163865),(497,133603213525146),(498,968390482211307670),(502,133606434889911),(510,30226576963107594317611036),(515,1693488165703065656),(522,133055269781593),(523,128657223270486),(524,194621209395299),(526,15705358563),(527,16242229475),(528,16242262243),(530,16443400371),(533,206716307021912),(539,1058472918575931567),(540,102816619405466),(542,31435871654537908059422734),(545,8523418197380820164758),(546,153824247165813226898073070772647151149090),(554,2271889873848535090615370251567138),(555,13282196222757367775272),(556,15638003880),(558,12618036865563303231567),(562,1040450275608510671),(563,130305953980587),(570,151046518514938761147261861910),(571,10884029392041627942946),(575,130307833036972),(576,12618099930801560543254),(583,1396207697464320050),(586,93696068076206599713513494),(592,34155991763778151293124625),(601,1675403390463148084),(604,134706416484532),(605,111225640025567413313937456),(606,11843201539279130247199),(613,224308023345210),(620,299615645461932311582263738393),(625,1751936541212622854),(626,4464580488031405129753),(627,14315123789751604543522),(628,282280554242613596177798856738),(629,1058448728716075162),(630,1842008533760032774),(631,15089887040847405711394),(632,1508763056686546982),(633,12987485162342346924063),(634,3514655),(635,3547439),(636,134706483552362),(637,3350793),(638,3481873),(639,3514641),(640,1445681871819456526),(641,3350805),(642,3514649),(643,3547417),(644,14206428078128464511811598),(645,3416349),(646,3547423),(650,12214599737),(651,111526358554691710335696904),(652,14499591230488700059682),(653,108202661326189092844003375),(654,269902968788123804504984715298),(655,14499591248083033849922),(656,217710953578554),(657,12617998506),(658,1801504180029521972),(660,7896026205551489368087),(661,3186987),(662,1040455770481934478),(663,1058448728514674830),(665,3481903),(667,1950085030084919310),(668,963869287847886934),(669,34456821090472030252384262),(670,3055923),(671,2892087),(672,16624574905800796888285198),(675,3547447),(676,129206576603151),(677,931039112868091513011654033446),(678,13872496542763753201720),(679,1292559484488859662),(685,3547457),(686,13097638680886774136866),(687,8966176092743230144678),(688,3187015),(689,100957481266335730660638790),(690,3252579),(691,14942313105852063088706),(692,15052993570294320398402),(693,129206173704365),(695,127005942538415),(696,3187019),(699,3318099),(700,1860102650487038022),(702,24181431311140196295327758),(703,3514703),(705,11806425149670160719904),(707,3383639),(708,3449175),(710,133605831098555),(712,500915750973232424705161973518060919259202),(713,11806208973589243494429),(715,14765711547),(718,34156139369260889183739936),(719,126457998663854),(721,1053945129088696474),(722,128657021952174),(723,34156139261156903793066016),(724,16309305527),(725,101167352111273),(726,299615645646426784365235789894),(727,14765211723),(728,31435871654542306642878486),(732,297137347494716228791800496162),(733,11806208974138932191257),(734,11806461178467179749408),(735,1094477526137757862),(736,4464634531228745654297),(739,8539496118570289373311757392994342),(740,837753099548024890),(741,819740898450939932),(743,3383667),(744,10588822942266880737311),(745,1089973376486047912),(746,1445673074652561422),(747,23879015370781403396653070),(749,11142297321521979711530),(750,3449191),(754,846779546229530781),(755,188030850195478),(756,299615645461891771489036132384),(757,129205167022126),(758,127000640020519),(759,128656954998938),(762,96768164479022),(763,133605160050871),(764,129206576603278),(769,3288653839),(771,810742502202146832),(772,255044967790932805512935850016),(779,36574286124867380446691360),(785,1292652396577259552),(810,16309108923),(831,26296202859679909463449626),(840,34155991763778153507848224),(843,100616052662426),(844,195614475623089176797392363535),(845,134156727550135),(846,34156139369260888915304480),(847,12987052816778589241376),(848,15772278877),(849,117269494144196338226946082),(850,16309256349),(857,1292624905967648790),(869,963872582959571002),(874,15704998003),(899,12987052816778924843040),(909,113259362132049),(910,1589801458478759958),(912,8634040080387332194393),(924,1035926881885814886),(943,133605160050886),(944,26296534923593984359268377),(945,95667176218673),(946,12322934001327489499206),(947,125359158403281),(948,113813011112078),(949,11142049619144025038865),(950,3383655),(951,16376553623),(952,1445712111812001830),(953,3383583),(954,2629919),(955,1445673074652561430),(956,26599578080260235488075790),(957,299610809352780439751368302624),(958,126451421356128),(959,126454038577241),(960,69518842983037269615321177),(961,19647258394225192691089440),(962,10201464921),(963,12617998487),(964,788225053955334286),(966,127008023109787),(967,2941215),(968,1292568830941724704),(969,927794302950825999),(970,3449209),(971,7600878300365559554063),(972,10201014327),(973,36574286196933771651383344),(974,1094503917638443206),(975,1445681871819423758),(976,3383599),(977,711652309847171095),(978,299615645461932312132019552281),(979,36574286124865180886564896),(980,10551893420373096783894),(981,12986944725439260139551),(982,13872496542763753201752),(983,10588940058399395668000),(984,11437373169657520111647),(985,102815075917981),(986,13872496536165005320217),(987,36573843430029008950460454),(988,36574286196931022469922886),(989,103366643802285),(990,33853022344527157685223464),(991,71635164107590728847581198),(992,3481959),(993,23878056036510077672480790),(994,83567246254135),(995,14765670559),(996,129207381934287),(997,1040456873416392902),(998,133605428486346),(999,73450914556265487358607560),(1000,122105197422654854925770786),(1001,11806425149669892284448),(1002,8560329705972183711912),(1004,133603012305049),(1005,824254950418817166),(1006,8966158066798841749654),(1007,702623118883528763),(1008,1589827849979445286),(1009,127008761258150),(1010,927841585306673206),(1011,1020099166546597742856454406176),(1012,968374535870169230),(1013,11437526296992653131814),(1014,15369650290),(1015,14508844018487257410519054),(1016,914316493377355804),(1017,1044962122311065775),(1018,103914385440826),(1019,827009236169709322316370542671),(1020,932341340871843994),(1021,115462278439071),(1022,3514721),(1023,2892097),(1024,29319845686888028321480733),(1025,3481935),(1026,24181431311148993462222862),(1027,3449143),(1028,1837526927184322570),(1029,66797616168244988608970784),(1030,1040449725382910154),(1031,13893214362),(1032,3383607),(1033,36574286084320138514333728),(1034,240186664156269352916145717279),(1035,1292563883072208918),(1036,2810143),(1037,26599578080272879938953242),(1038,3088727),(1039,2547999),(1040,26599578134329822517215302),(1041,133056612122702),(1042,1040432131183337622),(1043,15302631624),(1044,117659958714422),(1045,2892119),(1046,14315123807345938333762),(1047,16241262699),(1048,12987052816778052313120),(1049,133606032556210),(1050,16309330098),(1051,29319845722916825407553568),(1053,1062978718233223343),(1054,932341340804694166),(1055,1094504467595583658),(1056,19647258394225192422604814),(1057,14429716639),(1058,3383631),(1059,2892111),(1060,29319698112943135964528654),(1061,2941271),(1062,2744607),(1063,100949475365906288218857546),(1064,1044962120432017583),(1065,1040432130981970062),(1066,8486340029205837258813),(1067,8929061886975671803965),(1068,13208413754460270542886),(1069,19647110820264355939139598),(1070,1089970077414260850),(1071,14508844000472858901004302),(1072,102816686727318),(1073,102816686727321),(1074,3481969),(1075,127008761372879),(1076,103366643761203),(1077,87971601817750),(1078,102816753819802),(1079,247607957051759260403119505414),(1080,111225344855148633803726895),(1081,13872496542212319518776),(1082,6862832853051513225232),(1083,13872496542762679066649),(1084,19647258394225192691040270),(1085,15772434639),(1086,120960373448863),(1087,13872496542762075086873),(1088,927825091356991543),(1089,13208332681418425950255),(1090,102816283967647),(1091,16241868896),(1092,129206509420686),(1093,11806461178466844147744),(1094,13872496541113814548536),(1095,1508768004556062768),(1096,711635265403674654),(1097,1058470172078719165),(1098,125358420082888),(1099,14430060731),(1100,16242262080),(1101,19647258430258388293386262),(1102,14765670587),(1103,36574286156395326617550880),(1104,842269349196808334),(1105,96218677321870),(1106,129206710821018),(1107,1693481561116835896),(1108,95667175825457),(1109,9664077871),(1110,927820692370874383),(1111,1035946125889749142),(1112,972895730905194646),(1113,133605092835482),(1114,1044962121573064870),(1115,8412710711340798935190),(1116,8412710711340798976150),(1117,16240869435),(1118,8486344547653972770966),(1119,1035928531555958934),(1120,16242262245),(1121,133056612319334),(1122,113262180851790),(1124,1094477526070542490),(1125,12987016787981636993041),(1126,1099011914909311159),(1127,133605160050838),(1128,15772262554),(1129,1288108110657085466),(1130,133605831123098),(1131,129206576603334),(1132,12986944727638752886809),(1133,118211594494102),(1134,118211661480048),(1135,26599578134303431016529942),(1136,1802442),(1137,14094540954),(1138,1094498968359362743),(1139,8929278100437903990855),(1140,127007620407462),(1141,1099011915513651410),(1142,1053963273178300620),(1143,16926990841650492131688462),(1144,103366643826847),(1145,8670992143371883397274),(1146,34155733486843123370377230),(1147,1544788004408262688),(1148,29319698144468883111936022),(1150,29319698112917294823981070),(1151,10551803340134145040406),(1152,123616834470152191827386402),(1153,1040449725517127830),(1154,1094490172064940138),(1155,15772434637),(1156,279803768724178326555694850080),(1157,788217356233130129),(1158,102816485294234),(1159,87971601817742),(1160,29319698112943136233275424),(1161,247606446115904219445924741148),(1162,16926990841650492131721238),(1163,29319698112917294823981078),(1164,13577312604388730871887),(1165,133603012305055),(1166,123314123386407213708361757),(1168,55917283791708376690819104),(1169,1585388571379499040),(1170,819754099772031030),(1171,29319661219450040407744537),(1173,133056612188246),(1174,34156139369260888311283782),(1175,12987449133545864831007),(1178,10551929453568162258970),(1179,289712427268365160154757873716),(1180,13208413754460270772294),(1181,1040457423172321486),(1182,29319845722928921377816598),(1183,103366643826845),(1184,10551893412126692425745),(1185,133605428494551),(1186,12550750365),(1187,102816619479190),(1188,1508759207657734176),(1189,29319845686895725909377038),(1190,11437373169657520209951),(1191,1058449279075868826),(1192,36573843362462369485094944),(1193,702640713217089569),(1194,96718234826095207838384153),(1195,1292568831210225696),(1196,1445708812606111776),(1197,120959836577951),(1198,133605831139506),(1199,10671562894),(1200,127243907144476693860114454),(1201,118761685926043),(1202,1445708812874612768),(1203,68623707732133345900019043124610875426),(1204,14765604891),(1205,14764630091),(1206,34155991687204313848217632),(1208,127008761110703),(1209,827042477460455760500823244872),(1210,11806461196059701379097),(1211,127558852821031),(1212,108202698242195238399959087),(1214,2744641),(1215,96218006151313),(1216,1040455772025569327),(1217,133603280773274),(1218,133605830860978),(1219,1504253408134668358),(1220,1012735900393213761054998544407),(1221,465561775529117575319551556915063255744546),(1222,113643491624268673533354039),(1223,29319845722916825407619101),(1224,1040456873080971463),(1225,121508585685146),(1226,13208332681419566997542),(1227,103366643867802),(1228,1094478076094898330),(1229,12654903332112488210463),(1230,103366643761311),(1231,846779545021571226),(1232,963869287847886937),(1233,129207180632271),(1234,1058470170803519662),(1235,134705946730703),(1236,1026931779137937562),(1237,127008090284239),(1238,1062970472500002995),(1239,10551929453568162258958),(1240,13023838208638473871374),(1241,134156727894231),(1242,34155733468823776722681870),(1243,927841584031473721),(1244,36574175471422335722389542),(1245,6715425585332478287929),(1246,1040428282691272873),(1247,103915124400186),(1248,125358420066458),(1249,571996609764109550677930729494),(1250,14429708430),(1251,2028404386888390116774549011906566),(1252,1040432681274695830),(1253,118210050654367),(1254,1040455773166624934),(1255,129207784562858),(1256,1445686270402904102),(1258,14161272974),(1259,13557293213),(1260,1035927976296177703),(1261,65288783422209257534333078),(1263,87421510402063),(1265,74051170959814380025741344),(1266,12322888959833724805134),(1267,12617969311018801094687),(1268,160949132097932079029763121166),(1269,26296202859679909463449614),(1270,12322934001327489499150),(1271,927803650880184367),(1272,279805884750272098667825020966),(1273,927828388952268815),(1274,10738720921),(1275,810742502202261534),(1276,12483190848),(1277,8412557569709665771688),(1278,98967590600768),(1279,13557530811),(1280,1040455773099507878),(1281,1094503917571063974),(1282,1035945567341568064),(1283,1094503917638443174),(1284,8375664084311025746090),(1285,101716571013289),(1286,1026919682966642856),(1287,12550774954),(1288,129207784300717),(1289,1053944579467083944),(1290,702645111263797276),(1291,1040450275608486038),(1292,1094501167718318230),(1293,103366643630231),(1294,7600878270131204579382),(1295,1058470170803527855),(1296,13577348635934797389872),(1297,111225640025577860217970735),(1298,133053390503966),(1299,133056611729438),(1300,1094503917571219657),(1301,10201276503),(1302,1058471270650429582),(1303,5829855740962542395422),(1304,14362542169),(1305,7896134288640320413774),(1306,1094503367748239538),(1307,16242262202),(1308,128656686399566),(1309,13872987473606244515896),(1310,15704998008),(1311,12987016787981637378080),(1312,128655343992862),(1313,7600761199081552486428),(1314,128655344189494),(1315,100616052662429),(1316,133602945056927),(1317,702614872478982169),(1318,127008760987814),(1319,824246703410593945),(1320,927820695659610193),(1321,1089997561312190569),(1322,1053968764226060393),(1323,98967590600824),(1324,968375087236792473),(1325,124806650757288),(1326,129205234262191),(1327,123615100178952994481725446),(1328,120959836577949),(1329,7600896314764337471503),(1330,10551974491763392094230),(1331,12618036865013211848726),(1332,129205167055005),(1333,1040432681274720431),(1334,8486430102296889712670),(1335,102816485359770),(1336,1053941280395296874),(1337,8486430115490425069607),(1338,8929151952371149299727),(1339,963870386016215063),(1340,129206509420559),(1341,1035927977906790439),(1342,1094500068206264470),(1343,83569393541151),(1344,711652310518341665),(1345,98967590600816),(1346,1035889492785487943),(1347,927825092632322126),(1348,837753100084912186),(1349,15704997952),(1350,1035894442332856384),(1351,12987435652984156684320),(1352,15704998000),(1353,128658297012326),(1354,111225640025575111036100625),(1355,8966158069548157657238),(1356,1040449725315760209),(1357,8929151952371149709393),(1358,279803768576604378913216659487),(1359,810742502202245148),(1360,702640713217220636),(1361,12282232991),(1362,12322861933837510909966),(1364,129206508961863),(1365,102264246001680),(1366,133053390389264),(1367,8929282598548227899470),(1368,102264782872600),(1369,133053390454808),(1370,128655343943704),(1371,1053959973032362073),(1372,12483190896),(1373,16241868912),(1374,14362214489),(1375,12483231859),(1376,16241868920),(1377,117660227149882),(1378,15704260667),(1379,15704997984),(1380,133605092679832),(1381,14497276087),(1382,299615645461891771488432029721),(1383,86871619936289),(1384,837753100084658209),(1385,1035946124346056878),(1386,116010759012502),(1387,6457085592759994351759),(1388,16308986007)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2565329,get4 s2565329 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2565329 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a412e84ad1241 0x131c06a874f10aa 0xbc08c86e90da6 0x1e4039807b01be) (w 0x18ca07bc01701ee 0x3ec08cc12d0246 0x101620183f081f7 0xcd2269c1151545)) (q (w 0x45421c80a50246 0x134c07d80d501f6 0xad441740a581ee 0xabc158841d0ea6) (w 0x5c090899704be 0xefc55e4017814a 0xb8c3b840f7878a 0x99415388128243))) (q (q (w 0x97407b864d095a 0x1cc03d80d50952 0x1b5c263875900f2 0x294376801701be) (w 0x5e05286ed02f2 0x2022052c32905ed 0x5442784ed130e 0x29438b804105c6)) (q (w 0x15442ac88450ffa 0x116c160803502ce 0x6c40fd819b0f06 0x1d44382868d0d52) (w 0x3de14f81a10e4e 0x13143ae82af0569 0x3dc12f841d0eae 0x87c150829f0396)))) (q (q (q (w 0x5c3ad86f1132e 0x54423884e81ef 0xfdc18e83290e2e 0x2b041c583f107ea) (w 0x1d6c39380f7147a 0x2b4a07bc0170ea2 0x29f4560416784b2 0x1d2407b80ab02ce)) (q (w 0x59e06f80f7802e 0x57c38b8121057d 0x974131890504ca 0x4863a886f10e4e) (w 0x22bc1ef84010f91 0xa9c09085f71592 0x35425586510826 0x132403c807300f6))) (q (q (w 0x59c36d8a3d1582 0x5c378874901ee 0x1944523867081ef 0x3dc08a812d0246) (w 0x293a00bc0170de2 0x87c45e40f7826e 0x59e41e832a8243 0x30618683110181)) (q (w 0x12aa0bcca050dbd 0x17c212cc07900f6 0x1b1215ac1350266 0x4ac2fe43119176) (w 0x1b9a195c9530c76 0x29f219ac6670246 0x6544fd44398156 0x1fa22f8c1eb03da))))) (q (q (q (q (w 0x87c2d1467381ba 0x1f4c0fd879e8d53 0x1dc60fd84868e97 0x14a23c5c20312d9) (w 0x3744cf45298f46 0x1e8e1e986208f3f 0x164a3ebc38b0f8d 0xd643af47e98ab6)) (q (w 0x10b4218846a86b3 0x20e63cc86ac9013 0x211e39781230dd5 0x4cc31548558cd6) (w 0x9cc4e148bb8dd6 0x16ec0468776917b 0x231e4d8840e8b77 0x181247dc3670076))) (q (q (w 0x4be15a8625025e 0x10b40aa842f0fa9 0x22ee45d872e856b 0x1b8c32181170cc5) (w 0x205c081491f81f6 0x197c1b2866c9243 0x24c60fd82bc9253 0x4be09781310dc5)) (q (w 0x1bb2098c9390cd1 0xb9416147df8fbe 0x254e0d087ee9267 0x25524b7c2250b45) (w 0x1ac4310813312ca 0x255638486df0e26 0x26924b2c08d0f51 0xa84291497b8826)))) (q (q (q (w 0x171a4cfc2bf130f 0x47c4a045c784de 0x1d340b286be823f 0x205e40b87a89283) (w 0x2696326812d0e61 0x26c635a81230cad 0x44a3f0c4130fc1 0x197a4e1c10d15ae)) (q (w 0x160a4e9c6df10b6 0x2ac13149dd8eea 0x29dc294865693c3 0x1de602487788a53) (w 0xeda4fdc09f119d 0x27ac35d48199032 0xb2502c71f0cd2 0xf6c2b44a479216))) (q (q (w 0x15bc01643d787ae 0xf6e2c182bf04ca 0x27b253bc0490699 0x1c407e4aa3909a) (w 0x2b260658104954f 0x1ea22a7c54f020d 0x6044e347af8f5e 0x7840ef80270022)) (q (w 0x143427b8107020a 0xe1c4814181845e 0x4401384ec938f 0x1ea408281e103be) (w 0x4602487730f42 0x16e22cfc59f115d 0x60416045b98316 0x9820c0c55b0586)))))) (q (q (q (q (q (w 0x193a130c55b09ee 0x19bc08a812d10d6 0x19bc317809b0246 0x1ccc37781230266) (w 0x2b5e09c803090d7 0x1382451c1ad1145 0x2b6e0ab847b0972 0x2b5e07e8ad701f1)) (q (w 0x41a56ec36512b1 0x244c1604adf8a1a 0x14cc2a881e10586 0x4143f785130ee6) (w 0x2b6a489c1fb0092 0x241c16d42b7856e 0x1d1441383ef06fa 0x2b861b2873295b7))) (q (q (w 0x11bc0d089690fdd 0xc74435845f0eaa 0xa3c265445f88e6 0x440ef810508c6) (w 0x17342e184f70a1a 0x1a2c381845f0912 0x212222fc34b10d6 0x14f410a446386ca)) (q (w 0xc3446b42158966 0x7f43b544b38626 0x87c039829e8a7b 0x37c03b85ee8ed7) (w 0x25a606f825f1093 0x17ba463c367118d 0xb7453b4ae3907a 0x2b9e0f0802c95cb)))) (q (q (q (w 0xfc2574c1530415 0x1ab2553c0d5154e 0x20e2575c61d0122 0x25ac1a7483985ca) (w 0x144c2c48803076e 0x25ae4d780970a22 0x25b22ddc11b0b75 0x27bc3894aed83f6)) (q (w 0x2bbe4db86de93df 0x2bc61e9808f0765 0x11223c4c1a90f11 0xa8414d4af385ba) (w 0x1e463c8810495eb 0x130c16184830821 0x1dcc3ca85510b2a 0x1242804af78a22))) (q (q (w 0x942280c1fb0fa6 0xdbc2074af98c06 0x2bf611584e895f7 0x11524cfc1ad133d) (w 0x2be408341898312 0x41c0498a5e88ab 0x13ec48e4af9820a 0x2bfe083865689f7)) (q (w 0x1aea580c9390dd1 0x15a2581c6c3111a 0x13aa1b1c36306be 0x20e45814b0580ea) (w 0x2c1e26386aa9607 0x21144b382cd0671 0xb8c20885950992 0x6fc11a886e8673))))) (q (q (q (q (w 0xb0c0598187000e 0xcf20c3c107016a 0x8d61aa8357061a 0x265a19ec1170b25) (w 0xac4541496781be 0x251c0b78967055e 0x9ec13e8a8292cf 0x61e0c382be9613)) (q (w 0x255a585c0a712cd 0xd43c381070542 0x99404587410be2 0x18b4585866d0236) (w 0x2c244b382570dda 0x95c11f878684af 0x1ddc15f425792ce 0x69c15882968be3))) (q (q (w 0x9564b3825504ae 0x239212bc76b12cd 0x16fc0ba8077083a 0x259c12a882f035a) (w 0x95612b81ad0ea6 0x95e36d826f0d89 0x1bbc3ae826f0fa5 0x29fc37145bf8d82)) (q (w 0x1cc26b83f08eef 0x1cc366829900ee 0x13741f8482f80ea 0x255e26486cc91cb) (w 0x28da4b3c1fb03b9 0xe341bd4a7f8bf2 0x176a584c3b5076e 0x156c27b82c1050e)))) (q (q (q (w 0x25c19d87249617 0x21e219dc7450116 0xb02586c7ef0512 0x2c34143828f0baa) (w 0x27722eac1fb0092 0x7ec5868105050e 0x37c2d285ee961b 0x23de47b83b2961f)) (q (w 0x2c46270847b15ad 0x2382530c40314c1 0xe1c2024b138806 0x5d456a4b1581aa) (w 0x25c2ea86c10d4e 0x1d3c4ea83b30cde 0x165417180350b0e 0x10542088821136a))) (q (q (w 0x1c9436c86ef0e66 0x2b843ac807706f2 0x1c5418e886b0eb2 0x2c5451b8b130652) (w 0x1e9a589c0d5080a 0x2c565598a8904f2 0x2c5e16d80d511a1 0x2c5c06a83830809)) (q (w 0x2c4c26386d1146e 0x2c5e05f8ab28da3 0x2c5a58cc5bb0d55 0x3d418980770b76) (w 0x1f6c03080650d56 0x15f400d8207006a 0xe41b2802d155a 0x221c09186d71226))))))) (q (q (q (q (q (q (w 0xb4433b86cf01c2 0x1fd415086d105a6 0x1b2418e8405137e 0x100c06a83f30652) (w 0x6e58984c7146e 0xd455987db1631 0xb4556857d027a 0x221c489803906ca)) (q (w 0x19dc36780e10dae 0x1fd4150801b022a 0xca4364831d137e 0x28dc20180d507e6) (w 0x1eaa00dcb13098e 0x2acc54489750ffe 0x10544da40619582 0x221c09183870d32))) (q (q (w 0x1b1c070801b0dae 0xc7420287f50cee 0x3541f983290d92 0x2c4c2638a370806) (w 0x2b444ac89748037 0x221c5608a8906ca 0x28941488ab30dae 0xfcc19486c90036)) (q (w 0x28dc15087f501aa 0x6e58984c70806 0x2c52032c0d315ad 0xc4364813d06ca) (w 0xfcc07e80f90652 0x28940918ac1146e 0x2c54560406580ca 0x91c06a806481eb)))) (q (q (q (w 0x221c25686c50972 0x131c00d84e10dae 0xb4c15b82d11626 0x6e2018a370da2) (w 0x6a032c3290ed1 0x4f401840fd899a 0x10140388aa701f2 0xadc06a82d10806)) (q (w 0x28dc20186d105a6 0xff2018c01b09aa 0x7c03088730662 0x131c36386cf1512) (w 0x9e415f85550f2a 0x186559811b1582 0xab42ad81ff0585 0x104422984b10b42))) (q (q (w 0x1b3c1b2869d01ea 0x2acc56082790cee 0x1b2207ac4c71512 0x48c03080f501de) (w 0x38401888870d8a 0x11cc36882fb0806 0x131c51b801b0dae 0x1c458840319626)) (q (w 0x3f436882d10806 0xc451280d3080a 0x6e00d84d5146e 0x1682018c1a11009) (w 0x1240fd80150302 0x1c626f852280c3 0x117a07ac26d13d1 0x1a2c02481810b02))))) (q (q (q (q (w 0x3f643587430e06 0x4f615980d10535 0x66c14b80c712a5 0xa844ee8104848f) (w 0x7ec0cd8247018e 0xbfc27d8008848f 0xd3402f840f0822 0x211427e87fd03c2)) (q (w 0x15442ab85590f42 0xacc2f2400986ce 0x124c24c85c080bf 0x15d401483208523) (w 0x441d4835f0a02 0xa613682508023 0x25341e684930981 0x21140088a76856f))) (q (q (w 0x460fd82c30aa2 0x85e13d821704b9 0xb4e0f781fb0be9 0x161c2a385d9056d) (w 0x202c1f842b78b1e 0xadc4f383790922 0xf3457b8935018e 0x16d42f1854a856f)) (q (w 0x25c40c89ae85ff 0xb8c08e87788627 0x198c08d877686bf 0xea2229cacf0c4a) (w 0x19a222fc7a9109a 0xcd439544998092 0x1c6c5288730866b 0x13ee0638af4899b)))) (q (q (q (w 0x57227ec1ad08d9 0xed22a5c18f10da 0x17061e785bb8122 0x1443fc80730221) (w 0x1a660b989468bcb 0xbc41c480ab0785 0x1b46036872c85e3 0x1dbc34d854b04c5)) (q (w 0x266446481cb0442 0x1c6e26e82188d37 0x19e033807b0d35 0x72c2a58a5b1065) (w 0x8fc0c782211192 0x88426884a68397 0x97406f81ca847f 0x2662268c22104c6))) (q (q (w 0x19a268c4d101be 0x1e1c11f842d0e36 0x72c4cc406789a2 0x72e110825d04c6) (w 0x4943358a4f0c55 0xa5a11fc115022e 0x1154161429789b6 0x2bdc2f1855b0a8e)) (q (w 0x1b41e6826f131a 0x1d6444c875d14a6 0x1b6461809710d6 0x1aa222ac049048d) (w 0x28dc0eb84db81be 0x1a6e4e887d28cd7 0x176a354c5db1185 0x11860fd8a2308c2)))))) (q (q (q (q (q (w 0x2c3c2d282ed1381 0x219423088c302ee 0x16fc2a885570f42 0x108433586c10eba) (w 0x21ac3ac87551182 0x1bbc0eb8a3701be 0x1f2c473882082ef 0x203c179882315c2)) (q (w 0x1d64460842105a2 0xfcc18e83f106f2 0x24ac39983cd01be 0x11863ae8a370b2e) (w 0x19ae00b806d0d81 0x19ac38dc1710fc5 0x118416d8167144e 0x29bc158885d0e66))) (q (q (w 0xe0c03b892b0532 0xfc41f9859700fa 0xb406f88c10842 0x1b2230ca3702ee) (w 0x217445b892b0e36 0x1b0410d807d144e 0x265c14c89ff02ce 0x108426b8a1b0f76)) (q (w 0x28dc0bb802d01be 0x118446088270802 0x59e024818080db 0x289a0bbc5870901) (w 0x226411f811701ba 0x1b426282b30c96 0x7c397423f946e 0x136c51b401f87ee)))) (q (q (q (w 0x29c40b7812688c3 0x118451b82af0562 0x218a093c06d098a 0x13141588a7104fa) (w 0x5be51b82af00da 0x20f43f988e71045 0x22c513844d01ba 0xec41d98af10986)) (q (w 0x15442aa85870f2a 0x9e440982bf0922 0x24ac0b782f90e42 0xa84210823f024e) (w 0x13143ab8a371132 0x1d5a093c46100da 0x1af449587610522 0xacc3258125024e))) (q (q (w 0x2264150806d098a 0x7c2cb416f946e 0x1b4262816f0eae 0x7e51b88990542) (w 0x420b7c5a510f9 0x1124411875305ba 0x59422688c3139a 0x1fac261800b02be)) (q (w 0x226c4088795012e 0xafc24985510aaa 0x1a1c21081171026 0xacc32582a10dfe) (w 0x131409386bd04de 0x4651b889900da 0xa841fb898f0e5d 0x28dc159864b1132))))) (q (q (q (q (w 0x289a11fc06d098a 0x8fc016801102de 0x131409386bd04de 0x4651b889900da) (w 0x182c4118aa50e5d 0x44c485883d006a 0x154444d88450116 0xa8440982bf0926)) (q (w 0x374008801f0c56 0x9bc11f895b063a 0x1b426281270d7a 0x1cba008ca371132) (w 0xac074423f825a 0x13bc52f84ed010a 0x1034181891d0a06 0x24c261872f0f56))) (q (q (w 0x226c28587950ffa 0x154c2aa8559144e 0x4424984b1095e 0x9bc11f8813057e) (w 0x1bfc343873b0eae 0xacc32588990542 0xabc1588a7102fa 0x7c09386bd146e)) (q (w 0x25aa008c06d098a 0x165c005401f85c6 0x135c3ab872f079a 0x1b42628a370022) (w 0x1e8443386a88023 0x140400585510e22 0x289c42382b70fa6 0x148c0b7826f0342)))) (q (q (q (w 0x4451b84210d7a 0xb40fd872f0eae 0x1b426287531132 0x11fa015ca3709b6) (w 0x69c21284e1067e 0xa6c14c83f107e6 0x5be4b88016824f 0x28dc01580df024d)) (q (w 0xe1c45b402b8022 0x230415b800b0f0e 0x10043a98011146e 0xac201864b025a) (w 0x1d5c35e826f0e5e 0x49e44c806d098a 0xa6403e878715c5 0x28dc0938a2701ba))) (q (q (w 0x1cbc210816f0022 0x1184093c06d098a 0x57c3f188c282df 0x15443d081dd0bb6) (w 0x148c13781a10fa6 0xb40fd816f0d7a 0x100c325812d024e 0x2304210802b104e)) (q (w 0x1d4c44c8011146e 0x1b4262872f0eae 0x442688ad90023 0x1b61c584a88057) (w 0x2c1e68ac51585 0x441e285f7024f 0xe14221841c82df 0x36c05e423f92ba)))))))) (q (q (q (q (q (q (q (w 0x441c580110952 0x19dc36380cc8523 0xa24010800701c6 0xafc08380b50166) (w 0x163c2ad850d0a0e 0x23c08d88df0766 0x38c33b80cc856f 0x2cc1448021000e)) (q (w 0x141c0818107016a 0x130440985e30a1a 0xb2425484ad147a 0x4404782b706f2) (w 0xac1488a410236 0xa040c789e0800f 0x2c1c284a90486 0x2ad40088a8b000e))) (q (q (w 0x42047c2650056 0xf1455b82b78bee 0x1a047c02b011e 0x2ad420b8ab704f2) (w 0x1e0158a8b147a 0x15bc01687d31521 0x12b426085e30ab6 0xadc20e84a9078a)) (q (w 0x9e4003895d070a 0x4451e8a8b0236 0xac55a82911482 0xe042544007811e) (w 0x100c48f408f896a 0xbe6202891e856f 0x276003809d04b9 0x2a2c423812312ad)))) (q (q (q (w 0x17ec264860a867f 0xac0b78a3c884b 0xbb4469835682df 0x110e1f888ed018e) (w 0x6403580bb0635 0x209413188a90882 0xec40e9808b05ba 0x127c20b84e10766)) (q (w 0xb6c2218379070a 0x185c1fb841d085a 0x1e9c1ad88130542 0x17642c3850d158e) (w 0x178c2ad82c303de 0x284c19f816f0982 0x994545827d04f6 0x27451e8011011e))) (q (q (w 0xac1488a41000e 0x22c41281b48033 0x31c1a0810303aa 0x138424f89c1112a) (w 0x7bc00c82d108fa 0xa842ad850d0586 0x130440983f70bc6 0xcfc20e842d0c2e)) (q (w 0x9f413d8a13158e 0x4404e82651516 0xa445208007147a 0x1b2003c16f0056) (w 0x16a40088007095a 0x49c47b40078022 0x290200cc417158e 0x1f5c520402b867e))))) (q (q (q (q (w 0x192a035c011067e 0x2a2a036c6390992 0x100c035408f825a 0x1ae563808f00da) (w 0x862047c2b3127d 0x247c06e829909ae 0x1ae0358011011e 0x62204ec11b01e9)) (q (w 0x48c03040bb884e 0x2601d800880c3 0x167a07ac1ad03d1 0x4ac004411b8156) (w 0x1dc47284a88013 0x4ae14c80110226 0x4ac028838b0bdd 0xe6c10a412b8022))) (q (q (w 0x21fc059824f045a 0x141c1e9809104e6 0x161c2ec858f0a8e 0x4ae06e812a82df) (w 0x23c414f82b10361 0x17ea095c12b01ba 0x159a0c4c02d1216 0xe64181814f0d8e)) (q (w 0x5fc142822b0662 0x10ac26084c30286 0x1764128824f081a 0x163c2c385470b2a) (w 0xf341d680190766 0x291c2124019837e 0x1cec26486ce829f 0xafc00c82c28363)))) (q (q (q (w 0x9bc1d9858f0ab6 0x13243634019879a 0x24da0e9c6ff036b 0x104417e83310732) (w 0x1ff41d884c1081a 0x15542ac85870f2a 0x420eac3cd0aa2 0xd4430b42158716)) (q (w 0xf3410a84a9095a 0x28f4137806b0022 0x2b1c003812b148a 0x4ae0958a8b0256) (w 0x2b1a13dc3cd0c2d 0x25c03583790032 0x1c522812b1482 0xeb409340199516))) (q (q (w 0x50c115886e85fb 0x6fc0bf8021001e 0x26bc128824f076a 0x151c2c382c3126a) (w 0x178c2ec855b0a1a 0x12b417e88130982 0x4413780190952 0x2a2c0e981b100d6)) (q (w 0x29140958a41012e 0x296a007ca3d000e 0x4200cc2b1055e 0x41a095c4cf0432) (w 0x4ac00741bf9546 0x3e00882150952 0x2ea10ac8910cad 0x25c53340bb83e2)))))) (q (q (q (q (q (w 0xbf651f86628457 0xaa4010800d0a75 0x26bc49a87b1129a 0x156c2868547057e) (w 0xc6e30187b0801b 0xcfe25683850951 0x2c2ec83418982 0x25721a8c011001e)) (q (w 0x7640b58435083a 0x14642748527049a 0x44007800b091a 0xb411f81ea82d7) (w 0x24c01a816b03ea 0x204408181050116 0xaac0f783510ee6 0x1ac15f82c30552))) (q (q (w 0x5ae008800f0016 0x5ac2aa87950681 0x5ae008800f0016 0x22c0ecc0df14f9) (w 0x143411fc10303eb 0x1b3c21583418bc6 0x2c41a806b02d6 0x204a0b5c011001e)) (q (w 0x2c03582a7067e 0x130219fc011001e 0xe1425484ad0682 0x1ac19f816b0d56) (w 0x1c007800b106a 0x1cc4e0416b8022 0x1d7c1df841d05de 0x2c41a838512ba)))) (q (q (q (w 0xb821a0c011001e 0xf141a042e183de 0x76433b416b82d6 0x1a1c49084c90116) (w 0x1ac0b581430cea 0x1c007800b106a 0x209c2cb416b8022 0x9bc522834107c2)) (q (w 0x3c00588351072 0x13a20ecc011000e 0x5fe128824f02fe 0x7d433286530a8e) (w 0x7d624688f10cae 0x5fa1a8c0db14f9 0x290433b83510116 0xb0c0fa8a450362))) (q (q (w 0xaa4155855b0a8e 0x130440985e30542 0x12a41e284ad067e 0x1ac24683850682) (w 0x1c007800b106a 0x5ae0ec816b0022 0x1b20bfc40500d9 0x18ca0d8c011077a)) (q (w 0x14340d8808f047e 0xf1425684c10bc6 0x1ac1c283410952 0x44007800b106a) (w 0x5ae0b5829103b2 0x3c005838502d9 0x5ae0b58a8b0022 0xe1451e812b0951))))) (q (q (q (q (w 0x4ae008800f0016 0xd141aa416b82d6 0x38c15f416d8ed2 0x156c28380b30dc6) (w 0x185c2f186430c4a 0x1014095806b0982 0xfdc53e808b078a 0x238c41a83df07e2)) (q (w 0x12b41a0816b018e 0x3c00583850952 0x238c1ef88390022 0x5ac06383850682) (w 0x1c007800b106a 0x13c44f240078022 0x9e436d406b85c6 0xe242c640e38c36))) (q (q (w 0x5ae114853a8257 0x1aaa0d8c2150ce1 0x9bc3ad41d984ae 0x1e920fac6bf0dda) (w 0x1364376422984f2 0x1b7c37486f10c3a 0x1e4c331423f8dc6 0x1c5c5438acc84af)) (q (w 0xa4638787130c42 0xcfe33680490e25 0x1a1a0c27309b1 0x36c41e88a500ea) (w 0xd1402889d4868b 0xd465428712868b 0xe6e35d80970cd1 0x56c0aa81590ba5)))) (q (q (q (w 0x1aec0488628882f 0x1812215c45d0766 0xcac32186e30252 0x1bb41b286de8253) (w 0x11061b286d68657 0xd2419682c70189 0x7560ea82be8887 0xec44f38a1d0735)) (q (w 0xe6e1d88a6d0766 0xd943878a210e2d 0x20ac22e44618912 0x4dc487447d947e) (w 0x185413c8670826f 0x97452c80ad08ff 0xc04075448184ca 0xe241788a3481d7))) (q (q (w 0x223c4f242f18446 0x7f41924301889e 0x222c3ab403b8076 0x2fa24fc6eb0d7a) (w 0xb205fc0c30482 0x83400344b5929e 0x13465728448899f 0x1932098ca6d0261)) (q (w 0x122226cc66d022e 0x9e431d44db83f6 0x103c075840c89e3 0x15442ca82c1057e) (w 0xa9c28787730a16 0x141e096873481d7 0x143e39a81350c21 0xa02293c1150219))))))) (q (q (q (q (q (q (w 0x1a5c03f80b70482 0x246c0538263031e 0x9062788612816f 0x9ac35181a309cd) (w 0x12541d941a384ce 0x9c2140c5871022 0x145c24544f1860a 0x172183c305060e)) (q (w 0x13fc3fe8afb01ca 0x106c12c405d86de 0x1894096861c81cb 0x49432144ff8c26) (w 0x268c25982da824b 0xa7c0d5854a8a2f 0x163638386f08a77 0x1b7c1c580db1149))) (q (q (w 0x16964f686ec8b3f 0x21142ca832b081d 0x22ca2e9c3470b4a 0x79402b460381b6) (w 0x5e4084841b0896 0x4261a382dd0c06 0x1b841db808b0219 0x34c1fa88b306f2)) (q (w 0x165420781150252 0xd342bd88450b12 0xd9c1fb80350212 0x4a2084c6e30bfa) (w 0x42418e88c70806 0x1b8c1fb80350bfa 0xf3447a86ec8213 0x1b9c03a8a7d0dc2)))) (q (q (q (w 0x16941d5851a8897 0x2a453e43ab8dc2 0x104c20d86e90756 0x112c05b86ad0956) (w 0xe2c1fa831d0de2 0x42402580db005a 0x1b8c1fb80350dce 0x36c2cf838b07e2)) (q (w 0x42611284ea816f 0xc7437180fb0ba5 0xfc41fa86df07ee 0x2dc01a838b114a) (w 0x163437140fb877a 0x165447083ab87ee 0x2b242eb8773063a 0x1b7c0bc891f0d8a))) (q (q (w 0x10d41d6865b006a 0x16541d5444b8c76 0x1f2448f8ac90ee6 0xe2c06f86c50896) (w 0xef431d80fb018e 0x3ee05b865b006a 0x5c441f847b13f9 0x280402c823d03ca)) (q (w 0x39445288eb0956 0x3ec374841b0716 0x29f202cc0b7075a 0x106c4ae807501ca) (w 0x3ee02c86e10dce 0x233c45784b30729 0x1b841c286e700e6 0x185a07dc0fb00b2))))) (q (q (q (q (w 0x20e437183dd159e 0x187425484ad0de2 0xfdc04f80750872 0xe1407d8a7d07e2) (w 0x1b9c05b80590dc2 0x11ac3df847080b3 0x3de06980f6816f 0x3ee1ce8a2905b5)) (q (w 0x79600382250021 0xdc0c0423d81ea 0xf341d8439583f2 0x1d4434f872c873b) (w 0xb6401943ab8e3e 0x564509403382b2 0x7ec34843bd82aa 0x112e19488088873))) (q (q (w 0x1dac149807707e9 0x1e1c03380110652 0x64e06f81928527 0x5744498699083d) (w 0x20241f989970476 0xca414981930356 0x64e06f80670022 0x168410185370059)) (q (w 0x102c556885102be 0xd6c1b8831511d2 0xbb420a88d71576 0x12cc00b80351356) (w 0xffc413888700ca 0xc4419488e107ee 0x64e0c98011082e 0xe2c003845b1209)))) (q (q (q (w 0xec20c9c1930446 0x1cc452423b8b0e 0x88c003429380ee 0x18fa23dc011062b) (w 0x57c169453786ae 0xe2c05e84a48af7 0x2a843c540bd84b2 0x2932252c64d0be6)) (q (w 0x14da0cec447033a 0x1162223c35b06ca 0x1a0cfc319033e 0x184a18cc06d044a) (w 0x2a404f891f0682 0x1924328863f1432 0x1dbc03c8a7c88b3 0x18dc22c84f9120a))) (q (q (w 0x19343238389002e 0x116605e841d08b6 0x151c161831b135d 0x172a18dc55b0a1a) (w 0x194413282410fb2 0xf3422c800a89f3 0x129229bc6430ca2 0x18fc028804f123e)) (q (w 0x19040b282e30c6a 0x190c00b84590c6e 0x24e421d84350c76 0x14dc26185d90eda) (w 0x104c3288435089e 0x106c18c4459817a 0x2f422c86490633 0x28544fd800a88b3)))))) (q (q (q (q (q (w 0x190c32883c5079a 0x111c169848a894b 0x24e421d82dd02be 0x17642ef876d10ca) (w 0x194422784a50986 0x18ec32180bd0826 0x15ec3f5444788b2 0xc6405e44598586)) (q (w 0xc6422386488633 0xf0a18cc63b09f2 0x19321c4c3890fba 0xe1c01743198632) (w 0xf3450a800b013e 0x18e2223c6430ca2 0xc6432784a5898e 0x3642a5894689f3))) (q (q (w 0xa7a104c8610412 0x36454f821f034e 0x29c10b886104fa 0x251c29d85a2834f) (w 0x29c06c821f10c6 0x1f4a0d3c1a70c8e 0x69c104421795ba 0x193c25280a70c8e)) (q (w 0xdac1fe41a78632 0x130c208840d0606 0x15643ca87fd10e6 0x8260fd82c30aaa) (w 0x45409989f50c25 0x1914321864d0412 0xc6432786510c7a 0x18ec0d385cb088e)))) (q (q (q (w 0x4544bf812884fb 0x1932181c27d0c6a 0x16842ad82c30406 0x1442f98a430822) (w 0x44a1b5c4470096 0x131c31c80dd160a 0xdac18c864f0022 0x69c2e586430606)) (q (w 0x69e13e86350c76 0x28fc1ad85f90c7d 0x156432187fd0822 0xc6427c8011133e) (w 0x9f631d864d088e 0x9042e588630949 0x193c328827d04ca 0x13e213ec63b0632))) (q (q (w 0x99412085cb10c6 0xc0e31d86510483 0x18f432282090c99 0x111c18c864f0ca2) (w 0x18d418182098c86 0xfca13ec63b04fa 0x1ff426b8a3f0fe2 0x267c0638559129e)) (q (w 0x2bdc00884c5020a 0x18d4321864d09f2 0x194418c864f0412 0x69c319863b088e) (w 0x1944120827d006a 0x69e0d3891f0c76 0x1ad431284e50e69 0x60c2bb837a8413))))) (q (q (q (q (w 0x90645280108307 0x14f43f7805d0a69 0x285a02ec03703fa 0xf141e68725013e) (w 0x3bc38a41fd8eba 0xc0e51f83f704fb 0x156400887fd081a 0x9e409986a70fa6)) (q (w 0x18bc3ac83dd0dde 0x3f213cc7330eba 0x1a2c1b2806107ee 0x7ec39987430e06) (w 0x4207ec6a70dde 0xdcc413431981de 0xc4c392436b8e8a 0xb74120838706f2))) (q (q (w 0x17e446b803501be 0x44435831906d6 0x3f438a81930d82 0x2bdc19d8a6486d7) (w 0x2c3413781fd006a 0x6bc065875d083e 0x1ccc13c86a70db2 0x1b0400886ef10d6)) (q (w 0xdac07e87150326 0x7f6201831881fb 0x16041fb85af13d9 0x1c54024816700c2) (w 0x193c00d80d703fa 0x1d0c381868b01fa 0x1bbc0fd886b0e66 0xf341da40fd8d4e)))) (q (q (q (w 0x3f43ac41fd85c6 0xc741fb894a81fb 0xfba18cc3f507e2 0x1dcc18e85951246) (w 0xc6406381050afa 0xff40de805c8677 0xc1c1c9833704e2 0xdbc4658afb09b6)) (q (w 0x17343ac803703f2 0x1c0c34583950b42 0x21ac39986a70e86 0x116c07e860f0dde) (w 0x4ec4fa40378022 0xdc337827900bb 0xff4004827c81fb 0xcdc1fb8393060a))) (q (q (w 0x169c57d848b1196 0x1ff4008875906de 0xb042ab855910ca 0x1c0c07e860f03f2) (w 0x9e405786a70e86 0x26377886b0e66 0x122c1c981c509e1 0x173457d88cb09b6)) (q (w 0x2be1b781f90b42 0x98213ec01b10ad 0x16fc050819314ea 0xdc337886b04f2) (w 0x1a9c377860f03f2 0x116c3ac80af0ab6 0x2443587330e06 0x1a9c37780fd0c1e))))))))) (q (q (q (q (q (q (q (q (w 0x1f9c3ae40098022 0x2864a786d8806f 0x1bbc1508a5d04f9 0xccc28e40af8012) (w 0x7e616086ee81fb 0x16ea13cc27304a1 0x414337430787a6 0x29fc004803500a2)) (q (w 0x20041ad83650e2a 0x100c399864f01d6 0x1d0c381868b07ee 0xcce37787590506) (w 0x3a21b5c04f14fd 0xf740e38503010a 0x20c451f8271123a 0x154c2ac850b0ffa))) (q (q (w 0x200416085a707f2 0x1c0c00d864f10ae 0x89c37787590e86 0x1ccc141875d08b6) (w 0xdac38a8ae1010b 0x3a614187590012 0xdf413781d50e49 0x1b04057873306f2)) (q (w 0x1c540c983710f92 0xccc074835b010a 0x1d143a187030eba 0x217400882270dde) (w 0x19ba042c1ef0416 0x12e401c83a10f8e 0xccc19484e10e2a 0x183c008846f063a)))) (q (q (q (w 0x7240e7820503a2 0x1d64004808502ae 0x27c317403983de 0x21dc1d08415005e) (w 0x1e5425684b91026 0x155423984e104de 0xb042d382b90d82 0x24057801b0b56)) (q (w 0x1bbc399815102a6 0x1ccc1b787590eba 0x183c0ca81ef0eb2 0xccc1418009040e) (w 0xe6008803903de 0x79c10686b3020d 0x8f40d684eb006a 0x2be04b80858022))) (q (q (w 0x2400882890141 0x2172050c2a1018e 0x3a60048205040e 0x1d720a8c2391049) (w 0x5a0a9c62f07ba 0x71e00481578ade 0xc820e4c175002d 0x15c417489730002)) (q (w 0x164441680c50ac2 0x103c41883d507f6 0x211443287fd0822 0xd942a885570ab2) (w 0x9bc0ab86c08003 0x21ac004859304ca 0x2b6c28b88b0818b 0x1d144e3841f120e))))) (q (q (q (q (w 0x4414980110652 0x1d7406280010e2a 0x1c0c36c801b0c9e 0x4422d886b0e86) (w 0x2292062c3ad0dde 0xc620abc01100fa 0x55c38a836500fa 0x3d406f803509d6)) (q (w 0x24008886b018a 0x11f43a740c58eb2 0x1b040c9856f0e2a 0x1d0c38181d504de) (w 0x1b020e8c86b0012 0x21ac2c9826f038e 0x28fc1fb8aae838f 0x82e008886b0e0e))) (q (q (w 0x82c2d0855b038d 0x9f43ac81d106f2 0x1d7400d864f0db2 0xde43fe820a838f) (w 0x99415f81d50ab2 0x21ac3a18703038e 0x1c1a0e3c75d04fa 0xafc2ac87fd0606)) (q (w 0x10543ac81c704ea 0x44435827d0eba 0x71e06287250dde 0x2a6c02580af0cdd) (w 0x97c03e83190d82 0xd414f81570e2a 0x71c07a81ad01be 0x4443580c50e4a)))) (q (q (q (w 0xd943ac40af8012 0x2bc15780e8818b 0x3d60e78ae881d3 0x11cc42280131075) (w 0x1bbc01a85a7006e 0x2407a885d1146 0xa840f7801110d6 0x2bc06280e9039e)) (q (w 0x55c27540138eb2 0x44009871501be 0x440048a5d0012 0x7bc43581f88027) (w 0x28c3fb4037815e 0x10441e2841502a6 0x15442ac88450ffa 0x21ac06380a1006e))) (q (q (w 0x21ac01c80c50026 0xde00986d9015e 0x19bc01cc0cb0071 0x1b64057886b006e) (w 0xde009801b0c9e 0x1b64057886b0071 0x4e009801b0c9e 0x19bc02880db1459)) (q (w 0x4401b87150026 0x1122004c0090e8a 0x1cca009c199031a 0x161458440098012) (w 0x8141498054806f 0x90c25483108073 0x29c03b803913fa 0x5d442981e71416)))))) (q (q (q (q (q (w 0xe64128a6b086e 0x2294500846907e9 0x1cc03b817513c2 0xc4411188250072) (w 0x4401cc693086e 0x2201cc039062a 0x1dc20240a19406 0x2a040698115021a)) (q (w 0x22051c4ff0c4a 0x28c30e40af92ba 0x1cc42278208818b 0x3a639a89d90e5a) (w 0x3d631680910d7d 0x5843d8818503c1 0x144c2998511100e 0x616255800882a7))) (q (q (w 0x71e1bc84130936 0x11ac236831d0061 0xee1b4803a8063 0x37c1f18157053d) (w 0x7461588a56839f 0x1c9c04b82070109 0x4b4451867100aa 0x1bc439a887d0b2e)) (q (w 0x283c26f865114ae 0x73c008846d128a 0x86c03e83e3083e 0xa7c291821f0d86) (w 0x24340e8829a810b 0x228c4508a5683a3 0x7420fcc1ad121a 0xc6439a41d1835a)))) (q (q (q (w 0x15403a807d0a4e 0xda40fc8035053e 0x26f410386110eb6 0x73c38b81d1010a) (w 0x220e7c0df035a 0x286400441d187c6 0x816275802c83f3 0x5140a381430a81)) (q (w 0x82652a8752828f 0x22105cb010dd9 0x28bc338421b907e 0x8e61c28008844f) (w 0x2211ec4b70011 0x12a4004427d894e 0xae620d80088537 0x1082112c2250011))) (q (q (w 0x128c00442e9891a 0xc461c080088607 0x2218ac38b0011 0x88c00442218442) (w 0xcce45980088447 0x221b4c48d083d 0xdfc004436b91aa 0xe063ce800886ff)) (q (w 0x221c2c75f0011 0x1954004438b8bee 0xe861dd8008872b 0x221ddc6a50011) (w 0x1f3c00443d39306 0xfbe4d9800887c7 0x22207c8cd0011 0xc3c004441b930a))))) (q (q (q (q (w 0x107e53e8008861f 0x221f6c3ed0011 0x2a5c00442198432 0x10de47580088843) (w 0x22223c48d110d 0x1234512446f8b52 0x105624684148937 0x2212cc2590011)) (q (w 0xd6400444a38f9a 0x12962e3800886b3 0x22253c96f0011 0x19c00444a9940e) (w 0x72e0e5800880cf 0x22008c48d0021 0x123400d44ab9286 0xbc617880088037))) (q (q (w 0x105a095c12b0011 0x3940044417891a 0xe261c4800881cb 0x2207dc0fb0011) (w 0x424004405980b2 0x12de46780088213 0x22120c48d0481 0x292400440bd817a)) (q (w 0x55e24681568973 0x2b9a004c55f0011 0x6f42ed448d8ec6 0x136e3ef86d6837b) (w 0x17ba26fc0cf0251 0x135c2cb44e58472 0x3c4122808889e3 0xefc03f80b9074e)))) (q (q (q (w 0x272c11283d30472 0x13c44a7407f8152 0xe8a044c0dd03ca 0x111205cc0db070e) (w 0xd9448840f186da 0xe9e09686ac848b 0x2424222c99f0059 0x1afc35886ad1072)) (q (w 0x156c41383e10966 0xfdc20685a10022 0xe9c35c86b5078a 0x8a1f0c6370d6a) (w 0xf842cb402388f2 0x145c00843e1960e 0x28fc358832308f3 0xfdc1e286b90d7e))) (q (q (w 0xaac22882708647 0x1146160848b0912 0x13bc23182df1239 0x6b40f48275006a) (w 0x8040ff802d133e 0xd9422881ef03f6 0xb5c28b86bf0d62 0x1abc33a86b70d86)) (q (w 0xfe400583c50d72 0x279435d42df8d5a 0x6b40f489bd006a 0x13be0f781fb005a) (w 0x219435582df0021 0x166c2ad84c7098a 0x18dc1f083230b42 0x20da16fc637074e))))))) (q (q (q (q (q (q (w 0xc8e0d683c5130e 0x13bc52e82af1249 0xb40d68a0f0646 0x1adc35f836500c2) (w 0x165442286af0cea 0x4b40088b07081a 0x1ab41e283e10016 0x2382157c63705be)) (q (w 0x1ac216fc3270802 0x4416f8517055e 0x7432b42af8d72 0x1ab2157c6b5055e) (w 0x100c31b42df9362 0xb7e00e82de8647 0x19421d3c0790535 0x1bc21f0c6f10a0e))) (q (q (w 0x4b436644ef8a1e 0x13a2278c6c50c72 0x932116c24d045a 0x492109c24f0426) (w 0x292c37141258266 0x1922092c0c5024a 0x13a639686e9025a 0x1eb420984ad07dd)) (q (w 0xd6416e86bb1272 0x2c0a1acc6b9070a 0x1afc1ac80fb07be 0x1db435c83ff0802) (w 0x10342cc87950b2a 0xd6636182df07ee 0x2bc12c8075083d 0x291227cc6b904b3)))) (q (q (q (w 0xc341d282db064e 0x1e41e184b70536 0x128c1f8821900e6 0x209c186c2390d72) (w 0xd6442443a58d72 0xb4445b83c50d6a 0x1ae411c830d074a 0x1ad41ac8a44874b)) (q (w 0xd661d2830d078a 0x2bfa191c8ff0645 0xfac20f808b0152 0x1ad420685a10a1a) (w 0xfdc1e282df0d72 0x195a1d2c035061a 0xccc063810501b6 0x1d9c11a8035074a))) (q (q (w 0x1ad420685a10a1a 0xfdc1e282df0d72 0x107211ac359061a 0x13e411c84650526) (w 0x12da149c235096e 0xf5a1acc23500e6 0xd74022803f09da 0x16541a4834f081a)) (q (w 0xd2628987731006 0x1a3c08483230d55 0x19d435b83490f52 0xc341fb82df0d5e) (w 0xe14358808b05ba 0x27c30c831d0526 0xd6419980a90cae 0xa4e35a8235096e))))) (q (q (q (q (w 0xe1427c89910839 0xa4c18686b9046a 0x1654414823a846b 0xb34196837b002a) (w 0x942ba85850642 0x19d43b2834d1312 0x8d400582df0d5e 0x28fa11dc36508b6)) (q (w 0x8ec42285951052 0x117211dc23505be 0x8ec35f4293871e 0xc5421b423b8d6a) (w 0x1ad41b2889f095a 0xebc16f86bf0d86 0xb8c35d8381089a 0x8ec16e82350016))) (q (q (w 0x62c11782ac8477 0x1f4c2c18439038a 0x16842ad836510e2 0x1ab451f859b10ca) (w 0x1ac453486bf0d1e 0x2c1c263801108f2 0xb7c33a86b7078a 0x1ad415780e10d72)) (q (w 0x35c19389a881c3 0xabc35c8b070022 0x1c22070c0e105a2 0x994161418b9466) (w 0x14450042ad9392 0x282406042af8a5a 0x6400989c305e6 0x4f4028807500de)))) (q (q (q (w 0x14bc275894f03ce 0x36415782e9035a 0x135427e4013805a 0x440d685230032) (w 0x4e016801302e2 0x26e200cc0890059 0x26844dd816505c6 0xf8c35c87390e92)) (q (w 0xb541f7840f0a72 0x5544fe842f0866 0x13f4016815902b6 0x112c3868431085a) (w 0x18c3d9803280df 0x12431386670276 0xc943038927006a 0xad439c803b05c6))) (q (q (w 0x13f401681fb0492 0xdd44fe8431085a 0x1c341b282d505b2 0x14e43a0872b0896) (w 0xce0aa815b02b2 0x48201dc0350631 0x10c421684fd014e 0x59c2c08a7680c7)) (q (w 0x1a0c211833513ee 0x56c0aa89fd0df6 0x1ce4171806302b2 0x10c421684fd005a) (w 0x56429c844b0e1a 0x1ae449d815502b6 0x13f401681fb0066 0x5544fe8431085a)))))) (q (q (q (q (q (w 0x1c341b2815902b6 0xce3a0872b0896 0xd402486730ccd 0x13f401681fb0062) (w 0x5544fe8431085a 0x1c341b2815902b6 0xbfa018c72b0896 0x18e22785db09ee)) (q (w 0x11b43a489bb0342 0x1ae415a873902ca 0x7ec03780330062 0x10c421684fd005a) (w 0x5640ad815513fa 0xc543f640318e82 0x20f2018c031082e 0x199c386802d01ba))) (q (q (w 0x253422e808b02ca 0x151c2c3824f049a 0x113c26185e30bb2 0x27f43a489bb1342) (w 0x5540ad81590a72 0x8343a087390d72 0x5540ac83ef000e 0x4420787ed06f2)) (q (w 0xc41de842d0866 0x25dc116403382b6 0x15440a6814b1022 0x4b42de881303aa) (w 0x108c15089bf0c8e 0x1cac37d8683085e 0xde429c873d0992 0x1d2401986b90fda)))) (q (q (q (w 0xef420789fd1376 0x441f7815b1342 0x56421680310866 0xfa41e9403382aa) (w 0xef43f6803309c2 0x10cc0ad80310022 0x207426140318862 0xeca037c3b30067)) (q (w 0xedc00540c19336 0xde404582dd0772 0x48601882da81b3 0x22e209ec03107bd) (w 0xc4413414b8062 0x556018815c829b 0xc2a0acc0310ecd 0xc444a415b8062))) (q (q (w 0x75601889c082bb 0x22da116c0310745 0xc420f42b58062 0xb460188a0c859b) (w 0x5b216ac03106e1 0xc4516416d8062 0x3ee01880fa85b3 0x2e216dc0310a2d)) (q (w 0xc412c40b98062 0x96604882788063 0x9e637a80970bcd 0xa6a174c39d0de9) (w 0x1f8c09042f389ba 0x52c04582328617 0xc3626386c68297 0x1974190c1230ded))))) (q (q (q (q (w 0xaf408a82a10f3e 0x1c0436e81fb0fa6 0x1bcc21082e88647 0xb2416382c50eca) (w 0x22c37b87050e02 0x20444228587049e 0x154419142e9841a 0x1c1436e826f05d2)) (q (w 0x1c12191c0070022 0x10fc2da85470fd6 0xb1419186fd02ca 0x1c10686dd0596) (w 0xb14441432388b6 0x21a43f543358596 0xd664d586f28693 0x1d9401a82d90de5))) (q (q (w 0x15443d0884503be 0x3740d081150586 0xb1c162899d0f3e 0xf14497435d83f6) (w 0x1bf419489ab101a 0xea413c83350de6 0x21142c3876d0ffa 0xc8416185510ab2)) (q (w 0xb1437b835d0cba 0x9bc38081fb058e 0xd6413c435d8e0a 0x211416382c50752) (w 0x1db419a86fd0b0e 0xd44e285e686b3 0x6844b381df0496 0xf141ac865d110a)))) (q (q (q (w 0xb2c24e84c1041a 0x9bc38081fb0592 0x92e2e785870f42 0xd3c0cd81570de5) (w 0x44c0868035022a 0xdc616382c501ba 0x1bcc1e288a71169 0x19741d4827906b2)) (q (w 0x93c0af808b06e2 0x1bf412584930fd6 0x161c3b68795066a 0x15442aa8811108a) (w 0x9bc1ae82a1057a 0x7ec16382c50e0a 0xc8c37f86dd0e02 0x6841a4424b8d2a))) (q (q (w 0x151c49885db0542 0x24e42da855b09ee 0x7ec16582c502ca 0x1e6a1acc26f0e02) (w 0x12a4273844d046e 0x19ec37c815f02c2 0x64403441618e02 0x17fc25487d5031a)) (q (w 0x121c1ad805b089a 0x150c01a88650912 0x7ec124834903c2 0x11cc08a82b90e02) (w 0x1a541ac86fd0436 0x9340fb8afc831b 0x14c43d088070b86 0x11cc2958161031a)))))))) (q (q (q (q (q (q (w 0x6840dd821b034a 0xa0c001867b0df2 0x1bf4137870103f6 0xa8434a86ff06b2) (w 0x187c0c789da8007 0xf1405884a90faa 0x12b425f84c1089a 0x934045820d04fa)) (q (w 0x45415c824904a2 0x1bda0b0c8070f2a 0x113424584c30812 0x170c0b0815f0952) (w 0x1c0429887a10f2a 0x93c058861e831b 0x9f406c820d0186 0x130c25683c5086e))) (q (q (w 0x1e544038589097e 0x17fa058c1150572 0x122c1ad805b00d2 0x67c0cc80b10b8a) (w 0x12a4526819d089a 0x77c0af80350142 0x7ec001818d03ba 0x1bf415c826f0e02)) (q (w 0x1bfc34a870506b2 0x67c0584003822a 0x284254819d089a 0xaf42aa816102be) (w 0x9bc38081fb0006 0x1c141ac86fd0572 0x9f2001c6ff0d2a 0x1c1425f84ad05d2)))) (q (q (q (w 0xa5c13e405b8572 0x9340d0820d0436 0x1134254815f12ce 0x1e84408879500b6) (w 0xc16185510aaa 0x9bc1ac86fd0572 0x1c0436e81fb0e0a 0x92c34a83230dfe)) (q (w 0x16e3b286f68007 0xcd4034c5b30afe 0xb1401882b90dfa 0x1bfc3808695058e) (w 0x1b1c2638003036a 0xc18640b18006 0xec41e686f681b3 0x58637a82c9058a))) (q (q (w 0x6362c5880300b5 0xb14058870502c2 0x6ba058c701058e 0x1bfc37e81998572) (w 0x1a540da80d9066a 0x1f0405886f30006 0xb141ce41a58b16 0xae41cf41dd8592)) (q (w 0x86e032815c83ef 0x17fc02682390652 0xcd43b685c3152a 0x77437a81f70dfa) (w 0x3640d286ff0e0a 0x1c0434a8249036a 0x1bdc05886f30006 0x57425983a083bb))))) (q (q (q (q (w 0x9e40fbc2390652 0x6d406c81a50dfe 0x2c437981dd0cba 0xe840ae40038006) (w 0x4aa058c2390652 0x2c406cc1d3083a 0x12b43dc87048163 0xb2c16280790536)) (q (w 0x2c41e287010dfa 0x36411c88a50472 0x24e442581608163 0x1c0416582c50e0a) (w 0x287a058c0b10dfa 0xc3400180110652 0x24e2058c0b106d2 0xb1c162870500d2))) (q (q (w 0x1bcc38086fd0596 0x4b44a440698162 0x1bdc31e876506ca 0xb1c16283f70806) (w 0x19740c682788163 0x1c0416382c50026 0xc507806903ae 0x1d944be899e81b3)) (q (w 0xc8438286f704de 0x364044865d0dba 0x6b438082c7058a 0xc26386c70022) (w 0x20ec03880ee8113 0x6b404486f30652 0xc26380110d8e 0xb1c162805a8007)))) (q (q (q (w 0x39418a88a480b7 0x200c02d86f300e3 0x1c1401881610b16 0x74a02dc7010572) (w 0x1a4001805b03ca 0x16e15c80308007 0x2084034c3cd0e09 0xb2416382c506ca)) (q (w 0x3660c986f28113 0x1bdc00186af0112 0xe2a044c7010dea 0xfc406d865d09e6) (w 0x16541b286dd0162 0xb1c37b8765108a 0xc3578701058a 0x11ba058c0890472))) (q (q (w 0xd6c0a5412b8572 0x188c1c5414b87ee 0x52c2fc8035020a 0x31c06d865d0246) (w 0x1b743e488a507ee 0x8e437b80030d5e 0xbc405886f30112 0x1abc04480b10de6)) (q (w 0x3dc30f40898006 0xd9c07689108163 0x43408a81390bfe 0x1abc05682c7058a) (w 0x1abc06c80d30006 0x64c35740d38006 0xd448740d98006 0x17fc4018139069e)))))) (q (q (q (q (w 0x20841d883670b16 0x1bd416482c7058a 0x36606c86f301a6 0x1abc06c83cf0161) (w 0x1bdc06986f50006 0x1bcc12287008163 0x4b416382c50326 0x1a400186af0dba)) (q (w 0x131c10f86c680d3 0x34e00186af0112 0x23c453782b102a9 0x22426386c701ba) (w 0x34c12e8263031e 0x18f403486f5015a 0x1bdc00186af0162 0x117c4b4869480d3))) (q (q (w 0x64c26386f30d8e 0x48c16382c50116 0x1abc36e80690cba 0x2c604486f70006) (w 0x11cc38085ad0e09 0x4416582c509fa 0xc35781930de6 0x34e04484c70d8e)) (q (w 0x36613081fb0e01 0x1a5402483a90b02 0xb140c986f301a6 0x1a432e8123058e) (w 0x1bdc00186af0dba 0x2c404486fd06d2 0x26ac0ac880c8163 0xb0c170810681a7)))) (q (q (q (w 0x1c02076c55b0a1a 0x3de16382c50eca 0x156c2eb84fb0581 0x79c2c0803503de) (w 0x5d40d680f70a5e 0x197409182c7058a 0x1bcc37b86dd00d2 0x1b1c05880110326)) (q (w 0xc3578089098e 0x160404580d88113 0x1a541d4845f0092 0x48c0c986f30112) (w 0xb1437b80690cba 0xc35786dd058e 0x1a606f825e8007 0x113c23e8491113d))) (w 0x8986ca 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,436942665992095992667242470617527246651421),(1,67),(2,1787965338231586822),(3,1917106),(4,8671010163818981802098),(5,1753174),(6,589388002770738417019819339684221330645021),(7,15704932439),(8,1917043),(9,69823362131476081516896302),(10,12987016787981905813536),(11,15436537953),(12,118210050646062),(13,12483534963),(14,12215115830),(15,544724750335511681091605094414),(17,15772262570),(20,11437274089914821189654),(21,128655343992865),(22,1425454),(23,945838393240854617),(24,15168364658),(25,1544801199621603384),(27,15054083457897556656150),(28,127005874454574),(29,63474287771010812611256352),(44,129202213765184),(45,129208120172658),(46,10671562897),(47,102816283877533),(48,18777373921610477701906416211834716191),(49,20106906193156853304402915175497547814),(50,129206509445262),(51,12550856818),(52,129205167120559),(53,31435871731116696058249230),(54,128655343976476),(55,36573843362474465589395478),(56,129208120107122),(63,968376734893424754),(66,8486344543255389225080),(68,2454456322406842629050850762940448),(71,12550815901),(78,2398324453952106733582),(80,1058472919313989746),(81,83567246057496),(82,1058472370632253582),(87,124259243802738),(91,581900130225930512271197724686),(92,127008022716566),(93,2271889873847502041422045460684834),(94,1851506),(95,7969808679346279465096),(96,240186967199498103152007438358),(98,10200817688),(102,19949415999091713996046342),(105,1040453024387555530),(112,119309226369078),(113,837753097937174585),(114,129208119681138),(116,8486322012607902048303),(117,390660774542806199975480254115423709274138),(118,1072108970650359255324858507286),(119,15772385487),(120,18777373921608059924054163248659177506),(121,91281500151093737711550502),(122,819738702582046743),(125,1058472920589369458),(126,269902968788146322503121567778),(128,1967611635298214628990811881299983),(132,1058448728514576498),(140,711654509541597217),(141,1035946125621125294),(143,10551893430268634284049),(144,14228750536),(146,10470228001),(147,1053959973032108121),(148,10470162465),(149,129208119910514),(151,10201727009),(152,7261672152790878712977948169396254),(155,87421711753358),(158,119311441690777),(159,57128054056024804384047118),(163,247723820377620494),(166,1810632),(167,70729023352407690131652624),(168,8523229028602338467990),(169,86743637538542289527496718),(170,12081004712),(171,113811467223155),(173,113813010727054),(174,14094516424),(179,71946493708433412669367604883407241247),(180,788217906391629969),(181,34456821090474779031453702),(182,1067469673812541582),(183,849263441162063704976221536281),(187,15237537589268316872726),(188,1035945575864393792),(191,1053957774009122844),(192,71946493676246668789299004826024402958),(193,526983834202955827),(194,124258908258418),(195,239478555724302879372056982676053456799775627191435274),(196,56220917365828906513711120),(197,963883580156223566),(201,1695927),(203,279794095952431733781381193750),(204,8671010159969348993138),(205,463043377573595008880301309966),(206,127008761127078),(207,1908873),(209,64473683330876377718920003313610309666),(211,1277980),(215,1058470171139063982),(216,100066161795102),(217,1053944579131490446),(219,1396207697397170198),(222,91277921235013572783104045),(223,279803768244540444497489870862),(224,1360181098931675150),(225,720663362091008142),(227,97863179329587),(228,100617059360865),(229,842273745968218226),(230,1589806406348177440),(231,129205167054968),(232,102815746965618),(234,14094499994),(236,102266795671609),(242,1917115),(250,12214730809),(251,129207046365298),(252,1035946125620854898),(254,103367622153040725921095702),(258,1058448728715903022),(260,128658296356969),(261,13208904651217364893760),(265,767611684168065468537604784168),(266,819742001720664094),(267,279803768576604373966018437152),(268,14765482098),(269,1058461375046172814),(270,1058472916629209118),(272,102816619585650),(273,12282388594),(274,12550824050),(275,711652310518538270),(276,299615645461932312132623532057),(277,103366957998188231465033759),(278,1040449725516693654),(280,968387729674125455),(281,29319845686869884500394006),(282,118209714733110),(284,14430134386),(285,8670789432453135515671),(286,16443154546),(287,8486430098996811202592),(288,115462613713011),(290,34155733468823776722993184),(291,463043376060961994285355622414),(298,102816619552880),(299,927828391099752463),(300,11437526309087280939033),(304,1072111387911702669827462397966),(308,123617129618052973334986786),(312,32947139713123221101887532),(317,36574286124867380379582496),(318,134155586650226),(319,12416630957),(320,1022573837773095336522956595222),(328,569514683359232170312969084960),(329,103366958025213128301256783),(333,134154512908402),(342,792351447361022664150499065888),(343,8523413693229088161951),(346,995413729243398294),(347,14832353313),(348,129208120270962),(358,118207835979890),(359,14794739153262386675778),(360,98967926169768),(361,747675611052908593),(362,116562259992721),(363,14564376781),(364,129206509060238),(365,129207180583116),(367,12214255649),(370,100065759207481),(371,117570471175457090184601610),(377,995410979054829682),(378,1657439569421598768),(379,1035945575932575886),(380,115459325378593),(382,106391301806169801298804766),(383,130568453148416927244681254),(384,299615645461887276137289482254),(385,124808731189362),(387,12618117929805699014681),(389,1040455772965273766),(391,128107534303346),(392,14295916658),(393,26297162157928485549760526),(394,1728626),(395,279803768724178316658479456278),(396,63474287563835883835883534),(397,130869429999517199419834399),(402,255041945181199821217651351566),(405,113256207884352),(407,13245271208861257801798),(409,118211057238130),(412,1271282688770091462077457424766480533688680471),(413,63472184558449734371762190),(414,11806208973589243486237),(415,927828392173494287),(416,299615645461932311582196629529),(418,13892968607),(424,1035941171509780551),(431,255044967790932804961032200217),(432,3579060206902842753046),(433,123314603015258981840576578),(436,15436898419),(437,124259109388402),(443,995409330659524750),(447,124259244089458),(450,118761685827698),(452,1040449723704721522),(458,13557522546),(459,532377691032703401500782886926),(461,846820507706706249576388157522),(467,134154512719986),(469,12987543773460409483296),(477,14765236338),(493,96722588789153246367678496),(496,10469965857),(498,968390482211307670),(502,129205167120498),(510,30226576963107594317611036),(514,14094147738),(515,1693488165703065656),(522,117660227362905),(524,194621209395299),(525,124256962101362),(526,15705358563),(530,128655343878160),(533,846820506821127387566534443087),(539,1099007517198532722),(540,279805884528870633537433624608),(542,31435871654537908059422734),(544,837722862441324602),(545,6774587281134563385326454354542662),(546,96722736381093845670412320),(547,12483190880),(552,33618105942557975103727775345154343363488505921565),(553,10604445729),(554,463043376061025054576750100511),(555,13282196222757367775272),(556,53175407729985312266331972087153311776),(560,111229661834623443360555056),(561,34155733468823776454246414),(563,130305953980587),(567,15168102514),(570,151046518514938761147261861910),(571,10884029392041627942946),(573,1917111),(574,279805582297415733729571758112),(575,711652308370792478),(576,7932924208287813410846),(582,11142617126028152455182),(583,1396207697464320050),(586,93696068076206599713513494),(588,8486213898727913283599),(589,102265185525790),(591,11806970149549589790752),(592,34155991763778151293124625),(594,1042382087290659613793833115686),(595,1053945128820097138),(596,1058473471284396146),(597,120960776331378),(602,1058449279075696686),(603,118761685434482),(604,100616455315570),(605,111225640025567413313937456),(606,11843201539279130247199),(613,224308023345210),(614,13825605713),(615,1916979),(616,827014072463315075702471385119),(617,12282224673),(620,711654510548230177),(621,102265051283517),(623,87421577461793),(625,1751936541212622854),(626,1053960524130369650),(627,14315123789751604543522),(628,126454307012641),(629,1058448728716075162),(630,1842008533760032774),(631,9664659489),(632,102265050841121),(634,3514655),(635,3547439),(638,1062978719843836079),(640,279798327561762288056119066655),(642,3514649),(644,14206428078128464511811598),(646,3547423),(650,12214599737),(652,14499591230488700059682),(653,108202661326189092844003375),(655,14499591248083033849922),(656,217710953578554),(657,12617998506),(658,1801504180029521972),(660,963870386419859479),(663,1058448728514674830),(665,3481903),(671,2892087),(675,3547447),(676,129206576603151),(678,13872496542763753201720),(679,14508844018487257410486286),(685,3547457),(686,13097638680886774136866),(689,100957481266335730660638790),(690,3252579),(691,14942313105852063088706),(692,15052993570294320398402),(693,129206173704365),(695,127005942538415),(700,1860102650487038022),(702,24181431311140196295327758),(703,3514703),(705,11806425149670160719904),(707,3383639),(708,3449175),(712,500915750973232424705161973518060919259202),(713,11806208973589243494429),(715,14765711547),(718,34156139369260889183739936),(726,299615645646426784365235789894),(728,31435871654542306642878486),(732,297137347494716231541116469282),(734,11806461178467179749408),(736,12618009843414642122777),(740,837753099548024890),(741,819740898450939932),(744,10588822942266880737311),(746,34155069282443334821085215),(749,11142297321521979711530),(750,3449191),(754,113811198836895),(756,299615645461891771489036132384),(757,129205167022126),(758,127000640020519),(759,128656954998938),(760,19647258430245742634549270),(762,96768164479022),(764,129206576603278),(772,255044967790932805512935850016),(779,36574286124867380446691360),(831,26296202859679909463449626),(843,100616052662426),(845,279794095989347741577211330592),(846,34156139369260888915304480),(847,12987052816778589241376),(848,15772278877),(869,963872582959571002),(872,1884256),(874,15704998003),(899,12987052816778924843040),(910,1589801458478759958),(933,34154552733070276633559054),(944,26296534923593984359268377),(950,3383655),(952,13577312604388730609711),(953,3383583),(954,2629919),(957,299610809352780439751368302624),(958,126451421356128),(959,126454038577241),(960,69518842983037269615321177),(961,19647258394225192691089440),(962,10201464921),(963,12617998487),(964,1058442131310518414),(965,34155991687204313848086545),(966,127008023109787),(967,2941215),(968,19647110820264355939172366),(970,3449209),(971,7600878300365559554063),(972,10201014327),(976,3383599),(977,7600743172038122463310),(979,36574286124865180886564896),(980,10551893420373096783894),(983,279803768576604364068803043350),(984,11437373169657520111647),(986,13872496536165005320217),(987,36573843430029008950460454),(989,103366643802285),(990,33853022344527157685223464),(993,23878056036510077672480790),(994,83567246254135),(995,14765670559),(996,129207381934287),(1000,122105197422654854925770786),(1001,11806425149669892284448),(1002,8560329705972183711912),(1008,1589895470011703334),(1009,127008761258150),(1010,927841585306673206),(1011,1020099166546597742856454406176),(1012,15975173134247602159645),(1013,11437526296992653131814),(1021,115462278439071),(1022,3514721),(1025,3481935),(1027,3449143),(1032,3383607),(1033,36574286084320138514333728),(1034,240186664156269352916145717279),(1035,195611453197918226425913270294),(1036,1292580927314640918),(1037,26599578080272879938953242),(1039,2547999),(1044,117659958714422),(1046,14315123807345938333762),(1047,10134224954),(1048,12987052816778052313120),(1052,12215058489),(1053,1062978718233223343),(1054,932341340804694166),(1056,19647258394225192422604814),(1057,14429716639),(1058,3383631),(1063,100949475365906288218857546),(1066,128653464518689),(1068,13208413754460270542886),(1069,19647110820264355939139598),(1071,14508844000472858901004302),(1073,102816686727321),(1074,3481969),(1080,111225344855148633803726895),(1082,6862832853051513225232),(1083,13872496542762679066649),(1084,19647258394225192691040270),(1085,15772434639),(1087,13872496542762075086873),(1088,927825091356991543),(1089,13208332681418425950255),(1090,102816283967647),(1092,129206509420686),(1094,13872496541113814548536),(1099,14430060731),(1101,19647258430258388293386262),(1102,14765670587),(1104,842269349196808334),(1105,1058448728514699406),(1106,129206710821018),(1109,9664077871),(1110,927820692370874383),(1111,1035946125889749142),(1114,1044962121573064870),(1117,128653061865505),(1118,571996609764109550677863374870),(1119,1035928531555958934),(1122,113262180851790),(1125,12987016787981636993041),(1128,15772262554),(1132,12986944727638752886809),(1133,118211594494102),(1134,118211661480048),(1136,1802442),(1137,14094540954),(1143,16926990841650492131688462),(1145,8670992143371883397274),(1146,34155733486843123370377230),(1148,29319698144468883111936022),(1149,29319845682389375690997777),(1150,29319698112917294823981070),(1152,123616834470152191827386402),(1153,1040449725517127830),(1155,15772434637),(1156,279803768724178326555694850080),(1157,788217356233130129),(1158,102816485294234),(1162,16926990841650492131721238),(1163,29319698112917294823981078),(1164,13577312604388730871887),(1166,123314123386407213708361757),(1167,10604478497),(1168,16926990787607296603275286),(1172,927828391167139870),(1174,34156139369260888311283782),(1176,11806425149670160793647),(1177,11806735945873540644896),(1178,10551929453568162258970),(1180,13208413754460270772294),(1182,29319845722928921377816598),(1184,1035927977369919527),(1186,12550750365),(1187,102816619479190),(1190,11437373169657520209951),(1191,1058449279075868826),(1192,36573843362462369485094944),(1194,62266395009593959575568431),(1197,120959836577951),(1199,10671562894),(1200,127243907144476693860114454),(1201,118761685926043),(1202,86441110935733452277014553),(1203,11142342363015744405542),(1206,34155991687204313848217632),(1208,127008761110703),(1209,827042477460455760500823244872),(1212,108202698242195238399959087),(1213,1058456975590146147),(1216,1040455772025569327),(1221,465561775529117575319551556915063255744546),(1222,113643491624268673533354039),(1225,121508585685146),(1226,13208332681419566997542),(1227,103366643867802),(1231,96722736381154319414001696),(1234,85769423691809),(1235,134705946730703),(1237,127008090284239),(1238,1062970472500002995),(1239,10551929453568162258958),(1243,927841584031473721),(1246,1040428282691272873),(1249,6457076583911337951382),(1250,14429708430),(1252,1040432681274695830),(1255,129207784562858),(1257,510079051633395754579089604622),(1258,14161272974),(1259,13557293213),(1260,1035927976296177703),(1263,87421510402063),(1265,74051170959814380025741344),(1269,26296202859679909463449614),(1270,12322934001327489499150),(1271,113254932553775),(1272,279805884750272098667825020966),(1273,927828388952268815),(1274,10738720921),(1276,12483190848),(1279,13557530811),(1280,1040455773099507878),(1282,4665484102188652763256395961466894),(1287,12550774954),(1288,129207784300717),(1296,13577348635934797389872),(1301,10201276503),(1304,14362542169),(1308,128656686399566),(1309,13872987473606244515896),(1310,15704998008),(1311,12987016787981637378080),(1312,128655343992862),(1314,128655344189494),(1315,716156463458951214),(1328,13557522589),(1329,7600896314764337471503),(1335,102816485359770),(1337,8486430115490425069607),(1340,129206509420559),(1341,1035927977906790439),(1345,98967590600816),(1348,837753100084912186),(1349,15704997952),(1350,1035894442332856384),(1351,12987435652984156684320),(1352,15704998000),(1353,128658297012326),(1356,1040449725315760209),(1358,279803768576604378913216659487),(1364,129206508961863),(1365,102264246001680),(1368,102264782872600),(1370,128655343943704),(1372,12483190896),(1374,14362214489),(1375,12483231859),(1377,117660227149882),(1379,15704997984),(1380,10551803340134145040398),(1381,14497276087),(1385,1035946124346056878),(1386,116010759012502),(1391,1950076232918024206),(1397,819738700904136727),(1398,34155991687204313848209440),(1399,113261912113209),(1401,127558852329543),(1403,710614156725252678529719926816),(1404,8296213649545309759541139105619982),(1405,12987016787981905428497),(1411,102266796138550),(1413,1072087206259336866963938205728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2565329 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b5a01bc4ed006d 0x87c12d40b184aa 0xd40f7879104ca 0xe40d6852f03ce) (w 0x4206cc17503ae 0x5c223406980d2 0xb4c156406980d2 0x168401a808b0ab6)) (q (w 0xe451f88fd122e 0x3de1b2817503ae 0x3dc1e28acb0829 0x36446280b1088e) (w 0x64c263801100d2 0x7ec1fc845080d3 0x2ae431c806106ca 0x2afc262801b088e))) (q (q (w 0xc26386cf0cee 0x144c3b988650aa2 0x27e44628a63020a 0xb40c984c701fe) (w 0x2ac116406980d2 0x1c72058c11b070e 0x47430b840d0926 0x277a06cc273011a)) (q (w 0xe1c15a411b81b6 0xad2091c8e10802 0xb74122414b87ce 0x23141c383c3005e) (w 0x247c2238ab9157e 0x46c091831d0036 0xbe00881230652 0xb429788a302f5)))) (q (q (q (w 0x48e24c8a728237 0x44193814b0b2d 0xbe0178897005e 0xbc2cb84d70f0d) (w 0x111c1ee80d88297 0x2c1c32c8ab107ee 0x2ac054809f07e2 0x131c55f838700e6)) (q (w 0x42017c02f0296 0x24340aa40238046 0x3660d688a31142 0x8e41e182eb03f1) (w 0x56619483328297 0x94c3d8802102d5 0x14342a38935135e 0x81c01640218006))) (q (q (w 0x5ae38e88d882c3 0x5ee09a81cd15f5 0xae4254840704f9 0x944106815f000e) (w 0x6364038795049e 0x69600380790599 0xae425b890701f5 0x138a0d2c1a5035b)) (q (w 0x6d600180470082 0x1ef20e1c1390385 0x10da0e6c4af0962 0x265434241d3847a) (w 0x3620a1c1430292 0x26bc49a8035018e 0x18b407a816a8293 0x1c1c398416b8d7e))))) (q (q (q (q (w 0x88454841dd87ee 0x22fa0f3c011000e 0x2ac0d6822104aa 0x2374457420783ce) (w 0x2ac0c981ad040e 0x37c058420783ce 0x64c1038ab904aa 0x81e06f8ab88163)) (q (w 0x1e426380e5000d 0x22fa110c0df0dae 0x8b603c807303ae 0x1834194811f0e25) (w 0xd40f487890ad6 0x6a42a887731592 0x90c0c78155067a 0x1bb412e826304ca))) (q (q (w 0x47c116802c823f 0x31c237841d0536 0x19b403d807900e6 0x136432680df0dae) (w 0x2ae406a80db0dda 0xd0c2fc411f81be 0x7e420e82db0f92 0x1e403980af096e)) (q (w 0x11401b41a980f6 0x1f243898351007e 0x16242ca875b03ba 0x24d42888773000e) (w 0xd40d48723012e 0x1ec03c80c70d12 0x47c35f80db0cda 0x1c4a01bc003040e)))) (q (q (q (w 0x7e0ee87c9003e 0x7e40a5832902b9 0x1c3ad801f0e46 0xdc08287730b2a) (w 0x1ec03c8073018e 0x1afc3a680db0cda 0x36c48f8207023e 0x185a00fc22101aa)) (q (w 0xfdc3ad87310f0a 0xde316875b04e6 0xdc336811d0e61 0x1d4316829b095a) (w 0xfc416680a9013e 0x136a01bc315003e 0x1afc376877b080a 0x7c1f883f70eb6))) (q (q (w 0xdc3988723062a 0x7c20289a50d7e 0x1a01bc6ed062a 0x11bc39880170572) (w 0x61201bc0370446 0xfd401b822511e6 0xdc0f2801f062a 0x168203ccab9006f)) (q (w 0x7d439181dd0636 0x75417c88db0eb6 0x1ee33686ed0d7e 0x47600f8157006d) (w 0x227400f88e30569 0x47e03c807d00ea 0x5aa0a5c4d7129d 0x1ec086813b03ea)))))) (q (q (q (q (q (w 0x1cc409683f7041a 0x1834202864d0dda 0x4b40a5802d11f6 0x101432687310dda) (w 0x1c4c2f7811f0e46 0xfd41fb831d023a 0x1f403c889d043e 0x227203cc01f00ea)) (q (w 0x1ee03c801f1326 0x1afc00b817304c5 0x1dc03c875b0ef6 0x47615083870e46) (w 0x2af40e682751025 0x66c0f887d10eb6 0x159c4168713036a 0xfdc1fc83fb01de))) (q (q (w 0x2a0c0be8731023a 0x29bc0d582a10c9a 0x1a2414f8299011e 0x1e4275802d0e7e) (w 0x48417d83870dda 0x7c468807b0706 0x7e001803703ca 0x7c04789a50dd9)) (q (w 0x7e01b8ab900f2 0xde09d804d0215 0x6b203cc1750971 0x4e40b4407b8152) (w 0x4760b282588217 0x1208fc09f077d 0xc2c840058006 0x4e600183fc825b)))) (q (q (q (w 0x20b20a5c003059d 0xc2b441698006 0x5f6001851e82d7 0x262a0c2c00309c5) (w 0xc173419b8006 0x6ae00182708353 0x3320e6c0031239 0xc0c040cd8006)) (q (w 0x7760018af88303 0x1820c3c003030d 0xc1b140618006 0x7c6001833883d3) (w 0x59a006c0030019 0xc07841678006 0x3ae00180ea81e3 0xe22000c0030001))) (q (q (w 0xf3c1af40038156 0x25c40c8934840f 0x8b611c83f08443 0x13020b4c18502d1) (w 0x180211ec26f092a 0x242a121c04b00a2 0x26c0e142458136 0x92e1b2833a8387)) (q (w 0x2e2126c08b04a5 0xc142dc40b98152 0xb041618a3f045e 0x2722117c5510b2a) (w 0x6ac48c415182a2 0x95610081ff08ae 0x48212dc09f096d 0x8e41d3425d85de))))) (q (q (q (q (w 0x7b40ca82d084bf 0x35417c419583d6 0x196206ac91f070e 0x7e208bc639022e) (w 0x100c11641eb813e 0x98e08a884283db 0x6c263811713f1 0x35613180d4822f)) (q (w 0x45442a89f51175 0x14403b811084c7 0x4b6096801484e3 0x149213cc08b0349) (w 0x20418483310296 0x103443f84c30106 0x176405980b50822 0x151440885050ffa))) (q (q (w 0x1c008820d049e 0x71a040c3dd04e6 0x59428d8253041a 0x2ce3d4802c8107) (w 0x236413d81770b29 0x52e15282c0816b 0x16620bbc1f111f1 0x1dd40a441c7831a)) (q (w 0xb2129c02d133e 0x52405940d981b2 0x162411e83b28167 0x61a0a4c795100e) (w 0x61e28284f50aa2 0x272204ac0950309 0x8ec3584195832a 0x1c1c38b423b812e)))) (q (q (q (w 0x17444d7423d802a 0x5d40a8819484f7 0x6561ea816a82a3 0x22c04b81ad0015) (w 0xa5e0558150835b 0xd40558ad5072d 0x2b0a055c175052e 0x122a14bc3c51356)) (q (w 0xb2117c365045e 0xae44b8429b82a2 0xab62ea802d054b 0x40c2aa82890b79) (w 0x187215acaf7031a 0x9942b742c1860e 0x25407642c58586 0xb1410082bb09ce))) (q (q (w 0x156c0ba80ab0016 0x5403085a1005a 0xd9415582a901ce 0x1a400d86390192) (w 0x18636786770dae 0x156400087fd0d3d 0x18e403083db0003 0x1b6c367845b0036)) (q (w 0x1b5c36486cd06ca 0x61b2800080c3 0x6142d0804515bd 0x39c06480150352) (w 0x245c1ec81cc80d3 0xf640ca40958466 0xfc2be88fd063e 0x139c03480950352))))))) (q (q (q (q (q (q (w 0xaac15482011202 0x401fc5bd0586 0x1aac0ec801b0c72 0x19dc367845b00c2) (w 0x1b2436683650db6 0x170c11740618dae 0x186263806080d3 0x60418e858113d9)) (q (w 0x3fc53181fb016e 0x2561b286770d9e 0x6b4055c1c70d3d 0x16c35581d90016) (w 0xd9404a802d054a 0xae436d86cd0dae 0xa2449a409580c2 0x2de2aa85110b7a))) (q (q (w 0x4aa073c26f031a 0x100c1dd40ed80c2 0x61606586510257 0x52e2a8814b00d1) (w 0xa8c10782671135 0x7fc10085b70a32 0xf1c432814b04aa 0x245c11985130ee6)) (q (w 0x1d6c1b28185126a 0x10d43a3868d0d86 0x18da0c2c36108b6 0xa242ad84050b7a) (w 0x16841bc80c70196 0xd9451f80c1122e 0x2c0c283cd003e 0x2c11d82b90062)))) (q (q (q (w 0x18415c80ed0062 0xab439840c1812a 0x63405b800a830b 0x1ad428a8031035a) (w 0x2540608735030a 0xad204ac0610572 0xc40d6800b079a 0x1c4c07686b115de)) (q (w 0x25436487170e12 0x1522030c0610572 0x64c030409586b6 0x2c1c04b8148816f) (w 0x2c1e687070b32 0x238419483f701a6 0x2dc55f84470652 0x186030807100c2))) (q (q (w 0x57c079407193f2 0xb7414784f70142 0x1a7c23188fd0b42 0x16c4f9800b079a) (w 0x1bc436280ff0072 0x1b7c37686e30656 0x28201cc07100c2 0xb741468547036e)) (q (w 0x1a7c47c89170b42 0xc40d6800b079a 0x1c415c80390d5a 0x1b8c37886c50656) (w 0x3940ad403980c2 0xe4194807100b2 0x3941b5403980c2 0x6342aa40618572))))) (q (q (q (q (w 0x3fc08b40718b7a 0xdcc1a940a18072 0xadc1dd40b785da 0x3fc069c91f0183) (w 0x1d6a01cc0a10072 0x2462050c707047a 0x42072c4270852 0xe451e40ed8072)) (q (w 0x6160ba81b282b7 0xcec01a8a63005a 0x65636480ff0472 0x41c01680350309) (w 0xc0c19d41858f5e 0x5d40a880351402 0x1240fd818082a3 0x6140458151005a))) (q (q (w 0x1a7c00385a10a1a 0xd940ca800b1586 0x19dc36486cd0dae 0x56c07680390d9e) (w 0x31c065817e82a3 0x1c0f3830301ee 0xc00583cd1472 0x17540f3400392e2)) (q (w 0xe4001802d1472 0x2b1c0a8815b01da 0xe407f802b0072 0x24e04981068007) (w 0x2914073c09701cd 0xb3400540f78016 0xf1412d8a8882a3 0x1664045818c82eb)))) (q (q (q (w 0x5d40bfca3f034a 0x2aa0bac1d90d56 0xd940ba800b012e 0x1b2435581d90dae) (w 0x2ae001815b01da 0x22c48a828900e1 0x9bc00381a5041a 0x3b405580f7046a)) (q (w 0x2b1c01c800302b6 0xe407f802b0072 0x942055c1930007 0xfdc0af840d0a7e) (w 0x1e34187822d116a 0xf1413789030116 0x3de4d582350472 0x5d605580391489))) (q (q (w 0x204424185d91319 0x16644a682c30d3e 0x1c0c6820d0aaa 0x25c13780e70dae) (w 0xe407b800b02ea 0x3b40ad80ab0006 0xe40158039158e 0xe4545400381fe)) (q (w 0x76401f40038006 0x18e400080170d56 0x116c36483650036 0x1b5c33b86cf157e) (w 0x80c0bd402b8006 0xffc0b6804f0bf6 0x64c47081d907ee 0xac0d7832908d6)))))) (q (q (q (q (q (w 0x131c00183690dae 0x3f2015c011088e 0xaec510848b038a 0xfe227827504ee) (w 0x6fa015c02b13f1 0x1b2436b8005008a 0x107422d81590a42 0x1b3431c80c90062)) (q (w 0xccc202808b063a 0x19dc0638239059a 0xd9408084628157 0x1b5c36680c9879a) (w 0x1b4c0c986c905c6 0xac36d80ab0016 0x101431c40e78006 0x1bc2f18379001a))) (q (q (w 0x1b3404b83cd131a 0x1aac0ec86d7089e 0x1b4c055800b01ce 0x31c01580030db6) (w 0x1be00b86d0801b 0x25c0a840ab8006 0x172c31b889b0116 0x1cd4401884e81cf)) (q (w 0x1c5c17183b70b16 0x1d6c3618329012e 0x3b618e8751147a 0x16f407bc7e50d3d) (w 0x163c2c3855b0b2a 0x254207ec3cd0736 0xca435e820904de 0x3b436883cd01fa)))) (q (q (q (w 0xfcc11683790016 0x2ac0738403080a 0x1324065828d0512 0xc07f80c7001a) (w 0x1ff4096400d8056 0x15641ea83d910ca 0x113c2de89510aae 0xdbc3c540e786ca)) (q (w 0x40623a85f081db 0x1942096c32702b9 0x92c39a40eb81d6 0xfdc25541518eb6) (w 0x56651f8015078a 0x18c4096c12d0279 0x22c04684b711b6 0x5642d0850d0206))) (q (q (w 0x56e11c875b0e6a 0x40436681590dad 0xd1c2ca81f90116 0x22ba0b6c23504de) (w 0x5b43b981030116 0xd1c11c823502b6 0xd841b2844282b7 0x206c1c687350142)) (q (w 0x1d6c36182e30442 0x2ac00187470ea2 0x16542898803068e 0x5b600681030ee6) (w 0xf340fe8a3f0e99 0x16242ca816d0da2 0x8ec08185110ee6 0xc1a3815b0016))))) (q (q (q (q (w 0x116c01580ab001a 0xfdc20180ea82b7 0x3bc39a868d0e8e 0x1c5c0fb800b126a) (w 0x1882075c6db0d86 0x23425b88db025a 0x9bc36481010116 0x4b611c823503ee)) (q (w 0x1b24577823b0201 0x24020b6c02b0d62 0x28ec2de82c3046e 0x1aac0ec86d70996) (w 0x14443ca86cf0cee 0x1ad20bac7730aa2 0x165407783f70e0e 0x4020bdc1030ee6))) (q (q (w 0x40c0ba817b04de 0x40622d802b0006 0xbda0bac6a10e0d 0x16842868105006a) (w 0x40404b86b502ea 0x4b4005816d0652 0x34001815b01d6 0x2a075c02b0156)) (q (w 0xc4106826f0cfe 0x107451e8007148a 0xc00680ab01d6 0x5e4064400d8056) (w 0x18ec0f686df0016 0x2ae36280c70196 0xf0c20982dd0415 0x1db4081808b0062)))) (q (q (q (w 0x5642d085950a1a 0x1bb401580ab0472 0x3437880030dbe 0xf340f889168193) (w 0x32c064800a8197 0x1b7c376832b0156 0x1bc436286790056 0x3437180030dd2)) (q (w 0x269c12f82f68157 0x32602c82d90652 0x32416a837701dd 0x2ac02c83290bf2) (w 0x2a2c001800d0056 0x13c4bd4003801a 0xd4c1aa82dd1272 0x247c08b812a801b))) (q (q (w 0xb0a001c00301fe 0x1104364402b8402 0xae135802a809f 0x972022c0450125) (w 0x24e1df83c106fa 0x24a055c7a30e2d 0xb5c07d40c9827a 0xdcc188815c8197)) (q (w 0x16543b6800d05aa 0xc1a006c32902ea 0x2ac44640338066 0x1c4c38787171102) (w 0x9c4028821a8157 0x39422140eb8652 0xf1c1b2801505c6 0xe1c08f40158796)))))))) (q (q (q (q (q (q (q (w 0x5643f0803081cb 0xe440c1824e81df 0x163c2a3811c81f7 0x244140887681ff) (w 0x5da080c6211102 0x3ec43b410385c6 0x18a43a882730122 0x2ac0a181030856)) (q (w 0x151c2c3876d0f2a 0x10442d085950b32 0x1b6a055c00b1462 0x15a07dc61b0f6a) (w 0x75c029405783ae 0x12e025802c80a7 0xb2028c0510059 0x75c3ea410582e2))) (q (q (w 0x47641d802c822f 0xb208fc9bd0059 0x1eec016412d907a 0x56e0eb8ad28287) (w 0xb20b6c1d7035d 0x75c25341719386 0x5ee508802c82ef 0xb20c1c4fd0059)) (q (w 0x4240164185868a 0x216042802c8213 0x12320cac1cf0059 0x72401641a983ae) (w 0x6be157802c835b 0xb203cc0790059 0x90c016410b8216 0x6de122802c8367)))) (q (q (q (w 0x662075c0eb0059 0x1794016419983ae 0x71606a800a805b 0xfc404583f71279) (w 0x72618a80db021a 0x3ec18385ed04b1 0x3ee36d861b0b92 0x1ff40ba80c10231)) (q (w 0x7dc005898d0bc2 0x19a4227865b0cc6 0xc338866d0936 0x714149819a8183) (w 0x161c3fe8a3f0816 0x130c2ec85e1108a 0x100c3194119889e 0x198407384ab054e))) (q (q (w 0x4641e283cd038a 0x126c060865f1252 0x194c32c845b0cda 0x19a433886630cca) (w 0x92400181b10cb6 0x39e001849a8183 0x17d208cc36910f5 0x2aaa0cdc15f03de)) (q (w 0x1f4c0768ab1036e 0x18e427880010682 0x1b5c364844f0036 0x9bc36786cd0da6) (w 0x30422d84c713f2 0x2a08ccabf0232 0x17ec006c1f7001a 0x1b14366811901da))))) (q (q (q (q (w 0x1b6c227824903b2 0x45401641cf8da6 0x1552016c0c1039e 0x76436287d3094a) (w 0x59436d844f0492 0x219417a8356839f 0x21d43db85df05ba 0x71409a86cb131a)) (q (w 0x5940fd81cf01aa 0x1b140ec844f005a 0x1b3436986d70db6 0xd1c08c80030492) (w 0x17f41e684a0805b 0x113c0fb800d0dc2 0xca402c82f6801b 0x1bb40c2800d01aa))) (q (q (w 0x46437486f10dc6 0xb742bc400d8182 0x194444859502ba 0x2c1e6832902ea) (w 0x304028811903ee 0x454075415d8da2 0x2a075c0c102ba 0x15643fe81f702ea)) (q (w 0x46400f826f0fa6 0x25b20aec0eb001a 0x1df40fd874b012a 0x9240ae873113b2) (w 0x256075800d04de 0x5940268aa90f6d 0x275c2748129089e 0x275a094c26f0652)))) (q (q (q (w 0xf3409489a50652 0x156c15e4129838a 0x190c21d82a70b6a 0xca40b689d70826) (w 0x1cc44ec877d03f6 0x3ac04a81290e5a 0xb4060824904de 0x7dc0524095801a)) (q (w 0x296060811900a2 0xa9c16e8a791081 0x275c2098651087e 0x2c2c194816d0b6a) (w 0x28a075c75b03f6 0xf84099804d0386 0x29453d80eb09de 0x3404a87350ea2))) (q (q (w 0x360608249005a 0xd0430e805912bd 0x1ba437186ed0dbe 0x186c0db85fa805b) (w 0x13c227822901da 0x66c16140958da6 0xa142ad85470fd6 0xf344c689510bc6)) (q (w 0x29613789c50016 0x3ae06d83150631 0xd402581b3099a 0x9bc22780ed014a) (w 0x16843f48648814b 0x271405583ab026e 0xd9406082490232 0x3aa094c00d0e1e)))))) (q (q (q (q (q (w 0x1c3c1b28129006a 0xb41378095014a 0xb6060800d0232 0x1c643128a310065) (w 0x7c01686d08067 0x5e41e681c8805b 0x35408a86e30656 0x27d40514095838a)) (q (w 0x137a052c1150266 0xcc04d810d148e 0x1cc4384877d05c6 0x25413780a50e5a) (w 0xb408a80d5038a 0xb6060800d0232 0xd44af89c50155 0xd9406d83150632))) (q (q (w 0x343ad87350e2e 0x1b6c12480c10232 0x540054033805a 0x4dc051401582b2) (w 0x13bc1f081330096 0xb437887350066 0xf34081402d8182 0x113c0b280ef0dc2)) (q (w 0x1b8c376832b0dbe 0xce36286790dd2 0x73c2ed828b0d35 0x15443d081fb02ca) (w 0x5641d540958fa6 0x1ff404a870f06ca 0x3408c87d30ab2 0xcc137801f005a)))) (q (q (q (w 0x296016800d0232 0x29439680950e61 0x3408c803304de 0x142b94033805a) (w 0x16cc197857f0ac6 0x1ac42c8025008e 0x5e4227816513e2 0x1b8c376832b0dbe)) (q (w 0x1faa002c6790dd2 0x151c3648931050a 0x1edc2f182e30ab6 0x9bc2278165131a) (w 0x4ac2744025879a 0x11c012801e808f 0xcc06a81c5000a 0x116c08c800d005a))) (q (q (w 0xf241e88168804b 0x1edc04c8041065e 0xb8c2d8843d12f2 0x2764384877d03f6) (w 0x1a04394872d0e62 0x714002826f004a 0x116c124803301aa 0x28fa002c02d001a)) (q (w 0x16042d085cd002a 0x1c5c36d845b1616 0x1bc43ad81fb0ea2 0x28c01a81c2802b) (w 0x13bc1f08133064a 0xd940fd8015038a 0x1cd438b875b0ea2 0x3401680050de2))))) (q (q (q (q (w 0xb02002c1190182 0x156c17f400d82f2 0x42a00ac44f0fa6 0x4d42fd8025819e) (w 0xb636686c509e2 0x196402880db05b1 0xce00284c70072 0xfc404583f70169)) (q (w 0x5c45188ab10016 0x36c0db80b913aa 0xb0c1018aab0096 0x196400d86390002) (w 0x1b140ec86d70d92 0x116c36786cd0db6 0x1401984c70072 0xe424d40338492))) (q (q (w 0x131c0164041800a 0x2a016c0330082 0x5d419484111532 0x1b3400086c9052e) (w 0x1ff436d86cf08b6 0x2440a440338ab2 0x6c01986388083 0x1b140ec86d70fa6)) (q (w 0x131c002802d0492 0xb400d84f0805b 0x1ec10e402d898e 0xce002802d0072) (w 0x5540e9807d0835 0xae40bd81af020a 0x1401c821d00b6 0x1f413e4047805a)))) (q (q (q (w 0x1e5426084ad086e 0x1f4c01985551586 0x92436281d90dae 0x1401682b9008e) (w 0x1f8c106848e8067 0x12b42a3812104fa 0x1e9c2d08061120e 0x66436f832b147e)) (q (w 0x1b8c1e682b90dda 0x874023807b0016 0x146002802d0072 0x140168199008d) (w 0xed416e898080d7 0x22b40d440998116 0x57c04c81110276 0x13dc2c381210fc6))) (q (q (w 0x1654030890700b2 0x1ac36f8a3f0b42 0x1b8c1e680511072 0x1ec00582b90dda) (w 0x1401c821d008e 0x1e0a028c02d0492 0x7ec34d82850516 0xcc41cc813880d7)) (q (w 0x104438385930982 0x20443fe85510bb2 0x278c13e40998a8a 0x2643f5820d050a) (w 0x1ac39f8731157a 0x48417d87e302be 0x2c15c8061120e 0xe410e804700f6))))))) (q (q (q (q (q (q (w 0x9bc0198005005a 0x57c185403380a2 0x1b6c0358061120e 0x1401682b90eb6) (w 0x782028c6f1008e 0x1e840af81a3036a 0x2bbc090814b0fc6 0x1440cc8061120e)) (q (w 0x1d1c3ad873503f6 0xcc36d86f10d1a 0xb402382b9086a 0x1b22019c249000a) (w 0x12a2028c6d7042e 0x45a030c15f089a 0xae40cf84a90322 0x9fc0c7815480d7))) (q (q (w 0x87404d80c3017e 0x1ac01981150072 0x924002802d008e 0x67404d80c280f7) (w 0x45401c821d00f6 0x11c15c806b0066 0xe61248005005a 0x32c01c812b0249)) (q (w 0xb4002803301aa 0xb60af8af2800b 0x127a019c2dd0781 0x3e201cc75303f6) (w 0x1b52023c403010e 0x151c22c406b800a 0x263402585e30ab6 0xc4076800b0bf6)))) (q (q (q (w 0x1ac549841d089e 0x83451e86d70d8a 0x9240ec8005000e 0x622025c0030cb2) (w 0x2c56180fb1196 0x20442c387950ffa 0x15442aa8559034a 0x1b1403882bf0116)) (q (w 0x7640028a3d0d9a 0x1ee00186590492 0x1c03580750349 0x36c0964087800a) (w 0x266001865900ea 0xb0c10981ff08ed 0x8dc2ad85470056 0x13c51f87a70b42))) (q (q (w 0x21c56180990d92 0x764025843500f6 0x1b340038a3d041a 0x1436786770492) (w 0xae03586d70d8a 0x17ec01bc0db006d 0x24402888cb156a 0x1ff40058ac30116)) (q (w 0x15542ac8087031a 0x73c32c87d30da6 0x92400186db03b2 0x1b1436b802b000a) (w 0x13c2015c06b0d9a 0xae015806b0256 0x2544153802500d9 0x25407681270c16))))) (q (q (q (q (w 0x9bc10482630062 0x2a442648a931482 0x10745458a3d158e 0xc035802b000a) (w 0x2ad4465814e804b 0x1c43b087fd0116 0x192c2c982a70ab2 0xac2648a910256)) (q (w 0x21c0058007041a 0x1ac0028a8b04de 0x2ad401b84248097 0x1ff404580911196) (w 0x15542ac8a39031a 0x49c0258039042e 0x9bc13180870016 0x2b1c54884c91482))) (q (q (w 0xc0128a8b147a 0x1ac01580050492 0x960c9801c800b 0xc00281930cad) (w 0x2c1a012c005004a 0x2dc029402b800a 0xca4470814d00ca 0x198c10e8016806f)) (q (w 0x39c00280030cae 0x784016834c8073 0xe40018a40805b 0xe605c80168007) (w 0x36c14d8ad50075 0x13c04486d3014e 0x131c20a88c5035a 0xe40058025157e)))) (q (q (q (w 0x111c55c80030056 0x1f4c25d8a3e8073 0x98400085a10b9a 0xbc367804f0c72) (w 0x131c00d84c5118a 0xe44fc81fb157e 0xac00180ad004a 0xee01288c48037)) (q (w 0x4ec025c05712bd 0x38c01280db0d2e 0xec2638415042e 0x6c01580390006) (w 0x6e2238ab913f2 0xae00180050039 0x1e40014039802e 0xae00d80390056))) (q (q (w 0x5c01cc0050469 0x20a4081403b8036 0x19d435887e50d76 0x6c01280050d56) (w 0xee00b803b0016 0xc01c80ad0349 0x2f201cc03b0036 0xec545804f8572)) (q (w 0xa1c4b340518036 0x156c254858302be 0x16842268a450f42 0x1b0c51f84390fce) (w 0x1aac35887e51052 0xec012801b000a 0xac02881fb0072 0x13c111800e804b)))))) (q (q (q (q (q (w 0xe4012800b0036 0x1b44012c01f0076 0x13c0128ac68057 0xa00dc01b0056) (w 0x1400d82df09a6 0x160b981548007 0x77200dc2830005 0x5e40e6850d005e)) (q (w 0x24b42ce83d90b9a 0x1b9433c869d1232 0x247c31d8a8d0dbe 0x196c37886e30d5a) (w 0x251418e83290dda 0xda40c1847108e6 0x46a012c0030bd6 0x96012800300b2))) (q (q (w 0x9400bc0170dc5 0x12c425780f0804b 0x21942a68461090a 0x113c2aa85570f2a) (w 0x19f43858709088a 0x11cc4db87130e2e 0xae00183690306 0x2114005802f13d9)) (q (w 0x246449685c305c6 0x12bc0f44039889e 0x1e540ee834b0a9a 0x15540178773108a) (w 0x94c222800b0aa2 0x1ca434086430a2a 0x247c01c86b50cc6 0x37c04240398006)))) (q (q (q (w 0xca400f802b0072 0x60c2398471063a 0x17ac1b48945123e 0x1112015c003004a) (w 0x192413780398002 0x1cdc387872d0077 0x7c01586bb0ea2 0x11c44a28329123e)) (q (w 0x942f5845b06d2 0xca41ca402b8006 0xd408d40518006 0x11142a8877303ba) (w 0x1ac432f867d0c7e 0x14e001805115de 0xb8c1e283850015 0x113c2d6869d05ba))) (q (q (w 0x9bc01c81a680b3 0xe6001845b046a 0xe400583cd0c11 0x11cc214811d063a) (w 0x654001805906ca 0xc00f85eb128a 0x1d4439b803a8073 0x7c36880390d76)) (q (w 0x247c2b2841900a6 0x116c4a285210996 0xc01580250bd6 0x26b2012c06f0036) (w 0x23c201840508ce 0xc06b82b314c2 0xe62f580028057 0xa01dc2250005))))) (q (q (q (q (w 0x35c001405381be 0x19606e800280b3 0xa035c2950005 0xa74001406d81a2) (w 0x1c614c800280df 0xa03cc2b30005 0x87c001407b853e 0x21e1588002810b)) (q (w 0xa047c8630005 0x7440014095913a 0x28e4a280028133 0xa052c9470005) (w 0x29bc00140ab93fe 0x2d60a18002815b 0xa05bc3ed0005 0x6c06640bd8432))) (q (q (w 0x3060ad8002817f 0xa061c9970005 0x148c00140cb82ee 0x33e25a8002819b) (w 0xa068c2050005 0x6c41740d792b6 0x3760c1800281b7 0xa06fc7fb0005)) (q (w 0x72c001406780ce 0x17e02f800281c7 0x5ba073c2470005 0x115400140eb8036) (w 0x3be507800281db 0xa078c1090005 0x243400140f983ca 0x40e442800281f7)))) (q (q (q (w 0xa03fc07f0005 0x4c00140198032 0x36606c80028027 0xa00dc01b0041) (w 0x9407c40038166 0x1d4411587168043 0xe6c41483cd0ce2 0xe400840258016)) (q (w 0x55404380b48167 0x37426a80ce816b 0x841b4801100ca 0x19407880f8819f) (w 0xc1a010c021019e 0x29c08940cf81d6 0x6c0228aee81bb 0x6e04b85470f62))) (q (q (w 0x1a006c00d0de1 0x16f43ad404581a2 0xea068c6bf0dda 0x15201dc0450166) (w 0x2d408f816102ae 0xec07d80d90042 0xec04c8011008a 0x11625e82be8077)) (q (w 0x2f202ac08b11dd 0xea059c31505e6 0xe407c403b80a6 0x6407780128073) (w 0x26401d80210072 0x4e01d80650072 0x95c4f980fd0e2d 0x196c04b89af0006))))))))) (q (q (q (q (q (q (q (w 0x163c2ad850d0b06 0x1ac2001c00b004a 0xc35d882908fa 0xca41bc83870016) (w 0x135c368846b07e2 0x247c150836909aa 0x78a001c01300f2 0x1143d0800b005e)) (q (w 0x34437681f50aa2 0xc33686bf1282 0x4c1508079123e 0x12447a40038342) (w 0x29cc24b8131079a 0x1db4079802514f6 0x16842ca84f70b0e 0x22bc00586d10142))) (q (q (w 0x229404a831d07ee 0x1f403a80ab05f2 0xc0d0801300e2 0x196c18986ac8007) (w 0x6600589f302f2 0xe0088003003d 0x259c0ef85db0245 0xcc42c402183f6)) (q (w 0x187400585dd027a 0x22c04680970a62 0x27cc0b2850901e6 0x196c37486f10d5a) (w 0x1f40a840258026 0x2bbc137806f0092 0x15442c187d30542 0xda44e780210f42)))) (q (q (q (w 0x21e42e6803e8043 0x1ac43cb81670a02 0x19d435b86bb0d86 0xda44e7845b0042) (w 0x594031402183f6 0x19a432b8671042a 0x8c01281fb0042 0xda40018013139e)) (q (w 0x1f403d4021803e 0x1b7c371824b004b 0x4c4e7865b13e6 0x1cb2019c3690006) (w 0x9c05f87370002 0x1e44539816502c6 0x51413787d30e96 0x332000c01303f6))) (q (q (w 0x453d88410542 0x7ec1b489cf08b6 0x205438440018026 0x76c024800b15de) (w 0xc4e78001005e 0xcc0fd802106d2 0x1f9435a40018026 0x60422785cd0916)) (q (w 0x1adc35d86c30f2e 0xda400189cf0002 0xcc0fd8021028a 0x59400a40018026) (w 0x19a432b8671042a 0x7c00980330002 0x9417c40018022 0x11a000c0030002))))) (q (q (q (q (w 0x7ec00f400380f2 0x8604183b6802b 0xbf2000c0530001 0x258c0ea4025878a) (w 0x113422482ef0772 0x94049808b12c2 0x1f4c2ac87fd0aaa 0x1a7a012c0130cb6)) (q (w 0x1984013c6631252 0x77c0d08023004a 0x15640af87a10ffa 0x19c43e9874b0aa2) (w 0x196c33681fb0362 0x9632f80130002 0x11343d088450059 0x7ec3e98aed0aa2))) (q (q (w 0x4c01b80248067 0x9a012c0010022 0x19c43e985590ffa 0xbc330865b0362) (w 0xdc01280130cda 0x9600080110026 0x322013c8d10191 0x68431280398046)) (q (w 0x7c019850106ca 0xee009808b011a 0x258426083050175 0x7ec24982110f2a) (w 0x51c42d88ef0a22 0x4c21a803b020e 0x18c404580388077 0x140404e885b0342)))) (q (q (q (w 0x4c01d875b03f6 0x8c03580ec8073 0x4f4072403b91a2 0xe40fa87c50076) (w 0x22c01340398026 0x1e444e98621018e 0xe44f78aef013a 0x400880250026)) (q (w 0x12fc1e880ba8073 0x124c108875b0982 0x25c4f5885b0fa6 0x1dcc2a885110f2a) (w 0x1a439a403f935e 0x7ec2c1854f0376 0xfc4db81f504de 0x26bc0a387730aa2))) (q (q (w 0x10d401c800b012e 0xe600980250002 0x23430e8053004d 0x120c26840278116) (w 0x205c4b0815f089a 0xf54196816a807f 0xc5c3d781bf1062 0x7cc01f82690dc6)) (q (w 0x1bb437286790026 0x144c40185110de2 0xfe08387730b2a 0x113401683650dc5) (w 0x200c299851112c2 0x9400981070a26 0x27c064402d8002 0x684011802d0f32)))))) (q (q (q (q (q (w 0x94013803f0a9e 0x1bc437686df0026 0x8e00080110072 0x1b8c013c32b0d3d) (w 0x2c4d787730b2a 0x9401c86f10046 0x5241e687088047 0xb0c0058555012e)) (q (w 0x27bc38b8aef005e 0x94011804913e6 0x400880370026 0x39417240238026) (w 0xec049808b10b6 0x1ad2012c01303f6 0x1684012800b01ee 0x38435f81fb0302))) (q (q (w 0x1b0c35686b70cea 0x4c3cb80130d62 0x8c00080110cae 0x40098011006e) (w 0x2c1c3824a8003 0x21407386df0dc6 0x4c00580b1005e 0xfcc26b80aa8047)) (q (w 0x2a7447e831d018e 0x3b2012c3650092 0x941e686f1010a 0x21407340258026) (w 0xde00986df005b 0x5a2015c02b0145 0x1a7c1fd83f906da 0x14c06140398142)))) (q (q (q (w 0x16842ad85830542 0xdc01e80430072 0x1c2c33e86df0e2e 0xac0d38013004a) (w 0x95c01686e2804b 0x40118013004a 0x2142404023803e 0x198c494802f0066)) (q (w 0x432d865f0026 0x11fa012c0230cda 0xf3410b8265011e 0x19b432f86630ce2) (w 0x8c01286610cb6 0x222012c0130002 0x3043308671079a 0x9433480130002))) (q (q (w 0x198c011866d0cbe 0x1dc439f40238046 0x8a012c4270852 0xa000c0010326) (w 0x45448f845300b2 0x11a403740018002 0x8e02b810e8007 0x4c02b80750225)) (q (w 0x40c09f8070805b 0x17c4af8140805f 0x4011802d00ae 0xd4017402d8026) (w 0x23d44aa403380fa 0xc741fb80db079e 0x1dc06280df0f8e 0x4c011801f00ba))))) (q (q (q (q (w 0x4340878035038a 0x4ba011c001022a 0x22ba01bc04d0136 0x405480b9070e) (w 0x20e414087a68073 0x1654016805d15d6 0xcac378869f079a 0xb600086e30d5a)) (q (w 0x1c5c35887950201 0x24cc10b85510aaa 0xee0fd8a2b1072 0x189201fc05d0095) (w 0x155439a86b50082 0x7ec51589330076 0x401f801f005a 0xe4005402d8026))) (q (q (w 0x8c44e2402d805a 0xe601680010152 0x40c45584f70381 0x1f401a804d0b42) (w 0x4412082d902ea 0x2c01680010026 0xe637186f10072 0x44120803305b1)) (q (w 0x7c0fd80010026 0x19401680390026 0x21c00240118002 0x30c05380a5015a) (w 0x4400b8001010a 0xbc01a80dc800b 0x540008013010a 0x19400280110026)))) (q (q (q (w 0x19401140058002 0x1a5a008c001000a 0xdc0084015822a 0x194086810f002a) (w 0x600281150002 0x1653980290c41 0x1862008c2e30041 0x23bc50286b5040e)) (q (w 0xc40598002802b 0x419982cd00ea 0x16c03981f88007 0x41a001c0030002) (w 0x163c286801b0f2e 0x26040af82dd076a 0x4c15c821d0012 0x9ea004c00b0002))) (q (q (w 0x19b419f86bf1282 0x8fc0748291042e 0x28c400484531072 0x4c001800b0a52) (w 0x4027400388a6 0x198c11382168013 0xc0008066802f 0x188413686b08007)) (q (w 0x1d6c0c686be8037 0x1ea442d851103f6 0x8600080130092 0x4c13680110c51) (w 0x462ee8589100e 0x1ad430c82070d75 0x4c3d485110022 0x1ba407f800c8023))))))) (q (q (q (q (q (w 0x20e4127400d8c3a 0xc011c007041a 0x25942888807011a 0x187436f86ad0cb6) (w 0x8d2014c4530026 0x1c0d2820d00aa 0x400980491072 0xb62678196800f)) (q (w 0x1ac4046802f8e26 0x1e00980070c42 0x1ac2010c8390041 0x14a40108621005e) (w 0x114c0098003000e 0x207c01140078052 0xf92010c0130f52 0xdfc010808b0472))) (q (q (w 0x40018007083a 0x86000823508a6 0x23449080c709c9 0x18843588a730036) (w 0x4c00180010042 0x86003802908a6 0x44007820d0029 0x14a400580130092)) (q (w 0x204401e8186801f 0x62c002827b0a8a 0x18843588a730036 0x14a4007870b0cfa) (w 0x4c00380210016 0x1601484530006 0x114c0098017003d 0xa432b826d0cbe)))) (q (q (q (w 0xc23d80050c2a 0xb34106824c8007 0x8fa002c065015e 0x35436f801f02fe) (w 0x187437186f107ba 0x1e35680011072 0x4c092806d0195 0x184261400f8002)) (q (w 0x161c2a385d904a2 0x22f416e85c10b1e 0x9a008c3cf0572 0x3c37886e3038e) (w 0x20e4378800d0022 0x1b8c003800b15d6 0x187400980030002 0x29c07140078d5a))) (q (q (w 0x36001800100ca 0x19403f4007800e 0x312008c0010006 0x6f436140158266) (w 0xe4c18287810356 0x85c230896d0efe 0x1e840fd8a8f06ca 0x1ff42ab88650aa2)) (q (w 0x129200bc7d30ab2 0x276439687350efa 0x6e00080130d6a 0x18b41a880cf0eb5) (w 0x414880170d7e 0x3a400a801301d2 0x116c00380130012 0x46008800b1072))))) (q (q (q (q (w 0x1ad400ac0910059 0xc7406b40178c4a 0xc140be856d12e6 0x25b41fb83370726) (w 0xd944848871147e 0x154442281fb075a 0x219401285590ffa 0x8606a87d30aae)) (q (w 0x1ad4011c2790059 0x4c06a80010c4a 0x188401186b0804b 0xc21a80250042) (w 0x20e40088013000e 0x8e000801f01aa 0x7400281650041 0x8c20e801b0522))) (q (q (w 0x1f4c2a885551022 0xc00080d5003e 0x20e40088013000e 0x188400a86b0800b) (w 0x193200ac017042e 0x1d6c39f802b0102 0x1afc398862d01ea 0x2c0078a31002a)) (q (w 0x4c0088839000a 0xe00680070006 0xc002c00100a1 0x7ec42f400381f2) (w 0x1b8c4ec82570e62 0x12453940078cc6 0x220a006c81510b6 0xd443a689af0f1e)))) (q (q (q (w 0x92a007c66d067e 0x27cc36f801906f2 0x99c2ae40118026 0x1f0c40b84190372) (w 0x25c4d781530a12 0x1c4c4a0873f001e 0x19b4376833f0d12 0x7aa007c0130002)) (q (w 0x1f0a00ac0030002 0x34577826f14f6 0x25c003801103f6 0x17a2003c00b0026) (w 0x19a43368671079a 0x3632d81b10cc6 0x1e0058007001d 0x1e5c0fd87e50601))) (q (q (w 0x1b0c35f86b10d76 0x32007c6ad0d6a 0x54005800f000e 0x14422d80130012) (w 0x34c00080b70002 0x32a003c0f90002 0x6000801300ca 0x1c009803f0005)) (w 0x38001000a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h59 h61 h73 h95 h96 h97 h109 h123 h126 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2565329 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1200,(R u126 (R u109 Z2363 109) 126),Z3906⟩,⟨Z471,(R (R Z1446 u96 96) u124 124),Z2872,(R Z3999 u112 112)⟩,⟨Z735,(R u34 Z1810 34),Z3399,(R Z4095 u120 120)⟩,⟨(R u18 Z972 18),(R u109 Z2096 109),Z3688,(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1274,(R (R Z2539 u81 81) u97 97),Z3928⟩,⟨Z544,Z1500,Z2948,Z4028⟩,⟨Z786,(R Z1877 u45 45),Z3495,Z4119⟩,⟨Z1023,(R u98 Z2151 98),Z3764,Z1023⟩⟩,⟨⟨Z316,(R u82 Z1328 82),Z2624,Z3950⟩,⟨Z615,(R (R Z1630 u31 31) u64 64),(R (R Z3094 u59 59) u64 64),Z4047⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 Z1938 98),Z3575,(R Z4146 u120 120)⟩,⟨(R u18 Z1088 18),(R (R Z2221 u111 111) u123 123),Z3823,(R u18 Z1088 18)⟩⟩,⟨⟨Z400,(R (R Z1392 u95 95) u123 123),(R u61 Z2709 61),Z3970⟩,⟨Z671,Z1752,(R u126 (R Z3228 u125 125) 126),(R Z4068 u96 96)⟩,⟨Z922,Z2016,Z3633,Z922⟩,⟨(R (R Z1154 u31 31) u55 55),Z2258,Z3863,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z1230 u96 96) u120 120),Z2453,Z3912⟩,⟨(R Z511 u66 66),(R u61 Z1457 61),(R (R Z2883 u55 55) u64 64),(R Z4009 u120 120)⟩,⟨Z761,(R u34 Z1815 34),Z3445,(R Z4105 u112 112)⟩,⟨(R u18 Z983 18),(R u73 Z2106 73),Z3719,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u18 Z1290 18),(R u34 (R u18 Z2560 18) 34),Z3934⟩,⟨(R u73 Z551 73),Z1512,(R (R Z2961 u123 123) u125 125),(R Z4032 u124 124)⟩,⟨Z791,(R u109 Z1892 109),Z3506,(R Z4133 u112 112)⟩,⟨Z1053,(R u98 Z2160 98),Z3773,Z1053⟩⟩,⟨⟨Z320,Z1341,(R (R Z2645 u119 119) u123 123),Z3955⟩,⟨Z620,(R u34 (R u1 Z1668 1) 34),(R u63 (R u61 Z3139 61) 63),Z4053⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1979 u47 47) u55 55),Z3593,(R Z4150 u124 124)⟩,⟨(R u82 Z1103 82),Z2226,Z3830,(R u82 Z1103 82)⟩⟩,⟨⟨Z404,Z1398,Z2745,Z3975⟩,⟨Z692,Z1770,Z3324,(R Z4073 u96 96)⟩,⟨Z938,Z2021,Z3641,Z938⟩,⟨(R (R Z1179 u95 95) u119 119),(R u109 Z2309 109),Z3869,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1239,(R (R Z2460 u47 47) u64 64),(R Z3916 u124 124)⟩,⟨Z522,(R Z1468 u31 31),(R u61 Z2918 61),Z4018⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1829 98),Z3463,Z4109⟩,⟨(R u82 Z999 82),(R u34 Z2125 34),Z3745,(R u82 Z999 82)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u18 Z1302 18),(R u98 (R u82 Z2586 82) 98),(R Z3938 u124 124)⟩,⟨Z572,(R u126 Z1535 126),Z2969,Z4038⟩,⟨Z795,(R u34 Z1916 34),Z3539,(R (R Z4137 u112 112) u120 120)⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2191 u47 47) u59 59),Z3789,(R (R Z1072 u69 69) u81 81)⟩⟩,⟨⟨Z346,(R (R Z1366 u31 31) u59 59),Z2664,(R Z3959 u124 124)⟩,⟨Z647,(R u98 Z1735 98),(R u128 (R u126 Z3216 126) 128),Z4058⟩,⟨(R u82 Z906 82),Z1997,Z3614,(R Z4156 u124 124)⟩,⟨(R u82 Z1115 82),Z2231,Z3847,(R u82 Z1115 82)⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1403,(R (R Z2752 u119 119) u125 125),(R Z3979 u124 124)⟩,⟨Z709,Z1789,Z3333,(R (R Z4077 u96 96) u124 124)⟩,⟨Z950,Z2041,Z3661,Z950⟩,⟨Z1184,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3895,Z1184⟩⟩⟩,⟨⟨⟨Z185,Z1265,Z2513,Z3923⟩,⟨Z532,(R (R Z1496 u95 95) u125 125),(R u61 Z2931 61),Z4023⟩,⟨Z781,(R u98 Z1841 98),Z3488,(R Z4115 u112 112)⟩,⟨(R u82 Z1009 82),(R u34 Z2134 34),Z3760,(R u82 Z1009 82)⟩⟩,⟨⟨Z309,(R u82 Z1316 82),(R (R Z2615 u55 55) u59 59),Z3945⟩,⟨Z604,(R Z1547 u96 96),(R Z3015 u124 124),Z4043⟩,⟨Z805,Z1929,Z3559,Z4142⟩,⟨(R u18 Z1077 18),Z2211,Z3800,(R u18 Z1077 18)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),(R Z1388 u95 95),(R (R Z2699 u120 120) u124 124),Z3965⟩,⟨(R u73 Z656 73),(R u98 Z1740 98),(R u126 Z3220 126),Z4062⟩,⟨(R u82 Z912 82),(R (R Z2010 u111 111) u119 119),Z3618,(R Z4162 u120 120)⟩,⟨Z1135,Z2240,Z3858,Z1135⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1413,(R u126 Z2787 126),(R Z3987 u96 96)⟩,⟨Z720,(R (R Z1798 u67 67) u97 97),Z3341,Z4087⟩,⟨(R (R Z966 u67 67) u81 81),Z2064,Z3680,(R (R Z966 u67 67) u81 81)⟩,⟨Z1190,Z2342,Z3901,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z1202,(R u126 (R u109 Z2365 109) 126),Z3907⟩,⟨Z472,Z1447,Z2878,Z4002⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1811 34),Z3420,Z4097⟩,⟨(R u18 Z973 18),(R u109 (R u73 Z2097 73) 109),Z3704,(R u18 Z973 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u73 Z1277 73),Z2541,Z3929⟩,⟨Z545,Z1501,Z2958,Z4029⟩,⟨Z787,(R u109 Z1880 109),Z3496,(R Z4120 u120 120)⟩,⟨Z1025,(R u98 Z2154 98),Z3765,Z1025⟩⟩,⟨⟨Z317,(R u82 Z1329 82),Z2636,(R Z3952 u112 112)⟩,⟨Z616,(R (R Z1631 u31 31) u64 64),(R (R Z3096 u59 59) u64 64),(R Z4048 u124 124)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1942 98),Z3577,Z4147⟩,⟨(R u18 Z1089 18),(R (R Z2222 u111 111) u123 123),Z3826,(R u18 Z1089 18)⟩⟩,⟨⟨Z401,(R (R Z1393 u95 95) u123 123),(R u61 Z2720 61),(R Z3972 u112 112)⟩,⟨Z677,Z1763,Z3317,(R (R Z4070 u96 96) u112 112)⟩,⟨Z934,Z2017,Z3635,Z934⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R Z2270 u112 112) u124 124),Z3864,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1234 u96 96) u120 120),(R (R Z2456 u47 47) u64 64),Z3913⟩,⟨Z512,(R u61 Z1465 61),(R (R Z2884 u55 55) u64 64),Z4011⟩,⟨(R Z772 u111 111),(R u98 Z1826 98),Z3452,Z4106⟩,⟨(R u18 Z985 18),(R u109 (R u73 Z2109 73) 109),Z3721,(R u18 Z985 18)⟩⟩,⟨⟨Z255,(R u18 Z1293 18),(R u34 (R u18 Z2561 18) 34),Z3935⟩,⟨(R u73 Z554 73),Z1514,(R (R Z2964 u123 123) u125 125),Z4034⟩,⟨Z792,(R (R Z1901 u69 69) u97 97),Z3517,(R Z4134 u112 112)⟩,⟨Z1058,Z2166,Z3774,Z1058⟩⟩,⟨⟨Z334,Z1355,(R (R Z2646 u119 119) u123 123),Z3956⟩,⟨Z621,(R u34 (R u1 Z1669 1) 34),(R (R u61 (R Z3149 u45 45) 61) u62 62),Z4054⟩,⟨(R u18 Z891 18),(R (R Z1982 u47 47) u55 55),Z3594,Z4153⟩,⟨(R u82 Z1107 82),Z2228,Z3831,(R u82 Z1107 82)⟩⟩,⟨⟨Z405,Z1399,(R (R Z2747 u119 119) u125 125),Z3976⟩,⟨Z694,Z1777,Z3325,(R Z4074 u96 96)⟩,⟨Z940,Z2025,Z3642,Z940⟩,⟨(R (R Z1180 u95 95) u119 119),(R u109 Z2311 109),Z3872,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1248,Z2488,Z3918⟩,⟨Z529,Z1481,(R u61 Z2919 61),(R Z4019 u96 96)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1836 98),Z3464,(R Z4110 u120 120)⟩,⟨(R u82 Z1000 82),(R u34 Z2128 34),Z3756,(R u82 Z1000 82)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u18 Z1303 18),(R u98 (R u82 Z2587 82) 98),Z3940⟩,⟨Z588,(R u126 Z1536 126),(R Z2990 u62 62),Z4039⟩,⟨Z796,(R u34 Z1917 34),Z3540,(R Z4138 u112 112)⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2193 u47 47) u59 59),Z3791,(R (R Z1074 u69 69) u81 81)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),(R (R Z1367 u31 31) u59 59),Z2665,Z3961⟩,⟨(R u109 Z648 109),(R u98 Z1736 98),(R u128 (R u126 Z3217 126) 128),Z4059⟩,⟨(R u82 Z907 82),(R (R Z2005 u111 111) u119 119),Z3615,(R Z4158 u120 120)⟩,⟨(R u82 Z1121 82),Z2233,Z3848,(R u82 Z1121 82)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1404,Z2753,Z3981⟩,⟨Z711,(R (R Z1794 u67 67) u97 97),Z3335,Z4079⟩,⟨Z952,Z2044,Z3665,Z952⟩,⟨Z1186,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3896,Z1186⟩⟩⟩,⟨⟨⟨Z186,(R u73 Z1267 73),Z2525,Z3924⟩,⟨(R u73 Z539 73),(R (R Z1497 u95 95) u125 125),Z2932,(R Z4025 u112 112)⟩,⟨Z783,Z1850,Z3489,Z4116⟩,⟨(R u82 Z1010 82),(R u34 Z2137 34),Z3761,(R u82 Z1010 82)⟩⟩,⟨⟨Z310,(R u82 Z1319 82),(R (R Z2616 u55 55) u59 59),(R Z3946 u96 96)⟩,⟨Z610,Z1617,Z3091,Z4044⟩,⟨Z808,(R u98 Z1932 98),Z3560,Z4143⟩,⟨(R u18 Z1081 18),(R (R Z2217 u111 111) u123 123),Z3813,(R u18 Z1081 18)⟩⟩,⟨⟨Z362,(R (R Z1389 u95 95) u123 123),Z2700,(R Z3966 u96 96)⟩,⟨(R u109 (R u73 Z657 73) 109),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 Z3221 126),(R Z4063 u124 124)⟩,⟨(R u82 Z914 82),Z2011,Z3619,(R (R Z4163 u120 120) u124 124)⟩,⟨Z1141,Z2241,Z3860,Z1141⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1423,(R u126 Z2788 126),Z3989⟩,⟨Z721,Z1799,Z3359,Z4088⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2089 u9 9) u45 45),Z3683,(R (R Z967 u67 67) u81 81)⟩,⟨Z1191,Z2344,Z3902,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),Z1211,(R u126 Z2374 126),(R Z3909 u112 112)⟩,⟨(R (R Z483 u2 2) u9 9),(R u61 Z1454 61),(R (R Z2880 u55 55) u64 64),Z4005⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1813 34),Z3437,(R Z4099 u124 124)⟩,⟨(R u18 Z981 18),(R u109 Z2102 109),Z3706,(R u18 Z981 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u73 Z1280 73),(R u34 (R u18 Z2551 18) 34),(R Z3931 u112 112)⟩,⟨Z548,Z1502,(R (R Z2959 u123 123) u125 125),(R Z4030 u120 120)⟩,⟨Z789,Z1881,Z3498,Z4121⟩,⟨Z1048,(R u98 Z2157 98),Z3769,Z1048⟩⟩,⟨⟨Z318,(R u82 Z1331 82),(R (R Z2641 u119 119) u123 123),Z3953⟩,⟨Z617,(R u34 (R u1 Z1663 1) 34),(R u63 (R u61 Z3135 61) 63),(R Z4050 u96 96)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),Z3578,Z4148⟩,⟨(R u18 Z1094 18),Z2223,Z3828,(R u18 Z1094 18)⟩⟩,⟨⟨Z402,Z1394,Z2732,Z3973⟩,⟨Z680,Z1764,Z3318,(R Z4071 u96 96)⟩,⟨Z935,Z2019,Z3637,Z935⟩,⟨Z1167,(R (R Z2275 u112 112) u124 124),Z3866,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1235,(R (R Z2458 u47 47) u64 64),(R Z3914 u120 120)⟩,⟨Z518,(R u61 Z1466 61),Z2912,(R Z4013 u124 124)⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1827 98),Z3460,Z4107⟩,⟨(R u82 Z997 82),(R u34 Z2119 34),Z3722,(R u82 Z997 82)⟩⟩,⟨⟨Z256,(R u18 Z1297 18),(R u98 (R u82 Z2577 82) 98),(R Z3936 u120 120)⟩,⟨Z557,(R Z1525 u62 62),Z2965,(R Z4035 u96 96)⟩,⟨Z793,(R u34 Z1910 34),Z3525,(R Z4135 u112 112)⟩,⟨Z1064,Z2170,Z3784,Z1064⟩⟩,⟨⟨Z335,(R (R Z1363 u31 31) u59 59),Z2647,(R Z3957 u120 120)⟩,⟨(R (R Z643 u9 9) u45 45),(R u34 Z1723 34),(R u128 (R u126 Z3214 126) 128),(R Z4056 u112 112)⟩,⟨(R u18 Z894 18),(R (R Z1983 u47 47) u55 55),Z3602,(R Z4154 u120 120)⟩,⟨(R u82 Z1109 82),Z2229,Z3832,(R u82 Z1109 82)⟩⟩,⟨⟨(R u73 (R u65 Z434 65) 73),Z1400,(R (R Z2748 u119 119) u125 125),(R Z3977 u120 120)⟩,⟨Z695,Z1778,Z3327,(R (R Z4075 u96 96) u120 120)⟩,⟨Z941,Z2028,Z3644,Z941⟩,⟨(R (R Z1181 u95 95) u119 119),(R u109 Z2320 109),Z3875,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z1260 u9 9),Z2499,Z3919⟩,⟨Z530,Z1490,Z2922,Z4020⟩,⟨Z777,(R u98 Z1837 98),Z3465,Z4111⟩,⟨(R u82 Z1007 82),(R u34 Z2131 34),Z3758,(R u82 Z1007 82)⟩⟩,⟨⟨Z300,(R u18 Z1305 18),Z2594,Z3943⟩,⟨Z590,(R u126 Z1545 126),(R u126 Z2997 126),(R Z4041 u112 112)⟩,⟨Z797,(R u34 Z1918 34),Z3542,(R (R Z4139 u112 112) u124 124)⟩,⟨(R (R Z1075 u69 69) u81 81),(R (R Z2195 u47 47) u59 59),Z3792,(R (R Z1075 u69 69) u81 81)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1370,Z2670,Z3963⟩,⟨(R u109 (R u73 Z651 73) 109),(R u98 Z1737 98),(R u128 (R u126 Z3218 126) 128),Z4060⟩,⟨(R u82 Z909 82),(R (R Z2008 u111 111) u119 119),Z3616,Z4159⟩,⟨Z1126,Z2235,Z3849,Z1126⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1407,Z2756,Z3983⟩,⟨Z714,(R (R Z1795 u67 67) u97 97),Z3337,Z4081⟩,⟨Z961,(R (R Z2058 u112 112) u120 120),Z3670,Z961⟩,⟨Z1187,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3897,Z1187⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R u73 Z1271 73),(R (R Z2537 u81 81) u97 97),(R Z3925 u96 96)⟩,⟨(R u73 Z541 73),(R Z1498 u125 125),(R Z2936 u59 59),Z4026⟩,⟨Z784,Z1852,Z3491,Z4117⟩,⟨(R u82 Z1011 82),(R u98 Z2145 98),Z3762,(R u82 Z1011 82)⟩⟩,⟨⟨Z314,(R u82 Z1323 82),(R (R Z2619 u55 55) u59 59),Z3947⟩,⟨Z612,(R (R Z1628 u31 31) u64 64),(R (R Z3092 u59 59) u64 64),Z4045⟩,⟨Z814,(R u98 Z1936 98),Z3561,Z4144⟩,⟨(R u18 Z1083 18),(R Z2218 u111 111),Z3816,(R u18 Z1083 18)⟩⟩,⟨⟨Z377,(R (R Z1390 u95 95) u123 123),(R u61 Z2705 61),Z3967⟩,⟨(R u109 Z660 109),Z1746,(R u126 Z3222 126),(R Z4065 u96 96)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2013,Z3620,(R Z4165 u124 124)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2242,Z3861,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1428,(R u126 Z2799 126),Z3993⟩,⟨Z722,(R u34 Z1800 34),Z3395,Z4091⟩,⟨Z970,(R u109 Z2091 109),Z3684,Z970⟩,⟨Z1192,(R (R Z2354 u45 45) u62 62),(R Z3903 u96 96),Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1214,(R u126 Z2375 126),Z3911⟩,⟨(R u73 Z486 73),(R u61 Z1456 61),(R (R Z2881 u55 55) u64 64),Z4007⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1814 34),Z3439,Z4103⟩,⟨(R u18 Z982 18),(R u109 (R u73 Z2103 73) 109),Z3716,(R u18 Z982 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1288,(R u34 (R u18 Z2557 18) 34),Z3933⟩,⟨(R u73 Z550 73),Z1503,(R (R Z2960 u123 123) u125 125),Z4031⟩,⟨Z790,(R u109 Z1886 109),Z3500,(R Z4122 u124 124)⟩,⟨Z1051,(R u98 Z2158 98),Z3771,Z1051⟩⟩,⟨⟨Z319,(R u82 Z1334 82),(R (R Z2642 u119 119) u123 123),Z3954⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),(R u63 (R u61 Z3137 61) 63),Z4051⟩,⟨(R u18 (R u1 Z838 1) 18),Z1958,Z3579,(R Z4149 u124 124)⟩,⟨(R u18 Z1095 18),Z2224,Z3829,(R u18 Z1095 18)⟩⟩,⟨⟨Z403,Z1395,Z2736,Z3974⟩,⟨Z681,Z1768,Z3321,(R Z4072 u96 96)⟩,⟨Z936,Z2020,Z3639,Z936⟩,⟨(R (R Z1177 u95 95) u119 119),(R u109 Z2307 109),Z3868,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1236,(R (R Z2459 u47 47) u64 64),Z3915⟩,⟨Z519,(R u61 Z1467 61),(R u61 Z2917 61),Z4017⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1828 98),Z3462,Z4108⟩,⟨(R u82 Z998 82),(R u34 Z2122 34),Z3724,(R u82 Z998 82)⟩⟩,⟨⟨Z287,(R u18 Z1299 18),(R u98 (R u82 Z2583 82) 98),Z3937⟩,⟨Z565,(R u126 Z1533 126),Z2968,Z4036⟩,⟨Z794,(R u34 Z1911 34),Z3536,(R Z4136 u112 112)⟩,⟨(R (R Z1070 u69 69) u81 81),Z2179,Z3787,(R (R Z1070 u69 69) u81 81)⟩⟩,⟨⟨Z336,(R (R Z1364 u31 31) u59 59),Z2652,Z3958⟩,⟨(R u73 Z645 73),(R u34 (R Z1729 u2 2) 34),(R u128 (R u126 Z3215 126) 128),Z4057⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1984 u47 47) u55 55),Z3613,Z4155⟩,⟨(R u82 Z1113 82),Z2230,Z3833,(R u82 Z1113 82)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1401,(R (R Z2750 u119 119) u125 125),Z3978⟩,⟨Z703,Z1780,Z3328,(R Z4076 u96 96)⟩,⟨Z948,Z2031,Z3651,Z948⟩,⟨Z1182,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3881,Z1182⟩⟩⟩,⟨⟨⟨Z184,Z1262,Z2511,Z3922⟩,⟨Z531,(R (R Z1495 u95 95) u125 125),(R u61 Z2929 61),Z4022⟩,⟨Z780,(R u98 Z1839 98),Z3467,(R Z4112 u124 124)⟩,⟨(R u82 Z1008 82),(R u34 Z2132 34),Z3759,(R u82 Z1008 82)⟩⟩,⟨⟨Z308,(R u18 Z1306 18),Z2604,Z3944⟩,⟨Z603,(R u126 Z1546 126),(R u126 Z2998 126),Z4042⟩,⟨Z804,(R u34 Z1922 34),Z3543,Z4141⟩,⟨Z1076,(R (R Z2196 u47 47) u59 59),Z3794,Z1076⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1375,Z2671,Z3964⟩,⟨(R u109 Z654 109),(R u98 Z1739 98),(R u128 (R u126 Z3219 126) 128),(R Z4061 u120 120)⟩,⟨(R u82 Z910 82),(R (R Z2009 u111 111) u119 119),Z3617,(R Z4160 u124 124)⟩,⟨Z1129,Z2236,Z3854,Z1129⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1412,(R Z2778 u62 62),Z3985⟩,⟨Z718,(R (R Z1796 u67 67) u97 97),Z3339,(R Z4085 u112 112)⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2063 u112 112) u120 120),Z3672,(R (R Z964 u67 67) u81 81)⟩,⟨Z1189,Z2329,Z3900,Z1189⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R u73 Z1273 73),(R (R Z2538 u81 81) u97 97),Z3926⟩,⟨(R u73 Z542 73),(R (R Z1499 u95 95) u125 125),Z2946,Z4027⟩,⟨Z785,Z1856,Z3493,Z4118⟩,⟨(R u82 Z1012 82),(R u98 Z2148 98),Z3763,(R u82 Z1012 82)⟩⟩,⟨⟨Z315,(R u82 Z1325 82),(R (R Z2620 u55 55) u59 59),Z3949⟩,⟨Z613,(R (R Z1629 u31 31) u64 64),(R (R Z3093 u59 59) u64 64),(R Z4046 u120 120)⟩,⟨(R (R Z826 u96 96) u112 112),(R u98 Z1937 98),Z3572,(R Z4145 u120 120)⟩,⟨(R u18 Z1087 18),(R (R Z2219 u111 111) u123 123),Z3817,(R u18 Z1087 18)⟩⟩,⟨⟨Z378,(R Z1391 u123 123),(R u61 Z2708 61),Z3969⟩,⟨(R u109 (R u73 Z663 73) 109),Z1751,(R u126 Z3223 126),(R Z4067 u96 96)⟩,⟨Z917,Z2014,Z3632,Z917⟩,⟨(R (R Z1153 u31 31) u55 55),Z2253,Z3862,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u73 Z455 73),(R (R Z1442 u96 96) u124 124),(R Z2802 u120 120),Z3995⟩,⟨Z724,(R u34 Z1803 34),Z3397,Z4093⟩,⟨(R u18 Z971 18),Z2093,Z3686,(R u18 Z971 18)⟩,⟨Z1197,(R u126 (R u109 Z2361 109) 126),Z3904,Z1197⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
