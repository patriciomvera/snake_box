import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2076594 : Store4 := (node (node (node (node (node (lf 548871) (lf 1080969475564880016) (lf 6241869853) (lf 85772107743256)) (node (lf 96216999387271) (lf 1531963) (lf 130307900334251) (lf 12214550582)) (node (lf 7969822190145161576596) (lf 1745091) (lf 16712114389) (lf 16107044950)) (node (lf 30239724216359) (lf 132505178579089) (lf 8658067521) (lf 30239724216359))) (node (node (lf 4765048839) (lf 1515699) (lf 70374918914080) (lf 136349643374616)) (node (lf 7674638256168252850316) (lf 35738222026781) (lf 7584211047) (lf 128655343566906)) (node (lf 12550627467) (lf 14564270279) (lf 4722911483303528431672) (lf 128658296356966)) (node (lf 58827026571307) (lf 7852499029) (lf 3195173) (lf 58827026571307))) (node (node (lf 109960827576454) (lf 4353710855362368127014) (lf 1892455) (lf 133051376877596)) (node (lf 86321931657363) (lf 4362592311) (lf 132506990739632) (lf 639043)) (node (lf 1319055) (lf 7315529805) (lf 8255332443) (lf 1319055)) (node (lf 26941189349415) (lf 531473140380483606) (lf 3293529) (lf 26941189349415))) (node (node (lf 13624500363) (lf 66524816023607) (lf 108807456308923179341512744) (lf 11677581358)) (node (lf 10268893319) (lf 106115490054304) (lf 134156727763122) (lf 16644595832)) (node (lf 10805813393) (lf 43435743043599) (lf 139104597278908) (lf 10805813393)) (node (lf 1450033) (lf 119311240331416) (lf 85771570872336) (lf 1450033)))) (node (node (node (lf 1204359) (lf 63225878470707) (lf 8389369885) (lf 102264782405656)) (node (lf 1187857) (lf 4501284810151336165402) (lf 129207784521898) (lf 131953610063926)) (node (lf 1269787) (lf 116561924391106) (lf 8121147479) (lf 827482)) (node (lf 88859811120682653817520134) (lf 1728595) (lf 1056881) (lf 88859811120682653817520134))) (node (node (lf 10134610055) (lf 1548473) (lf 63229100089443) (lf 100066027552796)) (node (lf 5570224147) (lf 12953559227) (lf 7449960527) (lf 138550948364346)) (node (lf 121506840682651) (lf 15638077641) (lf 136905641107641) (lf 138553901154406)) (node (lf 90068884478223274941366282) (lf 16443416787) (lf 3211559) (lf 90068884478223274941366282))) (node (node (lf 1812062219) (lf 101717107957927) (lf 4353927053985891008550) (lf 12482723875)) (node (lf 10537345173) (lf 4228309039) (lf 64329148555347) (lf 737347)) (node (lf 87971266216078) (lf 13758980237) (lf 8255135803) (lf 87971266216078)) (node (lf 4058562945784431853606) (lf 5973401685) (lf 3342691) (lf 4058562945784431853606))) (node (node (lf 86321394720907) (lf 66524279021593) (lf 136904835915977) (lf 126455514972206)) (node (lf 12282159239) (lf 614467) (lf 68727597867123) (lf 737358)) (node (lf 12953329809) (lf 495439394686681102) (lf 1056879) (lf 12953329809)) (node (lf 62126769446959) (lf 67626206978131) (lf 105562780467216) (lf 62126769446959)))) (node (node (node (lf 1597587) (lf 16308953267) (lf 121510263619740) (lf 10201186328)) (node (lf 97316511015049) (lf 102816351084699) (lf 139104396091627) (lf 105565599039546)) (node (lf 50031738707979) (lf 47834057990151) (lf 7986896951) (lf 16241279066)) (node (lf 127005875298439) (lf 102158438020455122562727954) (lf 3187075) (lf 127005875298439))) (node (node (lf 13355901063) (lf 2007229) (lf 133606435250403) (lf 13087506460)) (node (lf 12013707411) (lf 16980091067) (lf 7449731119) (lf 12885606464)) (node (lf 8117414157133615939732) (lf 15638012041) (lf 136905573990584) (lf 138554169589866)) (node (lf 129205167022219) (lf 14564368533) (lf 3178821) (lf 129205167022219))) (node (node (lf 10403029131) (lf 828762948696850582) (lf 127008828350631) (lf 737315)) (node (lf 954848893111279762) (lf 4722659250934311747632) (lf 4501537042520552914994) (lf 15436636262)) (node (lf 2214830105) (lf 15906611405) (lf 4722929499901061333052) (lf 2214830105)) (node (lf 97318524510375) (lf 66526426882073) (lf 3285391) (lf 97318524510375))) (node (node (lf 1171471) (lf 106115288719513) (lf 136355549880520) (lf 136351119769646)) (node (lf 48932092846089) (lf 1663171) (lf 139104933028083) (lf 16107044942)) (node (lf 106113677861009) (lf 7583965263) (lf 1007679) (lf 106113677861009)) (node (lf 62126769446929) (lf 414381199000682522) (lf 9664380944) (lf 62126769446929)))) (node (node (node (lf 2617368583) (lf 102816619585683) (lf 6241853473) (lf 126454038577176)) (node (lf 114910844690577) (lf 103366643761306) (lf 131957302051020) (lf 12482953274)) (node (lf 12550643867) (lf 109964519030918) (lf 2039929) (lf 16107044965)) (node (lf 7046766631) (lf 133055068520594) (lf 3350935) (lf 7046766631))) (node (node (lf 84122371432583) (lf 31339772796967) (lf 827491) (lf 10469810204)) (node (lf 12013756563) (lf 139101174472861) (lf 132507057856689) (lf 131954281152576)) (node (lf 10805797007) (lf 50033081278475) (lf 8389615723) (lf 136355683172466)) (node (lf 128655344099466) (lf 48934106587207) (lf 3342661) (lf 128655344099466))) (node (node (lf 11476787339) (lf 100617260679318) (lf 127558852591782) (lf 102266258800686)) (node (lf 47832446984199) (lf 106115557171377) (lf 134706483585203) (lf 16107724912)) (node (lf 2214797329) (lf 61028331806795) (lf 139104664527037) (lf 2214797329)) (node (lf 96768768688294) (lf 103972048106303450790821912) (lf 3252619) (lf 96768768688294))) (node (node (lf 43433863536647) (lf 16711688377) (lf 4501501009324950700074) (lf 12214362166)) (node (lf 119307817394327) (lf 630851) (lf 16980549875) (lf 737366)) (node (lf 417827) (lf 5436448785) (lf 576527830432464958) (lf 417827)) (node (lf 132504104607889) (lf 1810525) (lf 131951059927056) (lf 132504104607889))))) (node (node (node (node (lf 548875) (lf 131954281685136) (lf 68725718605853) (lf 10200834072)) (node (lf 11745239183) (lf 33539064422427) (lf 129758144512202) (lf 12214640694)) (node (lf 7969822186296669536392) (lf 1679561) (lf 16980549845) (lf 16241279062)) (node (lf 30239724199943) (lf 132505178546321) (lf 8658034801) (lf 30239724199943))) (node (node (lf 9597689991) (lf 1548467) (lf 70374918848544) (lf 138548666662936)) (node (lf 7674638256168252850312) (lf 68723839311931) (lf 7584211023) (lf 131953878499386)) (node (lf 837755303000948874) (lf 15638012103) (lf 4722911483302723125304) (lf 131956831289446)) (node (lf 32438747488267) (lf 7852433429) (lf 3309861) (lf 32438747488267))) (node (node (lf 109961364447366) (lf 4353710855362368126998) (lf 4353927054535982596166) (lf 136349911810076)) (node (lf 10268876947) (lf 4362592303) (lf 132506990543024) (lf 1597518)) (node (lf 1269911) (lf 14027432139) (lf 8255332411) (lf 1269911)) (node (lf 26941189349391) (lf 531473140380385302) (lf 3318163) (lf 26941189349391))) (node (node (lf 7453250302387237781643) (lf 66524279136281) (lf 108807751488355205353373736) (lf 11677646894)) (node (lf 12282175639) (lf 106115489988768) (lf 1099011914909499570) (lf 16912449603)) (node (lf 12953329821) (lf 495439944778072134) (lf 139104060407996) (lf 12953329821)) (node (lf 35737416622125) (lf 136354006204568) (lf 95667175669776) (lf 35737416622125)))) (node (node (node (lf 1597575) (lf 11289920813158002606098) (lf 139103053717661) (lf 105563317338136)) (node (lf 44532435656719) (lf 4501284809600976371738) (lf 1941613) (lf 133053121708086)) (node (lf 32437539397651) (lf 1630279) (lf 8121147447) (lf 15435874394)) (node (lf 100617059360903) (lf 50033618231379) (lf 8657969217) (lf 100617059360903))) (node (node (lf 11208351879) (lf 1515669) (lf 106993846205060452603936802) (lf 102265050841116)) (node (lf 5570256915) (lf 106115557187741) (lf 7449960495) (lf 12885450816)) (node (lf 121506572230797) (lf 14027399305) (lf 136904835801273) (lf 131957099724906)) (node (lf 102816082649227) (lf 14295916693) (lf 3162411) (lf 102816082649227))) (node (node (lf 2885804043) (lf 101717107957911) (lf 128108608643271) (lf 12885426211)) (node (lf 117108525703317) (lf 1581121) (lf 64329148424243) (lf 1597530)) (node (lf 1318945) (lf 14832771277) (lf 2072701) (lf 1318945)) (node (lf 4058562945784431853582) (lf 5973401673) (lf 3211625) (lf 4058562945784431853582))) (node (node (lf 112710479126669) (lf 12953526455) (lf 136905372803273) (lf 128654538260526)) (node (lf 819738705199775878) (lf 680003) (lf 13724918087124272316500) (lf 827470)) (node (lf 88521223381137) (lf 1712209) (lf 1056831) (lf 88521223381137)) (node (lf 62125695688721) (lf 51133398278171) (lf 9664225296) (lf 62125695688721)))) (node (node (node (lf 106662426919046) (lf 12550824083) (lf 138553297895580) (lf 10201251864)) (node (lf 97316510998665) (lf 846779546229620890) (lf 132507057873101) (lf 12482797626)) (node (lf 10404224881745549475850) (lf 98531217785703672605851654) (lf 7986798679) (lf 16643981402)) (node (lf 100067236438150) (lf 133604958691475) (lf 3227907) (lf 100067236438150))) (node (node (lf 13356032135) (lf 2007189) (lf 128658297348290) (lf 10469621788)) (node (lf 10403111059) (lf 139100906021021) (lf 1974385) (lf 12885639232)) (node (lf 8117414157133615939724) (lf 1663051) (lf 136904768684216) (lf 133057014022256)) (node (lf 102266259726474) (lf 16443482325) (lf 3195205) (lf 102266259726474))) (node (node (lf 11476770955) (lf 101167352135846) (lf 127558852821190) (lf 15704342563)) (node (lf 1237015) (lf 4722659250934311747616) (lf 4501537041969656250418) (lf 15704342595)) (node (lf 35736342732817) (lf 14832738445) (lf 4722929499901061201980) (lf 35736342732817)) (node (lf 97318524510351) (lf 5973385241) (lf 3277173) (lf 97318524510351))) (node (node (lf 43431850270727) (lf 136902151184567) (lf 1925227) (lf 138550143057966)) (node (lf 3246879176145877778452) (lf 1728707) (lf 136905641320661) (lf 16241279054)) (node (lf 864779649611399312) (lf 5436465169) (lf 974959) (lf 864779649611399312)) (node (lf 106114751783057) (lf 549489738181656602) (lf 9664413712) (lf 106114751783057)))) (node (node (node (lf 4764852231) (lf 133603213631667) (lf 5973352481) (lf 128653061865496)) (node (lf 6493974569610265067656) (lf 102816283967642) (lf 138554371817676) (lf 12482986042)) (node (lf 102814874558611) (lf 1646665) (lf 66528440393785) (lf 16241279077)) (node (lf 7046897705) (lf 1744981) (lf 3293463) (lf 7046897705))) (node (node (lf 110510650499207) (lf 34638441930775) (lf 860261) (lf 126454307012636)) (node (lf 14161240211) (lf 16980091037) (lf 132507057660081) (lf 133053792796736)) (node (lf 1319067) (lf 112163810721930) (lf 8389615707) (lf 138554706460786)) (node (lf 1053944579064422538) (lf 65426915254343) (lf 3162439) (lf 1053944579064422538))) (node (node (lf 13624270987) (lf 1515577) (lf 127008761233574) (lf 105564793733166)) (node (lf 10256777027746147745798) (lf 106115557105825) (lf 133605898215603) (lf 16241279043)) (node (lf 4362346521) (lf 44535523139599) (lf 139104127525053) (lf 4362346521)) (node (lf 96768768688270) (lf 136903762026649) (lf 3187075) (lf 96768768688270))) (node (node (lf 9731956875) (lf 16711622809) (lf 4501501009324950503466) (lf 13087719478)) (node (lf 101715094462601) (lf 11953940565911115726914) (lf 16443662549) (lf 827478)) (node (lf 811043) (lf 7583965257) (lf 8658067577) (lf 811043)) (node (lf 105564995960976) (lf 6241869909) (lf 133050571571216) (lf 105564995960976))))) (node (node (node (node (lf 9518817198302440800262) (lf 1466419) (lf 8389369941) (lf 95667712540696)) (node (lf 11745222795) (lf 4501284810151336230954) (lf 129758144512170) (lf 126456051843126)) (node (lf 7969822190145161576584) (lf 1745097) (lf 8121147507) (lf 16643981398)) (node (lf 56628540203047) (lf 131955422757064) (lf 1056889) (lf 56628540203047))) (node (node (lf 11208302727) (lf 1466517) (lf 70374650413088) (lf 10469269532)) (node (lf 5570207763) (lf 68723570860061) (lf 7584210991) (lf 133053390143546)) (node (lf 1286173) (lf 13490512009) (lf 136905641238745) (lf 133056342933606)) (node (lf 58827831894059) (lf 14564368595) (lf 3326245) (lf 58827831894059))) (node (node (lf 109961364504713) (lf 4353710855362368028694) (lf 4353927054535982596134) (lf 138548935098396)) (node (lf 117108257235091) (lf 4228341815) (lf 132506722107568) (lf 704579)) (node (lf 1269903) (lf 14832738507) (lf 8255266907) (lf 1269903)) (node (lf 61026184060971) (lf 531472590289027094) (lf 3162467) (lf 61026184060971))) (node (node (lf 15944059559947) (lf 66524816023593) (lf 136905372803303) (lf 11677679662)) (node (lf 100615582834823) (lf 106115221553312) (lf 133605831098546) (lf 16913031292)) (node (lf 10805780625) (lf 495439944778072078) (lf 1056891) (lf 10805780625)) (node (lf 35737416622121) (lf 136354006106264) (lf 100065222246416) (lf 35737416622121)))) (node (node (node (lf 1204363) (lf 12550856883) (lf 139103053652125) (lf 10201096216)) (node (lf 2951695242168969052172) (lf 103916399648939) (lf 68727060930667) (lf 136351656640566)) (node (lf 50031738724379) (lf 47834058006599) (lf 7986896999) (lf 15704342618)) (node (lf 127005875364007) (lf 63228026216531) (lf 1056833) (lf 127005875364007))) (node (node (lf 13355835527) (lf 2007225) (lf 106994141352965631956762658) (lf 105563585773596)) (node (lf 10134659219) (lf 139101174472891) (lf 7449927759) (lf 13087801408)) (node (lf 6936696433977169445004) (lf 15638143177) (lf 136905574121688) (lf 133056611369066)) (node (lf 129205167055019) (lf 14832836821) (lf 3162419) (lf 129205167055019))) (node (node (lf 5033287691) (lf 101717107859607) (lf 128108608643239) (lf 548899)) (node (lf 14295441557) (lf 35738222010417) (lf 4501537042520553046098) (lf 827459)) (node (lf 18143888220177) (lf 15906513101) (lf 68727732084797) (lf 18143888220177)) (node (lf 4058562945784431820814) (lf 8120901719) (lf 3309929) (lf 4058562945784431820814))) (node (node (lf 112159850864778) (lf 12416639129) (lf 131957033582792) (lf 131953073193006)) (node (lf 1253401) (lf 811075) (lf 13724936101522781798484) (lf 15435874382)) (node (lf 106113677893785) (lf 5436465229) (lf 1007735) (lf 106113677893785)) (node (lf 62126769446957) (lf 50033349713947) (lf 13087408144) (lf 62126769446957)))) (node (node (node (lf 1105927) (lf 16308986035) (lf 138553297830044) (lf 10201284632)) (node (lf 114910844559501) (lf 103366643826858) (lf 139104127639757) (lf 13087752250)) (node (lf 10537361555) (lf 98531217821732469624815622) (lf 7986798647) (lf 16912449626)) (node (lf 126455515504774) (lf 133055135768770) (lf 3293443) (lf 126455515504774))) (node (node (lf 7305658333200028598407) (lf 1098981675520901268) (lf 133056343859394) (lf 10469687324)) (node (lf 12013723795) (lf 12953559197) (lf 62129856716849) (lf 126456722931776)) (node (lf 8117414157133615890572) (lf 50033081294923) (lf 1121530463204868280) (lf 136355548954736)) (node (lf 128655344124075) (lf 14832803989) (lf 3260741) (lf 128655344124075))) (node (node (lf 13624254603) (lf 101167352135830) (lf 127558852821158) (lf 16643981347)) (node (lf 47832447000599) (lf 4722659250934311682080) (lf 134706483716307) (lf 15705071722)) (node (lf 2214830097) (lf 15906480269) (lf 4722929499900524331068) (lf 2214830097)) (node (lf 97318524477583) (lf 5973286937) (lf 3309941) (lf 97318524477583))) (node (node (lf 43433863553039) (lf 136901614297241) (lf 59930565173323) (lf 102266795671606)) (node (lf 3246879176145877778440) (lf 1859779) (lf 16712114419) (lf 16643981390)) (node (lf 319523) (lf 62127843434513) (lf 974911) (lf 319523)) (node (lf 132504104607919) (lf 549489738181591066) (lf 126453501706256) (lf 132504104607919)))) (node (node (node (lf 2617434119) (lf 133602945163411) (lf 70374918914128) (lf 131951596797976)) (node (lf 7674566190327676371080) (lf 1548349) (lf 138554573168844) (lf 12483076154)) (node (lf 102814874558603) (lf 5973352521) (lf 4722911483303528562776) (lf 16643981413)) (node (lf 1400875) (lf 7852433491) (lf 3244315) (lf 1400875))) (node (node (lf 110511187370119) (lf 30239992635415) (lf 893029) (lf 128653330300956)) (node (lf 14161436819) (lf 1135012671898730652) (lf 132506789224625) (lf 136352327729216)) (node (lf 10805764239) (lf 1679437) (lf 8389615675) (lf 138555109113976)) (node (lf 3288703019) (lf 65426781003847) (lf 3211591) (lf 3288703019))) (node (node (lf 11476885643) (lf 35737953558569) (lf 1908841) (lf 11677491246)) (node (lf 10268893331) (lf 869298094524989600) (lf 134156727894226) (lf 16241942642)) (node (lf 4362346513) (lf 44535523106831) (lf 139104597410012) (lf 4362346513)) (node (lf 96768768655502) (lf 136903761928345) (lf 3219847) (lf 96768768655502))) (node (node (lf 96216999387275) (lf 136902151184537) (lf 4501501008774590709802) (lf 12214452278)) (node (lf 6789122479188201341064) (lf 1646787) (lf 139104933028053) (lf 15435874390)) (node (lf 1315106069726691362) (lf 5436416017) (lf 8658067569) (lf 1315106069726691362)) (node (lf 131954281685166) (lf 6241869901) (lf 136349106503696) (lf 131954281685166))))) (node (node (node (node (lf 1138823) (lf 32439284424723) (lf 8389369933) (lf 100065759117336)) (node (lf 11745222791) (lf 4501284810151336230938) (lf 129758144315562) (lf 128655075131446)) (node (lf 7969822190145161560200) (lf 1745101) (lf 8121147495) (lf 16912449622)) (node (lf 88858040197222780681601030) (lf 114912656949392) (lf 8658034753) (lf 88858040197222780681601030))) (node (node (lf 13355786375) (lf 2007219) (lf 1859683) (lf 95667980976156)) (node (lf 1812127763) (lf 68723839311901) (lf 7449960551) (lf 136351925076026)) (node (lf 3394471143134332141588) (lf 14564335817) (lf 136905641238713) (lf 136354877866086)) (node (lf 58827026554891) (lf 14832804051) (lf 3162407) (lf 58827026554891))) (node (node (lf 1138699) (lf 4353710854812276670486) (lf 4353927054535982366758) (lf 11677319203)) (node (lf 10537312403) (lf 4228341807) (lf 1990771) (lf 1597526)) (node (lf 1237135) (lf 15906480331) (lf 8255266875) (lf 1237135)) (node (lf 61026184060967) (lf 1777753) (lf 3309923) (lf 61026184060967))) (node (node (lf 24740957921293) (lf 66524816023577) (lf 132506789404873) (lf 11677769774)) (node (lf 12282159251) (lf 581699) (lf 2007157) (lf 704590)) (node (lf 12953329817) (lf 495439944778039310) (lf 1056887) (lf 12953329817)) (node (lf 35737416622097) (lf 51133398278219) (lf 102264245534736) (lf 35737416622097)))) (node (node (node (lf 1597579) (lf 12282388627) (lf 138553297895628) (lf 13087473688)) (node (lf 2951695242168969052168) (lf 103916399583387) (lf 110016824881924623227781164) (lf 138550679928886)) (node (lf 50031738707987) (lf 56630687948871) (lf 7986896983) (lf 16107044954)) (node (lf 127005338427527) (lf 50033618214931) (lf 3162371) (lf 127005338427527))) (node (node (lf 11208417415) (lf 1548437) (lf 106994141370980030466244642) (lf 10469531676)) (node (lf 10403094675) (lf 12685107357) (lf 7449927727) (lf 12885540928)) (node (lf 8117288054694580748428) (lf 14564270217) (lf 136905574121656) (lf 136355146301546)) (node (lf 129204361715851) (lf 16443449557) (lf 3350935) (lf 129204361715851))) (node (node (lf 2885902347) (lf 100617327796375) (lf 128108608413863) (lf 704547)) (node (lf 14295474325) (lf 35738221944865) (lf 4501537042520553046066) (lf 15435874371)) (node (lf 35736342732825) (lf 14027432077) (lf 4722929499901061333084) (lf 35736342732825)) (node (lf 4058562945234340462606) (lf 5973401625) (lf 3342701) (lf 4058562945234340462606))) (node (node (lf 112160656171146) (lf 16711622839) (lf 136355080093896) (lf 133052584837166)) (node (lf 48932092846101) (lf 1630403) (lf 13724936103172250566740) (lf 15704342606)) (node (lf 106113677893777) (lf 5436465225) (lf 1007727) (lf 106113677893777)) (node (lf 62126769446953) (lf 549489738181656650) (lf 9664315408) (lf 62126769446953)))) (node (node (node (lf 1543626759) (lf 16308920467) (lf 6241853521) (lf 10201374744)) (node (lf 114910844559497) (lf 103366643826842) (lf 139104396091597) (lf 12482887738)) (node (lf 10537361547) (lf 126457260597442) (lf 7986667575) (lf 15704342629)) (node (lf 126456052375686) (lf 116562394103954) (lf 3326211) (lf 126456052375686))) (node (node (lf 22541666230281) (lf 1499191) (lf 133056612294850) (lf 10469720092)) (node (lf 14161207443) (lf 16980123837) (lf 132507057856721) (lf 128655746220096)) (node (lf 10805797015) (lf 58829979639883) (lf 8389615731) (lf 138554572243056)) (node (lf 128654538793098) (lf 16443416725) (lf 3293509) (lf 128654538793098))) (node (node (lf 10403045515) (lf 101167352037526) (lf 1044962122311188646) (lf 100067235512366)) (node (lf 47832446984211) (lf 4722659250934043246624) (lf 134706483716275) (lf 16107044931)) (node (lf 4362346525) (lf 44535523139655) (lf 139104664527069) (lf 4362346525)) (node (lf 96218744414351) (lf 8120901657) (lf 3342709) (lf 96218744414351))) (node (node (lf 43433863536651) (lf 12953526425) (lf 4501501009324950700106) (lf 105565330604086)) (node (lf 119307280507029) (lf 598083) (lf 139104664576213) (lf 16912449614)) (node (lf 352291) (lf 7583965261) (lf 909375) (lf 352291)) (node (lf 132503030849681) (lf 549489187821797402) (lf 128652524994576) (lf 132503030849681)))) (node (node (node (lf 4764917767) (lf 133603213598867) (lf 50583441113120) (lf 133051108442136)) (node (lf 7674638247921714299016) (lf 35738222026797) (lf 7584211051) (lf 126456320278586)) (node (lf 12550627475) (lf 14027399367) (lf 4722911483303528562744) (lf 16912449637)) (node (lf 32438747504683) (lf 7852466261) (lf 3178789) (lf 32438747504683))) (node (node (lf 110511187435657) (lf 65424633258023) (lf 958565) (lf 131951865233436)) (node (lf 7748434236364146507923) (lf 4362592315) (lf 132506990739664) (lf 138551351017536)) (node (lf 1319063) (lf 7315497035) (lf 8255332459) (lf 1319063)) (node (lf 1433647) (lf 531473140380483654) (lf 3342675) (lf 1433647))) (node (node (lf 13624369291) (lf 35737953558553) (lf 66528037642343) (lf 13087653934)) (node (lf 100615582834835) (lf 106115490054320) (lf 134156727894194) (lf 16643981379)) (node (lf 10805813401) (lf 61028197556295) (lf 139104597409980) (lf 10805813401)) (node (lf 96218677297294) (lf 136354006204616) (lf 83572547584016) (lf 96218677297294))) (node (node (lf 9731956871) (lf 1116998273120780440) (lf 130307900334283) (lf 12214517814)) (node (lf 7969714099905612644488) (lf 1679555) (lf 16980582645) (lf 15704342614)) (node (lf 1368103) (lf 7583965201) (lf 1056893) (lf 1368103)) (node (lf 131953275027600) (lf 8389369947) (lf 138548129792016) (lf 131953275027600))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7c60f581f10cb5 0x7c42f181e90bd1 0x1cfe251836283e3 0x128c376474186e2) (w 0xc9c18447438942 0x1d1e28384428e8b 0x1d2639184a50cd1 0x1d2425084af0cd9)) (q (w 0x1d2e0f382d68e93 0x114a3a6c1850891 0x141c28e474f8862 0xb0432b475188be) (w 0x15242bc47538586 0x1d5e25085788eab 0x1d6616082610481 0x10923adc50b0a3d))) (q (q (w 0x6b40ef475d82ba 0x1d860c281c88ebf 0xb5a3b1c21b04a9 0x100431f476583d2) (w 0x34c12a47678e1e 0x1dae0ac84248ed3 0xb1c32d476d86fe 0x15142a3869a8edf)) (q (w 0xafc16086748ee3 0x141c28486fc8ee7 0x1c9c28987048eeb 0x142433147778eea) (w 0x145c34647798ce2 0x142c33f477b8a12 0x72a3bec77b0e0a 0xafc32c477f834a)))) (q (q (q (w 0xf3421247818586 0x10040af86348f07 0xf341eb86f90c26 0x1e160a584250846) (w 0x16b23c3c21f0025 0x5f4105859f0bb6 0x16b615182d08417 0x111a3c4c0250085)) (q (w 0x117c291478b88be 0x1e3e24884be8f1b 0x120a3c8c4f109c1 0xaac35447938922) (w 0xacc34847958d7e 0x4a3cac7950572 0x21400947978d8e 0xb523ccc6570cf6))) (q (q (w 0x14ec354479b857e 0x1634359479d8d36 0x1e8636580128f3f 0x4a3d1c6e50025) (w 0x1a5400947a58d5a 0x1ea608a81170f4f 0x1cf23d5c205050d 0x19da3d6c7070a12)) (q (w 0x4a3d7c6b10a2e 0x98438247b18cf6 0x1a3a3d9c6b10cfe 0x63412c47b58a2e) (w 0x19fc1e6868c8f6f 0x1eee13a82548f73 0x1a623dec2a90ce9 0x14dc2a947bf8552))))) (q (q (q (q (w 0x1f0e2d882fa8f83 0x1f1634c85090d4d 0x16660be85990b49 0xa5a2d2c4f10a61) (w 0x17414a47c7855a 0x21433047c9852e 0x48408f87a08f97 0x1f3e164865a8f9b)) (q (w 0x1f4635782c10cf9 0x1aea3e9c1ad090d 0x1af23eac6bd0a0a 0x1aea3ebc6770a16) (w 0xb7a3ecc6b10a1e 0x13c426f47db83ea 0x1f7e21884848fbb 0x1f8639484650e6d))) (q (q (w 0x1cda3f1c38d07e5 0x14b23f2c67303ea 0x119437e47e789e2 0x125c26147e98e02) (w 0x16342c286bc8fd7 0x1fbe2c2868c8fdb 0x1fc633484650cd9 0x1c323f9c22304a5)) (q (w 0x1dc63b886a10a92 0x11623f9c18d0fe5 0x6340ef47f5831a 0xa8c15086448fef) (w 0x1fee29b85788ff3 0x1ff632082a10d49 0x1ffe359838d0d75 0x200632d84b10d5d)))) (q (q (q (w 0x200e17782f508b5 0x1bf2402c65f0025 0x4a403c6e7095a 0x161439348098d86) (w 0x20360d581da9017 0x130c260832908dd 0x144c2868702901f 0x16242c287349023)) (q (w 0x205610c82549027 0xcb4262481781be 0xf343384819864e 0xd3424e481b8cc6) (w 0x207e2748520903b 0xa22410c2a705a5 0xa1a411c2a5034a 0x16404d48258412))) (q (q (w 0x55c169482780a6 0x20ae00481229053 0xa5a416c3d70a41 0x91a417c2210452) (w 0x176c2c748318412 0x5f4002859f1067 0x6860d081a7106b 0x1020d3c45d0a3d)) (q (w 0x3f40808837865e 0x20ee15382d49073 0x163e2c8858f0009 0x3a42c8c0e70025) (w 0x20b6131882c907b 0x154241fc48d0aa9 0x1ecc169455189ce 0x210e0f082d49083)))))) (q (q (q (q (q (w 0xb5a422c17f0489 0x984310484783c2 0x10a423e484984be 0x1a9c0d286709097) (w 0x195c130865a909b 0x21461318520909f 0x17e02e805f0911 0x13042618329070d)) (q (w 0x16402d848890a7 0x21560c281cc80b7 0x121242bc26105ad 0x82412048598922) (w 0x2176248855c90b7 0x1b8242fc0710395 0x134a430c6ad04c2 0x139c2b048638412))) (q (q (w 0x8c42ae486587f2 0x1740ef48678ac6 0x98c0b3861290d3 0x12fa435c2370f66) (w 0xa7416a486d88ce 0x21c624584be90df 0x148a439c4e90ded 0xab42b0487588ba)) (q (w 0x21e627e856090ef 0x21ee33681e70bf1 0x21ea43ec1bf03d2 0x98c35e487b83e2) (w 0x2206069824690ff 0xc22441c2a50c59 0x11bc25f4885875a 0x2226245847a910f)))) (q (q (q (w 0x1332445c3210611 0xe9c184488d89d2 0x14b41168532911f 0x964102828a9123) (w 0x225614b86909127 0x111244bc0750395 0xa6a44cc45d030a 0x824268489b840a)) (q (w 0x227e236852c913b 0x11da450c1af03bd 0x65412c48a3884e 0x229e3078012914b) (w 0x1482454c1e105c9 0x8a417148ab89ce 0x20cc2d848ad85ca 0x20d22d8c2fb000a))) (q (q (w 0x86c12c4833840e 0x22c610d829a915f 0x1572459c4e70aa5 0x43431a48b5875e) (w 0x163435f48b78df2 0xc8418c48b98afe 0x104c18384149177 0x10561bf84248827)) (q (w 0x1e6a45ec3b309b9 0xf3c21048bf8542 0x19ca461c5651183 0x152438748c58ac2) (w 0x232610d84e4918f 0x15e2465c20f04a9 0x15fc2bc48cd8a0a 0xdc13480f4919f))))) (q (q (q (q (w 0x3d62a487e2806f 0x9a619a83390b61 0x2346194831f08b1 0x2082469c2290a61) (w 0x161c16948218b02 0x235e1a8849a91ab 0x1d4c46cc58b0af1 0x2376273851c91b7)) (q (w 0x237e340838d0cfd 0x2386251837106c9 0x14e424f848d08ed 0x9c192804291c7) (w 0x239e23284c491cb 0x16c2474c16d05c1 0x11f22d8c38f0716 0x8c414a48eb866e))) (q (q (w 0xf5c29148ed844e 0xfd2478c45f11df 0x15e2479c53b07fe 0x89c27248f58962) (w 0x84426f48f789ba 0xffc29d854e91f3 0x23f627d84dc91f7 0xadc24e48ff8862)) (q (w 0x240617082e503f2 0x1814481c0d50785 0x198c32b850b120b 0x24260b28148920f) (w 0x34c1e1490b80f6 0x195c285890b121b 0xc3c48380410cc6 0x23fc33486631036)))) (q (q (q (w 0x240a483c5190cc2 0x198c187890f87a2 0x142c47f86690c0a 0x12ec1c249118cae) (w 0xd92489c09b013a 0x32c07e491586e6 0x55432d862704ee 0xdcc212814b02ba)) (q (w 0x206c486890b0bc6 0x241c4888663061e 0x146433088ff0cd2 0x19ca483c6570a16) (w 0x88429849118922 0x195c28a83c2922f 0xf6c06a86049233 0xf1c331830f1232))) (q (q (w 0x195c27984e1122e 0x19b248dc6691233 0x160c2bd89119222 0x246c3388907123b) (w 0x2442483c8ff0cc2 0x2402488c5890afe 0xf6c482491f84ee 0x13cc2708917078e)) (q (w 0x241632b86690a2a 0x189c490c4010841 0x196a491c1170cca 0x5540ab85e3123e) (w 0x35430281170c4e 0x45c313491f8296 0x247c1e1492582a2 0x247e331881b1246))))))) (q (q (q (q (q (q (w 0x247a493c53b0ce5 0xc1c331830f120a 0x198448386570a2a 0x19c2482c8ff0cd2) (w 0x1984482891d1232 0x22c2482c8ff0cd2 0xffc21049078362 0x14bc22e84429233)) (q (w 0x15e43c0865b04e6 0x152418784ad0a26 0x24a6332891f8cb2 0x19a427984dd084e) (w 0x23fc33089070cc6 0x5a40a4492b920a 0xdcc212492d80f6 0x34c49685e3125f))) (q (q (w 0x15e43c0865b0786 0x12b432c85130a92 0x19943318661061e 0x65412b49319036) (w 0x178c0ac860504e2 0x10c489492d925a 0x5442f1862700d2 0x38c0a3860502b2)) (q (w 0x15e43c0865b125a 0x12b432c85130a92 0x52c33486630cc2 0x24ac49883070cca) (w 0x241447f8669120e 0x244e15c82e0920f 0x13cc270821b1251 0x248a494c8ff0cd2)))) (q (q (q (w 0x9c448049239036 0x5540ab85e30cb6 0x249430281170c4e 0x198449489230296) (w 0x241c02e8489084e 0x244448283070cc6 0x240423f88fc9203 0x23f618783c288ff)) (q (w 0xf6c30280d50cc2 0x245c28b8669078e 0x137427086630862 0x120414d490189e6) (w 0x1992482c78709ca 0xb1433084ad0eaa 0x142c32f89050cb2 0x153a482c6690ce2))) (q (q (w 0x1024210490787fe 0x19cc47d86649247 0x23ee27084e709ee 0x4c24589050172) (w 0x2406480865f08fe 0x139424487870365 0x195c10e88fa920b 0x241421889111202)) (q (w 0x197c23f80130916 0x2406256857891f7 0x197c23f833b11f5 0xacc313447f860e) (w 0x23ee1ff84010ce6 0x198a462c3ff118a 0x86c3328661123e 0x246c26e842709c2))))) (q (q (q (q (w 0x241633484f30cc2 0x139c27b89070ce5 0x247e27b89271237 0x23a2462c3f91189) (w 0x231421048e98556 0x15e429d867309ee 0x1d5432c84ad0a0e 0x1382462c4ad0a0e)) (q (w 0xbea27dc21b09f6 0x84427045b98b72 0x19642a4891b124b 0x195c245866509f6) (w 0x181401c80fc89f7 0x5740ad80d30bc6 0x52c170865b0786 0xb141128223118a))) (q (q (w 0x138410a86590442 0x141c2458665123e 0x13ec3308663061e 0x11fc48286711036) (w 0xcc22a447f8cd2 0x23fc488847e89f7 0x1d463a8866c88ff 0x19b43a4845f0e8d)) (q (w 0x139c24589068e8f 0x19a2462c6730a76 0x56c16947478e8e 0x108a482c2a311ff) (w 0xffc20e490786d6 0x246e29d85789223 0x1e1a48fc45f0885 0x109c3a349278362)))) (q (q (q (w 0x1d463a886689253 0xa1a495c30f06c5 0x1082496c2a5021a 0xdac20e493182b6) (w 0x24d613a85309267 0x108249bc25b0a3d 0xf44428493982ae 0x24ee03780a090a3)) (q (w 0x153a49ec57f0ce5 0x15f426e893f89ce 0xf1c20e49418ce6 0x24fe49f84e09287) (w 0x10724a1c943113d 0x19841b889431036 0x19b42be894109ae 0x122c33983ff0a76))) (q (q (w 0x11fc18484950926 0x122c1ff893f0cbe 0x14ec249866d0afa 0x11fc18484950ce6) (w 0xbc0ca447f8cbe 0x199249fc25304aa 0xdc420e447f88fe 0x250e21888f69283)) (q (w 0xa8c142447f88fe 0x251e18783be928b 0xfba4a4c4f5113d 0x144c331494b8666) (w 0x252440d494d8cd2 0x198418783bf078e 0x2534334847f0712 0x251c33049498cc6)))))) (q (q (q (q (q (w 0xf3c498494f9036 0x9e44a8c6050cb6 0xea41d2853104f6 0x124433983ff0cc6) (w 0x252424983090cca 0xe244a7847f0cbe 0x19a423f86630a26 0x254e2568660929f)) (q (w 0x196c4aac2790a61 0x253c48e85810ce2 0x19cc18483a50752 0x197c4a484910926) (w 0x2504330494988fe 0x9524abc3ff129f 0xc1c24e4959816e 0x6cc244495b872e))) (q (q (w 0x23e627a88f892bb 0xe9c469c8d30ac1 0x12542788309074a 0x197c23f88c512bf) (w 0x137c05e895a918b 0x257c4a48431118a 0x2316332865f08fe 0x114c22a80330631)) (q (w 0x25860a5842492b7 0xefa4b1c47108a5 0xe2433187791036 0x23144b1830b08fe) (w 0x14b2462c9490862 0xcec4ae496588ca 0x25a60c9845a92cf 0x8544b380070632)))) (q (q (q (w 0xea426f84310422 0x197c46284930612 0x23164a4843108fe 0x2474338895f1279) (w 0x11fe23f865f118a 0x1072462c3ff07dd 0x13c42ae491d87f2 0x25260ae85e2927b)) (q (w 0x9f44afc46d0a65 0x257e13a895e92cf 0x236a492c4f51249 0x259c32d895f0a26) (w 0x25041e383cf0c0a 0x1d24336866907fe 0x236e330853b0cc6 0x257e332866d0b12))) (q (q (w 0x227c1fc83c7129d 0x257c33984f1127a 0x257e336847f0b12 0x19924b3c5b705f5) (w 0x109c26e496b87fe 0x237426e496d89ce 0x117c2838583084e 0xc3c3a3866d0cd2)) (q (w 0x160c28e47478cc2 0x1d1a46ec45f0a0e 0x198c33886691036 0xe04261474792be) (w 0x11240cc846292bf 0x88c2af41998886 0x25be27884e108c7 0x7e432d89250ea5))))) (q (q (q (q (w 0x130c20e83730bc6 0x14ec2bc89719266 0x25bc33983ff0afe 0x198c28984ad08fe) (w 0x38c13a876292df 0x6623b1c7530f02 0x170c2e385cd085e 0xf2c1e482fb0b6e)) (q (w 0x198c289830f12de 0x191c32e8661095a 0x19a423984c70cce 0x1d1c28c84b3067a) (w 0x108a0ccc65f0612 0x161420e433d87fe 0x96c3b4884e8793 0x1e040ae88d50786))) (q (q (w 0xae426b829d0cb6 0x189c2ae85630566 0xf241ff84010ce6 0x178c331881b061e) (w 0xd2c1c086610906 0x221c283836b0686 0x19a423f81990ce2 0x19943a3865f0612)) (q (w 0x16de18787408333 0x181413e87630cb5 0x25c41e383cf0a62 0x11fc46d86610af2) (w 0x198c289819909e6 0x254c1ff853b0cd2 0xc3c22145cd8cd2 0x152408683f48e8f)))) (q (q (q (w 0x118e23186728ec7 0x13cc270847f0b9a 0x15fc23145cd8332 0x1992231c4f309c2) (w 0x66423f84630b9a 0x1d44499888688c7 0x1da60ce82848b9b 0xcea427c1550841)) (q (w 0x236e242848300c2 0x19a4187892909b9 0xffc2ae86729253 0x254e1e4893387f2) (w 0x24a4443836b0cca 0x198c33886611036 0x1732494c47f08c6 0x19cc40d866507fe))) (q (q (w 0x161449484e709ee 0x11fc0cc84630ce2 0x46415582968333 0x221c1b5895288c7) (w 0x6664a181988b9b 0x15e2494c465097d 0x97c16b49538afa 0x954017825292df)) (q (w 0x25ce144865892e3 0x10d24bac2730a61 0xbcc1cb443585ea 0xc5e1778316872f) (w 0xcea18cc2ef0631 0xbcc1ca433b85e2 0xe661798398872b 0x22ea43dc2cb10f5)))))))) (q (q (q (q (q (q (q (w 0x5dc0d448bb85de 0x10ee21d84608353 0xc52230c43f09d9 0x10fc277431585ce) (w 0x13ae21f84ea89db 0x123a0c3c175030d 0xbac1c8443d887a 0x5d60ba81888723)) (q (w 0x10b20c4c2e70625 0x5ec215431382f6 0x5ee0bd842e8857 0x1db2216c0851141) (w 0xafc2d6442f8b12 0x13be4358704891f 0x82a20ac5890829 0xb643f9417982f2))) (q (q (w 0xb6629e88228417 0x91a2d6c53b119d 0x5dc0d0476d858a 0x9a617482688343) (w 0x10823f9c53b07dd 0xbac2d848238b1a 0x21ae2c4841c8b63 0x1fea450c4a10885)) (q (w 0x161447847fb8b02 0x23c61e78902919f 0x24124bbc5170af1 0xf341e44905857e) (w 0x16562ca80048793 0x122cbc5970009 0x167c0be40058b26 0x167e2d0817c8b27)))) (q (q (q (w 0xbea0bec5a302f9 0x16d417d45a18b66 0x168e2ed85c485f7 0x169a2d9c5db0b75) (w 0x176c2d545a78bb6 0x167e2ee859e8b57 0x122d0c5dd0b41 0x174417d40058bb2)) (q (w 0x166e2e1859a85f7 0x16522dac5c30b81 0x170c4b345958b86 0x165e2d785968b77) (w 0x10aa189c2ed0625 0xbb40bd442b85da 0xc4e21c831282f7 0x5ea215c4390855))) (q (q (w 0xbd4219417b8872 0x170617a80128b5f 0x4a2e1c6d10025 0x1b6400945c58dba) (w 0x176631880128ba3 0x4a2edc6e10025 0x17b400945dd8daa 0x123e2c0848e8bdb)) (q (w 0xb623acc50b0eb1 0x16143c242d9858e 0x24662bf89188f0b 0x23c2467c507119d) (w 0x2f41cb49678a2e 0x129c19b892a92f3 0x25ee25385789257 0xfba4bec5450af1))))) (q (q (q (q (w 0xd44261497f866e 0x260e02e81b69303 0x1e6a4c2c1b70535 0xcdc1fb49878546) (w 0x262e06a83c09313 0x22f24c6c5390af1 0xea427248bd874e 0x12a44be498f89be)) (q (w 0x264e25485789323 0xb4a4cac49b097d 0x46414b499784ce 0x266e27989649333) (w 0x267607480e70b81 0x95a4cfc0b7072d 0x211c26149a18322 0x26961c484e09347))) (q (q (w 0x269e10e80e704a9 0x26a6297844d04a5 0x210e23288430989 0x1fca4d5c2ad0ac5) (w 0x122c26147f3866e 0x11d42a749ad8aaa 0xfca23ac3ef099a 0x15042bc49af821a)) (q (w 0x3a407388049363 0x26d606581309367 0x19a24dbc4a30af1 0xac00949b992c6) (w 0x26f6133878c9377 0x236a4dfc9470cd1 0xe344a349c18922 0x270e29f8578928f)))) (q (q (q (w 0x26e6185830f1371 0x27163388505136d 0xd8a4e3c5430af1 0xb924e4c4a9066e) (w 0x26dc33649cb83fe 0x273e4c8866a939b 0x256a4e8c38d0999 0x264c33549d388ca)) (q (w 0x275e2a083ee93ab 0x1e6a4ecc3450905 0x12fc0f083811292 0x13542e649498982) (w 0x66423f86710862 0x125c27c89328b9b 0x27760ab882293b7 0x158a4a5c94b0905))) (q (q (w 0x19b247dc3f911f6 0x13e442e49df9282 0x236c241834513c3 0x165a4f1c47f0cbe) (w 0x11ec1fb804f014e 0xfe443349e5866e 0xfbc1ab841c93cf 0x6c18a49e9877e)) (q (w 0x66e0cd843a8037 0xc2218ac38d13d1 0x158c21dc40b081a 0x27b61c483ee93d7) (w 0x66421883891295 0x27be18383de9297 0x139c31382bb0abd 0x117432d851d02ae)))))) (q (q (q (q (q (w 0x178c26184bf03f2 0x108420e836b06e6 0x22d24f8c5050ce6 0x56c30248b5875a) (w 0x19cc24889f093e7 0x153c22e887093e3 0x14144f884e90a3a 0x206c4ea841d06d6)) (q (w 0x271433686710a0a 0x27c6113829690e3 0x19aa4fac1f905c5 0x1974245849113ca) (w 0xc342dc88670c8e 0xe341e083bf0622 0x141432e86670cc6 0xfec1fe83f90ce2))) (q (q (w 0x19b443883ff0ce6 0x219a4f2c81b138a 0x12a433589f78922 0xfe41ff867313ca) (w 0x21c64e2866d10e2 0x13024e2c30311b5 0x9524f2c4c30652 0x6c1b149f984da)) (q (w 0x1241b4401b86ca 0x74134858f07ea 0x171c0bd83c30892 0x10741b685bb0f86) (w 0xc3c4f4838b071e 0x27ee334801d895a 0x11cc23f831b1286 0x19bc323865d0cce)))) (q (q (q (w 0x198c4f4838910e2 0x5c1b449fd9036 0x16c44ffc3110786 0x1074027836f06da) (w 0x12a419b83f508f6 0x199c24589fd0cd6 0x206c33189e90c8e 0x74218866893fb)) (q (w 0x664181831b11b6 0x1974333865f08e6 0x27a41c4866f0c8e 0x11f41878312803b) (w 0x163c024804f06d2 0x16ec3e185c713fe 0xfd420e836f06da 0x7433584a9066e))) (q (q (w 0x27a41c7838b13fa 0x191c32e86670cc6 0x763bc881b10e2 0x120a024c74f0cd5) (w 0x7843cd49fd8862 0x1186230851c9403 0x280e1df83e70e81 0x19bc33489910091)) (q (w 0x174c230845d061e 0x280c185830d05f6 0xffc1fe865d0cce 0x10c44e0404987f6) (w 0x276c2bc84a90cd6 0x19b4337865f0cd2 0x21c440d86630092 0x741ff86730ce2))))) (q (q (q (q (w 0x124423d866a88c3 0xa744b949c18916 0x12c4e0856311f6 0xd8c1b4836f0b62) (w 0xefc1f383eb13fe 0x19b423084ad061e 0x191c33386630092 0x19cc1fe83f90ce2)) (q (w 0x206c438801d07fe 0x12627c84de803b 0x165a00ec7790039 0xd9c1b1804d002e) (w 0xf0c05483910b7e 0x66c290404b877e 0x1362d085cb0a3a 0x115200ec01d0cc9))) (q (q (w 0x21aa0cdc45b0646 0xdc4212432386e2 0x118615682988723 0x165e1b889e10cd9) (w 0xefa2dfc5cd13c5 0x23ec1e445cb8ada 0x85427245cd8cca 0x25b445047798862)) (q (w 0x19a43a8830f08be 0x1734248866d0ef2 0x27144f145978b2e 0x197c248885d09aa) (w 0xe5c05e804889ab 0x19a421889b9060a 0xe2426a85cb061e 0x198c2b686710b2e)))) (q (q (q (w 0x19bc2a486591036 0x19ac29d86730a82 0x135600e86650a8a 0x10c44fe834511b5) (w 0xa5c26b855e8b2f 0x104446d82b30232 0x12442df8303060a 0xfe44ef86650cbe)) (q (w 0x19bc339866b09aa 0x150429d85450cb2 0x7440d86650a92 0x13561118298803b) (w 0xcb43c745bf8536 0xccc3a045cd864e 0x6c408e82988ea3 0x1eae08487aa8ef3))) (q (q (w 0xa5a438c389137d 0x127424148a19306 0xc0c233899492db 0x236c233843492e7) (w 0x94a46dc4910f1e 0xcdc1b249958436 0x26fe20484229373 0xb4a4e0c109050d)) (q (w 0x7e417249c584b6 0x210e483884293b7 0x24024f0c3710845 0x278e33489018a1a) (w 0x64a502c27305bd 0x125c2ae4a078066 0x115450384529413 0x9641108256940f))))))) (q (q (q (q (q (q (w 0x283607481911417 0x14ba507c3c70849 0xc844ad4a1184b6 0xf6c1844a1388a6) (w 0x9f41724a1587ba 0xeb41a58744942f 0x286623588908e8b 0x286e27f826f0a5d)) (q (w 0x13fc50ec2b10ac1 0x28862328890943f 0x12b425186690cda 0x143c339801d0b5a) (w 0x962511c66f0cca 0x9bc2984a258432 0x28a61068296944f 0x288c3314a2b855e))) (q (q (w 0x24062a089009447 0x143c4e684ff12c9 0x19bc3328541003a 0x1e3a511c6631446) (w 0x27cc32d4a2d88ba 0x150451189e293e7 0x1fc24f1c66f0cca 0x195a3f8c4ad0946)) (q (w 0x143c3314a2381aa 0x198a518c66f145f 0xf1c3378541062a 0x28ce33283ff13c6) (w 0x277a51ac44d04ad 0xf1c41149df88ca 0x28e610c8804946f 0x28be3378a2f1465)))) (q (q (q (w 0x15e2295c52b1469 0x19942a087f18fe2 0x1312519c01d0cde 0xc445d4a3586d6) (w 0x28f608481489477 0x252432d4a3f81a6 0xa7415c83090cb2 0x12442b188b511f6)) (q (w 0x189c1fc865f0b9a 0x198c18a89cd0802 0xf1c33786650a82 0x28cc517867313c6) (w 0xc5421b8a12862b 0x278c32f8a311466 0x23ee2868946862b 0x199418a89010cd1))) (q (q (w 0x11fc4a543158cde 0xffc4a3c94d1203 0x2526332832d0ada 0x252e32f84311425) (w 0xc544a489cd929a 0x15b423489009293 0x289a480c67307fe 0x24044a649e389ea)) (q (w 0x14b2480c315003a 0xc5400e890109ea 0x240633286731292 0xcb423f8933128d) (w 0x24ce27889cd0ada 0x11a423f85971279 0x14b44a6847f8cbe 0x240433284f11266))))) (q (q (q (q (w 0x19a2480c01d062a 0x27b426e493393be 0x19b4232894c928f 0xffc1e3801d0646) (w 0x25360ad88229293 0x210a4e6c3ff1281 0x24c430249df8546 0x14bc13982750cb6)) (q (w 0x25ca513c3ff003a 0x95407183e1064e 0x289c279852909ae 0x19b450985170cae) (w 0xc544a483c7139a 0x198c2898669003a 0x252632f89010ce6 0x10042b082bb0c4d))) (q (q (w 0x144c499897387f2 0x198c28b86571436 0xc541e3894909e2 0xeec39f4933803a) (w 0x119433683711282 0x144c33483ff066e 0x9d413989508e7f 0x1cfc1ff801d0a66)) (q (w 0x19cc33185170cae 0x108a39fc66b003a 0x9cc302865b02b6 0x228c45e494984ea) (w 0x157c24583510612 0x19a423482290ac2 0xdc44a486570a2a 0xcdc2b685730cbe)))) (q (q (q (w 0xc54278852d0a62 0x10cc4a348a3803a 0x197c451866d08ca 0x14b433583370ada) (w 0x7418a873f09e2 0x24cc39f84f112e6 0x1cfe480801d062a 0xa5a451c0e51341)) (q (w 0x1cfc33249018436 0x14ec3f8801c8e7f 0xc6c4fd47f18e7e 0x199c23981991296) (w 0xc5426386470cba 0x1cfc1e389e90712 0x198c3f889d51267 0x199439f853b07fe))) (q (q (w 0x13d410a84e08fe3 0x1fc63f88672928f 0xcb423f88710331 0x24ca23fc663078e) (w 0x19a418783c71406 0x1cfc3f8847f1296 0x21c63318315003a 0xf74302821b1445)) (q (w 0xf0c1c4819909c2 0xf1c2a485cb0cb2 0xfe442e866c8333 0xc3c0cc893310e2) (w 0x1cfc23f894b0cd2 0xc543f8801d09e2 0x1cfc4e786650cc6 0x1cfc2bc41998cca)))))) (q (q (q (q (q (w 0x9ec4f9447f8a76 0x13d44b245cb84f2 0x128c334866d0fe3 0x7418a847f095a) (w 0x11fe33286730332 0x13c429885cb0845 0x11fc18a819906e2 0x1cfc4ea45cb803a)) (q (w 0x21c6114855e8e7f 0x151439f49338922 0x19b4499866b0cca 0x11fc27885310b96) (w 0x172e00e83150332 0xfe439fc2290ac1 0x11fc27885310b96 0x7600e83150332))) (q (q (w 0x66626e897909bd 0xc560bd85a30b25 0xefa23fc4930611 0x139c3e045cb871a) (w 0x252628085309267 0x13324a5c4650329 0x13f4184495189da 0x25e6215895092e7)) (q (w 0x281a4d0c3cf1315 0x108a4e6c53304ea 0x25ea4e7c37f02aa 0x5542f1497b8a7e) (w 0xefc00f818893ab 0x22d41ef401f8782 0x1f020c4c4910b9a 0x16842de49f389d2)))) (q (q (q (w 0x16f618284108b43 0x27ee0f681ef0b31 0xb82265c4cb0485 0x9cc1704a0382de) (w 0x16ec2ea84ea9447 0x16ee1a2888489d7 0x17562a7839f09d5 0xc22513c3a507c1)) (q (w 0x173624885cd116a 0xf7a45ac30313dd 0x58c17149ef865a 0x28c60718254945f) (w 0xf0a519c21f0535 0x11944e64a418616 0x291610284d29487 0x1982523c38d0781))) (q (q (w 0x1ddc2bc401d803a 0x292e2ab852c9493 0x14c2526c2b705c1 0x13fc2b04a4f89fe) (w 0x157a529c2b714a3 0x149418482b706a2 0x29561d6865f065a 0x12fc2ab82790a5d)) (q (w 0x163432d8a5314aa 0x162433685850ce2 0x25ca529c57f0ce6 0xadc2b18561092e) (w 0x14d24b9c65f08d6 0x157a52ac27909fe 0x296615b8a5789fe 0x12e452dc27905bd))))) (q (q (q (q (w 0x294c52a82b714b2 0x1614338858d0cb6 0x15fc33985890cda 0x295615b856294a7) (w 0xc2413c83af0a5d 0x1d144b98a55092e 0x163432d865f064e 0x162433685850ce2)) (q (w 0x2956529857f0ce6 0xd2c2af83b30611 0xca425b8973056e 0x156416f49738cbe) (w 0x296425d82790a6a 0x196c5298a5512e6 0x19b42c286710b1a 0x15662bf86730b12))) (q (q (w 0x25ce2ae87450a59 0x3d2529c40107e9 0xe341f740f5821a 0x296627c856094ab) (w 0x12fa52ec4f90abd 0x90a52fc30906a2 0x149425f4a6181a6 0x72531c4970aba)) (q (w 0xdfc4df401d8ab2 0x2996118852e8ab3 0x154a533c56b12c1 0x58c1704a698812) (w 0x15ac4ab866494d7 0x19cc4abc66d003a 0x109c2224a6d878e 0x15d42b5852294df)))) (q (q (q (w 0x29ce196847094e3 0x253e00e856b129d 0x178c53ac37f0845 0xb84118853094ef) (w 0x25ac4a7881b14f3 0x15ac210494f8cda 0x29f61e7866294f7 0x742b5816914ed)) (q (w 0x29b44a7866d0296 0x253e339896b0ce6 0x253c4ab82791035 0x10c44b1481b8ce6) (w 0xbc05b8012929f 0x7740c7843292af 0xacc3144433835a 0x25ae1ff84010d1e))) (q (q (w 0x19f2536c5450d0d 0x208a53bc6870952 0x6ac14c4a7f87fe 0x2a0e08a87b09503) (w 0x1092542c19d0395 0x13843454a87879e 0x2a2e20488229513 0x1a32546c42f0c0d)) (q (w 0x10042114a8f84ce 0x2a4e0d6829a9523 0x4a54ac3d71231 0x10c42444a97805e) (w 0x2a0e08b8a829533 0x19fa54dc1b10535 0x14e441f4a9d879e 0x2a7e20089dc907f))))))))) (q (q (q (q (q (q (q (q (w 0x271a3f5c3810fd5 0x88c14d4aa18a1a 0x2a961b985e49547 0xf1c40c81f7083a) (w 0x1a2425886570ad2 0x56c4974aa78946 0x7d40fb86770bca 0x19ec50a86071032)) (q (w 0x1a241818569078e 0x2aa625886570946 0x15a420384050099 0x19e425184ad0ae6) (w 0x2a9c18d83c70d06 0x1a3c554868d09d2 0xc9c25186890f1e 0x12a4343874f0d16))) (q (q (w 0xcb419084ad0d0a 0x10041f9404d8cfa 0x19f44f4867e864f 0x15bc2b483ff11be) (w 0x1a0434583c70ae6 0x10d44ec885c880b 0x17340c484650a4a 0x1014347878f0922)) (q (w 0x19f2202ca770cf6 0xe9426e4407895a 0x101c34245cd875e 0x7442588656880f) (w 0x124c26187df0cfa 0x10c422d85cd0612 0x13433d8405080e 0x128c33e440594ee)))) (q (q (q (w 0x772202c4050d12 0x15a448844078102 0x27a6340836b0d07 0x2a9e22c81d10981) (w 0x121c553846507bd 0x134183834d0686 0x1a242568685080a 0x2a9e25886570946)) (q (w 0xf1c42e89e90d1d 0x128c34484050e8a 0x1345538309075e 0x7dc0ed44058cf6) (w 0x2a9e0d6829893d3 0x772202c4050cf9 0x29da554c44d097a 0xe941cb4405880a))) (q (q (w 0x2ab611185609557 0x772557c1b903bd 0xdcc3ae4ab183ee 0x7dc33b85e50ebb) (w 0xf1c2628ab383ea 0x195c25186890ad2 0x256a55ac67d0962 0x7dc04181dd08a2)) (q (w 0x13433d8ab5070e 0x1a242568685080a 0x19f425886570946 0x77401688ba809b) (w 0xf1c0268ab3089e 0x12b434284050ad2 0x12c432b84a30d12 0x124c261404d8cfa))))) (q (q (q (q (w 0x12a434384a30d12 0x12c432b85691566 0x120a228c4a30d12 0xd0c55984c10896) (w 0x134249840508a2 0x128c34484b10cae 0x12a434384ad0d0a 0x1361e385690cfa)) (q (w 0xa52202c3a5133d 0x47c3d8444b842a 0xd1c19d44518242 0xf92559c489090a) (w 0xb821f1c3e3060a 0x2ad615a83e584ee 0xb8255bc21f052d 0x239404e4ab9856a))) (q (q (w 0x85427a84de91cb 0x2af60b482e49577 0x2afe14c80b90529 0xb62560c50f148d) (w 0xdd42f242d9821a 0xcdc1fa4ac38d12 0x2b1e0d28478958b 0x2242564c42708f9)) (q (w 0xa742af4acb88da 0x11742224acd85aa 0x2116422845a959f 0x962568c1a508f9) (w 0xd0c1c34ad3948a 0x2b5e12f82d295ab 0x4a56cc24f0535 0x10a42244adb816a)))) (q (q (q (w 0x77c02e8aae95bb 0x2b860d585be95bf 0x91a571c18d04ad 0x7d40b94ae582fe) (w 0x2b9e0ad861482e7 0x1a5a0a9c153117d 0x2ba610282090536 0xb5a575c32d08b1)) (q (w 0xd442084aed8f66 0x2bc62b0855f15df 0x226a579c1e90f35 0x7a44b7489b833a) (w 0x2bde0c2844695eb 0xa1257cc0750399 0xb422d4afb834a 0x39c3cb4afd8056))) (q (q (w 0x340754aff81d2 0x22fc31a4b01800e 0x94c0748ada917f 0x3843d04b0384ae) (w 0x206423f4b0581ba 0x77c148825888ff 0x1940338834960f 0x19e23584be80cb)) (q (w 0x245c2e684f10331 0x122225fc4f109be 0x6621a3c485068e 0x246437448358b9a) (w 0xd9a585c6f71613 0x1f3c33b4b0d861e 0x100443547cf8ea6 0x2c3e2c4839090d7)))))) (q (q (q (q (q (w 0x2682588c9190d65 0x145c37c49a18a2e 0x245c26f4b138d02 0x14f44a24835906a) (w 0x1d463a88488922f 0x1aea4a2c57114a5 0x1a02529c5fb03e6 0x76a58ac69b058a)) (q (w 0x108a58bc1ab010a 0x15c4dd4b198ad6 0x76a4ddc1db03b2 0xcdc4a24b1b828a) (w 0x2c760908298928b 0xa6458fcabf1375 0x2c8e1c684d09643 0x1e92592c22d09bd))) (q (q (w 0xd3424d4b27810e 0x2cae26084c51653 0x4a596c3370d65 0x2cc60428b2f810e) (w 0x2c9a599c42911d5 0xf343584b27810a 0x2cde1108b24966b 0x1abc35988fb0d75)) (q (w 0x15d418784489673 0x9ec35e4b3b8aee 0x47c09087a4967b 0x8841148894967f) (w 0x9b444ac677058a 0x4244794b4184ee 0x1abc35983371682 0xb1c3484b4184ee)))) (q (q (q (w 0x6340c8865b167e 0xb1459f86909687 0x2d0c3e78677031e 0x2d161b984229687) (w 0x26e62bb83731371 0x10da3b7c76f0d21 0x2c9c22d8259043a 0xb1416386770cb6)) (q (w 0x2d143574b478d5a 0x18b42f484091693 0x2d2e0a5815f02ca 0xb45a6c19b0631) (w 0x9b43e7402d88b6 0x24425a8c277169f 0x15ac59a86b306e6 0x2d4404185e90d5e))) (q (q (w 0xc3c3584b5384ee 0x2d4c59e4b558d6a 0x10c422a4b3d84ee 0x2cf45a5814896a7) (w 0x19da59ec2770ad6 0x6b434882c504da 0x2d5e13b81df1697 0xb1411482950d21)) (q (w 0x2d440e8826d0cee 0x2d2a5acc2770442 0xc3c3574b4b84ee 0x76a5aec6b116b7) (w 0x1adc5ab8b4b16b2 0x5145a882771682 0x2cfc44a4b3d967a 0x38433b82c50d22))))) (q (q (q (q (w 0x2cf613b8b3d01c6 0x2d0611082290529 0x9dc33b82c50d22 0x9dc5a7826d1696) (w 0x2d3e185845a9697 0x1ac4357838d1311 0x139435d4b518ae2 0x2d662b887e296af)) (q (w 0x2d7e03889b90fa1 0x8a45b0c13b052d 0x4245a84b638442 0x1aec13686b7112a) (w 0xe5a5a5c2771696 0x2d962708b51874e 0x225408f8b678ac2 0x2d2c110822d0452))) (q (q (w 0x19dc16286910d66 0x9dc59e86bf04da 0x10241ff8636912b 0x1a641e6875c967b) (w 0x2d123aec2bf0ad6 0x20bc33a4b4b8802 0x9b444a82bf0582 0xafc5a0867496d3)) (q (w 0x1a1a5b5c8950582 0x10045b581ad158a 0x1d4c08485710cfa 0x19d408c86290d02) (w 0x22541608b69057e 0xdcc1bf86f08ea7 0xffc200864496d7 0x18ac4a2869a96db)))) (q (q (q (w 0x4845b7c6a10d2e 0x47c5b74b718212 0x25143e64b6f8212 0x177440485d90f4e) (w 0x2dbe0848b7116de 0x2dc63158a910d35 0x1d4a5acc40116b1 0x5443024b7384da)) (q (w 0x15c41934b758c4e 0x190c1eb860096ef 0x1c4c1eb861496f3 0x2df64a2866a96f7) (w 0xd9a3b7c7810edd 0x15ac4974b7f86ea 0x2e0e11082589703 0x19da5c2c76f0316))) (q (q (w 0x2e1e3b98691058a 0x10ba5c4c4010c55 0x12442604b8b87ae 0x2e3e14782e2971b) (w 0x21c04180850bd9 0x2e4e2b589209723 0x1a1a58cc3731631 0x190a5cac6b70582)) (q (w 0x2e5e31d8601119e 0x1c3c13c88cf0e25 0x2e6612d86150e16 0x1bc413c88cf0de9) (w 0x2e6e12d86110dda 0xdcc4a28b790849 0xb043cc4b798ad6 0x2e760df8087164e))))))) (q (q (q (q (q (q (w 0x189a5cfc9210c59 0x2df6332866116fa 0x2e8633282c90d01 0x2db431b84090e29) (w 0x190c4a2872e9747 0x21cc3794ba58dea 0x15d42b5852090e7 0x2ea65ba8420974f)) (q (w 0x2eae33f82c90cc5 0xd9a5d6c4f10abd 0x10a43424baf80ea 0x28c1a7806e9763) (w 0x544490434f8136 0xf3c41781190c52 0x2dcc2b586070d02 0xf3c5d44bb39756))) (q (q (w 0x2eac5b986050ad6 0x10045d982c90232 0xb2408c8ba10c4e 0x1f3a5d4c82f1766) (w 0x2ea43e782e10552 0x178c16485e49753 0x2ed615482e09767 0x7d430e8bb784ee)) (q (w 0x7dc42785e89773 0x2ea42b58bb90d72 0xce419a85b09773 0x15ac4a086ae866b) (w 0x2edc4a086108673 0xce62b58bb90672 0xce43008bb70c59 0x2aac47d8b568673)))) (q (q (q (w 0x1ac435a8895020a 0xb8c35986af0c16 0x63c0a48291051e 0x7742198025005e) (w 0x21c005800903b6 0x2ed219ccba90672 0x2e8c19c443384f2 0xf3430943398582)) (q (w 0xb925abcbb70c42 0x10cc5ab4bb984f2 0x1af4119853096af 0x38444a8101166a) (w 0xce41e38b570c16 0xd4424c43398582 0x15842af81ad16af 0x2ef61168b411777))) (q (q (w 0x180430889450c35 0x2efe1708b730c2a 0x1abc35b84011589 0x2efc2b8862d0d66) (w 0x2efe08481ad051e 0x2f0617082210529 0xac414a4bc3855a 0x225407e8225178b)) (q (w 0x77c0128bc30c16 0xce40438143177e 0xa5a44acba90582 0xab45dfc2e10442) (w 0x22540a480e10c16 0x2ea404382c10672 0x1ef63de82e08673 0x77c012822f01f9))))) (q (q (q (q (w 0x3840a48753051e 0xa5244acba9010e 0x940e880fd044a 0x25145ca81ad03be) (w 0x19f40a481090ea6 0x21c07086290d02 0x2a225e3c8951752 0xf1c555823311f6)) (q (w 0x63c08280fd0d0a 0x2c7c0ee8291004a 0x19fc3de8895178e 0x1d4c0a4867d0d02) (w 0x21c19c860701c2 0x2c0048ba90502 0x17945af86808673 0x11445b487bd0106))) (q (q (w 0x1ec244ac2811752 0x52406e81db0356 0x20e2544c4511752 0x6b4058c29b0162) (w 0x1e6444a80dd172a 0x2da43de8a890106 0xa045d481bf08a2 0x1e645518abe8f7b)) (q (w 0x11445d481bf03a6 0x37457087b08f33 0x181c3de87990292 0x1e6619c8ba908a2) (w 0x2ea43dec12115c1 0x22545da87a4912b 0x47c06e81489513 0x2a263a98a89163f)))) (q (q (q (w 0x1d4c5b4cbb51739 0x74c0584bc79752 0x17a40aa8b4a8163 0xb9431686b30d5e) (w 0x2f1c08f80dd0162 0x15ac3a98a890106 0x84c14940b19752 0x1852544c1d30552)) (q (w 0xa6c0d6861b1372 0x177c08f861100e2 0x2a2417282210106 0x2ea404288a7023e) (w 0x1e6416080b10c16 0xaa414b4a898672 0x2f1e08f8149016a 0xb040588895114d))) (q (q (w 0x2a245e383390f32 0x1e6416080b10c16 0xaac5df40b18672 0x182c3ccc1190673) (w 0x2a2605886070582 0x20e25e4c3731255 0x2a243a980dd0182 0x2ea404180870162)) (q (w 0x2a243a98ba916d2 0x4c41a9806c96d3 0xb043564bcb825a 0x3843d88013176a) (w 0x46458f8149112a 0x2c4544875316d2 0x1ad45ae83c28163 0x85456086ba8ea7)))))) (q (q (q (q (q (w 0x1acc1e782af052e 0x29ea44ac1190d62 0xa5c112813107f2 0x2c41e78119055e) (w 0x2254160815b0cfe 0x2ea45ce814901a6 0xa6244ac1190162 0x2252544c2e303a6)) (q (w 0x2aca19cc1190672 0xaa45df4895835a 0x1ad4160868496d3 0x2ed61e78a7a973b) (w 0x2ed433f4bbf8d62 0x18b25dacbbf0582 0x2ed25dfc6290582 0x2f363598bb58802))) (q (q (w 0x2f341608bb50d01 0x2da45dacbbf02a2 0x24825b4c3390162 0x2f3e2b58bcd879e) (w 0x19fc3408677029e 0x5445e64bd18162 0xb0435886b3179b 0x2c42b58bbf17a2)) (q (w 0xaa45e04bd18672 0x12260d684889783 0x18f45e9c1ad1781 0x2f5e5e986fe97ab) (w 0x2f5c5e68bd30e19 0x139c4d24bcd97aa 0x2ea42b58bcc97a7 0x2f365e883390162)))) (q (q (q (w 0x122c246855f0e29 0x1941b0808c97ab 0xf0c1e0847b014a 0xf445ea80f3006e) (w 0x1be4374814d06ea 0x1c242f9870f0e26 0xde31b86510d92 0x1bc2032c3d71749)) (q (w 0x2e6a046c63f128a 0x7d40768b97128a 0x3b45cc40a584b6 0x3cc052808c81e7) (w 0xd4022833108b2 0x1160fa81f301da 0x19433e89030dcd 0x3b42ba815916f2))) (q (q (w 0x243c2f8406588e6 0xda046c5e50bfa 0xde34086f901aa 0xdc2ba80650119) (w 0x6740e880450616 0x9e411681431782 0x15c415482e104b6 0xce405885770aea)) (q (w 0x545e68b690212 0x7d40f981e1010e 0x26ea00acba917a2 0x2f445b48015171e) (w 0x1b0a00acba90016 0x2f340848013128a 0x543d083390bb2 0xb8a00acb690242))))) (q (q (q (q (w 0xb0435940378552 0x2f1c00a40458d02 0x1a3a032c0b1176a 0x17a2046c6bf0582) (w 0x192052c5e50582 0x52405a8297055e 0x1aea032c015023e 0xcf404640f389c2)) (q (w 0x1f441b980450ad6 0x53604180a502b2 0xa641598a91177d 0xce6022856b035a) (w 0x53419c8b5f1729 0x294022837302b2 0x5408f80b10fa2 0x2c65d480650106))) (q (q (w 0x2ea4154811f1511 0x560588065002a 0x19655b80bb09c1 0x2c62af8b570ac1) (w 0x5361548bbd05c1 0xce657e818f03b9 0xd3419484b70709 0xa401781dc86c3)) (q (w 0x95c12984b795b6 0x10ec1a584108fa3 0xcb42364a898766 0x14bc5b4c53116bf) (w 0x2e3e183838696f3 0x2e5e0ee80590371 0x10925ccc2ad05bd 0x163416b4b9b8aca)))) (q (q (q (w 0x2ea64c78308974b 0x2a262af8a890ac5 0x76a5dac4650981 0x15244d74bbd80e2) (w 0x13fc158855e935f 0x2f1e2c685789783 0x157a47fc58d11fd 0xe342694bcd8922)) (q (w 0x25be2c6896e97a3 0x15825eac3830611 0x12942bc4bd78576 0x2f6e2388a0697b3) (w 0x158a5eecb2504a9 0x161439e4bdf87f2 0x56c4b74be18afe 0x2f8e5b9810092df))) (q (q (w 0x2f9634683d10c0d 0xb1430382c51539 0x2f9e1398532953b 0x18825f4c27314f1) (w 0x184a5f5c3cd079e 0x2fac3828bed87ae 0x2a741e38be917df 0x182c1e786b097e3)) (q (w 0x2fc615f8bf117e7 0x76a223c30f088d 0x12f6194846d097a 0x2fba5f9c2bf17e5) (w 0x10044d74bf584e6 0x1b9a5fcc64317ef 0x94a5fdc611079e 0xf3c30d4bfd844e)))))))) (q (q (q (q (q (q (q (w 0x30061e7861e97ff 0x4fc601c22704a9 0x2fd45f78975180b 0x2fcc5f88a9d078e) (w 0x16602c81d8953b 0x38c5f1822f05c1 0xf1c3b7865702ce 0x2cd435e4bf196e6)) (q (w 0x62c02083310a66 0x2fce07183c704ae 0x5945f982250205 0x2fce0718255078e) (w 0x9545f9822517c5 0x2dcc1e38b8701c6 0x301e112825497e7 0x59c1e380e317c6))) (q (q (w 0x14c43dc4be396e6 0xb841e38be30462 0x2fc45f98b7302ce 0xb1416382bf0502) (w 0x1640ee4a9d953a 0x14bc1d7847e80b3 0x205223fc5331656 0x84c14b481581ce)) (q (w 0x2a025f8c11f17c7 0x74414c4bf38242 0x22545b74c0985be 0x2fcc2e08c090232) (w 0x2dbe14082a917e2 0x30261e3853317dd 0x2fcc0a482db162d 0x2d8c5b74bf38242)))) (q (q (q (w 0x13942e586dc9817 0x1e5c404830f05e6 0x47c2e180130b82 0x6341248bf50f9a) (w 0x2dcc60580150292 0x2dbe2ba8bf316de 0x2fce5b98c070201 0x172c1e383cf0c1e)) (q (w 0xc3c17988c90dba 0x4c2e087971012 0x4843e6811f0b86 0x15d400a8149031a) (w 0x301e106825497eb 0x4435682c10f62 0x30361878adc9817 0x27b2607c2130025))) (q (q (w 0x8bc15780bf1746 0x15c435783370562 0x6b45ca8297008a 0x2fa608c8150536) (w 0xcdc2b8822f13da 0x3044160896b0cfa 0x6b45ca8297008a 0x4c60788150536)) (q (w 0x2fd409d8b6f1816 0x25ae5fa813b15c2 0x1b524f6c5711311 0x1b741c689ed112a) (w 0xbcc36184511192 0x4c2e087970582 0x4843e6811f167e 0x20bc4b544518212))))) (q (q (q (q (w 0x2b6a4b5cb6f08a2 0x2b6e14b82990356 0x2b8633f82c10d61 0x1ba5b7c1ad11d9) (w 0x1404184405580aa 0x2fd60648106972b 0x1dfa605c5030611 0x55c16a477f8956)) (q (w 0x2fd2608c2a1181f 0x1ec2609ca1504f6 0xf8260ac0dd01c2 0x10da60bc303060e) (w 0xbcc4ab443785ea 0x2ad60b68ab492af 0x16ea5f6c3cd17d9 0x38c60a45bb85e2))) (q (q (w 0x261e2c08986982b 0x20fa4f9c57b13e5 0x14ec496483f8afa 0x306628785ca925b) (w 0x2b1a4f0c58913c1 0x15fc4824ac78a8e 0x13ae21f84ea920b 0x2a2a57ac2c115e9)) (q (w 0x145c4284a8b82ae 0x306e2bd88cc90a3 0x26da2a7c57d0a9d 0x16042a94c1d8b12) (w 0x236e17e88da983f 0x11f24cbc585132d 0x15fc5344c218a8a 0x308e16181ca94d3)))) (q (q (q (w 0x26f248bc2bf122d 0x127c4a949bd8b0e 0x30962c2842492a7 0x1d924b7c2c112dd) (w 0x161c4d14c278586 0x211628588449853 0xcea4efc2bf13bd 0x30ae241848500c2)) (q (w 0x2b1a032c21f00c9 0x162c57a4ac78956 0x306e29b8c1a95eb 0x26fa616c4a911d5) (w 0xc0c46d49bf8afe 0x265e0ad899691b7 0x254a4dec5071379 0x14344bd49538a72))) (q (q (w 0x162e2c58c2692f7 0x210a4efc58d13bd 0x16242bc48438b1a 0xc3c1b98bae984f) (w 0x30be11682de975f 0x307a618c18b1415 0x2a745334c33854e 0x1a3c0aa89be94cf)) (q (w 0xb8415a82b70c52 0x195c0f985e516e6 0xa045c382c5058e 0x7d42f28689151a) (w 0x195c5c38a9d03e6 0x22b41628281058e 0x9a2546c281170e 0xc441b342698716)))))) (q (q (q (q (q (w 0xfd2039c57700e6 0x13ec18c4335866a 0x1f8a1c5c74f0862 0x1d3e20084fb821a) (w 0x20aa27dc57109f5 0x299c546482b800e 0x7cc0fa8ac2951b 0x22b40b48aa49587)) (q (w 0xb1c32b8b871586 0x2a3654682c50502 0x113e019844f032d 0xb161628a8d0cf9) (w 0x19c2546c3730cc1 0x15ac12d82730a46 0x15ac4914aa58aea 0x8601081869587))) (q (q (w 0x61e13582b705bd 0x30d637b83730bfd 0x30de2f083730c65 0x61c54e8c351586) (w 0x52c162816902c6 0x76261dc8ad1873 0x9ac16f4b97972e 0x30fe181849a987b)) (q (w 0x310600780110f49 0x28419881650f11 0x76c0dc8053013e 0x1abc1b985e90106) (w 0xdac15f84c5172e 0x310e1408c3b0ede 0x28c04f816100dd 0x6340d7846f0662)))) (q (q (q (w 0x17a404181dd03b6 0x130c357849306e6 0x1dbc1b582c5057e 0x27e62182811876) (w 0x1e92622c0e71195 0x7740ed818b035e 0x9bc6224c47964e 0x310c6238a35013e)) (q (w 0xafc1408c3b0ede 0x3064359409f858a 0x445c18b02946b 0xb1461dc0e7001a) (w 0x311e2b5841c9887 0x21745c68527101d 0xfe41ff86bf0922 0x27c54e86b3188e))) (q (q (w 0xa043b782c5031a 0xd0c19d4c49857e 0x310c6248c449897 0x23ec3594c43858a) (w 0x31360dc81da9893 0x310c00682810ede 0x15dc58686b4989f 0x313c3578071013e)) (q (w 0x10dc0cd4c51857e 0x2d1c12c8319043a 0xafc6278c51031a 0x39c00482810ede) (w 0xafc3588c43058a 0x15ac4b08148968f 0xc3c4868c43953a 0x1ad404f8a9d0aea))))) (q (q (q (q (w 0x1e9402e86b1031a 0xb140ed81dd0316 0xa043b78b47164e 0x2d1e15f86af057e) (w 0xb92627c5750785 0x7745a3824d027e 0x88c12a4c51858a 0x314413582df18a7)) (q (w 0xcd2628cb47058a 0xcd62b8810d0802 0x109262ac09f14cd 0x15ac1728b7316ea) (w 0xb1c5a3809f153a 0x9ac172409f98aa 0xb14628809f02c6 0x2a74212409f968e))) (q (q (w 0x4f46294b758ad6 0xb1413588ad05be 0x1ca204fcb47013e 0x95a5a3c6f7061e) (w 0x30fc237413d827a 0x1ad458686b088df 0xdc454e886a961b 0x30fe15d862c90d7)) (q (w 0x1abc04f86b910d6 0x2442435c2bf0d66 0x2a7435983710ad6 0x21ac35f86af057e) (w 0x21ae04f82bf0d72 0x772488c18d16f1 0x206a09ec911027a 0x9cc172813d056e)))) (q (q (q (w 0x27c163823110d6 0x13d4488413d858a 0x21ae4d38b2703ba 0x962628c0bb09c9) (w 0x2c9c62ac0e7043a 0x27c137886a98af 0x4f450282810ede 0x2c3209ec2bf058a)) (q (w 0x1c42bb8259031a 0xdd41628b2701ce 0x1dbc35780830bd2 0x1ae410782bf0502) (w 0xa043b78b27013e 0x1ac2435c2bf058a 0x63435a8b5d146a 0x1dbc35d886b03ba))) (q (q (w 0xb1415f8a9d0502 0x4fc629413d827a 0x9cc1728a05058a 0x13ea09ec13d058a) (w 0x19bc33186650802 0x95a27dc2c70c4e 0x23f4358486b9222 0x1743d24a3581a6)) (q (w 0x2c9c0ee81db0316 0x1e3435a4b0d8172 0x96412a8b4304b6 0x1af454e85750ad6) (w 0x4f404f86b9161a 0xafc16282810ede 0x2c360a8862c8f1b 0x1e945a1c05d1375))))))) (q (q (q (q (q (q (w 0x1e3407480e71882 0xafc140876f058a 0x1ad45ad8c4e8f1b 0x1ac459381dd031a) (w 0xb1454e80d301ce 0x2d6e15f82810ede 0x15ac0a4814b0721 0x1abc04f86b9153a)) (q (w 0xe4615f878d16b6 0x63435a845f088d 0xafc2bb857502fe 0x1e36140876f058a) (w 0x2dcc30581591701 0x2a74358878d0fa2 0x21409e86bd058a 0x20c2f48b270022))) (q (q (w 0xa043b786af0722 0x27e04f82bf0d72 0x4f622a819b08e1 0x23f21c8c21104a5) (w 0x2a74538478d8aea 0x29c6172809e8fa3 0x2140ed805d0291 0xb141358a7096b7)) (q (w 0x30e404f4a71813e 0x1004623409f94e2 0x299c5384c39953a 0x15d43c5409f813e) (w 0x22f40cc478b8aee 0x100419a89ae917b 0x237654e88dc866b 0x120c030c0610365)))) (q (q (q (w 0x27f2538c485135f 0x244a030c7df00c2 0x9ac170491382c6 0x5a462dc2b718b3) (w 0x178c62fc81b18bb 0x7fa630c4b306fe 0xb1462f809f0966 0x12cc16382bf0cb6)) (q (w 0x2df418d838a98c7 0x189c086833509f6 0x199422e86670c8e 0x19841b9866300e6) (w 0x318c33681f90bc6 0xb1c04f82bf0cb6 0xc6e0b18ab880e7 0x196c162826b00e6))) (q (q (w 0x2a92039c2c7057e 0xafc32d82c5153a 0x317c4ea4335858e 0x15ac3368c61084a) (w 0xafc32d82c5153a 0x299c5264647858e 0x199e16382bf0cb6 0x137c086843116f9)) (q (w 0xb1427d86650422 0x29a427382c70c4e 0xb1c3138571054a 0x299e232852e93ab) (w 0x27543f28a8d0ccd 0x191c25981f90bc6 0x189c15f865b013e 0x1ce0398335058e))))) (q (q (q (q (w 0x1cc19ac26b0635 0xb1c15f865b058a 0x191e111893e80e7 0xb14135807305c2) (w 0x1ce16382bf0cb6 0x4fc12a821109f5 0xb14135831b00e6 0x1ce16382bf0cb6)) (q (w 0xb1e581818b0025 0xb1414080e91709 0x199e15f86ae89f7 0xdc433381f30bdd) (w 0x1f96039809f06fe 0x15c44eac38d07ed 0x2a96601852e951b 0x84427a891104a5))) (q (q (w 0x2dd63f28b7496fb 0x2e1624283470939 0x2a742ba856b0a39 0x62c07482508a3b) (w 0x318613586b498bf 0x116a631c26f0589 0x1f944954b4d969a 0x9ac63186bc98cb)) (q (w 0x3102631c2c5057e 0x6bc12b8b0301d2 0x2df421a4c6783a2 0x319c18784b30ea2) (w 0x11043588c650d6e 0xafc162809f00e6 0x1d4615f86b30cce 0x15c419b8ac91699)))) (q (q (q (w 0x1cc162818d0aee 0x1abc0ce82bf0d6e 0x3a4042842d0fee 0x6344018ae31606) (w 0xafc35987510d6a 0xafc35e8073058a 0x10542fa475198c6 0x2c3cb4c65953a)) (q (w 0x14bc1d783e098cf 0xb82634c0e317ce 0x11b4105896192c2 0x1f9454e856b18d2) (w 0x12cc3a88c63013e 0x2dd2634c2c500e6 0xcb45324b758296 0x31a45ba8be905c2))) (q (q (w 0x2fa63a88c63058a 0x2fa42fe842f0c41 0x7cc1628a9d01c6 0x2fa6039809f0ea2) (w 0x58c5fc838d0e09 0x1d4410887390e26 0x318c1628be904aa 0x9543a8822305c2)) (q (w 0x1d4663182c517d2 0x9543a882271221 0xb146318be904ae 0xb823a8c4b300e6) (w 0x9ac12a822316ea 0x2d743c54b75858a 0x2b8c12b86b502fe 0x2dd403982c5057e)))))) (q (q (q (q (q (w 0x63435a478b8ea2 0x1f44110845f04b2 0xafc5ba878b04b6 0x1e2e3a88073058a) (w 0x117c35a8a410fe9 0x15d412d87d108ba 0x1cc3a880d3153a 0xafc162878b0d62)) (q (w 0x84421b813c96bb 0x14645ae82530966 0x3a43d2842d0ea2 0x1cc162878b01ce) (w 0x2a742ba8753057e 0xafc3c586b101a6 0x109c27186ba8ea7 0xf0422283890992))) (q (q (w 0x1ad446e845f09ce 0x1d4c0bf818d049e 0x2a742bb85750d62 0x34c3a88073057e) (w 0x1bca3a9c2c50f16 0x111421384c909c6 0x93c0bf8577061e 0xf0c1e08389058a)) (q (w 0x2a743c580d30aea 0x13263a8851d09ce 0x138e2fa842f0c31 0x1d4c0f980e30992) (w 0xb14039809f031a 0x138a264ca9d0f16 0x1d4454e84c908be 0x6343a981f301c6)))) (q (q (q (w 0xb143c58073013e 0x17c421786128993 0x1e2c0718a9d0992 0x1cc3a981f3058a) (w 0x13a4383442f813e 0x88c4b044c98e06 0x15ac3f28753153a 0x1d443e8825b04a6)) (q (w 0x3192271c42f058a 0x88c0f982e10296 0x27c63082530ea6 0xb14039842f057e) (w 0x138e3a884e308be 0x10b41358391086d 0x10bc271813d0b82 0x1e2c07380e90ea6))) (q (q (w 0xb1425987510a32 0x10dc5a6439180e6 0x9ac1298211085f 0x138e0c68007085a) (w 0x200c271826b1605 0x13ec2c844e3831a 0xb14581822104b2 0x2a742ba8a4089f7)) (q (w 0x1fd228ec2bf0d62 0x15d42b5851d10ea 0x9bc35e825b153a 0x634110825901a6) (w 0xb1403982bf09c6 0x2d3421b821104a6 0x138c27d8007085a 0x1cc162818d1006))))) (q (q (q (q (w 0xc3c54e8c4e89c7 0xafc27186b50d62 0x34c1b98c428a3b 0x27c0fb85e90a3a) (w 0xe4435c80730d5e 0x15d42e5451d857e 0x8b42704591953a 0xc3c2c886bb134e)) (q (w 0x83c05d86b10d66 0x138c35a82c50026 0x199c28e82bf1882 0x13841c48b76841f) (w 0x95411682c50422 0xafc31682c50422 0x1ac418785908b97 0x45c35985cb0d76))) (q (q (w 0xafc27186b5041e 0x28d4333851d0212 0x1ad454e85750cce 0x30ea107c2bf09c6) (w 0xb141078b2703aa 0x83e15f809f00e6 0x1c005818b09f5 0x83e03982c5041e)) (q (w 0x1c3c31f83731871 0x17e4162826b0636 0x83c0fa86f103e6 0x1ce1c8809f00e6) (w 0x31405f83a50205 0x3161eb8ba6813f 0x1c52107c8ab0ac1 0xcc402142bf91f6)))) (q (q (q (w 0x15d42b588ee858b 0x138e05982968723 0x26aa27dc3cd14f5 0x1204260451d8922) (w 0x172e10d8b248b23 0x134a333ca3904a9 0x74416f47518852 0xeac1d482348ea7)) (q (w 0x1e2e06a8ac08753 0x2c823e8c8ed0a61 0xbfc4b647e5835a 0x20fa17fc2f505e2) (w 0xffc41f47f58806 0x23be20489e091bb 0x20fa4b0c56b139d 0x2040ef496d854e))) (q (q (w 0x273e10d82949357 0x95a51ac29d107d 0xbc12a4a398062 0x301a520c21b132a) (w 0x2fbc2104a9d805e 0x16e64fd85b896bb 0x2dd62ba856b10e9 0x2dde27e83ad0a61)) (q (w 0x2caa5d3c1511585 0x634129446f88de 0xfcc5e9855297d3 0x12e187804a97a7) (w 0xa5a61cc3cd0841 0x543044c3b8562 0x13a46194c4180e6 0x39c07488a69867)))))))))) (w 0x313e25186109887 0x630c22904a9 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696149510),(10,102816552321087),(13,807170154837630486127003123784),(14,11677450286),(15,807172572689278726433099333704),(16,10847005300604660940839),(22,127008760971407),(27,106115422879904),(34,105565330817087),(36,139104530219186),(37,1315899153751596966377522700900042364508717090),(38,119309226336310),(42,112163810410637),(44,96768768655499),(45,129207784038539),(47,129207784136843),(48,8966180598543021457582),(50,1099011912359174291),(51,1121528814205796553),(57,516155),(70,1135012671428460607),(79,527418073891008798754985894024),(82,864791193677455376),(88,1139544862251368636),(98,544999330814558233),(121,9002956969457071571008),(122,4243165518152532975645),(158,1117024664487215270),(166,9335133471323024908448),(169,4722659249284238778385),(185,72844311567401956903420048),(186,10847144912192706764806),(188,34458075451054093767082002),(189,194621209395299),(190,1819509227992186914),(195,139101174423728),(196,1139547061341741273),(204,134156727894228),(205,127008761258150),(208,264949393987743655112111964166),(211,8596759265629327753272),(212,10994736874783114616842),(248,864786795631353905),(261,8523265060698026549423),(263,626464157735033522699033575480),(308,16617195862012035674642712044056494086),(351,76166901946222505878020175),(354,128103306305670),(355,7158165463547801387146),(364,4612167953619255418909),(381,14794739153262386675778),(383,138554573152451),(393,194621209362531),(394,34458297019174949419810850),(395,15436677319),(396,13423403142),(397,12953518237),(401,62128581705807),(403,549489187821428762),(410,12953510045),(412,1040455770549117063),(413,13691871370),(414,576529477887721504),(419,129207784546474),(423,53198639723788536736989320),(432,15906709713),(453,1094503917638443208),(456,544992733744791577),(458,16242082003),(459,14228807826),(460,16242073746),(468,959382731724619954),(484,66526628208720),(497,16644776088),(498,106115489857689),(514,14564352151),(515,792729752825897095),(521,16913244316),(522,62128312811537),(533,194620672491619),(534,129204361674891),(535,1089999768187617414),(537,136902151200928),(538,16242229475),(539,16242262243),(541,1139532215182966941),(542,13429788193594314162220),(547,35667370430758768689668134),(549,133603280773290),(551,128106460790951),(552,7084391993652456505407),(560,1139516821147566234),(561,106115422896285),(567,76171477306280015973630128),(570,21270183535852147602737922894746837074),(575,623997044324500793411344203952),(580,1058470170803527855),(583,562985691509096496),(603,7158142941701373878410),(606,8597218681173656813710),(607,139104933011682),(612,1135040155125456982),(613,292189214594698442590441103382),(618,102816351076506),(625,846779546229465235),(629,36272091640008665385730114),(630,1675407239156768852),(631,1116981224045748279),(637,544986138285695008),(654,9335137998014611202235),(661,75264229494205337832972438),(679,4612235521361185701980),(680,9039481125597648617532),(684,4722929494947621216273),(709,508942495779250208),(711,14351864145614343323654),(712,8892389116999019921579),(713,1747451633954258978),(714,14942159955973048975366),(715,8966180598543021744322),(716,1842027226129039394),(717,3318039),(719,1769969632091111458),(720,12064621030353373036610),(721,3187043),(722,1139547611231617208),(723,3186983),(725,3186987),(726,563014831990071358),(727,15705358563),(728,2028466291749516060052333485178886),(729,3187015),(730,3318105),(731,508963388580814922),(732,2292159898610742275262897157709858),(733,121510599155912),(734,121509726724252),(735,12550750362),(736,124804368777350),(737,1035908187906162790),(738,1089951383434608754),(741,1094498966815842487),(742,133605831155925),(744,1080944184179867760),(746,1427417854162581457445396562946634865632149570),(748,702641815480746012),(749,1116972981198831736),(750,1053922586415644778),(758,657604719695413264),(803,1035931830493569198),(819,463045192032726535539801505838),(833,563010982424281168),(927,139104597278905),(928,62127709175878),(929,15435964527),(930,121510599205058),(931,35667370430758769427931215),(932,131956831797359),(933,38688024583651682209234961),(934,35667370426252419142180911),(935,4501523517975896219677),(936,36876591447820373215297586),(937,7121289990348647784615),(938,4722897968104921874491),(939,4722915986902954598462),(940,544971292731129894),(941,4722911482203211235383),(942,6862733774409936920593),(943,1058448728514674830),(944,33249260347934903160397866),(945,414381198463688733),(946,38689795484596856347287584),(947,131951865233501),(948,6309335946452093329458),(949,576509136183959569),(950,4353697344013394558998),(951,105565599940671),(952,15704998011),(953,102266795728959),(954,15436030071),(955,16644882551),(956,1058449279075721355),(957,136351656632407),(958,16644489335),(959,3947882487389555646478),(960,102266258858047),(961,576527278596030496),(962,10805518416),(963,8965991420966902775942),(964,109962371203209),(965,4243161012903638130713),(966,3800425643785434161174),(967,1139543212648366288),(968,1139547611231568050),(969,1139543212648317130),(970,851266649557827642),(971,80273610948694),(972,106115422748829),(973,4722659249834732945440),(974,138550948356154),(975,12885958746),(976,80273610948698),(977,1134987379708313724),(978,864771402066083904),(979,837749804301860922),(980,837755852756664378),(981,6604632503404632440891),(982,138555109113975),(983,105565331054656),(984,819735405792378934),(985,1116998272918667321),(986,1135007169977966679),(987,1040432131183337622),(988,136351656386614),(989,1121496924475826326),(990,12550791307),(991,106115556360250),(992,4722929496602459209788),(993,14315123807345938333762),(994,136351925067834),(995,1139516821147631770),(996,103366643826827),(997,78624410157102),(998,102814740168794),(999,105565331505215),(1000,1121515067021918378),(1001,1062978718233223343),(1002,1117025761380720704),(1003,1116998272918937664),(1004,133053792837696),(1005,1085473625686343855),(1006,1139547611231699122),(1007,1094504467595583658),(1008,9298280537558256320614),(1009,4501523518525920698394),(1010,8670843516337842946223),(1011,1139547611231748312),(1012,1121524407836917846),(1013,1139543210634641553),(1014,16644571265),(1015,136351656714294),(1016,1121529914053157080),(1017,4612167954171159003215),(1018,4612194984015260254237),(1019,1040432130981970062),(1020,1134992872366907451),(1021,4612217506412718727230),(1022,8929061886975671803965),(1023,1089976668779077696),(1024,105564794118208),(1025,15503745190),(1026,783706608773414958),(1027,15435948118),(1028,80273610948686),(1029,136354877939814),(1030,842269899086741643),(1031,1117025214578606256),(1032,16241320039),(1033,16644964481),(1034,102816686727315),(1035,842274297670213779),(1036,132505715417264),(1037,1135039060446134318),(1038,138554573168849),(1039,38690238458686994794610744),(1040,4611978786491785805853),(1041,50583440990240),(1042,36876480528639309231087642),(1043,6494024117452704669832),(1044,4722659250934311747613),(1045,102265051635847),(1046,4722911483303528161305),(1047,12550873242),(1048,35667554709024130031992854),(1049,16616688732438838669006218255830958086),(1050,136905574211810),(1051,119306676412550),(1052,55616491349509745386061958),(1053,38690238206454624839532573),(1054,106664910053514),(1055,563012083009683516),(1056,5030513005691547397458282919985184),(1057,616566985867561287265359986720),(1058,571996609764109536384279568406),(1059,6530723898583773806624),(1060,1116976274834137143),(1061,36876480744837932821069866),(1062,9150422825756194070571),(1063,576511335744118801),(1064,4722911482202070376473),(1065,1085497266260017296),(1066,33249260347934903160397838),(1067,38690090632502035633012768),(1068,1139543212648317098),(1069,35667554709024130099240998),(1070,1139544862318485724),(1071,5276264235128024588330),(1072,1116999922856960055),(1073,36876591447815424003498039),(1074,139100838338653),(1075,16980476124),(1076,788221204657979531),(1077,75264635363083714307678358),(1078,1085497268072218825),(1079,6973445756352802979872),(1080,139104597409977),(1081,1135040155125456974),(1082,8596759265629327523896),(1083,1139544860908855483),(1084,1139547609688088764),(1085,1080959577744744497),(1086,1080943079768596527),(1087,9150449786876590481433),(1088,5571448169104866164774),(1089,7084252354570109820987),(1090,995414828352340162),(1091,9150670557827942711496),(1092,8744306190573187448874),(1093,977397681063780546),(1094,37783433413511580656353362),(1095,995411529817456834),(1096,16712007896),(1097,453136230334535883080054685722),(1098,1058470169796796554),(1099,33248374904215516744073233),(1100,70424282919606135317520431),(1101,102814672379947),(1102,36876591452328369479704631),(1103,9187577558973267247304),(1104,8633923006042299809963),(1105,1040432681274515591),(1106,8486326530506415587462),(1107,684627416971264024),(1108,106115221422129),(1109,9039481123398356762680),(1110,12953452704),(1111,1094477526070509718),(1112,1094477526070542490),(1113,9039481125597648486460),(1114,16644776141),(1115,85767678812187),(1116,16913006721),(1117,14564253830),(1118,134156727894237),(1119,47152829718798713500336160),(1120,576511335677034521),(1121,553993337540182041),(1122,563017029738184778),(1123,131949650640955),(1124,1094498968359362743),(1125,101167351906451),(1126,4722915988552356315198),(1127,544997684231471129),(1128,127007620407462),(1129,1139547611298758872),(1130,4464404833902378024992),(1131,138554371817693),(1132,4501537040870949789758),(1133,9335142504913780211913),(1134,563012083009675324),(1135,100063276326966),(1136,62127709175822),(1137,563012083009732682),(1138,62871485144761566481203340),(1139,1121528813870252208),(1140,869297544769020057),(1141,36876296263881448235851818),(1142,16443203754),(1143,563012081130143773),(1144,531472589483597849),(1145,68725584248858),(1146,4722915986900672561199),(1147,16309305554),(1148,136905506963639),(1149,4243215057748501389391),(1150,4353895520541424082966),(1151,292768064666533913),(1152,1094478076094898330),(1153,4353827965996116664345),(1154,562985691509096473),(1155,114907555790880),(1156,693638465322098830),(1157,693638465322098827),(1158,680108420825276486),(1159,4464643538427195088921),(1160,75264635363083714307678375),(1161,139101174431901),(1162,495439394686246926),(1163,562985691509047338),(1164,68725584363552),(1165,4722929497701635285054),(1166,121504625524816),(1167,36574359983911165934452806),(1168,576510785988329501),(1169,576529477686001693),(1170,136905506832567),(1171,73450914385104509913620614),(1172,1121528814205984976),(1173,3948067152569081397327),(1174,4612095880082298912797),(1175,576509136116908049),(1176,576511335744413721),(1177,9039481125597178724412),(1178,1121530462130856089),(1179,6825871834553210798184),(1180,576511335744413725),(1181,515044718053493116103726055562),(1182,1139547611231781084),(1183,1035929081647349934),(1184,576522880885129295),(1185,133606435250386),(1186,3948013102774872154138),(1187,136905506832571),(1188,136903694917816),(1189,9187564044322335940742),(1190,50583440990233),(1191,74962367014719950362837190),(1192,7545363418564829420328417107804242),(1193,563014832191529022),(1194,136905573990593),(1195,116009685147786),(1196,950360688727310483),(1197,1044962122311205058),(1198,8670987639222433071242),(1199,1085497266327126161),(1200,508957339655839761),(1201,9150666051479267770566),(1202,1121530463808970968),(1203,47833453879321),(1204,8523413684433464967302),(1205,56523739179593322934091839),(1206,4612194984015327404061),(1207,35737819283481),(1208,101167352135815),(1209,76473745668182069678317762),(1210,1121530462130938039),(1211,4722915982503162921015),(1212,506398982832490800655398712689931854708818),(1213,576523981403512894),(1214,4722897968105995853886),(1215,4501487489728901693519),(1216,1085489020191482032),(1217,128654538793115),(1218,8633918497494601515146),(1219,562985691509030944),(1220,4501487489178541875226),(1221,4353827965996921970713),(1222,4722929497701635416126),(1223,133605831123122),(1224,4722897966455654572094),(1225,4722915986902551748670),(1226,1094477526137757862),(1227,544971293200973849),(1228,103366643826845),(1229,9187573055923462799573),(1230,124806851911818),(1231,14228807831),(1232,47834259185689),(1233,596758433233332586776451547168),(1234,134156727500883),(1235,133603012305043),(1236,75264635322574957228515506),(1237,788223404419457159),(1238,596749969572003696644192960572),(1239,8707921672960638042283),(1240,4722897970854976249918),(1241,824254399454986286),(1242,66498779238544706291056793),(1243,4722915986902954401854),(1244,3948013102774872055822),(1245,7158129430352400441490),(1246,4464621029226359300121),(1247,68724845707293),(1248,5719040136093387677746),(1249,4722897970854976380990),(1250,6825871803763126665248),(1251,4722897970854976012347),(1252,481935193277063238),(1253,8855306451275415290000),(1254,75264192600716640590872729),(1255,1094478076094898346),(1256,36876591452328370553708631),(1257,9187564043226314244290),(1258,4501523517975896342554),(1259,517964540790063178),(1260,1062978719844114637),(1261,1085473625417711761),(1262,50583440990237),(1263,616566985867709920896671506464),(1264,62128581632032),(1265,136905506881719),(1266,132506990485680),(1267,16980475997),(1268,1085463728873414798),(1269,9335115460773275992221),(1270,3948013104425213616154),(1271,136355079987412),(1272,134702792401050),(1273,563016481593065532),(1274,1085473625686147217),(1275,139104396075228),(1276,100617260572822),(1277,15089945614032249954338),(1278,1094504467595583690),(1279,35667370358692378021806087),(1280,6530723898583639613472),(1281,869298094524833937),(1282,1121502422705299632),(1283,1044962122311057582),(1284,1139544862318362829),(1285,12282282134),(1286,15503646855),(1287,119305602203680),(1288,136905574121529),(1289,1044962122311344322),(1290,1121515617918664857),(1291,1121502421899804825),(1292,136905372664009),(1293,139104932921527),(1294,139104597278907),(1295,139104932823227),(1296,136905372786904),(1297,1121502422705299616),(1298,842273746773524627),(1299,119311173222552),(1300,103366643867802),(1301,102816619405466),(1302,1139543212648169577),(1303,106115489988765),(1304,101167352135833),(1305,1094477525197996179),(1306,851249056633938012),(1307,119303186161696),(1308,896317493198766215),(1309,14564253847),(1310,87970997714971),(1311,87970459901975),(1312,1094477526137757831),(1313,75264524642109967362801817),(1314,6604483882421463040082),(1315,4353949565386287144982),(1316,9150620958851165175870),(1317,9335174027911947329752),(1318,139101174431904),(1319,139104932790456),(1320,139104932823228),(1321,8929021365024385925136),(1322,4501523518525920698442),(1323,139104932954300),(1324,139104530170044),(1325,136902151209136),(1326,139104530301116),(1327,72846340916443688849703106),(1328,5571448169104933314610),(1329,76473745654662473696542925),(1330,136904768463032),(1331,1121530463808970936),(1332,563017031415726109),(1333,106115490054301),(1334,1053942376617959478),(1335,8375353294700285845542),(1336,1062978719843827886),(1337,136355549880537),(1338,576522880884670481),(1339,128655075172406),(1340,1121515067424571552),(1341,50583440973856),(1342,95663484682265),(1343,562999987106488352),(1344,846779546028163211),(1345,819741454247182390),(1346,6309281903255759478798),(1347,576508586428203033),(1348,9335115465721481019580),(1349,68725382848541),(1350,4243161012353009967130),(1351,9150404751430072582169),(1352,576510785451458589),(1353,1058448728716075162),(1354,563016479981961241),(1355,873790147065430154),(1356,1094503917571096746),(1357,1058448728715903115),(1358,842274297670328455),(1359,50033685176349),(1360,4722884457306845069371),(1361,103916399575194),(1362,1121523862913605782),(1363,1058449279075868826),(1364,72846377854976078946623630),(1365,14564352146),(1366,139104597278899),(1367,8633913992245169733770),(1368,1085463728604979342),(1369,129207784259722),(1370,12953297049),(1371,1094478076094660755),(1372,106115221422237),(1373,136905506963643),(1374,106115221553297),(1375,103366643761299),(1376,517963990832963606),(1377,562998336161054749),(1378,4501487489728901668890),(1379,486447590205251631),(1380,8375371309098996416554),(1381,1121528264047395016),(1382,626471413060838610760114765856),(1383,8596714223584733315110),(1384,36876296263881447094837295),(1385,453136230334535913870138818642),(1386,114912589840528),(1387,38688024583653881769361433),(1388,6899906535768877908119),(1389,58639839069350577686372486),(1390,35667554925223303646330918),(1391,8633913992245169840270),(1392,105565330784319),(1393,1040432681274695830),(1394,6161743979463571816470),(1395,83568924041249),(1396,6272586602631016144947),(1397,1040450824424702118),(1398,5030513005691547397458282919886880),(1399,130306960687260),(1400,1139544860371943580),(1401,38689795484595757036986400),(1402,4169256924873861890073),(1403,35667370430758767548620847),(1404,33248374904215516744040465),(1405,36876185380734129878220847),(1406,127008760782983),(1407,100615448510550),(1408,100065759912075),(1409,873799495061913738),(1410,84122774093914),(1411,56524034363536096271450254),(1412,68725382955040),(1413,138544371318816),(1414,864776894657339417),(1415,62128313196576),(1416,864759853837975584),(1417,12214788186),(1418,102266795933759),(1419,102816149790859),(1420,414374600655503377),(1421,96768768688283),(1422,103366643761291),(1423,842261101517365390),(1424,7158183480145401471146),(1425,36876591452328370083913778),(1426,133605830893746),(1427,864787345521631296),(1428,138554371817681),(1429,1135039612953886896),(1430,864749957629435968),(1431,873794544776372362),(1432,106664373141647),(1433,302092130261712345671345496106),(1434,105561237168192),(1435,16309305529),(1436,8929088879434633240640),(1437,3800470679781707866150),(1438,10470006877),(1439,864793943195304000),(1440,12550873258),(1441,7158129430351393734795),(1442,576511335140163601),(1443,1135033558256771143),(1444,7084126235638601351185),(1445,4722776353868592947217),(1446,127008760971398),(1447,127008760971335),(1448,14832787602),(1449,1094503917638443174),(1450,1035933472713662528),(1451,131957302051037),(1452,4243161012352271491098),(1453,792729752423284875),(1454,1116976279062282272),(1455,131957033582809),(1456,103366643826849),(1457,12550873249),(1458,1099011914573693074),(1459,9335151513209392218258),(1460,9187577558973468688568),(1461,16106790929),(1462,138548934844507),(1463,134705946517679),(1464,6862891427335936360480),(1465,12416393279),(1466,1049405239536902200),(1467,1139547609755197624),(1468,1121530463741853880),(1469,136349643128921),(1470,9187573055370552598703),(1471,4169459600052776476686),(1472,396360202146021393),(1473,101717107851414),(1474,1135039063265132714),(1475,105565600006207),(1476,837755298839748666),(1477,66528036986897),(1478,1139543212648366256),(1479,117112015749264),(1480,96217066496016),(1481,409875948830457885),(1482,1121531011081502914),(1483,1053944579198673062),(1484,1139516821147680944),(1485,67625871343648),(1486,1035933479626129471),(1487,58034195302163983754592288),(1488,100067235807295),(1489,16912711773),(1490,292768064398032928),(1491,562998336161030169),(1492,8966135545502237212850),(1493,100067235774527),(1494,1139547611231781052),(1495,4058747614811778310161),(1496,8486321992267675230262),(1497,819750799357239312),(1498,1121528814205984944),(1499,106115422748825),(1500,136902151110816),(1501,76473561182700542774075563),(1502,96768768688143),(1503,864791194482761756),(1504,139104932954299),(1505,1139516821147566240),(1506,139100771729578),(1507,549504033107746878),(1508,3948067152569081389073),(1509,56825417187140972093505674),(1510,1139544862318485692),(1511,3357699269219483623449),(1512,36876591447815424607707186),(1513,4929066279031579971573345310703642),(1514,8892285521561663324305),(1515,139104597278877),(1516,4722915986902954262575),(1517,74962256293718161576345774),(1518,1094498966547349654),(1519,139104060145757),(1520,16913465473),(1521,103366643630227),(1522,9150404799260976144438),(1523,1121523865061171383),(1524,1040432681274720431),(1525,136349643120727),(1526,10201538649),(1527,16644243545),(1528,12617998483),(1529,7969817686545534206015),(1530,7969822190145430036616),(1531,50033282474013),(1532,9150287688078612643899),(1533,10201276494),(1534,134702523932838),(1535,1053925882802675799),(1536,1089954680358510679),(1537,134702523932822),(1538,134702523932833),(1539,102816686727318),(1540,127555698098265),(1541,1139545409590984898),(1542,292188609947429303471884066854),(1543,4722659250934311682077),(1544,4722659250934244573213),(1545,75263159416379038799962248),(1546,84122774093878),(1547,14564303000),(1548,517963990832963654),(1549,563016481593212990),(1550,549504033309188158),(1551,4612235521359776063548),(1552,4058765635258407272490),(1553,4058576456583313965070),(1554,66526359715872),(1555,549504033309442110),(1556,596758433233301061579059953696),(1557,129758144512204),(1558,4501487493027436552234),(1559,134703127953584),(1560,100617059221639),(1561,37783433413509929845137437),(1562,138548129792081),(1563,85771571306524),(1564,576527278931632160),(1565,139100771729562),(1566,106115490046128),(1567,1139516271525101596),(1568,819743103312715800),(1569,824242304827080728),(1570,12349530259),(1571,50583441113151),(1572,58032682556558299552669760),(1573,14027415690),(1574,8633913992795529527434),(1575,83570467921944),(1576,1094498966211616915),(1577,103916198355094),(1578,133602945056915),(1579,73449327915567977048694848),(1580,106115490046112),(1581,139101174423712),(1582,139101174423697),(1583,828762948696924295),(1584,103916131205270),(1587,107212182732886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076594,get4 s2076594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ba631c0730511 0x1962632c55f0972 0xb7a634c01d00e6 0x11945034c6598ca) (w 0x319627f8c6498d7 0x319257dc07315f5 0x23ec34f4c65856e 0x31be278852e98db)) (q (w 0x151c0d284ab08f5 0x31ce2a3828898e3 0x31d603982c90ce9 0xa52412c5431049) (w 0x9e46324c77855a 0x31e6156855e98cb 0x31ee2a1853f0d41 0x90a63ec5150e49))) (q (q (w 0x108a63fc2090a22 0x5442ef4c818b0a 0x144442d4c8382aa 0x1cc42d4c8580e6) (w 0x1c0158c4c990f 0x322e2c285789913 0xa1a646c16905c5 0xc3c48f4c8f80e6)) (q (w 0x324e10a80489923 0x1cc0538207048d 0xd561aa849c814f 0x325645c84ff0fd9) (w 0x103a64bc0e7058d 0x3266098812d00d6 0x15e244ec38d1139 0x145c3814c9b80e6)))) (q (q (q (w 0x7c435c4c9d8a22 0x12ac37741f190fa 0x7cc171487d8962 0xbd417988f6993f) (w 0x1cc00a86969943 0x329610d84e09947 0x27a2653c0591605 0x6b43974ca98106)) (q (w 0x32ae2a485450d4e 0x32b618784ad06cd 0xc52657c54907e9 0x1be218ac543053e) (w 0xffc37c4cb18a82 0x32d624f85789967 0x5d265bc18d0279 0x169c0e481cb0032))) (q (q (w 0x10c437e40198b26 0x32e628a8c9d02eb 0x1ddc28284310e05 0x842224cbb8e0a) (w 0x169c010c45f123e 0x6bc0ed45a78b26 0x7a40f685a6923f 0x1f440641ed83de)) (q (w 0x169e60e86e683df 0xb4a406c2051751 0x15b42a9451b8a36 0x2dcc518451b8a36) (w 0x2ea603988409463 0x160465ec07305a5 0x14f464d4cbf8546 0x154441a4cc18b02))))) (q (q (q (q (w 0x15463ef84310916 0x307a661c58105a5 0x137c37c84e707fe 0xa8c29e88070862) (w 0x210c3804cc58d62 0x1b9c37c84a307fe 0x16040398cbd0f66 0x32a2663c6b10546)) (q (w 0x57438085f10ed2 0x14f403986e70946 0x331c38182090546 0x19fc37f8cc5100e) (w 0x12a43734cc58d62 0xe5a662ccc5198f 0x15e2272c4e5131e 0x19fc03986fd0a2a))) (q (q (w 0x331435885810a7a 0x4540a44cc98d32 0x27a43804ccb81ba 0xcdc23e88e3033a) (w 0x139421384310dfe 0x17c431a80831996 0x5740ab861311c7 0x1cc661814b02b6)) (q (w 0x1be437382a30a7a 0x210c4f08700999b 0x333e1ff82a300e6 0x52c0ae815711c5) (w 0x1ecc12f8613199e 0x332437c86e7199a 0x3314358853d0cfe 0x7840ed48e38d32)))) (q (q (q (w 0x332648b8987033a 0x19fc64e8cc10d31 0x4246474ccd8d62 0x77c0698ae4999f) (w 0x238c6664ae58292 0x1b9a471c699198a 0x210c3808cc58946 0x1cc37c83ff100e)) (q (w 0xe8c2754ccd8546 0x49c2a98341063a 0x102421085550846 0x1cc3b481da8683) (w 0x13ae0ce8c628747 0x15f40f985590be1 0x2ad431a81f50e02 0x2fbc612476991c6))) (q (q (w 0xcb45134cd18e0a 0x9e4298852f09c2 0x17c41bf8cd109ea 0x238c0fa870103e6) (w 0x13d44aa47698ed2 0x289e2be855892ab 0x18d415288b7191d 0x334e34c853d156a)) (q (w 0x334466ac2790635 0x334c513837f0c6a 0x7d438081f30be2 0x1da4381820911c6) (w 0x1be23b4c6990cfe 0x2d143734a278806 0x1be445b8bd299a7 0xa94204857f0a7a)))))) (q (q (q (q (q (w 0xdcc6684cd78c6a 0x15fc2048cd299a3 0x5a40b185f10c6a 0x238c3b488ad19a7) (w 0x2ad40aa86348ed3 0x238c0f985f10ed2 0x33640ac861299b3 0x238c0f985f10ed2)) (q (w 0x238c3b4814b115a 0x1fd615287f48ed3 0xc22471c4d708a5 0xe041c18a151336) (w 0x3334420499b91ce 0x1ac4151858100e6 0x2b5e56b86129083 0x17c404181f70745))) (q (q (w 0xa8c102853d02ba 0x210466287010d62 0xf62420c6990ed2 0xd942a9831d073e) (w 0x1c419b83ff1232 0x6a466486e70df2 0x164c0be85ab0b6a 0x13c169826104ba)) (q (w 0x261c6478917037a 0x6fc039864f0df6 0xa8c2c082050a7a 0x13e358867f01da) (w 0x13c309825f11fd 0x1ac4151867f00e6 0x13e42086990ed2 0x245c084819d15c9)))) (q (q (q (w 0xa8c29e8073191e 0xf1c19187e88353 0x1df428a85310a5e 0xffc11386e70352) (w 0x17c404186f90442 0x81433f869902ba 0x13c0a586b10ed2 0x6a63be8578809f)) (q (w 0x17c20dec22105c1 0x8843ed432399a2 0x334c02743658446 0xf6611181bc873f) (w 0xe7e0278769073e 0x13c1cf814b07b1 0x1634500404f8ed2 0xf66039886e873f))) (q (q (w 0x16ae198832b0989 0x16e22dac5490df1 0x9441b45b986ee 0x8a4117810101fa) (w 0x1cc2c682d48ed3 0x14544cd86fc906f 0x210633f86c70efa 0x29624d2c4f11349)) (q (w 0x5d437f4cc98576 0x2ea20bac49f0942 0x16346084ba98542 0xe761ce84ec999b) (w 0x1c0c2a18c9d1935 0x334e25386fc99a3 0x124466cccc70dfd 0x3346668867e99b7))))) (q (q (q (q (w 0x158c2518cdb0e01 0x2f5e2788bd699b7 0x1c1c03982d30f66 0x82438186b1009e) (w 0x1df266ec6990cfe 0x337e027870717ae 0x1e5c15d80c10261 0x6740ed8087010a)) (q (w 0x1cc14382850212 0x1c1c37c854902be 0x13c3588cdd1402 0x1a640398ad70d32) (w 0x4c2500c6b10cfe 0xb4256bc0c9199e 0x82456b861304be 0x332438182bb0a86))) (q (q (w 0x52c2c6807303c2 0x333e069814895af 0x1ecc1448a3f0489 0x15240398bd719be) (w 0x5fc0ed819d0df2 0x17c4041814b03ba 0x16345008ad702ba 0x19fc02787070d62)) (q (w 0x15241d14a3f8d32 0x28fc38182090df2 0x5742f8808315ae 0x1c1c33f86991402) (w 0xe8e358858d009e 0x16340398cdf0af1 0x1be434c85490d62 0x1b9c1d1829d19b6)))) (q (q (q (w 0x336c668804f0e0e 0x163402787070dce 0x1ac434c83a3053a 0x163403988468747) (w 0x28062a18c9a908f 0x22fa412c0731049 0x78435886990746 0x1ac40ab86b10b1a)) (q (w 0x158251fc3a30c6a 0x16345d44ad789e2 0x65a5d4c6b102ae 0x2e5c644822914ce) (w 0x323a5ebc4f110ba 0x336e3818cd18412 0x1c1c33f8ba917ae 0x28fc31a82a1009e))) (q (q (w 0x1be42a483a3116e 0x336a51fc6b10d32 0x1c045d48a3f15ae 0x1524200815713c2) (w 0xa8437386f9116e 0x19fc34c83a30c6a 0xe8e358804f0e0e 0xb5a51fc4a71541)) (q (w 0x1c025ebc58d02ba 0x17c40fb8cdb983a 0x1bfa66ec1e117ae 0x1cc4f284911326) (w 0x337466d86990a92 0x152403986c70876 0x18d266dc58d0d32 0x1df43d98cdb1752))))))) (q (q (q (q (q (q (w 0xe8c358804f0e0e 0x2ea634c86f90dce 0x17c427f8a1117ad 0x28460f0846b03ee) (w 0x15e464e8cb90331 0xaec27f855f0932 0x103450887010946 0x1634363840b0876)) (q (w 0x284460886349423 0x1be42a4807303c2 0x292c4f24a118b1a 0x304a525c46b1032) (w 0x56c2f88613007e 0x108c363814b02ba 0x1034525870106e2 0x16341fc86c70876))) (q (q (w 0x1c0c10289a49497 0x1cc412828717ee 0x18d445b82a10a92 0x1be45d48a111496) (w 0x1a6435883a30dce 0xe8e02787070cfe 0x15824d2ca910df1 0xfe45ae4a11845a)) (q (w 0x26964d286349497 0x1be42518549184d 0x1c043be80730dce 0x59c1914ba983ea) (w 0xadc1718c8d0296 0x1c1c1d18ba90dce 0x1052191c699009e 0xb840a58531078e)))) (q (q (q (w 0x17c415b84ff04f2 0x2ea6632870103e6 0xc8c5d482b714b5 0x13e02787070746) (w 0x1cc28a84af0af1 0xe8e0f489868647 0x8fe0e4823f0509 0x2ed25d4c0731389)) (q (w 0x1b1c38087e908fe 0x1cc11f4bd78dfa 0x31c619b8c70847f 0x1b9a661c2a31985) (w 0x33763318cdb8962 0x337466fccc10e0d 0x1a6402786b10efa 0x81c0538c8e99c3))) (q (q (w 0x1bf428a8cc0814f 0x124c1c08928840f 0x1fa42998a1519c7 0x339622086c70e02) (w 0x154a673c48b158d 0x32cc15185810a7a 0x327465c883509ce 0x19fc3838cdd19be)) (q (w 0xa8c29e823e8b03 0x1c043f48b2a847f 0x69411f81e103d2 0x110466f85810dfe) (w 0x1a646708cdd040e 0x1c1c02786630cfe 0xd4418442078d62 0x90211fc4c31032))))) (q (q (q (q (w 0x321c381458180e6 0x32e603982849967 0x14f46314cdf8412 0x60c0c0883299c3) (w 0x15e2674c19f0346 0x15fc29e8ceb99b6 0x1a64027866300e6 0x33be3be8ced8e0e)) (q (w 0xad4678c27905c1 0x58c45b4cf3916e 0x33c2679ccf319eb 0x33cc34c4cf1853a) (w 0x335a67bccef040e 0x18d41528287040a 0x335e29e807302c6 0x6740d285510dfd))) (q (q (w 0x15fc29e866319c2 0x33c433f85150dfa 0x1a646768cf719ae 0x33bc1038707009e) (w 0x91c0388cce8aa3 0x33cc4124ccf839a 0x335431a4cd78e06 0x33bc2a88cd7054a)) (q (w 0x81c383867f0d32 0x1bfc1028afa840f 0x111421384be8aa3 0x614278852f08ba) (w 0x335e33f8515095e 0x16d433f858d0645 0x1ac402786630d32 0x33b60278cdc8647)))) (q (q (q (w 0x69437f84910fbd 0x36c00b81cf033a 0x78c380817d0b36 0xb4412281e903ca) (w 0x1bec67680a7132e 0x19fc34c80730c9e 0x1634103804f0cc6 0x29e33f86991966)) (q (w 0xa2441981110df1 0xb440f181c1050a 0x1cc32786fb0d8a 0x6040c1858d0d32) (w 0x36e02786630cfe 0x29a0c0c1c105a1 0x1df42da86fd01b6 0x1ac43d983230e0a))) (q (q (w 0x2ed438040a78d32 0x72424581e103d2 0x10c437f81a508f2 0x1bf425f8073084e) (w 0x1bfc24a87de8307 0x184c57d819d142a 0x97c11c82850b4a 0x1cc36380db04b6)) (q (w 0x1bf467681830cfe 0x1a640278663040e 0x133c1ce84d281b7 0x16642d185d70856) (w 0x9020c1c25d0b26 0xa140cf81830302 0x1c0c64e820915f6 0x1cc32786fb01b6)))))) (q (q (q (q (q (w 0x13c331867f0d32 0x14642c682070a96 0x60621884be81b7 0x151c2a186ff0e06) (w 0xc8c37e80a701b6 0x29e35882070d32 0x36e0398ced0af1 0x1a64358877d0b1a)) (q (w 0x67e0c287588307 0x60e34c85b50305 0x70650a896f0c25 0x1174380852d03d2) (w 0x109c2d784450922 0x2b5c205840d0332 0x110436384f1175a 0x8e60c284af0a2a))) (q (q (w 0x13b437c83a107e5 0x5c2ca80a909a2 0x7342eb81a30506 0xb340be85990392) (w 0x824643824704ba 0x12bc0c282390e06 0x193c37d86c50a2a 0xa7c14e854b00e6)) (q (w 0x5e28c82a10c6a 0x109c2188ac70dfd 0x2b5c245840b0332 0x2a637e84f1175a) (w 0x5c0548c9d19d5 0x18d414e858d00e6 0x29c0c185b50542 0x198c33f86990d62)))) (q (q (q (w 0x52200bc207009e 0x1c408480d319ea 0x2a6468886c814f 0x16143be80db0d31) (w 0x1a642da80db8e0a 0x60e13c8cd682fb 0x17c445b82b91919 0x29c0e681e103d6)) (q (w 0x1c0c1048825048e 0x1cc28a81850306 0x319438084a50cfe 0xadc6738bac814f) (w 0x60e37f87dd084e 0x1a6410381810aa1 0x6040c1804f0cc6 0x81c00b80a70dfa))) (q (q (w 0x5f434c804f0cc6 0x60e64e8578814f 0x19fc34c8073014e 0x16240278663094a) (w 0x81c0be8c650e02 0x2b3c63740a7802e 0x109c37e818504f2 0x1bfc38184bf0302)) (q (w 0x29c2b685470a86 0x5f46328701094a 0x13c331867f0d32 0x1c12053c017040e) (w 0x1c020bec0731916 0x12bc0be8c65184e 0x19fc34c80730a2a 0x5c103804f0cc6))))) (q (q (q (q (w 0x2eb45ab8ad682fb 0x29c14e81810347 0x36c00b820718ca 0x326a053c17d0dfa) (w 0x198c66d86990b12 0x36c6328701009e 0x327200bc017040e 0x16d433f8017014e)) (q (w 0x124426140178d32 0x29e1d6823e809f 0x2b8a06dcafb0dfd 0x201c0bec18d1706) (w 0x38c29e858d0af2 0xa8c03989970c26 0x1dda0f5c0170d32 0x184c07181eb02fa))) (q (q (w 0x1a641518073132e 0x326a0bec0170e0a 0x1fc3cb41eb8b1a 0x2704103c1491216) (w 0x32ec5ee8205043a 0x1a64383853d00e6 0x30b211cc01701c6 0x8fe10e8bdd084e)) (q (w 0xcdc6578109040e 0x17c411c86ff034a 0x330428d814b02ba 0xffc4cb861301c6) (w 0x198c66d86e70df2 0x163400b807302fa 0x1a6438382a30a7a 0xffc4f9417d8e0a)))) (q (q (q (w 0x1a6415187030df2 0x5f6382870702fa 0x2f5211cc4311699 0x16345d442838702) (w 0xb3634c87070546 0x7844d6858d120d 0x163437c83ff130e 0x1a6438382a30a7a)) (q (w 0x38c10882548647 0x184c1d0c275073b 0x5c0be832302b6 0xb4c12d8b7c8647) (w 0x1a64151858d00e6 0x1c1c00b817d0646 0x11141d18662888b 0xc8c38087070d32))) (q (q (w 0xe8e08b82c68647 0x269c12a87ab040d 0x184c2f8827501c6 0xc8c0a5815b02ba) (w 0x1c1c151853d00e6 0x81e00b817d0d32 0x1a6438382a3073d 0xe7e51f8bd68647)) (q (w 0x3114598891f058d 0x5f4363832304de 0xb341cf4445802e 0x12cc22286ff0646) (w 0x5f434c858d00e6 0xe7e33182070e06 0x111634c89870e0d 0x78465389331221)))))))) (q (q (q (q (q (q (q (w 0x1be41ff82cd088a 0x1c1c151858d0d8e 0x1c0c00b817d0d32 0xe7e1cf8663040e) (w 0x2b8c1298059096d 0x2a8437e4445831a 0xc8e19186b0896f 0xb345eb84af1541)) (q (w 0x1a642c680730646 0xe7c103870302fa 0xa8c2c68af30d62 0x1ac41cf86990e0e) (w 0x332c1d18148859b 0x12da191c0e30106 0x1a642c6807319ca 0x36c00b82750e06))) (q (q (w 0x81434c82a30a7a 0x5c13a80e304aa 0xa1c0388a3c81b7 0x7a41cfc073039a) (w 0x337406d82a30a7a 0x8140bf83230cc6 0x9d4071825504ae 0x57431a86130be2)) (q (w 0xb340a5815702b6 0x1b1c383817d040e 0x36e35880170d32 0x12440bec22d10e1) (w 0xb364668702840f 0x138412a83a7133d 0x271a1d1c21109f2 0x16ba25bc7030a0a)))) (q (q (q (w 0x133e108804917d2 0x13b63818505178d 0x146e34c825b108d 0x1245cb818d0b5d) (w 0x13b400b82070442 0x1c140398cd90a36 0x1a6410386ff0a8e 0x63421a88588a5b)) (q (w 0xb1c1d1842d035e 0x15463638c4513ee 0x133c66c85470599 0x1a6403985510dfe) (w 0x14b438280170b1a 0x14b638080db0d62 0x18d22a8c26f002d 0xfe421d83c713ba))) (q (q (w 0x13fc4fb846b0a62 0x164e00b86c71436 0x23e42cdc8110af1 0x1fa423284a70b5e) (w 0x1c042c680731436 0x1a6437f8547002e 0x173410e83968baf 0x13c426f85a509ba)) (q (w 0x15442c985d68f57 0x36c35887010a5a 0x164e52585608a5b 0x1a6403985b50af1) (w 0x1c0a2dac58d0eee 0x32ec2bc45d78a0a 0x6340ee8087169a 0x1be425185491492))))) (q (q (q (q (w 0x163434c80730dce 0x2e5a419c51b002e 0x2922423c017031a 0x151c438c58d00e6) (w 0x233624f88b78d32 0x1bfc466851b108d 0x198c29686b11066 0xc542d480208a37)) (q (w 0x1e6c132829f0b3e 0x193c37d81eb05ae 0x5c11b869900e6 0x1722010c4730b1a) (w 0x150c0f6817b13f6 0x1bf43bb802110e2 0x8dc34c864f0df6 0x862398705002e))) (q (q (w 0x32ec381854303d5 0x33140108cb70862 0x12cc00b86630d32 0x32dc26784368043) (w 0x1bfc46680170966 0x36c358851b0042 0x31ba010c6630a5a 0x10ea0bdc5a516be)) (q (w 0x16946378ad7065a 0x12cc27f8b7883d7 0x10ec20841ed8aa2 0x157c2b0849516ee) (w 0x286c27f822308d2 0x1b1c2a881ed17d2 0x2a8438141ed802e 0x286c27f8b68862b)))) (q (q (q (w 0x2df2267c4b3002e 0xc418c451b8966 0x10dc2cfc19b08b6 0x133c0c68ae30a36) (w 0x14b401081ed0aa2 0x8606d80170cc6 0x1a6403984f91599 0x26bc42c41ed8b1a)) (q (w 0x203c0f081ed086a 0x36c24886b1037e 0xf6434c41ed8042 0x84402444cf8b1a) (w 0x22fa28dc4310093 0x21b2296c6c70876 0x7ec29685518706 0x14b624886b103c2))) (q (q (w 0x14b4027836b1901 0x163434c89f707f2 0x36c01081bf0d62 0x133a0f6c70503da) (w 0x12942da452d83d2 0x8435881ed0e02 0x12dc28d80168b53 0x7b438084a50b52)) (q (w 0x1ac42c6869900e6 0x7b6382802101b6 0x1bfc25bc4ab116d 0x133c673855e8b53) (w 0x1a6427c8049084e 0xcfc21e44cf802e 0xb322dacac708fa 0x1c142c68073099e)))))) (q (q (q (q (q (w 0xb3634c84ab0a8e 0xa14144810b02f1 0x1bec15d863500e6 0x6942a38017046e) (w 0x1312085c4c70d32 0x223a0bcc4670706 0x13842af8561092e 0x1b1c10884f90216)) (q (w 0xc22085c179002e 0x158c2b0849709ee 0xa7415086350876 0x5e434c810b0d8e) (w 0x7940f185f109da 0x1cc16681e103ce 0x1bfc25585470e0a 0x62085c5a90d32))) (q (q (w 0x660d284ab00e6 0x1cc00c826505ad 0x1104579829f03d2 0x8dc38287010b1a) (w 0x1bec3278699002e 0x7b437f85a90216 0x6601080db0d62 0x163434c83d91759)) (q (w 0x1a6403983150922 0x2692085c6fd0b1a 0x27941b58a890576 0x124408581e1009e) (w 0x1bf4257858d0d8e 0x1b1c13781ea8217 0xa8431a859b03db 0x5c039879b053a)))) (q (q (q (w 0x99634c8547095e 0x1a6403989c50f55 0x173c21e4289802e 0x2b1c23e8599067e) (w 0x1bec14487030852 0x12bc259854b0c9e 0x79434c81a50a8e 0x16d2144c26503c6)) (q (w 0x7b42e787030852 0xa7415086350b32 0x9940f281e30512 0x1bfc2d78547034a) (w 0x1bec37e84af0216 0x163400b86990c9e 0x286a085c4b30a96 0x5c08581e388ca))) (q (q (w 0x42c29687008217 0x36c01086b10032 0x18d40f5831483cb 0x1b1c13788370542) (w 0x5c2c6869900e6 0x1c040f484a50dfa 0x10ec43c41ed8216 0x125450d84690612)) (q (w 0xb54150863514ae 0x5c34c80730d8e 0x7a40f281ed0b1a 0x36c00c810b0e02) (w 0x2c20f2c0210d62 0x1c0429681ed89fe 0x8400c81e50216 0xc8a00cc0db0d62))))) (q (q (q (q (w 0x236a010c6c704da 0x158c21d838309f2 0x42e36384910abe 0x141465d80490e05) (w 0x12c400b80730af2 0x152437387050cc6 0x842c686990df2 0x42444941e5802e)) (q (w 0x724038817f0292 0x6942a380730efe 0xa2625b866284cb 0xc2214fc55113d5) (w 0x42424b843b136a 0x1c04639829f02f2 0x9940f081e9059e 0x79437f81a50512))) (q (q (w 0x38c34c80730d8e 0x8433184b10576 0x184c0ae85f10dce 0x52c0ab863502b6) (w 0x204461341e5802e 0x7ac34c80730dfa 0x1c04363801704ea 0x11a41ee85328513)) (q (w 0x10ec52842cd84ea 0x42c14482cd05ab 0x1b9c25880170d8e 0x1fa40f482648217) (w 0x212c37e82cd12b6 0x1bfc21b81a5066e 0x9d40f587030216 0x12c437c81e50a92)))) (q (q (q (w 0x1b9c15d80210cc6 0x18d430985f101c6 0x52c0ab815b02ba 0x5c34c86c70032) (w 0x94a00cc0db0d62 0x3382010c2230452 0x122c638410b8546 0xa2603a8c2283cb)) (q (w 0x946111876904a1 0x6218ac47f0981 0x2ae419fc01704d6 0x7d449f43d98032) (w 0x293221ec27308ca 0x1bca19fc019067e 0x1c32233c72d0952 0x1afa23fc5390a76))) (q (q (w 0x2d1437a44b79622 0x22e4267c421079a 0x14dc38844ed9746 0x142428787388a5b) (w 0x1666258891a8aa3 0x1c4a276c14b09d9 0x1a022cdc73d07fe 0x79c42b45a99232)) (q (w 0x172618584588b6b 0x1082276c15f09d9 0x24642f945cf9746 0x17fc2fe83cd0296) (w 0x952276c16509da 0x28dc298464f905e 0xb9c17583c48eff 0xffc29d85528f57))))))) (q (q (q (q (q (q (w 0x145c287868a9067 0x14b629d852c906f 0x1cc2423c30f0e99 0x12b425487290862) (w 0xd06153834090e3 0x299a43cc1ad0b7d 0x18fc31e801d16de 0x128c25484b10c76)) (q (w 0x6b44d5488f895a 0x136426d88349127 0x18cc447857889b3 0x29a226dc2c10a2e) (w 0x1bc2447c52f09ce 0x12bc25286ed1086 0x89c3bf48b78962 0x1bc423286ec917f))) (q (q (w 0x6b4377849f094e 0x7444788bf0536 0x1c82447c2a7116e 0x14bc0d6872b08ca) (w 0x22fe11182270532 0x8c43958a670e41 0x22fc14d8297035a 0x223c25684a30952)) (q (w 0xa9c0a588b7003a 0x145c45c84db0af2 0x2d1437444db8582 0x14ec0b2814b0be6) (w 0x57c27688b909b6 0x136e276827b0276 0x223e5b684090c6d 0x59433e8b450bc9)))) (q (q (q (w 0x22e40a5888f09b6 0x30d421144db82be 0x2e8c45c814b02ca 0x22fe5d18422911f) (w 0x136e0af84db111d 0x95411880f90a61 0x4ec1068275052e 0x1cec2a0871481f3)) (q (w 0x13b407c84da911f 0x136e29d86b281f3 0x22e40a58b490bd1 0x1afc0af862d0812) (w 0x115207cc0f902ca 0x17f2276ca6709ae 0x133e2678421079a 0x2336254849f0de1))) (q (q (w 0x236e3218c370f05 0x102439e8c350f05 0x1a223c1c4cf11b6 0x102483c68508ca) (w 0xdc42fc49338662 0x223a4cfcb6b0bde 0x12bc376452d8a5a 0x1194276488f8962)) (q (w 0x3e60b380f889db 0x2a2a4d5c2610485 0x14e434749ad878e 0x26d61138a66935f) (w 0x270628b85130d09 0xcf24e2c3730dd1 0xcb41f049c786e6 0x27ae298852f075a))))) (q (q (q (q (w 0x27ee4248a8f0c0d 0x2126424887f0c15 0x21fe30582c30c09 0x28de27f827b0a61) (w 0x28fe56b8aef1759 0x29262a085450e59 0x292e1c6854109a1 0x10ec18484970ac5)) (q (w 0x2156257885494d3 0x1cba542ca850531 0x2362547c7350922 0x1c40e748d98a82) (w 0x2ae645082949543 0x1bc2563c4951429 0x12c443e84a50922 0x2bbe50a8a36959b))) (q (q (w 0x7b40db8497001e 0x23643784af38532 0x17ca46cc6e90de6 0x1d42fd4897912e) (w 0x225c2bc81cb0a82 0x67424881f111b2 0x2b34158829915e6 0x2d2c31641f1803a)) (q (w 0x225e35786b30bd2 0x7c610a883703e2 0x1bb246cc99f0845 0x12c443e84af0302) (w 0x2d265a285e895f7 0xa220f8c1f11781 0x7c461d428983ce 0x4ec0af80f90296)))) (q (q (q (w 0x15044bb41f182ca 0x12441588af29697 0x107e1e3841e96af 0x162435c8b571781) (w 0x7c407c813b0b1a 0x133c20088da81f3 0x1a042da85f283e3 0x133e00e81f10e26)) (q (w 0x16d625884a50de1 0x1aca267c7ed099d 0x5943f684cf03e2 0x3e607c814b02be) (w 0x17a2267c3711735 0x301a46dc6af00ea 0x9b46034b57827e 0x3e607c813f16bf))) (q (q (w 0x17142e1897b0bb9 0x201416187a496d3 0x2dcc5ab87ce96fb 0xffc2f940f981f2) (w 0xabc4f84b9b8bfe 0x2ea629b870293e3 0x17c41b9815f1349 0x269607c814b0dce)) (q (w 0x3e44d2858d0d61 0xb0c35840f982ca 0x246c34d49a58cc6 0x1a5c35485170962) (w 0x12c44bb4bd58cea 0xdcc0af8b7097af 0x2dc60a586970bce 0x57c0f38c110c65)))))) (q (q (q (q (q (w 0x18da640c4b10bde 0x79c2bc854902a6 0x1d542f94c878a2e 0x321e6348517190e) (w 0x179431481e71821 0x3204634815f190e 0x31a43b7801916e2 0xc3c57b4c8781f2)) (q (w 0x321e2c68c8695ef 0x1bdc3198409116d 0x5e41c548b78962 0x329e21388469917) (w 0x1aca643c165190d 0xdcc0af862d1522 0x1aea548c14b0d5e 0x32ce27384f1113a))) (q (q (w 0x157c65bc35115dd 0x1ad265dc6ad0ac2 0x32cc20f8965175e 0x57c316879f0802) (w 0x162435c86af06e6 0x15942b488b90fda 0x31a40a585e91522 0x1a4433b87af0032)) (q (w 0x107e0b280f9190e 0x1e7e0b280f916e1 0x2a462b9856f1645 0x7ac1ed82f50331) (w 0x1e6a0f5c5a509e2 0x5946404b718ff2 0x52c0af8b70975f 0x15e428985f496e3)))) (q (q (q (w 0x14f40af8ba313be 0x2dc443d81e70bfe 0x2dc60b28baf0296 0x18ca640c50f0c81) (w 0x1e6c15085e115f2 0x2be60868c8e8f37 0x79c2f085f30542 0x9540bf82050f36)) (q (w 0x52c0af813f04ae 0x107c3cf8275175e 0x2ebe07c8c690ede 0x1c441b98a0f0b49) (w 0x15242a186e90be6 0x9d45b8814b175e 0x1dbc00c841f0f3e 0x1e7e0b280f918d2))) (q (q (w 0x2a7a507c53d0e29 0xfe42104b71879a 0x321e3b88578975f 0x57c3198a9f0dd1) (w 0x1a6a647c6f5079a 0x52c0af816503e2 0x17845b885f29967 0x30443214b718bfa)) (q (w 0x57c5b883730f0a 0x643cf8cb3191e 0x1e160b280f90ede 0x52c0af81f10be5) (w 0x31a43c281e702ca 0x16343cf80f90032 0x57c0b2889683e3 0x2b523c2c1f10296))))) (q (q (q (q (w 0x1244243804f13ca 0x1e7c0d286b68f3f 0x73c0e6819d03c2 0x95c2f4817f00ea) (w 0x1ae409f81650d5e 0x22e43f6858904ea 0x7c434887850ad2 0x3e43b78c69083e)) (q (w 0x5fc12d825681f3 0x14ca0e7c1cd05ae 0x67461141f188ca 0x1e1628b8bc6883f) (w 0x1a1c210849117bd 0x114a3cfc7b90d12 0x2ae244bc2f505de 0xd4c50a4ad5842a))) (q (q (w 0x27c4098812d0a62 0x1b1c064827b055e 0x16941ed8a3e96e3 0x22dc15386f69847) (w 0x17042724c8f8c66 0x1902659c21b1482 0x14fc3884cc18802 0x2462662ca490e1a)) (q (w 0x141448d4cd7879a 0x1be438287070e06 0x339611280fc99bb 0x1e1a673c20d1875) (w 0x3392676c2970ef2 0x3944b88257004a 0xfc5ca853099cb 0xc04677cc13142a)))) (q (q (q (w 0x9ec0968c9900d6 0x11ac2994cf18192 0x2da2679ca150612 0xbc44ae88f712d2) (w 0xbcc177800f0022 0x3f25b4c2f50016 0x93c0824cf58192 0xc241668331127e)) (q (w 0x2854299853109fa 0xaec098433184ea 0x152450744fd8192 0x33de426872e941f) (w 0x30aa67cc21b13f1 0xf1c5604cfb85ea 0x834136893e99fb 0xa741678a8499ff))) (q (q (w 0x95406f84e49a03 0x134443283f29a07 0x1fb42bc44d1871a 0x9d423283149a0b) (w 0x341e2cb8562862b 0x1f3c684c0e3180d 0x342e00e8c6916e6 0x35e12e80d70341)) (q (w 0x7241028241048e 0x1c2c2d7818509ca 0xb0c36487090df2 0x55c1a041a18e1a) (w 0x163408481190c6e 0x1c3a12ec7150d92 0x1c340d08cb509da 0x91c493825b02fe))))))))) (q (q (q (q (q (q (q (q (w 0x34c07082050486 0x9740a482970532 0x1e425882c30b1a 0x1c458f86cb0a32) (w 0x55c41d41a1898e 0x522276c58d0683 0x32d608c8779160a 0x32d4686c3410c6d)) (q (w 0x16340d085390e1a 0x68638a80710586 0x1c42687ca131485 0x1a0438a81a10ff6) (w 0x12c4161869b1626 0x263438641a18dd2 0xf345458637196a 0x1be434d87150e26))) (q (q (w 0x684688c77d0b1a 0x1ba425882c300e2 0xa643fd825c8343 0x2c4c38a81cb033a) (w 0x1ba425882c30d36 0x146407c8d0b0342 0x32d457e8cec84bb 0x1fee21886cb0232)) (q (w 0x1c2c3fd883b0c6d 0x16340ae8373195a 0x33b23fdc7150586 0x1b2c08c8cb500fe) (w 0x1fec2f98d0d1077 0x1c5429685390e1a 0xb0c2c686f90d36 0x342c0d086e904ba)))) (q (q (q (w 0x51414c425d81f2 0x72c0ce869b1a22 0x97437484b10586 0x68607c8d0b0342) (w 0x91c12080d901ad 0x7240ce8295040a 0x2f1a06bc2c30a2e 0x38440440d98586)) (q (w 0x4643bc814904bb 0x55c64747fb963e 0x21f434b87fb0c66 0x44a647c2c30962) (w 0x1e12002c0050b3a 0x1072089c2c3191e 0xe3c1ad82690796 0x9a61ff83f311e6))) (q (q (w 0x12089c0710225 0x16344c840058156 0xe3e08c8b708157 0xe3c2cec3410c69) (w 0x44e16181130b1a 0x163408989770e0d 0x44e0388c8f0586 0x18a21c7c11919e1)) (q (w 0x1a3c2c6838f0682 0x1de460a81488683 0xd042f2438f8232 0xb0c089867d00ea) (w 0x643c286748227 0x342c1618c8f0226 0x18ca089c07101f2 0x1bd43fd83cd1516))))) (q (q (q (q (w 0x12c443e86e70dee 0x2dc616185788683 0x362055c0ab0d0d 0x1c41a08cb58efa) (w 0x1a5c2cc86a899e3 0x1634089877d19e2 0x68407c8d0b0586 0x166607087a28227)) (q (w 0x2c7c08c87790292 0xd6c2d883f08ef3 0x108421183cb06da 0xf1c13d81048797) (w 0x1e8c1f8c0390842 0x2e8c2c681430242 0x1662678c64502ae 0x2c7c14c81490362))) (q (q (w 0x33c461c873c8b33 0x2e8c32281570b32 0x1bdc03a85ff0ef2 0x1c1c3548731163e) (w 0x1c4089853b0a8a 0x68407c8d0b0b1a 0x33c629d80d88227 0x1674686c1191509)) (q (w 0xb0c2c68cf10a2e 0x5240708cec8b3b 0x323c2ce4d118232 0x1bb413d89b48b3b) (w 0x6740e584b10b6a 0x16740a282970532 0x18a22cec2c310aa 0x12c4678438f871e)))) (q (q (q (w 0x3432689c67d136b 0xda268ac67d0962 0x34543148a8b0776 0x345633e84b10586) (w 0xcdc343841f1531 0x20dc4e08d150666 0x107e33e84b11a26 0x19fa542c1451509)) (q (w 0x33c220fc59d083e 0x249a1a0c77d0682 0x1bca2cec43115fa 0xf34130859d103e) (w 0x1b0c33e86ed0dea 0x12c4257887d0dce 0x6740e5877d0b1a 0xd040a282970532))) (q (q (w 0x3e468582c3083e 0x17221a0c1130342 0x1ca447083690fc2 0xcdc06b885502fe) (w 0x12c4371871f0586 0x108c1f88c34883f 0x50c09081570f46 0x1de42cc8ba30c8a)) (q (w 0x107c398858d163e 0x2a14383868f0dee 0xfc637b84b10586 0xb4432281191a01) (w 0xb0c2c6885702ae 0x107e13086f70962 0x16345d189390c89 0x167665687288b33)))))) (q (q (q (q (q (w 0x1a3c1f8841f0e79 0x68407c8d0b0682 0x12c42d641138226 0x19d435485170d2e) (w 0xb0c0d081130032 0x55c5d241139a16 0xd0625880d88343 0x13c41f8c21516cd)) (q (w 0x33141a0441f963e 0x2a241a9809c8b93 0xf7450a84950ac6 0x1b2c3e68039146e) (w 0x1c7e03880750be6 0xa640a481b11609 0x1c420f85c90e3e 0x814530441f9626))) (q (q (w 0x18dc08c82970292 0x1c4c1308ba502ae 0x342c1618b13083e 0x107e03886e901f2) (w 0x33145d68cb715ad 0x112a2e4c6cb0682 0x1c7e5d684bf0902 0x2f043bccac7146d)) (q (w 0x1b2c58985c9103f 0x55c68686368b93 0x17243898261174a 0x1ba42588681083e) (w 0x178220fcd0b0586 0xfc22e4c15702ba 0xfc627880f9163e 0x51442ac215052d)))) (q (q (q (w 0x42426843f187e2 0xc41e28149047a 0x1bb422d8b4d0616 0x35c1c6817f030a) (w 0x1b0437586ef0de6 0x35e43e8a49086e 0x18f40ab84010795 0xf2e2c687170ca6)) (q (w 0xfdc1fa838d1981 0x42408c83cb066e 0x2bcc5e043cb9492 0x35c03b80790796) (w 0xf6c208407780e2 0x2f0451b8a1f06a2 0x1fa206bc2990232 0x115419b830b0e82))) (q (q (w 0x1b9c37e86ff08b6 0x5fc0c281cb00ee 0xb0c43e84370392 0x25dc5668bc080ef) (w 0x194e005881e8797 0x1e5c2e285410795 0xf2e0d88b1f0ca6 0x24a42b18745146d)) (q (w 0x16d456686c30dda 0x1712375c4b1095e 0x72a38bc00b0022 0x1dc1e580710dd6) (w 0x32740ce82c30b1a 0x342c20f83f101ae 0x21f406c407781f2 0x18f413081a08797))))) (q (q (q (q (w 0x15141e548e18e5e 0x2386161811911c2 0x1cba49cc87d16e1 0x34c49c85451356) (w 0xb0c2c680710292 0xa64102819d0396 0xb0c43e88e1052e 0x1b0c68386ec91c3)) (q (w 0x24e625884af159a 0x1fec13081a10c65 0x67c2e147fb8dea 0xbbc370820512d2) (w 0x344414b82f50016 0x2d9a4d5cb1f0232 0x2926225829109f2 0x249c2ec88610341))) (q (q (w 0x292414b814901c2 0x6c41618b1f1356 0x1dc3be88e10896 0x249e07c8d0b083e) (w 0x157c2b084811179 0x24e442f89269357 0xb0c470844b033a 0x1df407c8d0b083e)) (q (w 0xf4184492780ee 0xbd42e08351075a 0x157c2b0810101fa 0x8944768b411566) (w 0xa6455f81430242 0x26c439c403d852a 0x134411e8ac09273 0x55c31a8641079a)))) (q (q (q (w 0xb0c2c681c910ae 0x15040d08640847b 0x46449c8261047a 0x686161858d0212) (w 0x52407089b10b89 0x2c7c3fd84b10342 0x6c40ce82c30b1a 0x6863be88e1007a)) (q (w 0x72a11ec2270abd 0x51414b823d159a 0xf40ce81a100e2 0x1dc3be892711c2) (w 0x107c07c8d0b0586 0x20dc055867c80ef 0x6c432987b08157 0x72c0388b1f0156))) (q (q (w 0xb0c1f880d7033a 0x19f4258867f083e 0x2ae07c8d0b00ee 0x68633e84b112f9) (w 0x52211ec11f1491 0x6c460a823d10be 0x19f4258844b033a 0x55c038838e8ca7)) (q (w 0x674613879f0396 0x194c345803d0a82 0x2ac3be81a10d0e 0x107c03b867d0962) (w 0x3e468582c30b1a 0x1de3bc8bac807b 0x321c03b89b10d49 0x19d428b82c30b1a))))))) (q (q (q (q (q (q (w 0x321a055c4b10d36 0x1a7a0d0c6970962 0x2acc54c84271922 0x12540d986a30676) (w 0x29740d9c6970922 0x1a9c33a8517022e 0xdc448e8132871f 0x12440d986a300d2)) (q (w 0xf3434b84b10b1a 0x1a7c6538c2a8367 0x6cc2b18597081a 0x16345b484b1071e) (w 0x145c34b86a70586 0x150435241b38cea 0x179c0d083410366 0x2e940ab815d0c56))) (q (q (w 0x2da405586a704c2 0x19d428b86970d36 0x1634089803d0032 0xf607c8d0b0586) (w 0x2ae0718275180d 0x44e67285c11565 0x1c120d0c21b1571 0x27e20d9c5510bae)) (q (w 0x17021c7c4d1040a 0x47c27285af0322 0x86c45782970f92 0x13466628bc6883f) (w 0x205c09082910225 0x2d7a089c0e304aa 0x7ac61145d781c6 0x143c3bcc6a50ca7)))) (q (q (q (w 0x9a23cfc275190e 0x1c403c81490212 0x1fee29d84b1039a 0x1fec0bf826d04ad) (w 0x1924161858d0d52 0x1a5c34d80e30d3a 0x1a761a086968c93 0x1a941cec26d0739)) (q (w 0x1a7634d869d0a82 0x1f1428782750ef1 0x175c00c86490d3a 0xf607c8d0b007a) (w 0x14c22a7c48d0a9d 0x257a324c27b09ea 0xe6c025469d8926 0x13141b583830612))) (q (q (w 0x2642025c52308ba 0x1c04378870f0a2e 0xb0c2c686890e56 0xbd4635439b83d2) (w 0x21042f847799336 0x27023fdc517193a 0x19fc2f288370ef2 0x7841cd83cb0ff6)) (q (w 0x1514398439b83ce 0xe6c3bcc47f0e2a 0x33140c186888737 0x9ec5bb8cf28307) (w 0x1b0c2f787eb143e 0x17dc3f58aee9083 0x212c37e485f8daa 0x1be4381833718d6))))) (q (q (q (q (w 0x238643e85789097 0x217c4258837198a 0x33140ce81831082 0xe6c1f880d7086e) (w 0x7a40f082c30b1a 0x35e685887d03ce 0x1a8c3b887fb0af1 0xb0c2c680d70cea)) (q (w 0xf40f381e903c2 0x6a206bcd0b10fa 0x1df41e541838b1a 0xeb41da80fe8737) (w 0xfc656a8cc48797 0xe6a420ca6d0d01 0x1df46438d0b07e2 0xb0c2c6887d01ae))) (q (q (w 0x145c42340d79a16 0xfc628b85ac8737 0x1a2439b87010e1e 0x211e0f482c30b6a) (w 0x5e414c848112b5 0x1bb40a28465176a 0x12bc64786c30bde 0xea41cb484b8962)) (q (w 0x8544a382970176 0x119464543a984f6 0x1fec41b89c10bca 0x211c0f381e101b2) (w 0x19fc3fd8bc690bf 0xb0c423884b10be 0x1c3a423c1e703c2 0x14b242fc7370a76)))) (q (q (q (w 0x15e21d4c8470752 0x16342da884790be 0x24763be81e90586 0xd063be83410dd1) (w 0x249e2188215131d 0x13a4167c2cf0f81 0xc2449386f31612 0xffc1e6869d02f2)) (q (w 0x1bdc37a85ef0dda 0x12c425786e70d86 0x78448e81e70b1a 0x249e49383088f83) (w 0xb0c1a087c10305 0x18dc0ab89228307 0x1c4c2f9883b079a 0x20ee2c687150df2))) (q (q (w 0x249e34e8179124d 0x1304240811f09c9 0x81422e8295052e 0x249c394819f0a46) (w 0x17fc39e8261079a 0x20ec29d87070d1e 0x24740c1852d1942 0x7842c683a90efa)) (q (w 0x3e4685803d03ce 0x2d2c399418381ae 0x1bac34487010e1e 0x12445e043a98e3e) (w 0x16d406c43a98752 0x38403f81488dd7 0x2adc0d885d10e3f 0x1504399844b047a)))))) (q (q (q (q (q (w 0x1df443d870f0dd6 0x163416181e90752 0x2a241a58cfa847b 0x124419483a98ac6) (w 0x8f441dcb8d009e 0x78407c8d0b0306 0x2a220c1c0d7007a 0x2e3402784910652)) (q (w 0x1a6c3fd89b50d52 0x19d434a86a30d2e 0x7a40f080d70306 0x35e685803d03ce) (w 0x107c399850f1321 0x1c3c37887010e56 0x86403f80128307 0x42414b890b0292))) (q (q (w 0xbfc399838d07e6 0x217c1ff818319f2 0x21ec39b87010e1e 0x7a4161858d0d46) (w 0x33940ca418381c6 0x33742a884d0847b 0x38c2c6841f0156 0xc5411e82568157)) (q (w 0x1f142bc423d84ea 0x1a543b8823d05ff 0xb0c2c6887d0156 0x35c0c180e303c2) (w 0x2ae07c8d0b007a 0x5240bf819d1541 0x212c08982570532 0xc5607182c304ea)))) (q (q (q (w 0x13a41e682cf0841 0x1bdc37986f507fe 0x163425886e70dd2 0xb0c2c68579059f) (w 0x6cc0718cf90a5a 0x38c0f38cf9062a 0xedc080431583c2 0x9d450a8cf30a62)) (q (w 0x12c429d82ff0653 0x1a5c34d86a90d3a 0x2ac18a86950bce 0xb0c2c680e30306) (w 0x342c01e81e703c2 0x1742055c0d701f2 0x524485821900fe 0x15041c78109052e))) (q (q (w 0x1c3c67c87330a1e 0x7a4351887b0e02 0x1e7c17f418381c6 0x21f42eb80190ee2) (w 0x342c06b80ab0586 0x2ac0c1883b0b1a 0x78407c8d0b01ae 0x984168403d807a)) (q (w 0x72444d8cce8157 0x13b4157863681af 0x60e68582c30a76 0x60c1578c0f0c89) (w 0xa74161858d0dd6 0x14ec60e41839a16 0x60c0f4884685ff 0x342c161858d0b6a))))) (q (q (q (q (w 0x55c15786328307 0x1ba437683ff1086 0xa7416184b1095e 0xc56161858d0af2) (w 0x163418a88f50ded 0x26b429843158586 0xabc13d82310c6e 0x8c43bf438f8a76)) (q (w 0x2e8c322815704f6 0x342c18a838f055e 0x98438941838306 0x98437a43158d02) (w 0x13b431b438f8cfa 0xf342cc43b78a76 0xede1db87070e7a 0x14ec20fc31505a1))) (q (q (w 0xabc1db44d18b1a 0xede161891d0dd6 0x1634258838f05a1 0xb0c2c685790586) (w 0x2ac39e44ed853a 0xa7426845518d1e 0xb0c2c684ed0aa2 0x1f0443e44d1853a)) (q (w 0x16341a0857909db 0x12c38543418586 0x17cc493869d079a 0x19443648713062a) (w 0x11fc65086e90df2 0x15bc296853b0a6e 0x7840f3858d0682 0x1c5427680d88097)))) (q (q (q (w 0xa6c08c8ba28683 0xc244c784810792 0x1304262836b0706 0x67c291820508ba) (w 0x1cc4493869d0e52 0xf341a0852d0a8a 0x1b9439e85ff04c2 0x12c383868f0e2a)) (q (w 0xedc26881e103ce 0xf4685858d0306 0x18a428b86348097 0x8c429883c71516) (w 0x60e3be82af04f6 0x19fa0cfc7b50e0d 0xd064e086fd0a2a 0xf40258183033d))) (q (q (w 0x12c5ea80188097 0x12e68582c30b1a 0x604213839b0d3d 0x1dc42a086a5097e) (w 0x15e4258869b0cea 0x60e25882c30b1a 0x16340c180ab0d4d 0x1a5c33a829d0586)) (q (w 0x18ac5c489dc8157 0xede34a8aee8307 0x11fe2c688290c55 0x13061df830f0d3d) (w 0x1a9c13082bb08fd 0x1a8c2f387eb076e 0x2ac0f081e903ce 0xb0c15880190cea)))))))) (q (q (q (q (q (q (w 0x12c01e829d1a16 0x6428b86748157 0xf402580ab0562 0x1a6a055c5d70097) (w 0xede34b84b119e2 0x38c23fc27518a5 0x13b601e804b09a3 0xf3434d82bb0305)) (q (w 0xedc35484ed0d4e 0xf468580ab0032 0x1bf428787248307 0x320431a43b79022) (w 0x38c23f87c489db 0xf402581830156 0xf6c0658100807b 0x9ec6718cee8097))) (q (q (w 0xffc4ef815d0bde 0x1ba436186f70dda 0x12c4257887d0b6a 0xb0c2c685790157) (w 0xf450780f91a16 0x60e0ab86328197 0x15e416184b1116e 0x32c2c682c30ff2)) (q (w 0x32e01e8a0f1a16 0xb46151858d05a1 0x160434e81791019 0xb3c0e385ef0862) (w 0x1bb416881e103ce 0x1b0c33e86f7071e 0x12c4257887d0b6a 0x283c65a41c78586)))) (q (q (q (w 0x16061048bd08aa3 0x15422ccca0f0af1 0x342c01e80cb038e 0x1546273889c8197) (w 0x1ba433e86f30abe 0x15bc2588afb159a 0x194606c8d0a8baf 0x1dc436580770e21)) (q (w 0x175c32885490a86 0xf414080191a16 0xf3445540778196 0x2b3437a838f0abe) (w 0x175e06c858d0962 0x16344a083f9041d 0x124452e420f879a 0x1c44374820f0e1e))) (q (q (w 0x1dc43898315041f 0x1dc2eb85490a86 0xa0400c8d0b0196 0x11945524077807a) (w 0x12bc2da86ed01c6 0x1662065c2750962 0x342c06582c30b1a 0x4a065c077007a)) (q (w 0xa1c084890b188a 0x17bc12a88a3040a 0x29fc168815d04b6 0xa1e15186c301c6) (w 0x10c4142820517b9 0xa8c14382cf038a 0x1bd437b86ed079a 0x12c4257887d0dd2))))) (q (q (q (q (w 0x71650780e30586 0x16340658a0f0af2 0xa0400c8d0b0586 0x300a065c077007a) (w 0xa16566855f04da 0x1c42143c0e301b2 0xa1c2a485430ca6 0x844388428784ea)) (q (w 0x1c4c107825b04aa 0x3642a485430ee2 0x32c0718285050e 0xa0400c8d0b00ee) (w 0x7140e34077807a 0xffc38640ab8156 0x2ac2bc40cb8e62 0xb0c2c682bd141e))) (q (q (w 0xa0400c80f91a16 0xe6a055c077007a 0x139c4e841c5884e 0x25cc37981c7884e) (w 0x1194494806114e2 0x21f4566856f0502 0x12bc37686c30b6a 0x2a7c319420f8962)) (q (w 0x83c37a83cd0576 0xa0400c84b10dd2 0x109c1cd870a841f 0x1a0438884bf0302) (w 0x15242a187710dd2 0x13441408d0b0ca2 0x342c10782810032 0xa1e11084de850b)))) (q (q (q (w 0x12445388431101d 0x150c3b8870f0e22 0x7840f480d90a92 0xa14685820f0502) (w 0xaf601e80770156 0x402167c2c3083d 0xb3c13680e3045e 0x18da167c29d0312)) (q (w 0x1c3c26781570576 0x1ba438983cd059e 0xaf406c85490ee2 0x1dc055820f050a) (w 0x3e4685858d0032 0x266a03bc03d0502 0xd0441b85e516d2 0x36626880ab8a2e))) (q (q (w 0x269c2958aab09b9 0x9d42788c6f0b4a 0x1a24399872301c6 0x2ed45d683b6841f) (w 0x1c5c0f58a3e850b 0x125c5778301001e 0x3640558275050a 0x143c2898517041e)) (q (w 0x32bc086864281b3 0x15720f5c3f90816 0xcdc27b81eb03ca 0x165c42e41e58dea) (w 0x1c4c0f2872f151e 0x5e43f5830909ee 0x6cc37087350bfa 0xa0416180d90eee)))))) (q (q (q (q (w 0x79c0f481e10a12 0x290c45d845281b3 0xedc21b8a0d08ca 0x654005823c83cb) (w 0x238a0f5c27504ae 0x228c53385331176 0x9540f281eb08ca 0x25720f5c0e304ea)) (q (w 0x83e17a800f05e2 0x124c34e8bb50be9 0x38c0f5820f0652 0x1cca055c5130156) (w 0xb0c05586890742 0x7a40f0850f0a2e 0xa0400c80d903ce 0x1634685803d00ee))) (q (q (w 0x8fc2ed40ab81f2 0x4240a4890b00fe 0x1c4c0d28337195e 0x2f720f4c0e30dea) (w 0x7a439784310422 0x1c4c2fe80e307fe 0x1df43d687770366 0x79c284856d0156)) (q (w 0x1dc140801901b2 0x3e42c68d0b007a 0x36613d8c6e8157 0x144c28b8837120e) (w 0x16bc26e41e98966 0x269c2d28a671556 0x79613a81e509e2 0x17ea0f5c211076d)))) (q (q (q (w 0x7ac03089290702 0xca424882550a1e 0x38c13a81e5041e 0x1e6c21d89f680c3) (w 0xc0c030808902ba 0x5fc0f2820f0652 0x7a4071827504ae 0x15cc14082c30b1a)) (q (w 0xf6c564819880c3 0xa1a0f2c4f10b4a 0x69419b81e51592 0x19f427881810d0e) (w 0x15cc1a088370d02 0x1cb20f2c5170ada 0x304427641e984ca 0x125423f85630876))) (q (q (w 0xb34161858d0662 0x1b7413a8257076e 0x7a6071857303d2 0x2de4555844d09b9) (w 0x13c44d38c6f0b4a 0x38c13a825703d2 0x186287806103ca 0x9ec0f2c4f514cd)) (q (w 0x20d20f4c8370682 0x20fc34384311166 0xa8c1ff81e90d12 0xd040cf88370d02) (w 0x7a628b856d0b1a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,205517995937372217347250667526),(10,102816552321087),(11,12483739734),(12,12886425686),(13,807170154837630486127003123784),(14,11677450286),(15,807172572689278726433099333704),(16,12685074598),(22,127008760971407),(27,106115422879904),(30,864786796234940474),(34,105565330817087),(36,139104530219191),(37,75263491412736369298186390),(38,119309226336310),(39,1139543212648169648),(42,112163810410637),(44,96768768655499),(45,129207784038539),(47,129207784136843),(48,344407131074893988625244526368504573984815),(50,1099011912359174291),(51,1121528814205796553),(57,516155),(59,864786796235374657),(70,1135012671428460607),(79,527418073891008798754985894024),(82,864791193677455376),(83,8892326058356624605360),(84,1085497268072161446),(85,864786796234940465),(88,1139544862251368636),(98,544999330814558233),(101,138554169442397),(107,31073949968330192266533027456632610854),(108,1139547611231748249),(109,138551351525462),(121,9002956969457071571008),(122,4243165518152532975645),(124,105564794527897),(133,562985691508981786),(137,71031291813405978875093145),(158,1117024664487215270),(166,9335133471323024908448),(169,4722659249284238778385),(185,72844311567401956903420048),(186,1094499511604994134),(188,1085494517279621265),(189,9335174031211019157688),(190,16980476089),(192,1139547611231772903),(193,85767141990433),(195,139101174423728),(196,1139547061341741273),(204,134156727894228),(205,127008761258150),(207,138550679928951),(208,8966171565502290649262),(209,9335174031211019190460),(211,8596759265629327753272),(212,9150404786069051392062),(217,16644980855),(222,106115490013344),(224,616559731316978798217061130288),(226,68610599010745017442951215),(227,74055081822709534530691159),(231,30409133081966396258690910418658131982),(241,1139547611097522359),(242,1121529914053157048),(244,623997042147406628215329398843),(246,1139547611030438076),(247,842269899086766219),(248,1121528813870317752),(259,139104396075193),(261,8523265060698026549423),(284,1094503917570801798),(296,57128534202857056627769488),(302,689133765914607694),(306,453134416945752442679775854639),(308,174245343525656219763395274271629877829638),(321,1085484072456175761),(324,4058639516323945988113),(335,626470506366937841476809498769),(351,76166901946222505878020175),(354,128103306305670),(355,7158165463547801387146),(358,1121523314298642585),(362,9335174007568431808669),(364,4612167953619255418909),(381,14794739153262386675778),(383,4612217505311932145726),(393,194621209362531),(395,15436677319),(396,13423403142),(397,12953518237),(401,480376352582726368486849978513),(403,549489187821428762),(410,12953510045),(412,1040455770549117063),(413,13691871370),(414,576529477887721504),(415,139100704473174),(416,15436529783),(419,129207784546474),(423,53198639723788536736989320),(426,138554573168781),(432,15906709713),(434,132504104624303),(453,1094503917638443208),(455,1116992768381034553),(456,544992733744791577),(458,16242082003),(459,14228807826),(460,16242073746),(461,33249260510082084012220463),(462,16308953241),(463,26587602579229482468186951385163882534),(465,1139544311220076727),(468,9335115480015736209596),(475,16242229367),(484,66526628208720),(485,8154420235271450837128),(492,102265320087638),(497,16644776088),(498,106115489857689),(504,4612181464420016701495),(514,14564352151),(515,792729752825897095),(521,16913244316),(522,62128312811537),(533,194620672491619),(534,129204361674891),(535,1089999768187617414),(537,136902151200928),(538,16242229475),(539,16242262243),(541,1139532215182966941),(542,75264524651099022461124785),(546,8523269561548874842287),(547,35667370430758768689668134),(549,133603280773290),(551,128106460790951),(552,7084391993652456505407),(560,1139516821147566234),(561,106115422896285),(563,133056611369071),(567,76171477306280015973630128),(570,21270183535852147602737922894746837074),(580,1058470170803527855),(583,562985691509096496),(603,1135012665119735840),(606,8597218681173656813710),(607,139104933011682),(608,569508637475714972707143147578),(612,1135040155125456982),(613,292189214594698442590441103382),(618,102816351076506),(620,136905506840755),(621,105561505882176),(625,846779546229465235),(626,133605830836370),(629,770182610516664346),(630,133051376918556),(631,1116981224045748279),(637,544986138285695008),(638,9335043381186522202265),(653,1139544312159985847),(654,9335137998014611202235),(662,16913416315),(679,4612235521361185693788),(680,606627495841284146276619214903),(684,4722929494947621216273),(704,302093037140503958386337341495),(709,508942495779250208),(711,14351864145614343323654),(712,8892389116999019921579),(713,76473708774667528610775072),(714,14942159955973048975366),(717,138555109081181),(718,76170812696489732319338510),(719,127008760971415),(720,12064621030353373036610),(721,3187043),(722,1139547611231617208),(723,549504033309245502),(724,819723857564188704),(725,132504641470601),(726,563014831990071358),(727,15705358563),(728,2028466291749516060052333485178886),(729,3187015),(730,16107036719),(731,508963388580814922),(732,2292159898610926742703634253226018),(733,121510599155912),(734,121509726724252),(735,12550750362),(736,124804368777350),(737,1035908187906162790),(738,1089951383434608754),(740,85771571175457),(741,1094498966815842487),(742,133605831155925),(743,1134992876594987040),(744,1080944184179867760),(746,1427417854162581457445396562946634865632149570),(748,702641815480746012),(749,1116972981198831736),(750,1053922586415644778),(758,657604719695413264),(803,1035931830493569198),(804,136905506881689),(807,842273747578863766),(819,463045192032726535539801505838),(833,563010982424281168),(846,1085496716571312273),(911,720660613043462279),(927,139104597278905),(928,62127709175878),(929,15435964527),(930,121510599205058),(931,35667370430758769427931215),(932,131956831797359),(933,38688024583651682209234961),(934,35667370426252419142180911),(935,4501523517975896219677),(936,36876591447820373215297586),(937,7121289990348647784615),(938,4722897968104921874491),(939,4722915986902954598462),(940,544971292731129894),(941,4722911482203211235383),(942,6862733774409936920593),(943,1058448728514674830),(944,33249260347934903160397866),(945,414381198463688733),(946,38689795484596856347287584),(947,131951865233501),(948,6973621448971180490896),(949,576509136183959569),(950,4353697344013394558998),(951,105565599940671),(952,15704998011),(953,102266795728959),(954,15436030071),(955,16644882551),(956,16913350779),(957,136351656632407),(958,16644489335),(960,102266258858047),(961,76171476923422913241735200),(962,4501500997777259741239),(963,8965991420966902775942),(964,109962371203209),(965,4243161012903638130713),(966,3800425643785434161174),(967,1139543212648366288),(968,1139547611231568050),(969,1139543212648317130),(970,851266649557827642),(971,80273610948694),(972,106115422748829),(974,138550948356154),(976,80273610948698),(977,1134987379708313724),(978,864771402066083904),(979,837749804301860922),(980,837755852756664378),(981,64877025058838),(982,138555109113975),(983,105565331054656),(984,819735405792378934),(985,1116998272918667321),(987,1040432131183337622),(988,136351656386614),(989,1121496924475826326),(990,12550791307),(991,106115556360250),(993,14315123807345938333762),(994,136351925067834),(995,1139516821147631770),(996,103366643826827),(997,78624410157102),(998,102814740168794),(999,105565331505215),(1000,1121515067021918378),(1001,1062978718233223343),(1002,1117025761380720704),(1003,1116998272918937664),(1004,133053792837696),(1005,1085473625686343855),(1006,1139547611231699122),(1007,1094504467595583658),(1008,9298280537558256320614),(1009,4501523518525920698394),(1010,8670843516337842946223),(1011,1139547611231748312),(1012,1121524407836917846),(1014,16644571265),(1015,136351656714294),(1016,1121529914053157080),(1017,4612167954171159003215),(1018,4612194984015260246045),(1019,1040432130981970062),(1020,1134992872366907451),(1022,8929061886975671803965),(1023,1089976668779077696),(1024,105564794118208),(1025,15503745190),(1026,783706608773414958),(1027,15435948118),(1028,80273610948686),(1029,136354877939814),(1031,1117025214578606256),(1033,16644964481),(1034,102816686727315),(1035,842274297670213779),(1036,132505715417264),(1037,1135039060446134318),(1038,138554573168849),(1039,9335174026809885286553),(1040,4611978786491785805853),(1041,50583440990240),(1042,517946946456313882),(1043,6494024117452704669832),(1045,102265051635847),(1046,4722911483303528161305),(1047,12550873242),(1048,35667554709024130031992854),(1049,576529479565533244),(1050,136905574211810),(1051,133053121749079),(1052,55616491349509745386061958),(1053,1139543212648005808),(1054,106664910053514),(1055,563012083009683516),(1056,128655075270710),(1058,571996609764109536384279568406),(1060,1116998270905163831),(1062,9150422825756194070571),(1063,576511335744118801),(1064,4722911482202070376473),(1065,1085497266260017296),(1066,133603280773274),(1067,38690090632502035633012768),(1068,1139543212648317098),(1069,35667554709024130099240998),(1072,1116999922856960055),(1073,36876591447815424003498039),(1074,139100838338653),(1075,16980476124),(1076,788221204657979531),(1077,75264635363083714307678358),(1078,1085497268072218825),(1079,6973445756352802979872),(1080,9298253512661957206095),(1081,1135040155125456974),(1082,8596759265629327523896),(1083,1139544860908855483),(1084,129205167055002),(1086,15704383535),(1087,864786796167815192),(1088,5571448169104866164774),(1089,7084252354570109820987),(1090,995414828352340162),(1091,9150670557827942711496),(1092,8744306190573187448874),(1093,977397681063780546),(1094,37783433413511580656353362),(1095,15435948079),(1096,16712007896),(1097,8670811983992216232071),(1098,1058470169796796554),(1099,15571148995),(1100,70424282919606135317520431),(1102,302093037177474007727421743159),(1103,9187577558973267247304),(1104,8633923006042299809963),(1106,8486326530506415587462),(1107,684627416971264024),(1108,106115221422129),(1110,12953452704),(1111,1094477526070509718),(1112,1094477526070542490),(1114,16644776141),(1116,16913006721),(1117,14564253830),(1118,134156727894237),(1119,1134992876594921504),(1120,576511335677034521),(1121,553993337540182041),(1122,563017029738184778),(1123,131949650640955),(1124,1094498968359362743),(1125,101167351906451),(1126,16107036779),(1127,544997684231471129),(1128,127007620407462),(1129,1139547611298758872),(1130,4464404833902378024992),(1131,138554371817693),(1132,1080943083996807200),(1133,864770297587687439),(1134,563012083009675324),(1135,100063276326966),(1136,8633652754326502228015),(1138,62871485144761566481203340),(1139,1121528813870252208),(1140,869297544769020057),(1141,36876296263881448235851818),(1142,16443203754),(1143,563012081130143773),(1144,531472589483597849),(1145,68725584248858),(1146,4722915986900672561199),(1147,16309305554),(1148,136905506963639),(1149,4243215057748501389391),(1150,4353895520541424082966),(1151,292768064666533913),(1152,1094478076094898330),(1153,4353827965996116664345),(1154,562985691509096473),(1156,693638465322098830),(1157,693638465322098827),(1158,680108420825276486),(1159,4464643538427195088921),(1160,75264635363083714307678375),(1161,139101174431901),(1162,495439394686246926),(1163,562985691509047338),(1164,68725584363552),(1165,4722929497701635285054),(1167,1058442681200525451),(1168,576510785988329501),(1169,576529477686001693),(1170,136905506832567),(1172,1121528814205984976),(1173,3948067152569081397327),(1174,4612095880082298912797),(1175,576509136116908049),(1176,576511335744413721),(1177,128102769434758),(1178,1121530462130856089),(1179,6825871834553210798184),(1181,515044718053493116103726055562),(1182,1139547611231781084),(1183,1035929081647349934),(1185,133606435250386),(1186,3948013102774872154138),(1187,136905506832571),(1188,136903694917816),(1189,9187564044322335940742),(1190,50583440990233),(1191,74962367014719950362837190),(1192,7545363418564829420328417107804242),(1193,563014832191529022),(1194,136905506881729),(1195,116009685147786),(1196,950360688727310483),(1197,1044962122311205058),(1198,8670987639222433071242),(1200,508957339655839761),(1201,9150666051479267770566),(1202,1121530463808970968),(1203,47833453879321),(1204,8523413684433464967302),(1205,56523739179593322934091839),(1206,4612194984015327404061),(1207,35737819283481),(1208,101167352135815),(1209,76473745668182069678317762),(1210,1121530462130938039),(1211,4722915982503162921015),(1212,506398982832490800655398712689931854708818),(1213,576523981403512894),(1214,4722897968105995853886),(1215,4501487489728901693519),(1216,1085489020191482032),(1217,128654538793115),(1218,8633918497494601515146),(1219,562985691509030944),(1220,4501487489178541875226),(1221,4353827965996921970713),(1222,4722929497701635416126),(1223,133605831123122),(1224,4722897966455654572094),(1225,4722915986902551748670),(1226,1094477526137757862),(1227,544971293200973849),(1228,103366643826845),(1230,124806851911818),(1231,16107307089),(1232,47834259185689),(1233,596758433233332586776451547168),(1234,105564793913407),(1235,133603012305043),(1236,75264635322574957228515506),(1237,9335151513212546416811),(1239,1135007169910759478),(1240,4722897970854976249918),(1241,824254399454986286),(1243,4722915986902954401854),(1244,3948013102774872055822),(1245,7158129430352400441490),(1246,4464621029226359300121),(1247,68724845707293),(1248,126456051982423),(1249,4722897970854976380990),(1250,6040461329),(1251,4722929482856147451921),(1252,481935193277063238),(1253,8855306451275415290000),(1254,75264192600716640590872729),(1255,1094478076094898346),(1256,36876591452328370553708631),(1257,9187564043226314244290),(1258,4501523517975896342554),(1259,517964540790063178),(1260,1062978719844114637),(1261,1085473625417711761),(1262,50583440990237),(1264,62128581632032),(1265,136905506881719),(1266,132506990485680),(1267,16980475997),(1268,1085463728873414798),(1269,1121530462466408600),(1270,3948013104425213616154),(1271,136355079987412),(1272,134702725046426),(1273,563016481593065532),(1274,1085473625686147217),(1275,139104396075228),(1276,100617260572822),(1277,1116992773347090489),(1278,1094504467595583690),(1279,35667370358692378021806087),(1280,576525631207882811),(1281,869298094524833937),(1282,1121502422705299632),(1283,1044962122311057582),(1284,1139544862318362829),(1285,12282282134),(1286,15503646855),(1287,16912441403),(1288,139102986404025),(1289,1044962122311344322),(1290,1121515617918664857),(1291,1121502421899804825),(1292,136905372664009),(1293,139104932921527),(1294,139104597278907),(1295,139104932823227),(1296,136905372786904),(1297,1121502422705299616),(1298,842273746773524627),(1299,68725718564893),(1300,103366643867802),(1301,102816619405466),(1302,1139543212648169577),(1303,106115489988765),(1304,100617260572735),(1305,1094477525197996179),(1306,851249056633938012),(1307,139104932790425),(1308,896317493198766215),(1309,14564253847),(1310,87970997714971),(1312,1094477526137757831),(1314,6604483882421463040082),(1315,4353949565386287144982),(1317,4353954082180255375410),(1318,139101174431904),(1319,139104932790456),(1320,139104932823228),(1321,8929021365024385925136),(1322,4501523518525920698442),(1323,139104932954300),(1324,139104530170044),(1325,136902151209136),(1326,139104530301116),(1327,72846340916443688849703106),(1329,76473745654662473696542925),(1330,136904768463032),(1331,1121530463808970936),(1332,76473450376141908490027165),(1333,106115490054301),(1335,8375353294700285845542),(1336,1062978719843827886),(1337,136355549880537),(1338,576522880884670481),(1339,128655075172406),(1340,1121515067424571552),(1341,50583440973856),(1342,95663484682265),(1344,846779546028163211),(1345,819741454247182390),(1347,576508586428203033),(1349,68725382848541),(1350,4243161012353009967130),(1352,4280162600086766542898),(1353,1058448728716075162),(1354,563016479981961241),(1355,873790147065430154),(1357,1058448728715903115),(1358,842274297670328455),(1361,103916399575194),(1362,1121523862913605782),(1363,1058449279075868826),(1364,72846377854976078946623630),(1365,14564352146),(1366,139104597278899),(1367,8633913992245169733770),(1368,1085463728604979342),(1369,129207784259722),(1370,12953297049),(1371,1094478076094660755),(1372,1053945679448522926),(1373,136905506963643),(1374,106115221553297),(1375,103366643761299),(1376,517963990832963606),(1377,562998336161054749),(1378,4501487489728901668890),(1381,1121528264047395016),(1382,139104126623791),(1383,8596714223584733315110),(1384,36876296263881447094837295),(1385,453136230334535913870138818642),(1386,1094503364929478830),(1387,1139547611231649980),(1388,6899906535768877908119),(1389,58639839069350577686372486),(1390,35667554925223303646330918),(1391,8633913992245169840270),(1392,105565330784319),(1393,1040432681274695830),(1394,3549842628615114374820126641283122),(1395,83568924041249),(1396,6272586602631016144947),(1397,1040450824424702118),(1398,5030513005691547397458282919886880),(1400,1139544860371943580),(1402,4169256924873861890073),(1403,292187098568775833105761493039),(1404,4501415414540529975325),(1407,100615448510550),(1408,100065759912075),(1409,873799495061913738),(1411,56524034363536096271450254),(1412,68725382955040),(1413,138544371318816),(1414,864776894657339417),(1415,62128313196576),(1416,864759853837975584),(1417,12214788186),(1418,102266795933759),(1419,102816149790859),(1420,414374600655503377),(1421,96768768688283),(1422,103366643761291),(1423,842261101517365390),(1424,7158183480145401471146),(1425,36876591452328370083913778),(1426,133605830893746),(1427,864787345521631296),(1428,138554371817681),(1429,1135039612953886896),(1430,864749957629435968),(1431,873794544776372362),(1432,106664373141647),(1433,302092130261712345671345496106),(1434,105561237168192),(1435,16309305529),(1436,8929088879434633240640),(1437,3800470679781707866150),(1438,10470006877),(1439,864793943195304000),(1440,12550873258),(1441,7158129430351393734795),(1442,576511335140163601),(1443,1135033558256771143),(1444,58033752580306763877187616),(1446,127008760971398),(1447,127008760971335),(1448,14832787602),(1449,1094503917638443174),(1450,1035933472713662528),(1451,102816686727329),(1452,4243161012352271491098),(1453,792729752423284875),(1454,1116976279062282272),(1456,103366643826849),(1457,12550873249),(1458,1099011914573693074),(1461,16106790929),(1462,138548934844507),(1463,134705946517679),(1465,12416393279),(1466,1049405239536902200),(1467,1139547609755197624),(1468,1121530463741853880),(1469,136349643128921),(1470,7084333430913241235519),(1471,4169459600052776476686),(1472,396360202146021393),(1473,101717107851414),(1474,1135039063265132714),(1475,105565600006207),(1476,837755298839748666),(1477,66528036986897),(1479,117112015749264),(1480,96217066496016),(1481,409875948830457885),(1482,1121531011081502914),(1483,1053944579198673062),(1484,1139516821147680944),(1485,138548129538064),(1486,1035933479626129471),(1487,58034195302163983754592288),(1488,100067235807295),(1489,16912711773),(1490,292768064398032928),(1491,562998336161030169),(1492,133049296576598),(1493,100067235774527),(1495,121504625524768),(1496,8486321992267675230262),(1497,819750799357239312),(1498,1121528814205984944),(1499,106115422748825),(1500,136902151110816),(1501,76473561182700542774075563),(1502,96768768688143),(1503,864791194482761756),(1504,139104932954299),(1505,1139516821147566240),(1506,139100771729578),(1508,3948067152569081389073),(1509,56825417187140972093505674),(1510,1139544862318485692),(1511,3357699269219483623449),(1513,4929066279031579971573345310703642),(1515,38690127625078721172922415),(1516,4722915986902954262575),(1517,74962256293718161576345774),(1519,139104060145757),(1520,16913465473),(1521,103366643630227),(1522,9150404799260976144438),(1523,1121523865061171383),(1524,1040432681274720431),(1525,136349643120727),(1526,10201538649),(1527,16644243545),(1528,12617998483),(1529,7969817686545534206015),(1530,7969822190145430036616),(1531,50033282474013),(1532,9150287688078612643899),(1533,10201276494),(1534,134702523932838),(1535,1053925882802675799),(1536,1089954680358510679),(1538,134702523932833),(1539,102816686727318),(1540,127555698098265),(1541,1139545409590984898),(1542,292188609947429303471884066854),(1545,75263159416379038799962248),(1546,84122774093878),(1547,14564303000),(1548,517963990832963654),(1549,563016481593212990),(1550,549504033309188158),(1551,4612235521359776063548),(1552,4058765635258407272490),(1554,66526359715872),(1556,596758433233301061579059953696),(1557,129758144512204),(1558,4501487493027436552234),(1559,134703127953584),(1560,100617059221639),(1561,37783433413509929845137437),(1562,138548129792081),(1563,85771571306524),(1564,576527278931632160),(1565,139100771729562),(1566,106115490046128),(1567,1139516271525101596),(1568,819743103312715800),(1569,824242304827080728),(1570,12349530259),(1571,50583441113151),(1572,58032682556558299552669760),(1573,14027415690),(1574,8633913992795529527434),(1575,83570467921944),(1576,1094498966211616915),(1577,103916198355094),(1578,133602945056915),(1579,73449327915567977048694848),(1580,106115490046112),(1581,139101174423712),(1582,139101174423697),(1583,828762948696924295),(1584,103916131205270),(1585,549472143847800858),(1586,139104932995265),(1587,107212182732886),(1588,12483674158),(1589,9187564043226314096814),(1590,569508637365048019613859307578),(1591,1139547611231748280),(1592,3984978655114472939567),(1593,3947882487940049616922),(1594,102266795712559),(1595,1139516821147631786),(1596,1139544861982597307),(1597,128655343706227),(1598,1089997561647743031),(1599,4243030392569445408790),(1601,83572547657757),(1602,517946396499173414),(1603,8633913966403424993342),(1604,8633913992795529732231),(1606,106115489988753),(1609,139104530219195),(1610,16443244673),(1611,7158165463547801428106),(1612,623985859804967667872587481233),(1613,576527830432464955),(1614,16241319991),(1615,869298093920878737),(1616,1990851),(1617,100066296184895),(1618,1099011913835569335),(1620,132502896590993),(1621,9150373284511226986587),(1623,414381198463688730),(1624,8255332438),(1625,8965959894120512241802),(1628,549472143847866410),(1629,76473745668157877469257792),(1630,4722659249834733010976),(1631,562985691509096480),(1633,4611978786491987329056),(1634,16242262139),(1635,7449960534),(1636,139104530170013),(1637,720662262310920334),(1638,292768064599359517),(1640,4501523500931586908186),(1641,126451287154774),(1642,16711688349),(1643,563016479982411808),(1644,15704383574),(1645,7449788463),(1647,4501523500931586908202),(1648,562982942729912346),(1650,828762947488784519),(1651,139100771770522),(1652,2028404386284037923464322595741730),(1653,4722915986901142323247),(1654,601709890642780653209114591366),(1658,6789122481387425939592),(1659,9150639005139001606187),(1662,977344347165614102),(1663,1035930730914758809),(1665,8966135534505979953305),(1666,9150449818766521778238),(1668,102816686727321),(1669,105564794462254),(1671,616566985905080864280528928921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076594 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ca40f5c2a3073d 0x7ac39d420f82fe 0xf6c226819883d7 0xc2211ec5310a5e) (w 0x6743728731068e 0x9941cf81c90546 0x8f426b84f30586 0x81410782cd03d6)) (q (w 0x9d412b825502fe 0x15cc03081e901c6 0x18628785130ada 0x1843be839d0365) (w 0xf414080190156 0xf603b80f91a16 0x343a030c1110b29 0x33944a5407788ca))) (q (q (w 0x10a41cd40ab98de 0x119406c843683d3 0xd0c44340d980ee 0x124461584830606) (w 0x83e2188c9283d7 0x82411fc50f0ea1 0x32ea132c545071a 0x1fb427887dd0446)) (q (w 0x25f445c82650d76 0x1aca132c6770d22 0x324c35d428592fa 0x99414288b903d2) (w 0x1ac433b86b50b5e 0x1adc35986af0f5e 0x186087806083d3 0x3662c480d90d71)))) (q (q (q (w 0x15e435688b90fda 0x196c35b854503d2 0x1acc40087af0f9e 0x1ebc2bc41e9807a) (w 0x29c2132c6b30a92 0x162435c8491038a 0x1f3c34882651172 0x1abc0f488010d62)) (q (w 0xf432d86770d6a 0x1ac45eb867684cb 0x71425f42878d5e 0x14ec2a086bf0d76) (w 0x1abc3588677050e 0x117c57b42878d66 0x1ae40e281ea857b 0x15e429d86bf057a))) (q (q (w 0x1ac433b82870d7a 0x1abc35a86b30f5e 0x22e440f87ec838b 0x1ab432d8265038a) (w 0x7a401e88010f9e 0x7ae3aa8690838b 0x1acc40087af0f9e 0x20043e7857884cb)) (q (w 0x25cc3c742878f5e 0x18b215ec4650922 0xf414342cd8f2a 0x1afc10786ba850f) (w 0x994143853b0a82 0x7140f4803d0d66 0x1dc0e382bc841f 0x16240c086b90d76))))) (q (q (q (q (w 0x83c2b288b90fda 0x1ebc35981e9038a 0x71601e86ad0d62 0x1afa0e3c5450d65) (w 0x1f5c2bc41e989b6 0x99627a852e841f 0x1aca143ca131399 0xc0c4a742bd8a82)) (q (w 0xb460bf8b4e859f 0x9541c68205047d 0x14fc07186b10d66 0x71413a803d062b) (w 0xcc63b785788653 0x1acc289821b0a8a 0x196c25786b11a06 0x9d419486bb073f))) (q (q (w 0x16bc35b86b5038a 0x31243584329807a 0xa121d0c6af166a 0x196c257839f16e6) (w 0x1af41d086bb0a0e 0x1adc35a81c50652 0x1aca194c5af007a 0x12bc286839f9362)) (q (w 0x1aec35a803d0cb6 0x86c0f543a1807a 0x1ac435982550a26 0x7ae13684af01c6) (w 0xe8220fca2d0885 0x196c0e286b503d6 0x10d402d41eb807a 0x95c015821b16fa)))) (q (q (q (w 0x205c071814904aa 0x7ac3b78b730226 0x44e0e280f90652 0x9d435a83150d75) (w 0xf408981c50fda 0x13c41ed819883d7 0x9d445c81eb0b4a 0x1adc08981c50fda)) (q (w 0x29c20f5c5af007a 0x10d218ac49119fe 0x38c12b83150156 0x1ae445c81eb04ea) (w 0x44c3f6803d0b12 0x1dba055c0f9038a 0x1f64071897d180e 0x1acc40081c504ea))) (q (q (w 0x3e601e86b7007a 0x95c07c84f10479 0x71413a80ab01c6 0x1aec52a86b081f3) (w 0x1adc35783370a8a 0x1ae2089c03d07fe 0x139c26b80770a9e 0x38c12a8257047a)) (q (w 0xffc2a282750d5a 0x3e435f81130d66 0x1adc05581c50d66 0x36445c4077807a) (w 0x2ac01e86ad00ee 0x366200862c80ef 0x15e407cc20d0edd 0x9d407182551002)))))) (q (q (q (q (q (w 0x1acc2a081c50fb2 0x23e2089c03d0d76 0x2ac08981eb8862 0x1ae203bc077038a) (w 0x1dc45c858903c6 0x1de01e81c50156 0x38c12a80f91385 0x196c25587ed038a)) (q (w 0x1dc35e86b10a12 0xf435b86bb007a 0x95410d833081f3 0x714359854501c6) (w 0x142432d84ab0fda 0xf403b86bd0d62 0x3e601e86b701f2 0x1ac428484ab0509))) (q (q (w 0x1af43f680f916e6 0xf432d86b700ee 0x20043f6839e81f3 0xf403b87d50d76) (w 0x14244008d048227 0xf403b86bd0d62 0x1dc28d81e880ef 0x2ac08981c5007a)) (q (w 0x2dcc684403d81f2 0x71401e876f00ef 0x2ae0b382e0807b 0x3e6288850d0d09) (w 0x3e607c8c7d0d15 0x3e4089c8e10039 0x1a942a3872c838b 0x33140e241e398f6)))) (q (q (q (w 0x1c0c29f86fe83d3 0xa162b288ea847b 0x16240d284290de2 0xc562c486a30e1e) (w 0xc54194c2ad0155 0x319439987230e56 0x1bd218ac58910fa 0x1c4c2148585050a)) (q (w 0x1ce41948585109a 0x161418a880b0e5e 0x7a400e887d007a 0x21f40f1857883d3) (w 0x9dc0f4428581f2 0x89c55c41e9807a 0x1cc218ac52f0462 0x7a40e285370a7e))) (q (q (w 0x59c45480d6838b 0x14e419b83f50212 0x19040c284090e22 0x1c94379872d0e76) (w 0xa1447481c50d16 0x3e400e887d007a 0x35e01e827703d2 0x1c5435481a51665)) (q (w 0x7145678314838b 0x1bdc39881850852 0x15fc34787290e76 0x9f42b280f910fa) (w 0xf40f480d717c2 0x10043b140d7803a 0x44e0f1811281f3 0x44e0898837002d))))) (q (q (q (q (w 0x7160b382ad07c9 0xaa40f1c16707c9 0x44e01e811303d3 0x1cc43958c650e5d) (w 0x1d9c3b186a2850b 0x3e432143158c7e 0x2ad418a8c650d4e 0xc5601e85850b12)) (q (w 0x1b945f087e1050d 0xa1e2bf85890882 0xcdc3788c650de9 0x162401e8287062a) (w 0xa1406b84370b0a 0x44c2c485850afe 0x31943874315807a 0x16142c482870e26))) (q (q (w 0x10dc06b8113062a 0x7141434315807a 0x10dc06b83150226 0xf341e140d7807a) (w 0x9dc5264113861e 0xa1e15b80b0838b 0xf418ac1670389 0x1cbc2a287128653)) (q (w 0xe7e01780fe8663 0xe8627a822309bd 0xb841d081e50b5d 0x8c426f43a184fa) (w 0x1c4a1fac22307cb 0x1cbc39e864305b2 0x1df464344438d4e 0xe8423fc01d10fa)))) (q (q (q (w 0xf40b3803d01ae 0x2f840b383a0899f 0xca406b803d099e 0x3f404881488743) (w 0xf6c1cb84050176 0x8bc4e5853109c2 0x285c06b84f50446 0xe8401e827d05c2)) (q (w 0x16242bf87368123 0x133c048847e899f 0x1caa048c3290742 0x22fa23fc6a3034a) (w 0x5c4268c99f099e 0xe84048814b02da 0x2b52048c329007a 0x24406b803d0552))) (q (q (w 0x13e41d185608123 0x5b60b889da81af 0x9c4194c16705c9 0x9421d0c03d0122) (w 0xe840b682db01c6 0x2ac01e809104e2 0x94601e809104e2 0xe8617080e318a5)) (q (w 0xf4048827102e2 0x9c40b389ca82e3 0x9440b8803d0122 0x5c60f4803c8123) (w 0x54128cc7518d1 0xe8226bc1670747 0x135c5b984db82ce 0x17ea048c03d0122))))))) (q (q (q (q (q (q (w 0x15fc0868cd117a6 0x17fc2f085f3141e 0x18da279c5e70bca 0xfc6322862907e2) (w 0x13de3bd8a670681 0x15fc5f08a670b39 0x1d41f881550846 0x5c5d1801d06e6)) (q (w 0x1ba42d686f687e3 0x13dc5d184f307e2 0xf3437a43f1802e 0x1bb40aa8a671612) (w 0x12bc37b86330bde 0x5c00e83f10962 0x293455a82310446 0x5b4170829d09ae))) (q (q (w 0x293401e416d807a 0x18fc28b8c1c87e3 0x43413444f38c52 0x195438e873d0e26) (w 0x10741e383cd0a62 0x10c41fa4269941e 0x1c3a27bc8370682 0x9a41ad83710ec6)) (q (w 0x1c4a134c4cf00f2 0xf341dc853117ee 0xd6e20e8367078e 0x1b5c3878ce91259) (w 0xdc439b86890e32 0x72c0e6817706b6 0x133c50784f304d2 0x1a8c17f869a82ef)))) (q (q (q (w 0x1ba20bbc1770d52 0x13dc0bb86f71236 0x16d455a82311746 0x1e720bbc017099e) (w 0x5dc04841cd941e 0x7417281e105c2 0xfc40b6803d09ae 0x1cea048c03d02ce)) (q (w 0x1a920b6c5430a7a 0x5b60b686a90a6e 0x5c401e82770121 0x5c613884da8123) (w 0x2420bbc5090de9 0x2c201ec03d02e2 0x27ac2b0409189f2 0x15042a486a484d3))) (q (q (w 0x1a6c2a1871085ff 0x152430442ff85fe 0x464417435b8c2a 0x18542a0861e86cf) (w 0x1a042a4867487e3 0x13ce0d9857889b7 0x13de30883d70de9 0x1a9a295c5451589)) (q (w 0xf5c2ef454387ae 0x108c27b83730bfa 0x9bc527455d8842 0x89c63285928b2b) (w 0x4fc0b4825503fe 0x9ac15b8c3d05c2 0x17c22c9c1bf007a 0x1d522cbc61302b2))))) (q (q (q (q (w 0x5642f045998a12 0x316a2cecc830c02 0x26c22c9c5930296 0x1af22ebc6bb0fb2) (w 0xd9c13786910b32 0x6fc2ccc6b31002 0x1acc5cf85930d62 0x6fc01e860b079e)) (q (w 0x1ac22ffc5930d62 0x17fc0a8862d0b32 0x164c0df803d0c16 0x1acc06b85d68b33) (w 0x175e15d8b9e81af 0x35c2eb8151187d 0xf3c35988010b32 0x1ac40df803d0c16))) (q (q (w 0x46451540d78b26 0x1acc5cf876f0b33 0x1ac401e860b079e 0x5442cc862c8baf) (w 0x1dbc01e860b0bae 0x35e0df859301ae 0xf5e31183d70e79 0x1bda2a1c5430c11)) (q (w 0x30d22c9c6330812 0x175e212842107fe 0x25d45f382270879 0x844218893e887b) (w 0xffc1eb45ff91f2 0xf3c383455d8aba 0x15742eb46518c46 0x1804477861c8abb)))) (q (q (q (w 0x1c045d189e08baf 0x175e32885d7079e 0x1b9a329c2730635 0x299c323417782ee) (w 0xa74139855309ce 0x173e19a85ce8aa7 0x281232ac3cf0c31 0xf1c328843d0aa6)) (q (w 0x6fc01e81cd0b9e 0xb8221ec3351746 0x83412a82a9027e 0xf45ae8273087a) (w 0x10f619a8ba3037e 0x154e38985090df1 0x1bae32185090c69 0xb6631a82d90dfd))) (q (q (w 0x1c5e4f18aab1249 0xf42e785d717f5 0x10f621e8335037e 0x1f14221850905b1) (w 0x187a16cc5530f5a 0x13b40a886130a1e 0x31142da87170af2 0x194c172859d03f2)) (q (w 0x52c0df803d04e6 0xb62221c1cd087a 0x88c49f83f50862 0x6fc21e814b05c2) (w 0x11fc1e085a685b3 0x10c41c482d90392 0x2fbc0e683f509c2 0x7e42da823103c2)))))) (q (q (q (q (q (w 0x6fc49f803d0b3a 0x954069802102fe 0x52c17082e50446 0x54431941c9887a) (w 0x72427942d98c22 0xc6c2ce81f90b6a 0x73421e814b05ca 0x7260df803d0886)) (q (w 0x110e30e81510c7d 0xa620e4c26b0391 0x52c62c44ed8232 0x72621e81c90552) (w 0x3162279cb5705c1 0x54431585a7856a 0x13ca2e7c14b0c12 0x173c279c2a904d6))) (q (q (w 0x1cc0df803d087a 0x311438b41c98392 0x1f6428486bd04de 0x14f43b78579087b) (w 0x36c35f88010d22 0x36e0df80d70392 0x166431681511621 0x182c35883cf0d7e)) (q (w 0x35c0e480db007a 0xae450140d7837e 0x7260b783d881b7 0xf6637983730bf5) (w 0x173e35481a50e61 0x141639985050e69 0x175e34b85490dd1 0x1a6a329c8c70d45)))) (q (q (q (w 0xdc430847179712 0x37e06f88ca8e33 0x1c0238ec4010e21 0x1bfa39bc61d079e) (w 0x144c31a475197fe 0xf3c34c47558c76 0xf3c31a477f8c12 0x64458147958c02)) (q (w 0x10244f9479b8026 0x28419580428f3b 0xb2c06b409b8136 0x17f403a86f48657) (w 0x1eb60718c428f3f 0x6226bc4d70f9d 0x1cc14541c98392 0x1ed6039892c8517))) (q (q (w 0x31ca3e0c00f18cd 0x57c66547d580e6 0x1f762a28c2c8faf 0x138a3f5c26f1549) (w 0xb0c3a544e3816a 0xe6e256839a8e97 0x2bda3fdc5411139 0x15042c0480d895a)) (q (w 0x20462c285208b03 0xc8a40bc2c110ad 0x141c291432382ca 0x8fe29f823e903f) (w 0x31fa3e0c0110f81 0x15fc419482980e6 0x1fee28b87fa9067 0x1602406c5131019))))) (q (q (q (q (w 0x1cc66645818a2e 0x205e2c38816906f 0x2e3a421c0d31581 0x30643624847860a) (w 0x178236dc2e70db6 0x1822425c5f30802 0x30f2426c5e702b2 0x11d242bc2b703fe)) (q (w 0xc3c34b44758a6e 0xbcc26e45378d3e 0x2176086864489bb 0x217e34d84030c55) (w 0xf0c560830f0e15 0x1eae3d586c490f7 0x221e31d810d0e15 0x1a6244dc2190025))) (q (q (w 0x12b4378489d879a 0x31a23a1c7430e46 0x200c22248a38552 0x334c37f48a9831a) (w 0x11be237880e9157 0x102459c4ad0ded 0x228c62c45ab8b56 0x22de0fa88ac9147)) (q (w 0x2c3c34b48a39146 0x231e1ff870a917f 0x1bb2465c27105c9 0x22cc39448e18952) (w 0x1a7c2a4870a9167 0x23a60ce8cb891c7 0x241e39a83cd0e01 0x1c4a44ec89d0d4d)))) (q (q (q (w 0x834129491d8802 0x247a496c18d124f 0x5642f4407d80fa 0x24fe13388109273) (w 0x2506593815d1721 0x1822419c2a31065 0x19b24a5c69102b6 0x2722336c6b90586)) (q (w 0x654512494f86e2 0x257e5ac862c832b 0x18520e3c1c70d6d 0x226c14b49739582) (w 0x1bcc2a086e892eb 0x47c08c85d892fb 0x47c2e8499b8242 0x24e430549ad8242))) (q (q (w 0x1e9c2a487a09273 0x270e2a486b2936b 0x1aca4e4c2050515 0x272e348862d17ee) (w 0xa6a4e6c16b0259 0xb5a4edc1ad0432 0x1a4225ac425096a 0x36435949c39386)) (q (w 0x12d625a857881b3 0x1adc35989890d5d 0x277e01f809c9313 0x280e35385490e25) (w 0x281608f81210bb5 0x25d2507c9190d51 0x12b434b49759502 0x2f44ac4a2b8d3e)))))))) (q (q (q (q (q (q (q (w 0x25661138aac817b 0x1aba516c2a118c5 0x23843904a3f96aa 0x290e5d4870691c3) (w 0x238425384ad0ddd 0x27164e285f291c3 0x177a05cc0b918a1 0x272a524c15d02b6)) (q (w 0x272e35d86b3071a 0xc22530c1570bb1 0x5542f44a6d874a 0x1cf253fc5c90c5a) (w 0x99c3a54a819232 0x2a260d5829a950b 0x2be2547c4651425 0x3544144a99853a))) (q (q (w 0x2a862488c2a953f 0x2a96304814f0c55 0x1c52556c8490ced 0x2b1639886f70a56) (w 0x1caa42ec85d0e29 0x1afa563c8cd0946 0x18b435986b70fea 0x5742f747f58d72)) (q (w 0x5743594ac98d5e 0x5742fb4acf8be6 0x18540a7863695ab 0x2b9e57386b295df) (w 0x2bce35b815b0c35 0x103a57bc2631089 0x1ada57cc303060a 0x1ba257dc6af0952)))) (q (q (q (w 0x260257ec70d0952 0x12b435a49818696 0x12b43854b058d5e 0x2b1c3774b098dd2) (w 0xdc438748cd919a 0x2fdc3194ac78dd2 0x5e60fb81789623 0x32f24f2c49113c9)) (q (w 0xc0c2de4b338542 0x1acc0ab86368b7b 0x16242c686b89697 0x24e65248938969f) (w 0x1bd25aac1a50fb9 0x161467b4b578b0a 0x2d7e2c2871296bb 0x1aba0b7c16f193d))) (q (q (w 0x55c31f41838306 0x60c60e86b916cf 0x307431f4b698842 0x2d142f34b718c66) (w 0x101e0c784069713 0x2d125c6c7871309 0x15fc37b4b8f82ba 0x47408d80129723)) (q (w 0x2ea60d58012823b 0xb4c0f0829d1641 0xd441a287d2975b 0x1f4e5d682d686a3) (w 0x2eb630d85450c29 0xab45e3c2770fb5 0x2f4e2a2897e97a3 0x2f56480805d139d))))) (q (q (q (q (w 0x1cba439c8730de9 0x1cc25ebc6f50952 0x9525eec6f70952 0x1cea5f3c20d1682) (w 0x16242bf873318ca 0x252613c894897ff 0xf0226ec2f509b9 0x7d400e4c038ace)) (q (w 0x1d8e2018762981f 0x1d8a51cc0331471 0x21743544763866e 0x434340485d958a) (w 0x300a562c6750c52 0xac0cb4c1181aa 0x2f4e2018bd29847 0x4ba613c2791731))) (q (q (w 0x2ff42984c2d80d2 0xff42114c3584de 0x63461a4c3f86da 0x1052621c3b7186b) (w 0x294c1058a230296 0xcac00e86dd088a 0x1aec13985750ace 0xf1c1db8c9d0d16)) (q (w 0xcac621801c9893 0x1a2c35d85750ace 0x310e0d98c49193a 0x6cc1398445076d) (w 0x74621873303ea 0x159c36e86bb0656 0x9ce64e868b0aea 0x32743458ae3076d)))) (q (q (q (w 0x634216842e888b 0x39c07483b70b8a 0x9bc64e868b088a 0x10be0d98c9d0d16) (w 0x11161378bfd14cd 0x1a2c0ad80e30c3d 0x1bca621c273193a 0x31262b3842506e2)) (q (w 0x4b4137823313d5 0x8bc0974c518266 0x1a4628882307f2 0x1a2c139811702c2) (w 0x6cc3818c01193a 0x190438e882298a7 0x1c0c6008c4304e6 0x1c7664e868b01c6))) (q (q (w 0x1c7462983d90849 0x3a42e28c430ace 0x38c3818c0101ce 0x1faa38ecc9d0d16) (w 0x3274345871d08ca 0x1cca38ec3b70366 0x300238ec71d1892 0x1c742178703007a)) (q (w 0x56c01e861e8e3b 0x9cc217871d1887 0x277a217c57904e7 0x1c76205843b0506) (w 0x171247ac8f50de5 0xb924efc0e101ba 0x160c2bc4c4984ee 0x4ae095809c98a7)))))) (q (q (q (q (q (w 0x1a9247ac27311e9 0x2a6a62cc073002a 0x345a14a9b8242 0x1a408b812e9687) (w 0x31ce4cb86ba98cf 0x10ba63ac32f0085 0x28dc39c4c7b80e6 0x31f61e38c01079a)) (q (w 0x2ffe2c28bff0e71 0x257e084811912bd 0x2ce263fc92b0d5d 0x58414b80150436) (w 0x1afc31681090566 0x105c1ff840107ee 0xcdc03986910ae2 0xcdc2b883ef18fe))) (q (q (w 0x2f9a1fbcbc90bd2 0x105e06b865b035a 0x51432d818b0ebd 0x2ce659f856b01ae) (w 0x2f260a58bcf0d65 0x2f265e481650c15 0xfda5e7c38d0789 0x62c44d4c7f871a)) (q (w 0x1ada44dc25704aa 0x1a441c683f7112a 0x2e9a1fbc6af00e6 0x18b43058ba7879e) (w 0x320e09f80149903 0x321e039869101ce 0x320e0398c830d21 0x196c0d5820d0535)))) (q (q (q (w 0x3a459f856b01ae 0x3a43d280730d22 0x23aa641cc83190e 0x15dc48a48eb884e) (w 0x1a442b58416922b 0x4ec2df441780e6 0x1f3c00a81ad190f 0xcdc35b8c83082e)) (q (w 0x1cc34886b3122a 0x2a340418a3c922b 0x1adc06b83370cb6 0x1acc641856b082e) (w 0x5841e68b9e882f 0x28f6359856b0296 0x1a4451e84170029 0x25ac216441780e6))) (q (q (w 0x31fc1fb80070d6e 0x1cc34886b5086a 0x28f626386b31906 0xefa546c18f12d5) (w 0x10dc22d830b166a 0x196c51e8a8d0ebe 0x17a448a807111b6 0x1cc3488575082e)) (q (w 0x1acc1c684c71906 0x257c34844178d5e 0x196a46dc6b300e6 0x24563e7856b01ae) (w 0x10d451e808507ed 0x1abc26386b30d6a 0x22544dc86b687ef 0x1c435980730d22))))) (q (q (q (q (w 0x1abc04185e9010a 0x10dc5228a9292bf 0x15d42b8895f084e 0xe3426380730d22) (w 0x257e48a88db0d66 0x1afc4f081611679 0x119450f86b90406 0x1d7c0ee843708aa)) (q (w 0x257c0a48a8d0296 0x245446d86af07ee 0x131c64180730d22 0x25aa1fbc4170d7a) (w 0x236e45784178316 0x18b42008bc91691 0x1cc348856b0232 0x16ba4afc14b0d66))) (q (q (w 0x215410a83f51526 0x54546895f147b 0x1cc3488c8311b6 0x2cd62d78aba92bf) (w 0x23ac272828d10a9 0x15dc2b881df033a 0x257c3af86b70d66 0x1a441fb86bb122a)) (q (w 0x251431648eb80e6 0x2447581090232 0x257c3af86b70d66 0x1a441fb86bb122a) (w 0x1004166495f80e6 0x1afa166c07307fe 0x5940b08c811876 0x2adc1668b190bd2)))) (q (q (q (w 0x257c59f88eb043e 0x1a4446d80150296 0x24543598c8300e6 0x2c6210fc3f70d76) (w 0x22bc00a814b059a 0x47c5198ab703ae 0x87c0418b270bd2 0x1acc64180730d22)) (q (w 0x1abc1fb86bb122a 0x1cc3278690843f 0x1cc1068690859b 0x1a42166cc83059a) (w 0xb343e7807310f2 0xfdc4bf86b687ef 0x1acc2b886bb071a 0xfde357821f07f2))) (q (q (w 0x87c1fc84fb0d79 0x1a4416680150296 0x169420944fb80e6 0xf3c3058b7302be) (w 0xfe427d8a7b078e 0xb3400a814b043e 0xb36039869107ee 0x236c1fbc13b0029)) (q (w 0x1a44641811f164e 0x1f3a209c2cd00e6 0x1cc34884131672 0x14ac3574413859a) (w 0x42410f83f90d66 0x104e20986b7059a 0x42420987e30d75 0x1acc10f83f9059a))))))) (q (q (q (q (q (q (w 0x27cc35e421f8ae2 0x87e10f86b0859b 0x1fb208ec11d19d9 0xf12209cb4f14ce) (w 0x1fb2168c24705a2 0x1aea1e2c8b914ae 0xa742d783f5104a 0x22e415d862d021a)) (q (w 0x13ec275848689f7 0x18b42dd86b3021a 0x8a415d88670a62 0x159449480670462) (w 0xa745a788b90fda 0x1d142984067878a 0x1fb4118822910ce 0x121e1e286ad1172))) (q (q (w 0x19dc12a80e313d5 0x88c433869100ce 0x121c15882310452 0x163445c87ed078a) (w 0xf161fc83ee80cf 0xfbc1c4838d01e5 0x1ac435986af066e 0x8a4110856107f2)) (q (w 0x2d3c24886b70aca 0x32542c688b900ce 0x121e1c68bf681e7 0x287c2e682bb1395) (w 0x1ac44f583090ac2 0x104c50a846b0b5e 0x325407985310a5e 0x124435684970fda)))) (q (q (q (w 0x163445c8067169e 0x3ce27f88d280cf 0x402209ca1f0031 0xd1419d44eb844a) (w 0x13ee25c8532868b 0x1f522ddc38d1821 0x119444b47ed8542 0x182c06a86769173)) (q (w 0x236e1168bfc91a7 0x2b5a475c9fb1559 0x82414549158566 0x25fe44b895a92bf) (w 0x48467349cb88ca 0xea624883a893e7 0x30aa52bc7cf0039 0x15e21a1c4830686))) (q (q (w 0x6b43e94a7b8a26 0x256c18f84528fa7 0xe3e1c786ae955b 0x1a5a55bc3d10781) (w 0x10c43a14b198ff6 0x2e42724b39919a 0x8c411184e0967b 0x20401c80a2967f)) (q (w 0x6446580168103 0x2d2615489f49197 0x1f5c0ee8a970291 0x18d408c8083162e) (w 0x232c5a486b102ae 0x2a5e0fb814b0d8e 0x52c0ad8b490d61 0x5a54bca970c26))))) (q (q (q (q (w 0x6fc54b80191146 0x7e44564a978296 0x1ac25a7c14b1693 0xf43094b9f82ae) (w 0x2d3c3588a9702b6 0x184c0f988ca952f 0x5c1958151003a 0x72431a869900e6)) (q (w 0x52c19f87070afa 0x1be20e4ca970e02 0xd9c31a433f9236 0xb8413b861302a2) (w 0x7260e4814b0552 0xabc56d4367973e 0x20c0a480e10afb 0x56c309803d0232))) (q (q (w 0x6435883670c6a 0x7260a586c70392 0x165c3588ab50c69 0x7242f8815d02aa) (w 0x1a1a1b3c4230393 0x29922cbc6ff0a2e 0x72443746998452 0x29962188aba9197)) (q (w 0xcdc1f78389128d 0x299437f4a978dce 0x245431a4a65952e 0xfe41ff84010e0e) (w 0x1df42b68b1314ca 0x19fc64e8341002e 0x12345e08706922b 0x1945554a658916)))) (q (q (q (w 0x2d3e13c8264952f 0x296a5cfc03d07c1 0x14e423c4a5b8552 0xa54058819d0e0e) (w 0x109c10a84f50966 0x10c437f8a6502ea 0x1c1a23cc0171576 0xac40338ae1131a)) (q (w 0x10c437f84790552 0x245400b8abb02ea 0x11e62c48a7482eb 0x160c4c6c9150af1) (w 0x14e424f81750e0a 0x2e2c2f84a658dfe 0x540b381690c26 0x5c3838a6515c2))) (q (q (w 0x242532c1750e0a 0x2f2600b8ae1055a 0x314a5fec4e71021 0x1be2608c6ff093e) (w 0x1bfc3828c110a8a 0x12cc5328bc9122a 0x2ec1cb417582ea 0xfd459e829694cb)) (q (w 0x5d42188b3d842a 0x7245764175802e 0x2f263588ae100ce 0x304648a8ae10af1) (w 0x308e0ed8c2303b1 0x246a629cb3d002d 0x1be4383806715c2 0x85414a82b10552)))))) (q (q (q (q (q (w 0x128400b81ad122a 0x5d462985af0dfa 0x2fbc079870682eb 0x10941fc83ff078e) (w 0x1b9c37c837106ce 0xd9e01e81c90b12 0x1c0a250c9b10df1 0x12820bac36702ea)) (q (w 0x2b8403389150946 0x2632250c1750dce 0x127e37f853f093e 0x13fc38284ef0189) (w 0x59c30980b109ce 0x3142ac8706818b 0x12cc14081c90f7e 0x5a42f881630c6a))) (q (q (w 0x5c33f8589002a 0x5d42508589093e 0x5d609d8aa6818b 0x6f60d68295037a) (w 0x6f224fca8d03bd 0x5c1b380c50552 0x89c05840c58942 0xac4476855e837b)) (q (w 0x12860e4881686cf 0xe1a277c1ad10b1 0x139c26288770b7a 0x2fb41c8881108ba) (w 0x184c171816902c6 0x5f424b825b17a2 0x15e40fa82ad05be 0x10821c3c4ef047a)))) (q (q (q (w 0x331c1c3439197da 0x1c0427786ff122a 0xe1e2c28017018a 0x1bfc48a89930dcd) (w 0x31438084ef047a 0xe1c5708585002e 0x14fe4558578870f 0x31945708067122a)) (q (w 0xf822acc0c50e02 0x259413d8321075a 0x114c20984ff0a5e 0x1c14632855908ca) (w 0x5c277823d070e 0x259211ec0c50e02 0x1c1423286c71426 0x14a450c89d2870f))) (q (q (w 0x7c2277c7050d8e 0x1b1c1c384ef1426 0x314380870508ca 0x13be57686b0870f) (w 0x7840fa88170d61 0x1c0433f81c90ab3 0x1ecc28f47bf818a 0x246e2bd8519122a)) (q (w 0x246c15489370fb5 0x5c383857b122a 0x131248dc0c50e02 0x1b1c48d845d155a) (w 0x7242ac80c50e02 0x156606287010cfe 0x156248dca8d03b9 0xe1e11e83870992))))) (q (q (q (q (w 0x15ec0d681a71655 0x308a0d3c1f50e0e 0x1e7431a455983ea 0x96c16f829d0556) (w 0x24540fa8559034e 0x1c1c0628701002e 0x6b44558c10834f 0x308c383857b002e)) (q (w 0xaac0f084a08557 0x1c0c33f81a70d62 0x69e1c3823d1486 0x23b425c81c10a69) (w 0x1b1c1a384851682 0x70629f81ad03c2 0x14fa155c7050e02 0xaac250cc23035a))) (q (q (w 0x19fc0338ae10d62 0x290c0628017122a 0xaae0d38387047a 0xaac29fc1f514b5) (w 0x1c0400b81a70e0a 0x14fc00b41a7818a 0x5a155c0c50e02 0x2b8403389150942)) (q (w 0x1c1c27487050556 0x19c57086b10382 0x69c27487050556 0x8f43838a43070e) (w 0x1c0448a80170cfe 0x1c120d3c703018a 0x289c60f41c18f7e 0xaa415786b10c6a)))) (q (q (q (w 0x13240e08b21053a 0x1c1436387071486 0x10d45a088ed14ce 0x10dc0d680c50e02) (w 0xd9a0e0c017034e 0x6b40e0823d8922 0x1c0400b81a7086e 0x98446a41a7818a)) (q (w 0x2eac48a8cea8383 0x1c0c65881a70cc6 0xaae2558578834f 0x2d0441784911305) (w 0x1614382438782fa 0x1c042bf870718ca 0x69e0d38067018a 0x21dc270806516a1))) (q (q (w 0xab410a84f90943 0x156600b81a70993 0x15ee032821516c9 0x1bfc37389910df1) (w 0x13e4033855f0922 0x156457081a7122a 0x5c15880c50e02 0x1e761d38a648ab3)) (q (w 0x2082155c5390555 0x18d435887070392 0xf1c49147bf855e 0x1efc12d87b30a62) (w 0x15fc0e482af0c6a 0xaa400b85590e0e 0xaa457047b3802e 0x198a3d9c0170f66))))))))) (q (q (q (q (q (q (q (q (w 0x1eca155cbab0556 0x4ec42a47b38462 0x1ecc00b81a7002a 0x245466d833e8f7f) (w 0x1efc2ac87070afe 0x11340a281dc867f 0x21540d6846f167a 0x1b1c19f801d1642)) (q (w 0x3143808559034e 0x20863df87b3002e 0x13d4455ca6f1069 0x12bc22e81a7122a) (w 0x20843f4867f030a 0x1f9459a48d5818a 0x208423288d5003a 0x69c06287010d8e))) (q (q (w 0x20863df87b3002e 0x2aec14a81ad0b5d 0x29bc55d48d5842a 0x23543318185095e) (w 0x245433f84650fd2 0x1ecc22e8017034e 0x1d823d9c0c50e02 0x7d42774761895e)) (q (w 0x7843d9833f003a 0x15fc0e487bf1042 0x31438085590e0e 0x1ece40b870489df) (w 0x1fc427a8a97128d 0x1c040fa81e11792 0x21bc00b81a7018a 0x1564383857f0392)))) (q (q (q (w 0x7d43588ae103c2 0x232a3dfc0c50e02 0x7842ac87070afe 0x1c040fa86b115c2) (w 0x23543d94821818a 0x7d435887bf1042 0x314380867f0392 0x1ece0f08017034e)) (q (w 0x1564383857f0556 0x281a155c6ff122a 0x1d843dfc6fd0862 0xaa410a8295033a) (w 0x13bc00b81a70cfe 0x1ecc3318bab03c2 0x1efc0d348218556 0xaae15587b309de))) (q (q (w 0x78414a819d0ec1 0x1c1c2bf81c910de 0x5c2ac86b103c2 0x19fc15588211756) (w 0x69c10a87b30cc6 0x97c12042ab802e 0x19fe08f89ba8483 0x19fc5498b170f0d)) (q (w 0x6b40ec81db0056 0x69c2ac84ef1656 0xaac06287010d8e 0x5e00b833f0cc6) (w 0xae66287ff1311 0x31603980150ce9 0x28b20d3c2bd0d75 0x65c0ef42ab821a))))) (q (q (q (q (w 0xcfe5fb8628857b 0x181a277c3731849 0xefa2acc62902a2 0x10c4559467f8b62) (w 0x1efe1068c608f67 0x1efc36c818b12e9 0x9623ffc18b135a 0x1ffe3ff8821841a)) (q (w 0x3a42e889ad1511 0x92c465c7ff01ce 0x291c387424b8ffe 0x38c30e870107a2) (w 0x1ccc3ff873501a6 0x1416465821b0a0a 0x6344ab85af1191 0x1c060d581ad132a))) (q (q (w 0x325a465c1ab1079 0x235612587ff0db2 0x93c14982311221 0x26b4282824b0ffe) (w 0x77c46a81ab000e 0x92e46a81ab010a 0xa4e35382610d21 0x326a282c55b11ad)) (q (w 0x5340ff455b8a22 0x2a1c30447ff915a 0xbb423b86d291ab 0x28540f8447785d2) (w 0x97c130861f0e72 0xb5e16b86dd04b6 0x259a46bc22d05c1 0x20bc4894911861e)))) (q (q (q (w 0x89c63c49158232 0xac44ac8294926f 0x331429682ff035a 0xfc4273893e92cb) (w 0x1ce401e856117de 0xbfc2b682b1143e 0x25f249fc9650a5a 0xacc276496586e2)) (q (w 0x260e48a864089db 0x1c442b284230802 0xab443b88d70296 0xbfc296893f034e) (w 0xdfc0b485fa9313 0x1474399898906ff 0x69c156887711ae 0xbfc2968cc5127e))) (q (q (w 0x13c4b2873291af 0x24fe662852d06d6 0xac43f2498983c2 0x2624211498d8dba) (w 0x262646b83f90aca 0x235c1fc85650845 0x15c42b2886e9327 0x159449f842290df)) (q (w 0x1cca49fc8d707f2 0xb84248899306fe 0xab46628b4106ce 0xdfe17f81a70a5a) (w 0x264a416c82d07e1 0x59c416496592ca 0x31e439c82e109ce 0x1ccc2488c65070e)))))) (q (q (q (q (q (w 0x74195868b12ca 0x69c156837f035a 0xbfc2b685710aca 0x1a2a1bfccc50a5a) (w 0x47c130801312e2 0xa0c14b87391346 0xecc116822709fe 0x15c42b2855f03f6)) (q (w 0xb2c49f88d70dba 0x6c4296849106fe 0x262443782ff198a 0x124417f836706fe) (w 0x24fc0fe852d198a 0x14b20fdc37f0596 0xbfc66281ad047a 0x8f44b28732847b))) (q (q (w 0x5444c141fb83f6 0x310c01e81a707e2 0xd9e0fd852d05fe 0xdfe0ad815914a5) (w 0x69c0ab84ed0c81 0x26341bf861f038a 0x7ec0a58367035a 0x7ee662852d05fe)) (q (w 0x14b40ab84ed0c6d 0x33140d681fb0a82 0x2f0c0d3436785fe 0x6b4296814b06ce) (w 0x29d21b3c2ff198a 0x7cc2f9895907f2 0x31dc5e887e50e1e 0x6b43658565055a)))) (q (q (q (w 0x8f429683670406 0xbfc3658cc50fca 0x8f604481fb0a82 0xbfc29684ed0b79) (w 0xeb40b2810686cf 0x2d0411283670612 0x8f42f9895906a2 0x14b40fd85410d96)) (q (w 0xbfc66281ad052a 0x89401c87cc844b 0x1504553823d0be6 0xac417f8cc503f6) (w 0xbfa112c2ff0a5a 0x1e8211ec52d0562 0x7ec2a08057010e 0x6b411e8abf154e))) (q (q (w 0x1a0202bc2ff198a 0x1d7c0bf820d0482 0x8f414a820500ae 0x7ec2a0856d0ae2) (w 0xfc417f8cc5035a 0x14d45bd4057844a 0x16f42368415075a 0xab43e6818f15e2)) (q (w 0x17cc094814b0e1e 0x25644768b4103e6 0x31dc0fa814d08c2 0x6b436582ad0fca) (w 0x90459881de8483 0x15c0d382ad157e 0x14b417f81ad044a 0x7ec2a086cb198a))))) (q (q (q (q (w 0x24dc24881fe80af 0x90611082de844b 0x22121a8c58b0e1d 0xd9e07e8101065e) (w 0x26621bfc0570079 0x6c458e44618566 0x20b441e8c06905b 0xbfc66286cb047a)) (q (w 0x7fa437c1fb0a82 0x221617081ff82d2 0x15943b248d79732 0xd2c49447658ae2) (w 0x148423084110e26 0x2f3427382270766 0x1d9438784910ac6 0x15941658ae704be))) (q (q (w 0x331429682ff0ada 0x8f42b88057003a 0xdfc1f883cf0d02 0xece0fd85410df2) (w 0x5a409d8225052d 0xecc0d38b9905c2 0xbfc02b8cc50a5a 0x120a112c86f047a)) (q (w 0x20b42488563068a 0x2bd446b81a68767 0x15c00e852d0e1e 0x1a041bf83f10ae2) (w 0x150417f823d10de 0x89421a476583f6 0x8f429687650766 0x2b9a112c2ff198a)))) (q (q (q (w 0xece1bf81fb0a82 0x89411e814b05c2 0xecc1038350844b 0x7ec2a0852d034e) (w 0x33142b88057003a 0x1c3a0d3c22504b6 0x5445bd823d961e 0x18dc4be838704f2)) (q (w 0xfc411281a7122a 0x150429682ff06fe 0x4aa02bc05703f6 0xe0461541298252) (w 0x29a095c491009e 0x20741a140a78e8a 0x1bcc59186e6834f 0x2e8c41141fb8dd2))) (q (q (w 0xbfe2878272844b 0x1521a1c30f179d 0xb0c10f40558692 0xd4643f8a7d0693) (w 0x1ac4383896d0c69 0x1ba21bfc7e90dfe 0xfc643d83b39582 0x1b9a296c15b0e31)) (q (w 0x2d64313454185fe 0x1d961a884208e33 0x23623f4c13f04a9 0x16143f4895907f2) (w 0x61c0f987db0296 0x207615b8c5b04d6 0x204c39a8a750bf9 0x61c0a587db03e6))))))) (q (q (q (q (q (q (w 0x207640e8c5b04d6 0x20741fc89590fd1 0x1fa615b826b18b6 0x2f8438981670ab9) (w 0x20760b4814b0fd2 0x2fbc1d0c2710741 0x190c39e8be11246 0x9c40f98abc905b)) (q (w 0x5440aa86210bfa 0xcd4321881d105a 0x52c1d042718fd2 0x327c1148abc866b) (w 0xcd42ce83a183e6 0x31a40a585a70296 0x169e10889f8866b 0x1fa41388be10721))) (q (q (w 0x13cc634833502e2 0x5c418d8ba282e3 0x13cc63487e904d6 0x1cdc1b88bfa82e3) (w 0xcd6283875684e3 0xd94113886b02e1 0xe4613581bf04aa 0xe420b8c1bf02e1)) (q (w 0x2de40b84391827e 0xb9417082310416 0x6fc13583911146 0x31a45f0832a82e3) (w 0x2172105c4f302e2 0xc6c5d1832b0afe 0x13cc0b88c6904d6 0x1d5e1c6823e8723)))) (q (q (q (w 0x202c389872f0e0a 0x256c195858517fe 0x10dc2de84b90602 0x8444ac855f15e2) (w 0x58c12a8205044e 0xadc0c38c65027e 0x13cc634839118b6 0x2f320c3c26b02e2)) (q (w 0x9ac62d82b7180a 0x29c425c8c3c8723 0x299c29784350c8e 0x288a2ffc26b0bfe) (w 0x89c1188255027e 0x61c1c8820b0bfe 0x61e135817109e6 0x82e5ab8c651721))) (q (q (w 0x36c24a8b770821 0x7b442b855f0ac2 0x204c26782b709fe 0x36e0c3826b02e2) (w 0x996137844d04c9 0x792135c77f0841 0x7cc17241e584de 0x104645c86d88723)) (q (w 0x7c41d7881907c1 0x1dfc48144f394ce 0x296c34b45ff8c12 0x164c211464780e6) (w 0x52c16d81ed0b27 0xb04613821e8db3 0x1a5c2b586d90b26 0x267c0b1814b00e6))))) (q (q (q (q (w 0x87c11b8ca302d2 0xb6c0ba45938582 0xb0410f85930c8e 0x1cc34b82371946) (w 0xb6e546875e82eb 0x109209bc139026e 0x15ac4cf817509ee 0x328c0b381690296)) (q (w 0x5d6160821f046e 0xab42c9c9230ded 0x191e03986970ad6 0x2bc22c9c56b0b25) (w 0x1314423881109ce 0x98c323859316ea 0x52c2ba86f509ee 0x18440b1863302d2))) (q (q (w 0x7d411b8ca302ce 0x13de0ba82c1043e 0x13da2c9c0d50765 0xb0410f81f514b6) (w 0x19840ba80730d2e 0x46438c41758592 0x13de03986590212 0x19f41a4856b0655)) (q (w 0x19f2323c1750cc2 0x105c3af417582ea 0x196624886a2882f 0x47c009818b160d) (w 0x5d403986970d86 0x20bc44d46618c8e 0x1b0c0ba86470cc2 0xa6a330c0730d2e)))) (q (q (q (w 0x1cc34b864703ae 0x1a5c08f821904b2 0x21c404817500e6 0x2f9a330c6470cc2) (w 0x5d432386610356 0x77a330c0730d2e 0x1f2c03986970356 0x198407480e71012)) (q (w 0x2b6432381bf02ea 0x39c40481210356 0x5d434b866101d2 0xf820bac0730c8e) (w 0xc4457464782ce 0xbcc46440338066 0x138c330c0130b82 0x95411489008db3))) (q (q (w 0x63c0cd47198436 0x1de42bd85608f97 0x9523f4ccc5045a 0x273c55c87e90e02) (w 0xac43bc4701998a 0x232c45847018e02 0x1b665ea86d88fd3 0x1dc240ec3cd1021)) (q (w 0x2ffc03347018e02 0x36e06d8066905b 0x37a105c20b00cd 0x3c5a140df84da) (w 0x21760b08c66908f 0x35a3b0c2c90ec1 0x25140ba40d781b6 0x21be4dc817490d7)))))) (q (q (q (q (q (w 0x65243dcb8102e9 0x225c50941958012 0x1e363c681749147 0xf0a465c50f1361) (w 0x144c47e43c38a1e 0x1d763ae817491b3 0x148a481c9ed02e9 0x163425a45238b06)) (q (w 0x83e033820e896b 0x2da238ec16b0e39 0xb0c0e7492380ce 0x6f60d681bc839f) (w 0x76a161c5870af1 0x160c19a4587835a 0x24de45c8a8e866b 0x1a1a107c21f041d))) (q (q (w 0x2ca4473493f935e 0x1e742b04945976a 0x256e3bc8cc509c2 0x256a4b2cbc50ef1) (w 0x25943bc828f09f2 0x256e3bc8c3b198a 0x151e36985470d25 0x12824adc95b0ee1)) (q (w 0x151436a44a1855a 0x2c3c34449658d96 0x5c462e885692db 0x1c0410d877090af) (w 0x25c615b8a588e03 0x206a4becb0f0c7d 0x5c442b80db0656 0x5c660488d881b7)))) (q (q (q (w 0x109432889bf0f29 0x36e0c380da8657 0xf3c32883ff0c29 0x116a0c3c4250846) (w 0x1274615481b831a 0x215e1338904893b 0x1cd2149c2930ce9 0x1bda482c6f5161e)) (q (w 0x13e439e498387fe 0x8c0ee498989ea 0x1f743504023804a 0x18ac15386a8931b) (w 0x260c37442a78ff2 0x1bd425687268ff3 0x134c10287b69307 0x134e2638427086a))) (q (q (w 0x297a478c56d11e1 0x5a4c9c3ad0e8a 0x11b200cc01901b6 0x22624ccc6990302) (w 0x8843c84899884e 0x26b61ee8a369347 0x26be35c83710d5d 0x13c445e84310ee1)) (q (w 0x6429b8057039a 0x1a4453f88228a6f 0x11b40538c6503ee 0xf745cf8c6f0876) (w 0x28dc13d83c7075a 0x1dc4218869507f2 0x15c0e684f1117a 0x9bc47884da9363))))) (q (q (q (q (w 0x734278801913d6 0x23c64d8835b00ae 0x23c24d8c167142d 0x308c01e45378a6e) (w 0x268c1c489a091e3 0xd6c4f5826f09b6 0x137400c843b135a 0x270a4d1c05709e2)) (q (w 0xf1c1fc82b713ba 0xeb44d18af10c6e 0x14dc2a4805709e2 0x268e11485a4875b) (w 0x1ba24dcc057075a 0x26b413c8ae713c2 0x26e45e6889f0e1e 0x15241fc83ad0b4a))) (q (q (w 0x22f43b884310a6e 0xeb60e6805709e2 0x3fa29bc4f51069 0x266241ac03902ca) (w 0x1a644ad832d0922 0x2b5c49e80f312b2 0x3ce02b81cd075a 0xeb64e1815b06b5)) (q (w 0x256426e8a6d09c1 0x3cc501489f89f2 0x15b422f8522927b 0x270c49e865304c2) (w 0x1aba291c4db11c6 0x1f724ccc6b511b2 0x26ac14a49ad833a 0x26ae15882150122)))) (q (q (q (w 0x26e6082822b01fd 0x83a4ddc4a90c79 0x26ec319420f838e 0x273e21385809377) (w 0x274e30a825f0d65 0x7ee2a0805703f5 0x150617f89270031 0x17f239fc22d0e7d)) (q (w 0x10044e249dd82ba 0x27162108425186e 0x17f24f6c0d511b1 0x280e32189f982c2) (w 0x15fc21083cf0be1 0x52c0b385df0812 0xf3c03b85de9427 0x1cc2f385f10842))) (q (q (w 0x17a405281250b92 0x17c203bc40300ce 0x544c881258a2e 0x36c2f28a130afe) (w 0x17243b185e68b93 0x264409285e48b93 0x1de2e4807700ce 0x256a092c4cb0781)) (q (w 0x239a265ccc5042a 0x2b5a509cbb5069a 0x2cc3db49a39346 0x21a441e40b3843a) (w 0x6cc1088b310f6e 0x63400c85090dc2 0x1df405987770efa 0x2e2059c1b30eee)))))))) (q (q (q (q (q (q (q (w 0x33dc3ea40b98862 0x1bac15080b90e5e 0x4240d98777022a 0x6428486bd0f8a) (w 0x1baa10ec77d01b6 0x64400981170fda 0x1f14084877704b2 0x1df406d86bd0dc2)) (q (w 0x142467b872f043a 0x33dc0a189c90032 0x14243e281090ada 0x9622b6c0b30032) (w 0x4c07481910422 0x8742b6843100be 0x1b840d987770166 0xcc3be80190a12))) (q (q (w 0x2e42ed819108b6 0x1ddc3be843100be 0x55c30540338366 0x2ec434340b38c02) (w 0x15b62588c1a843b 0x1122375c7871525 0x2a82224c185095e 0x112a3c3c49113b2)) (q (w 0x824548444b8552 0xffc1e447d589d2 0xe7e01c839e8fdb 0x1daa434c3f90791) (w 0xf34612476b86e6 0x27661d280fe9393 0x1c2438d89d10df5 0x10e602b843f0872)))) (q (q (q (w 0x15a384c3cd077d 0x25409647018e02 0xeac4ec40958132 0x2ec05b87188133) (w 0x2ee10d88c909ca 0xeae30a853b0c45 0x19c2c2857f0509 0x1c0cb8058850b)) (q (w 0x1c6e0fa8c230372 0x17824e8c30b12cd 0x63c09e45e1968a 0x39c07485d893b3) (w 0x3960728c309447 0x5a513c38d1805 0x176a516c2370a2e 0x2a8a521c117022a))) (q (q (w 0xfba523cadb0356 0x161ff88f3000a 0x3082479c19d0515 0x67419b8b3d084e) (w 0x2a3443c81df0d0e 0x1f3c09d8141027e 0x15dc5c3868b002a 0x294e10f82c102ea)) (q (w 0x1fdc0ce81ab1319 0x1cc07485c1010a 0x10dc62a842702ea 0x8443db498d831a) (w 0x263621b898d14b3 0x1a9458181ad1681 0x6344c68431085a 0x263617a8a5300e6))))) (q (q (q (q (w 0x22bc07480210db1 0x6746104a5f8ede 0xcdc2bb81211162 0x47c5c64a6582ea) (w 0x297c0c88a65100a 0x1dbc33784310cd6 0xd2417a8427131a 0x2ec337498d94a6)) (q (w 0x296252fc3490ede 0x206c0c68b4d0062 0x299611087b694b3 0x206c5a68a390062) (w 0x263452f8a6f831a 0xc4410498d94a6 0x29bc3b7845b169a 0xe343f9866a8063))) (q (q (w 0x189e31384030cc6 0x2a6c402811f105d 0x64412486270fe7 0x2634537876f0062) (w 0x199a018c1750692 0x83454d46679366 0x199e0c8866714a7 0x28e622d8a391699)) (q (w 0xc451c86670c4d 0x2634537876f02ea 0x291412a40318692 0x64412487f28c4f) (w 0x189c569876f0692 0x10dc21385750a76 0x131c0188663071a 0x26ca124c98d0692)))) (q (q (q (w 0xd243b7824914a6 0x26342638031086e 0x641c684d28493 0x10b44ce85750a76) (w 0x1702313c4c7086e 0x189c3af8a25010e 0x9240c6842d133a 0x26342638031086e)) (q (w 0x50409f849e8063 0x28ec4484249835a 0x295400b449f88a6 0x100c1248687066e) (w 0x2e1c00a87cf177e 0x5d429d898d0062 0x292018c21f0582 0x540a58161138e))) (q (q (w 0x5d42b58b870c4f 0x10dc53746678062 0x10b4597875e8fe7 0x1fa4457498d93b6) (w 0x200c08c898d0fe6 0x21c55747e9831a 0x26b43fb498d8b82 0x2964213898d010a)) (q (w 0x5d435087f318aa 0x29624c6c073031a 0x267426949b38862 0x26cc3528a6f071a) (w 0x1fa400c898d085a 0x134e2ba8073031a 0x1fa62b583511261 0xf41a48605043e)))))) (q (q (q (q (q (w 0x15ac3b244d389a6 0xc429d84d28ecb 0xb1a018c3ff0cce 0x62c07484d39706) (w 0x45c08a86678f4e 0x199a498c0730d2a 0x271c2f346678d2a 0x39c0a4814b02c2)) (q (w 0x1cc0ba856b0cce 0xffc5c746679262 0x20c2f381750ad6 0x87c3b980730cce) (w 0x52c0af826a8ccf 0x38c4a5826a931b 0x2141ff898d0292 0x1cc3b989310cce))) (q (q (w 0x25aa333c21f0ad6 0x1c14d81df049e 0x199a14dc1ab010a 0x15ac31349318b32) (w 0x189e498866702ea 0x1142333cbd302e9 0x199a498c2590316 0x2ec2ee85c5071a)) (q (w 0x39c4ce8aff112a 0x2a8c4ba466781d2 0x3a400781ab0242 0x25d43338a2292eb) (w 0x1d5c2ee46678c4e 0x8642e187970b8a 0x10d444a864f040a 0x199c01884510e32)))) (q (q (q (w 0x8640c588208433 0x48414d42198cce 0xfdc10cc2190537 0x1a2c46f89d687ef) (w 0x5d419b821f0582 0x28f421a88950d0e 0x87c160803107ee 0x189c10c8bbf0806)) (q (w 0x6ac4b581de87ef 0x4fc1fb8007010a 0x139210cc219002a 0x59413543f78422) (w 0x100e0a580730ad6 0x2e22228c1d109a5 0x217c0ba856b0806 0x1cc10c814b0c4e))) (q (q (w 0x52c0b28b888807 0x217c2b5826a8c9f 0x864313821f154a 0x844518426b80e6) (w 0xf1c5f946278ee6 0x1a9407180191832 0xc3c135862700e6 0x1a7c3b984030032)) (q (w 0x87c0ba80730432 0x6c441e40318062 0x297c45887190b5e 0xd2432f8a570cde) (w 0xffc3f442198ede 0xd24018803d0c0a 0x2d145d94031843e 0x52c0b181691746))))) (q (q (q (q (w 0x5d42a5856b0746 0x2302135c03101b6 0x522201c56b02a2 0x189e04380e11056) (w 0xe4232fc2490029 0x213c2f3439182ce 0x2dcc135856b0722 0x1cc1ff84030c12)) (q (w 0x29e444e43918062 0x2dcc0b38391078e 0xc403984030c12 0x4dc14c439187fe) (w 0xe4400a81ad0552 0x4de135803101b6 0x540b384030c31 0x36c03981370d3e))) (q (q (w 0x36c00b83ff0062 0x197c31d41378062 0xe4606d801502c6 0x13a4290823b1581) (w 0x15d42b586a7113a 0xc406d8675002e 0x1cc3528cd500e6 0x2cdc18d423b8062)) (q (w 0x18ac34f823b0862 0x9ac01880730722 0x5a44564137826e 0xe462f381f30477) (w 0x100e2ba80730bfd 0x189c08389330a69 0xb8466a822f0462 0x311c0b383c7113a)))) (q (q (q (w 0x2241b9840316e6 0xc3c039867507fe 0x36c0ba8137002e 0x1cc1c8826b0062) (w 0x10d2044c26b0062 0x161c0fa8b850896 0xbd43754391835a 0x21c44a84350272)) (q (w 0x22400a8391010a 0x36c2a581370882 0xc2044c26b0062 0x1a6416f413784f2) (w 0x7cc4b080768723 0x1a8406d81750722 0x4dc66a862b0112 0x1de039803104d6))) (q (q (w 0x1da1c8ca3505c1 0xc40398cd510be 0x100e0fa8b2a80ef 0x1cc2a580770d46) (w 0x1de018808904d6 0x148606d84650e35 0xe4429ac14b13c1 0x14843518cd510be)) (q (w 0xc40ba813700ee 0x1cc04486a104d6 0x18ac2a18ac280ef 0xb940a5816302ce) (w 0x1dc018813780e6 0x18ac42f896085cb 0xb940f985e70636 0xb96039826b0062))))))) (q (q (q (q (q (w 0xb9435181f5026d 0x1cc03b803104d6 0x7d443a8b2a826f 0x179a172c25b0a96) (w 0x22b4646814b082a 0x15d417286a30452 0x1cc35385430ad6 0xc45b9826b0112)) (q (w 0x179a1c8c13700ee 0x1a8c1c881f31716 0x2dcc2a1860905ca 0x1cc03b86a7026e) (w 0x9ac01885750ad6 0x2e8c29a40778112 0x1dc00a817502c6 0x4de018854b01b6))) (q (q (w 0x2240ba85c90bed 0x36c03b801502d2 0x5d42b58b450062 0x540b18ba30296) (w 0xc42a580db00ee 0x52c0ba856b0bc2 0x540b18ba302d2 0xc42a580db00ee)) (q (w 0x2261548bc68063 0x157201bc167006d 0x152c5f0814b0a96 0x9e43ed4037806e) (w 0x5a429f803684d7 0x15fc1954037915a 0x15fc19e42e58a96 0xe465eb85788657)))) (q (q (q (w 0x77a290c9b70e65 0x1cea29ac18f010e 0x1a2a29fc7110062 0x157635d82c11452) (w 0x4de39d81370e21 0x4da12cc83d04b1 0x172603986a51876 0x1576039855d0d49)) (q (w 0x1a2c0de82c90cdd 0x12cc146855d01b6 0x6f62e480730d4a 0xa3604380850b89) (w 0x1cc35281bd09a9 0x11e209bc1370b92 0x19042fd87110802 0x31640a5816302d2))) (q (q (w 0x83434541bd81b6 0x1a940de86bb0582 0x3a449841bd80e6 0x47c337868b0b8a) (w 0x1aec1a482c10242 0x6f409b80730d4a 0x1cec0d68c7688f3 0x1c4443580310e5a)) (q (w 0xb240b1866f0c82 0x11e406d868b18b2 0x1a9409b8109037a 0x21ac396413780e6) (w 0x42409c87110b0e 0x58c32080730d4a 0xb2433781f518b2 0x4dc39980db0d16))))) (w 0x37b 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,20771662113438410730747232754535055366),(10,102816552321087),(11,1491030),(12,1523798),(13,807170154837630486127003123784),(14,11677450286),(15,807172572689278726433099333704),(16,12685074598),(17,96768768417927),(21,8929278079547182940186),(22,127008760971407),(24,8389353535),(25,1117021910607003767),(27,72844901917263758749573211),(30,1425561),(34,105565330817087),(36,139104530219191),(37,75263491412736369298186390),(38,119309226336310),(39,1139543212648169648),(42,13624377485),(43,1982587),(44,96768768655499),(45,129207784038539),(47,129207784136843),(48,122407096840672632358789126),(50,1099011912359174291),(51,1572993),(57,516155),(59,102262970736703),(62,1058442681200550027),(64,62870636662092568835793031),(68,1085473625619161241),(70,1135012671428460607),(72,1139544312495554748),(74,63173310847859545213141137),(76,7859263322892843270280),(77,53198639705774138227523718),(79,527418073891008798754985894024),(82,864791193677455376),(83,1085489020795371696),(84,1085497268072161446),(85,106115490054297),(88,1139544862251368636),(89,864776900562919448),(92,1094503917570711699),(93,133605830910135),(94,116010826260627),(98,100066296062006),(101,138554169442397),(107,12281446447),(108,105563586011200),(109,1581239),(111,12282175635),(114,100617059246215),(121,16711630971),(122,4243165518152532975645),(124,50032745603101),(133,562985691508981786),(137,4464643547224429158422),(142,73450914385105060206190726),(146,2393614045959954221734919900946454),(148,66800826086393288456257672),(149,9335137998015013716113),(155,133048558297151),(158,1117024664487215270),(166,9335133471323024908448),(169,4722659249284238778385),(182,138554706968699),(183,869298093920854161),(184,70124486624071391296217110),(185,72844311567401956903420048),(186,639039),(187,16643973198),(188,1085494517279613073),(189,9335174031211019157688),(190,16980476089),(192,1139547611231772903),(193,105563585888289),(195,9297843630667557634080),(196,1139547061341741273),(202,8486344547653704138899),(204,134156727894228),(205,127008761258150),(207,138550679928951),(208,8966171565502290649262),(209,9335174031211019190460),(211,1135039063265132753),(212,9150404786069051392062),(217,16644980855),(222,1089977223098548287),(224,4464404833902378016800),(226,139101174235289),(227,128655746359360),(228,704545),(230,16912957563),(231,3712052378169726105789533627088910),(241,12953551001),(242,1121529914053157047),(244,12953542809),(245,1121529913650503863),(246,1139547611030438076),(247,842269899086766219),(248,1121528813870317752),(253,133048692228146),(255,1080970025320693921),(259,139104396075193),(261,16174293070),(263,9150639008438073278528),(268,8486367060702696194111),(270,8634112154473641828406),(271,12885426239),(274,1134992873910444064),(284,1094503917570801798),(285,12953452689),(286,1080913394498396192),(287,4243233078744013488178),(288,106115490013360),(292,8671010148973494411327),(293,1080966727188471920),(296,102266796621887),(300,873798944970555530),(302,689133765914607694),(306,9187573050425635954855),(308,9335174031757284933784),(309,1121528811319951535),(312,131951596609617),(313,16241320050),(321,1085484072456175761),(322,128651518410858),(323,1139544862251368641),(324,4058639516323945988113),(325,549471593488007194),(326,1089967326890156146),(329,9150449853955188408377),(333,842273747377414207),(335,626470506366937841476809498769),(339,1135009371148263485),(341,4501415417289308979229),(350,8486322025257252274310),(351,76166901946222505878020175),(353,4501550554418610970686),(354,128103306305670),(355,7158165463547801387146),(358,74960484928844494814052412),(359,74962367014719950362878150),(360,4685796203007814641245713563271190),(362,9335174007568431808669),(363,329433378858583189892614528350620163112992),(364,85772108152865),(365,71032915140390865480040511),(370,702645113142771744),(381,14794739153262386675778),(383,16241320023),(393,194621209362531),(394,16980123801),(395,15436677319),(396,13423403142),(397,12953518237),(401,58639691477383589701820561),(403,549489187821428762),(404,106115221553305),(405,68725584298016),(408,136355146326136),(410,549505682576826430),(412,1040455770549117063),(413,13691871370),(414,576529477887721504),(415,6715317454405429059638),(416,15436529783),(417,35667554893689309088047126),(418,14832722058),(419,129207784546474),(420,12885418031),(423,53198639723788536736989320),(424,864786796168028223),(426,138554573168781),(429,102264782938136),(432,15906709713),(434,132504104624303),(435,547231159739103878495264227476),(447,5111783784990542561182659667263574),(451,1139543209426755758),(453,1094503917638443208),(455,1116998272918601785),(456,74962034468861335468687422),(458,16242082003),(459,14228807826),(460,16242073746),(461,3800470679781707800623),(462,16308953241),(463,65288156192370657376477319),(464,106114617442449),(465,100067236380735),(468,9335137998013873062076),(469,138548666654744),(470,864793393238073377),(473,517962341498339350),(475,16242229367),(481,517962341498273814),(482,995362593965752394),(484,66526628208720),(485,8154420235271450837128),(491,1135043455740772441),(492,133050571571281),(497,16644776088),(498,133605830926514),(504,8486033761890248351766),(506,16309305533),(507,133605830877330),(513,9298244509318241591471),(514,14564352151),(515,1040428282691068039),(520,136904701403248),(521,1139547609687916630),(522,62128312811537),(523,71031291808897980530016319),(527,5132046387854874449930519222960198),(533,194620672491619),(534,129204361674891),(535,8928800659505587011646),(537,136902151200928),(538,16242229475),(539,16242262243),(540,16241311845),(541,1139532215182966941),(542,864791741755744320),(545,1080949682677350433),(546,1121528813870047398),(547,35667370430758768689668134),(548,4353895526037841174575),(549,133603616317610),(551,128106460790951),(552,480376050129910541991885815946),(560,139100771729565),(561,106115422896285),(563,133056611369071),(567,9298276038364058402992),(570,2596457949944827000563421409927250),(571,1053909390396850243),(575,8855491099955487432747),(579,517963990765625373),(580,1058470170803527855),(583,562985691509096496),(590,1135039063265132748),(591,1121523866068074647),(592,9335151513209727836338),(602,302093037066671931799896522784),(603,1135012665119735840),(606,8597218681173656813710),(607,139104933011682),(608,569508637475714972707143147578),(612,139104529948859),(613,15705006203),(615,16913399937),(616,1135039057962860576),(617,58639654547861696991608970),(619,100067236323391),(620,136905506840755),(621,102266796204086),(622,16376553667),(625,103366643605651),(626,133605830836370),(629,7969822200590991827094),(630,139100771664029),(631,544983938725314577),(633,9187564043223495475352),(635,52593992161863209826377774),(637,9187564046524177907889),(638,9335043381186522202265),(642,130307833176253),(653,1139544312159985847),(654,9335137998014611202235),(656,599235519286216917704680005694),(657,72544035543945052127453272),(661,481935743771074586),(662,684609271203635233),(666,127005338452103),(667,16712098018),(671,138554706378815),(672,1089972277175697527),(673,1116994972370542650),(675,128655343706179),(679,4612235521361185693788),(680,606627495841284146276619214903),(681,16643973210),(684,819740904289386529),(685,4722915985253485469751),(694,4612231017209520439343),(701,1099011914573775035),(702,58639802121809339134173318),(704,4243192539750297198647),(707,1058448728581857422),(709,508942495779250208),(711,14351864145614343323654),(712,8892389116999019921579),(713,4243147501554396225561),(714,139104932790455),(715,128655075237994),(716,12550856861),(717,138555109081181),(718,85772108693537),(719,127008760971415),(720,12064621030353373036610),(721,3187043),(722,1139547611231617208),(723,133602944950422),(724,819723857564188704),(725,1085464276884332678),(726,563014831990071358),(727,15705358563),(728,2028466291749516060052333485178886),(729,3187015),(730,16107036719),(731,508963388580814922),(732,2292159898610926742703634253226018),(733,38992100843584694522404889),(734,14832705692),(735,12550750362),(736,124804368777350),(737,1035908187906162790),(738,1089951383434608754),(741,1094498966815842487),(742,133605831155925),(743,9298212957725321977899),(744,1080944184179867760),(746,1427417854162581457445396562946634865632149570),(747,12483256398),(748,702641815480746012),(749,1116972981198831736),(750,1053922586415644778),(758,657604719695413264),(787,6862977013326143496327),(803,977397680795295905),(804,136905506881689),(807,56220991152793109005983802),(808,138548666663001),(809,131953878589552),(810,1035911484024758359),(812,9335119983613819355194),(816,8965959893568273334406),(822,1080969475363045439),(831,160629894382547443879281153818676974141446),(833,563010982424281168),(844,16712007869),(846,1085496716571312273),(876,8965964399369407094918),(877,133047014588483),(896,15704973435),(900,545000431937011782),(907,102265051127866),(908,1094477526070411414),(910,5132046383623117748109281030422668),(911,720660613043462279),(923,131951596798041),(927,16980345017),(928,62127709175878),(929,16108011631),(930,121510599205058),(931,35667370430758769427931215),(932,131956831797359),(933,4722659247634904252433),(934,35667370426252419142180911),(935,4501523517975896219677),(936,128653061865561),(937,7121289990348647784615),(938,126454307151900),(940,544971292731129894),(941,4722911482203211235383),(942,837736055506984977),(943,1058448728514674830),(944,463901001410535466),(945,4612167953620597694493),(946,7084333434208688529440),(947,131951865233501),(948,6973621448971180490896),(949,576509136116850705),(950,4353697344013394558998),(951,105565599940671),(952,15704998011),(954,15436030071),(955,16644882551),(956,16913350779),(957,136351656632407),(958,16644489335),(959,102264782659642),(960,102266258858047),(961,76171476923422913241735200),(962,4501500997777259741239),(963,1139543212648317149),(964,109962371203209),(965,4243161012903638130713),(966,463919145969770518),(967,1139543212648366288),(968,1139547611231568050),(969,1139543212648317130),(970,85772108242972),(971,80273610948694),(972,106115422748829),(973,8523269561548874596490),(974,14832787611),(975,1116971880478531599),(976,80273610948698),(977,1134987379708313724),(978,864771402066083904),(979,837749804301860922),(980,837755852756664378),(981,7919394838),(982,100615448510488),(983,105565331054656),(984,819735405792378934),(985,1094503917570834570),(986,562999985160208413),(987,1040432131183337622),(988,136351656386614),(989,1121496924475826326),(990,12550791307),(991,103916399681686),(992,1597526),(993,14315123807345938333762),(994,136351925067834),(995,1139516821147631770),(996,103366643826827),(997,1040455772226838663),(998,102814740168794),(999,105565331505215),(1000,1121515067021918378),(1001,4766846634117124281080467765526560),(1002,309521584070639497802768932919),(1003,86321931640974),(1004,133053792837696),(1005,1085473625686343855),(1006,481939042305957930),(1007,1094504467595583658),(1008,9298280537558256320614),(1009,4501523518525920698394),(1010,8670843516337842946223),(1011,1139547611231748312),(1013,136904768413846),(1014,563016479982411856),(1015,136351656714294),(1016,1121529914053157080),(1017,1089999768187756719),(1018,76171182126824894981734459),(1019,1040432130981970062),(1020,16912195662),(1021,4280162589091381600311),(1022,8929061886975671803965),(1023,9335133471323024785552),(1024,105564794118208),(1025,15503745190),(1026,783706608773414958),(1027,15435948118),(1028,80273610948686),(1029,136354877939814),(1030,3837386685927263756335),(1031,1117025214578606256),(1032,545000433883217976),(1033,16644964481),(1034,102816686727315),(1035,544971292731113504),(1036,132505715417264),(1037,1040455772025577647),(1038,545000433883209784),(1039,4722911475606074622008),(1041,50583440990240),(1042,517946946456313882),(1043,6494024117452704669832),(1044,517946396499173398),(1046,16241401970),(1047,12550873242),(1048,35667554709024130031992854),(1049,563013731203162171),(1050,7969682573058819367047),(1051,35738087718941),(1052,55616491349509745386061958),(1053,1139543212648005808),(1054,106664910053514),(1055,563012083009683516),(1056,128655075270710),(1057,680106771759169623),(1058,571996609764109536384279568406),(1059,96768768565387),(1060,1116998270905163831),(1061,85771571404816),(1062,837753103238774817),(1064,4722911482202070376473),(1065,1085497266260017296),(1066,133603280773274),(1067,563016478237351961),(1068,1139543212648317098),(1069,35667554709024130099240998),(1070,990878239617589387),(1072,1116999922856960055),(1073,36876591447815424003498039),(1074,139100838338653),(1075,16980476124),(1076,121504155754576),(1078,1085497268072218825),(1079,481935192135704590),(1080,9298253512661957206095),(1081,1135043461780512846),(1083,1139544860908855483),(1084,129205167055002),(1085,48382739742737),(1086,15704383535),(1087,864786796167815192),(1088,5571448169104866164774),(1089,7084252354570109820987),(1090,8855306453475109773486),(1091,1035913683047768091),(1092,8744306190573187448874),(1093,977397681063780546),(1094,37783433413511580656353362),(1095,15435948079),(1096,16712007896),(1097,8670811983992216232071),(1098,1058470169796796554),(1099,15571148995),(1100,70428304345846849644978223),(1101,58639802162356030840946826),(1102,136351924822074),(1103,9335146996967327498440),(1104,8633923006042299809963),(1105,127558852821209),(1106,8486326530506415587462),(1107,684627416971264024),(1108,1040432681274704047),(1109,616567893004764974338412437542),(1110,12953452704),(1111,1094477526070509718),(1112,1094477526070542490),(1113,138553901154415),(1114,16644776141),(1115,132504104591520),(1116,136905372786883),(1117,14564253830),(1118,134156727894237),(1119,837731659003936800),(1120,576511335677034521),(1121,553993337540182041),(1122,563017029738184778),(1123,126452226637917),(1124,1094498968359362743),(1125,4722884457306039967806),(1126,16108044399),(1127,544997684231471129),(1128,127007620407462),(1129,7084369463005371957271),(1130,56220658998787250755944480),(1131,76473413397078770611323054),(1132,463919145969901590),(1133,16443170982),(1134,563012083009675324),(1135,100063276326966),(1136,15705358447),(1137,126456320450662),(1138,62871485144761566481203340),(1139,1121528813870252208),(1140,770182610516664370),(1141,1116998272919207993),(1142,16443203754),(1143,563012081130143773),(1144,1035927981665894553),(1145,770182610449481754),(1146,8928800659505586618415),(1147,16309305554),(1148,136905506963639),(1149,4243215057748501389391),(1150,4353895520541424082966),(1151,292768064666533913),(1152,1094478076094898330),(1153,481935193411149850),(1154,1117024657037000736),(1155,136355548889177),(1156,693638465322098830),(1157,693638465322098827),(1158,680108420825276486),(1159,4464643538427195088921),(1160,463918595677020185),(1161,139101174431901),(1162,139101174456477),(1163,562985691509047338),(1164,68725584363552),(1165,69822365957758153963716671),(1166,136347495669789),(1167,1058442681200525451),(1168,576510785988329501),(1169,594269253052257689181245603902),(1170,136905506832567),(1171,102816686727334),(1172,1121528814205984976),(1173,3948067152569081397327),(1174,1040434330609311919),(1175,576509136116908049),(1176,475425499119963077404219588671),(1177,128102769434758),(1178,1121530462130856089),(1179,1121528813870399705),(1180,105563317993505),(1181,515044718053493116103726055562),(1182,12483256440),(1183,1135035761172635702),(1184,864787345521631265),(1185,133606435250386),(1186,9298280541963685781680),(1187,136905506832571),(1188,136903694917825),(1189,864793393237540897),(1190,50583440990233),(1191,508965587872505926),(1192,7545363418564829420328417107804242),(1193,563014832191529022),(1194,136905506881729),(1195,116009685147786),(1196,16980345011),(1197,15704932475),(1198,8670987639222433071242),(1199,4501523500381562552346),(1201,9150666051479267770566),(1202,15705071739),(1203,47833453879321),(1204,8523413684433464967302),(1206,8855256858896579870752),(1207,35737819283481),(1208,139104530170049),(1209,5608328160749201588246),(1211,4722915982503162921015),(1212,506398982832490800655398712689931854708818),(1213,576523981403512894),(1214,8855139765306268057628),(1215,127558852821192),(1216,132505983885488),(1217,136354877866095),(1218,8633918497494601515146),(1219,562985691509030944),(1220,134706482872440),(1221,4353827965996921970713),(1223,133605831123122),(1224,4722897966455654572094),(1225,8892375600152152965314),(1226,1094477526137757862),(1227,544971293200973849),(1228,8486367013419199496214),(1229,102814740168732),(1230,124806851911818),(1231,16107307089),(1232,47834259185689),(1233,1139547611231650008),(1234,105564793913407),(1235,133603012305043),(1236,75264635322574957228515506),(1237,1139544862452744379),(1238,770174366729855055),(1239,131954280898624),(1240,136902151110809),(1241,1094503917570941103),(1242,837749804301860987),(1244,972865490711134344),(1245,128653330341916),(1246,4464621029226359300121),(1247,68724845707293),(1248,126456051982423),(1249,105565599522880),(1250,702640715297652768),(1252,66526292607008),(1253,1121528813870399688),(1254,56825306493165181198278796),(1255,8375339773454902059063),(1256,109407245885465),(1257,864774697379110967),(1258,4501523517975896342554),(1260,9150666051479267565703),(1262,1116971880478679073),(1263,1089955232597753970),(1265,136905506881719),(1266,1139543212648112304),(1267,16980475997),(1268,1085463728873414798),(1269,1121530462466408600),(1270,3800425643785434095641),(1271,136355079987412),(1272,134702725046426),(1273,139100771770507),(1274,1085473625686147217),(1275,139104396075228),(1276,1116981228810993680),(1277,1116992773347090489),(1278,1094504467595583690),(1279,35667370358692378021806087),(1280,576525631207882811),(1281,1116981226327212048),(1282,1116995522328051832),(1283,1044962122311057582),(1284,1139544862318362829),(1285,12282282134),(1286,15503646855),(1287,9297996732713990045728),(1288,139102986404025),(1289,1121528813870227632),(1290,1121515617918664857),(1291,1121502421899804825),(1292,136905372664009),(1293,139104932921527),(1294,139104597278907),(1295,139104932823227),(1296,136905372786904),(1298,842273746773524627),(1299,4759777935007897280534),(1301,126456320352314),(1302,974903),(1303,106115489988765),(1305,1094477525197996179),(1307,139104932790425),(1311,126456722677824),(1312,1094477526137757831),(1313,1116979029653635192),(1314,6604483882421463040082),(1315,58639802121807689665306758),(1316,83572547919905),(1317,4353954082180255375410),(1318,139101174431904),(1319,139104932790456),(1320,139104932823228),(1321,129205167120523),(1323,105565331505198),(1325,136902151200944),(1326,139104530301116),(1328,5756041752418271633441),(1329,76473745654662473696542925),(1330,1040433231030509718),(1331,1121530463808970936),(1332,76473450376141908490027165),(1333,106115490054301),(1334,977397131307974850),(1337,136355549880537),(1339,128655075172406),(1340,1121515067424571552),(1341,4722915982504236867646),(1343,105563586428961),(1344,9298275971834007191584),(1345,819741454247182390),(1346,38690090632493787752112145),(1347,576508586428203033),(1349,68725382848541),(1350,69822365953250156289835071),(1353,1058448728716075162),(1354,563016479981961241),(1356,6973418749048488607773),(1357,129205167079563),(1358,842274297670328455),(1359,4243142982560129671193),(1363,1058449279075868826),(1364,72846377854976078946623630),(1365,14564352146),(1367,8633913992245169733770),(1368,1085463728604979342),(1369,129207784259722),(1370,12953297049),(1371,4464643538428000149526),(1372,1053945679448522926),(1375,103366643761299),(1376,517963990832963606),(1378,837769596718465051),(1379,16106864721),(1380,105562780581921),(1381,1121528264047395016),(1382,139104126623791),(1383,105562780680225),(1384,36876296263881447094837295),(1386,1053921484755968033),(1387,1139547611231649980),(1390,35667554925223303646330918),(1391,8633913992245169840270),(1393,1040432681274695830),(1394,3549842628615114374820126641283122),(1395,105563317551137),(1396,6272586602631016144947),(1397,1040450824424702118),(1399,702645110793838625),(1400,1139544860371943580),(1401,1053947876122378273),(1403,571996609764109536384212213782),(1404,16913244361),(1405,128655746261056),(1406,15704383578),(1407,100615448510550),(1408,100065759912075),(1409,873799495061913738),(1410,126456723005504),(1412,15435948122),(1413,138544371318816),(1414,864776894657339417),(1415,62128313196576),(1416,702611575152427067),(1417,12214788186),(1418,102266795933759),(1420,56219330774669348005593143),(1421,96768768688283),(1423,842261101517365390),(1426,133605830893746),(1427,864787345521631296),(1429,1135039612953886896),(1430,864749957629435968),(1432,106664373141647),(1433,4722659249284775673885),(1436,133606770761839),(1437,3800470679781707866150),(1438,16309305531),(1439,16309174461),(1440,12550873258),(1442,576511335140163601),(1443,1135033558256771143),(1444,132504104468625),(1445,105563585986593),(1446,127008760971398),(1447,136905507012801),(1448,14832787602),(1449,1094503917638443174),(1450,3948044634570407501871),(1453,792729752423284875),(1454,9150639005139001679915),(1455,16644055130),(1456,103366643826849),(1457,12550873249),(1459,1080949679992610849),(1461,16106790929),(1462,138548934844507),(1463,134705946517679),(1464,8855139784000583221276),(1465,12416393279),(1470,7084333430913241235519),(1471,4169459600052776476686),(1474,1135039063265132714),(1475,105565600006207),(1481,409875948830457885),(1482,1121531011081502914),(1483,1053944579198673062),(1485,138548129538064),(1486,1035933479626129471),(1487,119311240331438),(1488,100067235807295),(1489,16912711773),(1490,292768064398032928),(1491,562997786405216281),(1492,7158178969948368552070),(1494,128653062004760),(1495,121504625524768),(1497,819750799357239312),(1498,1121528814205984944),(1499,106115422748825),(1500,136902151110816),(1501,76473561182700542774075563),(1502,96768768688143),(1504,139104932954299),(1505,1139516821147566240),(1507,1085473625686270105),(1509,56825417187140972093505674),(1510,1139544862318485692),(1515,136355146301551),(1516,4722915986902954262575),(1517,74962256293718161576345774),(1518,138554169589871),(1519,139104060145757),(1520,16913465473),(1521,103366643630227),(1522,9150404799260976144438),(1523,102816619511958),(1524,1040432681274720431),(1525,136349643120727),(1526,10201538649),(1527,16644243545),(1528,12617998483),(1530,7969822190145430036616),(1531,50033282474013),(1532,9150287688078612643899),(1533,10201276494),(1534,1103448437078818872),(1536,1089954680358510679),(1539,102816686727318),(1540,127555698098265),(1541,1139545409590984898),(1542,292188609947429303471884066854),(1543,1085473624947146798),(1545,75263159416379038799962248),(1546,84122774093878),(1547,14564303000),(1548,517963990832963654),(1549,563016481593212990),(1550,549504033309188158),(1552,4058765635258407272490),(1553,1035927981665935530),(1556,596758433233301061579059953696),(1557,129758144512204),(1558,66496823744058005491163275),(1559,134703127953584),(1560,100617059221639),(1561,37783433413509929845137437),(1562,1121523315305275567),(1563,85771571306524),(1564,576527278931632160),(1565,139100771729562),(1567,576510785384718368),(1568,819743103312715800),(1570,12349530259),(1572,106114684551321),(1573,14027415690),(1574,8633913992795529527434),(1575,83570467921944),(1576,616550965829870257711049015436),(1578,133602945056915),(1579,73449327915567977048694848),(1583,828762948696924295),(1585,549472143847800858),(1586,139104932995265),(1588,12483674158),(1589,9187564043226314096814),(1590,569508637365048019613859307578),(1591,1139547611231748280),(1592,3984978655114472939567),(1593,73147096181407600773398553),(1594,119307213283462),(1595,1139516821147631786),(1597,8928800659505587011643),(1598,1139543754282836055),(1602,517946396499173414),(1603,12550750369),(1604,8633913992795529732231),(1606,106115489988753),(1609,139104530219195),(1612,623985859804967667872587481233),(1613,576527830432464955),(1615,869298093920878737),(1616,1990851),(1618,1099011913835569335),(1620,132502896590993),(1621,9150373284511226986587),(1623,414381198463688730),(1625,8965959894120512241802),(1631,562985691509096480),(1633,4611978786491987329056),(1634,16242262139),(1636,139104530170013),(1640,4501523500931586908186),(1642,16711688349),(1643,563016479982411808),(1644,15704383574),(1645,7449788463),(1647,4501523500931586908202),(1648,562982942729912346),(1658,6789122481387425939592),(1659,9150639005139001606187),(1662,977344347165614102)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076594 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a940de87c70a7d 0x30ec29f41bd80e6 0x222223cc0730d4a 0x1cb40ce817d066e) (w 0x317c39d841703be 0x1714018883d0316 0x48408f8711051a 0xb04337868b08f2)) (q (w 0x1b740de86bb0692 0x1a940ba85770ae2 0x83435241bd80e6 0x6f2146c1bd00e6) (w 0x1a2c16086bb06ca 0x4de09b8733051a 0xb241a480db0d15 0x10bc09bc1370cde))) (q (q (w 0x15c09b88f4837b 0x2a12146c82d0cde 0x3c4047442f82b6 0x79c0ad876b0e96) (w 0x6f203ac07506e6 0x2ac40b9408f905a 0x7d401b40f183ba 0xbc014875e806f)) (q (w 0x4dc13989908053 0x14ba0b9c6f30e5a 0x6f60d68b4111da 0x24a40b48c730e71) (w 0x108c09b836b07b2 0x10240a585550916 0x15e425687250c82 0x1bcc09b82730e66)))) (q (q (q (w 0xf644df41e78c3e 0x52c47781e702ca 0x1a943798641054a 0x58c0b6882d0e76) (w 0x5b62a5828105c6 0xa740b681f50a41 0x1bcc08586bb19c2 0x14f4146813704e6)) (q (w 0x58c456410b905a 0x79e027846682db 0x79c23389e50751 0xb5c34541e7853a) (w 0x5f4113830317d2 0x12b45e683a90e4a 0x4dc25d86f308ce 0xa340fa86bb03c2))) (q (q (w 0x21b42818a68854b 0x12b42488bcd0e4a 0xa9436e86f308ce 0x79c0fa86bb0ffa) (w 0xa041468c63053a 0x20b463d810b0e76 0x15c64d410b80ae 0xa964c8872c83cf)) (q (w 0xa6421b81d108a9 0x128c0474299954e 0x1cea047c6f300ae 0x1c0c3888c7d067a) (w 0xb5e3798373105a 0xca219ec0e315c5 0xb5c212432983ea 0xb5e3798373105a))))) (q (q (q (q (w 0x1aec30f81f51891 0xb5c0a5815d02b2 0x20b43798521051a 0xb5e02b813704e6) (w 0xb5c2fd81f70475 0x13c152423b851a 0x109448c836b0e76 0x1c44379813704e6)) (q (w 0x7dc3818c01105a 0x56c16b85fb051a 0x23c399823b0d76 0x424085404f8c3e) (w 0x161c4ef86a50292 0x13c0b2808300fa 0xa34654819d03ee 0x9cc15282d70bf6))) (q (q (w 0x20b438886f3026e 0x20b40b98710811f 0x1ce43f6873a8217 0xdac21a8c130256) (w 0x1714040818f004a 0x1f5c085807d0d3a 0x1aec04781570c82 0x1b740fb8ab10476)) (q (w 0xa3404187030e22 0xb5c2fd804f02ca 0x1bcc02b882d0a42 0x2a9a027c13704e6) (w 0x239a047c2af0232 0x63c449410b86d6 0x4de5a08be88257 0x39c06d8b270fed)))) (q (q (q (w 0x1ab441e41738f6e 0x36c3db8173035e 0x10b41108b0282e7 0x36c0b9818d0d5a) (w 0x15e20b9c0db0cb6 0x87c11dc06715f6 0x1f6406d8173198a 0x36c62b427381b6)) (q (w 0x36c32d818d04e6 0xa961088be8851b 0x2d342138b2d08f9 0x1adc0038afb0d5e) (w 0x8440b9895b033a 0x9cc0c6828d0fee 0x1edc41e80db0cb6 0x9cc32d86ad0422))) (q (q (w 0x434316427381b6 0x188c0188614851b 0xea643f857885af 0xd861b08aa91855) (w 0xd861b0859112fd 0x1a741ecc7890146 0x5e465481f71562 0x7430c861d0106)) (q (w 0x12c425684a30c36 0x10262bb86110952 0x5241b0857d0371 0x183c20388a7022a) (w 0xe0c3c488270702 0x32a40fb80831562 0xe0e495861a8703 0x6b44a583ad1935)))))) (q (q (q (q (q (w 0xe0430c85130706 0x2cc204858d06d6 0x184c1658ae70296 0xe065248ca90c22) (w 0x131405180250589 0x52c0fb8ab10702 0x9121c0ca490106 0x310444885171092)) (q (w 0x52406980e70c0e 0x229c63a82c5022a 0x2840bf802500d2 0x52c05981dd0146) (w 0x292404186130596 0xb1615d8af88147 0x454063812d025e 0x1fdc2db8618818f))) (q (q (w 0x18c0a483331602 0x1e2406388a7022e 0x18443098093004a 0x25da063c1d10106) (w 0x39c1d686071882 0x229c08a81490b7e 0xb2c05984090b1a 0x292404186130296)) (q (w 0xeb42bc438383a2 0x5241a0811908cf 0x62c017818f1882 0x31c04e80690706) (w 0x52c05984090b1a 0x187452480830596 0x326a017c0a30702 0x252c1d686070a2e)))) (q (q (q (w 0x183c0a1811908a2 0xb2c05984090b1a 0x77c05186130296 0x1c5248083005e) (w 0xa45d640a38012 0x310428b8579075a 0x5243d680298c0e 0x10242c680070146)) (q (w 0x20c30982cb0296 0xabc27140a39492 0xf1c4488bea818f 0x3ac06384668707) (w 0x292405984090b1a 0x145c0a58c410596 0x4a23cc6130c0e 0x1882259c117022a))) (q (q (w 0x14c628813310d2 0x52423c87ad0042 0xbc0ef80a30966 0x52c16580b30c1e) (w 0x14b452480830c26 0x103a017c3810c3a 0x33c119834b0162 0x10b401080950266)) (q (w 0x5c430c409580d2 0x7440c6824d097a 0x3ac034809b012a 0x184c16580b3114e) (w 0x52c01783810c22 0x50c0698a490106 0x2540738478812b 0x45c08a88a6812b))))) (q (q (q (q (w 0x2cc0a580950292 0x25652480830596 0xc5c027834d13f9 0x181c18f855b070a) (w 0x2abc04b8451006a 0x20c30781df03ba 0xd60038c4b0012 0x62c0c783410af1)) (q (w 0x252c1d68073006a 0x10242c681490232 0x20c165814b0166 0x25401783811492) (w 0xbc0748028805f 0x2924204858d012a 0xa630982cb0296 0xeac02b821508c1))) (q (q (w 0x181c28b858d0af2 0x145c233861301d2 0x10242c680e90c0e 0x184c0a58a490166) (w 0xbe165802910fe 0x21fc30984090f09 0x52408c83ad0052 0x1fc16580b30296)) (q (w 0x181a01aca49005e 0xd601780351416 0x181a04aca7b0c25 0x18640c8809792ee) (w 0x4641d68035012a 0x163403f802f0292 0x52c52480b30812 0xb2c014887f0c26)))) (q (q (q (w 0x102401483a8805f 0x16340a58a490596 0x15c159811c806b 0x183c1d683ab175a) (w 0xffc65740958166 0x18840f582fe8147 0xd428b86070a12 0x184c165802f012a)) (q (w 0x14ac1fc8cc8819f 0x2cc4a580a30c46 0xbc04a803505fe 0x33c30d83370c26) (w 0x16641658ae70c22 0x2cc01a85170c0e 0xb2c01780950c26 0x184c2cc8096806b))) (q (q (w 0x10242c682cb10fe 0xa40a58a490166 0x25e165802f012a 0x163430982ff03cd) (w 0xfec1fe87c28147 0x14dc1e48620819f 0x186c21883ef06ae 0x1814308861316aa)) (q (w 0x4741de8578823b 0x163c2e38313019e 0x180c186831100c2 0x184430986170c1a) (w 0x444087861910fe 0x1e41b44061898e 0x10741b7836d0b62 0x185c30183ed07d6))))))) (q (q (q (q (q (q (w 0x184c1658ae70b1a 0x93c58040798c22 0x3403d84e50292 0x186c11c843112ba) (w 0x43e3088333066e 0xfe41ff8cc90c45 0x1634030807907de 0x1814051810f0222)) (q (w 0xb2c57386190212 0xee41f740618296 0x18420d841906c6 0x25c4a580a3021e) (w 0x102430c80350212 0x2b9c0a58a490166 0x25401486110c26 0x25453d82cb005e))) (q (q (w 0x184c014887f005e 0x292416584090b1a 0x319430e40298296 0xbe2c285890c42) (w 0x2c201ac57f0c46 0x13e42504061845a 0xb7c225882f0522 0x13e45dd4079855a)) (q (w 0xab403c81f50896 0xbd4178848880f3 0x17c1a28488812b 0x25e43b82ad154e) (w 0x28e1568121154d 0x4c0c781390ebd 0x25404b84350146 0x2c455381ad157e)))) (q (q (q (w 0x7d40a68079055a 0xa5c09d814c80f3 0x1e40fa82ad044e 0xb7c5b182e280f3) (w 0x1a2203cc2ad00f2 0x2bc06840978b12 0x9e411a40a3876a 0xab448a82970146)) (q (w 0x28c11088d68147 0x1e427f8c65055a 0x2ce2c4870e8147 0x1c4a051c0a3143d) (w 0x15c385870f066a 0x1d24250804f1196 0xe1c11682211026 0x36c00b801505c2))) (q (q (w 0x3460518079055a 0x43e30e80d50d11 0x36c0b4887b1765 0x248430a41118296) (w 0x2fbc0a58601005e 0x47606889150146 0x245431489210d01 0x47406a87ef01b6)) (q (w 0x5c0518bef0296 0x1bd208ec0d101b6 0x61447e824504c6 0x2fbc088801d0efa) (w 0x1e406d80170146 0x1bb2088c0d1023a 0x44440585f50ed6 0x28c5f780d102d2))))) (q (q (q (q (w 0x1df447e86108223 0x2fbc0888619023a 0x44606d80170146 0x44434288fd0cf9) (w 0x1df400b8bef023a 0x1a02088c0db0146 0xe1c3ff411d9196 0x36c33e413385c2)) (q (w 0x2f943f7892e8273 0x4e406d80a3002e 0x36c2f281330296 0x472099c079055a) (w 0x1324344804f0b06 0x5c156801513ea 0x4e425880a30d1a 0x4cc03c80db0cae))) (q (q (w 0x256208ec13302d2 0x4944084133975e 0x2e84560871304c6 0x5c4b980db1582) (w 0x47406d877d00f2 0x132402780a317de 0x4ce0998ab8824b 0x42402b87e30c29)) (q (w 0x2f341fc8227052e 0x132402781330a3a 0x2fbc09280d5005e 0x28c03c82ad002e) (w 0xbe0a5811d01b6 0x1d9c20a884b0841 0x5a40a589150842 0xbc051881317de)))) (q (q (q (w 0x24542de8bda823b 0x6dc2408877070e 0x2d04116882f00ba 0xab417080db02fa) (w 0x47405180790222 0x11fa088c2ad03c6 0x31a45ae8c650b12 0x4962c48284823b)) (q (w 0x19c08e857f0b9d 0x10cc033411d837e 0x4cc5e18be08267 0x4ce0ce811d00ce) (w 0x321a09cc57f0e51 0x476099811d033a 0x19a099c2a900cd 0x15fc3474035806a))) (q (q (w 0xd20a6c06701b6 0x53403380d50156 0x4e43b0814c8157 0x2f8413c822714ce) (w 0x72a0b8c06703c2 0x31942b585690f3e 0x7842c2811d00ce 0x4740b881b783f2)) (q (w 0x9e4442417180ce 0x5c40df80671026 0x5c4120806682e3 0x72e2bf86a882e3) (w 0x337a0b8c22302e1 0xf9402741e78aca 0x5340b8811d03ce 0x72c22085af053a)))))) (q (q (q (q (q (w 0x119434c41eb8266 0x7ae5f081eb0272 0x11946358b4f086d 0x1d8409c422381b6) (w 0xb7c0f081bf0446 0x19c0f58be104f2 0x1b820f5c14d023a 0x262402742418b0a)) (q (w 0x78e0f18066849b 0x1fbc01a8bef0b75 0xa1603380db002e 0x78e03382b703c5) (w 0x19a156c2b700cd 0x159423d42f58222 0xcdc5af42ff8ad2 0x494105811d05fe))) (q (q (w 0x4960f5806718ca 0x6de03381b703d5 0x19c1568c2f0abd 0x7ac092848b036e) (w 0x6de4508c76824b 0x18fa0f5c5890d45 0x1624391420b8b12 0xc4608680b285ff)) (q (w 0x2c4033852714d5 0x6dc0f583110416 0x49403381bf02e2 0x1d8417f8a070516) (w 0x36c2b281eb0412 0x10dc02781e1023a 0x5c40db81250346 0x2bc208ec067037e)))) (q (q (q (w 0x13c43c88ad7074e 0x19c0b18a9f009e 0xd417a81eb002e 0xb8c16f825b04fa) (w 0x5c403380db023a 0x225c368411d824a 0x36c08e809682e3 0x19c15b812500ce)) (q (w 0x68e27c8286823b 0x133c092811d1025 0x289c027411d824a 0x252450c8308824b) (w 0x7c44458458836f 0x5fc0c281391172 0xa1e0338c65029a 0x91c1048b610395))) (q (q (w 0x31940a6856b0ace 0x8c417084f5009e 0x1c52145c06704f2 0x15fc37242e38afe) (w 0x19c63281b705eb 0xc4613c8066836f 0x35411382870515 0xebc2928a15006a)) (q (w 0x36c00b81b70a52 0x19c63282f5029a 0xc1c1818646836f 0x72a0dbc067036e) (w 0x6142b585671062 0x2d840338c65029a 0x2ac17081f10272 0x319418880db002e))))) (q (q (q (q (w 0x13d402781b700ce 0x19c188823105c2 0xc4429740ab844e 0x159c45541b78156) (w 0x299c09c81850ad2 0x31940a680ab0622 0x4e60db845d00ce 0x4e40278cfd05c5)) (q (w 0x36c00b806718ca 0xc1c5cf413980ce 0x6160df81b708d6 0x285400b80d50069) (w 0x53406d8139030a 0x14c40338c6505ea 0x7fa055c0ab0622 0x4e60558067037e))) (q (q (w 0xb820bdc18102f5 0x244c09c820b1532 0x5ec02782090aca 0x4440f5811d0622) (w 0x36c0558097099e 0x209404b413980ce 0x82c086829d01b6 0xc4409c82df0572)) (q (w 0x19c267811103d6 0xbfa059c0ab0166 0x60425f8c6f1132 0x15a42b380b3009e) (w 0x133c06d811d012e 0x25e055831100ce 0x13c5af81e30509 0xab424880ab94ba)))) (q (q (q (w 0x25c5f0811d1026 0x138406a8124812f 0x36c3f7801717de 0xe9c5af803500ce) (w 0xd9424b82410612 0x19c5e387db045a 0x204c2b58097003a 0x28bc2de40358156)) (q (w 0x25c00e806703ea 0x158401a88130ad6 0x7403387db045a 0xd6409856b012e) (w 0x59c4f540ab8622 0x19c01a856105c2 0xadc055803509fe 0x2ae5f0803580ce))) (q (q (w 0x133a059c0671362 0x74059811d83ea 0xd4033856b012e 0x25c08e801c8167) (w 0x49601a80670ad6 0x19a09cc035099d 0x50409280ab1772 0x25c00e812503b6)) (q (w 0x2554033417b8ad6 0x79c0e541818156 0xa740c0804f0266 0xd40a6817b033a) (w 0x74033813904d6 0x4e6055856b012e 0xe941888b3f05bd 0x4e4033881907c2)))))))) (q (q (q (q (q (q (q (w 0xd405984cf0156 0x337c0e540b3824a 0x53416f829d0266 0xd403385650622) (w 0x13c0bd819d0156 0x25c00e811d0166 0xd601a80670ad6 0xd42bc40678352)) (q (w 0x2ae0438a04812f 0x21bc38940b390f2 0x289208ec72f00e2 0x49607385bf03ae) (w 0x2cc041811d0bf9 0x176c0558124823b 0x1c4a055c085010e 0x2ac3468a2d1322))) (q (q (w 0x2cc37a811d0e5e 0x28cc02740ab806a 0x47601a89908167 0x49601a83310721) (w 0x1eba099c8cd0af1 0x30aa09cc6b1087a 0xe5c4ec83070972 0x139447b8b5309b2)) (q (w 0x10c40048339031e 0x30ac25c81da829b 0xc1c0d7805b12c6 0x85c0cc8013060a) (w 0x8e42278431044e 0x10c4167849c82f7 0x3ce26580f28303 0x61606a802911a5)))) (q (q (q (w 0x29fa0d4c0290c15 0x2c7c0328083055e 0x251c324814b1556 0x1960a58bb709ea) (w 0x118c2ce81f314b5 0x4641578296836f 0x6a40ad81510c5a 0x19610a8065036e)) (q (w 0x26144ff80470009 0x4e431683370232 0x1acc32586bf0d56 0xf3c0a88afb0d5e) (w 0x72457981a902b6 0x2ae2002c03d0502 0x85403280050552 0x3cc2bc400581e6))) (q (q (w 0x1d8c33a4047806a 0x165c589819f0c52 0x335416c85790a2e 0x3cc06d83a310fa) (w 0x1463481c90296 0x2642032c035007a 0x6de35786b30272 0x2bcc0d4876f02b6)) (q (w 0xd4002803d00ca 0x56c03981b680cb 0xd457981a91296 0x1de03b86a8836f) (w 0x100a0e5c073162a 0x78e47088cd08ca 0x11c66a85170ab1 0x6dc06d81cb03c6))))) (q (q (q (q (w 0x11e03280050392 0xad43408b6d107d 0x7d41708689053a 0x285c13e8597033e) (w 0x72428b814b01b6 0x1a240fb8944836f 0x1a042f282a311ba 0x165c4e0819f0cea)) (q (w 0x5740e48517000a 0x19402381b70272 0x1b4419185f483cf 0x79c13a833d0eaa) (w 0x6dc09c815d02ae 0x11c03281c90a26 0x79e1ce8046836f 0x2b545648991159d))) (q (q (w 0x79c0e581b70596 0x15e20f5c035000a 0x72c0f5823b03c6 0x6dc032800501e6) (w 0x285a0f1c03503ce 0x251446641eb83e6 0x7dc09941ff91c2 0x7ac5c381b701e6)) (q (w 0x52c032804703c6 0x4ce01a81e7000a 0x2e1c09981ff0af1 0x6dc0f381e303d6) (w 0x3cc0028065008e 0x1a42023c0350296 0x2ec00b40658fea 0xe3444641338032)))) (q (q (q (w 0x1ddc21881b2836f 0x79e01a855a83c7 0x28020f5c7df009d 0x35430841ff806a) (w 0x14da105c03d0dce 0x21cc408423b8862 0x846108804e8483 0x13a10ac215009d)) (q (w 0x13d40274217842e 0xa1627c804e84d7 0x13a143c4df009d 0x10c4027428b89c2) (w 0xab626384368547 0x1082165c0350849 0x13c402742cf806a 0xbd601a851e85c7))) (q (q (w 0xe5217fc393009d 0x131c1cc4307898e 0xc4e01a84228623 0x13a18bc0350839) (w 0xd4169421b8436 0xc7e263843485a7 0x13a191c8c9009d 0x24940274345915e)) (q (w 0xd364a1804e8697 0x21421abc9a7009d 0x263c027436d806a 0xe0601a85d486df) (w 0x13a0ccc199009d 0x1734027438593c6 0x54e01a81528723 0x13a1c9c03512f5)))))) (q (q (q (q (q (w 0x172c0274395964a 0xe2e1c5804e8733 0x13a1ceca41009d 0x328402743a5932a) (w 0xeb6652804e8753 0x13a1dacc6f009d 0x23dc02743b9928e 0xf86649804e877b)) (q (w 0x13a1f2c5a5009d 0x12402743eb8a36 0xfb647c804e8093 0x13a204c4e5009d) (w 0x21c4027440f9966 0x106601a8782882b 0xeda0d9c4c70365 0xd440f43b7898e))) (q (q (w 0xfd61fa804e8837 0x1b6a048c091009d 0xd423a441d898e 0x108e01a8b448843) (w 0x21ca212c855009d 0xd461f4431898e 0x10d601a88ca8867 0x73a21bc8b1009d)) (q (w 0x137402741cf806a 0x113e3f3804e887b 0x13a228c955009d 0x1ecc0274463967a) (w 0x11d601a88d488cf 0x13a23cc0351665 0xd4543447b96a6 0x12265a7804e88ff)))) (q (q (q (w 0x13a250c0350eb5 0x240402744bb8af6 0x12fe59f804e897b 0x30e2262c0350fa5) (w 0xd40c344c9806a 0x7960f2804e830f 0x13a132c265009d 0x131c02b44cb917a)) (q (w 0x133e330804e80af 0x13a26ac719009d 0x131c66244d98db2 0x137e263854089bb) (w 0x2712270c9ab009d 0x131c01544e3806a 0x13964b8804e8057 0x13a278ccc9009d))) (q (q (w 0x68402744f58a6e 0x7ee26381fa8343 0x193a27cc89f009d 0x112c027451b806a) (w 0xfde1fb804e8897 0x13a28ec9b3009d 0x131c3f940b98172 0x10be01a842e8a3f)) (q (w 0x1d2290c03517b1 0x131c21c4075806a 0x149601a88c08873 0x1daa293c9a3009d) (w 0x2ec0274035806a 0x14a662a804e8177 0x13a14cc4c70531 0x8e402742a5854a))))) (q (q (q (q (w 0x68e0d1804e8473 0x13a295c7f1009d 0x169c027452d8c92 0x5360a6804e8a6f) (w 0x13a0bdc17b009d 0x1402741818302 0x11e023804e800b 0x13a29ecb39009d)) (q (w 0x8ec02741338266 0x8ee2638240809f 0x25a120c5b5012d 0x143404b44c78a26) (w 0x14fe5d182ce8a1b 0x23602280310119 0x1a3a160c2c1043d 0x1cc22a0c6810062))) (q (q (w 0x25a2a5c70d0062 0x119447045558952 0x157604b855b919a 0xaf22b2c9190c45) (w 0x159e0038085035e 0x15a634b84a90d41 0x15ae156844d0859 0x2d322b8c057012d)) (q (w 0x15ee0d78579855a 0x21400387f7031a 0x15fe3dc8ac08afb 0x5c287811d0cf9) (w 0x30ea2c2c6870b07 0xcfa2c4c11f0426 0x1e1c18f80a90876 0x6b424889f70cea)))) (q (q (q (w 0xa6410e458d8cf6 0x89c2af84b91842 0x4ec0a0829703ba 0x31433a83370562) (w 0x1614039857702ea 0xe340ce858d0d0e 0x2cec3424299802e 0xa640bf8a8d043a)) (q (w 0x6b400b813f0282 0x1cc0ba80c50cea 0xa66287811c843b 0x160e343821d0b05) (w 0x158c2b084971815 0x15dc255801c892f 0x7401886648957 0x1dc34d45638ce6))) (q (q (w 0xa8466f407780e6 0x16365fc86a68b0b 0x33422c7c4010991 0x25a2c8c10d0542) (w 0x31b40ba45a58a1e 0xdec2dc45a780e6 0x25344b782cb07f6 0xfe4167437b82b6)) (q (w 0x16de0ad80288b63 0xdea2dcc717059d 0x189431486390c5e 0xdee20087670c02) (w 0x19f22ddc8bf0d45 0x17163438689129e 0xb3a2e3c4350d01 0x23ec34245c9878e))))))) (q (q (q (q (q (q (w 0x173620082ce8b97 0x3140a583c70d02 0xdcc16545cf8c52 0x173c02685c68bab) (w 0x169400b45c7802e 0x143c2b845a580ae 0x1786088868e8b9f 0xc4a2fdc8370c51)) (q (w 0x307433e45ff87f2 0x1a2466a877d0c07 0xae448a89f509b6 0x54433b85e50c52) (w 0x52c062815b02b2 0x52c0e246058c0e 0x185e0ab86770c0a 0x18140ae8ab50ced))) (q (q (w 0x305230fc6170c52 0x4a404e814900d2 0xf2451b868c813b 0x20c04e836b0e8a) (w 0xfc1fc8017007a 0x187c2f2867b0876 0x52c30286170c52 0xe454184fc813b)) (q (w 0x50c39f8cf48c0b 0x2740a5860509fa 0x55c0e286768c0b 0x18160a586050c52) (w 0x284448945598ab2 0x56c33b46178572 0x1814303809d0c2e 0x187c2f2409d8ab2)))) (q (q (q (w 0xe8401e409d813a 0x55430385e50ab3 0x1816314814b02a2 0x19da30bc4b1012d) (w 0x1816314860502ae 0xa2a0ffc50f03fd 0x2ad4302461f886a 0x1a640db868c8c4b)) (q (w 0x7dc5c2844d084e 0x1f421681af0ace 0x12fc287811d0d0e 0x21740348b51025a) (w 0x52c0628a830f62 0x1a0429d80170cfa 0x20c3eb809d0d1e 0x189433b815d0bca))) (q (q (w 0x6de30280c9007a 0x8840268aab0c3d 0x38407e80ff045a 0x31406481b70072) (w 0x1f5c34080170296 0x19dc0ae85e50106 0x3fe302803d0c4a 0x19da0dbc2a30995)) (q (w 0x181c302815b02da 0x14ec301461f81fe 0x3354344877d0d02 0x187c33b85e503f2) (w 0x52c062815b02b2 0x181c302809d0d1e 0x12b404b409d81fe 0x180e04e898681ff))))) (q (q (q (q (w 0x25a302c2a30d09 0x10044dd4625927e 0x139c17a463995fa 0x19064ee86bc85eb) (w 0x191e34881570c55 0x190a324c3c70595 0x192e18989c9123a 0x18f435b84790d41)) (q (w 0x193e08e870a88f3 0x1c4a146c28d0d65 0x20ea32bc643021a 0xc84575465b83ea) (w 0x310421a86148643 0x197e30e8c4f01b6 0x1cc1d18c9f1099 0x2c32330c0db0296))) (q (q (w 0x179a333c1a902b6 0x295a337c62b02aa 0x2cc448f46738482 0x18ea345c0130326) (w 0x6a2352c6b502ae 0x8cc08046bb807a 0xc16182838a8db3 0x1d144c9878f15f1)) (q (w 0x1b6e1b582ca8717 0x7a36ec50f002d 0x57c1f1401f871a 0x2f7a375c5c7018a) (w 0x1494553821d0932 0x181c3e7811909da 0x1bac50a80a3002e 0x1cc2a086750566)))) (q (q (q (w 0x1a042e3867b013a 0x15c36e804d012e 0x1a3c04e85a88147 0x12660fb8a12843b) (w 0xfe41b58a630d1d 0xb3c16589190d12 0x22d4340867d161e 0x28e1e3809d0146)) (q (w 0x20405080690025 0x57435f408183ee 0x13b65678b9b07fe 0x15c0a388e903bd) (w 0x50c64c45258412 0x293c28082310202 0x1eea280c5310192 0x1b62275c0e309d6))) (q (q (w 0x1fec32345a982ca 0xdac189861f1696 0x6e22e3cba3002e 0x15402983550906) (w 0x20c0e885c70142 0x1545c2855c80ab 0x14cc0cb81f1089a 0x143c02b853109ce)) (q (w 0x170202ac08d002e 0x2ac45658b4d0ad6 0x293c118829700aa 0x41c01f826b044e) (w 0x3740a180e10466 0x14cc29884eb0b52 0x5942ac803d0106 0x2345d1892280ab)))))) (q (q (q (q (q (w 0x173a083c50f00ae 0x52c1894355919a 0x5a44cf81631746 0x119460482ce89d7) (w 0x58c0a58ba309d6 0x9a2275c27902ce 0x13ac2aec4ff056e 0x138a275c16704f2)) (q (w 0x2fbc0b181690296 0xcfa275c16709d6 0x4f219fc68111be 0xb6c54682ad01e2) (w 0xc4a078c13f0282 0xb242a0456b933e 0x177c1b982e48593 0x138c1e7865117f6))) (q (q (w 0xb962ce80db002e 0x158a2d4c4e906d9 0x307422188b70c2e 0x5c287805705b2) (w 0xb3a16cc4eb01b6 0x22b2221c31304e2 0x2fbc16745c789d6 0x110c0fc85c68c3f)) (q (w 0xb6616c82e51746 0x108a172c01500ed 0x1ba431b85f302aa 0xf413b83288b8f) (w 0x1a8c33788ee8db3 0x19be354862b0d2e 0x1b7628780f516e1 0x18dc2f9815511dd)))) (q (q (q (w 0x1b7438786e90e2a 0x2edc2ac86d90cde 0x5c02b8ba305b2 0xb6606d84eb05ca) (w 0x186c2d48cd50e5d 0x143c06d811d0d0e 0xf3c01a85f28b53 0x16a415a861502de)) (q (w 0x19f201ac0db002e 0x1ba45fd86110f16 0xd606d8017006a 0x1c5431186510f15) (w 0x36c00b80350d1e 0xb6406d8ab505ca 0x21342dd403589d6 0x2744b6867c82df))) (q (q (w 0x188c3f686208b53 0x5bc2d48a9f0c2a 0x7d45f7825b133e 0x335418d808f03e6) (w 0xb6455a8035115a 0xd606d801709d6 0x2b0438a8c1b0e25 0x15b4310431b81aa)) (q (w 0xdb22b6c6110c46 0xc6c25886f50862 0x5c5f7856d043a 0x2ad401a856319aa) (w 0x13ac06d82e505b2 0x87606d85a4806b 0x5f45668c0f0cbd 0x244c06d8017156a))))) (q (q (q (q (w 0x182215cc2b9145e 0x71430086150e9e 0x5c02b821d0572 0xd408884eb01b6) (w 0x5bc54f85a8843b 0x2b3400e81f303ea 0x96c13c817d17de 0x5c45682b705c2)) (q (w 0x13ac076811101b6 0x5c2e7821d006a 0x2684062416f81b6 0x5c58a838d09d6) (w 0xd4088816f01b6 0x1cc5268b730c12 0x13ac01a811102de 0x143c02b8c1c806b))) (q (q (w 0x1a845e686a282df 0x8a4116811d183a 0x1a5c287805716e6 0x307210ec0190d36) (w 0x13a440842b98a1e 0x143c353889d05b3 0x1aa413d82e58032 0x87612d8609043a)) (q (w 0xe341f783590d05 0xdb602b84350637 0x101c03e87d70025 0x123c32081e10106) (w 0x190c39786e1197e 0xf343dc82090f6a 0x47401e803506da 0x306a247c0730a1e)))) (q (q (q (w 0x123c35e83cd0636 0x9ec039803500ae 0x123e00c825b04da 0xc5a275c0730869) (w 0xf3427583ef06b2 0xe3402b827b0e7a 0xd661ff848e862f 0x77a247c26d0d1e)) (q (w 0x514009818f11e6 0x4c40288109022a 0x15c114822b026a 0x57c1fc86e50412) (w 0xd6401e83171746 0xb62028c019091e 0x1c5413d8713079a 0x64287825b00a2))) (q (q (w 0x1f5413d86f480a3 0x1ba433e86f703fe 0x14600c826d00a2 0x6a43058cc30c45) (w 0x1cc12d803500a2 0x81c30e4051843a 0x4d625484a30c36 0x642878057012e)) (q (w 0x173c00c420780e6 0x87413d820685b3 0x32143dc420780a2 0x57c4dc80d30786) (w 0x5fc18585bd064a 0x1154229897f1146 0x5f45e684b9055a 0x9b4114873f045a))))))))) (q (q (q (q (q (q (q (q (w 0x24340a4431784b6 0xfcc1f7810906be 0x128c3878907071a 0x20c0ff850f00ae) (w 0x1cfc10183f902ca 0x7fe01a8317007a 0xc5e0ec84810279 0x25fa192c3a7060d)) (q (w 0x76c2de848108e2 0xd6605f8145022a 0xd7e17e847102e1 0xd7c34580dd06b1) (w 0x11040588317031e 0x6e458d40b1807a 0xf400680dd017e 0x5144238c4c862f))) (q (q (w 0xe9e08e847886b3 0x5240a5815f0b8e 0xd40dc81d71216 0xf403980190a1e) (w 0xf2c4f781708787 0x16ac0a08b311372 0x11041e18ca903b6 0xd64156833907f2)) (q (w 0x29fc1d343c3807a 0x209c029812d0b8e 0x4fc07d81db0372 0xc5c1ac83c3028e) (w 0xc94058883b172e 0x8840be822b07f2 0x9b4114873f045a 0x96c01a803d03fe)))) (q (q (q (w 0x2c603980190a1e 0x182c09a82c30c41 0xd402b82070162 0x87403980190a1e) (w 0x1a412e40b180a2 0x20c3eb89cd1212 0x1d144dc40fb807a 0x8ac07d81430252)) (q (w 0xf404186c30452 0x2b240c1843b007e 0x1b0c1fc84c90296 0x6437a873f006a) (w 0x144058861104f6 0x4641938632807f 0x1b9c1c6882f0212 0x14601f80570dd2))) (q (q (w 0x2c61fc873f1745 0x25fc5d484b90671 0x5f457885bd0602 0x8b411480610e7e) (w 0x6b4156882f023e 0xf341b640619682 0x47c50287a30f9a 0x2ac43f185c6826b)) (q (w 0x18409a818f13b2 0x5140d682ad0162 0x5c3e481090232 0x8a4110882f1682) (w 0xf402b826d04f6 0xa443fb406196e6 0x2c41f941358f6e 0x15c41781090232))))) (q (q (q (q (w 0x18430a8613071a 0x2fba01fc03f00a2 0x187448c83c703e2 0x15c16b86230572) (w 0x293a028c6130c2a 0x13fc1344061878e 0x42419386008163 0x25620ffc29708c2)) (q (w 0x2fbc0ff82cf07f2 0x18541c680570162 0x6a430880510c26 0x187a058c03f006a) (w 0xb3a0ffc4010352 0x180420081ff00c2 0x185402880b10566 0xfc01a81a90c22))) (q (q (w 0x25c50f808c80a3 0x174c4a8842b0952 0xc3406782fb0b46 0x110460c841d0872) (w 0xe3428c850f00ae 0xfec1ff83f9002e 0xcf401a82cf07fa 0x6f41564061807a)) (q (w 0x2c60f88465126e 0xf405880610e1d 0x140402a4061961e 0x3074387405582ca) (w 0x13fc04640cf808a 0x13fc19587e0837b 0x143c4cf80cf183a 0x1540de801700ae)))) (q (q (q (w 0x1841e385310a66 0x2c419e80350882 0x13fc37b4061807a 0x14c20decb6b0656) (w 0x1ba45b581bd0c92 0x2f0424a81ec837b 0xf1c50a8b0b0562 0x1b0c0de85ef00aa)) (q (w 0x18601e80b100c2 0x2ff415885b10ac1 0xe3c37a83cd0476 0x2c600b850f006a) (w 0x3f4080832f07bd 0x140c61d813b0286 0x4720dec2270466 0x1ee4389872f0582))) (q (q (w 0x143c01a82cf079a 0xcf403080b1002e 0x6f42b083f9007a 0x1e8a0dec0610562) (w 0x7fe3d085db19ae 0x3f408280cd07bd 0x1adc619872e840f 0x171c08e87310c7a)) (q (w 0x9c103815f1746 0x63c3e5845b1562 0x143c02b808701c2 0xd404682ad002e) (w 0x27a103c03d067a 0x75c18389090b56 0x84c2df80bf03a2 0x7fc08f80dd0186)))))) (q (q (q (q (q (w 0x1ef400b8207169a 0xf419e80610162 0x1d7a04fc1bd055a 0x51408f8013031e) (w 0x27c04a81ad0b7e 0xab204fc03d0f7a 0x21c4ec818f0ebe 0x170408f85be8163)) (q (w 0x6f601e81ad112a 0x20c055899f1391 0x2e8a103c017007a 0x1f5c484856b0b12) (w 0x4c08f80dd040e 0x18404f80b106be 0xf419e87bd0882 0x202415c85d080c3))) (q (q (w 0x15c01e87bd163e 0x27e00b814b002a 0x250453f82af157d 0x63c04f808303ae) (w 0x41a04fc03d006a 0x8cc06683c715e2 0x3f40828119051e 0x2d340ef80270292)) (q (w 0x27c016845b0b3e 0xcf400b8035055a 0x27e030814b007a 0x27c3af80870379) (w 0x6f2058c03d0f7a 0x1ef404f80b1031e 0x23c53f409f807a 0x1772058c1ad1952)))) (q (q (q (w 0x52407d80e10aaa 0x84c1a9894100da 0xabc11a8131025a 0xf408c89f10192) (w 0x1e92036c14b002a 0x2c7c19c80cd94c2 0x1b453f808303ee 0x52c04f80b1055a)) (q (w 0x5c28787bd00c2 0x15c028803d067a 0x522030c03f006a 0x143c1ac806d9102) (w 0xd8449d409f8032 0x27c03e80b18d3a 0x7dc0bc8ab102fe 0x191c53f82090106))) (q (q (w 0x216a04fc14b006a 0x1a2c3d388b910c2 0x2e1c00c850f00fa 0x5fc0fb8407006a) (w 0x1aa207dc0831562 0x91c104829305ca 0x1a442e80d30e3a 0x6e44e58149001e)) (q (w 0x5fc07d82ad06b2 0x7dc0bc8ab10fae 0x52c00c850f0106 0x2e1c04e809f0192) (w 0x214a007c03d006a 0x4b40e889810a0a 0x45c0298b4d025e 0x41e15681b9000e))))) (q (q (q (q (w 0x1f5c2f6815d0f49 0x3f20dec18f03ae 0x120406e80a90082 0xf40d78b4d0026) (w 0x1f8c56740a99006 0x11940c4805709da 0x404084802708b2 0x21c070814901fa)) (q (w 0x41c0d781bd0152 0x27404f80c9001e 0xcf45c380190296 0xf40308035007e) (w 0x22e43c981fe801f 0x3842e0801305e2 0x9e01e81af01ba 0x1e842ec810d12bd))) (q (q (w 0x27e02b87b10f4e 0x29c48c89f70c89 0x29e2d58103078e 0x744054c9cf1699) (w 0x146a053c10d014e 0x9c05381038e2e 0x27c0618011001e 0xcf40ce81af02be)) (q (w 0x18400c803f007a 0x1a6c2c28636801f 0xd402b800f0d66 0x2b140af8061033a) (w 0xfc01e833d00c2 0x257c314400f82be 0xfca013c057090e 0xe34013809f8e2e)))) (q (q (q (w 0x9e0af801900ae 0x9c340895f0d35 0xcf40ce8057001e 0x3e030803f007a) (w 0x9e03084870031 0x261c32285ff13ed 0x784013862d186e 0x1c0dc815f0296)) (q (w 0x63c0ee81650406 0x18401e8035010e 0x9c0818696804f 0x18da013c06102be) (w 0x1acc34d85f302a6 0xd40b2815f004e 0x63c0ee81e100c2 0x33a013c03d010e))) (q (q (w 0xb2c38983c703e2 0x17cc1b98acf1392 0x343eb80b0814f 0x3ec0fb81791952) (w 0x1842518afd0e1e 0x3b401f833d0d02 0xf404181650dd2 0x18434d805703ce)) (q (w 0xfc01e833d0d02 0x6428780a701da 0x3b401f833d00c2 0xf43748057006a) (w 0x1a8c5fb863e814f 0x15a431c80f48163 0x18400c800f0c7a 0x3b4013815f014e))))))) (q (q (q (q (q (q (w 0xaac35c400f8952 0x128c00786a30c7e 0x3b4030803500ae 0x3e0ce815f014e) (w 0x1a5c33e85910c65 0xd402b800f0d5e 0x29c01f803d067a 0x3e0af80ed00c2)) (q (w 0xf419e8b8705b1 0x3b40308035007e 0xe2c299400f801e 0x27dc3ac844d0c86) (w 0x12a4101863d10b2 0x8244c38645012e 0x18ac31686310c52 0x143c5c380570c66))) (q (q (w 0x9e0f0817f0032 0x1724067c1f10405 0x76c1c6858f0b1a 0xcf4013c0270802) (w 0x18400c8035007e 0x57c0a580a701da 0x50400781db03be 0x3074208400f807a)) (q (w 0x1b207ac8090026 0x5fc0c780f5022e 0x2e1c02b81df0fae 0xd401f803d067a) (w 0x3b403080190a1e 0x299c10140f5801e 0x12c18340fb844e 0x12e06e80c1017e)))) (q (q (q (w 0x2140ea85c11699 0x12c57280bf810e 0x3c00c850f170e 0x18401e833d01f6) (w 0x12e01a80ed007e 0x12e025814501e9 0xcf400c802703bd 0x3b4030803f007a)) (q (w 0x9e01a8a7f014e 0x189c01381d50151 0x18400c80a7007a 0x102013c00f01da) (w 0x30408080fd0642 0x21c0a381d5017e 0x1d643d240a9807a 0x63c03681171486))) (q (q (w 0x2a40ef87d702fe 0x2e1c10480270096 0xd401f803d067a 0x3b403080190a1e) (w 0x33c2bf4027801e 0x63c541814901a6 0x6401a80a903be 0x28c00780a700c2)) (q (w 0x3b401f803d067a 0xd401386770bf6 0x3b401f803d067a 0x17240f8402783c2) (w 0x128c2c786a30b1a 0x15c04b862b0e2e 0x1a5c1c6850f170e 0x12e34885e702ba))))) (q (q (q (q (w 0x179c0ae84230d2d 0x13f4354406d8d22 0x45c03683f907fe 0x77c3eb818f0026) (w 0x9c34a804b0152 0xfc01e833d0032 0x29c0768061006a 0x15ec0094027801e)) (q (w 0x1244101406d9006 0xfe41ff86a910ce 0x4241f980070372 0x1f5c03680e10292) (w 0xcf401a80570096 0x64053838d007e 0x74400780ed00c2 0x12e01e802703a6))) (q (q (w 0x28a054c0c90201 0x2a409140bf92be 0x17405f8101015e 0xcf402b81490212) (w 0x6740768061007e 0x1b2054c03d03a6 0x12c05480dd01c2 0x3c01e802703a2)) (q (w 0x4bc1628040804f 0x14c0648bf5025a 0x170410482d08083 0xcf45c38041182a) (w 0xe342878035007e 0x3b40308019014e 0x50c06e80d3001e 0x18a2020c03d01c2)))) (q (q (q (w 0x143c5c38bf71062 0x143c418404b871a 0x12c02080550afe 0x6401a8b8719fa) (w 0xcf403080d3014e 0x1b40bf80ed007e 0x10601e80dd01c2 0x22742d68a370d51)) (q (w 0x6bc2b48ac1078e 0x37407080410f4e 0xf419e8b8701a6 0x29c2878035007e) (w 0x10607680610032 0x9c08280231265 0xf402a8533001e 0x1632011c0ed007e))) (q (q (w 0x2d6c00980c1079a 0x404082893302e2 0xf4220800f004e 0x64053838d007e) (w 0x10401180ed00c2 0x59401c81048047 0x21c0c781dd004e 0x12e076803f007a)) (q (w 0x2a0c036c95f0f4d 0x17405781230153 0x20c48481010212 0x67401e805702ca) (w 0x2fe53f84e2815f 0x24cc0b880130182 0x8c080810516b6 0xf4220800f004e)))))) (q (q (q (q (q (w 0x12c0768035007e 0x18402580af0082 0x3b401f803d067a 0x257c04f40238082) (w 0x42402e806d022a 0x12e0ce838d00ae 0x75c07e893308b1 0x57c3eb80c10106)) (q (w 0x191c2dc406d807a 0x2be0418908813f 0xf1c051804b017e 0xcf400c80a70046) (w 0xd40768061007e 0x170205fc03d0082 0xb405f8b5b00da 0x3c013814903ae))) (q (q (w 0x6445d804b015e 0x28c02080a700c2 0xfc01e833d0046 0x33d4313400f81da) (w 0x77401381650072 0x1040078087031e 0x3b4030803f007a 0x202460e85d0801f)) (q (w 0x1a5a011c7d7022e 0x10d405884a31622 0x2e1c02b89090046 0x1db2011c38d0a1e) (w 0xb634b867d15d2 0x2e1c21a84a30161 0x143c0168019071a 0xccc1e2402d8032)))) (q (q (q (w 0x24c0098063025e 0x33f402a8bf506be 0x59400c838d00ae 0x32401e81db03ee) (w 0x34c06e8143005a 0x5fc01381f70046 0xcf422081df03b6 0x640538035007e)) (q (w 0x3c29a80ed00c2 0x3245e54023807a 0x7640a280850ed2 0xf40418141028e) (w 0x2fdc4be8632805b 0x22e450983088083 0x27c020881907be 0x641c683c70762))) (q (q (w 0x5c406180128097 0x29fc02581051266 0x51c0138839005a 0x8c04280830282) (w 0x184053800f0a6a 0x1104076803d007e 0x10042214023806a 0x5c1c680410f2a)) (q (w 0xb63bf85ba804f 0x9c374816f0e1d 0x9e5c38017005a 0x274c31b82a111fd) (w 0x10634086b30c2a 0x2fdc3008c3708fd 0x5c49c8041071a 0x2fbc23283828083))))) (q (q (q (q (w 0xdcc23a404b802e 0x2e1c02086970bce 0x138a020c0171272 0x1441e780559272) (w 0x8c01a80170082 0x18e13781f08083 0xd42036c0d704e5 0x1cdc5fd8c1d186a)) (q (w 0x24e2878bef00c6 0x22a402c822104b1 0x1660c68803031a 0x8c020809300a9) (w 0x108a020c057006a 0x1be42f886e70802 0x8c49c80410c6a 0x166400c4041806a))) (q (q (w 0x10bc37a40558082 0x25c25886110bde 0xd24287806d00ae 0x2c64cf82ca814f) (w 0x24e40588063014d 0x2042053c0570126 0x1d94159826710ca 0x1e0443f85630ce2)) (q (w 0xd4036802300b2 0x2fc02c801c817f 0x143c01a80231272 0x1642ca8562817f) (w 0x15404980a7017e 0x10401a802300ae 0x50409f891a8083 0x1cda02acb87002a)))) (q (q (q (w 0x143c0258bfb183a 0x17542ef404b802e 0x17cc3c585e480b3 0x16600b80590baa) (w 0x184433e838d1315 0x15c02580590dd2 0x5c28780231272 0x16601a804100aa)) (q (w 0x239c2fe82c30bd1 0xb2c1b5899f06e6 0x2b02049c9390962 0x24c374867d0416) (w 0x16452b87cf0096 0x15c02080170a1e 0x267a020c0350046 0xb2a025c36b11ce))) (q (q (w 0x12c1e380351272 0x106011804107c6 0x107421c85a1003d 0xdcc1be837907f6) (w 0x7e28782cb059e 0xb3c1fc89f70ff1 0x73a025c4b110fa 0x34c2f78c1906ba)) (q (w 0x12c1658ac1003e 0x17ca025c06d0882 0x12c374861500ea 0x1852025c93900da) (w 0x16634086b312de 0x7c2ef89a10bc9 0x11040258059071a 0x1d4373401f9272)))))))) (q (q (q (q (q (q (w 0x8c35886130be2 0x28845f7404b806a 0x804025801f078e 0x78401a8023037e) (w 0x2884101401f8082 0x8c01a83c717de 0x24e4058404b8082 0x1d602580350046)) (q (w 0x8ec5e68a0d0af1 0x8446d86f504ce 0xd4357818d088a 0x19f2049c0230c22) (w 0x18441c680931342 0x1d402580230dd2 0x24e287801f003a 0x274c27f825f0ac9))) (q (q (w 0x23ac0f88a670146 0x11fa053cba504b6 0x182c2f480b186e6 0x2c0a053c939014e) (w 0x2fe0c688030afa 0x1b405f825b1749 0x8c49c8093014e 0x1d402581e1006a)) (q (w 0x12e020801f003a 0x843db87c91079 0x5c00c818d041a 0x7c00e804b0d8e) (w 0x6b457f8be6803f 0x198c0c6851f085a 0x7c1a480170032 0x26745a6404b806a)))) (q (q (q (w 0x200c5818a6501d2 0x1d628f818d085a 0x1d443f80b10bc5 0xd240ba80231272) (w 0x12e0258035003e 0x2a340ef85830405 0x3140a0813f0492 0x295c5c3808d008a)) (q (w 0x7c16083490096 0x3c200fc0350082 0x5840fb82b103da 0x234062805505b6) (w 0x8c01a82c1170e 0x2252020c01f0106 0x4a022c12b0b82 0x7b44ec804b86be))) (q (q (w 0xac45f88045055a 0x7c0fb84410f7a 0x1561aa8016808b 0x2360a58161004d) (w 0x4a2013c667004d 0x219c21d88d10076 0x63c29a89d90902 0x20c1af80550026)) (q (w 0x7dc0138115022e 0x110401a8023003e 0x170424085348077 0x200c0cd843a80ab) (w 0x157c02a8ab303a2 0xec0f684ff14a2 0x9c15d8117022a 0xd4022808d0292))))) (q (q (q (q (w 0x7dc04180410046 0x239422d403b803e 0x69c24e81d100d6 0xb2022c1f7170a) (w 0x180c347402d9296 0x14d40ce895f0cee 0x15601a80570b82 0x1ec4453825f1909)) (q (w 0xac557817f031e 0x4540168055008a 0x5240848119022e 0x5c011803502c2) (w 0x7c0fb81e10106 0x2e8c221402b8076 0xec015866700ab 0x7c011803503ee))) (q (q (w 0x2fc40f6804a8057 0x7bc2c380550562 0xee0418667004e 0x42408c81150151) (w 0x15c0b0814916b6 0x12e04181db033a 0x2fbc4758c85013d 0x1cfc4c9889080ab)) (q (w 0x13cc23283610936 0x76c24c88e7176a 0xcfc04f408d82f2 0x7740bf8bef00aa) (w 0xac203804b0106 0x15601a8023003e 0x1afa046c8b90119 0xa745d182d3059a)))) (q (q (q (w 0x199c1098bf11876 0x1e2c3d0409391d6 0xd3c09d80930f62 0x2fbc02a805103de) (w 0xec0bc8043011a 0x10401584070096 0x5c01180350882 0x1e22015c01f0106)) (q (w 0x26c1a7806f0606 0x167a01dc40703ba 0x7440d68041855a 0xec0fb80270b7e) (w 0x4fc00f8083006a 0x8c0158b010286 0xee0478040804f 0x2b043748ae70479))) (q (q (w 0x16a2020c017078e 0xb45f788eb1052 0x16044e988288087 0x181c1e785a88097) (w 0xb400b84270096 0x14615d82d48097 0x12c09e80450336 0x200c0ef803b0372)) (q (w 0x2c0409f80d3006a 0x20c01380230056 0x224201dc01f03ee 0x10ec23480418082) (w 0x15615d84ff0ac2 0x1892020c44d0081 0x10402288cd1062 0x34c00b850f00aa)))))) (q (q (q (w 0x3ac008817f03ee 0x2e1c0168043031e 0x7dc01d81d10b7e 0x34c00f8083006a) (w 0x8c0158143027e 0x155c11a402d804e 0x127424182bb0262 0x2b40a180d30096)) (q (w 0x26c035833b016a 0x3ac01380c70372 0xb40ed813f080e 0xac580801f0106) (w 0xee01a802304fe 0x7740ed817907b1 0xaec23482d48083 0x12c01d849d093e))) (q (w 0x1ac06381b90082 0x76c075809b0022 0x2c04013802d080e 0x20c01580d3027e) (w 0x4600f8023006a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,9298280538112240009249),(7,127005069877363),(8,127005808255091),(10,102816552321087),(11,1491030),(12,1523798),(13,807170154837630486127003123784),(14,11677450286),(15,15503327347),(16,12685074598),(17,15503401075),(20,83567246057496),(23,9335137974922652164248),(24,8389353535),(25,1117021910607003767),(26,15503728755),(27,8892199941072168656987),(30,1425561),(31,127006009090072),(35,1135044010999431201),(36,139103389016178),(38,119309226336310),(39,136904970133618),(40,1139547608345755805),(43,1007731),(44,864791194214547504),(45,129207784038539),(47,129207784136843),(48,127006143307800),(49,1121528813870317751),(50,76171182126824896995754048),(51,1116992771334193214),(54,15503646784),(57,516155),(58,127005875363955),(59,16912957503),(60,139101174456495),(62,1058442681200550027),(64,40047212594591781869676308257458757774),(68,1085473625619161241),(72,1139542662825082994),(74,129205704024239),(75,67078129041470),(76,7859263322892843270280),(78,12214255649),(81,119309226369078),(82,864791193677455376),(85,1116995523670302840),(87,788214607454060689),(89,842266599142613106),(92,1058472916428152946),(93,124257364795506),(94,116010826260627),(98,100066296062006),(101,138554169442397),(102,7084252366119948566561),(104,9335088435326751080600),(107,12281446447),(108,105563586011200),(109,1581239),(111,12282175635),(114,100617059246215),(121,16712024187),(124,50032745603101),(127,549504032638099518),(133,1121528813869989969),(135,8855256894083166822423),(136,16980123835),(137,4464643547224429158422),(142,531483586009358398),(146,1117021358502363198),(153,15167537238),(154,69822365989283351690920078),(155,8523238035801391882410),(156,12885876800),(158,1117024664487215270),(166,1058472917770231922),(182,12953452701),(185,1058472918306521134),(186,639039),(187,16643973198),(188,1085494517279613073),(189,41210834812539131133794053560097357938),(190,16980476089),(192,76171477301775316633043058),(193,105563585888289),(194,58035154640940006470066199),(195,1134990674820202528),(202,8486344547653704138899),(204,134155586928754),(207,138550679928951),(208,8633923006042635354226),(209,1139542662825123954),(212,105563317084184),(217,16643973235),(219,1099007517198622834),(222,38385353034264048441410118232545771553),(224,4464404833902378016800),(226,139101174235289),(227,128655746359360),(228,704545),(229,138550948839487),(230,16912957563),(241,136355214286967),(242,1121528813870047346),(244,12953542809),(245,1062978720179241074),(246,1139547611030438076),(248,1121528813870317752),(253,63779392569394),(255,76171476878383618835800096),(263,9150639008438073278528),(264,12282388594),(266,12550824050),(267,12013690994),(268,8486367060702696194111),(269,102816619585650),(271,12885426239),(273,9187564044875917172910),(274,1134992873910444064),(284,1058472917166243954),(285,623996737665291319379556417592),(287,4243233078744013488178),(288,1080930988697567279),(293,1080966727188471920),(294,134698496884850),(296,102266796621887),(306,9187519005028131332210),(309,16712114290),(312,131951596609617),(321,1085484072456175761),(322,16980549746),(323,134155586650226),(324,4058639516323945988113),(325,134154512908402),(326,864776894657552411),(332,4243233072146943696958),(333,842273747377414207),(335,626470506366937841476809498769),(337,129208120270962),(338,1040432681274695794),(339,1135009371148263485),(350,8486322025257252274310),(351,76166901946222505878020175),(352,12885418039),(353,4501550554418610970686),(355,7158165463547801387146),(356,138550679429167),(357,5906235424),(359,6174736416),(361,292768064666533920),(369,139104933027954),(378,1103448437078949944),(381,14794739153262386675778),(383,117112149532786),(386,1058473471284781170),(392,14161166451),(393,6174670880),(394,16980123801),(396,13423403142),(397,2535603292586757341266633493766223),(399,15436898419),(401,1017928977057505394),(404,1085473625417834649),(405,68725584298016),(408,136355146326136),(410,549505682576826430),(416,15436529783),(417,35667554893689309088047126),(418,842273746773524594),(419,129207784546474),(420,12885418031),(421,136903292018802),(422,129208120131698),(424,864786796168028223),(427,101167351881842),(429,102264782938136),(431,136355549569126),(434,132504104624303),(435,547231159739103878495264227476),(439,124259109585010),(445,594266230737843746853167497281),(447,5111783784990542561182659667263574),(448,170161456621576387110593497139729249402946),(449,127553550098519),(450,136903694671986),(451,1139543209426755758),(455,1116998272918601785),(456,124259378307186),(457,63229100089406),(458,124257230536818),(459,14228807826),(460,1017916332539568242),(461,3800470679781707800623),(462,842274297670066290),(463,65288156192370657376477319),(464,106114617442449),(465,100067236380735),(466,842274297670320242),(468,1597554),(469,138548666654744),(470,1098993770350174322),(473,517962341498339350),(474,1139547610493157490),(475,15436013683),(476,136903292051570),(478,15168323698),(484,66526628208720),(491,1135043455740772441),(496,139103389048946),(498,1139547609419415666),(501,1139539913844646002),(502,136904365760626),(504,8486033761890248351766),(506,15168151666),(507,124257096056946),(513,9298244509318241591471),(514,14564352151),(515,1040428282691068039),(516,124256760512626),(519,6899911046513921441906),(520,136904701403248),(521,1139547609687916630),(522,9298181398442399359055),(523,71031291808897980530016319),(524,9298275991628773253152),(525,544992736429408312),(527,5132046387854874449930519222960198),(528,309520677413186298173245317202),(529,50582836740113),(530,103366643630194),(536,1135043453391888462),(537,50033081294880),(538,517974436394754110),(539,842273747041992818),(541,1139532215182966941),(542,16376160370),(546,1121528813870047398),(547,35667370430758768689668134),(548,4353895526037841174575),(549,106115422830706),(551,1139547610493419634),(552,136903694753906),(560,139100771729565),(561,15168135282),(563,1058472917434712178),(567,9298276038364058402992),(570,6862873390397438509088),(571,1053909390396850243),(573,1058473471284396146),(575,47834124779545),(580,136904768495730),(587,9335137989766931824828),(590,1135039063265132748),(592,544999333566021687),(597,11677851755),(601,106663165255814),(602,302093037066671931799896522784),(603,1135012665119735840),(605,1098999817731268722),(606,846779546565034098),(607,14094409842),(608,569508637475714972707143147578),(610,581890458266250487958012887072),(611,549499634591653950),(613,134155587002482),(615,6899906522572792053874),(616,1135039057962860576),(617,58639654547861696991608970),(618,842273745968218226),(619,100067236323391),(620,6936818045460558168178),(621,102266796204086),(622,15704481907),(623,828762947891159155),(624,1139544862250983538),(625,85771571363872),(626,139102986444914),(629,517974436394754107),(631,544983938725314577),(632,139102986150002),(633,9187564043223495475352),(634,16711958642),(635,52593992161863209826377774),(636,9335043412525758087282),(637,9187564046524177907889),(646,549502383840616510),(654,1058472918307430514),(656,549504033309048879),(657,72544035543945052127453272),(658,52896629607279267643088951),(659,1139547609688113266),(660,100616455217266),(661,1121528813870317682),(662,136903694426226),(667,100615582826610),(670,131956629979247),(671,138548934803488),(672,138550679429174),(673,1116994972370542650),(675,128655343706179),(677,138554169442367),(679,4612235521361185693788),(680,606627495841284146276619214903),(681,16643973210),(684,106113610752145),(685,136904903041135),(686,1139547607875911832),(689,16912859182),(690,9297843610326659235864),(691,1058472368484507787),(696,64878904459326),(705,5132046387551684021073743702614070),(707,1058448728581857422),(709,508942495779250208),(710,9150422815860589289554),(713,4243147501554396225561),(714,139104932790455),(715,128655075237994),(716,12550856861),(717,138555109081181),(718,85772108693537),(721,3187043),(723,69520097334600588331769919),(724,131953609867318),(727,15705358563),(728,14831779872),(729,3187015),(730,16107036719),(731,10201079841),(736,124804368777350),(737,1035908187906162790),(738,8855491097755055079478),(739,85771571396698),(741,569507428439228404984684601398),(742,50033684906013),(743,63229301284926),(744,1080944184179867760),(747,12483256398),(750,1053922586415644778),(752,869297544634531894),(758,657604719695413264),(770,8670992131822111735862),(779,549504031027347503),(787,6862977013326143496327),(796,128653330341981),(803,864793393505976353),(805,1116978475333976096),(807,8486033757493141299262),(809,131953878589552),(810,1035911484024758359),(811,1116978477548396571),(812,9335119983613819355194),(813,9335137998012799221935),(816,7121289991446615023649),(819,105563586494497),(822,1080969475363045439),(823,9298239979325234479162),(825,72542633546352852831486014),(831,160629894382547443879281153818676974141446),(844,16712007869),(846,1085496716571312273),(850,1035933477881298977),(861,105564793479192),(877,14026473504),(896,15704973435),(900,545000431937011782),(911,720660613043462279),(923,131951596798041),(927,16980345017),(928,62127709175878),(929,16108011631),(931,35667370430758769427931215),(934,35667370426252419142180911),(936,128653061865561),(937,7121289990348647784615),(942,837736055506984977),(943,1058448728514674830),(947,131951865233501),(948,6973621448971180490896),(952,15704998011),(954,15436030071),(955,16644882551),(956,16913350779),(957,136351656632407),(958,16644489335),(960,102266258858047),(963,1139543212648317149),(966,463919145969770518),(969,1139543212648317130),(971,80273610948694),(972,106115422748829),(973,8523269561548874596490),(974,14832787611),(976,80273610948698),(977,1134987379708313724),(978,864771402066083904),(979,837749804301860922),(980,837755852756664378),(981,7919394838),(984,819735405792378934),(987,1040432131183337622),(988,136351656386614),(989,1121496924475826326),(990,12550791307),(991,103916399681686),(992,1597526),(993,14315123807345938333762),(994,136351925067834),(998,102814740168794),(999,105565331505215),(1000,1121515067021918378),(1003,86321931640974),(1005,1085473625686343855),(1006,481939042305957930),(1010,8670843516337842946223),(1013,136904768413846),(1019,1040432130981970062),(1020,16912195662),(1024,105564794118208),(1026,783706608773414958),(1027,15435948118),(1028,80273610948686),(1030,3837386685927263756335),(1031,1117025214578606256),(1034,102816686727315),(1035,544971292731113504),(1037,1040455772025577647),(1038,545000433883209784),(1041,50583440990240),(1047,12550873242),(1049,563013731203162171),(1050,7969682573058819367047),(1052,55616491349509745386061958),(1053,1139543212648005808),(1054,106664910053514),(1056,128655075270710),(1057,680106771759169623),(1058,571996609764109536384279568406),(1067,563016478237351961),(1068,1139543212648317098),(1070,990878239617589387),(1072,1116999922856960055),(1073,36876591447815424003498039),(1075,16980476124),(1084,129205167055002),(1086,15704383535),(1087,864786796167815192),(1089,7084252354570109820987),(1091,1035913683047768091),(1094,37783433413511580656353362),(1095,15435948079),(1096,16712007896),(1098,1058470169796796554),(1099,15571148995),(1101,58639802162356030840946826),(1102,136351924822074),(1106,8486326530506415587462),(1107,684627416971264024),(1110,12953452704),(1113,138553901154415),(1115,132504104591520),(1116,136905372786883),(1121,553993337540182041),(1122,563017029738184778),(1123,126452226637917),(1126,16108044399),(1127,544997684231471129),(1132,463919145969901590),(1136,15705358447),(1137,126456320450662),(1139,1121528813870252208),(1141,1116998272919207993),(1144,1035927981665894553),(1149,4243215057748501389391),(1151,292768064666533913),(1153,481935193411149850),(1154,1117024657037000736),(1157,693638465322098827),(1159,4464643538427195088921),(1160,463918595677020185),(1163,562985691509047338),(1164,68725584363552),(1169,594269253052257689181245603902),(1171,102816686727334),(1172,1121528814205984976),(1174,1040434330609311919),(1176,475425499119963077404219588671),(1178,1121530462130856089),(1180,105563317993505),(1182,12483256440),(1184,864787345521631265),(1186,9298280541963685781680),(1190,50583440990233),(1193,563014832191529022),(1195,116009685147786),(1197,15704932475),(1198,8670987639222433071242),(1199,4501523500381562552346),(1202,15705071739),(1203,47833453879321),(1204,8523413684433464967302),(1207,35737819283481),(1212,506398982832490800655398712689931854708818),(1217,136354877866095),(1227,544971293200973849),(1228,8486367013419199496214),(1229,102814740168732),(1230,124806851911818),(1231,16107307089),(1232,47834259185689),(1234,105564793913407),(1236,75264635322574957228515506),(1238,770174366729855055),(1239,131954280898624),(1242,837749804301860987),(1246,4464621029226359300121),(1249,105565599522880),(1254,56825306493165181198278796),(1256,109407245885465),(1258,4501523517975896342554),(1267,16980475997),(1268,1085463728873414798),(1269,1121530462466408600),(1270,3800425643785434095641),(1273,139100771770507),(1275,139104396075228),(1276,1116981228810993680),(1277,1116992773347090489),(1281,1116981226327212048),(1284,1139544862318362829),(1287,9297996732713990045728),(1290,1121515617918664857),(1292,136905372664009),(1293,139104932921527),(1294,139104597278907),(1295,139104932823227),(1296,136905372786904),(1301,126456320352314),(1302,974903),(1307,139104932790425),(1311,126456722677824),(1313,1116979029653635192),(1314,6604483882421463040082),(1315,58639802121807689665306758),(1317,4353954082180255375410),(1318,139101174431904),(1320,139104932823228),(1321,129205167120523),(1323,105565331505198),(1325,136902151200944),(1331,1121530463808970936),(1334,977397131307974850),(1337,136355549880537),(1339,128655075172406),(1340,1121515067424571552),(1343,105563586428961),(1344,9298275971834007191584),(1349,68725382848541),(1353,1058448728716075162),(1354,563016479981961241),(1357,129205167079563),(1358,842274297670328455),(1365,14564352146),(1367,8633913992245169733770),(1368,1085463728604979342),(1369,129207784259722),(1370,12953297049),(1371,4464643538428000149526),(1372,1053945679448522926),(1376,517963990832963606),(1379,16106864721),(1380,105562780581921),(1382,139104126623791),(1384,36876296263881447094837295),(1386,1053921484755968033),(1390,35667554925223303646330918),(1391,8633913992245169840270),(1395,105563317551137),(1399,702645110793838625),(1401,1053947876122378273),(1403,571996609764109536384212213782),(1405,128655746261056),(1406,15704383578),(1407,100615448510550),(1410,126456723005504),(1412,15435948122),(1413,138544371318816),(1415,62128313196576),(1417,12214788186),(1420,56219330774669348005593143),(1423,842261101517365390),(1429,1135039612953886896),(1440,12550873258),(1443,1135033558256771143),(1444,132504104468625),(1445,105563585986593),(1446,127008760971398),(1448,14832787602),(1459,1080949679992610849),(1463,134705946517679),(1465,12416393279),(1470,7084333430913241235519),(1471,4169459600052776476686),(1474,1135039063265132714),(1481,409875948830457885),(1482,1121531011081502914),(1483,1053944579198673062),(1485,138548129538064),(1486,1035933479626129471),(1489,16912711773),(1490,292768064398032928),(1491,562997786405216281),(1502,96768768688143),(1507,1085473625686270105),(1510,1139544862318485692),(1515,136355146301551),(1518,138554169589871),(1521,103366643630227),(1524,1040432681274720431),(1526,10201538649),(1527,16644243545),(1533,10201276494),(1539,102816686727318),(1542,292188609947429303471884066854),(1547,14564303000),(1548,517963990832963654),(1550,549504033309188158),(1553,1035927981665935530),(1556,596758433233301061579059953696),(1558,66496823744058005491163275),(1560,100617059221639),(1565,139100771729562),(1570,12349530259),(1585,549472143847800858),(1586,139104932995265),(1588,12483674158),(1592,3984978655114472939567),(1604,8633913992795529732231),(1606,106115489988753),(1612,623985859804967667872587481233),(1620,132502896590993),(1621,9150373284511226986587),(1642,16711688349),(1644,15704383574),(1645,7449788463),(1659,9150639005139001606187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2076594 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd400887cf0ce5 0x9e02b80170a1e 0xf3c0f0810b0595 0xae00b8ae700b2) (w 0xac00b83831581 0xae232801701aa 0x1854304855114cd 0x15c015803f00c2)) (q (w 0xd400b850f0046 0x28c448402b804e 0x9e01384650056 0x19dc34684b10585) (w 0x12c41d9402b8cfa 0x15c01580d50b9e 0x1f3c52b80170a1e 0x12c4275402b97de))) (q (q (w 0x1844016c6150c12 0x4452b801700c2 0x9c0158023006a 0x9e01180350022) (w 0x2b340ad89e7059d 0x2fbc0d98057012e 0x10c4133881c8057 0xac2b884b10dea)) (q (w 0x185c373402b8366 0xae02b81b30056 0x24641fc8a1f0e0d 0xee00c81c9059e) (w 0xfe1e3806304e1 0x6c1f3833712f1 0x16cc01f83130656 0xbec3e185d30b46)))) (q (q (q (w 0x10cc01d83d507a6 0x1bec36285190882 0x6e37384b10392 0xfe41ff84130e0d) (w 0x93c54d8afe8077 0x6401384df180e 0x30ec1bf8698807f 0x50c01d8ab90b32)) (q (w 0x137c603803f049e 0x9c01a844104de 0x6c00c86f9037e 0x1b401580570df2) (w 0x89200dc023004e 0x50c1d782331932 0x1a640f88a67027e 0x56c1378a1b0fd6))) (q (q (w 0x6fc0fe8465079e 0x7c013806d0056 0x7e00d80350046 0x7c120826f09e5) (w 0xac00d850f00ae 0x6e013802300da 0x184a00fc075004d 0x6c0308611005a)) (q (w 0x6e00f8023003a 0x301a015c8430cc9 0x199427b802b105e 0xd444d287810692) (w 0x9c036801f0036 0x202200dc0350046 0x1f344ea85dd066e 0x7e26e8109023e))))) (q (q (q (q (w 0x179a013c0950fc9 0xae0a5816909de 0xb615388830d7d 0x12d201ac4a7012d) (w 0x30b201dc261079a 0xa9c348403f82d6 0x13a4250402d805a 0x10e2c687128083)) (q (w 0x1161ad80d10755 0x36c6328945032d 0x1562a286c88097 0x112c17582ed1119) (w 0x11f40ce81a50d26 0x142c17682e90a72 0x2ada02cc1bf0956 0x1974044860d01aa))) (q (q (w 0x44436286e300b2 0x88a02cc50b05d6 0x1b7c63284650806 0x2b4202cc47300b2) (w 0xbb41748c690956 0x18634984730a8e 0x76c03883690d81 0xba4173847d033a)) (q (w 0x12a4360406385da 0x7d4239854700c6 0xda202cc05900c2 0x18623e819d177a) (w 0xbb417482e70a8e 0x182031c4a908e6 0x12a417682e905ce 0x205c49486de80c3)))) (q (q (q (w 0x11dc1b5808b0916 0xba4173836906c6 0x12a402c86ab08e6 0x1840f081f70bd6) (w 0x25bc306406180aa 0x11f41b481c3007a 0x1aac17682e905ce 0x18411b8a570952)) (q (w 0x16602a80590d82 0x7040f0829d1075 0x218a030c261174a 0x1ae17582ed00ae) (w 0x1b7a037c2a308c5 0xbac17384f50e12 0x1b4c1518a2d0d8a 0x231202cc01b00b2))) (q (q (w 0x1c2203ac2eb05d2 0x1eaa044c2eb05ce 0x22e02c86cf0a2a 0xf1c1e6852d0dbd) (w 0x183417382eb077e 0x1454362808b01aa 0x2252045c0590d9e 0x1a4a046c31f0ace)) (q (w 0x145411b808d00d6 0x1ae04580590d9e 0x1972045c45d05e9 0xbb4173806b0892) (w 0x1ae02c86cf0a2a 0x18ba046c74d0cb9 0x1b14371860d174e 0x23e088816702c6)))))) (q (q (q (q (q (w 0x3fc29c80790dc5 0x1b3c28a88b7011e 0x18c03586d300b2 0x18e03586d303ea) (w 0x18c16080550069 0x1b4c02c86cf0a2a 0x129c04686c100d6 0x1b3c28a806b0da6)) (q (w 0xd617682e700b2 0x1b5c17482e70e81 0xd6360803500ab 0x16617582e7077d) (w 0x18e371853b00e9 0x1ae3648465089e 0x1b7c36285090111 0x1efc0d0406b80d6))) (q (q (w 0x1d610887b7036a 0xf1c362850900b1 0x19e40f286df00d6 0x144c044406b806a) (w 0xf3c49a860c80f3 0x19fc01a8679078e 0xb9c03c86df05c6 0x432686cd05f2)) (q (w 0x144c36482f70006 0x662000c06b0d9e 0x436240038722 0x1b0402a86c900c6) (w 0x1b1428780588003 0x15c52240558002 0x1b7c30680e30f76 0xbb402a83cd079e)))) (q (q (q (w 0x143c01a867905d6 0x2732000c0010d8a 0x2f8a01ac05d00a6 0xabc2124055855e) (w 0x17614184c280b3 0x1d7a031c24b0d45 0x3bc167406b832e 0x1af432b82a1024e)) (q (w 0xc2203cc64301b6 0x14c42358aab05fe 0x9ac1148699097e 0x51405980128113) (w 0x2542c381ad010e 0x23e48c819e811b 0x86c2078a9b0b5d 0x259a049c3570176))) (q (q (w 0x15c231409b968e 0x26c383409f839a 0x27c02b87790546 0x11ec04582868137) (w 0x8140bf895b0546 0x22e2858243048a 0xb3c1658401158d 0x36c031866c813f)) (q (w 0x2dcc194406380e6 0x5d401588ac8147 0x28c2a186a703ea 0xae03b807318ca) (w 0x11bc00d813b0849 0x4441548a5b004e 0x36c0fa802b002a 0x9c1648562804f))))) (q (q (q (q (w 0xe8c26b802f01b6 0x9e06d802704a2 0x32340a5899f08e9 0x44400b8027115a) (w 0xae15b80db00e6 0xdd415b866108e9 0x5c01581f30bce 0x1a8c0ba80db04a2)) (q (w 0xae01380730222 0xac5b981671499 0xac06d81ca8057 0x59c4cf8186805f) (w 0xbc00a814b02d2 0x9c06d80170056 0x9e1c68902802b 0xae00d838d0981))) (q (q (w 0xf1c34d8aab0696 0x15d42ca826f188a 0x1cc33a801902ea 0x2e4a017c0150582) (w 0x54039862b0c8e 0x4540c584d28147 0x50c05187a9022e 0x1a6c34a821f0f02)) (q (w 0x19d403b802f113a 0x28e03980150582 0x28c0a480d30f19 0x1e043ae85e70106) (w 0xbc44e86a7043e 0x54039801900ee 0xa2c3ce873e8147 0x29e142821104aa)))) (q (q (q (w 0x28e03980a30d3d 0x842b08b510515 0x63429482850422 0x87c3c080a30043) (w 0x5416080730cea 0x1e1c4fb40a380ee 0x227401580a28153 0x6434d8077005e)) (q (w 0xae03981750aea 0xbe03985a70d35 0x1da051c0731139 0xbc1e380a30b2a) (w 0x5416086750032 0x84412a402f80e6 0x1cc33a802f0147 0xac09f80150582))) (q (q (w 0x54160867504de 0x19642d740ad80e6 0x106c024817d08be 0x54160867504b6) (w 0x1cc353802f0d3e 0x4fc44e80770146 0xb0433a802f0056 0xbe03980ad002a)) (q (w 0x50409f80750fed 0xb0403986750a3a 0x87c3c0802f0056 0xae017801b002a) (w 0x86c5f489f30ac5 0xbcc05e879b0692 0x2f418880150056 0x95411884d8805f))))))) (q (q (q (q (q (q (w 0x6c1d6821b073a 0x178a017c02b005e 0x15dc038807b16fe 0x12600a834902ea) (w 0x52c01e8351161d 0x216403180490292 0xe3411f866b0362 0x19a4331830f0cca)) (q (w 0x48418f81750692 0x229410280150056 0xd242b18007005e 0x2b743354049802a) (w 0x15d4024824f1536 0x198c187802b0aee 0xbc00a83490cd2 0x2df2024c17f02ea))) (q (q (w 0x540158049153a 0x862024c02b124e 0xd241ce88050242 0x124017802b002a) (w 0x12407381948093 0x1b2a024c02f0056 0x86c2ee823f071a 0x1b1c3688095040a)) (q (w 0xa6c44d82550016 0xac0248815005e 0x177460683228017 0x15d44ab8aff0b86) (w 0x3a440a81750aee 0x12454985af02fe 0xbc005824f0056 0x2d1c56e872880e3)))) (q (q (q (w 0x15dc2ba80310e0e 0x1c2c60686f88063 0x27cc21b854b0062 0x15d454980710356) (w 0xbc01581750aee 0x2c127804902fe 0xe3448186d4805f 0x2bfc16388950646)) (q (w 0x4843e6899d12ae 0x12440a802f0212 0x2e00580e90056 0x2e00589270055) (w 0x26743e683430175 0x5d42ba80d301d2 0x7a017c02b0242 0x1d4200fc02b0242))) (q (q (w 0x9c60c800b16e6 0xc7c44a830f0212 0x5d401581210882 0x2dcc1e78614804f) (w 0x2ac42f940318016 0xb2c0ba8373158e 0x2bbc018818b010e 0xc7c44a801f004e)) (q (w 0x4840058b73043e 0x110400a802b0232 0x7c10d8930803f 0x7e0158015005e) (w 0x19c403183d11379 0x21fc10f826f070e 0xd242b1800b16e6 0x7e00f802b002a))))) (q (q (q (q (w 0x541a4801b0cd1 0x53c5c94027803e 0x4d430c870b0c76 0x2dcc10f80e9010e) (w 0x5401581190016 0x48400d85c2805f 0x1952018c02b023e 0x3a4043802f026a)) (q (w 0x2dcc01580270062 0x19a2013c01f0016 0x26741a289310322 0x9c10d80bb0b82) (w 0x47c0908349003e 0x77a00fc0150056 0x1bf42148175135a 0x105c09a83450dfe))) (q (q (w 0x2bfc37c80870316 0x47c00f86630f2e 0x5401583490242 0x2c417802a803f) (w 0xac4212400b803e 0xac2a0813b003f 0x54160800b018a 0x2c16087b8804f)) (q (w 0x160c1f0402f802a 0x1a241b980a51952 0x2742d78b0f0596 0x31409d8879005e) (w 0x5d401585410f9e 0x2c00a82c10d02 0xac00d80268057 0x6c47d8b9c8057)))) (q (q (q (w 0x1a0400b8175004e 0x9e00a82c10016 0xf1c1e78a370c0d 0x5c2a0802b004e) (w 0x2e00a82c10016 0x139c52540158532 0x1a7c13d82090a62 0x1c843938567112a)) (q (w 0x143c00d831f0c32 0xf341e380ff002e 0x15c00a850f079e 0x1a1200ac00b002e) (w 0x15c287801501fe 0x5600580170036 0x9e00584ad098d 0x3cc0d68b410fa1))) (q (q (w 0x945a081048057 0x1ac3af813b0286 0x2ac3108cab10f2 0x9c49e802b0662) (w 0x5c1e783cd078e 0x57c20c40258882 0x139c419824c804f 0x6640bd83048057)) (q (w 0x22740a6802b050e 0xf3437082a308c6 0x1df435e8125002e 0x5400b83cd0e4e) (w 0x2332015c00b004a 0x14ac2e2402f9442 0x5c1e385170776 0x12600580968063)))))) (q (q (q (q (q (w 0xf1c0178031012d 0x54015800b01e6 0xc64708048805f 0xac079802f0682) (w 0x13c2968618805f 0x54012802b005e 0x5600b83c7079e 0x3425c8305072d)) (q (w 0xeaa012cab303b6 0x14841fc80570a4e 0xae00583710626 0x1cdc232880d0ca9) (w 0x2fbc1e3845d0056 0x5c1e786070a2e 0x2fbc1e786bb1122 0xf1c00a8a57007a))) (q (q (w 0x1ef444a4015802e 0x10a434b86ef0057 0x1bb40fd84cd0412 0xe3400d831f00ae) (w 0xbe00b867d0a2e 0x2fea031c52d0de9 0x5c1e686f504f6 0x1c621086ee80d7)) (q (w 0x1c42b388951631 0x19f428b86f70ff2 0x6c18f8017071a 0x14c4273802e80e3) (w 0xf3437a806300d6 0xf1c00a8bfb007a 0x3fc3854015802e 0x1ba4589801b00ae)))) (q (q (q (w 0x1c4c30a852d0016 0x5c00a83cd079e 0x10fc1c04015878e 0x1cdc24683770a9e) (w 0x2fb45f7831d0a56 0xb3c18983c70ea2 0xffc29d806d0b6e 0x195437e40018002)) (q (w 0x1bb41db864e805f 0x72031c00b0e42 0xc7c25888e10056 0x2ad400a406b8016) (w 0x257c443831b005e 0x159c37e8ab3033a 0x12c400e80570d0a 0x22cc1ff806b0d3e))) (q (q (w 0xc7c47087430152 0x1bf2035c00b0e16 0x1ce005870b086a 0x1ae203ac00b0485) (w 0x2c1c9407783e6 0x25e0c68528810f 0xb4a051c00b0489 0x2c12340a58016)) (q (w 0x2b60058c1c8157 0x30a2058c00b0239 0x2c4cb40b38016 0x76005801c816b) (w 0x254a05fc00b1089 0x2c47f40c18016 0x31600583348187 0xb0a063c00b0969))))) (q (q (q (q (w 0x2c49140cf8016 0x39e0058af681a3 0xea074c00b0989 0x2c286403b8016) (w 0x3be005857081d7 0x182033c00b00cd 0x2c04540618016 0x22e0908a468017)) (q (w 0x243a078c20500e9 0x142440e40f58a12 0x3f6283811281f7 0x2e5a07fc01b009d) (w 0xa1427041019912 0xee284803a8207 0x122045c0070115 0x15c0754105839a))) (q (q (w 0x41e079804881d7 0xd2c13780bd1555 0x63422240bd870a 0xf1c27d81da8217) (w 0x1bdc47d805b090a 0xc7c3948715035e 0x311416380bd0216 0x42e13786e50e0e)) (q (w 0x2532052c29d0149 0x2e8c136862307ae 0x135406d86bf0232 0x2940d0410d8d52) (w 0x44e12d80db0d7e 0x4dc0d5883d0f6d 0x16bc10d86e50226 0x432089c6a90732)))) (q (q (q (w 0xe640898a9b133a 0x952086c6a90436 0x44e10d839d09b2 0x188c13280b50e79) (w 0x44c04980e3053a 0x1afc10d83a504aa 0x432089c0bb01b6 0x436140811304de)) (q (w 0x1354071815b0c45 0x44e08680db0d7e 0x44c08c81570c89 0x43606d86bf021a) (w 0x122089c7430209 0xedc024411d895a 0x22dc00e405780ae 0x2b430e80490962))) (q (q (w 0x274310850b0296 0xe52090c3ab0352 0x22dc2fc41238546 0x52c49c85ef0946) (w 0xd32076c15901da 0x1e940a480b70022 0x5cc03e84070966 0x22b457d8b050d5a)) (q (w 0x56c0a58083037e 0x7dc03b401181da 0x44456862c80ef 0x5440a584a300ee) (w 0x1aba008c0ed02b6 0x52c07680110742 0x128c357401182b6 0x12c45a486f080ef)))))))) (q (q (q (q (q (q (q (w 0x440a5801d094a 0x17bc008815b1002 0x564008801d0962 0x7445b861c8023) (w 0x2ad430884b10946 0x202425185d0816f 0x440a580b681db 0x2dc13b859c816f)) (q (w 0x494194803c824b 0x17ba092c0b70b3a 0x494093c5f90946 0x18fc25186328253) (w 0x2dc092812902aa 0x1de03b86b8816f 0x2dc03b815d024d 0x119c0eb8238824b))) (q (q (w 0x49e2f687d70046 0xa8c0f580250699 0x9604281af0046 0x9409380230299) (w 0x12a425685f70bea 0x17ba093ca7f1592 0x6a4093801d0962 0x49e09280b70022)) (q (w 0x2d32094c01b0545 0x8c23381bd029a 0x4a453f8801004a 0x49c0ae8b0515f6) (w 0x4405b81a9024a 0xa8c1b78308804b 0x8c009821702f2 0x7dc0d7869d080e)))) (q (q (q (w 0x1ab403b88011952 0x2bc01180b880ef 0x2e601e80b781ba 0x4c179801b0699) (w 0x1aec0fb807c824b 0x1f60d480b9024a 0x1f435d81f7080d 0x60a03ec0250022)) (q (w 0x11ea05ccb670946 0x20d4011804f14e6 0xd32092c0e1031e 0x3b442e802316a2) (w 0x2dc05c80c9024a 0x1dc03e85b5003a 0x1de00881a9004a 0x1f62b783ff0635))) (q (q (w 0x4a05bc1ad12d1 0x3c30740b98752 0x14440bf80ab01aa 0x116a007c0130412) (w 0x4c2e0800f05de 0x8dc3d387b10172 0x25740dd400f8032 0x3c33d881b0157)) (q (w 0x4c17882ef0b82 0x3c00d84ce801f 0x22e405b81ec8173 0x115a076c2b105de) (w 0x6b43c9819308e2 0x1e8405886c2824b 0x1b8409285dd0a16 0xbbc17e85c101da))))) (q (q (q (q (w 0x2e43d8801305e2 0x296c1af40ed801e 0x21840204037806e 0x30420840418dc2) (w 0x118c28880370082 0x7442ee84410b82 0x25a444b845b08ba 0x4c17785c1016e)) (q (w 0x1e8405c87b1001e 0x3aa007c0ed0f46 0x3c2e1801d095e 0x1e5c48888a6806f) (w 0x2ac26787b1007a 0xdc2e0801305e2 0x4c361800f0b86 0x26d404a8964806f))) (q (q (w 0x170c28987c08083 0x170c40484ad0092 0x4c01b8041001e 0x1ba4251870e801f) (w 0x22cc25688c6806f 0x223c00e40418ff2 0xaec21d8496812b 0x2de3cc86368157)) (q (w 0x2e611682210515 0x17d2051c0d30145 0x122060c6b502ba 0x4443bc40eb919a) (w 0xacc21240ed8ee2 0x18f43b881190ef2 0x137407686b702ae 0x242c045803c824b)))) (q (q (q (w 0x20c01e408b8232 0x1c7c04585dd163e 0xf2045c6d50232 0x2d4425f40af815e) (w 0x6c064803f139a 0x1a400a88d90e42 0x34c06e80e30bba 0x177201fc6ef015e)) (q (w 0xfe01f8117022a 0x23ec1de8099072d 0x1c340c785af0e42 0xf46188015155e) (w 0x38403f80390dde 0x22c01f80070012 0x2bcc56a81570c7a 0x260e4814b0d6e))) (q (q (w 0xe637780ad0e55 0xe201fc2b50011 0x4940a582dd03f2 0x2401f80db0b2e) (w 0x12201cc00904ee 0x49400880db0b2e 0xe601c861b0012 0xe401fc0250091)) (q (w 0x2406d8597024a 0x17dc2ac861a8073 0xe431e815502a2 0x32a01cc14b0012) (w 0xe601c82cf062a 0xf34397827d14f1 0xe41e381670dfe 0x5b431c82ce8073)))))) (q (q (q (q (q (w 0xc2c07a406983ea 0x22e1e3838480ff 0xeda04cc4510029 0x22c065c0ef0036) (w 0x32c1e3809917de 0x2884017408b97de 0x2fec25184ad0e6e 0xbe0458bef078e)) (q (w 0x122045c1b301dd 0x1dec02440998a12 0x30640ad8a3e81bb 0x3be0178ae70036) (w 0x3d638280cf0d61 0x45633e85cb0d01 0x260a08bc5cd0c69 0x2ca092c08b0036))) (q (q (w 0x49e23f849106d6 0x2a4094c8571165 0x23843a18a2b160a 0x36c045801b063e) (w 0x294c44a412b824a 0xc7c44788e1003a 0x4ae045812b0036 0x4b606d806d1609)) (q (w 0x8ec035c4ad00d5 0x1d0c08a80a904c6 0x49400d831f11c2 0x5c04581b3005e) (w 0x118408b408b8256 0x1dd40f180010e0e 0x6410d8705005e 0x29e05384d4822f)))) (q (q (q (w 0x1c043838a9b15fe 0x86c08b80f51232 0xbc00c81330df2 0x2d3207ac0db0116) (w 0x1ec0a48409049e 0x1f742fe8a03084e 0x1cbc00e8cf70512 0x1e6c00386431486)) (q (w 0x3e4370825b06ae 0x96c3978337054a 0x108c4fc814880f7 0x10242cd824f00f2) (w 0xcc02d823907d6 0x1e6c003807b03c6 0x1ddc2a9825b06ae 0x142437087c502ee))) (q (q (w 0xce1f58776800f 0xa9405c8b5109e1 0x122c14f405b812e 0x1b841448c710bfa) (w 0x1e414e80c280f3 0x7467b858b0e6a 0x3e4321872f00b6 0x1424019872f066e)) (q (w 0x1f140bb87770aa6 0x3d406d8139000e 0x14242a98a810116 0x190a003c0f5005e) (w 0x1cf41fc840109e2 0xce3898919059e 0xb3c1fc84f101b1 0x16e01980db04ce))))) (q (q (q (q (w 0x2ca03cc3eb0e01 0x194c03dc4910db6 0x1c0403c88e3119e 0x270c0244079819e) (w 0xcc06d805b00f2 0x414017808b000e 0x17343214007800e 0x4019c10d08c2)) (q (w 0x14242a9877703c6 0x16e05d821b005e 0x1e654d899d014d 0xbc38989190065) (w 0x1b404940338436 0x1e2049c25b04ce 0x1b203cc0bb0436 0x1e44ad85af019e))) (q (q (w 0x1e601980bb0436 0x18dc08c80a50979 0x12dc08689191516 0x16c019809300f2) (w 0x22c01780f5000e 0x25c1fb400781b6 0x12c4019c2a3003a 0x16e4c186f517ae)) (q (w 0x1d0a03cc267024d 0x7203cc07907d6 0x1e443e88e10042 0x1a5c42b86f68043) (w 0x24e0948a2a80f3 0x147457e800117b9 0x1e4258801d0126 0x201a04bc0190042)))) (q (q (q (w 0xce66d8cd90066 0x135400e818b1335 0xa8c4ce888f068a 0x2bf2052c21b1536) (w 0x2a2c05288e10002 0x2ec0198021021a 0x1c02d812d012e 0x3ea000c08b005e)) (q (w 0x12413380b50a9a 0x30c425940078a12 0xbc46c80d30292 0x1ab433381c90296) (w 0x20c03686b50d5e 0x36c49c80d7003a 0x122000c00102b6 0x2c3c3294021927a))) (q (q (w 0x175c0e684db00c2 0x1dec01780210132 0x1392010c001002e 0x2464167873d07f2) (w 0x22c01787130d7a 0x16e00080668067 0x238c033c2a3017d 0x3544b380fd0616)) (q (w 0x136c036c5d704c6 0x22c010803300b6 0x122010c001002e 0x5c3bd80210ee2) (w 0xa8c05440218002 0x2f5c48289830067 0xbc38989190e7a 0x39a02dc0210116))))))) (q (q (q (q (q (q (w 0x2364302407f80fe 0x5c2d4867d0152 0x1d0c29e807e812f 0x18600b809700c2) (w 0x19f405484ad0c09 0x5c03080d5021e 0x1862b7802f018e 0x24c20a80d500fd)) (q (w 0x2464030868f00f2 0x1fa030c017005e 0x12b406a870b0546 0x22c03086e90d02) (w 0x27ec01080170ef6 0x18e202dc05b0002 0x2f7416783f909e2 0xbc02d8afd1232))) (q (q (w 0xb7a02dc0210116 0x1861b283f50246 0x12c4151801d03ea 0x1af437a89051306) (w 0x1f6c15183f480f3 0x12c4256801d0d0a 0x98c47585a90cfa 0x4045802f04b6)) (q (w 0x7d4151806080ff 0x12b400e868500c3 0x19dc2d4867d0962 0x25e15b865a8127) (w 0x7404b8a951165 0x19c4478743160a 0x5c06a89670616 0x74030870a814b)))) (q (q (q (w 0x1acc01b84b1095a 0x1fc04980a50dd2 0x4045802f00f2 0x7201bc05b0042) (w 0x233443e8afb00d2 0xbc010805b006e 0xa8c48887268043 0x5c34686f508c6)) (q (w 0x233c03d8688806f 0x1a3c23182a30d0a 0x230a003c017000e 0x26400389a107d2) (w 0x1c2a003c02f002e 0x259c07e830b00ce 0x1c374868101aa 0x8400b808b006e))) (q (q (w 0x260a003c00113f6 0x1bc342403780de 0x25202dc67d095a 0xea418580e900ce) (w 0x35401b89fb12ce 0x22c010800700b6 0x122003c001002e 0x3c201bc77b0662)) (q (w 0x264420895b01aa 0x27ec00b877b006e 0x2f7201bc0070002 0x18e41ff8119003e) (w 0x1c01b8afd059e 0x1e010808b005e 0x1af448c81110e79 0x19da01bc713003f))))) (q (q (q (q (w 0x4445a3405b8bc2 0x259c1858067147e 0x246402d80d504c6 0x27440334061802e) (w 0x1c2a034c26301aa 0x1a0406a806911b2 0xdc04580610dd2 0x400b8021000e)) (q (w 0x4441074037805e 0x2e8c0b1879880c3 0x1c1678061096e 0xdc01780010042) (w 0xbc48c805a806f 0x16e00380210002 0x740fa85670119 0x19c4478743160a))) (q (q (w 0x35413189670616 0x22c017801f00b6 0x1c0108001002e 0x4445ee401f806e) (w 0x7c16783ff15f6 0xdc0038021005e 0x22c0348b08800f 0x43408713002e)) (q (w 0x1e01b800715fa 0x7e0888a3f12cd 0x1c9c4d083890699 0x22c01786f511b2) (w 0x400b809d01aa 0x2c0244021800e 0x27401080d504c6 0x400b877b0022)))) (q (q (q (w 0x7a005c0070116 0x2dc573401f82b6 0x2740a5809b0a76 0xde00381510002) (w 0x1b401b800b003d 0x1dec04580210092 0x440008017013a 0x3b40e3400b800e)) (q (w 0x440ad800b0092 0x400b80070ef6 0x23ec00d86188003 0x18543088613005e) (w 0xb2c1b5841e800f 0xa8c30c84ad061e 0x2c3c30e80a9084e 0x184c3108509005e))) (q (q (w 0x1c308860b0052 0xa401785650002 0x2e00086150c16 0xa8c00e839b0c31) (w 0x18740548097084e 0x14241ad8007015a 0x36c30386130c42 0x1844000800b0222)) (q (w 0x48448c401d8002 0x2c06d802f0c2a 0x1844000801d0c46 0x2c430a400b8002) (w 0x1424005861b0c22 0x600086130c42 0x8444d4400b817a 0x76137826b07da)))))) (q (q (q (q (q (w 0x814026825f00e9 0xe2405c828b0a62 0x9ac2b9802f0782 0x1f4385401f8002) (w 0x1041674021895a 0x23843a180a90053 0x6c18f802f0196 0x400e8016806f)) (q (w 0x1362d8873e8083 0x27ac2348c1709f1 0xbc02683b507ca 0xbc047800104d6) (w 0x13c0798049009b 0x16e01b80010016 0x1c3c1b581e111cd 0x1a0458782cb12de))) (q (q (w 0x2c02d86e90d66 0x16e01b8001005e 0x7a00ec01d0001 0x13c57d8a7701aa) (w 0x16c00e80010082 0xdc005401d806e 0x10f45048088803f 0x2b1a020ca5104d6)) (q (w 0x13c402089af06f6 0xbc16782cb07f2 0x27b437b40418002 0x16e00b87290d1e) (w 0x1ba438589110d01 0xbc020805b1232 0xdc00e801f002e 0x40278106803b)))) (q (q (q (w 0x6c005809d0a2e 0x74008801d0392 0x7407781c88023 0x266200fc001017a) (w 0x7c04e818502b6 0x4400e81c9005e 0x36c0268b128023 0x13c079401d8036)) (q (w 0x74024801f8036 0xfc200ec0110002 0x2e8a01bc11501aa 0xb3c1fc84e519aa) (w 0x5c00e8341006e 0x4017801101b6 0x413c855c803b 0x1224027855a8093))) (q (q (w 0x7400880010036 0x22cc0108592809b 0x5c0178049022a 0x13400e801101b6) (w 0x2243ed80948093 0x305c21e832d08da 0x1144135848904f2 0x13400e80110002)) (q (w 0x6c01b401d8092 0x7404e8517005e 0xde00880db002e 0xb82024c4650911) (w 0x29b2026c279097e 0x13460b843d065a 0x4228826b0912 0xdc00e814b0022))))) (q (q (q (q (w 0x102003c0070023 0x185448c86230016 0x1c00881a9005e 0x188c2d884e48017) (w 0x1c005802f1232 0x187200ec0110c2a 0x145c024801f015a 0x184c00580db0c0e)) (q (w 0x440008611000e 0x1864022811c8003 0x740a586110002 0x2c06d86070a2e) (w 0x219a000c0110c26 0x46c02a4007892a 0x4613a892c8017 0x28542988a191729))) (q (q (w 0x7600086c304f6 0x7e34d889d141d 0x17c48580270291 0x64000803d010a) (w 0x2a407180df03fe 0x39400c801b063e 0xafa013c001007a 0x1ac25b8073122e)) (q (w 0x1bd41c7823a805f 0xedc00f8209005e 0x6400a81150152 0xf42b38ab3033a) (w 0x6c18f80270002 0x2464223870a803f 0x6bc1a340218042 0xf1c010801d1012)))) (q (q (q (w 0x5fc3f5893508ba 0x95412b8c45044e 0x9d407280e30216 0x64000803d076e) (w 0xba010c31f0152 0x1cc47d869b0412 0x2a4585801900d6 0x67400c8115063e)) (q (w 0x8400a85671566 0x401e801b063e 0xac01e401f803e 0x6c18f801f0002) (w 0x3e0078ab2803f 0x6c00f874300ad 0x13741db8030803f 0x6e200fc01b003e))) (q (q (w 0x17c007402180a6 0x39406f89410292 0x7c0a5801b063e 0x3e000803d01c6) (w 0x2400d808700c5 0x3e007801f004f 0x1c4218869d0039 0x1ac37480a903ee)) (q (w 0xf406580250e86 0x7c00d831f0002 0x3e00f8027001e 0x4045cb804b08dd) (w 0xf40fa8bc7056e 0x714268401b8002 0x9dc0b385590652 0x401e800f156a))))))))) (q (q (q (q (q (q (w 0x19bc2928838803b 0xca4170829d045e 0x156404e8277038a 0x36c0118627032e) (w 0xf4007801d0296 0x40078ab50002 0x740f48000803b 0x844129400f801e)) (q (w 0x3c000818d04da 0x9ec1358a66803b 0x190a00fc00f0002 0xa140db4023818a) (w 0x9e00781a309ca 0xfd45c287530279 0x413b800f0546 0x12041fa4027804e))) (q (q (w 0x2f1c00d88f1101e 0x401e800f03ea 0x2ad4000401b81b6 0x2844fb80208057) (w 0x59404189e903ee 0xb3c271836b07f2 0x64000803d0c96 0xbe00780328043)) (q (w 0xf400e80150041 0x7400a853f0002 0x22018c001007a 0x28a004c02f0162) (w 0xa3432b80af04c2 0xb40008c630212 0x5fc5a585490012 0x20c4f48ab1033a)))) (q (q (q (w 0x60c04e8a7f0c8e 0xf400e877b0062 0x202004c0190002 0xdcc5cd80830fae) (w 0xfe41b584f10ff2 0x57c00782cf0596 0x54004802d8002 0xf4007801d0752)) (q (w 0xea401640318002 0x1dc2019c015001e 0x132a017c1cd005e 0x217401a844d0462) (w 0x6201ac1b91656 0xbc01e801d01ba 0x2ac01a402f8002 0x5e44f481f71562))) (q (q (w 0xbc03b80250106 0x324007803d0752 0x2601880090002 0x2414316803b0c7d) (w 0x1582017c5a9013e 0x3c1fa82850996 0x127418183188063 0xa8c0a680310302)) (q (w 0x1dc40754035801e 0x7401a80190ef6 0x260048001007a 0x3c00080e30a6d) (w 0x54010853e806b 0x65c5584021806a 0x52c53f86270106 0xde01a8001007a))))) (q (q (q (q (w 0x2f32010c0090042 0xca01dc2850576 0xe441414033806a 0x20424080e1106a) (w 0x7dc3eb880f0026 0x57c007808313d2 0xfc01940138002 0x243bb8001007a)) (q (w 0xec0098033839a 0x3c1d480210192 0x401e80090ace 0xcc0104013806a) (w 0x16bc018846f03ee 0x24000803d0026 0x1a940ab80228027 0x34401780d90ece))) (q (q (w 0x243bb80190a46 0x8601a80150026 0xe5c07080b906cd 0x80c04187d7057a) (w 0x102c04884811846 0xaec018855f081a 0xd4007828509e2 0x44c00080c902be)) (q (w 0xf400783a90042 0x4c00487770002 0xf2405886f48013 0x9c4cf80390b8e) (w 0x9dc0e283291746 0x6406d877b0ab2 0xf400481670056 0xe2402140138002)))) (q (q (q (w 0x267c5d184bf0792 0x9dc00d81c505c2 0xac00c8559001e 0x4c000800902ce) (w 0x2e8c41180648013 0x12fc0f68c99008e 0x34485839701ee 0x5940418aaf15be)) (q (w 0xc2268b970406 0x7c00a83db0a5e 0x14b4135827b009e 0x401e800f003a) (w 0xdc167400d8012 0x1c23683f90027 0x28541da85af00a2 0x9ec018801507ba))) (q (q (w 0x3400080bd0a5a 0x3c00482e3087a 0x1c5d18012800f 0x14bc23680bd002a) (w 0x14b41ee826b04f6 0x3400780090002 0x3043a38ac88027 0x860fb805c8037)) (q (w 0x5400c801b0059 0x4c22e84270682 0xc2d784930042 0x9ec297846d142a) (w 0xf6c00683dd04d6 0x2405e83a90a5a 0x4e000803d001e 0x8400980250051)))))) (q (q (q (q (w 0x14bc2d7846d0926 0xf741ed8a150006 0x9ac13d83a9002a 0x401e80bd0a5a) (w 0x1c006800f0012 0x8bc20288388007 0x189c170852d097e 0x59c2ac827d0056)) (q (w 0xf400780090006 0x12ec50e40038002 0x1e00782b1050a 0x101c58f81ab0199) (w 0x29fc0418ca903ee 0xc000803d0296 0xc003853e8013 0x401e801d002a))) (q (q (w 0x2e8c06840098012 0x256c00b877b002a 0x85400e80070546 0x401e800f08c6) (w 0x162003c0090006 0xc0038119001e 0x2e8c00282ce800f 0x3fc007801f0206)) (q (w 0x1c00880150006 0x160008003007a 0xee40058aab0a59 0x1c002800f0002) (w 0x2aac1cf40058006 0xa2c2e08769045e 0x50c09d81df052a 0x6b45b7811f028a)))) (w 0x8542d78a9b1526 0xf4007800108c6 0x7a400280030002 0x10006))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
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
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h48 h79 h90 h95 h109 h111 h123 h128 h184
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u119 := (R u127 (R u111 Z3260 111) 127)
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
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u140 := (R Z3434 u209 209)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2076594 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z1233 u84 84),(R u48 Z2333 48),Z3918⟩,⟨Z332,Z1447,Z2733,(R Z4040 u109 109)⟩,⟨Z614,(R u98 Z1732 98),(R u90 Z3007 90),(R Z4120 u107 107)⟩,⟨Z922,Z2053,(R u63 Z3268 63),Z922⟩⟩,⟨⟨(R u1 Z104 1),(R u90 (R u82 Z1316 82) 90),(R (R u48 (R Z2458 u47 47) 48) u176 176),Z3938⟩,⟨Z403,Z1503,(R u63 Z2811 63),Z4060⟩,⟨(R u79 Z658 79),(R u98 Z1827 98),(R Z3094 u188 188),Z4153⟩,⟨Z1027,(R u34 Z2134 34),Z3489,Z1027⟩⟩,⟨⟨(R (R Z190 u66 66) u84 84),(R Z1363 u155 155),Z2594,Z3958⟩,⟨Z486,(R u63 Z1560 63),(R (R Z2907 u119 119) u128 128),(R Z4079 u103 103)⟩,⟨(R u111 (R u79 Z759 79) 111),(R u34 Z1917 34),(R u63 Z3136 63),(R u111 (R u79 Z759 79) 111)⟩,⟨Z1130,(R (R Z2193 u47 47) u171 171),Z3730,Z1130⟩⟩,⟨⟨(R u65 Z239 65),Z1401,Z2670,(R Z4022 u103 103)⟩,⟨(R u79 Z543 79),(R (R Z1655 u95 95) u128 128),(R (R Z2961 u123 123) u125 125),Z4100⟩,⟨(R u79 Z805 79),Z1971,(R (R Z3226 u125 125) u128 128),(R u79 Z805 79)⟩,⟨Z1182,(R (R Z2271 u107 107) u112 112),Z3896,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1248,(R u48 Z2345 48),Z3924⟩,⟨Z353,(R Z1471 u157 157),(R (R Z2752 u119 119) u125 125),Z4046⟩,⟨Z618,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u63 Z3024 63),(R Z4125 u109 109)⟩,⟨Z941,Z2064,(R u63 (R u48 Z3272 48) 63),Z941⟩⟩,⟨⟨(R u65 Z125 65),(R u90 (R u82 Z1325 82) 90),Z2499,Z3944⟩,⟨(R u1 Z421 1),(R u90 Z1527 90),(R u63 Z2820 63),Z4064⟩,⟨Z701,(R u98 Z1837 98),Z3113,Z4157⟩,⟨Z1046,(R u98 Z2151 98),Z3500,Z1046⟩⟩,⟨⟨(R u1 Z205 1),Z1369,(R Z2620 u179 179),Z3985⟩,⟨(R u90 Z497 90),(R u63 Z1571 63),Z2920,(R Z4083 u109 109)⟩,⟨(R (R u79 Z771 79) u95 95),(R u98 Z1938 98),(R u63 Z3140 63),(R (R u79 Z771 79) u95 95)⟩,⟨(R Z1151 u151 151),(R u48 Z2224 48),Z3774,(R Z1151 u151 151)⟩⟩,⟨⟨Z275,Z1414,Z2681,Z4028⟩,⟨(R u79 Z555 79),(R u34 (R u1 Z1666 1) 34),Z2966,(R (R Z4104 u103 103) u109 109)⟩,⟨(R u79 Z811 79),(R (R Z1984 u47 47) u167 167),(R u63 Z3234 63),(R u79 Z811 79)⟩,⟨Z1191,Z2282,Z3903,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u90 Z1265 90),(R (R Z2377 u109 109) u112 112),(R Z3928 u103 103)⟩,⟨Z385,Z1490,Z2781,Z4050⟩,⟨Z638,Z1764,(R u63 Z3031 63),(R Z4130 u109 109)⟩,⟨Z963,Z2089,Z3318,Z963⟩⟩,⟨⟨(R u65 Z129 65),(R u90 (R u82 Z1332 82) 90),Z2525,Z3948⟩,⟨(R u65 Z440 65),(R u90 Z1533 90),(R u63 Z2826 63),(R Z4068 u107 107)⟩,⟨Z720,(R u98 Z1841 98),(R (R Z3120 u123 123) u128 128),Z4161⟩,⟨Z1069,(R u98 Z2158 98),Z3632,Z1069⟩⟩,⟨⟨(R u65 Z225 65),(R Z1388 u95 95),Z2636,(R Z3997 u109 109)⟩,⟨(R Z507 u66 66),(R Z1628 u160 160),(R Z2935 u185 185),Z4092⟩,⟨(R u48 Z790 48),(R u98 Z1948 98),(R Z3199 u190 190),(R u48 Z790 48)⟩,⟨Z1156,Z2233,Z3823,Z1156⟩⟩,⟨⟨Z300,Z1426,(R (R Z2699 u84 84) u114 114),Z4032⟩,⟨Z585,(R u98 (R u65 Z1692 65) 98),Z2992,(R Z4110 u103 103)⟩,⟨Z820,(R u48 Z2019 48),(R u63 Z3240 63),Z820⟩,⟨Z1202,(R (R Z2298 u47 47) u173 173),(R Z3907 u107 107),Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1273,(R u48 Z2448 48),Z3934⟩,⟨Z399,(R (R Z1497 u95 95) u125 125),(R (R Z2802 u86 86) u114 114),(R Z4054 u107 107)⟩,⟨(R u79 Z647 79),(R (R Z1794 u103 103) u107 107),Z3071,Z4145⟩,⟨(R u18 Z974 18),(R (R Z2116 u107 107) u109 109),Z3328,(R u18 Z974 18)⟩⟩,⟨⟨Z172,Z1343,(R u34 (R u18 Z2551 18) 34),Z3953⟩,⟨(R u65 Z449 65),Z1542,Z2898,Z4075⟩,⟨(R u79 Z752 79),Z1867,(R u63 Z3126 63),Z4165⟩,⟨(R (R Z1074 u81 81) u86 86),Z2172,Z3641,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1393 u95 95) u123 123),(R (R Z2645 u119 119) u123 123),Z4018⟩,⟨Z532,Z1643,Z2948,Z4096⟩,⟨(R u48 Z795 48),Z1961,Z3221,(R u48 Z795 48)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2247,Z3854,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z319,(R u90 Z1433 90),(R Z2722 u181 181),Z4036⟩,⟨Z598,(R u34 Z1715 34),(R u90 Z2998 90),(R (R Z4114 u107 107) u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 Z2026 48),(R (R u63 (R Z3247 u47 47) 63) u191 191),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1228,Z2329,Z3914,Z1228⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z1234 u84 84) u86 86),Z2339,Z3920⟩,⟨(R u79 Z334 79),Z1455,(R (R Z2747 u119 119) u125 125),Z4042⟩,⟨Z615,(R u98 Z1735 98),(R u90 Z3010 90),(R Z4121 u107 107)⟩,⟨Z934,Z2056,(R u63 Z3269 63),Z934⟩⟩,⟨⟨(R u65 Z115 65),(R u90 (R u82 Z1319 82) 90),(R (R u48 (R Z2459 u47 47) 48) u176 176),Z3939⟩,⟨Z404,Z1504,(R u63 Z2814 63),Z4061⟩,⟨(R Z669 u109 109),(R u98 Z1828 98),(R Z3096 u188 188),Z4154⟩,⟨Z1037,(R u34 Z2137 34),Z3495,Z1037⟩⟩,⟨⟨(R (R Z191 u66 66) u84 84),(R Z1364 u155 155),(R Z2615 u179 179),Z3959⟩,⟨(R u90 Z488 90),(R u63 Z1562 63),(R (R Z2909 u119 119) u128 128),(R Z4080 u103 103)⟩,⟨(R u111 (R u79 Z763 79) 111),(R u98 Z1932 98),(R u63 Z3137 63),(R u111 (R u79 Z763 79) 111)⟩,⟨Z1132,(R (R Z2195 u47 47) u171 171),Z3756,Z1132⟩⟩,⟨⟨Z244,Z1404,Z2673,(R Z4023 u107 107)⟩,⟨(R u79 Z544 79),(R (R Z1656 u95 95) u128 128),(R Z2962 u123 123),Z4101⟩,⟨(R u79 Z806 79),(R (R Z1979 u47 47) u167 167),(R (R Z3227 u125 125) u128 128),(R u79 Z806 79)⟩,⟨Z1184,(R (R Z2272 u107 107) u112 112),Z3900,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1259 u26 26),Z2374,Z3925⟩,⟨Z362,(R Z1473 u157 157),Z2753,Z4047⟩,⟨Z624,Z1746,(R u63 Z3025 63),(R Z4127 u109 109)⟩,⟨Z960,Z2065,(R u63 Z3273 63),Z960⟩⟩,⟨⟨(R u65 Z126 65),(R u90 (R u82 Z1328 82) 90),Z2511,Z3945⟩,⟨(R u1 Z424 1),Z1529,(R u63 Z2821 63),Z4065⟩,⟨Z706,(R u98 Z1838 98),Z3117,Z4158⟩,⟨Z1063,(R u98 Z2152 98),Z3517,Z1063⟩⟩,⟨⟨(R u1 Z206 1),Z1370,Z2623,Z3987⟩,⟨Z498,Z1606,Z2922,(R Z4084 u109 109)⟩,⟨Z777,(R u98 Z1942 98),Z3177,Z777⟩,⟨(R Z1153 u151 151),(R u48 Z2228 48),Z3794,(R Z1153 u151 151)⟩⟩,⟨⟨Z288,(R u90 Z1421 90),Z2690,Z4029⟩,⟨(R Z562 u107 107),(R u34 (R u1 Z1668 1) 34),(R Z2989 u26 26),(R Z4106 u103 103)⟩,⟨Z814,Z2011,(R u63 Z3236 63),Z814⟩,⟨Z1192,Z2283,Z3904,Z1192⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u90 Z1267 90),(R (R Z2378 u109 109) u112 112),(R Z3929 u107 107)⟩,⟨Z391,(R Z1494 u95 95),Z2782,Z4051⟩,⟨(R Z639 u15 15),Z1769,(R u63 Z3035 63),(R Z4131 u109 109)⟩,⟨(R (R Z964 u81 81) u84 84),Z2100,Z3321,(R (R Z964 u81 81) u84 84)⟩⟩,⟨⟨(R u65 Z130 65),(R u90 (R u82 Z1334 82) 90),(R (R Z2537 u81 81) u114 114),(R Z3949 u103 103)⟩,⟨(R u65 Z443 65),Z1536,Z2859,(R Z4069 u109 109)⟩,⟨Z721,Z1852,(R (R Z3122 u123 123) u128 128),Z4162⟩,⟨(R (R Z1070 u81 81) u86 86),(R u98 Z2160 98),Z3633,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1389 u95 95) u123 123),(R (R Z2641 u119 119) u123 123),Z4007⟩,⟨Z512,(R Z1629 u160 160),(R Z2938 u185 185),Z4093⟩,⟨Z791,(R u98 Z1949 98),(R Z3200 u190 190),Z791⟩,⟨Z1158,(R u48 Z2236 48),Z3847,Z1158⟩⟩,⟨⟨Z307,Z1427,Z2700,Z4033⟩,⟨(R Z588 u140 140),(R u98 (R u65 Z1694 65) 98),Z2994,(R Z4111 u103 103)⟩,⟨(R Z829 u112 112),(R u48 Z2020 48),(R u63 Z3241 63),(R Z829 u112 112)⟩,⟨Z1216,(R (R Z2299 u47 47) u173 173),(R Z3908 u109 109),Z1216⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1274,(R u48 Z2453 48),Z3935⟩,⟨Z400,(R (R Z1499 u95 95) u125 125),(R (R Z2804 u86 86) u114 114),(R Z4055 u109 109)⟩,⟨Z650,Z1799,Z3075,Z4147⟩,⟨(R u18 Z985 18),Z2117,Z3428,(R u18 Z985 18)⟩⟩,⟨⟨Z174,Z1347,(R u34 (R u18 Z2557 18) 34),Z3955⟩,⟨(R u65 Z450 65),(R u90 Z1545 90),Z2901,Z4076⟩,⟨(R u111 (R u79 Z754 79) 111),(R (R Z1900 u103 103) u109 109),(R u63 Z3127 63),Z4166⟩,⟨(R Z1075 u81 81),Z2178,Z3642,(R Z1075 u81 81)⟩⟩,⟨⟨(R u65 Z233 65),Z1394,(R (R Z2646 u119 119) u123 123),Z4019⟩,⟨(R Z534 u15 15),Z1646,Z2958,Z4097⟩,⟨(R u48 Z796 48),Z1962,Z3223,(R u48 Z796 48)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2265,Z3866,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z328 79),(R u90 Z1436 90),(R Z2724 u181 181),Z4037⟩,⟨Z599,(R u34 (R Z1729 u2 2) 34),(R u90 Z3001 90),(R Z4116 u107 107)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u48 Z2028 48),(R u63 Z3265 63),(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1229 u84 84) u86 86),(R u48 Z2330 48),Z3915,(R (R Z1229 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1235,(R u48 Z2341 48),Z3922⟩,⟨(R u79 Z340 79),(R Z1469 u157 157),(R (R Z2748 u119 119) u125 125),Z4044⟩,⟨Z616,(R u98 Z1736 98),(R u63 Z3019 63),(R Z4122 u107 107)⟩,⟨Z935,(R (R Z2058 u103 103) u112 112),(R u63 (R u48 Z3270 48) 63),Z935⟩⟩,⟨⟨(R u65 Z117 65),(R u90 (R u82 Z1322 82) 90),(R (R u48 (R Z2460 u47 47) 48) u176 176),Z3941⟩,⟨(R u1 Z415 1),Z1510,(R u63 Z2815 63),Z4062⟩,⟨Z671,(R u98 Z1829 98),Z3111,Z4155⟩,⟨Z1038,(R u98 Z2145 98),Z3496,Z1038⟩⟩,⟨⟨(R (R Z193 u66 66) u84 84),(R Z1366 u155 155),(R Z2616 u179 179),Z3960⟩,⟨Z489,(R u63 Z1566 63),(R (R Z2910 u119 119) u128 128),(R Z4081 u107 107)⟩,⟨(R u111 (R u79 Z765 79) 111),(R u98 Z1936 98),(R u63 Z3138 63),(R u111 (R u79 Z765 79) 111)⟩,⟨Z1133,(R (R Z2196 u47 47) u171 171),Z3765,Z1133⟩⟩,⟨⟨Z249,Z1412,Z2678,(R Z4024 u109 109)⟩,⟨Z546,(R (R Z1657 u95 95) u128 128),(R (R Z2964 u123 123) u125 125),Z4102⟩,⟨(R u79 Z808 79),(R (R Z1982 u47 47) u167 167),(R u63 Z3232 63),(R u79 Z808 79)⟩,⟨Z1187,(R (R Z2274 u107 107) u112 112),Z3901,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u90 Z1262 90),Z2375,Z3926⟩,⟨(R Z377 u136 136),Z1478,Z2755,Z4048⟩,⟨Z628,Z1751,(R u63 Z3029 63),(R Z4128 u109 109)⟩,⟨Z961,Z2076,(R u63 (R u48 Z3274 48) 63),Z961⟩⟩,⟨⟨(R u65 Z127 65),(R u90 (R u82 Z1329 82) 90),Z2512,Z3946⟩,⟨(R u65 Z434 65),Z1530,(R u63 Z2823 63),Z4066⟩,⟨Z718,(R u98 Z1839 98),(R (R Z3118 u123 123) u128 128),Z4159⟩,⟨Z1064,(R u98 Z2154 98),Z3553,Z1064⟩⟩,⟨⟨(R u1 Z207 1),Z1375,Z2624,Z3989⟩,⟨(R u90 Z501 90),Z1617,(R Z2933 u185 185),Z4087⟩,⟨Z788,(R u98 Z1943 98),Z3184,Z788⟩,⟨(R Z1154 u151 151),(R u48 Z2229 48),Z3799,(R Z1154 u151 151)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u90 Z1423 90),(R (R Z2696 u84 84) u114 114),Z4030⟩,⟨Z565,(R u34 (R u1 Z1669 1) 34),(R Z2990 u26 26),(R Z4108 u103 103)⟩,⟨Z815,(R u48 Z2013 48),(R u63 Z3237 63),Z815⟩,⟨Z1197,Z2294,Z3905,Z1197⟩⟩⟩,⟨⟨⟨Z88,(R u90 Z1268 90),(R (R Z2379 u109 109) u112 112),(R Z3930 u109 109)⟩,⟨Z395,(R (R Z1495 u95 95) u125 125),Z2787,Z4052⟩,⟨(R u79 Z645 79),Z1770,(R u63 Z3036 63),(R Z4132 u109 109)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z2111 u107 107) u109 109),Z3325,(R (R Z966 u81 81) u84 84)⟩⟩,⟨⟨Z139,(R u90 Z1337 90),(R (R Z2538 u81 81) u114 114),(R Z3950 u107 107)⟩,⟨(R u65 Z446 65),(R u90 Z1538 90),Z2869,Z4073⟩,⟨Z723,Z1854,(R Z3123 u128 128),Z4163⟩,⟨(R (R Z1071 u81 81) u86 86),(R u98 Z2161 98),Z3637,(R (R Z1071 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1390 u95 95) u123 123),(R (R Z2642 u119 119) u123 123),Z4013⟩,⟨Z522,(R Z1630 u160 160),Z2946,Z4094⟩,⟨(R u48 Z792 48),(R u98 Z1950 98),(R Z3201 u190 190),(R u48 Z792 48)⟩,⟨Z1161,(R u48 Z2241 48),Z3848,Z1161⟩⟩,⟨⟨Z310,Z1430,Z2706,Z4034⟩,⟨(R Z590 u140 140),(R u98 (R u65 Z1695 65) 98),(R u90 Z2995 90),(R Z4112 u103 103)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2021,(R u63 Z3243 63),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1217,(R (R Z2300 u47 47) u173 173),Z3912,Z1217⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1277,(R (R u48 (R Z2456 u47 47) 48) u176 176),Z3936⟩,⟨Z401,Z1500,(R (R Z2805 u86 86) u114 114),Z4057⟩,⟨Z652,(R u34 Z1810 34),(R Z3092 u188 188),Z4149⟩,⟨Z1023,(R u34 Z2125 34),Z3445,Z1023⟩⟩,⟨⟨Z176,Z1355,(R u34 (R u18 Z2560 18) 34),Z3956⟩,⟨(R u65 Z452 65),(R Z1550 u86 86),Z2904,Z4077⟩,⟨(R u79 Z755 79),Z1905,(R u63 Z3128 63),Z4167⟩,⟨(R u18 Z1077 18),Z2184,Z3644,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1399,Z2647,Z4020⟩,⟨(R u79 Z539 79),(R Z1653 u95 95),(R (R Z2959 u123 123) u125 125),Z4098⟩,⟨(R u48 Z797 48),Z1965,(R (R Z3224 u125 125) u128 128),(R u48 Z797 48)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2269,Z3868,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z329,Z1439,(R Z2726 u181 181),(R Z4038 u103 103)⟩,⟨Z612,(R u98 Z1730 98),Z3003,(R Z4118 u107 107)⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u48 Z2029 48),(R u63 Z3266 63),(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨(R (R Z1230 u84 84) u86 86),(R u48 Z2331 48),Z3916,(R (R Z1230 u84 84) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1247,(R u48 Z2343 48),Z3923⟩,⟨(R u79 Z343 79),(R Z1470 u157 157),(R (R Z2750 u119 119) u125 125),Z4045⟩,⟨Z617,(R u98 Z1739 98),(R u63 Z3023 63),(R Z4123 u107 107)⟩,⟨Z938,(R (R Z2059 u103 103) u112 112),(R u63 Z3271 63),Z938⟩⟩,⟨⟨(R u65 Z118 65),(R u90 (R u82 Z1323 82) 90),Z2488,Z3943⟩,⟨(R u1 Z417 1),Z1516,(R u63 Z2817 63),Z4063⟩,⟨(R Z694 u142 142),(R u98 Z1836 98),Z3112,Z4156⟩,⟨Z1039,(R u98 Z2148 98),Z3498,Z1039⟩⟩,⟨⟨Z194,(R Z1367 u155 155),(R Z2619 u179 179),Z3981⟩,⟨(R u90 Z491 90),(R u63 Z1568 63),Z2912,(R Z4082 u107 107)⟩,⟨(R u111 (R u79 Z768 79) 111),(R u98 Z1937 98),(R u63 Z3139 63),(R u111 (R u79 Z768 79) 111)⟩,⟨Z1136,Z2223,Z3773,Z1136⟩⟩,⟨⟨Z261,Z1413,Z2679,Z4026⟩,⟨(R u79 Z550 79),(R u34 (R u1 Z1663 1) 34),Z2965,(R (R Z4103 u103 103) u107 107)⟩,⟨(R u79 Z809 79),(R (R Z1983 u47 47) u167 167),(R u63 Z3233 63),(R u79 Z809 79)⟩,⟨Z1190,Z2281,Z3902,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u90 Z1264 90),(R (R Z2376 u109 109) u112 112),Z3927⟩,⟨(R Z378 u136 136),Z1481,Z2779,Z4049⟩,⟨Z637,Z1763,(R u63 Z3030 63),(R Z4129 u109 109)⟩,⟨Z962,Z2077,Z3317,Z962⟩⟩,⟨⟨(R u65 Z128 65),(R u90 (R u82 Z1331 82) 90),Z2513,Z3947⟩,⟨(R u65 Z437 65),(R u90 Z1532 90),(R u63 Z2824 63),(R Z4067 u103 103)⟩,⟨Z719,(R u98 Z1840 98),(R (R Z3119 u123 123) u128 128),Z4160⟩,⟨Z1065,(R u98 Z2157 98),Z3613,Z1065⟩⟩,⟨⟨(R u1 Z211 1),Z1381,Z2630,(R Z3995 u107 107)⟩,⟨(R u90 Z504 90),Z1620,(R Z2934 u185 185),Z4091⟩,⟨Z789,(R u98 Z1944 98),(R Z3198 u190 190),Z789⟩,⟨(R Z1155 u151 151),(R u48 Z2230 48),Z3817,(R Z1155 u151 151)⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u90 Z1424 90),(R (R Z2697 u84 84) u114 114),Z4031⟩,⟨Z581,(R u98 (R u65 Z1689 65) 98),(R Z2991 u26 26),(R Z4109 u103 103)⟩,⟨Z817,(R u48 Z2016 48),(R u63 Z3238 63),Z817⟩,⟨Z1200,(R (R Z2297 u47 47) u173 173),(R Z3906 u103 103),Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u90 Z1271 90),(R u48 Z2446 48),Z3932⟩,⟨Z398,(R (R Z1496 u95 95) u125 125),Z2793,(R Z4053 u103 103)⟩,⟨(R u79 Z646 79),(R (R Z1793 u103 103) u107 107),(R u63 Z3037 63),Z4143⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2112 u107 107) u109 109),Z3327,(R (R Z967 u81 81) u84 84)⟩⟩,⟨⟨Z158,Z1341,(R (R Z2539 u81 81) u114 114),(R Z3951 u109 109)⟩,⟨(R u65 Z447 65),(R u90 Z1539 90),Z2897,Z4074⟩,⟨(R u79 Z751 79),Z1866,(R u63 Z3125 63),Z4164⟩,⟨(R (R Z1072 u81 81) u86 86),(R u98 Z2163 98),Z3639,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1392 u95 95) u123 123),(R Z2643 u119 119),Z4017⟩,⟨Z528,(R Z1631 u160 160),Z2947,Z4095⟩,⟨(R u48 Z793 48),Z1959,Z3220,(R u48 Z793 48)⟩,⟨Z1167,(R u48 Z2242 48),Z3849,Z1167⟩⟩,⟨⟨Z316,(R u90 Z1432 90),(R Z2721 u181 181),Z4035⟩,⟨Z595,(R u34 Z1714 34),Z2997,(R Z4113 u103 103)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u48 Z2025 48),(R u63 Z3245 63),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1218,(R (R Z2302 u47 47) u173 173),Z3913,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1280,(R (R u48 (R Z2457 u47 47) 48) u176 176),Z3937⟩,⟨Z402,Z1502,(R u63 Z2808 63),Z4059⟩,⟨(R u79 Z656 79),(R u98 Z1826 98),(R Z3093 u188 188),Z4151⟩,⟨Z1025,(R u34 Z2131 34),Z3488,Z1025⟩⟩,⟨⟨Z185,Z1356,(R u34 (R u18 Z2561 18) 34),Z3957⟩,⟨Z455,(R u63 Z1557 63),(R (R Z2906 u119 119) u128 128),Z4078⟩,⟨(R u111 (R u79 Z757 79) 111),(R u34 Z1911 34),(R u63 Z3135 63),(R u111 (R u79 Z757 79) 111)⟩,⟨Z1129,(R (R Z2191 u47 47) u171 171),Z3706,Z1129⟩⟩,⟨⟨(R u65 Z238 65),Z1400,Z2652,Z4021⟩,⟨Z541,(R (R Z1654 u95 95) u128 128),(R (R Z2960 u123 123) u125 125),Z4099⟩,⟨(R u79 Z804 79),Z1970,(R (R Z3225 u125 125) u128 128),(R u79 Z804 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2270 u107 107) u112 112),Z3895,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1445 u84 84),Z2732,(R Z4039 u107 107)⟩,⟨Z613,(R u98 Z1731 98),(R u90 Z3004 90),(R Z4119 u107 107)⟩,⟨Z917,(R u48 Z2031 48),(R u63 (R u48 Z3267 48) 63),Z917⟩,⟨(R (R Z1231 u84 84) u86 86),(R u48 Z2332 48),Z3917,(R (R Z1231 u84 84) u86 86)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
