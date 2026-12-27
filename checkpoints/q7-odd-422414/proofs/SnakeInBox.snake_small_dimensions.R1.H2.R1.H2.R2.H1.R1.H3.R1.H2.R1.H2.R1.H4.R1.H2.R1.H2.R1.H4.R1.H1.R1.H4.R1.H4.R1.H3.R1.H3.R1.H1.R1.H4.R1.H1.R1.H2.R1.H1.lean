import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2563613 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 531455546046693398) (lf 6376087639) (lf 128658296356966)) (node (lf 5838659603) (lf 14228750536) (lf 7584210991) (lf 5838659603)) (node (lf 88521223381137) (lf 936862535504150670) (lf 67078129041502) (lf 88521223381137)) (node (lf 26941189316623) (lf 118761685926086) (lf 102265050841116) (lf 26941189316623))) (node (node (lf 1663117) (lf 8120639513) (lf 63229100089443) (lf 1663117)) (node (lf 7969714099905612644488) (lf 14564270279) (lf 4501537042520553046066) (lf 7969714099905612644488)) (node (lf 100617059377319) (lf 114912858284177) (lf 3309861) (lf 100617059377319)) (node (lf 3288719405) (lf 136903762043093) (lf 102266795671606) (lf 3288719405))) (node (node (lf 5301723143) (lf 549472143847866394) (lf 127558852821158) (lf 5301723143)) (node (lf 121506840682651) (lf 14698520779) (lf 136355885252788) (lf 121506840682651)) (node (lf 11879653513) (lf 12470512451469814947858) (lf 3309923) (lf 11879653513)) (node (lf 1080961229026328744) (lf 51133398212635) (lf 128655343566906) (lf 1080961229026328744))) (node (node (lf 7674638256168252850312) (lf 103916399665309) (lf 129207851638955) (lf 7674638256168252850312)) (node (lf 51678791516174) (lf 15906480269) (lf 16712114393) (lf 51678791516174)) (node (lf 12550791339) (lf 16443482325) (lf 131951059927056) (lf 12550791339)) (node (lf 4094107701) (lf 123709890978005) (lf 126458199326806) (lf 4094107701)))) (node (node (node (lf 4764852231) (lf 101717107859607) (lf 778327) (lf 1884262)) (node (lf 84023517546404981246148614) (lf 118211393167559) (lf 7449927759) (lf 84023517546404981246148614)) (node (lf 123156108116112) (lf 1712209) (lf 16644964576) (lf 123156108116112)) (node (lf 495422350444281870) (lf 1777753) (lf 123155772080156) (lf 495422350444281870))) (node (node (lf 1400987) (lf 136901614297257) (lf 15705358563) (lf 1400987)) (node (lf 7969822190145161560200) (lf 15638077641) (lf 134706483585203) (lf 7969822190145161560200)) (node (lf 100067236446375) (lf 123709085556881) (lf 3211569) (lf 100067236446375)) (node (lf 7583703087) (lf 136903762043081) (lf 123157516910646) (lf 7583703087))) (node (node (lf 113811198713999) (lf 103916399648923) (lf 66528037642343) (lf 113811198713999)) (node (lf 121508719730829) (lf 15772278987) (lf 8121147447) (lf 121508719730829)) (node (lf 15637749897) (lf 133605361377491) (lf 3219847) (lf 15637749897)) (node (lf 1466419) (lf 4501428942383386017818) (lf 1523770) (lf 1466419))) (node (node (lf 5570224147) (lf 103916332482716) (lf 129758144315562) (lf 5570224147)) (node (lf 270365) (lf 44535523139599) (lf 16712016057) (lf 270365)) (node (lf 1053944579064430763) (lf 48934106587159) (lf 100065759117336) (lf 1053944579064430763)) (node (lf 16443154611) (lf 121510733389981) (lf 1753174) (lf 16443154611)))) (node (node (node (lf 92919001391241) (lf 101167352037526) (lf 436900847076114464) (lf 136355548954736)) (node (lf 14362787991) (lf 117661570236615) (lf 62129856716849) (lf 14362787991)) (node (lf 1482921) (lf 62127843434513) (lf 3293443) (lf 1482921)) (node (lf 96218744414351) (lf 53332287348761) (lf 136349911810076) (lf 96218744414351))) (node (node (lf 10537279629) (lf 1116994424628740264) (lf 4353927054535982596166) (lf 10537279629)) (node (lf 3959644179) (lf 8560262142083443769480) (lf 134156727763122) (lf 3959644179)) (node (lf 3288670247) (lf 132506252353681) (lf 3195205) (lf 3288670247)) (node (lf 7583703057) (lf 136903762026649) (lf 133053121708086) (lf 7583703057))) (node (node (lf 2951695242168969052168) (lf 103366643826858) (lf 136904835915977) (lf 2951695242168969052168)) (node (lf 8117414157133615939724) (lf 14027432139) (lf 7986798679) (lf 8117414157133615939724)) (node (lf 58827831894059) (lf 133055538446547) (lf 100065222246416) (lf 58827831894059)) (node (lf 102816619602099) (lf 990912328639266970) (lf 126457662455886) (lf 102816619602099))) (node (node (lf 117110136316053) (lf 4026990640) (lf 132507057627309) (lf 117110136316053)) (node (lf 6509830169) (lf 4058707078566841499718) (lf 8255332443) (lf 6509830169)) (node (lf 15906218155) (lf 4353854988144777773126) (lf 119856968712216) (lf 15906218155)) (node (lf 12685058197) (lf 1008927827197329564) (lf 131956025983066) (lf 12685058197)))) (node (node (node (lf 109962438312073) (lf 8120639543) (lf 15101304993) (lf 2031736)) (node (lf 88520954929289) (lf 5436416071) (lf 16175145137) (lf 88520954929289)) (node (lf 56628003282983) (lf 132505178595533) (lf 3211543) (lf 56628003282983)) (node (lf 96768768688270) (lf 53332287234073) (lf 128654538260526) (lf 96768768688270))) (node (node (lf 3154255887) (lf 67624059232299) (lf 128108608643239) (lf 3154255887)) (node (lf 14698127515) (lf 120410416455883) (lf 136905641320661) (lf 14698127515)) (node (lf 12416524455) (lf 8855446076609906933904) (lf 3342667) (lf 12416524455)) (node (lf 97318524493969) (lf 9150593986187843240136) (lf 117660227125306) (lf 97318524493969))) (node (node (lf 6493974569610265067656) (lf 1548349) (lf 1117020816129196200) (lf 6493974569610265067656)) (node (lf 1812127759) (lf 15906513101) (lf 66528440164409) (lf 1812127759)) (node (lf 129204361732267) (lf 14295916693) (lf 119856431841296) (lf 129204361732267)) (node (lf 102266796671155) (lf 1810525) (lf 136353267253326) (lf 102266796671155))) (node (node (lf 1677910035) (lf 178126521466952) (lf 131957301805228) (lf 1677910035)) (node (lf 2214830097) (lf 114912858300615) (lf 8255135803) (lf 2214830097)) (node (lf 15906349229) (lf 119311441748167) (lf 131951596797976) (lf 15906349229)) (node (lf 1499191) (lf 6510338139) (lf 128657893703776) (lf 1499191))))) (node (node (node (node (lf 2617319431) (lf 531455546046595094) (lf 6376087631) (lf 131956831289446)) (node (lf 3691175943) (lf 1630279) (lf 7449960551) (lf 3691175943)) (node (lf 123705863938201) (lf 114363102478478) (lf 2040049) (lf 123705863938201)) (node (lf 61026184060943) (lf 118761685926038) (lf 113260167282716) (lf 61026184060943))) (node (node (lf 1269903) (lf 101717107974297) (lf 194620672491619) (lf 1269903)) (node (lf 7969822190145161576596) (lf 15638012103) (lf 4501537041969656250418) (lf 7969822190145161576596)) (node (lf 127005338443943) (lf 132506252353743) (lf 3326245) (lf 127005338443943)) (node (lf 3288719401) (lf 119311441764505) (lf 113261912113206) (lf 3288719401))) (node (node (lf 5301985295) (lf 549472143847800858) (lf 127558852591782) (lf 5301985295)) (node (lf 121508719730843) (lf 15772262603) (lf 8121147507) (lf 121508719730843)) (node (lf 15637815465) (lf 120410953392339) (lf 3342691) (lf 15637815465)) (node (lf 1080961229026328720) (lf 4501428942933745877066) (lf 131953878499386) (lf 1080961229026328720))) (node (node (lf 7674638256168252833928) (lf 103916399599773) (lf 129758144512202) (lf 7674638256168252833928)) (node (lf 1318945) (lf 8707854109071898132620) (lf 16712114361) (lf 1318945)) (node (lf 129205167055019) (lf 14832803989) (lf 136349106503696) (lf 129205167055019)) (node (lf 12416622771) (lf 123709890977997) (lf 131955757547606) (lf 12416622771)))) (node (node (node (lf 2617434119) (lf 100617327796375) (lf 778319) (lf 131957099724906)) (node (lf 118209782161559) (lf 127007486189767) (lf 7449927727) (lf 118209782161559)) (node (lf 123156108083344) (lf 53331750412361) (lf 3162371) (lf 123156108083344)) (node (lf 495422350444249102) (lf 53332287348821) (lf 126454307012636) (lf 495422350444249102))) (node (node (lf 1663131) (lf 136901614297241) (lf 16242229475) (lf 1663131)) (node (lf 1269787) (lf 15638143177) (lf 133605898215603) (lf 1269787)) (node (lf 126455515512999) (lf 132505178579089) (lf 3309875) (lf 126455515512999)) (node (lf 62125695688721) (lf 119311441666201) (lf 126456051843126) (lf 62125695688721))) (node (node (lf 13892968591) (lf 103916399583387) (lf 136905372803303) (lf 13892968591)) (node (lf 6936696433977169445004) (lf 15772377291) (lf 7986896999) (lf 6936696433977169445004)) (node (lf 8560118009301034123400) (lf 119861130461395) (lf 83572547584016) (lf 8560118009301034123400)) (node (lf 63225878470707) (lf 121510733439179) (lf 117661569302606) (lf 63225878470707))) (node (node (lf 3422773267) (lf 103915929829532) (lf 129207784521898) (lf 3422773267)) (node (lf 6509830173) (lf 44535523106831) (lf 136904835801273) (lf 6509830173)) (node (lf 4094009387) (lf 48934106488855) (lf 102264782405656) (lf 4094009387)) (node (lf 12685090997) (lf 123709890928797) (lf 123159932829786) (lf 12685090997)))) (node (node (node (lf 110511187435657) (lf 100617260679318) (lf 436900846807679008) (lf 1966192)) (node (lf 48929945346057) (lf 126457663258823) (lf 16175177937) (lf 48929945346057)) (node (lf 1482925) (lf 62128917192777) (lf 3326211) (lf 1482925)) (node (lf 792729753094504590) (lf 66526426882073) (lf 1277980) (lf 792729753094504590))) (node (node (lf 13758505101) (lf 1116994424494424216) (lf 4353927054535982596134) (lf 13758505101)) (node (lf 6107127827) (lf 1663051) (lf 133605831098546) (lf 6107127827)) (node (lf 3825541159) (lf 8855446076609906966728) (lf 3342661) (lf 3825541159)) (node (lf 91882494582086001678942224) (lf 123709622395033) (lf 136351656640566) (lf 91882494582086001678942224))) (node (node (lf 114908697043081) (lf 103366643826842) (lf 136904835915945) (lf 114908697043081)) (node (lf 8117414155484147122316) (lf 14832738507) (lf 7986798647) (lf 8117414155484147122316)) (node (lf 1342130966160048171) (lf 14564368595) (lf 102264245534736) (lf 1342130966160048171)) (node (lf 133602945179827) (lf 120960977617050) (lf 128656685744206) (lf 133602945179827))) (node (node (lf 116560313385109) (lf 4026990624) (lf 131957302051020) (lf 116560313385109)) (node (lf 270353) (lf 4058707078566841499662) (lf 8255332411) (lf 270353)) (node (lf 12685025453) (lf 4353854988144777773078) (lf 123155503644696) (lf 12685025453)) (node (lf 16443220149) (lf 1008927827197264028) (lf 136354072559706) (lf 16443220149)))) (node (node (node (lf 1171597) (lf 66524279136281) (lf 15101206689) (lf 1171597)) (node (lf 119307817394327) (lf 5973286983) (lf 132506789224625) (lf 119307817394327)) (node (lf 56628540203047) (lf 114912858316945) (lf 3178789) (lf 56628540203047)) (node (lf 96768768655502) (lf 66526963769369) (lf 131953073193006) (lf 96768768655502))) (node (node (lf 5301739535) (lf 67624059232283) (lf 128108608413863) (lf 5301739535)) (node (lf 120409073885339) (lf 129206509478091) (lf 136905641320629) (lf 120409073885339)) (node (lf 11342766217) (lf 8855446076609772716176) (lf 3342675) (lf 11342766217)) (node (lf 132503030849705) (lf 8265118743802991411352) (lf 119859250413626) (lf 132503030849705))) (node (node (lf 7674566190327676371080) (lf 4094124085) (lf 1117024664621220008) (lf 7674566190327676371080)) (node (lf 51679194202134) (lf 14027432077) (lf 545000433883349048) (lf 51679194202134)) (node (lf 12550774955) (lf 14832836821) (lf 123154966773776) (lf 12550774955)) (node (lf 133053122248883) (lf 53332555817045) (lf 1687630) (lf 133053122248883))) (node (node (lf 3691192343) (lf 1679561) (lf 7584211051) (lf 3691192343)) (node (lf 6509830173) (lf 114912858300559) (lf 1007735) (lf 6509830173)) (node (lf 15906218125) (lf 119311441748119) (lf 136349643374616) (lf 15906218125)) (node (lf 65424767508519) (lf 6510338135) (lf 131956428636256) (lf 65424767508519))))) (node (node (node (node (lf 1543626759) (lf 531454995955236886) (lf 778331) (lf 133056342933606)) (node (lf 5838659591) (lf 56630687948871) (lf 7449960527) (lf 5838659591)) (node (lf 123705863938193) (lf 114363102445710) (lf 2040033) (lf 123705863938193)) (node (lf 61026049777679) (lf 118761685827734) (lf 117658213859356) (lf 61026049777679))) (node (node (lf 1400975) (lf 136901614297269) (lf 194621209395299) (lf 1400975)) (node (lf 7969822186296669536392) (lf 13490512009) (lf 134706483716307) (lf 7969822186296669536392)) (node (lf 127005875314855) (lf 123709085573265) (lf 3162407) (lf 127005875314855)) (node (lf 62125695688745) (lf 123709622509769) (lf 117659958689846) (lf 62125695688745))) (node (node (lf 11745239183) (lf 549471593488007194) (lf 127008761233574) (lf 11745239183)) (node (lf 121508719763613) (lf 129207314800843) (lf 8121147495) (lf 121508719763613)) (node (lf 12416524425) (lf 133605092925651) (lf 3252619) (lf 12416524425)) (node (lf 1080961229026295952) (lf 4501428942933745877018) (lf 133053390143546) (lf 1080961229026295952))) (node (node (lf 1812127763) (lf 103916332548268) (lf 129758144512170) (lf 1812127763)) (node (lf 2214830105) (lf 1695823) (lf 136905641107641) (lf 2214830105)) (node (lf 15772016811) (lf 16443416725) (lf 1179664) (lf 15772016811)) (node (lf 12685058227) (lf 123709890977949) (lf 133055269191766) (lf 12685058227)))) (node (node (node (lf 4764917767) (lf 101167352135846) (lf 1843297) (lf 136355146301546)) (node (lf 12215058583) (lf 127008023060679) (lf 7449731119) (lf 12215058583)) (node (lf 160532187676712) (lf 62128917192783) (lf 3187075) (lf 160532187676712)) (node (lf 495421800352890894) (lf 53332287348809) (lf 128653330300956) (lf 495421800352890894))) (node (node (lf 1663147) (lf 136901614280857) (lf 16242262243) (lf 1663147)) (node (lf 3959660571) (lf 14564270217) (lf 134156727894226) (lf 3959660571)) (node (lf 126456052383911) (lf 123709085524113) (lf 3350935) (lf 126456052383911)) (node (lf 3288702993) (lf 136903762043033) (lf 128655075131446) (lf 3288702993))) (node (node (lf 113261375783055) (lf 102816351084699) (lf 132506789404873) (lf 113261375783055)) (node (lf 8117288054694580748428) (lf 1053962173398221003) (lf 7986896983) (lf 8117288054694580748428)) (node (lf 1400875) (lf 133055269994707) (lf 85771570872336) (lf 1400875)) (node (lf 11289920813158069854226) (lf 121510733439131) (lf 119860592590926) (lf 11289920813158069854226))) (node (node (lf 99516339658901) (lf 4094107681) (lf 132507057873101) (lf 99516339658901)) (node (lf 2214797329) (lf 61028331806735) (lf 1121530463204868280) (lf 2214797329)) (node (lf 11879686315) (lf 65426915254295) (lf 113259898847256) (lf 11879686315)) (node (lf 12416622741) (lf 123709890863261) (lf 126458467762266) (lf 12416622741)))) (node (node (node (lf 110512261243017) (lf 1515577) (lf 15101305049) (lf 136355683172466)) (node (lf 84122774184073) (lf 126458200129735) (lf 16175177905) (lf 84122774184073)) (node (lf 12081004712) (lf 62128917192721) (lf 3350935) (lf 12081004712)) (node (lf 96768768688294) (lf 53332287332377) (lf 100067235512366) (lf 96768768688294))) (node (node (lf 112710479126669) (lf 1531963) (lf 4353927053985891008550) (lf 112710479126669)) (node (lf 6107389979) (lf 58829979639883) (lf 2007157) (lf 6107389979)) (node (lf 2751782921) (lf 8855378520966094717072) (lf 3162439) (lf 2751782921)) (node (lf 97318524526737) (lf 136904298930329) (lf 1490998) (lf 97318524526737))) (node (node (lf 114910844559497) (lf 103366643761306) (lf 136904835670185) (lf 114910844559497)) (node (lf 8117414157133615890572) (lf 15906480331) (lf 7986667575) (lf 8117414157133615890572)) (node (lf 102816082665643) (lf 14832804051) (lf 113259361976336) (lf 102816082665643)) (node (lf 133603213615283) (lf 120960977551514) (lf 131955220676686) (lf 133603213615283))) (node (node (lf 116560313417877) (lf 4026925088) (lf 131957302050988) (lf 116560313417877)) (node (lf 6509830161) (lf 4058707078566841466894) (lf 8255266907) (lf 6509830161)) (node (lf 15906250925) (lf 4353854988144777674774) (lf 126454038577176) (lf 15906250925)) (node (lf 16443154581) (lf 995415378645057692) (lf 1785946) (lf 16443154581)))) (node (node (node (lf 1269901) (lf 8120639541) (lf 1013430876934635680) (lf 1269901)) (node (lf 101715094462601) (lf 5973286921) (lf 1085497268139327664) (lf 101715094462601)) (node (lf 56628003266567) (lf 123709085573321) (lf 3195173) (lf 56628003266567)) (node (lf 96218677297294) (lf 103972048106303450790821912) (lf 136351119769646) (lf 96218677297294))) (node (node (lf 43433863553039) (lf 32439015923739) (lf 127008828350631) (lf 43433863553039)) (node (lf 14698373275) (lf 13893214411) (lf 134706483601589) (lf 14698373275)) (node (lf 15637749927) (lf 1728595) (lf 3211609) (lf 15637749927)) (node (lf 132503030849681) (lf 1794139) (lf 123157785346106) (lf 132503030849681))) (node (node (lf 7674638247921714299016) (lf 4094124077) (lf 1925227) (lf 7674638247921714299016)) (node (lf 51679194202126) (lf 15906611405) (lf 545000433077911608) (lf 51679194202126)) (node (lf 129205167038635) (lf 16443449557) (lf 126453501706256) (lf 129205167038635)) (node (lf 133053390684339) (lf 53332555817037) (lf 119861129461846) (lf 133053390684339))) (node (node (lf 5838675991) (lf 1745097) (lf 7584211047) (lf 5838675991)) (node (lf 6509830169) (lf 114912858267791) (lf 1007727) (lf 6509830169)) (node (lf 8707709976289488486540) (lf 119311441649815) (lf 1245208) (lf 8707709976289488486540)) (node (lf 65424767508503) (lf 6510338127) (lf 136354475212896) (lf 65424767508503))))) (node (node (node (node (lf 2617368583) (lf 101717107957911) (lf 6376054863) (lf 136354877866086)) (node (lf 5838921751) (lf 12027736546106405347334) (lf 7449960495) (lf 5838921751)) (node (lf 123705863905425) (lf 113813011087502) (lf 1974497) (lf 123705863905425)) (node (lf 495422350444281894) (lf 118211594469526) (lf 119857237147676) (lf 495422350444281894))) (node (node (lf 1663119) (lf 101717107875993) (lf 133606435250403) (lf 1663119)) (node (lf 7969822190145161576584) (lf 14564335817) (lf 134706483716275) (lf 7969822190145161576584)) (node (lf 127005875364007) (lf 132505178595473) (lf 3244331) (lf 127005875364007)) (node (lf 3288719377) (lf 123709622509721) (lf 119858981978166) (lf 3288719377))) (node (node (lf 13892722831) (lf 103916399648939) (lf 1908841) (lf 13892722831)) (node (lf 121508719730837) (lf 14698537163) (lf 8121147479) (lf 121508719730837)) (node (lf 15637881001) (lf 133605361361107) (lf 3187075) (lf 15637881001)) (node (lf 1080961228892078224) (lf 4501428942933745811482) (lf 136351925076026) (lf 1080961228892078224))) (node (node (lf 3422740499) (lf 103916332548252) (lf 1062978719843958954) (lf 3422740499)) (node (lf 2214830097) (lf 61028331806795) (lf 16712016089) (lf 2214830097)) (node (lf 15772115115) (lf 1761367) (lf 85772107743256) (lf 15772115115)) (node (lf 12148170901) (lf 121510733455517) (lf 136353804124246) (lf 12148170901)))) (node (node (node (lf 9740205152083657170950) (lf 101167352135830) (lf 436900847076180000) (lf 1917034)) (node (lf 14362542231) (lf 127008023109831) (lf 1974385) (lf 14362542231)) (node (lf 1417385) (lf 53331750412305) (lf 3195139) (lf 1417385)) (node (lf 97318524477583) (lf 66526963769431) (lf 131951865233436) (lf 97318524477583))) (node (node (lf 909820593553129612) (lf 136901614182553) (lf 1892455) (lf 909820593553129612)) (node (lf 6107144219) (lf 15638012041) (lf 134156727894194) (lf 6107144219)) (node (lf 126456052433063) (lf 132505178546321) (lf 3178821) (lf 126456052433063)) (node (lf 3288670225) (lf 123709622493337) (lf 131953610063926) (lf 3288670225))) (node (node (lf 1187857) (lf 846779546229620890) (lf 132506789404841) (lf 1187857)) (node (lf 8117414157133615939732) (lf 5436448843) (lf 7986896951) (lf 8117414157133615939732)) (node (lf 58827831877675) (lf 133055538430163) (lf 95667175669776) (lf 58827831877675)) (node (lf 11289920815357093109778) (lf 120960977617098) (lf 123159127523406) (lf 11289920815357093109778))) (node (node (lf 117108525703317) (lf 3825606689) (lf 132507057873069) (lf 117108525703317)) (node (lf 270361) (lf 61028197556239) (lf 8255332459) (lf 270361)) (node (lf 12684992683) (lf 47834326425623) (lf 117657945423896) (lf 12684992683)) (node (lf 16443187381) (lf 1008927827197329612) (lf 128657491050586) (lf 16443187381)))) (node (node (node (lf 109962438246537) (lf 3825655833) (lf 15101305041) (lf 1982578)) (node (lf 119307280507029) (lf 1646665) (lf 132507057660081) (lf 119307280507029)) (node (lf 1368103) (lf 123709085573325) (lf 3211529) (lf 1368103)) (node (lf 792729753094504590) (lf 66526963769417) (lf 126455514972206) (lf 792729753094504590))) (node (node (lf 1171471) (lf 33539064422427) (lf 128108608643271) (lf 1171471)) (node (lf 12550643867) (lf 1486246156383649867) (lf 66528306159669) (lf 12550643867)) (node (lf 11879653543) (lf 8855446076609906966672) (lf 3342663) (lf 11879653543)) (node (lf 132503030849709) (lf 136903761928345) (lf 113262180548666) (lf 132503030849709))) (node (node (lf 114910844690577) (lf 102816283967642) (lf 1080992019110232232) (lf 114910844690577)) (node (lf 2214813711) (lf 14832771277) (lf 2039929) (lf 2214813711)) (node (lf 11745468587) (lf 16443416787) (lf 117657408552976) (lf 11745468587)) (node (lf 133603213631667) (lf 120410617757850) (lf 133054732320846) (lf 133603213631667))) (node (node (lf 1237015) (lf 3758489632) (lf 130307833036972) (lf 1237015)) (node (lf 794657) (lf 4058707078016750108686) (lf 8255266875) (lf 794657)) (node (lf 12684992653) (lf 4353854987594686316566) (lf 128653061865496) (lf 12684992653)) (node (lf 9002857885867424759956) (lf 1008927826794610844) (lf 126458870415456) (lf 9002857885867424759956)))) (node (node (node (lf 1400973) (lf 8120639529) (lf 1859683) (lf 1400973)) (node (lf 6789122479188201341064) (lf 14027399367) (lf 1990771) (lf 6789122479188201341064)) (node (lf 10847144912192706764806) (lf 132505178595529) (lf 3227941) (lf 10847144912192706764806)) (node (lf 1450033) (lf 123709622509781) (lf 1425454) (lf 1450033))) (node (node (lf 3154239495) (lf 67623924883483) (lf 127558852821190) (lf 3154239495)) (node (lf 119859250954395) (lf 129207314784459) (lf 134706416484532) (lf 119859250954395)) (node (lf 12416589993) (lf 63228026216531) (lf 3318163) (lf 12416589993)) (node (lf 132503030800529) (lf 51133398278171) (lf 126456320278586) (lf 132503030800529))) (node (node (lf 7674638256168252850316) (lf 4094124061) (lf 130307900137643) (lf 7674638256168252850316)) (node (lf 51679194169358) (lf 14832738445) (lf 16712114409) (lf 51679194169358)) (node (lf 15772000427) (lf 14564368533) (lf 128652524994576) (lf 15772000427)) (node (lf 3825639475) (lf 53332555816989) (lf 123159664394326) (lf 3825639475))) (node (node (lf 3691175955) (lf 1745101) (lf 7584211023) (lf 3691175955)) (node (lf 6509830161) (lf 114363102478534) (lf 974959) (lf 6509830161)) (node (lf 1433647) (lf 118211661586583) (lf 100066027552796) (lf 1433647)) (node (lf 531455546046693414) (lf 794719) (lf 1835104) (lf 531455546046693414))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x153a30dc3490701 0xbc22a7c1b10352 0x1876186847f07fa 0x187e23e847f0ba1) (w 0x12042cb80490ab9 0xa9c140462188fa 0xc1c14f83028c47 0x180c24085968c4b)) (q (w 0x11f4245859a8b2f 0x69c13b45978b2e 0x18a605a80da8c4f 0x17cc2e383f901ee) (w 0x18ae012830287f3 0x124316c31b0605 0x18c60d882768c5f 0x10fa319c0b50b79))) (q (q (w 0x942344635884e 0x18e61d582808c6f 0x83a31dc3ff0825 0x11f4280463d8272) (w 0x190610c81fe8c7f 0x116a321c2c5079d 0xd241e74645827a 0x192616886228c8f)) (q (w 0xaf4140464b860a 0x193e01383048c9b 0xc8618d83210501 0x194618386250529) (w 0x9da329c1630339 0x97c2c346558352 0x13dc2dd465784e6 0x131c2f0465989ea)))) (q (q (q (w 0x120c301465b898a 0x13442f3465d88f6 0x37232dc65b0c0e 0x198607b865f816a) (w 0x198e26384d50b65 0x198c2f384c90b49 0x192e32583068ccb 0x199e26284c90b55)) (q (w 0x199c2d984d30c0d 0xc1c01183d48ccf 0x5440c44669858e 0x3dc079855a8cd7) (w 0x19be19283048cdb 0xe12338c1ef0981 0x11a2339c29f054e 0x11bc33ac199004e))) (q (q (w 0x37a33bc159036e 0x19ee078867980f6 0x110233ec1e303b1 0x2e42dd467f824e) (w 0xc741404681816e 0x1a1614782fe8d07 0x18e2341c3e30d05 0xc5c14046398746)) (q (w 0x1a2620485e88d0f 0x17a4345c4c70c31 0x176426485a28d1b 0x1a460ab81988d1f) (w 0x84a349c4d50b69 0xe3c2d94695824e 0x17f234bc5a90b4a 0x17f234cc5a90432))))) (q (q (q (q (w 0x9e234dc5df098e 0x131c2e3452f8a5e 0xed4332469d8b72 0x145429143b5874e) (w 0x12c0ce4515821a 0x1a7e16383d48a47 0x1a86129802904a1 0x17f2351c16308d1)) (q (w 0x1192352c5a90992 0x112c30946a7884e 0x1aa614483048897 0x7c41b180c700e9) (w 0xc1401382fe8d57 0x170427c85ee8d5b 0x49c22146598cb2 0x1ac6093819c8d5f))) (q (q (w 0xc0c14a86b3805a 0x17b235ac04b060a 0x164a35bc605067e 0x5840cc46b984be) (w 0x11c424e46bb8096 0x11f430544718632 0x132c2f246bd8906 0xb4419d46bf89a2)) (q (w 0x1b061828307054e 0x1b0e30584870b35 0x1b0c240847b0b31 0x1b0e24385f88b33) (w 0x1b160b7817908d1 0xcea363c2d908f1 0x902364c27d04fe 0x9402c46cb8396)))) (q (q (q (w 0x44c11846cd803e 0x7ac12946cf821e 0x5440c646d183c6 0x146c2a3850a8da7) (w 0x10d236ac10d0002 0xab400b46d7822e 0x1b6e10c860c8db3 0x142e286850b0001)) (q (w 0x9d2286c35507ed 0x96413946dd833e 0x85c10c857a8dbf 0x171c0a8859c8dc3) (w 0x1b8e18f82808b3b 0x1b96014802b08d5 0x11aa373c2c5060d 0x62a374c025004e))) (q (q (w 0x86413b46eb8236 0x7fe0e581fe8ddb 0x86c377c07b0401 0x5bc0b981988437) (w 0x1bce09b81988de3 0xf5a341c3e10d05 0x1b7c12946f5858a 0x166c0d385608def)) (q (w 0x1be60bf81a90b37 0x136a2a7c54f0b35 0xa241c2459b896a 0xf5a37ec3a50df7) (w 0x18f409546ff8692 0x1c0614783068c7b 0xa02381c0230605 0xd6c140470587c6)))))) (q (q (q (q (q (w 0xb5c33983830e0f 0x1c2e14482fe8e13 0x71a386c2a10705 0xe94140470f8226) (w 0x43c1194711873e 0x1c5616983d28e27 0x1c1238bc3550501 0x43c0e1471987c2)) (q (w 0xac1e941c3838a 0xbe41c041c5879e 0x1c6e16583d685f3 0x4aa343c31d0d0d) (w 0x18f4109471d8272 0x1c7e0f984c08c7b 0x95a390c41f095d 0xa84148472383ae))) (q (q (w 0xfc413f83f28e4b 0xfce18a841287e3 0xe0a393c02b060d 0xd8425647298692) (w 0x1cb61a383d30e57 0xbfa397c25f04e9 0x1c341c34731858a 0x1cce01c85508e1b)) (q (w 0xb7c02e45958b2a 0x6642a7473585ae 0x1c541eb4737833e 0x1ce60eb84b28e2b) (w 0x110a39dc43d0855 0x11da39ec2a9053e 0xa9400c447785ba 0x1d0605a83c68e7f)))) (q (q (q (w 0xebe1d983af0501 0x13d415a80af078d 0x7a40f982508767 0x1d1601d80dc8e87) (w 0x159a3a3c0ad01b5 0xe1a3a4c54b01ce 0x1bcc0ce474b851e 0x1c0e01587028de7)) (q (w 0xadc289852d0a71 0x131428042b78002 0x1d360eb84ae8a73 0x1d3e01d830f05e5) (w 0x36a3a8c03b01bd 0x59c3914753810e 0x49422784408eab 0xc2e18584128eaf))) (q (q (w 0x9e23acc3d9081d 0xdc06f45338a66 0x1d7620f84308eb7 0xe023afc0fd081d) (w 0xa5417f47618526 0x1d96095820c8ec7 0x1d9e10681110255 0xe123b4c0b50789)) (q (w 0x4fc108476b8526 0x11ac01483d48edb 0x1dc609284408edf 0x74c257477388a6) (w 0xa4421f47758976 0x10fc32284448eef 0xb24315846a8c8b 0x1dee05583c48ef3))))) (q (q (q (q (w 0x912272c4e5041d 0x4f422b477d816a 0x12ec0e984b08eff 0x12cc0f484c08f03) (w 0x59c2344783895a 0x1e1e31584688f0b 0xf5a3c4c389081d 0x13e43a0478b817a)) (q (w 0x1e361cf87608e83 0x11943c7c02d08c5 0x1e4e1f086428f23 0x18723cac28f0701) (w 0x109c3c747978506 0x85c13b478f8d4e 0x1886310861e8f33 0x19ea3cdc3610e3d))) (q (q (w 0x1014314467b87fe 0x19861ff86608c53 0x36a3a2c40b0e89 0x1354280479d87fe) (w 0x144628880008f3f 0x2289c5130001 0x146c08640018a1e 0x146e28e810c8a1f)) (q (w 0x43228ec51f0219 0x14c413c410d8a42 0x147e2a3853484f3 0x2290c5470a49) (w 0x152428d40018a92 0x9e62a482788a37 0x144228ec5450a39 0x14b428945118a7e)))) (q (q (q (w 0x149626486408a27 0x1d02296c4090ea5 0x120c2804531880a 0x14fe103867c8a6b) (w 0xf0a2a2c4f50a01 0x14442954547856a 0x15261aa872a8a57 0x190625783570965)) (q (w 0x151233ec0870401 0x7c40394545890a 0x75c350472b81a2 0x1d4e26485008e83) (w 0x37a390c1c90e41 0x1f41b947a1810e 0x5c423c47a38726 0x118c3d3c46b0f4b))) (q (q (w 0x1eae19e83708f53 0xc0a3d6c1dd0419 0xad417847af858e 0x14dc14347b1890a) (w 0xb143d445378a26 0x1ece055852c8f53 0x3523dac4f10785 0xcf41e147b780e6)) (q (w 0xa0c19e83808f73 0xe0230ec61d0786 0x113421f47bb869e 0xa3421f47bd851a) (w 0x1f0621387bc8f7f 0x118a3e1c4270f05 0xa341c247c5884e 0x1f2604583848f8f))))))) (q (q (q (q (q (q (w 0x1f2e17a80050a25 0x1f3623682bf08c5 0xb2c3e7c0b907a9 0x1f4e14183848fa3) (w 0x1bfa3eac28d0701 0xb2c1ea47d78172 0x440a547d9817a 0x1f760b3846a8fb7)) (q (w 0x11023b7c2cb0edd 0x104a3efc4450546 0x19c43b347e1861a 0x7940ed47678982) (w 0x9520edc25704aa 0x1f960b387e3816e 0x1eea3f3c2b30f71 0x7123f4c27d051a))) (q (q (w 0x75c10647eb869a 0x1fbe03a80a88fdb 0x9ca3f8c2b505e5 0xf9c14047f3842a) (w 0xb743d247f587d2 0x54a3d2c46308d6 0x10420a9c51d0a4e 0x4a4220451d861a)) (q (w 0x8440f181dc8a4f 0xe2420947f78426 0xa341d483848ff3 0x19261a986488ff7) (w 0xa023fec46d08c5 0x10fa3ffc3a90742 0x11443df480188a2 0xedc1d882808f7f)))) (q (q (q (w 0xd6c16b86229007 0x201606380a88c47 0x37a403c34d079d 0x12fa049c0510126) (w 0xf643bd480983e6 0x139627284ae8ef7 0xa02405c0770f39 0x75c129480d85ae)) (q (w 0x12ec0ea84b0901f 0x204e1a584ac9023 0x10fa3b2c1d70ec9 0xcfc1b84815851e) (w 0xbfc1508762902f 0x190e1a986428ec7 0x6ce0d9851b0a51 0xc0a28dc047060d))) (q (q (w 0x13bc29a4529808e 0x206632786848a6b 0xf520f9c1f304a5 0x34143481b8fea) (w 0x1eea006c37306e2 0x190a143c27d0512 0xb24380464386b6 0x1ff615d87fc903b)) (q (w 0x1a1240fc70307a9 0xb4c3834821858e 0x209618486ac9047 0xc0a3d7c0470f5d) (w 0x20a602388278592 0xd14415c4b90959 0x18b615d862c905b 0x1b8a417c2bb05fd))))) (q (q (q (q (w 0xc7c38546e38632 0x20c60438628863f 0x762419c2890d59 0xb4c38b483583ca) (w 0x20de1a9834e8e2f 0x20e621f82ab0c89 0x4a2400c28b1001 0xb64140483b826e)) (q (w 0x20fe1638624907b 0xe02420c33f06e5 0xcfc3da48438512 0x211621386448f6b) (w 0x211e260811308f1 0x169434b83fb081d 0x11a424a819887f7 0x1d663ac83d49093))) (q (q (w 0x212e2d684850b45 0x199a426c16508d1 0x952427c665051e 0x8842d9485182c2) (w 0xff43fc838290a7 0x21560b182568ff3 0x9d242bc42708d5 0x12c18148598362)) (q (w 0x98c130811490b7 0x217e0d4827490bb 0x6860d081a30a1d 0x68e1f683eb0501) (w 0x95a317c2bb0c5d 0x20ea430c25503ca 0xd4c256483b831e 0x6f40cc435d86ba)))) (q (q (q (w 0x21960b1825490c7 0xd72433c4970331 0x12c183435d884e 0x21ae1a9834a90d3) (w 0x21b6379812d0339 0x1c1239dc49f0e75 0x6f40cd470586b6 0x17c0a0873e90df)) (q (w 0x4f4096473f80b6 0x1f1421387a690e3 0x75425d84ae8f4f 0x21d6091819490e7) (w 0xf1a420c4cd1081 0xa2c1404877856a 0x21ee08b818a90f3 0xc1c311802307a1))) (q (q (w 0x1de243ec2c705fe 0x17fa43fc28105b2 0x79413543ff87fe 0x2032441c1731103) (w 0x20361eb83d506aa 0x7a40ec4885853e 0x21b2443c4b3095a 0x19241c248898052)) (q (w 0xa841494649860a 0x12ca445c3870706 0x7a4259488d8692 0x1b52447c349095a) (w 0x764259416b82d6 0x76a448c349111e 0x49c108489382c2 0xa3c016886c912b)))))) (q (q (q (q (q (w 0x4a244bc3050606 0x226621f8445027a 0x3e60d380f90e5d 0x69c2fd83270ab5) (w 0xb7423c472f8352 0x227614784449137 0x221618388850605 0x226244fc28d0501)) (q (w 0x77410748a1851e 0x1fdc09581110272 0x229624984689147 0x46608e81190da9) (w 0x1e6208ec41f0869 0xb5c19d48a78352 0x1c04324874a9153 0xde43254649851e))) (q (q (w 0xa8c1c2437986a6 0x115c27648ab8556 0x22be0bc8478915b 0xf52458c1a90311) (w 0x22ce3c5834d06aa 0xa5245ac3550699 0xb5423548b78542 0xe42aa48b988ca)) (q (w 0x10c06f48bb8086 0x22fe0d4818a917b 0x230604384d506e5 0x230e2db80ad0b05) (w 0x23162e180ad0b1d 0x952463c46f08c9 0x22be45c8465115e 0x954464c0230331)))) (q (q (q (w 0x12bc32086709197 0x233609681948ce3 0xa42467c30f0821 0x109c22248d18fbe) (w 0x2356213844091a7 0x65246bc1eb04a1 0xd2a46cc13f0272 0x1bc412a48db86aa)) (q (w 0x78c46b48dd82aa 0xc3c18a85d491af 0x23861ef859291bf 0x238e2c8839b0acd) (w 0x23962f9839b0ae1 0x17d2455c8ab08b1 0xa142d148e191c2 0x23a601386fe91cf))) (q (q (w 0x23ae13d827d07e9 0xe0a476c8e10bfd 0xcb414048ef811a 0x5cc46448f18652) (w 0x231a479c25104ae 0xc00748f582b2 0x9ec19c4003853a 0x940cd400f866e)) (q (w 0xa7609f813911b2 0x128a19bc4030fe1 0xcbc1404339867e 0x1fc605d83d2865f) (w 0x13ac0a382ab08b5 0x23de18c882e89d7 0x23e615582a10c69 0x110247dc12503b1))))) (q (q (q (q (w 0x116c29348fd88a6 0x2406338820e91ff 0xa02481c21103b1 0x2262482c46d089a) (w 0xb14181490782fe 0xc9402483029213 0x99c08982689217 0x9a6154845a84cf)) (q (w 0xe4e1c783930ae5 0xe4c2bd83910bf9 0x177c1cd856e8727 0x7a425481dc8bbf) (w 0x115c24d8198921b 0x177c2f3490f8552 0xad430743938726 0x15b41c885ca8bbf))) (q (q (w 0xe0415187609223 0x245601281949227 0x19d244bc04b112d 0x24540cd467582ca) (w 0x50c09e819a922b 0x24661528016922f 0x2a248dc2d908d1 0x121c335491d80da)) (q (w 0x97c07d82748cd7 0x1c161d28704923f 0x2022490c37b10d5 0x4d4001480986c2) (w 0x4d620488c08007 0xeca420c4011081 0x101432f43b38806 0x205e26688168cbf)))) (q (q (q (w 0x1f823d0c4090f41 0x10243d147e187fa 0x1e8e20083c88813 0x205a19bc485066d) (w 0xea414348178802 0x14761fe851c850f 0x10222a2c4030a89 0x132c29a4409898e)) (q (w 0x100620087b48a6b 0x130632084c1095d 0x18d23dac2c51215 0xb1444248c18522) (w 0x176c18785649247 0x99e13381f6861f 0x1822492c1650331 0x24a62ed8927850a))) (q (q (w 0x1e8a495c0291191 0x116a496c3030566 0x1862497c4410fbe 0x10aa498c6090892) (w 0xc442e749338956 0xcfc3d149358ab6 0x119445c84788f47 0x23464688444926f)) (q (w 0xf5a49cc2c90ca1 0x83a49dc42d0956 0x75c338493d8116 0x13040928428927f) (w 0x1c424a0c1d70fda 0x74408a494387da 0x251e0158254928b 0xf524a4c3490959)))))))) (q (q (q (q (q (q (q (w 0xb2c3c5494b8176 0x9541318944929b 0x8c12a494f84ae 0xe1c150870692a3) (w 0x8c35849538706 0x75c0e884be92ab 0x24dc0ba8464897f 0x25660a1892e92af)) (q (w 0x4524adc1270419 0x4524aec8d711b2 0x1d324afc2250452 0xb437f41f383e6) (w 0xf2c17f49618052 0xf2c1c049638702 0x174408d85a292cb 0x122c243860092cf))) (q (q (w 0x25ae056858692d3 0x90a4b6c0dd0cbe 0x13cc365496f89ee 0x25c619582808d97) (w 0x24524b5c0b512d5 0x13bc2e04973825a 0x1ec2b7497589e6 0x133c100456f810e)) (q (w 0x133c0ff49778396 0x25e6057858083ff 0x15bc2b4807d0b49 0x25ee01c81888adf) (w 0xf4a4bec48702a2 0x25fe1a4871512a6 0xaae15182ab0c35 0x186c21b82c71225)))) (q (q (q (w 0xaac14088230a92 0xd241e987150dfe 0xbde20582f69227 0x11a24c0c0870405) (w 0x24cc12b49838052 0x1e2c05e816708d6 0x10cc25a87209267 0x1d32219c4db0a4a)) (q (w 0x255a25ac93f09c6 0x11e226dc465092a 0x89404642e185c2 0x10c2e74721845a) (w 0x1234021818a927f 0x32c01a83ee92af 0xe406f4985819e 0x16b408d8600930f))) (q (q (w 0x174a4c4c18b0cd6 0x7024c5c48d090e 0x5040e0498d827e 0x15d24c7c05f00b6) (w 0x75c258499181de 0xa1424482f49327 0x1c4e0898712932b 0x265e12d821d04e1)) (q (w 0x26660bd817500bd 0x197a4cdc3d901a1 0xb2c235499d806e 0x58c26d88ca933f) (w 0x136c0bc88ca9343 0x11960b18465126e 0x75c26081670e85 0xe5c18549378e9a))))) (q (q (q (q (w 0xe5e09389148617 0x25624d1c49f0f59 0x25661cb867f024e 0x61c0c48007023d) (w 0x47e0b088f2800f 0x1a3a1c7430981 0x148a003c50f0a42 0x2422287c12702ca)) (q (w 0xdc18245218092 0x2696374892491e7 0x662348c0450d21 0x26a60b289a78096) (w 0x1e424d5c42711a1 0xb2c49949ad88f2 0x1c4c0b0895c9267 0x23f609188fc8e27))) (q (q (w 0x26be25986410695 0x64a4d8c0370335 0x45c2924193822e 0x26d6041850a9367) (w 0x22a631288a90605 0x142a4dbc48b0a01 0x1fc4da40b18162 0x26e6021818c936b)) (q (w 0x43421184b70941 0xfc28844238a82 0x1ba401488848943 0x14f41ce44b788d6) (w 0x5d4234427984f2 0xcac197439d82da 0xcbe03b86288657 0x140229ec4c30bc9)))) (q (q (q (w 0x51c3b8454189ee 0x1dc61c487e08bcb 0x8324ddc3d90a39 0x197a4dec1e503d6) (w 0x4843d649bf8086 0xf601e81889383 0x197632e86bd0c01 0x15fa35ec21904e5)) (q (w 0x133430a457f8432 0x14ac0e749c3898e 0x27160b087e2839f 0x167a3adc75b0335) (w 0x1ac0e749c78336 0x73e02586f280d7 0x182a4e4c01f01a5 0x14b42da49cb8a3a))) (q (q (w 0x19f626a867c939b 0xc3c20849cf8392 0x274e02187a093a3 0x1e824eac47b0be1) (w 0x11ec2ea49d7806e 0xc342b049d9890a 0x185a46fc8df0aaa 0x17424edc5f509e2)) (q (w 0x110a4eec48d0916 0x5e444049df88a6 0xd8425f49e184aa 0x27963d085a893c7) (w 0x279e26a84d10b55 0x5544f4c1b50331 0x1b84429856893d7 0xda61b483c490a7)))))) (q (q (q (q (q (w 0x1952375c48b0dd5 0xda406d49ed8432 0xefc1b94369881e 0x16ba1dfc40f01b6) (w 0x69c01e49ef8f42 0x123424085d4807b 0x158c10c855093e3 0x27d6165846893e7)) (q (w 0xda605a84f906d1 0x8423d6c1250f59 0x62c13b8117042a 0x27e607b852c93ef) (w 0x27ee2ee80870b4d 0x6224fec133030d 0x3dc13b49ff829a 0x104416783c69403))) (q (q (w 0x195430942cf87ba 0x7a60f481149407 0x332502c0b50b41 0x200c0544a07806a) (w 0x282e03780cc9413 0x69c4be4a0d87ce 0x284627c85f4941f 0x255a2cec59d0c19)) (q (w 0x130c2eb41fb83f6 0x22628c80889427 0x146611181d31279 0x11a250ac03100b5) (w 0x110250bc6c508f2 0x3fc2a64a198272 0x14f42f340ff81f6 0x13d4307453d9386)))) (q (q (q (w 0x262c28045e78bea 0x182c27a85f09387 0x28762a2860e9437 0x17622bfc57f0b21) (w 0x17a250fc5a30432 0x134c2d246938d26 0x14722d2c9e70bc2 0x13343024a2181f6)) (q (w 0x28522f0c6bf0bc2 0x4ec09546bf8026 0x9940bb80cc8257 0x1df60a8877c82ef) (w 0xeca19cc4210671 0x5b408a43df87be 0x133c26585aa8843 0x13be277860e9447))) (q (q (w 0x174a512c6670a01 0x169a513c5b709ee 0x17ca514c5f30992 0x24ba515c60d09ea) (w 0xc3c2094a2d8252 0x28c627b85c8945f 0x16b21dcc3530771 0x182a519c5a109ee)) (q (w 0x172251ac5c302a2 0x132430c4a378cbe 0x52a51dc5b51473 0x10c2db40998132) (w 0x28f626586008297 0x1d1a508ca110b91 0x13cc30b4a3f81d6 0x13242e34a418b92))))) (q (q (q (q (w 0x39c2c44a438b42 0x291626385d881cf 0x1842052c0910149 0x15d2523c5af0992) (w 0xefa524c56909a6 0x21da1dfc39100fa 0xe6c2e3487789ea 0x215c0b887c49497)) (q (w 0x15f41cd8618949b 0x292e525856a8737 0x293e2be83910bd1 0x1822522ca450b95) (w 0x1772528c5e909a2 0x16122eec5f3098e 0x18422c2c591098e 0x1ca529c5e3098e))) (q (q (w 0x295606580d106c6 0x1e7249bc427126d 0x13bc30b4a578156 0xf5c25587a494b3) (w 0x28c43074a5b87aa 0x297636384689463 0x17d252fc4c50a89 0x2d42fa4a37946e)) (q (w 0x28fc4714a618b92 0x13142e348e39496 0x2d42a94a3f8b7e 0x37c06d80390ab2) (w 0x130c262860494c7 0x299626586148c0b 0x183a533c0b907a1 0xc12534c5c902a2)))) (q (q (q (w 0xb2428d4a6b808e 0x9a441087e894db 0xa3c40a88390c8a 0x191608887ac84d3) (w 0x18163028a650c0d 0x130c30847ad8a02 0x284e50985d89043 0x175a532c4cb0c05)) (q (w 0xe12537c5d10996 0x132c3044a71851e 0x29d60a8824294e7 0x29de30289690a01) (w 0x29e62db84f90b99 0x161a53dc37d0e49 0x110253ec7470c52 0x253253fc1250286))) (q (q (w 0x276c52c87d9116a 0x180c26885e29503 0x5ee0bd82e089a3 0x2652170c1b50d21) (w 0x100c3d84407880e 0x1ec626a89808d23 0xc2a0f9c1d103e5 0x123401e430b87fa)) (q (w 0xff60798986807b 0x22f23bec4f50ef9 0x4444a049818816 0x25ce08789729283) (w 0x108a049c0ed0125 0x109c25644238986 0x100e2018876930f 0x262243bca811481))))))) (q (q (q (q (q (q (w 0x9c459498992d2 0x5c60b88114932b 0x155e2ab84c70ac5 0x2a062f586290b79) (w 0x1d2407280ed0a99 0x3b6188840681cb 0x16f2188c127125d 0x1752203c5b9071e)) (q (w 0x16e630f86030912 0x187e30785350c11 0x1d2630784830c11 0x2a0e2fb84890b9d) (w 0x185a542c4890bb5 0x39c2ad461f8c3e 0x12c49c40e781fe 0x17fc1c785e881ff))) (q (q (w 0x2a2629c8608950f 0x2a2e2e084830b7d 0x2a362c584830b19 0x2702547c0390abd) (w 0x4f413449c18222 0x19aa134c815113a 0x1f541404a918086 0x2a4e03b89808fab)) (q (w 0xd240e285490f05 0x2a5e24285d0952b 0x17da542ca850c11 0x171a54cc5fb08fa) (w 0x13dc2fc4407880e 0x48448a4a9b8b7a 0x2a7e00e80d4953b 0x209e1648a5d104d)))) (q (q (q (w 0x23a252eca9d0229 0x23a64b081991192 0x15aa492c0451249 0x7cc2604aa181fa) (w 0x75c3aa8aa38852 0xc0c0ba86c6954b 0xb24025819908d2 0x2dc552417582ca)) (q (w 0x2aa60238938954f 0x1422555c0b91035 0x82c0ce4aad881a 0x27fe4ff8256955f) (w 0x136628084d90ca9 0xe241c783830bd1 0x2ace0e482449563 0x238a55ac19f1229))) (q (q (w 0x267a471c0770116 0x124413b499f82ca 0x27a248c5010826 0x16a36cc0a30db2) (w 0x16741214ab78026 0x79e0f380d29573 0x1b5a28ac25d0a29 0x1daa36bc19d083e)) (q (w 0x222c1a7827d06a6 0x18ae016862a8ed7 0x452431c04510c5 0x58c5514abb836e) (w 0x1822551c1d704ae 0x167c3d68abd8916 0x1eb63a487ac957f 0x17a41c780ff145d))))) (q (q (q (q (w 0xc0c43384669583 0x119e0b282c90096 0x1dac045839b145d 0x5944318ac108ce) (w 0x2ab42158abf0f5a 0x219e262860888cf 0x1402544c7491511 0x26dc3044abf8e92)) (q (w 0x2b06433859f136f 0x26a442d849708d1 0x2a7224bc1650592 0x136c4d2485b8376) (w 0x14641cd44db82ca 0x218c517838f0bd2 0x19dc08a849702ca 0x119c5448ac110b6))) (q (q (w 0x4840ca439b955a 0x2a9450844678376 0x22ca1cdc39b13b6 0x45224bc255005a) (w 0x22142e8451991ba 0x1ba4280848b091a 0x167c2158a770596 0x1eb233bc39b0c0a)) (q (w 0x10ac1cd8677133e 0x1eb649385e88cef 0xdc42f482c71251 0x17a41c785e90cb6) (w 0xf4c1ea833d0692 0x1e0a493c39b0cee 0x1c6c471842907ce 0xe3c2f483490706)))) (q (q (q (w 0x19dc552840f0712 0x19de49383d90736 0x1d62300ca970c01 0x1f645204759871e) (w 0x253452c48e394b2 0x249e1cd86771482 0x238c49383cb0fb9 0xe6c33b8a591482)) (q (w 0x2a9451848e38856 0x1c6c33bc8e30cee 0x1b8c17f471b8736 0x17a41658758924f) (w 0x238c1cd871b0692 0x29a4121439b8cee 0x1c0a121c5c90d72 0x218c2098a2f0612))) (q (q (w 0xa405c82430b3e 0x1b941cd42438156 0x174a209c61f0856 0x180630084830912) (w 0x187e01580230ca1 0x75c3a680290e85 0x19de21484130736 0x19dc4338659157d)) (q (w 0x17a41c782428cef 0x19dc1cd80bd1462 0x10a433b8a95155a 0x235c3b242438826) (w 0x1a84362826b0222 0x75c0158029016e 0x219c50889b68cef 0x104c12186770b3e)))))) (q (q (q (q (q (w 0xa442446778736 0x19dc38dc02b0046 0x19de1218aad0736 0x176c1e787ad0f55) (w 0x17a41c7840f07b2 0x1d6602185da8e87 0x196e32d89390e85 0xd6c3b084931211)) (q (w 0xd241e783f704fa 0x2e4234846d0cb6 0x103401580230052 0x104c1218aad0736) (w 0xfba121c0f70cee 0x4c14a439b8a92 0x17c0098970881b 0xc402286cd141a))) (q (q (w 0xc12209c1bd10c6 0xc9c3d7465b864e 0x1d0e12186188cef 0x95a202c4050be9) (w 0x102c2ed47ab82c2 0x1eb605e88b28817 0x201a17cc2f9079d 0x207a3d7c27f05aa)) (q (w 0xd0c3434807858e 0x212601483d0903f 0x1c422f2c5e50c89 0x201c20546458572) (w 0x235e38883fe9167 0xc5c46b881f05f1 0xbe61ff840b1166 0x1a2218bc2c70f59)))) (q (q (q (w 0xa0217cc40505f2 0x10544b188b38512 0x102c1ff83e107c6 0x105c17c440b85f2) (w 0x1014344840b07fe 0x1e0c38b87a485f3 0x227c30d43ff8a92 0x102e0b0886c880b)) (q (w 0x191a344c29f0701 0x5ec23448d78596 0x29c0f6807491c7 0x13242d6494d8142) (w 0x25c617c850092c7 0x183c2ed84030be9 0xb3616982cc8807 0x182e4ec847f0c15))) (q (q (w 0x26962d086eb0b7d 0x29f24d4c96b0805 0x3a42a649b785f2 0xec2b24a2f81e6) (w 0x29de264854494d3 0x15122a3c2f90a8d 0x1d4c2fe4a7d89a6 0x233c2ac47538b52)) (q (w 0x2a5607b85ce9513 0x186254bc0f70bf1 0x161a54ec5b50dda 0x3bc2b34aa581d2) (w 0x2ab617c840e8acf 0xfd24b1c9630c19 0x1e3c21382dd0a92 0x2b0603d8628957f))))) (q (q (q (q (w 0x2b0e13d827d07dd 0x1822467c2f9119d 0x17aa53ec5db14fa 0xb741cd4ac581ee) (w 0x14c21cdc78f084e 0xf6454442e985d2 0x1ee63dc83828f1f 0x8d420882e9146d)) (q (w 0xf6407b82f90bea 0xba62ed85070bfe 0x182e4ec860b0ba5 0xbe43e187e70f4d) (w 0x174426985a28fcf 0x24f6115893c93b3 0x2a2630184d30b5d 0x1042563c4d30aa1))) (q (q (w 0x2afc4d44ac985f2 0x1f9c30749a987b2 0x3bc31447e78a8a 0x2b2e03b808b0afa) (w 0x14143f3ca3b0fcd 0x68c14683851596 0xf644d483eb07da 0x17d42ed82351422)) (q (w 0xbe430e49a985d2 0xe6c30782b50c3b 0x28441ec89a90bfe 0x184c2fa85db046a) (w 0x14e430c49a985d2 0x176c23f82351422 0x141417c86090c26 0x1da2174c9a905d2)))) (q (q (q (w 0xba45618761067a 0x17d411a8a1107b2 0x159a174c2f91352 0x1054174456781d2) (w 0x26a634789c28ed3 0xbe42e7875f0ad9 0x270e07b840e8ebf 0x2b2e2e6830d0be1)) (q (w 0x18224bdc14d12f5 0x297e307861914be 0x17fc1c483d91385 0xba617c876905d2) (w 0xf123b4c4d30b69 0x3cc2aa43c585f2 0x2b364df859e8aab 0x2b3e07b80e90b11))) (q (q (w 0x2b462e784850bf1 0x36a3f9c7f31129 0x13e44b840db85f2 0x109c146889895a7) (w 0x1d340eb876695ab 0x2b664f6861895af 0x176c2c983b30c1d 0x28444b843b387b2)) (q (w 0x1e361aa878c95b7 0x16e41748a3f15b5 0xfc41d98abf0a0e 0xb74169878495bb) (w 0x22ec37c818895bf 0xb4c3c28adc95c3 0x2afc3c683f505ba 0xece1d988eb07e2))))))))) (q (q (q (q (q (q (q (q (w 0x17d21fac0e90b25 0xbe451243b38766 0x183c53e85b48f0b 0x19e602186788f1b) (w 0x28962ae811b0aa1 0xece1f885050765 0x1594080867b0af9 0x27142cf8043119e)) (q (w 0x17242ff880f0b6a 0x31406085070bb6 0xecc17483d901c6 0xfc617c874e8183) (w 0x171a33dc1bd072d 0x19ec2d08a770a06 0x141c2de83f10aa6 0x16dc2e082b5090a))) (q (q (w 0x22c389474f85d2 0x75c09382130fda 0xf644e885fe8e27 0x2452467c2f90a0e) (w 0x98c13081150246 0x233c4e8c1bd138a 0x19b253bc3b30e9e 0x141c3a78a7713a2)) (q (w 0x1e3c2f5474f8766 0x3dc4e882f90b9a 0x141c3a785bb0bd6 0x3723a7c3b305d2) (w 0xba42e440dd85f2 0xbe44c587528f1f 0xbe44d4859e93a3 0x1e2417c87b89353)))) (q (q (q (w 0x258c15a88bd00ee 0x27444c589a912e2 0x179c3a785070b3e 0x1623c4c2f907b2) (w 0x944a081bf028a 0x3241318257022a 0x75c3a080c304c2 0x233c06083b30f12)) (q (w 0x1e262fa85030f1e 0x1d4a3dcc0f70b79 0xbe42cf898b0a0e 0x1d3c3c485e701ee) (w 0x19b40a286cc8e9f 0x95c08a8941027e 0x1d04061826104c6 0x3043dc874f03ae))) (q (q (w 0xba41d985070f12 0x28fc2a240c18a06 0x28722a2c5b70b82 0x1d3e06085db0cce) (w 0x15143a780b71545 0x1d3e06082e90766 0x2b5c30085e70f09 0xba43a785450852)) (q (w 0x151606084290a92 0x13921e1c2f90785 0x140c2a244e59242 0x17b429c85f28a8b) (w 0x18042a2850305f2 0x1f52060c5e70182 0x15161f583ed1286 0x176c2a389630a01))))) (q (q (q (q (w 0xbe419e860b07b2 0x151e3f385da8a03 0xfb41f583d90e26 0x5143668ae08e27) (w 0x4540a68941131a 0x98c062859f04ae 0x14043a080b704c2 0x1c4c30585450956)) (q (w 0xfb41ec8546828b 0x1e6c3a0450187d6 0x14240a285010e9a 0xecc2f380c10b92) (w 0x6e43ad414585d2 0x147417c83f10ac2 0x140415a89ca8a03 0x8bc00880a88a03))) (q (q (w 0x17fc07b85008a8b 0x271421e8263022a 0x20441c1838100ee 0x1eaa280c50507b2) (w 0x12ac4e285478186 0x182c28085da8e27 0x1fe2280c5c90e26 0x23407b81b911be)) (q (w 0x91c08a85ff10ea 0x12c43af89c504c6 0x14041c483ad09c2 0x14142e487131022) (w 0x138c3f6450187b2 0x1c4c2808993024e 0x48c4ef45018b92 0x98c47e81148e27)))) (q (q (q (w 0x17242808873138a 0xecc0a280c105d2 0x13b411788ee8a03 0x204408a86a1094e) (w 0x10dc3a087e302b6 0xba41d985c90702 0x103c2ff46a1828a 0xe2405b8a5501c6)) (q (w 0x204428283d905f2 0x1a843ff82df075a 0xba41d981450b92 0x94c17c877a881f) (w 0x179c207833d0956 0x2b82207c2e90b92 0xb5c0a68025131e 0xd5425583ef04ae))) (q (q (w 0xba42e4860b11de 0x22ec4ff46a18b3e 0x2a425380110df2 0x167c350822f09da) (w 0xba42e484530c16 0x257c092820c8d43 0xba42e486a103ae 0x17fc17c89c28d43)) (q (w 0x32406186a10712 0x98408a80c5018e 0x14142e4840f04c6 0xf6417480c10766) (w 0x1872207c501028a 0xad428e8aa1075a 0x16dc2e085c30b7a 0x12a450c84ec8c3b)))))) (q (q (q (q (q (w 0x255a254c45311de 0x4dc09d87350df2 0x4542298441022e 0x2dc12a802502b6) (w 0x141430e85db10e6 0x1592350c59f07b2 0x534012803d131e 0x12a42a2804c807b)) (q (w 0x45401e8257005e 0x12a6131859f10e6 0x21cc25487730229 0x30c06380c504c6) (w 0xb7c16b85db0d42 0x12a61ec85050c3a 0xbe42d486790ae5 0x167c4e1857301de))) (q (q (w 0xbe42ed83ad0712 0x75c27287388a8b 0xfbc30e84a90a8a 0x1414280840f0a92) (w 0xecc17483d9028a 0x51606082cd0bce 0x17ac166c0f70a39 0x5142fa440f8a0a)) (q (w 0x12a605580dc828b 0x17d40a28a5f0bb5 0x14141ec861c89cb 0x151628284e48a03) (w 0x1d0230ec1450f19 0x176a2a3c1d70a8e 0x2dc0628257007a 0x12d43b28741021e)))) (q (q (q (w 0x10a42a3859f03ae 0x30427285010c3a 0xb5c17483b30bce 0x15242a283ef05be) (w 0x103a01ec1450852 0xf42f885cd07b2 0x90a01ec0c109ca 0x96446540c185f2)) (q (w 0x2a20a2c273033e 0x151c25588ef002a 0x22bc12b811512ba 0x30c13080c704c6) (w 0x1c441408419138a 0xecc1f583ed0a0e 0x1a8a00ac03d02c6 0x1d82061c2dd05a6))) (q (q (w 0xfbc063c35506b6 0x54561839b0186 0xffa00ac78f007a 0x10ca061c42715aa) (w 0x24c408d82438432 0x184c30485b50c32 0x30c33385b90b3e 0x5601e80150a0e)) (q (w 0xecc00a8937154d 0xfba00ac78f007a 0x2b0c3c780c715be 0xf400a80c38736) (w 0xb7e0798744802b 0x16ba00ac5050029 0x170a174c6030236 0x54061435b8a3a))))) (q (q (q (q (w 0x10c06e4015807a 0x30e17c8750807b 0x9da1cdc6550ba9 0x3dc2fe4145828a) (w 0xffe52587e08767 0x543b080c7069d 0x13242678614881f 0x16c426185b28867)) (q (w 0x121430644338866 0x121430744e58bb2 0x1fa22a2c5db0a03 0x10422a3c1a31286) (w 0xbe41e382f905ce 0x37e17c80de85cf 0x3821b8c2f906e1 0xbe41e340e185f2))) (q (q (w 0xdd617c8374878f 0xdca1bbc2f906ed 0xbe41e4437385f2 0xbce17c82f28793) (w 0xbc217ac2f905e9 0xbe41f942f185f2 0x104617c874687e7 0x1f2a2d8c2f90f3d)) (q (w 0xbe4006461585f2 0x14d617c8534801b 0x25b22a0c2f90a81 0xbe41b4461d85f2) (w 0xb3e17c82ce86d3 0x24a1fec2f907f9 0xbe41df409385f2 0x14e617c8538877f)))) (q (q (q (w 0x298a31fc2f90c7d 0xbe4248467985f2 0x136617c84d88923 0x103a17cc2f90e85) (w 0x6642cf46a18e32 0x1d0e05680dc8e6b 0xdda3a2c33d06e1 0x1dc06f4747850a)) (q (w 0x172c33e85a28e9f 0x1d4e15982f28ea3 0x6523adc28506e9 0x18a44bc475f90e2) (w 0xe406f476581b6 0x1e2615c86848ef7 0xbd23c6c07b01bd 0x7ec32a478f8506))) (q (q (w 0xc406641fb8352 0x6d40dc81148f37 0x1f2e14186908f3f 0x14ca2a3c3e50a8d) (w 0x36a1cac3950732 0xe5c2cf43998156 0xdc06f47d5833e 0x9d442f87d48fc7)) (q (w 0x1f9e3f186b08fab 0xbd2313c0f30c4d 0x5943f347e98086 0x204603c85128fcf) (w 0x2702438c0bb129d 0x1dc3f148bd827e 0x2486184863a919f 0x194005813302d5))))))) (q (q (q (q (q (q (w 0x37c06e818b0312 0x4ce13b827503c2 0x49422782270fb5 0x78626c863a82d7) (w 0x1a26cc4fb09fe 0x12044b8400793fa 0x24c602180e08fb7 0x25c249bc0471429)) (q (w 0x21c070495788fe 0x5ec0bc80d492c7 0x252c4ed40d588f2 0x44422d496d9482) (w 0x263602182f692f3 0x1cc24c9c3cb0f49 0x24824d4c2a70542 0x58c43649c38712))) (q (q (w 0x274619f83c29397 0x11a2222c1270889 0x13c44b849df93c2 0x278601e859e89e3) (w 0x17e24fec2b50791 0x19f24bec55b12fa 0x12c017467d8396 0x286616387030c56)) (q (w 0xbca3d6c02d0f59 0x1eb40b44a1d8076 0x292e01c80dc8f5b 0x25c24c4c9891349) (w 0x10042dd49a592d2 0x26942cf44018b8a 0x269633c859e8b8b 0x1d964db87650b75)))) (q (q (q (w 0x25c252fc4830bf1 0x3bc3cc4a6389e6 0x5160b181448f33 0x29de30584270b71) (w 0xbda4f4c15913d1 0x25c217bc0e106de 0xfb4503436f8cca 0x281e1ec8aac87db)) (q (w 0xfc615a848507e1 0x7020fec1fd04ed 0x2b220e0c1110226 0x6a43cc4a7d862a) (w 0x37401b86528f33 0x20ee41d83049543 0x25bc002814f0da9 0x14ca0a7c0db01ba))) (q (q (w 0xc1a1c5c38b071a 0xa8441146d5805a 0x71a150c303060a 0x25be48a819d008a) (w 0x10740d18013126d 0x45403683ed075e 0xb1c4754aa3864a 0x99e12b8266954f)) (q (w 0x99c10588970121 0x274455242678146 0x225c25885e90c2e 0x179c133822303c6) (w 0x45401682c9033a 0x1c5c140836106c6 0xb4c1508aa70e32 0x12448582b307b2))))) (q (q (q (q (w 0xeba150caa3064a 0xa8420e89d1857a 0x1072150c3251216 0x8642e34aa3875e) (w 0xc9438182a0957f 0x2b5619287028543 0x10024e8c9d11215 0x12c42da8087136e)) (q (w 0x88c0f188970bd2 0xd841b182670da2 0x4c0d187170502 0x18ac010819d00b6) (w 0xf6456a82a10566 0x242c192841d05a6 0x1240da89d1022a 0x2a9c38c42678372))) (q (q (w 0xae41d7841d07ca 0x99e4858267064a 0xa862c385310b01 0x10062dd8aa50cad) (w 0xa841e3c0af078d 0x10062f382150802 0x1d9415083c71549 0x251c20080a300ee)) (q (w 0xf641b1898f02e6 0x141c20e81a30502 0x16c1d785e70026 0xb401082bd0592) (w 0xacc1338325004e 0xc942944267858e 0x2d42e1426784ce 0x16c42f442a18be2)))) (q (q (q (w 0xf1e0bc8476875f 0x25c2200c0370dd5 0x6ec43a4477899e 0x161e153833a8a53) (w 0x2ab232bc4cb0c2d 0x4a42214717871e 0x225e24389708253 0x26de164816508d5)) (q (w 0x6224e8c08706ed 0x8e413a4aa789fa 0x9ca11cc043154e 0x6a411c4ad58476) (w 0x12de16284b695af 0x58c0cc81370ca5 0x1bbe10b86ee95bb 0x27c05182ad0e0d))) (q (q (w 0xcac371804c855b 0x13f425489fe8e0f 0xe3c31d49ff8352 0x88c0e8820e95bf) (w 0x67c0d489c695c7 0xf5428683d695cb 0x2b9e2f089708a1b 0x2ba6022866d119d)) (q (w 0x7442338abb0329 0x2ba62828ae888cf 0x37a575c59712e1 0xce42e54aed9176) (w 0x17342eb85d30ba2 0x15ca19cc5e113b6 0x173a2e5c0f701de 0xe442a545d79302)))))) (q (q (q (q (q (w 0x2bc6266861695df 0x246a579c7db0bf5 0x1adc1b9491b85a2 0x178419c85e90eb6) (w 0x178657885e88673 0x1e2a35bc357069d 0x125e05e849706f6 0x1d6e28e8a6f12e1)) (q (w 0x176a537c9810ba9 0x217c2ea4af59302 0x2be603b8af495ef 0x2b3c33680b70f35) (w 0x2ba40ce4afb81c6 0x13b2574c20b02c2 0x81c0378097097e 0xd941d084ec95fb))) (q (q (w 0x74457e808f00e6 0x1eec5734afd840e 0xa4c031833304fe 0x115422981490286) (w 0x2bec57e84e7129e 0x27c40eb83d512da 0x8c01385030b3e 0x38c574804d0036)) (q (w 0x13628288cf159e 0x206c054840f011d 0x253c22a84530292 0x25b612a86ab09ce) (w 0x265601189950671 0x22bc4ca808b0b95 0xe2453d84430856 0x134404896d09da)))) (q (q (q (w 0x95446780e3159e 0x75c0e480270046 0x140c105820700ee 0x208c017404d8a0a) (w 0x3265678afb0192 0x27c4537875b0bad 0x9540648af48eb7 0x23b4567875a8193)) (q (w 0x32405e80b713b6 0x22c1d483a100e6 0xce2064c50500ee 0xea621580bd0dca) (w 0xce41e988230f15 0xedc1a683a9115e 0x10ac064808f0762 0x1dc1c48a7b0886))) (q (q (w 0xd9457d40c98b3e 0x14144f184bf15f2 0x1621a6cae90b3e 0x253c01881490286) (w 0x38c567866d016e 0xd9457a859e86cb 0x24d42fd43a98a0a 0x1dc1d444bf91be)) (q (w 0x13b21d4c04d15d2 0x72402683a90192 0x82c10381d103ae 0x1361a68ae90a06) (w 0x3262cf866d15d9 0x2bd40718985159d 0x22c1d080730192 0x11041c484970672))))) (q (q (q (q (w 0x10b42cf807709da 0x38c02c866c8193 0x4044708ac88673 0x9fc3dd808f0bae) (w 0x174184880d0666 0x7c01280770d9a 0xce45768293005a 0x115422981490286)) (q (w 0xb406484e7022a 0x9340ad8167003e 0xd340268025048e 0x7242828ae90b3e) (w 0x81c03b81d103ae 0x25c2026c5030416 0x195c30440c994b2 0x4542cc84530192))) (q (q (w 0x7440eb815b02ce 0x17a2064cae90a06 0x195c5788609113a 0x2dc476424d92e2) (w 0x29641264333817a 0x952126c42d0b32 0xc1c08a802302f2 0x1f74215843708a6)) (q (w 0x32412682c908d2 0x140c10581d103ae 0x952064cae9009a 0xce60b380770732) (w 0xb740e180990199 0x45423c804715fa 0x924362802f04d6 0x110c147808f0672)))) (q (q (q (w 0x11a43ee817b0856 0x7440eb81670592 0x134281820b040e 0x2ba412680c915d2) (w 0x75c1058503009a 0x202431184ec8133 0xd944c78afd15f6 0x81c0eb824704c6)) (q (w 0x11c0718ae90a06 0x2b3c3368031009a 0xfba064c5050132 0xb5c04583630f5a) (w 0x2954065815b0c56 0x32412a87e501a2 0x2b3c33680b70062 0x1414574809901c6))) (q (q (w 0x13602681d103ae 0x227438082c90859 0x32637288ae8133 0x25c20adc4c312e1) (w 0x13e42f5417b8b72 0x74611381148387 0x91e09c86d10229 0x1ac2124c12711a1)) (q (w 0x1ac430f424d82ca 0xb4418243398052 0x1dc208434d860e 0xd96024830486c7) (w 0x8421d4c43b0efd 0x1c0c12b443b809a 0x217c2cf44558c56 0x10a4380808e892f)))))))) (q (q (q (q (q (q (q (w 0xb40e887ed096a 0x1fb40b78167004a 0x28ba0e8c741137a 0x9cc2ebcacf064a) (w 0x8540e88257016e 0x11543a082590fda 0x175c06d41d183ae 0x75c22a80b70156)) (q (w 0xdfc39c445580ee 0x175e18386510852 0x49421e81f30229 0x9401683070bae) (w 0x1154391875502de 0x91a0e8c74103a2 0x1c72123c72302de 0x12d421e8115023e))) (q (q (w 0x91c0158023060e 0x84c107813903d6 0x47e0eb874103a2 0x91c40741d18bb6) (w 0x84e0eb820f0426 0x832123c24b1191 0xd24047443b8876 0x12d652c85e708ab)) (q (w 0x26022ebc0bd0bcd 0x179c44285db01d2 0x1dc08a82610b26 0x29643a0816f0496) (w 0x5842cf802d004a 0x296410787ed024a 0x1fd41db88048caf 0x1d9c25a83d5018a)))) (q (q (q (w 0x4ac0b785e704d6 0x12bc32081f30e72 0x58401686570852 0x83c3a0824b0fda) (w 0x175c391412b94b2 0x4ae52c812b0497 0x1e2a125c24b14b1 0x89c2f3802d096a)) (q (w 0x1d040f5816f022a 0x4ae0958a590496 0x296409585d70425 0x6a451a412b9462) (w 0x154c27b855e8497 0x160427b858c876f 0xf94016894a896b 0x2ec12b80f70bfe))) (q (q (w 0x179c51880e90b26 0x195e07b85fe8baf 0x1fa2362c15d118d 0x6fc0b546cd891a) (w 0x41608283ec82d7 0x1eba1f6c48d1319 0x41c13346d185ba 0x1c76077878c84cf)) (q (w 0x13c2063c27d018d 0x8c19c44f1899a 0x104e08084128673 0xefa060c4d70181) (w 0x2e420940f181e2 0x90e2698242877f 0x28c2209c52d0bd1 0x1bda39cc5e7017a))))) (q (q (q (q (w 0x28c42eb86190432 0x1bde09585b50e72 0x27fc02188850bb5 0xb42cf85030c26) (w 0x179c2eb8161004a 0x28c439c82570dee 0x1bde4e985da8baf 0x26c239cc0bd0f55)) (q (w 0x20f41814755833e 0x75c32c475b8c4a 0x2ac4cd412b8256 0xea23b3c3c90786) (w 0x14fc25843a98546 0x15c403d85a68f57 0x1ebe53084028f5b 0x33a05fca9f017d))) (q (q (w 0x8842e3417782ee 0x2d42db47e98ad6 0x2d44fe47ed8b9a 0x20260ac88cc900b) (w 0x1db2407cac70ab9 0x1ec06d476d826e 0x177e2ef85f49047 0x81410181df00d5)) (q (w 0x77e3b4860880d7 0x1da607180d1159d 0x184241ecabf0b41 0x17ea467c5af0432) (w 0x24d450e48df8caa 0xad42e785fb0ab6 0x23862f585cf0bf2 0x175217ac30d05e9)))) (q (q (q (w 0x1ae42e449358086 0x182408d85b48d73 0x2fe05f80ce92db 0x28aa067c1bb1575) (w 0xf5a0ddca1b13da 0x11aa45ac3d5116a 0x1f920b8c46302e2 0x26161648167142e)) (q (w 0x18224c6c2c71555 0x185a4c7c61308fa 0x16aa122c2450396 0x24a41b845ab810e) (w 0x1d744c984ac932b 0x111c28184fb09fa 0xaa439889290c12 0xaac2f482a31462))) (q (q (w 0x137c2288a111482 0x109c21886088547 0x28c427d84fd083e 0x3f607e857c8557) (w 0x184a218c2cb0fad 0x14142ff83d9059a 0x1bd2166c5db0a06 0x1ea427684a50172)) (q (w 0x14141fb82cd1352 0x290413d827d0546 0xa8e5188a110a06 0x115c08784791305) (w 0xa04286836109da 0xb143d287f5084e 0xb7416b878688af 0x1bfa22bc2c508ae)))))) (q (q (q (q (q (w 0x115c31187630e06 0x290416287a5084e 0xa8c5188a110a06 0x1fd4510859288af) (w 0x184c1518a1107b2 0x115c2ed85ff0a06 0x3ec35c827288af 0x8542ff87f50b26)) (q (w 0x3ee508871908ae 0xa0c494861b0bd1 0x1242b244579422 0x195413b859f0362) (w 0x18942828657042a 0x3ec15182cd058a 0x140c3098a311422 0xa8e18685c281f7))) (q (q (w 0x8c42b89091329 0x17a452084fb0052 0xafc1e7833d07aa 0xb3650880fb1462) (w 0xb6401484691461 0xe2407d83d5059a 0x28c440182bf075a 0x111c15542cd9422)) (q (w 0xe243f085da8557 0x17fc07e85030c26 0xeea07ec2cd0a0a 0x141407e89a90c86) (w 0xd9c1668a311422 0x191c15f87fe81fb 0x3ec52080fd0bd2 0x28c207eca311422)))) (q (q (q (w 0xf3a166ca110596 0xe4416684fb0e8a 0x28c446b85e90bfe 0x15f452080fb1422) (w 0x109c37243918a0a 0xeec30f84568777 0xe44166845787aa 0x284451880fd11ae)) (q (w 0x115a1c8ca4101f6 0x284451880fd11ae 0x115e1668a4101f6 0xf5451888d70c3d) (w 0x290416680fb1422 0xf545188a410776 0x137e07d82cd1422 0xf5451883bb1481))) (q (q (w 0xeee07d82cd1422 0x13b2321c75912c5 0x129422b80fd0556 0x284407d82cd079e) (w 0x8b423582ab9482 0xf5401483911462 0x8b61668a1101f6 0xf54014846b1461)) (q (w 0x115e50882cd01f6 0x190c2cf839d032d 0xaac11585b5025a 0x17a4116811508ae) (w 0xe445208a3111ae 0xa41dd84df0156 0x284407d83d50046 0x8340524197859a))))) (q (q (q (q (w 0x12ac276813d0292 0x1d4235822f094a 0x1f4401481970222 0x235c1ea83cf068e) (w 0x3ec5088a3101fa 0x2961c882cd1482 0xdc409a88e70b55 0x5944b740fb86e6)) (q (w 0x1b8c327831e81fb 0x11ec2e041978512 0x7b4050420d8b86 0x2d42c041ed814e) (w 0x2be4b585bb015e 0x1562116c25f0b05 0x28142d342ab81e6 0x15840798132859b))) (q (q (w 0x3a42c743718df2 0xad417b83c88723 0x1d4217bc04309ea 0x1bfc00a43bb943e) (w 0x11ae01c874288af 0x12961a283a30705 0x940edc49f03b5 0x476245811c89bf)) (q (w 0x21a227ac0f30ac1 0x163e14785818592 0x139e21f84e71071 0xd761ae88f90501) (w 0x1caa0f8c1f101a1 0x88c21045ab8062 0x69c01c81328c87 0x1cae1a980a08c9f)))) (q (q (q (w 0x17d2398c4e90875 0x128e2518745867e 0x15823a8c17f15d5 0x4ac4ed475d8072) (w 0x1d8e07b85fa8257 0x8fc52547878fb6 0x1cae1ac872a847f 0x1c5c2b1823f0b8d)) (q (w 0x70c2de423f954e 0x1c1c4c288808387 0x5e416e86850096 0x10ac12a892304ae) (w 0x1f7405e834308d2 0xc5c3c587d902ce 0x47c52c89db058a 0x2902383ca11023f))) (q (q (w 0x215c49c47a9823e 0x37401c83b68faf 0x12d407488070642 0xa4011859f0fae) (w 0xce41a380ab0172 0x47c32383cf07aa 0x47c51843b7858e 0x1f5e35c8274896b)) (q (w 0x3cc11f85ff07ca 0x25fc2f48565034e 0x11c02580230b3e 0x8fe1ec80a5006e) (w 0xc0c49c83cd0e11 0x12dc213823f1246 0xb1c08f83b7096a 0x213211fc7070f52))))))) (q (q (q (q (q (q (w 0xff42b247a98592 0x109c07f8aa90b3e 0x1e742ff47d9896e 0x2ac38186831007) (w 0x22c37f84310ace 0x8fc03b83b70fb2 0x47c5208707058a 0x12c205411f896a)) (q (w 0xb5c16e849c847f 0xcc315802e858b 0xce0238703057a 0x99c02f80210605) (w 0x2b3c0718325008e 0x2b3a16eca2f0ace 0x44438743b78a0a 0x12d604588948817))) (q (q (w 0x24ba383c46f08d1 0x116a220c441028e 0x20ea157c2af0292 0xa3c40a889d0936) (w 0x1f662818a388e1f 0xc1241dc34d0501 0xd143b0484d933a 0x1d82473c27d0742)) (q (w 0x3dc2fb46898d12 0x23e626986088ec3 0x79e0ec883503cd 0xd1441ac28f1075) (w 0x1eac276483b8f2a 0x24a60e989ae8f57 0xf2228bc0010a2d 0x1a605980db00d2)))) (q (q (q (w 0x1d4e254875307ad 0x1a524b1c03701b9 0x20441ca496b83c6 0x204609380c0872b) (w 0x110a176c2ed0c75 0x25720a1c143026e 0x6544ad825102e6 0x74c0674443824e)) (q (w 0x2a424b7c95b072e 0x9f40cb49838352 0xd841aa84b0832f 0x150623d8540930b) (w 0x14ba469c8d30c2d 0x185a297c3db07ba 0xec2ec488d911a 0xcfc2f449938ac6))) (q (q (w 0x266e03d857c932b 0x185a4d4c3230605 0x26541e244b38966 0x218456e8518932b) (w 0x51c054416382c6 0x176a0a3c2af08b6 0xac50542af807a 0x157228cc02111e2)) (q (w 0x3bc2a549b181e6 0x26740cd454b81e6 0x159453082de93a7 0x12f44c342df8bb6) (w 0x1fd453344bd8f86 0x207c1e74987858e 0x20ca403c2c7100e 0x201e40387190d06))))) (q (q (q (q (w 0x185a353c6a70c2d 0x127c0ee43498692 0x74e0e9861683bb 0x185a0eac1d50c2d) (w 0x12bc30b44bb8976 0x12b62568616895f 0x185a258c4b10c2d 0x127c2164427884e)) (q (w 0x129e2538616885b 0xd3a255c4ab0c2d 0xd1430b434f893e 0xd1e1a38616868b) (w 0x185a1a8c49f06a1 0x12e430b41d783ae 0x1bfe37f86168973 0x185a215c49f0855))) (q (q (w 0x1e0c30b472d8e5a 0x1e063c086168f07 0x1eea3e1c7c30c2d 0x1f0430b47bb893e) (w 0x18d631a86168f83 0x185a2a4c5490c2d 0x20b430b46418c82 0x1f163e28616903f)) (q (w 0x1faa30dc61b0c2d 0x204c30b47eb893e 0x20b642286169027 0x185a143c49f050d) (w 0x127c45148339122 0x223e4478616908b 0x185a3fbc49f0fed 0x21cc30b47a78f4e)))) (q (q (q (w 0x224624f889290e7 0x185a338c6710c2d 0x230430b44c18982 0x228e4a486169127) (w 0x185a3a6c74d0c2d 0x221c30b48c19282 0x25064b08616910f 0x185a0f9c1f30c2d)) (q (w 0x244c30b47298e52 0x25264bf86169227 0x185a3bac7750c2d 0x215c30b4961935e) (w 0x2406480861690af 0x185a29ec49f0a79 0x127c302497f949a 0x9a624f82688c0b))) (q (q (w 0x29024d7c49f1425 0x296c30b49e3893e 0x21de24f887693fb 0x1b424e0c49f1381) (w 0x127c3b546d1893e 0x23a647486168ed7 0xc5a2f2c49f0bc9 0x127c2194317893e)) (q (w 0x5600a86168867 0x185a323c6470c2d 0x101430b47418e82 0x90e1218616880b) (w 0x22f2391c7230c2d 0x235430b48bd893e 0x7460e8861691ab 0x20da109c2130c2d)))))) (q (q (q (q (q (w 0x127c4ed4837893e 0x115622a861693b7 0x1ada04cc49f0131 0x20ac30b46b7893e) (w 0x22d624f88b49057 0x185a2f0c49f0bc1 0x115c30b48d791ae 0x91624f824488af)) (q (w 0x185a218c4310c2d 0xd7430b49299252 0x1eae3d5861686bb 0x185a41dc83b0c2d) (w 0x239c30b44a5894a 0x127e24f854691cf 0x185a2a3c96f0c2d 0x261430b496f9356))) (q (q (w 0x26ae53b8616930b 0x25c225ec4bd0c2d 0x12142e046178996 0x10cc4b849ff8b6e) (w 0x282e4ed8970940b 0x167a4e4c0291391 0x27542f74a13890e 0x16b423d85ae93ab)) (q (w 0x286e2668970942f 0x17a250ec3130c75 0x13345054a1b9436 0x28ae478841c9443) (w 0x8c251ac17304c9 0x14c551423183d6 0x14e00981a3006a 0x28e633284330029)))) (q (q (q (w 0x149a520c56f01bd 0xafc4a54a4d88ca 0x295621384649297 0x25da52cc7a10bd1) (w 0x55c4d34a5b8432 0x43c0aa88cc94cf 0x227e44f889882ab 0x32537c48108ed)) (q (w 0x2284511400d867e 0x245e48b811494ef 0x1392548c47f0b85 0x173a272cad1071e) (w 0x2bbc2ad49119222 0x2a8e03b89f6953f 0x1fc2553c4c912e1 0xe3c24847f187ca))) (q (q (w 0x11c3364aab8432 0x74418b83509577 0x19344934abf85ca 0xc845354197832e) (w 0x11c19083008c9b 0x1a1c2e580de8603 0xbfc01b808b00ee 0x38c0668a2e94d7)) (q (w 0x8c00d80df158f 0xd6401b851b00ee 0x29ae1838a6b06aa 0x122c33c861703a1) (w 0x47c172855d058e 0x74421d860495bb 0x2b761fe8adc95cf 0x26604c873d1075))))) (q (q (q (q (w 0x26410582570cf1 0x2b74163802d0056 0x22c53583050a96 0x1a1a39ec07706f6) (w 0x1d9c069810b06b2 0xf241e180af07b2 0x4521e1c11f067a 0x28fc37887678eea)) (q (w 0x25c41e185bf0996 0xf0e08f854b0c52 0xbe451fc5070bfd 0x1bc427681c715bb) (w 0xf0c0e8824f0d6e 0x73c48780210bea 0x82c1048429060a 0xac3588199033a))) (q (q (w 0xdec16382c9005a 0xacc045873d0b3e 0x666172807714d6 0xbe40e7ca5f0bed) (w 0x19741918503049f 0xb2401686b10332 0x29ac182873d0b3e 0x1f6a0ccca6b004e)) (q (w 0x3343b243c38996 0x170c1e185be8bef 0x15c36f817c8787 0x45423982570bee) (w 0x85403b87210452 0x2bca0bec5cb040e 0xd540be82f90c0a 0x2642cf834506b2)))) (q (q (q (w 0x6741928321064e 0x22c1bd811f060a 0xaf40cc80470412 0xac01082c9058e) (w 0x5f6535802d14d6 0x2b9c2f686290b7d 0x2642cb89710996 0x47c03b82e5033a)) (q (w 0x36a04cc34506f6 0x82c12b820794c2 0xc9c2e580770132 0x22c18283250642) (w 0xb1c0cc804702fa 0x266535802b005a 0x19a20bec8f301bd 0x2aec183419987ca))) (q (q (w 0x82616382dd0332 0x19b401887270199 0xbe61fa80e31576 0x11ce011801b158d) (w 0x17de010802b0199 0x10741928473060d 0x38c1fa85f705f2 0x21ac46d834b06b2)) (q (w 0x82c4b042098412 0xd44358819d0852 0x9c01682c90132 0x11ce08185f685f3) (w 0x1d942fb81010cf1 0x82403b82f90b3e 0xd2c1ac88db011e 0x19e217cc099157e)))))))))) (q (q (q (q (q (q (w 0x146e434859f0a36 0x146a2fbc7e3060d 0x82403b8abf05f2 0x1dc2fb42f98132) (w 0xbe416380990412 0xb1c3f188848133 0x24dc3364209879a 0x26341f2829f054a)) (q (w 0x82610480e305ba 0x2ac05c83f501b5 0x826163820907aa 0xbe62cf8a13151d) (w 0x82604c80770411 0x1d921e6c1010f35 0x36c05583cd03a2 0xb940e8451b85ca))) (q (q (w 0xc94083841c8cd3 0x72412087b88d6f 0x964055843712c2 0x2fc1e6822b09da) (w 0x146c07182dd0766 0xd5c1ac811f098e 0x9f414a86690bd2 0x236c35b83510696)) (q (w 0xcf4141837710d6 0x155c1bb43578bd2 0x146e2f4833d01e6 0x40c066801f0d61) (w 0x1d9405580370b3e 0x146c06d80df0cf2 0xd6446d8505157e 0x1ad44d2451b8696)))) (q (q (q (w 0x19e6336827d0d92 0x66c42d86430a8d 0x269402586b1024e 0x9d2321c66d0cf2) (w 0x19a432146798a9e 0x9f414a83570a36 0x1dc104834b06a2 0x2641bf808f0506)) (q (w 0x82654386188133 0x12ba1a8c0990121 0x2bc3ce4357908e 0xb242fb451b9502) (w 0xd441bf80770cda 0x17de1a8837f14da 0x21a42cc8a7712e1 0xd0c1bf8099124e))) (q (q (w 0xd441a4842d09de 0x269a321c2c70bee 0x2284387804b0daa 0x1b544364669885a) (w 0x19a6334812f0096 0x4be44888a1025d 0xf340978acf0a35 0x1b2402383070056)) (q (w 0x1dc04686ad0cd2 0xd642fb842d0132 0xdec1bf87bb06aa 0x672097c64306a2) (w 0x179c2e2804b0daa 0x2274511864306fe 0x17dc2168351025e 0x2894035412f8132))))) (q (q (q (q (w 0x167c2ca8039007e 0x203a28dc235047e 0x146c06f45958ef6 0x8fc2cf859501b6) (w 0x165625582568a37 0x20ec01682a9102a 0x22822fbc819060e 0x17dc02580250b2a)) (q (w 0x165401187268b2b 0xdec03b864d0a36 0xd441bf812f068a 0x190c03b82070132) (w 0x8455b8280840f 0xc840238301057a 0x23410380e30cda 0x4bc1a2837f0132))) (q (q (w 0x16644b8412f86a2 0xc1a103c4330646 0x4a228dc2c90c6e 0x146c3638aeb021e) (w 0x51c4ed8433040e 0x1a1c20d834506b2 0x141428386ad063a 0xd441bf837b100e)) (q (w 0x4a604c808d025e 0x10b4282826910d9 0xb43438323068a 0x16040258869060a) (w 0xd441bf812f0252 0xf2c46d41298132 0x51e2818852825f 0x81e1be83a30c95)))) (q (q (q (w 0xe0218ec1291085 0x7c47143238252 0xd3e1a7801486a3 0x167c216889f1311) (w 0xdf64f1897086f7 0x19c2104c20909b9 0x1b406543cb83c6 0x9b44e782528197)) (q (w 0x145c001425384b2 0x374028800b00ca 0xfcc049818b01be 0xdc0bf8a130356) (w 0x1e540948a708007 0x1c72028c7ff0017 0xd8446b4065806e 0x1f043e688a30502))) (q (q (w 0x15240e24093884e 0x1c220d5c3490f06 0x111c2cd426d9016 0x137621388a087e7) (w 0x26da28bc2c71109 0xe6437a451b884e 0x1a122a4c0770252 0x1d2a2c0c00b0c46)) (q (w 0x37a2cac00b106e 0x192a2cdc2770eaa 0x17de147800b073e 0x18de13e834b0f85) (w 0x190e21384db1131 0x1414416827d0f85 0x12b425981e9118e 0x234c31a813d084e)))))) (q (q (q (q (q (w 0x1414463882c83d3 0x9f41a28929022a 0x234c31a813d084e 0xd5a256c64303d2) (w 0x24141c284510416 0x7a4256834b0502 0x109c35388b906ba 0x7a6321863511a6)) (q (w 0x241422d827b0f4d 0x5c40e987750c82 0x109c0f4802d0f8a 0x190c4698635027a) (w 0xd2c28287c2827b 0x109c45c8281051a 0xb2444941e9827a 0xd5e23c810f08b6))) (q (q (w 0x215c35383450a0e 0x109c0f4827d1172 0x293444344ad8a0a 0xe0c497845b0416) (w 0x141c23c8357021e 0x22e41ae88570d4e 0x109c0f4864104fa 0x1f120f4c4ad0a0a)) (q (w 0x1e9a1abc1e9005a 0x117c13f84ad8a0e 0x149a31ac1e906ae 0x149e213811103a6) (w 0x235429388fb02e1 0x4444814527884e 0x149c1d4845b0882 0x44447f43a9884e)))) (q (q (q (w 0x59c1d484c11202 0x1f0c148837f09b6 0x109c140846d0a0a 0x7a41ab845f027a) (w 0x9ec256413d8c6a 0x7a60f4835708be 0x7a409e842710fd 0x71209ec63506ae)) (q (w 0x49c55041e987ee 0x276c4cf84ee86af 0xd5c4f143a98856 0x10721abc4ef0752) (w 0x2f40ed43a987ca 0x3a41ab89e083b7 0x278c05580b70b26 0x18621abc11f0bb6))) (q (q (w 0x59c1108257009a 0xd5c277808b0afa 0x5e44fa404d93c6 0x95410789db1102) (w 0x13bc10a804d02ce 0x24ca110c9e306ae 0x59c1108871024a 0x276c10a804d0422)) (q (w 0x1f92026c9e309de 0x1344f184ef0dbe 0x278c4ef84ee809b 0x1340b382cb04ae) (w 0xd5c4f184ef13b6 0xf941a18a2a809b 0x15942ff83a70fe2 0x3bc07980f70afa))))) (q (q (q (w 0x276c02680e307ea 0x276c4f181db13c6 0x4961a18280809b 0x13bc4f181670099) (w 0x76e55887e0809b 0x8861f7835512a5 0x20221aac12512a5 0x114c46a4357821e)) (q (w 0x23541f984ae87df 0x72408b85d7084e 0xfce26482010406 0x116e140835d0f8d) (w 0x117e0ec89790a4d 0x117c26081111459 0x9ec45c82d502ca 0x109c443834508b6))) (q (q (w 0x12b61a2838288bf 0x117a22dc35d08b6 0x109c23682d50fba 0x17457042d588b6) (w 0x149c53f814908bf 0x109c37484c1022a 0x2bda0a4c59f13e2 0x1da44e486b91372)) (q (w 0x12bc08b871f03ea 0x52408881d3125e 0x167c23682d513e2 0xb643bc801f08ae) (w 0x5940af81670f8a 0x53413f8029005a 0x4f4213845b1172 0x223)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26373931014),(1,354085007338062996816653451281),(3,2231317613398883376292275490750506),(5,127008090284239),(6,6612357719400096767539256075337800),(7,1080987069898670224),(10,995415378846400626),(25,114363102503057),(30,43433863675930),(38,14429413491),(40,1121523315238363340),(41,68007981018575742002372745),(50,9597018137),(52,549489187284582419),(53,292188305797278793230018854918),(68,118477903405421912725274630),(73,8892389116448727556210),(76,116012369764503),(82,16711630971),(87,119859250954267),(88,213858971246598),(95,66498963705999737239085204),(96,126456119107681),(97,43432856961041),(99,1035949424760234190),(100,1080993118353318058),(101,56826191963904516446953612),(103,132503232192687),(106,72544293924472767756083348),(109,2147696662),(110,2147696654),(111,2147663886),(112,1745010702),(114,85772108693537),(115,123155772473377),(118,4169428079254035374094),(120,531478088451285017),(124,32438747373585),(125,69520835506119555154632786),(126,8855495597511828373670),(127,1058472370632253615),(130,8301958157414907936913),(134,222104838832168),(136,74962071826273027440689266),(140,3800263492206267260946),(142,8375353290849712988198),(143,13893034107),(146,986406530055766216),(148,14161666199),(149,128657491681403),(151,121510397894859),(153,495422350444199950),(154,48384350765111),(158,1058472921126355058),(161,127006882013353),(162,1058448728513773600),(163,132503366205497),(165,927843781712404495),(167,264937304471315608136763785234),(169,3910943956098768789544),(170,8486344547104082747565),(173,67078330409070),(177,1058448728514576526),(181,8892371075658583056529),(184,1058470170803470504),(186,131957167612079),(187,66497783078335928956305556),(189,1080990368231538806),(190,936862535234355222),(201,792729753094307879),(203,1085485721925050566),(204,1013430326574760093),(208,213308745850927),(209,123709890822301),(213,1117016967100424306),(217,33851841631294956146851856),(221,614090803668783572938941390880),(224,131953543487662),(225,1008926175781675104),(226,14765744338),(231,1053968771675185248),(232,102816619053134),(233,100617462112370),(234,102816485367922),(235,102816619585650),(237,63474140097987828366565408),(238,102266662445171),(239,15436529783),(240,302093943761135739556973633568),(243,66497783087353573571510412),(244,8265127749902600339612),(246,7969808679346279465096),(248,66497598520821549844570252),(249,8338770595064497520754),(253,4390834039735166820384),(254,535958595448340503),(255,517946396499173414),(259,8006855315719552426126),(260,74961665921288879341371448),(262,1080992565912526906),(265,842273745968218226),(269,545000429789265945),(272,8265136760400725508246),(278,927827290380279867),(280,1116996623853338792),(284,4538254858941926596640),(287,1035941726299537583),(289,36574212396444478840692774),(290,4501523500381562552346),(291,851283145722814619),(292,8523413693231168676015),(293,8855491099951259574315),(294,1058472918307430542),(295,9150639029331613376623),(297,6899775885742837260321),(307,1013423727491358865),(308,74962256293718162583183475),(310,66801084579530784232439834),(316,36271058496239748084465688),(323,9187460451637516640371),(334,12416573609),(336,1080983769819512859),(337,8855274878243026100282),(341,119856431841313),(342,66800678634040638034854036),(343,113252852039706),(347,3911061066183835009030),(354,1085495068377850032),(358,981886985562406939),(359,4501442453181932240922),(366,13892812833),(367,119860593377424),(368,11745468561),(371,302090920856209824533436432410),(372,8855473083357954695207),(374,4095614081911188881423),(376,495439944778072134),(377,495439944778072078),(378,4169459609948985540622),(379,33249408052509476296974362),(380,1053937979980898319),(384,954876934013632657),(389,544988886527975456),(391,113259362132049),(392,74962256293718160435437736),(395,986405980031377523),(398,972895730905194647),(399,1085485721589465289),(400,116562259992721),(401,972895730905170071),(405,132505379938449),(407,83019235287072),(409,123157852938333),(411,481935193277063182),(412,963884131993116827),(418,118211795902578),(419,120410819158130),(420,120410953375858),(422,113813212414094),(423,8154442783510117376206),(424,131957167571085),(426,8154447287109207785622),(427,8671005642625155195053),(429,72542411802572917127462944),(430,1058472920589369458),(433,83017087582237),(434,936862535235526801),(436,3579082731498989117472),(439,1117010367546867822),(440,8855085735306959642638),(441,531473140380483606),(442,531473140380385302),(443,531472590289027094),(444,977399330801049742),(445,38884280119721813128387634034729418766),(446,102262501171310),(453,1837521980254511180),(456,131951865233441),(457,1117015867252736089),(458,3579069212449608753158),(459,127005875372207),(460,10402136086),(461,8855364939788535062560),(462,129206173704365),(468,8302021240248908120221),(471,117655932354615),(473,136354475212833),(474,1013429225385042039),(475,16711385121),(476,9150593986187843231944),(477,9150548944142107000882),(479,8892317028064202793105),(481,72544035516888265494315055),(482,549489738181656602),(483,130307833176253),(484,549489187821797402),(485,1117016964818444402),(486,8117274542246364086417),(495,481938492550144029),(502,43435675926575),(503,9187537021624724537458),(504,481938492550144017),(505,69820004526785198222139414),(506,1277985),(508,9150566947541339611158),(509,614085967227473207596107087904),(510,3154296849),(511,614074480144479855103802032160),(512,644071375254192175),(513,1053962173397303322),(514,69823546729544850863652978),(515,9150593984536695742522),(516,66526292623385),(517,131953543487632),(518,8486466153638326837385),(519,69521389070625237620080840),(520,32437740740630),(521,117651435421722),(528,98967926169768),(529,8194395573819109755978889587687464),(531,129208120270962),(533,15436898419),(534,15705333875),(536,1058466323385000050),(537,136351656632435),(541,1121499123901980838),(544,9150666051479267647654),(545,8523238035801391882410),(546,1040455772025577647),(549,136904835915888),(554,986404327072653426),(555,8154429267762761384050),(557,8671010164368603267186),(559,39881059124829529895708005434321657898),(562,1080993118353318063),(563,72844680538322124993282214),(565,265738218685833233),(568,8892375592454766067885),(569,8302025736698287300756),(571,67077927714871),(584,36876591438807675395571744),(587,95665095409696),(591,8523409193480435769459),(592,222654258888719),(593,65890958706039259677777970),(594,968391028141899890),(595,134705409581170),(596,10402136078),(597,124808731189362),(598,972895731307430002),(599,134155586650226),(600,134154512908402),(601,124258908258418),(602,8523364137141049614489),(603,129207784661199),(604,136905641074802),(605,136905640812658),(606,9150643533480057020530),(607,1080987069696835665),(608,1117016964482875506),(616,1080990368768385136),(620,36574396877392164984053792),(621,15772434607),(622,71032915266509249380204658),(623,842273196212346995),(626,74962034901253078580404311),(627,1080990919330308294),(629,131957033476281),(631,15704481907),(632,63229301317719),(634,131951059927073),(640,15704383567),(645,26105495558),(646,8265127745504016564378),(647,1058472919918108847),(648,27179237382),(649,27447672838),(650,1842005786659029032),(651,120410416038030),(652,557139516310153269815631093905),(653,1058472919918043250),(654,508960090381475872),(655,3187015),(656,8670956117324985655441),(657,113811198918822),(658,66524144877606),(660,1085494515534741673),(661,20602568710),(662,47832447057946),(663,1747449987975569480),(664,50583642390587),(665,224306009833544),(666,7718396007),(667,3763487111394866905094),(668,67078330368103),(670,136353804116083),(671,102266997989527),(672,64878770217019),(674,15705161839),(675,8892371076209278574706),(676,1058466322848079904),(677,10201727009),(679,131953073455153),(682,113259361976353),(683,1117010364996706320),(691,10470228001),(695,117659959230487),(703,1116992773615460380),(704,1040453024387555530),(706,1117010365802012700),(707,8855446081008154804368),(711,1058472920455176367),(714,8523377664983972364403),(715,131956831797359),(716,131957100232815),(717,788221198013300758),(718,9150639005139001606187),(722,126458199982199),(725,544757696257672149703024877713),(728,67077591982135),(732,131956832059503),(738,1053968768319832182),(741,15033630753),(747,15704932475),(750,1117012568717582426),(751,128657490829387),(752,14362271859),(754,8523413677836462268531),(755,15705260155),(763,1040455223410811022),(768,128658297176175),(770,136354877857907),(773,131957100494959),(778,123616723699623454811807762),(779,67077927714919),(781,986407080079966322),(782,981870484633419790),(783,126458200187035),(784,1035906536960811024),(785,14832836817),(786,113813011112078),(787,3758481425),(788,50031738748950),(789,13960339627),(790,1058459725644046478),(791,1058459725644292241),(792,62126165327889),(793,1008908577555570715),(795,74962071826273027373998194),(796,119311441690777),(797,53332220182560),(798,1035928531555958934),(799,67078129066087),(800,124259109585010),(802,8302021240799134081227),(803,990912328974811250),(804,1040449725315334286),(807,60476293906449),(808,1035945575932575886),(809,1058448728514674830),(810,62126165450784),(811,1835041),(812,128657491705979),(813,1085481322938507406),(814,131957100691567),(815,50031738748942),(816,53332421337102),(817,136351656632407),(818,136353804632183),(819,136354878374007),(821,481917598943272974),(822,15033565217),(823,1013423728900579470),(824,1117016964818419826),(825,118211527385238),(826,129758144102575),(827,132505849684113),(828,1080959577744703520),(829,1085494516071653521),(830,517961789863297079),(831,1044962122311065775),(832,86322065391674),(833,1013431426891784399),(834,1040449725382910154),(835,123709286916303),(836,8486475169637500330190),(837,16643973207),(838,16644751479),(839,1117005969500332110),(840,481935193277063238),(841,14362787959),(842,1040432131183337622),(843,9150593984536427307062),(844,1117015865104793657),(845,1117015867252465760),(846,1117010367815278650),(847,120960977592474),(848,69521536658088626178605256),(849,1062978718233223343),(850,1117015865104982112),(851,1062978720179241074),(852,968388282987126926),(853,14832607381),(854,13960339654),(855,1044962120432017583),(856,1040432130981970062),(857,1040443126635159694),(858,7896143326083057901743),(860,12483526717),(861,113812004274351),(862,66524480462880),(863,62871558931740610635374734),(864,72543814295617704243101838),(865,1053965465556877359),(866,1085496717980688557),(867,131957301846188),(868,1080987070167130256),(869,517946946456313882),(870,43985767284783),(871,136351858475181),(872,1067473522573025395),(873,4058765613814977445902),(874,113812742430862),(875,562077674612703345917498810438),(876,55616786528941771532173456),(877,1117021357562339383),(878,11878760480),(879,12684034080),(880,136349642858551),(881,132505379938511),(882,15772434587),(883,1058466322848465038),(884,15772434575),(885,463901001410535438),(886,66524144861216),(887,64874877435929),(889,96218677321870),(891,927789355685503008),(892,131951059410991),(893,972895730905194646),(894,1013428127551529110),(895,986406529451376754),(896,1040449725315760270),(897,13960339611),(898,1013431426891849943),(899,1085496716369961130),(901,968388282987135177),(902,118211594494102),(904,123709622509772),(905,1121523314097250473),(906,120410617782426),(907,544988887400505376),(908,123709890977992),(909,132506923163803),(910,3691192334),(911,136355885252797),(913,842273747041992818),(914,119311374598343),(916,986407080079573106),(917,7859263322892843270280),(918,1017933926604423282),(919,8265082711149895884847),(920,1121524412870746278),(921,819734300642893839),(922,96768432914478),(923,1080957378722119729),(924,120409074057391),(925,124807925784691),(927,62871485144761566481203340),(928,103366643867762),(929,32437740740622),(930,119854485659731),(931,4353895519991332724758),(932,15705358447),(933,1040449725517127830),(934,1099002566443196530),(935,10133700622),(936,1080990362594361391),(937,66196436751851850104569870),(939,1085494518957400233),(940,13824811023),(941,1067469673812541582),(942,1080943082922696719),(943,8597218666330316988586),(944,126458870415393),(945,131956428636193),(947,9187496462840000479346),(949,8486484176836486152307),(950,100617193595030),(951,129207784669403),(952,977343248056573984),(953,1121523315976364201),(954,1121520564311597170),(955,8560329705974331457736),(958,481935191867539503),(959,1080992019110232231),(960,1121511768218574962),(962,1117019163639890030),(963,8855446028775244292129),(964,8523382168583667310797),(965,120410617757883),(966,30238717452302),(967,896276804355612686),(968,15839617250),(969,8670983144970466771151),(971,896278454763905098),(972,62126098341913),(974,53328461643798),(975,98967926202513),(976,47832447057934),(977,4501523517975896342554),(978,1080993118353596618),(979,8855495628300301713522),(980,129758144356527),(981,616567892599378012461369319538),(982,981884784526180375),(983,1053962173398073436),(984,47832514355238),(985,85217990074400),(986,8670983144970063831185),(987,544757697290793403921059741836),(988,123157785034785),(989,8043753311868605218931),(990,1085494518957662409),(991,1121523315976626377),(993,9150643533480191475826),(996,972895730301067417),(997,896275155826376783),(999,120960977551517),(1000,129207382007965),(1001,118761685434439),(1002,1040432126820319264),(1003,102265050759200),(1004,16174211127),(1005,67078129066031),(1006,129207784521915),(1007,127008761258150),(1008,508960090113040416),(1009,9596829718),(1011,8671010146774470098966),(1012,1116994972370288697),(1013,990912328907784307),(1014,981897980947316763),(1015,534854176828936409132123234440),(1016,1013430326775996573),(1017,8523220017002955898912),(1018,121510733349021),(1019,837770147146154099),(1020,64987511112390551941013536),(1021,1121523315238314134),(1022,1085496717980852429),(1023,136903762043084),(1024,1121523315976560841),(1025,123147450007574),(1026,4501487489178541875259),(1027,123709756727503),(1029,83019637719066),(1030,986403230916870298),(1032,824254950284402785),(1033,9003029041347177382002),(1034,1044962122311327951),(1035,517963990832963654),(1037,986399382491603098),(1038,1058472920455176334),(1039,1121520566459342962),(1040,1117024656970113136),(1041,30238717460505),(1042,13893156945),(1043,8855495615104014434446),(1044,129206576603281),(1045,1121520566325100658),(1047,1058460275534569670),(1048,409875398806396960),(1049,8338914727845095194738),(1050,8523364152535823220878),(1051,119861331779699),(1052,9150666051479267909830),(1054,1116994974383554617),(1055,120410416423054),(1056,517963990832963606),(1058,8486340044054076768371),(1060,990912328639266987),(1061,1053955574717079606),(1062,7674777888643797704736),(1063,1117006520397512823),(1064,103366643802266),(1065,136351656902713),(1066,1058448728716075162),(1067,1058472919582457970),(1068,62126433763345),(1070,103916399558813),(1071,62126433886240),(1072,102816485294234),(1073,132502896590993),(1074,1058449279075868826),(1075,15436030071),(1076,113813011087535),(1079,1085463728604979342),(1081,1121520564580032626),(1082,1040428282691272873),(1083,14362304627),(1084,1040448076048335047),(1085,752161614132011022),(1086,986407629500309702),(1088,103915862720668),(1089,103915862761628),(1090,986402131404865678),(1091,1017928976990388338),(1092,1035927981598662798),(1093,1035946125889749142),(1094,1017933926738837618),(1095,1017933926738862194),(1096,842273197621723251),(1097,71032952232058840738758770),(1098,1040432681274695830),(1099,67078129016879),(1100,1040455772025569454),(1101,131957301944492),(1102,1040455773166624934),(1104,8523413693780991590574),(1106,1085496716839960746),(1107,508936997617008665),(1108,72543814313632103021019278),(1109,9150634525731381903510),(1110,616567892894588971334980010152),(1111,8855495625550381531290),(1112,508967234186854414),(1113,968390482010407111),(1114,986405979695562867),(1115,126458401571015),(1116,129207784546474),(1117,113259361722383),(1118,6863013051470286495859),(1119,508967234186821646),(1120,74962034734607802572284018),(1121,927843788289327131),(1122,1080966175620202523),(1124,96768768688283),(1125,846779546095444138),(1126,8486322025807343861928),(1127,1117024661197946937),(1128,1040455773099507878),(1130,1058473471284396146),(1131,1058466873409724530),(1132,101716571013289),(1133,121510666354899),(1134,842269349196808334),(1135,8855446014477432381472),(1136,594281949282553230758308069472),(1138,9150566928848098377817),(1139,9187514494833447780466),(1140,986406527706718322),(1141,121510666248348),(1142,123159933321309),(1143,972895731106365592),(1144,123709286916241),(1146,1085496717980590253),(1147,1085496716705767622),(1148,15436013623),(1150,1121523315976298665),(1155,1040455772025569327),(1156,1058466322915647630),(1157,1013423729169260689),(1158,134704335896755),(1160,8265105228602035347534),(1161,1049459124130234482),(1162,11812593830),(1163,1049437680969285774),(1164,109412682432649),(1165,129206643695786),(1166,65288783476248604570755208),(1167,53330273763357),(1168,114905475383328),(1169,1058466322848104590),(1170,129204428857489),(1171,1085484072322023622),(1172,8338910223695510675570),(1173,11812593819),(1174,515045623493308057539496787994),(1176,43433863626774),(1177,129208053096635),(1178,1080977167783157775),(1179,7674777867757506666632),(1180,1058472370632253582),(1181,8634098664021563957402),(1182,1121514516997619865),(1183,1008919572671488015),(1184,120410953048178),(1185,1013431426757615773),(1186,842273747646120104),(1187,111613048217770),(1188,986406526230118514),(1189,8670960626971792859293),(1190,65289816399338940839149704),(1191,6899906535768945041562),(1192,103366643761295),(1193,995413729243398294),(1194,1040432130981970075),(1195,67078129066063),(1196,9150666051479267631279),(1197,1040432681274720431),(1198,842274846889312426),(1199,136901614297260),(1200,1017933376915914866),(1201,9596829722),(1202,8154447287659701821638),(1203,8486430115490425069607),(1204,128658296397871),(1205,8523229028602338467990),(1206,126456051392551),(1207,8671010163818981802098),(1208,8188248174),(1209,1035927981665935533),(1210,128655343706227),(1211,517946396499173398),(1213,770176012641493009),(1214,70730425237371955458736175),(1215,1058472919582482546),(1216,43433863675926),(1217,508965587067035695),(1218,121510330515570),(1219,986403781008228509),(1220,70730646787499302584705038),(1221,128656685785135),(1222,120410416414877),(1223,16108011631),(1224,126454038577185),(1225,1117005966950203407),(1226,7895755965930320650266),(1227,66524413337648),(1228,8744693534779314937998),(1229,10200997911),(1230,78621188775968),(1231,129207784661167),(1232,1058470169864003759),(1233,6863017558368784269427),(1236,1085491219147604110),(1237,1080988718964031599),(1238,1080993118353457324),(1239,1117005965272440910),(1240,126453501706273),(1241,91817341542450),(1242,26105798679),(1243,129207784562863),(1245,995357646566055968),(1246,103916131229862),(1247,409871000759820320),(1248,6863017558368448749683),(1249,119311038160928),(1250,103366643802269),(1251,96768164479022),(1253,8671005645374336917646),(1254,100061396860954),(1256,531472590289027127),(1257,6494042135146124501024),(1258,1080992568060010586),(1259,78620920307744),(1260,1035941176207663182),(1261,14630740083),(1262,126457662529583),(1264,95662813478938),(1265,12483256435),(1266,8264961052936457420814),(1267,126456051982423),(1268,1058442131310518414),(1269,842269349196734606),(1270,544997681010171936),(1271,8855256872091256094734),(1272,131955220668463),(1273,1116992772810154000),(1274,129758144454826),(1275,55313890766013748052492302),(1276,53332152868890),(1277,981902378725490711),(1278,72544220132991775053922418),(1279,1053955574985515066),(1280,6510018608),(1281,131945153814560),(1282,1116992771334234222),(1283,121502545149984),(1284,75263159371343042257780872),(1285,119854687215726),(1286,66196547657538609962229900),(1287,58827831894033),(1288,14631256187),(1289,11677851755),(1290,7674566196924947480712),(1291,1080992565644091446),(1292,986402681496395916),(1293,117655932395630),(1294,508960090112991264),(1295,1117005969499996217),(1296,119854485848151),(1297,126456051982451),(1299,1053955574985613390),(1300,1117012566570098778),(1301,8302025743848803926161),(1303,10470162465),(1304,15704998011),(1305,1053944579600900150),(1306,103916332548273),(1307,119859249938446),(1308,9150580475938179825783),(1309,16644489335),(1310,1053968764628787306),(1311,1974368),(1312,963870386016223246),(1313,1116994974384054330),(1314,1117010369157455950),(1315,1117024661198004336),(1316,1035927980054863896),(1317,25840670949393),(1319,117657945514073),(1320,15436791927),(1321,1117024663345487984),(1322,8855495628299160641650),(1323,85218660974614),(1324,117651435421710),(1325,544998780790300694),(1326,824257699667894444),(1328,14631256091),(1329,64878904459323),(1330,1080990362393010288),(1331,113811266068653),(1332,9664323599),(1335,549502384041549871),(1336,1040450275608486038),(1337,15436013683),(1338,4501487472134567878682),(1340,981897980947685454),(1341,119310837670039),(1342,508960090381090833),(1345,1035951073422860384),(1346,15436726383),(1348,1080990366620901488),(1349,1053968769125048378),(1350,1053968767111782428),(1352,1080966172600033338),(1353,83018429882400),(1354,123159127375905),(1355,128657893703713),(1356,1080990369439408224),(1357,1053965470590263392),(1358,136351656050720),(1359,8264825971336050040848),(1361,55312414747264123628871694),(1362,119857237147681),(1363,67078330368055),(1364,1058472370632253585),(1365,302093943945616691093421088800),(1366,53332488683552),(1367,6752314571529672384654),(1369,806211407468380186),(1370,11745411121),(1372,5030616993865470451630607920750618),(1373,123159195017249),(1374,15435948079),(1376,409860005374984217),(1377,123160135155913),(1378,123159932780577),(1380,53332488618016),(1381,8855419053355559501905),(1382,783676368243613728),(1383,15033663521),(1384,1053965471932342368),(1385,64878568759355),(1386,553975193517948955),(1387,4538407992325111668768),(1388,1116954833686224928),(1389,119859250643054),(1390,136355616964791),(1391,544988887064903712),(1393,842273747780182166),(1394,91268995489841),(1402,113252852039702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563613,get4 s2563613 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563613 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52621387730ecd 0xfbc09b813b08bd 0x27c421386e9022a 0x18741e285ba826f) (w 0x7d442f893483eb 0x23b41db86b9015e 0x4dc25d84af03ce 0xb640a48887067a)) (q (w 0x115c231859f08da 0x5940af81670c92 0x1b94374801f0586 0x109c22d88b9029a) (w 0x284200fc111027a 0x22e44a0801f02ce 0x192200fc42708b6 0x4de2f4811180ee))) (q (q (w 0x17ea0a4c18304ed 0xe9c31c882f1242 0x17a4538828f0712 0x1dc03d80870af2) (w 0x16640a480df0b5e 0x1d44467817f12e2 0x2cc004853682bf 0x37c06d8377071a)) (q (w 0x79e19f84cd1082 0x58a0fac9b50a5d 0x1e8429680370156 0xb5619088288587) (w 0xe0402387110b0d 0xd3217fc30705fe 0xa3c41c438d80ca 0x2c1d68268878b)))) (q (q (q (w 0x109c01588ae87df 0x32222dc16710ae 0x122c4b840c982ce 0x118e49a89ee88bf) (w 0x372293c9d71245 0x19744b84537918a 0x166409e85968b0f 0x18d61d383828c3b)) (q (w 0x99c030805300bd 0x4f43054053864a 0x1d7406e46438b72 0x72c100464b8b3e) (w 0x382326c4cf0b86 0x27e42d74669926a 0x1bc64c0859e8d6f 0x16bc2cf82e90405))) (q (q (w 0x2dc39142e99512 0x1c260e482008deb 0x167a387c1a307e9 0x291c324804b02be) (w 0x8fe11f859e8e43 0x236a061c0f50185 0x1354102434f869e 0xdce26383728e4f)) (q (w 0x3ea07ac0f51495 0x131c55540fb93ce 0x82629e82088e7b 0x5c217bc48505ed) (w 0x3fc32e41718592 0x8c37340ff8b2e 0x166425b88b5087a 0x1fdc07f82c7024e))))) (q (q (q (q (w 0x1c0a373c5f1062e 0x2ac52585610642 0x125a2b0c3390b3e 0x2e41fa85610d72) (w 0xce417281d1068e 0x1b8c18144978692 0xd1c1638023092e 0x155c235869c892f)) (q (w 0x3e42af446b8b0a 0x25c450985c10b1a 0x26341fa859f08d6 0x47c42b85030516) (w 0x19dc37f82e503a2 0xd1c49386e30c56 0xb1c442804b07ae 0x11ae245864e81f3))) (q (q (w 0x16fa2a6c54d0b16 0x1d0c235c55308d6 0x15362cf83f50a9a 0x8de13a82370311) (w 0x140c2ad80c10ac5 0x8dc06e4561834e 0x15842358abd046f 0x2aec2cf82e503a2)) (q (w 0x12c07c854d07ca 0x74433b8885006e 0x3e616383d505ca 0x172c55d83210d7d) (w 0xfd44c683e50cda 0x5b40b4446b81c6 0xa940178a1900ba 0xc8416a83010062)))) (q (q (q (w 0x154a017c2c7008e 0x2b241b88237062a 0x16642ff82e503a2 0x18f202ec54f0b3e) (w 0x12c02e87a713fa 0x7440178517006e 0x3e41ec809905ca 0xf541eb834708d6)) (q (w 0x9ec1fb827b058e 0xb1c1ea83d7068e 0x22140238678805f 0x20344c686b50d72) (w 0x1bfc17281d1005e 0xf5c1a3846b01f2 0x1ab2017c2c707aa 0x12c2a6805d8516))) (q (q (w 0x1c6428b8037008e 0xd1c01783e50d0e 0x74416383d707aa 0x8c41f402f85ca) (w 0x9042e44099805e 0x72435c80ab023e 0xb5c14083610962 0x26416380230606)) (q (w 0xb940e880b9038a 0xc0a017c02f092e 0x12c33f89150936 0x284c4b84099824e) (w 0x183c08f82c70132 0x21f204cc02f085a 0xa3c005819706a6 0x3e42f0809881f3)))))) (q (q (q (q (q (w 0x187c45a4099805e 0x5a601782c706ce 0x17120b6c5070cd9 0x2b413642418096) (w 0x247c0cf892b07a2 0x25a4546859f039e 0x261c07389711516 0x26a418186e30686)) (q (w 0x17a418f8677023e 0x904163809902d2 0xbc5398099023e 0x116423841698132) (w 0x95c4408883021e 0x1fd4012835504aa 0xf5418f88850252 0xc5c05e878b0a06))) (q (q (w 0xbc163809902d2 0x5a652585648133 0x2e419c8a2f0b3e 0x10ac07c88b50156) (w 0xb1c33b8099096e 0x29cc4b84099805e 0x5d4120c65d01f3 0x264017811f0d62)) (q (w 0x182216ac0230052 0x133426585e90e02 0x1b9a180c023058e 0x180c2cc87010a92) (w 0xc043ed897108be 0xbc08f82c7077a 0xb542cf80230132 0xc94133805e85ab)))) (q (q (q (w 0x38c5678a2f0ace 0x76011801d05aa 0x264023804b0cf1 0x71a133c6b905ba) (w 0x99c28b41c7917a 0x4a4422401d803a 0xb1c025888484cf 0xbfa16ac01d0172)) (q (w 0xb1c4c3827b0512 0x22d4017826705ff 0x99e05c802f058e 0x2e401782c71169) (w 0x7940ee4301803a 0x13ac085820f01a2 0x4a4216881507de 0x6c1a987d10d0e))) (q (q (w 0x160434282ff008e 0x99c18087010016 0xb1c00e80b905aa 0x90200ec099005e) (w 0x16044998099023e 0xb1c1ea802f062e 0x25c200ec01d017a 0x1c04444402f8c0a)) (q (w 0x221400e804b058e 0x36a04cc04b058e 0x2b3c3eb41dd8ade 0x24ac0cf80b9017a) (w 0x28bc39581dc83cb 0x1a1c20d8017079e 0x1bcc0f2890b0e32 0xb1c02583030c4a))))) (q (q (q (q (w 0x24405c80290156 0x12c4428099003a 0x29f42a84099858e 0x25c20eec5af0b52) (w 0x28c44b841e589de 0x99e55d85168483 0x396071894d01c9 0xa9407283a904cd)) (q (w 0xbf414a88b704fa 0x7404880e3008e 0x28bc13381990a2e 0x172072c517008e) (w 0xb1c1ea87190d06 0x17628b80e51576 0x17602e880704cd 0x1ab4152894d1481))) (q (q (w 0x7404884150832 0x1c641f2805d006e 0x145c34f83e10d06 0x1a7c38c86830e16) (w 0x25a40f240e5858e 0x2642cf842b096e 0x7416386ff1446 0x66616383d50b02)) (q (w 0x16bc2d683150005 0xfea001c9d70aa2 0xdc00185030f42 0x39402e8517008e) (w 0xf541ec81990bd2 0x2642cf801d058e 0x17428b803713ca 0x740cc85e901ca)))) (q (q (q (w 0x140c38b85b28007 0xf6400185e90a4e 0x7402e819907aa 0x149c0ee4267858e) (w 0xf6400185e904ce 0x174072819907aa 0xb1c00e8517008e 0x77429385a883bb)) (q (w 0x3940cc85e90006 0x382001c01d00ba 0x39c136855b0072 0x1dc08986c70cee) (w 0x1e4c4c2895303b2 0x1d6c16c86470692 0x11a448489390856 0x167c00e82c7096e))) (q (q (w 0x2e401480ab0132 0x17600180bd0046 0x292c2af85350ab9 0x26a407386511066) (w 0x2ac00e82c70cee 0xc05e80230172 0x2642cf805d0852 0x288c41985a481cb)) (q (w 0x16bc2a085a081cf 0x36c04381998b5a 0x39405588330bd2 0x2f402e842901ce) (w 0x16d2073c01d0006 0x39c4ba8477003a 0x17404c859f12d2 0x187a073c003017a))))))) (q (q (q (q (q (q (w 0x2f402e84291066 0x29ba0eec01d0006 0x16d41c881dd12ea 0x7402e80e501ce) (w 0x2f405c80990b3e 0x2e41fa405d8006 0x1c042f487b30006 0x1740018023058e)) (q (w 0x25c2001c01d0b6a 0xbac1ba401d814a 0xd241e9405d81be 0x39624689708133) (w 0x10aa073c9db0c2d 0x5944db804b0d62 0x84c02184a883bb 0x99e2e481d11526))) (q (q (w 0x98408a85051181 0x1bd43a0816704c6 0x4540b7874084c3 0x1bd41308223044e) (w 0x3dc1fa857d0bfe 0x99c2cf416f81de 0x85436f8740844f 0x8d411342618b92)) (q (w 0x5841cc8722844f 0x89c0eb820f00ee 0x5be0b7823504c2 0x25c2113c74912e1) (w 0x260c2cf426194a2 0x9b6244897084cf 0x25c214ac19f0315 0x1b5c26d42c79316)))) (q (q (q (w 0x19242f442d582ca 0x4de296813685b3 0x25c2175c2a10c9a 0x109c44342fd8c16) (w 0xc060de892485ff 0x7da117c22f1411 0x1d4a0fbc06d0446 0xc560218223861a)) (q (w 0x39a18bc11f12e1 0x244053431f8912 0x27c1d380908673 0x27d204fc06d123a) (w 0x11fc2f8435382ca 0x11fc2ed43558b9a 0x22521ccc61306e3 0x72c10d43a992d6))) (q (q (w 0x7d618581f48437 0x4ca185c0e70ba1 0x167c02183bd8352 0xa6c285852e879f) (w 0xf0417882f30012 0x404440098166 0x632f86290082 0x80a044c1b50cd9)) (q (w 0x1f6c2cf40b38236 0x7bc0f184b08537 0x7be2f3897083c7 0x19a2178c9f112e1) (w 0xbc42cf43c194de 0xfee026897085e3 0x2a20ac1170409 0x206a103c649040e))))) (q (q (q (q (w 0x20dc1c3441b8582 0x23e44b84459870a 0x11ae51181e488bf 0x41601a81f10209) (w 0x66c0ce813f0841 0x70e07b81c2827f 0xac20f8c7cf159d 0x17ec226828d0656)) (q (w 0x1ee4531847f1506 0x2a5433685cb0026 0xfa431c83e701ee 0xc22b85cb0fea) (w 0xac656780b903e2 0x1d842da808b0ff5 0x130c26584cf0766 0xc05c84570562))) (q (q (w 0x7c456785cb0fea 0x3440368a3483e3 0x2594158c031079a 0x4c02d8059053e) (w 0xb0450686390502 0x172c0718031004e 0x7c405c866d159e 0x22ec1bd4059959e)) (q (w 0x22c4b987370b3e 0x19cc51a8265087e 0xcd406882a9053e 0x8401388f100da) (w 0xd0c23982d1005a 0xe9c20e81c507aa 0x141c05c8099085a 0xc1f287d101c6)))) (q (q (q (w 0xd640e2402d80b2 0x152c01880cd0b56 0x38c1f280b9005a 0xc0a016c3f500b2) (w 0xe2400540598642 0x17c0a0801883e3 0x3bc2be401980b6 0xaa636685d2853f)) (q (w 0x1a042db814b066d 0x167c15480ab14ea 0xe1414182930d62 0x1bc05f82590116) (w 0xb0601683eb01c6 0x28c05080110461 0x1a0434885b68143 0xe0414182a914ea))) (q (q (w 0x16d405583c1068a 0x1540f5809e8553 0xf34170892b04ca 0x27e47883eb00de) (w 0x1dc04f82a90b3d 0xa423482c10142 0xf3406a82590046 0x14140378519017e)) (q (w 0xc2401680e307d6 0x1c44478832d0662 0x27e1fa829f0652 0x27c050c0f30ac9) (w 0x356079855e813f 0xe0204fc09f0cad 0x22c25241eb868a 0x99626984cb0b6a)))))) (q (q (q (q (q (w 0x17ea154c4b90961 0x1d8413280f70c7e 0xc9c19086390016 0x27c2e5866d0636) (w 0x27c19280a084cb 0xc7437e409f84ca 0xb0620e81a304cb 0x152c3368a2f074e)) (q (w 0x99438742d181c6 0xc7604f80e3083a 0xeca194c0490b3d 0xcb618e87610a72) (w 0xcb42418829152d 0xc743b0809f05a2 0xe8c0198280863b 0xc7404f82d10756))) (q (q (w 0xcc38882c0863b 0xb4418e85cb0ace 0x1ca160c09f01c6 0x6401180cd020a) (w 0xe7c1d28711006a 0xb40178015083a 0x141c2dc80e3013e 0xb042e5854b0ace)) (q (w 0x8c2d580cc80e7 0x266201ac0350032 0x1e443d289ad004e 0x1142cf4105883a) (w 0x18c0cf898905a3 0x41450a80370062 0xacc1f6859e820b 0x15543d787a509b6)))) (q (q (q (w 0xa943b5808b020a 0x9ec47587bb0506 0x141c1ec86a1018e 0xb407183a7083a) (w 0x10ac03982c1013e 0x2a5418f8760818f 0x31e01682c1018e 0x1d841d984c504d9)) (q (w 0x167a082c2c1152a 0x67c3cf80370dd6 0x1b404a806300b6 0xe9c20e426d8062) (w 0x1cc0638015020a 0x27c01680e30582 0x28d4011805e80e7 0x31e01880bf079a))) (q (q (w 0x38c045826d0b69 0x16c01182b0820b 0xe12031c03100c6 0x8c14980cd020a) (w 0xc41d687611576 0x172c56780630026 0x27c03985050cda 0x704063410581c6)) (q (w 0xe140968095033a 0x1c0c01482930f92 0x4c082805f0562 0xeb401680630022) (w 0x2b3c01885030b96 0x27c03985050cda 0x274456405f81c6 0xa04110801106c2))))) (q (q (q (q (w 0x2b0c2078033126e 0x19b4567802d00be 0x27c28285cb075a 0x46039850301c6) (w 0x107400a849f07e9 0x2c04f802d01c6 0x218c2cf40118022 0x17e0088656805b)) (q (w 0x17e02f83a70cad 0xe7c1d289430069 0x159c2a580110e22 0x38c04f805f0b96) (w 0x28c41f288d68023 0xd600883f51422 0x70c27b8431152d 0x278c1fa80350f72))) (q (q (w 0xd6447840118022 0xd3a01ac41d019a 0x68c1f283eb04ca 0x1bc4784035806a) (w 0x5202fc3cd083a 0x4c132805b09be 0x22c02f84170346 0xc401a87f10706)) (q (w 0xe9c00880e3016e 0x3cc2be85650cae 0x27ca008c3f501de 0xe243e9401381e6) (w 0x16e24083bc806b 0x17e1c28379070d 0x11da031c99d040d 0x11ec4b8407389de)))) (q (q (q (w 0x2041b58614812b 0x37c01d8a9e813b 0x31e0db859e813f 0x167a066c8dd0b3d) (w 0xb0c2cf41058e26 0x68e2638970825b 0x25c20e0c69b12e1 0x17431d42218cb2)) (q (w 0x58e0b1859e80bb 0x37a132c3f312e1 0x29542cf426d85da 0xb061a3882a8563) (w 0x37a0a2c1450b3d 0x14ba0a4c2170292 0x205c14c800d0a3e 0x167a006caad0c76))) (q (q (w 0x18cc2f542998492 0xb3c15b87a28587 0x21c13683ba856f 0xc42136c1cb0bd2) (w 0x21428942ed8bca 0x79c167838b0102 0x6dc0aa400d801a 0x6de27885e882ab)) (q (w 0x13342d482cd0019 0x79c161431193b6 0x17a418880870a5a 0xc7609f88948623) (w 0xc7e309847b0c1d 0x1b62196c1b506ad 0x2b444b843318212 0x21c2da43359536)))))))) (q (q (q (q (q (q (q (w 0xd0e2d28970866f 0xe2a1a7c36d0c75 0x144c2a1409d813a 0x92c0c54361884a) (w 0x9bc3d8424b831a 0xea418e436b8dd6 0x21bc4c9431d824e 0x49c32f8379806e)) (q (w 0xecc2e38acd05ca 0xdee26184330be6 0x1dc1c5c0370639 0xe9606d839f81ba) (w 0xdee4ed837b12e1 0x109c00f853f0ce1 0x154c0de89148757 0x151c1d585c107e2))) (q (q (w 0x2d4166869d024e 0xa42166c7d90586 0x151c22287df0756 0x15921d5c427024e) (w 0x37401b803b10de 0xdec1668a3b024e 0x167c0218a36859b 0x17a2166cadb059a)) (q (w 0x70c1d980110346 0xb362fa82cd0347 0x1d3a1bdc15b0b8d 0xde609387f306f2) (w 0x1fda166c5070599 0x49c2a980c300ee 0x30e2de85c10602 0x1214246859f0c52)))) (q (q (q (w 0x167c06180b5073e 0x802061c485091a 0x16d40e5821903ea 0x2d427f84fd05ce) (w 0x30c2e486190bfe 0xbbc07040c3859a 0x19ec2da80870792 0x5b43dc833f016a)) (q (w 0x13f406180110bd2 0x141c166848d0b3e 0x167c1d585448187 0xb9e411857c83eb) (w 0x1dc043801f0bd1 0x2d4180c0db05df 0x17242da85010767 0xb3424680c303ea))) (q (q (w 0x24405141f585ca 0x12f403683cb0772 0x18dc449844f022a 0x172c54b842711ea) (w 0x141c1fa801101c6 0x30c0fa816d0cf6 0x12342cf848505ca 0x442036c5f5059a)) (q (w 0x19240db40a3806e 0x18a432f8077006e 0x44626186188187 0x7d64ed816d92e2) (w 0x197a0f8c1f10bd1 0xbe2051c6290146 0x15ea166c0370cb6 0x17f43ce863900f6))))) (q (q (q (q (w 0x5a6193816885f3 0x2d42c7859f109a 0x5a42cf43b9851e 0xdc03b892d063a) (w 0x2d41c7865f1082 0xee42f48a3f067e 0x12644e9416993b6 0x183c50981270cfe)) (q (w 0x172430c8169085a 0x5a603681f50bb6 0xe8c31c86e3105d 0x16d410d83b98afa) (w 0x86e27f800b051e 0xeee2f480b51399 0x10b40e589b31139 0x18641dd821b0b6a))) (q (q (w 0x7d42ed81690b92 0x1b42ed416980da 0x24a44bf811480db 0xd7400584270592) (w 0x7d621387570ffa 0x86e02586d50d61 0x8540938ab504ed 0xa3c42643c18a8e)) (q (w 0x1e74397897c8793 0x1b8c1a2874b00ee 0x141c05a83c9064e 0x7d4147821b0b3e) (w 0xf2e2e4816900da 0x167c307868d112d 0x7d450883cb0782 0x200a0fac16900da)))) (q (q (q (w 0x1b8c1a2874b00ee 0x17da1e0c0b50792 0x2d41e083cb92c6 0x1b603681690b92) (w 0x1b42e481f50775 0x5a6147821a80db 0x195a036c06d0be9 0x1b603681f58a0e)) (q (w 0x278410dc0b50749 0x27c40f043bb816a 0xf361d2859e8783 0xa6a1f3c0450499) (w 0xf41e6421b8436 0xfa609387f6879b 0x17ea1f5c9570b85 0xd544b843ed92ae))) (q (q (w 0x171c26183ea87e3 0xfae4ed806d0b6e 0x176a207c9930cbd 0x184a1f5c3eb0776) (w 0x10cc4ab842580da 0xfae2ed89db07d6 0xfac1aa815b0be5 0x17a20adc9db00da)) (q (w 0x1dc01b8649001a 0xe240058406801b 0x101e287859e87d7 0x170c1bd8481041a) (w 0xe5c20589a286f7 0x10b423086b0887f 0x118648582ed0092 0x56c4ed806d06f5)))))) (q (q (q (q (q (w 0x11c64b186c086f7 0x2072239c0490499 0x17cc134842d133a 0x56c03684c30a7a) (w 0x34314448386f6 0x2d4172842f0cbe 0x10b2244c5fd001b 0x192c0eec2ed03ba)) (q (w 0x342fd4497816a 0x2c2f4449993b6 0x156c2488389071e 0x10fa0d8c2770362) (w 0x11cc09381b1042a 0x12042cf82ed085a 0x1b424484990186 0x120c1bd815b13b6))) (q (q (w 0x10fe2418a0a8363 0x1ac40cd8159038d 0x167c23981270096 0x17c421f848113aa) (w 0x6c60ad806d0362 0xc9423088290b31 0x10fe4108971092e 0x30e0ad80c306f5)) (q (w 0x77624081dd0b3d 0xdec4ed843f0186 0x17d4036815b0362 0x233c4ce82ea8187) (w 0x56c03685af0b86 0x12442de41b18186 0xe2405182eb907a 0x276c21783110016)))) (q (q (q (w 0x30c219815b05ca 0xfac17540a38362 0x8640f8849085d7 0x17c42f585a70e7a) (w 0x276c03680a30be6 0x28e061843302b6 0x27420f8c99b0401 0x17dc14185e9067e)) (q (w 0x154c1928049060a 0x20f44f6859f0c62 0x6c430c84330b42 0x6c60ad80c30146) (w 0xc4630c82190b69 0x16d41d381cb03e1 0x27342f4437b8016 0x10cc188837b07d7))) (q (q (w 0x30c0ad81b1016a 0x18c42f841b18146 0x17dc4fd89768623 0x167c18885590092) (w 0x17c42d3821913da 0x28c0d885bb0be6 0x28e036815b0186 0x28c061c011036d)) (q (w 0x17d4212837102b7 0x167c2878a968363 0x17ec061848108f6 0x1a6433e40c381ee) (w 0x1ee456280c30b6a 0x4407b85e900da 0x14a061c1b10146 0xdc62bc8311808e))))) (q (q (q (q (w 0x56a1bdc0e309ea 0x1b416e837b03ba 0x28c06181b101de 0x13d41b8839082b7) (w 0x4c4bb41dd81c6 0x12449642dd8b6a 0x29bc2cf82dd064a 0x21c0ee85c9016a)) (q (w 0x1b419f815b0b6a 0x4407785e913b6 0x56e06181b10146 0x1242cf84811441) (w 0x2a94155857100a6 0x6c4061815b0be2 0x38c00885e901de 0x81a051c06d0146))) (q (q (w 0x17dc2f440c3806e 0x197c3148037010e 0x167c022831c82b7 0x12ac0ed41b1937e) (w 0x171c44a86950882 0x22c1ff41db824e 0xc341e0859f03b6 0x16dc2e385bd0d3a)) (q (w 0xe2c2cf41db89f6 0xb7615a89bf05e6 0x17a219fc31d0b3d 0xb74306801f069e) (w 0x17f4186862900ee 0x76a1b8c4ff0bb2 0xb74307438b8c52 0x17a400f84ff061a)))) (q (q (q (w 0x6c447042dd898e 0xe2c03b801f05ba 0xdc426385e909fe 0x14ac0e641b183b6) (w 0x6a43be899700ce 0x7c2e9831d0b3e 0x18a401b800500ee 0x131c2f481b10cbe)) (q (w 0x19e0fc81db06e2 0x20120d8c6291485 0xf6c289853b0682 0x1fc30682b50a62) (w 0x16cc0d882ef0106 0x1a3c352866309f6 0x1e5c1c241b19486 0x1f8431480770712))) (q (q (w 0x1dc00f85ad056a 0x290c0d884c90c52 0x19c352868f0cca 0x6c6213895880cf) (w 0xc720e6c8e50fc1 0x7360e6808b0fc6 0x1a5422084ab0ff1 0x49c0e68077112a)) (q (w 0x28a456583c10b3e 0x17342f985eb0bba 0x2b22033c4fb00ce 0x11fc1e687e10012) (w 0x261dd85bd061a 0xa6a0e6c1b10b3d 0x243f68a79074a 0x2b5c0e6400980ce))))))) (q (q (q (q (q (q (w 0x17342dd83f10cb2 0xfca004c0670012 0x76e32c81cd85de 0x171c2d0883d12ae) (w 0x19c23f8ad30146 0x1b405184250012 0x25c4180860a856b 0xad43f68a790b46)) (q (w 0x28c212800900ce 0x76c4b842b580da 0xd542f985a70432 0x1b40338009056a) (w 0x1fa2004c4250146 0x49c2cd8215096a 0x18d411940678de2 0x1a54220829d0956))) (q (q (w 0x76e09388950752 0x167c15ac14b0779 0x19c03b81db05bb 0x1b432184250d3a) (w 0x176c1dd80a30012 0x19c09e822080cf 0x28c004806d0c86 0x129451540678bea)) (q (w 0x15ec03b83b5020e 0x16cc2078ac10c52 0x13242da41078cca 0x28a451c8a43020e) (w 0x4f432c806712e2 0x1b405180090c86 0xdc03b805e8013 0x17ec147865f0f3a)))) (q (q (q (w 0x19e2e182a114a6 0x41e2cf882503c1 0x16f434e828f02d2 0x76e27f811f0b8e) (w 0x17a40f0c3c50015 0x1b42138619098e 0x14ba150c0090146 0xda4040850b143a)) (q (w 0x1432485e906da 0xfe43308077006e 0x2403381db0bfa 0x34c2c4430180da) (w 0x96412f802b0042 0xd7c01b82750e02 0x188c4be83210cbe 0x167c18481a909b2))) (q (q (w 0x17a400581690792 0x76c1508301098e 0x19e004806d00ce 0x294c0edc99d0bed) (w 0x1fa432a425f8b86 0x2c0b483a70b3e 0xf2c2f442a18d3a 0xa8405a8619098e)) (q (w 0x24036806704be 0x4ce01b813280cf 0x6a408385eb0bee 0x177414781690b3e) (w 0x13fc03385f30be2 0x19e004811f00da 0x41e08f81b10535 0x47c106c20d12e1))))) (q (q (q (q (w 0x1b430981070436 0x19c004811f0146 0x41e08385f08437 0x41c12fc9d512e1) (w 0x19c004811f0146 0x232033c06d0436 0x41e0248649040e 0x16ca10dc84f08e1)) (q (w 0xc2418d84d905f2 0x86c083859f0792 0x19940058a470d4a 0x290c0ed8a29016a) (w 0x240368a290cca 0x734175410780ce 0x171c2d0883d0b86 0x41c033800900da))) (q (q (w 0x16ba0e6c0a3027a 0x28c033806d0766 0x26dc00441db839a 0x124210dc0a3084e) (w 0xa6a150c5a90d2e 0x73427c81db0436 0x1b410641cd820e 0x76e0e68659020e)) (q (w 0x83631480770e41 0x17ec10686b70bd1 0x1964033800900da 0x8360ed80b5039a) (w 0xdc03b808705b1 0x86e2d9865f0c52 0x17e2031c06310a5 0xe240318491012a)))) (q (q (q (w 0x14540a740638016 0xf6c18980810a66 0xda456f8629059e 0x1a6410e821f0b5a) (w 0xa820a7c0b50432 0x18c2f4814f1062 0x19c004820d0436 0x76c0e68659020e)) (q (w 0x18c0ad85b480c7 0x18e033800903b6 0x7842f483f30e79 0x4f421382ef0bd6) (w 0x53e2f982190be2 0x169c0a7865904bd 0x24033810700c6 0x25ba004c0a300da))) (q (q (w 0x6a4021818b022e 0x2a542fd859f08fe 0x3dc008813d0362 0x23c4de80ca80c7) (w 0xc743cf80290062 0x19e093819b0d62 0x38c16f80cb808a 0x41e00483f50022)) (q (w 0x167c30782f70bb5 0x172405a8063020e 0x28c00885e900da 0x32c13340638012) (w 0xaac09e85ef0197 0x17342dd85f1158a 0x44071806d00c6 0x18e00480a307ea)))))) (q (q (q (q (q (w 0x4f454a81c307d9 0x4433280a300da 0x199411041078012 0x1b4305814f8022) (w 0x2407b8063020e 0x41e008836e80c7 0x24051813d0cad 0x19e024806682b7)) (q (w 0x1a6c04ac095152d 0x3dc008806d0bf6 0x56c031811f0012 0x154c188856a8317) (w 0x70e18885768363 0xc0c14580210031 0x19ac01b866f00a6 0xc942cf81a90386))) (q (q (w 0xdec0d880a100ce 0x38c036815b0316 0x3bc07983f50022 0x17ea00cc0630012) (w 0x4433280f7012a 0x12430e40958cb2 0x13d42bc810700a6 0x28607783f501c6)) (q (w 0x53a083c04900a5 0x53e004801902b6 0x187406a81070aed 0x254050814f08f6) (w 0x18c00c815b0cb2 0xfd4071806d01de 0xd4a004c0a30012 0x660938915092a)))) (q (q (q (w 0x167c031c48d0bb5 0x278c0b680090032 0x1b637685b48033 0x1fc04185110845) (w 0x8640d681af0402 0x10bc2da85650396 0x2a7430c843309e6 0x25622e80190b92)) (q (w 0x7fa050c4f301c9 0x97412d81b30262 0x1af410c804f091e 0x10cc05085b50dda) (w 0x6404a85c90c32 0x130c4ab40198bb6 0x170c2db89e30b8e 0x13cc4ab8610809f))) (q (q (w 0x44c07e40958866 0x6600c85088143 0x392051c47f0569 0x21406f40d5898e) (w 0x8740d080dd0162 0x2b5406e40858086 0x10c06a8239010a 0x172430c83ab0b3e)) (q (w 0x6400480930bd2 0x18641c7805c810b 0x17a404283370cca 0x142400c80090126) (w 0x1764cf859e8033 0x16a00cc0190bfd 0x1b9448940858086 0x7c446820b11aa))))) (q (q (q (q (w 0x642ed4093884e 0xe1200cc0090006 0x1c14146859306c6 0x2c6004871907ca) (w 0xa401186b105e1 0x172427980b107aa 0x6430c84c30a0e 0x41e00482cb0012)) (q (w 0xf320a7c5070031 0x17520adc593015a 0xf9435c815b0faa 0xa44aa415b8012) (w 0xf43ed85d48317 0xf54055818b0b3e 0x53c2e484f302b6 0x2400c81070a7a))) (q (q (w 0x171a083c0090596 0x13a04ac5d9012a 0x1b2c2da404f829e 0x164c35c815b815a) (w 0x13c05880090fa2 0xdf2027c1070032 0x10cc2db85c308fe 0x16d40438a5a8163)) (q (w 0x25402785e90162 0x1f0a027c107029e 0x109c1f087a5025e 0x64049814f0ede) (w 0x25602784270012 0x992058c34705fd 0x11fc30941078432 0x141c30c85b5020e)))) (q (q (q (w 0x20cc33285e9066e 0x240278095084e 0x2400185db0032 0x1f42027c6570033) (w 0x3a42c9809587ca 0x6602780090032 0x164405683791571 0x792027c4ef0986)) (q (w 0x172435c804f0a8a 0xd6c2de41078032 0x444531412f8b6e 0x64083860b025e) (w 0x1394136410787b2 0x15fa097c84b15a2 0x172435c827302b6 0xb1c2cf4107820e))) (q (q (w 0x1ef4226853d0cfe 0x25c20a7c4ef085a 0x17a429e85c9025e 0x13bc21687bd029e) (w 0x182c0b6412f8032 0x41c3fa812f09de 0x41e32b80190012 0x172435c804f03c9)) (q (w 0x1ef43f5404f8032 0x106c092412f84fa 0x1fda092c0b907a6 0x49429e414f86fe) (w 0x41c02784ef12e2 0x792027c0090032 0x4bc027415b8986 0x41c00c842d0012))))))))) (q (q (q (q (q (q (q (q (w 0x13e00c84ef140a 0x18442ce80431161 0x16a083c59f0bb2 0x56c083412f927e) (w 0x13c00c842d05da 0x151400c84ef140a 0x14f41be404f8032 0x2a5c54a84850022)) (q (w 0x240018019009e 0x167c4a086b0809f 0xd243a980370296 0x164a083c9ff0b6e) (w 0x27820adc5c90822 0x252405586b90fe6 0x13c004815b00ee 0x62e53a859e82db))) (q (q (w 0x5b42e9822d0fe6 0x56c03b89490156 0x13c00485c90032 0x2e44a4415b89f6) (w 0xa740f182330116 0x1c320d0c3490a8e 0xd240e287f51526 0x6842cf85db035b)) (q (w 0x56e027800902b6 0x230c11683a50315 0x640b68a270ba6 0x289c4b8416d8b92) (w 0x6842cf898b035a 0x2400c815b02da 0xc3c56f404f809e 0x3542ed415b8cf6)))) (q (q (q (w 0x640ad859f1462 0xcd430c804f0bd2 0x6402785e9098e 0x702027c5090c32) (w 0x3dc24284f70022 0x13c3dc8a97152a 0x2a9c2da404f8032 0x186400c8a310a8a)) (q (w 0x25242f4404f809e 0x24001804e81ab 0x56e00c8198809f 0x141c30882ed079d) (w 0x25c421684c3135e 0x5b600c84ef009e 0x5b40c5c5070c15 0x13a0b6c019009e))) (q (q (w 0x1c1420241998a0e 0x7140d0c3e107c6 0x5b4027868d0692 0x62c00c82410012) (w 0x18320b6c04f0032 0x1a7452985570196 0x3cc12084c7148a 0x141c07180110bd2)) (q (w 0x5b4027818b07ea 0x32e00480030032 0x13bc219819905f9 0x1ca20b6c0cb0032) (w 0x36c03b899b076a 0x16d40d080990156 0x5b4065804f0cca 0x66430582410012))))) (q (q (q (q (w 0x1914323416d8032 0x32c219815a8317 0x86430c415b8332 0x21c2e48977035b) (w 0x66413485e902b6 0x56e00c816d085a 0x62e00581a10315 0x19940ccc31f12e1)) (q (w 0x28c40ad85070316 0x32c02780190012 0x182c120415b82da 0x56c00886650a0e) (w 0xc00c80cb009e 0x13e01780098012 0xada065c1930b3d 0x278c02740818102))) (q (q (w 0x5b60048a8502b7 0x1494122813102a5 0x1b2c12e825b0396 0x122c06085b50dda) (w 0x278c004860914c2 0x17240ad861908ba 0x4c62ff816d0006 0x4c44f18605044d)) (q (w 0x13a098c5070012 0x278c0048131131e 0x18644338970809f 0x54e50881318012) (w 0x1422060c0c1147d 0x2b742c98a31012a 0x2b40a981310012 0x21c06a40958b92)))) (q (q (q (w 0x1af42da40ad80ee 0x1d1c2ec40d58c32 0x25406a415b810e 0x25609885c90476) (w 0x35619086a90501 0x141c43788110bfd 0xdc53487590b3e 0x5b608f85db01ba)) (q (w 0x1141a8873f0c35 0x106420b808b0596 0xd2446b888b0e0a 0x17a414282d4808b) (w 0x37401b8a69008a 0x184c56b859f0a12 0x186451885db02da 0x2408f85c90c12))) (q (q (w 0x13ec0a98095009e 0x1dc44540458262 0x28cc4198412823f 0x281c323416d8852) (w 0xe9c31c85ff057e 0x17a42be87290712 0x36c03b808700f6 0x4c4022816d0b6a)) (q (w 0x13c004809502a6 0x17c25288b2808b 0x28dc06d803700ee 0xc64181405f94c2) (w 0x28dc02f80370576 0x1d24304847d0c26 0x298417383eb150a 0x11f430980c10b6a)))))) (q (q (q (q (q (w 0x13c02286190c12 0xc542404f8012 0x1160228009009e 0x13e31c86fb0501) (w 0x8440e981210229 0x10341b2405f841e 0x6f4193804900c2 0x122c54c8a830b3e)) (q (w 0x18628385b88093 0x264402986210c05 0x38c4d885070b16 0x25603080e901e6) (w 0x306030850701fd 0x19b402481a30089 0x38c00487610b96 0x12602280f70022))) (q (q (w 0x12450880c10261 0x12602280110012 0x28c2060c6570089 0x3041fa83e50fa2) (w 0x30602281310092 0x122c19385210b3d 0x19b454c81cf1506 0x1ed427a40ff8ec2)) (q (w 0x141c23e85970cba 0x30407f8061012a 0x11400480f70092 0x1f9a022c5030013) (w 0x19fa024c3e900ee 0x184a024c049085a 0x1e72030c5db061a 0x17d456680b5073e)))) (q (q (q (w 0x2562ff85db0b92 0x29404a84770b69 0xa8c2db40c18012 0xeb43e5838481ff) (w 0xbbc03d860f0afa 0x255a098c62900ee 0x176c05281310d26 0x1842e485b50c26)) (q (w 0x2402280c10bea 0x17b2030c5ff012a 0x5dc057409581ce 0xa5c14940af8156) (w 0x141ca838504f2 0xb3c1c483db00ee 0x18ec56486290cbe 0x29426b8613061a))) (q (q (w 0xc2c2e480b506ce 0x6dc022800900c2 0x17a002c061012a 0x29a44f4895f065e) (w 0x17e2ed8661006e 0x17c2cf89bf0bb5 0x18a404e87e080bf 0xda41ee8613061a)) (q (w 0x172204ac5e90bb6 0x16002800900be 0x17e3cf82e114b9 0x1f8403483950001) (w 0xbcc1ee80410c52 0x177c309830d0a62 0x17240fc80a506ce 0x142e480950bb6))))) (q (q (q (q (w 0x17fc2fa80450012 0x2940ef89708003 0x600080610012 0xb2c48a839d01f9) (w 0x16093814f0e26 0x14020c3bd0b3d 0x162e180090446 0x52c034c24d0b3d)) (q (w 0x1142db8005006e 0x1e3c22240058002 0xf42020c041012b 0x53c014851d07b2) (w 0x49c22286b10d66 0x10401b814b0b3e 0x170c2db8005085a 0x286c000804501fe))) (q (q (w 0x41a002c009014a 0x28c14c40418126 0x1152049c5b7084e 0x12ac4ad86950456) (w 0x7da04ac0950446 0x1ae4468893b0976 0x23c014805f04b2 0x1acc572855304ea)) (q (w 0xdc01d831d0d62 0x24c2db8127012a 0x170c00480ff0082 0x170c00282dd008a) (w 0x14da002c001008a 0x1f4429b40298fea 0x1a201dc4510052 0xee01d80370086)))) (q (q (q (w 0x268a020c7a507a9 0x1a622984e90142 0x24e02181a9046d 0x24c2cf812700d1) (w 0x1fea01dc0090076 0x14dc3e887f51526 0xf9c034c59f0086 0x1a204ac4bf061a)) (q (w 0x1d4a024c0090092 0x9340a78069806e 0x167a04ec1270d5e 0x254024809d0126) (w 0x11400280090076 0x1acc424403b8002 0x26ec17a80370d62 0x1114141814f0896))) (q (q (w 0x126004842d024e 0x114401481250a6d 0x1242cf80430012 0x24c00080450076) (w 0x1400080490b3e 0x24c30940298076 0x10b433f80498b3e 0x114002803b0052)) (q (w 0x176c00480a51436 0xee4dd86128053 0x241a48503038a 0x12ac25f80688127) (w 0x108412481b50d62 0xe5c4ad81d3022a 0x1aba034c45309d2 0x1a628180690522))))))) (q (q (q (q (q (q (w 0x12204ac0b90835 0x24c004850300d2 0x1a600080050052 0x256c34a822b011d) (w 0x19fc01d81c50956 0x140c034804908a2 0x1401480930012 0x2702002c5db0002)) (q (w 0x1453940298452 0xee00480a512e2 0x17a024c11f0f39 0x1d4c25f83490f02) (w 0xec00083490a06 0x2504557405f8012 0xfdc2188429111a 0x239c1e989490e2a))) (q (q (w 0x122034c0370692 0x17c03480ab0692 0x4002803b0012 0x17e1a780de8093) (w 0x25c4002804914a1 0x2522024c009014a 0x1a602184a91526 0x17c186850309a1)) (q (w 0x25c403485e90086 0x24024859f014a 0x176c000803b000a 0x11dc2da80058bfe) (w 0x1c5201dc009014a 0x1eac25c840514ae 0x1ca430d8077086e 0x176c30987710692)))) (q (q (q (w 0x1400088330a06 0x16d2000c0090076 0x4024c5e90b62 0x60048005014a) (w 0xdc3d6865f0ad5 0x17a40058649075a 0x17e03b808700f6 0x1a600583a11069)) (q (w 0x66a02fc05f01bd 0x17ea049c037082a 0x25204ec5cf08fe 0x2a442db409584f6) (w 0x182c4d584da8143 0x441d740a38b3e 0x81411e818c8173 0xafc14087df022e))) (q (q (w 0x21c05580d70082 0x10600885e909aa 0x160c16580950f4d 0x384498893f01d6) (w 0x109c2cf80870082 0x2262020c0110bd2 0x1042da40958506 0x25436640418162)) (q (w 0x2d43f682c31596 0x24c06f40958b3e 0x46c01f806a8127 0x18e4191804e80d7) (w 0x37a027c2810512 0x191a035c0db00d6 0x2c63c482b905ae 0x167a06bc28700d1))))) (q (q (q (q (w 0x146c2cf40e789b6 0x3f6052845e81d7 0x167a07fc1210b3d 0x5642cf410782ca) (w 0x4860ca859e823f 0x167a092c19d0b3d 0x49c2cf413182c2 0x52e0bf8596824f)) (q (w 0x167a0a7c1910b3d 0x12c2cf4153831e 0x48e091859e8097 0x167a0acc1b90b3d) (w 0x55c2cf4161836a 0x59635d859e82af 0x167a0b6c17f0b31 0x1a8c2cf41778de6))) (q (q (w 0x636317859e8317 0x22820c7c8910b3d 0x21d42cf419182fe 0x656465859e8327) (w 0x167a0cdc8c90b3d 0x194c2cf419d91b2 0x68e428859e8343 0x167a0d7c6b10b3d)) (q (w 0x19fc2cf41b18cea 0x6d64ae859e8367 0x167a0dbc9590b3d 0x21a42cf41b993d6) (w 0x5d60ba859e837b 0x167a0e0c8e90b3d 0xefc2cf41c38e36 0x73e4e2859e839b)))) (q (q (q (w 0x167a0edc8fd0b3d 0x26842cf41e18ebe 0x7de432859e83c7 0x167a0ffc8550b3d) (w 0x14a42cf4201919a 0x83639c859e8417 0x167a107c2470b3d 0x256c2cf421b94ba)) (q (w 0x87e233859e843b 0x167a110c5230b3d 0x1ea42cf40cf819e 0x8b6232859e8447) (w 0x167a119c4430b3d 0x1e7c2cf4237922e 0x5560aa859e8473 0x137211dca670b3d))) (q (q (w 0x272c2cf423d82fe 0x9161ab859e8483 0x167a123c17f0c39 0x5fc17441c7838e) (w 0x4fe09f859e8493 0x167a126c3530b3d 0x5fc02040898112 0x24e049859e8083)) (q (w 0x252014c0290b3d 0x1acc2cf409582fe 0x5fe0bf82cc84bf 0x167a132c32d0b3d) (w 0x19c2cf416982d2 0x99e00885e880cf 0x9a60a5800315b5 0x13a136c077070d)))))) (q (q (q (q (q (w 0x3f40044273894a 0x141400440fd931e 0x2428180fc84f3 0xdd4141890684fb) (w 0xa1e21380e6850b 0x7b436781390229 0x6413e4139814e 0x133c0f6c01d0033)) (q (w 0x17c01b80d68513 0x6413e81f90182 0xeb4005809c80bf 0x15cc00c827d00be) (w 0x133c2de81cb0dde 0x93400189f080bf 0x6428184790512 0x1e241cc803a8183))) (q (q (w 0x93436886c70022 0x11da01dc0c104fa 0x64052800313e2 0xee00c85030076) (w 0xa22060c4790445 0x30606081cb8732 0x27614480f70139 0x2c34289c300bd)) (q (w 0x20c42fa405f84fa 0xaec02f82238bd2 0x19b401d80c10b92 0xee0e580c1031a) (w 0xa24060c4810c25 0x64281803b031b 0x20bc17d805e8077 0x9f414780d700a2)))) (q (q (q (w 0x172202fc0030032 0x140c001805f0446 0xe6423b405f8032 0x140c00c80a500be) (w 0x27604e805f8032 0x19b404483290e69 0xee02f803b023e 0x6401d85030319)) (q (w 0x141400c8503013a 0x1f6c309403b8032 0x8f42f484d500bf 0x7e400c80a501d6) (w 0x2044c27d0076 0x17204ec5bd0142 0x28613e803b084e 0x284030862906a9))) (q (q (w 0xec044809d05de 0x7ec2e7406184fa 0x27c400081ed0bf6 0x18613e808900c2) (w 0x22601d828704f9 0x18600c850500c1 0xd2c089827f1359 0xc17f896103b2)) (q (w 0x10404a409d884e 0x1ee454a82ef1262 0x27404489f1084e 0x7e413e803b0022) (w 0x140c00c850500c2 0x11ec3b140198032 0xd34028403b952e 0xeb40054041851e))))) (q (q (q (q (w 0xee01d80b880c3 0x22600c8a310331 0x15f41a6807b0fc5 0x40308051051e) (w 0x17a427f80fd0012 0x62ff808909aa 0x144147838d0af9 0x28c401d408980c2)) (q (w 0x613c80010032 0x200cc16d0039 0x197400e4001808a 0x29cc0048175003b) (w 0x25600085b48077 0x164a04ec23b0435 0x1bc02740a1923e 0xf6406880d30216))) (q (q (w 0xac01082bd0a62 0x243427640218566 0xeb410883830efe 0x1be49e822b0116) (w 0xb6c037810b0f6d 0xc0c45486c90676 0x17d405080210c4a 0x28d411c85c90bfe)) (q (w 0xc3ba809d033e 0x2401d81750852 0x19741304021812a 0x2405281750042) (w 0x101c04a40218096 0xec4054403b8042 0x8ac038805500ae 0x23c21081c70642)))) (q (q (q (w 0x6bc4e381570c56 0x10b444e8029067e 0x25401d804b024e 0x36a014c0090042) (w 0x1eac04b809b015e 0x8dc0ed88a9094e 0x8740e981150472 0x4a40ab808f0456)) (q (w 0x6bc4e3825f00ee 0x49c0018169067e 0x240148021012a 0x19c56740298096) (w 0x16d400880e30cda 0x9e401480210002 0x2941e14021808a 0x17a014c0210012))) (q (q (w 0xee0108009014a 0x9a4010405594e6 0x170c0d4813280af 0x12b406a405f8042) (w 0xc0c19d880b0ffe 0x19e05a80090c4a 0x19c02380f50ac9 0x17d405a82c90042)) (q (w 0x15c52885ff0006 0x11a202ac0550b92 0x18b43ad856512f6 0x6a409982bb04fe) (w 0x15e02a80210296 0x198401b862d0eb9 0x15402b85fb0be2 0x15601085c90006)))))))) (q (q (q (q (q (q (w 0x79c01f80d90101 0x170c2de85bb00b6 0x24052802105ca 0x17a402f80d6807f) (w 0x842e1803f0902 0x154217845d0012 0x342fa403f8006 0x3600480a50bfe)) (q (w 0x35c01b874f0b29 0x2400684cd0bd2 0x3601f800300aa 0x109c3b9877502e1) (w 0x2404a8055001a 0x141432b80090a0a 0x1c32a400d8012 0x54413a825b04ba))) (q (q (w 0x299451e84cb0352 0x340b680010076 0x22000c0290042 0x6940864007803a) (w 0x46436981870942 0x9cc15e8058803b 0x36a014c08b094a 0x74014857d00f2)) (q (w 0x6a40a88189006e 0x96c12e8a0f0aca 0x840d48a6104ea 0x183c304802102da) (w 0x1c00185c914a2 0x184c04a800d0002 0x2400c80208003 0x45c01b824a800f)))) (q (q (q (w 0x20042f4889d00d2 0x5b4004842d099a 0x3400080070042 0x664b18040800f) (w 0x4043818a4f1241 0xd2c1ac80bf01a6 0xcc43c401d8062 0x241548321060a)) (q (w 0x15941ec801d1566 0xe412c86b906d2 0x9d42fa85e9006e 0x17fc53080190312) (w 0x24052860f02a2 0xc01081a902da 0x3400080070b92 0x141432b82790c26))) (q (q (w 0x600485030012 0x41cc8095000a 0x24282865704f2 0x1611a8001808a) (w 0x2003c23f0001 0x197423540099266 0x660c78000801b 0x200ec1d50001)) (q (w 0x59c000402182ba 0xc605e80008053 0x2019c0bb0001 0x944000403b816e) (w 0x11612a8000807f 0x202ac2570001 0x4c4000405783ae 0x17e131800080b3))))) (q (q (q (q (w 0x2033c1650001 0x1e2c00040698316 0x1c6439800080df 0x203cc1950001) (w 0x33400040818342 0x2560d180008117 0x204bc9450001 0x1d34000409b929e)) (q (w 0x2864a38000813b 0x2052c1f30001 0x6e400040a9836a 0x2d60e78000815f) (w 0x205bc7410001 0x1c8c00040b98fba 0x2f60f180008177 0x205fc1f70001))) (q (q (w 0x217400040cd83fe 0x34e0e8800081a3 0x206bc20d0001 0x10ec00040eb841e) (w 0x3f610f800081eb 0x2080c2130001 0x1b14000410b8666 0x44e5718000821b)) (q (w 0x208cc1450001 0x8b4000411f92a2 0x4c639880008253 0x2099c2330001) (w 0x554000414590c2 0x5564a5800082a3 0x20aec2530001 0x1bd400041658562)))) (q (q (q (w 0x5a6120800082cf 0x20b1c1630001 0x116c000412d825a 0x326064800082e3) (w 0x1aa000c16f0001 0x5dc08a4005800a 0x22e0a2808b00d7 0x161a0b7c0090019)) (q (w 0x16942c341758cce 0x32e01b80ca82ef 0x186c08a82a5045d 0x1ffc140805f018a) (w 0x1c5404686ab03d2 0xd2402289490132 0x223c0d582c10062 0x1640b780090852))) (q (q (w 0x1e8406582048133 0x96436e40cb810e 0x2404c817682df 0x7240b780ca82ef) (w 0x16d42eb87b3008a 0x2642f485a502ee 0x164a04cc00900b2 0x195c04c40cb8066)) (q (w 0x13bc02b85d68133 0x35e02b80d682df 0x3fe11480ff01e9 0x264004816f0b0d) (w 0x26604c80d714e6 0x1a5c1c7815b0c0d 0x35e33385e901f6 0x2427787490f09)))))) (q (q (q (q (q (w 0x96436e80ea81f7 0x15ca075c03f00aa 0x102406b82a70272 0xa041fb849d018a) (w 0xcf41a382c5078e 0x17a4048806f07aa 0x186400381c1004e 0x1e439a81e10276)) (q (w 0x33c08a81210336 0x2407d80eb003a 0x1e604c815100b2 0x172c56781cd0cd9) (w 0x26203cc09900f2 0x17203cc0790a06 0xc408380bb0856 0x181412781e480bb))) (q (q (w 0x17428182e501a6 0xba062c09900f2 0x1740b786010a06 0x15c05284c081af) (w 0x17421480d70a06 0x17603c8099018a 0x172017c16f005d 0x86408c405d8062)) (q (w 0x26609685e880f3 0x1592052c02302d1 0x2fc12c885905a2 0x316052861302c6) (w 0x3140ef85e702f5 0x17fc07b805d000e 0x16d403c8618818b 0x19b203cc0c50a06)))) (q (q (q (w 0x3140838079005a 0x180402e81ee80f3 0x140c3338079000e 0x10ac0734079818a) (w 0x2ec0e18508818b 0x31603c8107018a 0x314127812b12e1 0x35e302807900ba)) (q (w 0x274320871f016d 0x31421480d700ae 0xca4057409d80f2 0x19744ed80f8815f) (w 0x274281842b01ce 0x89407a405d80ba 0x3fc0ab814f022a 0x1e402e8000813b))) (q (q (w 0xf841a383d280bb 0x220c087820080f3 0x9c1ea83e504d6 0x16402a81450116) (w 0x4a204ac05d012a 0x174006842b0a0e 0x5d2006c05d0a0e 0x41c04a85e7020e)) (q (w 0x35e38f84ae818b 0x39e2f487a10b69 0x31602e85070189 0xa4c049826d01cd) (w 0x1c0d8847904f6 0x72433382450b6a 0x4a42558163006e 0x24e00680c500aa))))) (q (q (q (q (w 0xe9c08186890839 0x26400a888b011a 0x54c44182210b6a 0x58c09484ab0126) (w 0x11402a809500ba 0x7ba006c00d018a 0x199c00680158cba 0x3602e8507012a)) (q (w 0x24e0a0813b0241 0x26613281590229 0x32062c0310019 0x35c01f400d814a) (w 0x180406281ee807f 0x363338007001a 0x2642aa80ed0ac9 0x184c10281170242))) (q (q (w 0x41c2da82670c12 0xdc28380870392 0x58c0668145000e 0x16d4133866700ba) (w 0xfd204cc107001a 0x3404c80a58076 0x199c04a81ee8133 0x25604c80070c02)) (q (w 0x2541fa803303dd 0x3404c80070c02 0x1e02e85050cce 0x58c05d842b0dd1) (w 0x2006c107000e 0x3400386e50856 0x360b789708003 0x2560ac8161012d)))) (q (q (q (w 0x432e802f000d 0x15c320803e805f 0x42148007005e 0x141402e850700b2) (w 0x16402a400180ba 0x214c0f885b4800f 0x1d40488419055a 0x1e437f83d507c6)) (q (w 0x5940e481ef0a12 0x17c3678007003a 0x19c051808b004e 0x16402281730002) (w 0x1b2017ca3b0032 0xbc08a8193033e 0x6430c8007003a 0xce2017c00100b2))) (q (q (w 0x5640a1854b0e4a 0x64c0ce80930442 0xfd402f81150246 0x11401780e30022) (w 0x1c02c8019003a 0xe4c1b940078002 0xcf435583310ade 0xf5c1ea85e90122)) (w 0xec2310382 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1884206),(1,1794255),(2,35667518000181367774904342),(3,1117024661198290990),(4,15772467419),(5,127008090284239),(6,128655142338670),(7,1080987069898670224),(8,1761313),(9,1116992772810154017),(10,1080992568866193526),(12,100065893834798),(14,185596095366857940380964523955456908528963228892282926),(15,1058472920454709362),(16,15772000427),(20,1925291),(22,132502560841774),(24,1794203),(25,14698127515),(26,118207567044679),(29,1286299),(30,43433863675930),(32,1121523315238363278),(34,12617859226),(36,117659958984814),(37,13892706350),(38,14429413491),(39,968390482010407065),(40,1121523315238363340),(41,68009715026031669142495374),(42,11946770586),(43,12282388594),(44,1400878),(45,62125561348110),(47,12684992669),(48,1121523315238363289),(49,13825335343),(50,9597018137),(51,13892976686),(52,129758144315438),(53,810742502336348206),(55,14698561738),(56,136904365744242),(57,128650578870327),(64,129203757498414),(66,62127708954656),(68,1121523315238363191),(69,93468824289326),(74,824257149978943534),(77,824252201572737178),(78,1121496924005982254),(79,554643082094058880492690997270),(80,13624639658),(81,1080977167917899822),(82,1269793),(84,101716369686574),(86,986372988440338455),(87,113811064496174),(88,8523382168583600185458),(89,4353895502947090292758),(90,12617752622),(91,12617965682),(92,15772434634),(93,100616723710066),(94,129207784407086),(95,129205233991726),(96,16107036719),(97,1040449725315358735),(99,132503030833198),(100,16108052706),(101,14698111004),(102,129204562903086),(103,132503232192558),(104,12684951709),(105,12281856078),(106,7933054828629254611086),(109,2147696662),(110,2147696654),(111,2147663886),(112,1745010702),(114,67078128787503),(120,531478088451285017),(122,136901547188390),(126,8892154900677513232430),(127,136901479964718),(128,100615649935474),(130,1121523314097201198),(131,15771983918),(133,15033655389),(134,132506923581613),(136,16643973235),(137,100617461899414),(142,8375353290849712988198),(143,12617859215),(144,96768433111086),(146,93469629595694),(147,127005875298350),(148,131957167767598),(151,8265069148673967251488),(152,136904835522726),(153,1040432131183296558),(154,48384350765111),(155,69823103674332736397721623),(158,1058472921126355058),(159,833264898251276334),(161,127006882013353),(162,12148097178),(163,132503366205497),(164,4095424908183696777238),(165,131956831281199),(170,1058466873409642653),(174,693602175464955937),(175,5030631855493097577074793208209440),(176,97318390079534),(178,1080993118688264238),(179,100616723734642),(181,8892371075658583056529),(182,131957099716655),(184,131957167808626),(190,936862535234355222),(191,72846414640361885812514831),(200,8523413693780991590447),(203,1085485721925050566),(205,96768433020974),(206,101716235460654),(213,1117016967100424306),(214,16643465271),(217,1044962122311065646),(219,9150666051479267631150),(221,614090803668783572938941390880),(222,113813011087406),(226,14765744338),(237,1121523315976249390),(238,8855450579103713075224),(239,15436529783),(242,128650780237934),(245,972895731307823218),(247,128657491148910),(250,1974305),(253,4390834039735166820384),(254,535958595448340503),(259,1040449725315358862),(260,74961665921288879140044856),(261,1085494515199189038),(270,1040432681274720302),(272,113810863341614),(275,128658296488054),(286,71032915266509249379713071),(289,36574212396444478840692774),(291,8855450585151161884719),(292,72544035498868365467181078),(307,704545),(313,7933032308978427805810),(322,571996609173800229522423275542),(330,797197610338533390),(335,1245217),(343,113252852039706),(352,1121520566727778418),(355,1053955570690605103),(360,9731956782),(377,495439944778072078),(379,3948013107173992554522),(382,1080992567254794358),(394,542281209981985938386473836576),(395,113811735363694),(404,113809185431598),(405,132505379938449),(417,1035945574254198894),(418,118211795902578),(420,120410953375858),(430,1058472920589369458),(432,513468638280433670),(437,31133049836269347289702414),(443,531472590289027094),(457,1117015867252736089),(461,8855364939788535062560),(475,16711385121),(476,72846451578895381797847064),(495,481938492550144029),(503,72544072590571531473723507),(505,69820004526785198222139414),(506,1277985),(509,118205419774062),(510,3154296849),(512,644071375254192175),(513,1053962173397303322),(517,131953543487632),(522,752166012648308758),(531,129208120270962),(533,15436898419),(534,15705333875),(555,8154429267762761384050),(556,981902929555538035),(561,72543150055152829489078304),(593,65890958706039259677777970),(594,968391028141899890),(595,134705409581170),(596,10402136078),(597,124808731189362),(601,124258908258418),(606,9150643533480057020530),(607,1080987069696835665),(627,1080990919330308294),(631,15704481907),(646,8265127745504016564378),(654,508960090381475872),(662,47832447057946),(677,10201727009),(695,117659959230487),(714,8523377664983972364403),(722,126458199982199),(741,15033630753),(747,15704932475),(752,14362271859),(755,15705260155),(787,3758481425),(790,1058459725644046478),(796,119311441690777),(810,62126165450784),(811,1835041),(818,136353804632183),(819,136354878374007),(837,16643973207),(839,1117005969500332110),(841,14362787959),(844,1117015865104793657),(851,1062978720179241074),(854,13960339654),(862,66524480462880),(865,1053965465556877359),(867,131957301846188),(868,1080987070167130256),(870,43985767284783),(877,1117021357562339383),(880,136349642858551),(886,66524144861216),(891,927789355685503008),(892,131951059410991),(897,13960339611),(899,1085496716369961130),(900,806209208243904534),(906,120410617782426),(910,3691192334),(914,119311374598343),(915,391843407506751510),(918,1017933926604423282),(921,819734300642893839),(925,124807925784691),(930,119854485659731),(935,10133700622),(940,13824811023),(950,100617193595030),(955,8560329705974331457736),(963,8855446028775244292129),(966,30238717452302),(972,62126098341913),(984,47832514355238),(991,1121523315976626377),(1008,508960090113040416),(1015,534854176828936409132123234440),(1022,1085496717980852429),(1023,136903762043084),(1025,123147450007574),(1033,9003029041347177382002),(1039,1121520566459342962),(1043,8855495615104014434446),(1063,1117006520397512823),(1065,136351656902713),(1071,62126433886240),(1083,14362304627),(1085,752161614132011022),(1089,103915862761628),(1101,131957301944492),(1102,1040455773166624934),(1106,1085496716839960746),(1107,508936997617008665),(1109,9150634525731381903510),(1112,508967234186854414),(1119,508967234186821646),(1130,1058473471284396146),(1135,8855446014477432381472),(1136,594281949282553230758308069472),(1142,123159933321309),(1143,972895731106365592),(1147,1085496716705767622),(1155,1040455772025569327),(1160,8265105228602035347534),(1164,109412682432649),(1165,129206643695786),(1169,1058466322848104590),(1181,8634098664021563957402),(1203,8486430115490425069607),(1204,128658296397871),(1206,126456051392551),(1208,8188248174),(1216,43433863675926),(1224,126454038577185),(1226,7895755965930320650266),(1229,10200997911),(1260,1035941176207663182),(1261,14630740083),(1262,126457662529583),(1272,131955220668463),(1275,55313890766013748052492302),(1277,981902378725490711),(1280,6510018608),(1281,131945153814560),(1282,1116992771334234222),(1291,1080992565644091446),(1295,1117005969499996217),(1296,119854485848151),(1297,126456051982451),(1301,8302025743848803926161),(1309,16644489335),(1315,1117024661198004336),(1316,1035927980054863896),(1324,117651435421710),(1335,549502384041549871),(1337,15436013683),(1341,119310837670039),(1353,83018429882400),(1358,136351656050720),(1361,55312414747264123628871694),(1364,1058472370632253585),(1374,15435948079),(1380,53332488618016),(1388,1116954833686224928),(1390,136355616964791),(1402,113252852039702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2563613 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x168c2d383df0b51 0x9c00e86bd0b5a 0xfd42c9802d00ce 0x18640bc805f0d4e) (w 0x22c12c8115019e 0x1641058045028a 0x400380190a0e 0x88439d8306800f)) (q (w 0x7605e811f0142 0x66c0b98023104d 0x7244ed84a2805b 0x1640cd8006805f) (w 0xfc0cf8a9c807f 0xfc0528006807f 0x107407180de800f 0x1a428486c71136))) (q (q (w 0x50c03b8a7b004e 0x1140b981150eda 0x48404a840b006e 0x20408381330442) (w 0x1c09381b7085a 0x10b404080230002 0x400381b7024e 0x15c02c8132807f)) (q (w 0xfe0008007007e 0x3f406380a90439 0xfc09380590242 0x168a003c001000e) (w 0xfe2d785a90a3a 0x13bc17e84cf0b69 0x16541f7808c80af 0x19e2968a1680bb)))) (q (q (q (w 0x6402c802d0039 0x19c51085e8803b 0x74216805d0bd2 0x6405580010062) (w 0x20439d8458803b 0x36c03b80dd006e 0x26544fd402d8156 0x276c05580db005a)) (q (w 0x15c28288ed0252 0x6400e80310076 0xca4035401d800e 0xec1db402d815e) (w 0x66003801d0032 0x1c943ff845705c5 0x114c0ce84a709da 0x34423a81db020a))) (q (q (w 0x6c013804500be 0x12c28282d1001e 0x76000808b00aa 0xe0414084ab0f7d) (w 0xee3ff800103d6 0x10f4146881f0501 0x422b82e30076 0x15bc04f89108077)) (q (w 0x139c27480a7026a 0xfc1488777002e 0x143419e83d904f6 0x17a449d806f07aa) (w 0xbf426a803e802f 0x24400b85e711da 0x5e4090803b0bd2 0x4241358883021e))))) (q (q (q (q (w 0x9c00d800f003a 0x1c282804b05a2 0x22c022805502ca 0x3e00c800100b2) (w 0x2d200bc02300d5 0x8c020401b80be 0x1fbc2b78802803b 0x246440984e109c6)) (q (w 0x1c0c0de86c9087a 0x7411080310056 0x5c087801b0212 0x640038505005a) (w 0x16400780ab0002 0x42c56488e08037 0x66c0b084bf0062 0x5940038505002e))) (q (q (w 0x28c02c800f0002 0x141432b80190036 0x1640a2400f800e 0xc1c2014017801e) (w 0x8c0858125087a 0x141402c80310056 0x5c05580710002 0x640b28007001e)) (q (w 0x3e00385030002 0x33405f809b1105 0x10b409881b2802f 0x2ec07f8121002e) (w 0x3d4112813f013a 0x3c0008007024e 0x3d4112813f0046 0x40078127000e)))) (q (q (q (w 0x1592003cabd0003 0x3e01b8305064e 0x1e511800712e1 0x17a400bc0030ded) (w 0x400389db009a 0x4dc06d40078b6a 0x6e0c082028033 0x1b8450281850405)) (q (w 0x2604000401d899e 0x296426783fa8047 0x43ac800100c6 0xae1638000804f) (w 0x184a016c04d10ed 0xc6016800114de 0x402082070039 0x7601b8007004e))) (q (q (w 0x2a01dc00313b5 0x21c2f4828f0772 0x9c01880df00f6 0x1d141bb403f800e) (w 0x248c00e82830bd2 0x6405580d9001e 0x9c018803b099e 0xfc01c8037000e)) (q (w 0x1b6c500400f8002 0x6624381830d86 0x17a404380df00e6 0x421685030322) (w 0x9c00780310a0e 0xd2003c5b5000e 0x26043f086cd00ee 0x2a8c4c0400f861a)))))) (q (q (q (q (q (w 0x10ac064401d8086 0x6a44f8801c804f 0x184c00080070bb6 0xc63a789f6803b) (w 0x39201ac5030039 0x854104403b809a 0x127422384390422 0x1c1c15982f30612)) (q (w 0x454010810d08de 0x1f42be816b0226 0x69c2b2898100ee 0x17a4021848d033e) (w 0xc430c80010076 0x7940008043091a 0x1234003801d006a 0x141c01a81110002))) (q (q (w 0x1a010c5db003a 0x8401a801d15ba 0x1ab4012891a803b 0x74147804100a2) (w 0xc5c26685e9004e 0x86003801d0a06 0x9600383170039 0x9e000887b1139)) (q (w 0xc600081a90061 0x10401380470df1 0x133400080310bc6 0x1042f04027885a) (w 0x840128027006e 0x29cc2818007003a 0x3040004021804a 0x2e2010c5030042)))) (q (q (q (w 0x44418b40258592 0x1e00e8021000e 0x1a010c42b0049 0x1ab2013c0010182) (w 0xa3c1648029114a 0x74010801d004e 0x400384870c1e 0x1c0c01780548043)) (q (w 0x94234841f0926 0x17a400182c90052 0x84013800709fe 0x1c243860f003a) (w 0x288413340078002 0x13340168970803b 0x44f8800704ce 0x9e0fa80068043))) (q (q (w 0xb600180218042 0x99c26687870001 0xbe01689db000e 0x7424080ef03b9) (w 0x1c010802d0002 0x7a003c027005e 0x109c142401d811a 0x19942f480070002)) (q (w 0x9e32a84628043 0x402016c6550001 0x260406e80770156 0x10c00380d30002) (w 0xbe00380d30002 0x168a013c0270bd1 0x9c011856d042e 0x1c00e856f0002))))) (q (q (q (q (w 0x82013c5030b96 0x742b780270726 0x8c1cd4021800e 0xd7451540238002) (w 0xcc1f281550e5a 0x109c07183f50a96 0x8a013c007027a 0x141442980270a0e)) (q (w 0x1c00e856f0042 0x184c2e5802c803b 0x15f410b85b48043 0x266c2da40218042) (w 0xb60008981004f 0x259c4ec807b0405 0x4016856d0b46 0x742e58021028e))) (q (q (w 0xc600285d08043 0x17444ec899b0009 0x4003802d0b46 0x2cc4c84035803a) (w 0x15bc2d2850510a6 0x8401a80110b6a 0xba00ec001003a 0x72010c01d0b96)) (q (w 0x22c42bc4035805e 0x34c246804301de 0x1c0b3814d0002 0x84283803507ea) (w 0x229c309401d803a 0xb42ed40218002 0xd65018000805b 0xbc016c29f0059)))) (q (q (q (w 0x96405b403b8b96 0x44283861310be 0xec01680070002 0x1c04781008077) (w 0x34c01e8000807f 0xbdc2b8403d800e 0x3bc07480cb0aee 0x34c000803d04ce)) (q (w 0xec01f80ab000e 0x5c200ec01d005a 0xb2c05c402d800e 0x9201dc007084e) (w 0x214c01a403d884e 0x1c00e82e501a6 0x34c04485b4806b 0xfe00e800705ca))) (q (q (w 0x15f2020c0030039 0x3c42d440218042 0x4f401085690b4e 0xfc02086930bd2) (w 0x1c00e82e501a6 0x840b681ee8043 0x401f80410d26 0x1c00e82e501a6)) (q (w 0x142ba40218a06 0x16d400380010f32 0x3541a288ee807f 0x1574022c62d0ffe) (w 0x134c38e83fd006e 0xb940698a490002 0xdc0224047800e 0x41fe80df0aa2))))))) (q (q (q (q (q (q (w 0x12e00382e501a6 0x401b80450e65 0x11600382e501a6 0x34c01f80470095) (w 0x16a023c00705ca 0x11c000899b008a 0x1160108613003a 0x16bc2bc82170491)) (q (w 0x42b785a5007e 0x560ef8014807f 0x1c00e82e501a6 0xb94069803f008a) (w 0x1040108007003a 0xfcc30c40218a06 0x1c01e801c807f 0xd2020c04103de))) (q (q (w 0x19418240358042 0x13242bd8563064e 0x1544193817c808b 0x213c1fe8035008a) (w 0x1c17280d30002 0x34c013801d0042 0xd600e800705ca 0x15dc2d6817f0f19)) (q (w 0xb94069823d051e 0x1160008487000e 0x121c2bb81490b59 0x57c022856f007a) (w 0xd402084fd0902 0xb9406980210002 0x182201ac007003a 0x199c000803d800a)))) (q (q (q (w 0x10600382e501a6 0x34c01080350b6a 0x9c003801d05ca 0x1c00e82e501a6) (w 0x179c113401d853e 0x1c4c080308043 0x260450f40278002 0x237a011c0010046)) (q (w 0x21c01340318d32 0xec00440278bd2 0xd604285da8013 0x184c000800f0bb5) (w 0x3e0008613025e 0x1201dc8bf0001 0x1594316827300ee 0x182401d80370072))) (q (q (w 0x74003800112da 0x16d430980010296 0xf2007c02d001e 0x21c01bc001000e) (w 0x3c01cc5e90b6a 0x3e01681df005a 0x12011c0870045 0x3a002c5e9010e)) (q (w 0xb6281800f805e 0x724227841511a9 0xdfc25e84b3022a 0x400f8077120e) (w 0xee0038427021a 0x401d86f70bd1 0xee2da802d001e 0x19943478a93003d))))) (q (q (q (q (w 0x1c01680010076 0x7e0038427004a 0xe1414183610869 0x74012c45d0c72) (w 0x111c121403b800e 0x1c01d846d093a 0x7433380248077 0x6fc01d4025800e)) (q (w 0xcac041807f0c12 0x199c4c08077094a 0x189c2b28007003a 0xee000896d0432) (w 0x423682950939 0xcac01d88ab004a 0x1dc03f8083094a 0x189c02189810aca))) (q (q (w 0x1c4b686090bb6 0x277430c8219003a 0x3c2da80270002 0x96016801f0cce) (w 0x1ff447b82830239 0x4020807704e6 0x16d43048007003a 0x3c333800112da)) (q (w 0xe4012802d003e 0xbc016801f0cce 0x184a00fc505001f 0x4012c50715b2) (w 0xbc2da801f001e 0x59a00fc657001f 0x7a013c0070052 0x2ac0ae40298a0a)))) (q (q (q (w 0x10c0d480e104e2 0x181c2e886030432 0x4f40008267010e 0x7c28380290012) (w 0x1c1fa80270b6a 0x10c1b5402d801e 0x90a01cc11b04ce 0xe42ec85d50892)) (q (w 0x4123802d0236 0x7c28380290012 0x1c1fa80270b6a 0x2aa42ae402d801e) (w 0x3cc003813d0022 0x9bc20080528023 0x4408d87b10026 0x16d40008009005a))) (q (q (w 0x38c013801f04ce 0xa400e800f07ea 0x3e18a80008013 0x1841a486130bb6) (w 0x40b6801d000e 0x17a400b80008023 0x4628185ff0022 0x71403782d307ed)) (q (w 0x4e00382c10692 0x1c27d8609000a 0x1600880010852 0x10a400280130685) (w 0x16008800112d2 0xd2438a804f15e9 0x10a41608001003a 0x169401b4013800e)))))) (q (q (q (q (w 0x1401980ad0026 0x16d40048011000e 0x18401a8612800b 0x5b40248001003a) (w 0x1400485e70002 0x2400280150a06 0x460fe80de800b 0x287a002c5030009)) (q (w 0x6a400782770006 0x1c00086130692 0x17a40018022801f 0xc4000816d001e) (w 0x30c008400f8002 0x291c0fd81a90d1e 0x3c0dd89710cca 0x40b68005003a))) (q (q (w 0x1bb2007c5b50012 0x37c2ec8a1f0036 0x644b840119302 0x2b2009c08701be) (w 0x2ac15740158952 0x140038011015a 0x544c040178002 0x400b868f0086)) (q (w 0x18e200ac007000a 0x1c00a800b0162 0x440004015803a 0x17a433280870006) (w 0xe2da8005002a 0x2400185e70055 0xa3c1d181968023 0x3c00e80110016)))) (q (q (q (w 0x4a005c0051476 0x400585e90cca 0x2400185e7000a 0x6b438440038b6a) (w 0x25a44b880870bae 0x6ac2f485b50002 0x199c0048429000e 0x82005c0050006)) (q (w 0x1400186670012 0xe32b802f0016 0xc00085050049 0x141400140058b6a) (w 0x1c0d6803e8017 0x16d413384d512e2 0xc002850702da 0x21c00580090002))) (q (q (w 0x2e00282670b6a 0x18240e4811b0e4d 0x21c00480010bae 0x2c00282670b6a) (w 0x5b42da84d512e2 0x99c00480030a0e 0xbc002c001000a 0x1234004800c8017)) (w 0x4003800501a6 0x141400582670d16 0x6 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h62 h69 h79 h95 h96 h126 h128 h184
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u184 Z3826 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2563613 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R Z1364 u31 31) u155 155),(R u63 Z2394 63),Z4153⟩,⟨(R u15 Z525 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2815 63),(R u15 Z525 15)⟩,⟨Z814,(R Z2006 u111 111),(R (R (R u63 (R Z3247 u31 31) 63) u64 64) u191 191),Z814⟩,⟨Z1135,(R (R Z2217 u111 111) u123 123),Z3945,Z1135⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),(R u32 Z1413 32),Z2499,(R u69 (R u65 Z227 65) 69)⟩,⟨Z613,(R u98 Z1827 98),(R Z2934 u185 185),Z613⟩,⟨Z948,Z2044,Z3495,Z948⟩,⟨(R u32 Z1184 32),Z2252,Z4034,(R u32 Z1184 32)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1470 u31 31) u157 157),(R (R Z2642 u119 119) u123 123),(R u15 Z318 15)⟩,⟨Z701,(R u69 Z1887 69),(R (R Z3017 u114 114) u126 126),Z701⟩,⟨(R u82 Z1008 82),(R Z2088 u33 33),Z3773,(R u82 Z1008 82)⟩,⟨(R Z1230 u96 96),Z2285,Z4060,(R Z1230 u96 96)⟩⟩,⟨⟨Z404,Z1532,Z2745,Z404⟩,⟨(R (R (R u15 Z750 15) u31 31) u143 143),(R u98 Z1950 98),(R u128 Z3109 128),(R (R (R u15 Z750 15) u31 31) u143 143)⟩,⟨(R u69 Z1063 69),(R u98 Z2160 98),Z3914,(R u69 Z1063 69)⟩,⟨(R u18 Z1299 18),Z2356,Z4118,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1375,(R u63 (R u15 Z2401 15) 63),(R (R Z4157 u62 62) u126 126)⟩,⟨Z536,Z1777,(R u63 Z2823 63),Z536⟩,⟨(R (R Z827 u79 79) u96 96),Z2011,(R u128 (R (R Z3316 u96 96) u126 126) 128),(R (R Z827 u79 79) u96 96)⟩,⟨(R (R Z1153 u31 31) u151 151),Z2223,Z3952,(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1429,(R (R (R Z2537 u81 81) u97 97) u114 114),(R u69 (R u65 Z237 65) 69)⟩,⟨Z617,(R u98 Z1837 98),Z2948,Z617⟩,⟨(R (R Z964 u67 67) u81 81),Z2052,Z3546,(R (R Z964 u67 67) u81 81)⟩,⟨(R u32 Z1191 32),Z2257,Z4041,(R u32 Z1191 32)⟩⟩,⟨⟨Z336,Z1479,Z2652,Z336⟩,⟨Z717,(R u69 Z1894 69),(R u63 Z3025 63),Z717⟩,⟨(R u82 Z1012 82),Z2102,Z3868,(R u82 Z1012 82)⟩,⟨Z1235,(R Z2302 u173 173),(R (R Z4064 u62 62) u126 126),Z1235⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1550 u96 96) u126 126),(R (R Z2750 u119 119) u125 125),(R u1 Z421 1)⟩,⟨(R u32 (R u15 Z780 15) 32),Z1962,(R u128 Z3115 128),(R u32 (R u15 Z780 15) 32)⟩,⟨(R Z1071 u81 81),Z2174,Z3923,(R Z1071 u81 81)⟩,⟨(R u82 Z1323 82),Z2364,(R (R Z4123 u62 62) u126 126),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1392 u95 95) u123 123),(R (R Z2459 u64 64) u176 176),Z4163⟩,⟨(R (R (R Z564 u67 67) u73 73) u79 79),(R (R Z1794 u67 67) u97 97),Z2869,(R (R (R Z564 u67 67) u73 73) u79 79)⟩,⟨(R u82 Z907 82),Z2021,Z3325,(R u82 Z907 82)⟩,⟨Z1167,Z2230,Z3959,Z1167⟩⟩,⟨⟨(R u69 Z275 69),(R Z1442 u96 96),(R Z2615 u179 179),(R u69 Z275 69)⟩,⟨(R u15 Z630 15),Z1850,(R (R Z2961 u123 123) u125 125),(R u15 Z630 15)⟩,⟨(R u18 Z971 18),Z2057,Z3633,(R u18 Z971 18)⟩,⟨(R u32 Z1202 32),Z2265,Z4047,(R u32 Z1202 32)⟩⟩,⟨⟨(R Z378 u136 136),(R (R Z1495 u95 95) u125 125),Z2681,(R Z378 u136 136)⟩,⟨Z721,(R u98 Z1932 98),(R u63 Z3035 63),Z721⟩,⟨Z1038,(R (R Z2116 u73 73) u97 97),Z3901,Z1038⟩,⟨Z1262,(R Z2324 u111 111),Z4108,Z1262⟩⟩,⟨⟨Z501,(R (R (R u32 (R Z1628 u31 31) 32) u64 64) u160 160),Z2795,Z501⟩,⟨(R u15 Z784 15),(R Z1979 u167 167),(R u63 Z3136 63),(R u15 Z784 15)⟩,⟨(R u82 Z1109 82),(R Z2191 u171 171),Z3930,(R u82 Z1109 82)⟩,⟨(R u82 Z1331 82),(R Z2378 u126 126),Z4129,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u32 Z1401 32),(R u128 Z2477 128),(R (R Z4167 u62 62) u126 126)⟩,⟨Z596,(R u34 Z1800 34),(R u128 Z2903 128),Z596⟩,⟨Z924,Z2040,Z3424,Z924⟩,⟨(R (R Z1179 u95 95) u119 119),Z2241,Z4029,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z308 15),Z1456,Z2624,(R u15 Z308 15)⟩,⟨(R u69 Z653 69),Z1880,Z2994,(R u69 Z653 69)⟩,⟨(R u82 Z998 82),Z2062,Z3670,(R u82 Z998 82)⟩,⟨Z1214,Z2270,Z4054,Z1214⟩⟩,⟨⟨Z400,Z1500,(R Z2697 u114 114),Z400⟩,⟨(R u15 Z735 15),(R u98 Z1943 98),Z3081,(R u15 Z735 15)⟩,⟨Z1053,(R u98 Z2152 98),Z3908,Z1053⟩,⟨(R (R Z1282 u73 73) u81 81),Z2329,Z4112,(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R u15 Z513 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2805 u114 114) u126 126),(R u15 Z513 15)⟩,⟨(R u32 Z791 32),Z1985,(R u63 Z3140 63),(R u32 Z791 32)⟩,⟨(R u82 Z1120 82),Z2198,Z3936,(R u82 Z1120 82)⟩,⟨Z1341,(R u63 Z2385 63),Z4136,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z1366 u31 31) u155 155),(R u63 Z2396 63),Z4154⟩,⟨(R u15 Z529 15),Z1746,(R u63 Z2817 63),(R u15 Z529 15)⟩,⟨Z816,(R (R Z2008 u111 111) u119 119),(R u128 (R u127 Z3295 127) 128),Z816⟩,⟨Z1139,(R (R Z2219 u111 111) u123 123),Z3949,Z1139⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),Z1423,(R (R (R Z2511 u17 17) u33 33) u50 50),(R u69 (R u65 Z231 65) 69)⟩,⟨Z614,(R u98 Z1828 98),(R Z2938 u185 185),Z614⟩,⟨Z950,Z2045,Z3496,Z950⟩,⟨(R u32 Z1187 32),Z2253,Z4038,(R u32 Z1187 32)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1471 u31 31) u157 157),(R (R Z2645 u119 119) u123 123),(R u15 Z320 15)⟩,⟨Z707,(R u69 Z1888 69),(R u63 Z3019 63),Z707⟩,⟨(R u82 Z1009 82),Z2091,Z3774,(R u82 Z1009 82)⟩,⟨(R Z1232 u96 96),(R Z2297 u173 173),Z4061,(R Z1232 u96 96)⟩⟩,⟨⟨Z405,Z1534,(R (R Z2747 u119 119) u125 125),Z405⟩,⟨Z777,Z1955,(R u128 Z3110 128),Z777⟩,⟨Z1064,(R u98 Z2161 98),Z3916,Z1064⟩,⟨(R u82 Z1316 82),Z2357,Z4120,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1381,(R u63 (R u15 Z2402 15) 63),Z4158⟩,⟨Z548,Z1778,(R u63 Z2824 63),Z548⟩,⟨(R (R Z828 u79 79) u96 96),Z2016,Z3317,(R (R Z828 u79 79) u96 96)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2224,Z3955,(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1430,(R (R (R Z2538 u81 81) u97 97) u114 114),(R u69 (R u65 Z238 65) 69)⟩,⟨Z618,(R u98 Z1839 98),Z2958,Z618⟩,⟨(R (R Z966 u67 67) u81 81),Z2053,Z3560,(R (R Z966 u67 67) u81 81)⟩,⟨Z1192,Z2258,Z4044,Z1192⟩⟩,⟨⟨(R u69 Z342 69),Z1481,Z2678,(R u69 Z342 69)⟩,⟨Z718,(R u69 Z1898 69),(R u63 Z3029 63),Z718⟩,⟨Z1021,(R (R Z2112 u73 73) u97 97),Z3895,Z1021⟩,⟨Z1248,Z2307,Z4103,Z1248⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1552 u96 96) u126 126),(R (R Z2752 u119 119) u125 125),(R u1 Z423 1)⟩,⟨(R u15 Z781 15),Z1965,Z3117,(R u15 Z781 15)⟩,⟨(R u18 Z1081 18),Z2179,Z3924,(R u18 Z1081 18)⟩,⟨(R u82 Z1325 82),Z2368,Z4124,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1393 u95 95) u123 123),(R (R Z2460 u64 64) u176 176),(R (R Z4164 u62 62) u126 126)⟩,⟨Z574,(R (R Z1795 u67 67) u97 97),(R u128 Z2899 128),Z574⟩,⟨(R u82 Z910 82),Z2028,Z3327,(R u82 Z910 82)⟩,⟨(R Z1176 u95 95),Z2233,(R (R Z3960 u62 62) u126 126),(R Z1176 u95 95)⟩⟩,⟨⟨(R u69 Z277 69),(R Z1446 u96 96),(R Z2616 u179 179),(R u69 Z277 69)⟩,⟨(R u15 Z631 15),Z1852,(R (R Z2964 u123 123) u125 125),(R u15 Z631 15)⟩,⟨(R u18 Z972 18),Z2058,Z3641,(R u18 Z972 18)⟩,⟨Z1205,Z2267,Z4048,Z1205⟩⟩,⟨⟨Z392,(R (R Z1496 u95 95) u125 125),Z2682,Z392⟩,⟨Z722,(R u98 Z1936 98),(R u63 Z3036 63),Z722⟩,⟨(R (R Z1046 u5 5) u17 17),(R u98 Z2145 98),Z3902,(R (R Z1046 u5 5) u17 17)⟩,⟨Z1265,(R (R Z2325 u111 111) u125 125),Z4109,Z1265⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R (R u32 (R Z1629 u31 31) 32) u64 64) u160 160),(R (R Z2800 u114 114) u126 126),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 (R u15 Z785 15) 32),(R Z1982 u167 167),(R u63 Z3137 63),(R u32 (R u15 Z785 15) 32)⟩,⟨(R u82 Z1113 82),(R Z2193 u171 171),Z3931,(R u82 Z1113 82)⟩,⟨(R u82 Z1332 82),(R Z2379 u126 126),Z4131,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1404,(R u128 Z2481 128),(R u69 (R u65 Z221 65) 69)⟩,⟨Z598,(R u34 Z1801 34),Z2904,Z598⟩,⟨Z935,Z2041,Z3488,Z935⟩,⟨(R (R Z1180 u95 95) u119 119),Z2242,Z4030,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u15 Z309 15),Z1457,Z2630,(R u15 Z309 15)⟩,⟨Z654,Z1881,Z2995,Z654⟩,⟨(R u82 Z999 82),Z2063,Z3706,(R u82 Z999 82)⟩,⟨Z1215,Z2271,Z4055,Z1215⟩⟩,⟨⟨Z401,(R u32 Z1501 32),(R Z2699 u114 114),Z401⟩,⟨(R (R (R u15 Z747 15) u31 31) u143 143),(R u98 Z1944 98),(R (R Z3093 u64 64) u188 188),(R (R (R u15 Z747 15) u31 31) u143 143)⟩,⟨(R u69 Z1057 69),(R u98 Z2154 98),Z3909,(R u69 Z1057 69)⟩,⟨(R (R Z1285 u73 73) u81 81),Z2330,(R (R Z4113 u62 62) u126 126),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨(R u15 Z518 15),(R u98 Z1735 98),(R u63 Z2808 63),(R u15 Z518 15)⟩,⟨(R u32 Z793 32),Z1988,(R u63 Z3237 63),(R u32 Z793 32)⟩,⟨(R u82 Z1121 82),Z2200,Z3938,(R u82 Z1121 82)⟩,⟨Z1350,(R u63 Z2388 63),Z4137,Z1350⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R (R Z1367 u31 31) u155 155),(R u63 (R u15 Z2398 15) 63),Z4155⟩,⟨(R u15 Z530 15),Z1763,(R u63 Z2820 63),(R u15 Z530 15)⟩,⟨Z818,(R (R Z2009 u111 111) u119 119),(R u128 (R u127 Z3296 127) 128),Z818⟩,⟨Z1148,(R (R Z2221 u111 111) u123 123),Z3950,Z1148⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1424,(R (R (R Z2513 u17 17) u33 33) u50 50),(R u69 (R u65 Z232 65) 69)⟩,⟨Z615,(R u98 Z1829 98),Z2946,Z615⟩,⟨Z952,Z2046,Z3498,Z952⟩,⟨Z1189,Z2254,Z4039,Z1189⟩⟩,⟨⟨(R u69 Z329 69),(R (R Z1473 u31 31) u157 157),(R (R Z2646 u119 119) u123 123),(R u69 Z329 69)⟩,⟨Z713,Z1892,(R u63 Z3023 63),Z713⟩,⟨(R u82 Z1010 82),Z2093,Z3854,(R u82 Z1010 82)⟩,⟨(R Z1233 u96 96),(R Z2299 u173 173),Z4062,(R Z1233 u96 96)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1548 u96 96) u126 126),(R (R Z2748 u119 119) u125 125),(R u1 Z417 1)⟩,⟨(R u15 Z778 15),Z1958,Z3113,(R u15 Z778 15)⟩,⟨(R u69 Z1065 69),(R u98 Z2163 98),(R (R Z3917 u62 62) u126 126),(R u69 Z1065 69)⟩,⟨(R u82 Z1319 82),Z2359,Z4121,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1389 u95 95) u123 123),Z2435,Z4160⟩,⟨(R (R (R Z559 u67 67) u73 73) u79 79),Z1780,(R u63 Z2826 63),(R (R (R Z559 u67 67) u73 73) u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2019,Z3318,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1155 u31 31) u151 151),Z2228,Z3956,(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1436,(R (R (R Z2539 u81 81) u97 97) u114 114),(R u69 (R u65 Z239 65) 69)⟩,⟨(R u15 Z621 15),(R u98 Z1840 98),(R (R Z2959 u123 123) u125 125),(R u15 Z621 15)⟩,⟨(R (R Z967 u67 67) u81 81),Z2055,Z3613,(R (R Z967 u67 67) u81 81)⟩,⟨(R u32 Z1196 32),Z2259,Z4045,(R u32 Z1196 32)⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),Z1490,Z2679,(R (R Z351 u67 67) u79 79)⟩,⟨Z719,(R Z1899 u97 97),(R u63 Z3030 63),Z719⟩,⟨Z1023,(R (R Z2114 u73 73) u97 97),Z3896,Z1023⟩,⟨(R Z1259 u17 17),Z2309,Z4104,(R Z1259 u17 17)⟩⟩,⟨⟨Z497,(R u32 Z1618 32),Z2782,Z497⟩,⟨(R u15 Z782 15),Z1968,(R Z3121 u123 123),(R u15 Z782 15)⟩,⟨(R u82 Z1103 82),Z2180,Z3928,(R u82 Z1103 82)⟩,⟨(R u82 Z1328 82),Z2370,Z4127,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨Z187,Z1394,(R u128 Z2473 128),Z4165⟩,⟨Z593,(R (R Z1796 u67 67) u97 97),(R u128 Z2900 128),Z593⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2031,Z3328,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2236,Z4017,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z288,Z1447,(R Z2620 u179 179),Z288⟩,⟨(R u15 Z634 15),Z1866,Z2965,(R u15 Z634 15)⟩,⟨(R u18 Z973 18),Z2060,Z3642,(R u18 Z973 18)⟩,⟨Z1211,Z2268,(R (R Z4049 u62 62) u126 126),Z1211⟩⟩,⟨⟨Z398,(R (R Z1497 u95 95) u125 125),Z2693,Z398⟩,⟨Z723,(R u98 Z1937 98),(R u63 Z3037 63),Z723⟩,⟨Z1051,(R u98 Z2148 98),Z3906,Z1051⟩,⟨Z1268,(R (R Z2326 u111 111) u125 125),Z4110,Z1268⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R (R u32 (R Z1630 u31 31) 32) u64 64) u160 160),(R (R Z2801 u114 114) u126 126),(R (R Z510 u66 66) u73 73)⟩,⟨(R u15 Z786 15),(R Z1983 u167 167),(R u63 Z3138 63),(R u15 Z786 15)⟩,⟨(R u82 Z1115 82),(R Z2195 u171 171),Z3934,(R u82 Z1115 82)⟩,⟨(R u82 Z1334 82),(R Z2380 u126 126),(R (R Z4132 u62 62) u126 126),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u32 Z1407 32),(R Z2483 u111 111),(R u69 (R u65 Z225 65) 69)⟩,⟨Z599,(R u34 Z1814 34),(R Z2908 u119 119),Z599⟩,⟨Z936,Z2042,Z3489,Z936⟩,⟨(R (R Z1181 u95 95) u119 119),Z2247,Z4032,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z310,Z1464,Z2636,Z310⟩,⟨(R u69 Z664 69),(R u69 Z1882 69),Z3001,(R u69 Z664 69)⟩,⟨(R u82 Z1000 82),Z2064,Z3726,(R u82 Z1000 82)⟩,⟨Z1218,Z2276,Z4056,Z1218⟩⟩,⟨⟨Z402,(R u32 Z1502 32),Z2700,Z402⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),(R u98 Z1948 98),(R (R Z3096 u64 64) u188 188),(R (R (R u15 Z748 15) u31 31) u143 143)⟩,⟨Z1058,(R u98 Z2157 98),Z3912,Z1058⟩,⟨(R (R Z1286 u73 73) u81 81),Z2331,Z4114,(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨(R u15 Z519 15),(R u98 Z1736 98),(R u63 Z2811 63),(R u15 Z519 15)⟩,⟨(R u32 Z796 32),Z1991,(R u63 Z3238 63),(R u32 Z796 32)⟩,⟨Z1126,Z2205,(R (R Z3939 u62 62) u126 126),Z1126⟩,⟨Z1351,(R u63 Z2390 63),Z4139,Z1351⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1370,(R u63 Z2399 63),Z4156⟩,⟨(R u15 Z531 15),(R Z1769 u33 33),(R u63 Z2821 63),(R u15 Z531 15)⟩,⟨Z821,(R (R Z2010 u111 111) u119 119),(R u128 (R u127 Z3298 127) 128),Z821⟩,⟨(R (R Z1151 u31 31) u151 151),(R (R Z2222 u111 111) u123 123),Z3951,(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),Z1428,Z2525,(R u69 (R u65 Z233 65) 69)⟩,⟨Z616,(R u98 Z1836 98),Z2947,Z616⟩,⟨Z961,Z2047,Z3521,Z961⟩,⟨(R u32 Z1190 32),Z2256,Z4040,(R u32 Z1190 32)⟩⟩,⟨⟨(R u69 Z330 69),Z1478,Z2647,(R u69 Z330 69)⟩,⟨Z716,(R u69 Z1893 69),(R u63 Z3024 63),Z716⟩,⟨(R u82 Z1011 82),Z2096,Z3866,(R u82 Z1011 82)⟩,⟨(R Z1234 u96 96),(R Z2300 u173 173),Z4063,(R Z1234 u96 96)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1549 u96 96) u126 126),(R Z2749 u119 119),(R u1 Z420 1)⟩,⟨(R u15 Z779 15),Z1961,(R u128 Z3114 128),(R u15 Z779 15)⟩,⟨(R u69 Z1069 69),Z2170,Z3918,(R u69 Z1069 69)⟩,⟨(R u82 Z1322 82),Z2362,Z4122,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R Z165 u2 2),(R (R Z1390 u95 95) u123 123),(R (R Z2458 u64 64) u176 176),(R (R Z4161 u62 62) u126 126)⟩,⟨(R (R (R Z560 u67 67) u73 73) u79 79),Z1789,Z2859,(R (R (R Z560 u67 67) u73 73) u79 79)⟩,⟨(R u82 Z906 82),Z2020,Z3319,(R u82 Z906 82)⟩,⟨Z1161,Z2229,Z3957,Z1161⟩⟩,⟨⟨(R u69 Z244 69),Z1440,Z2594,(R u69 Z244 69)⟩,⟨(R u15 Z622 15),(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),(R u15 Z622 15)⟩,⟨(R (R Z969 u67 67) u81 81),Z2056,Z3632,(R (R Z969 u67 67) u81 81)⟩,⟨(R u32 Z1199 32),Z2262,Z4046,(R u32 Z1199 32)⟩⟩,⟨⟨Z353,(R Z1494 u95 95),Z2680,Z353⟩,⟨Z720,(R u34 Z1906 34),(R u63 Z3031 63),Z720⟩,⟨Z1032,(R (R Z2115 u73 73) u97 97),Z3900,Z1032⟩,⟨(R Z1260 u17 17),(R (R Z2323 u111 111) u125 125),Z4105,(R Z1260 u17 17)⟩⟩,⟨⟨Z498,(R u32 Z1623 32),Z2783,Z498⟩,⟨(R u32 (R u15 Z783 15) 32),Z1974,(R u63 Z3135 63),(R u32 (R u15 Z783 15) 32)⟩,⟨(R u82 Z1107 82),Z2185,Z3929,(R u82 Z1107 82)⟩,⟨(R u82 Z1329 82),(R Z2376 u126 126),Z4128,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R u32 Z1400 32),(R u128 Z2475 128),(R (R Z4166 u62 62) u126 126)⟩,⟨Z595,Z1799,Z2901,Z595⟩,⟨Z917,Z2039,Z3352,Z917⟩,⟨(R Z1178 u119 119),Z2240,Z4028,(R Z1178 u119 119)⟩⟩,⟨⟨Z300,Z1455,Z2623,Z300⟩,⟨(R u69 Z652 69),(R (R Z1875 u5 5) u33 33),Z2969,(R u69 Z652 69)⟩,⟨(R u82 Z997 82),Z2061,Z3651,(R u82 Z997 82)⟩,⟨Z1212,Z2269,Z4053,Z1212⟩⟩,⟨⟨Z399,(R (R Z1499 u95 95) u125 125),(R Z2696 u114 114),Z399⟩,⟨(R u15 Z726 15),(R u98 Z1942 98),Z3071,(R u15 Z726 15)⟩,⟨(R u69 Z1052 69),(R u98 Z2151 98),Z3907,(R u69 Z1052 69)⟩,⟨Z1274,(R (R Z2328 u111 111) u125 125),Z4111,Z1274⟩⟩,⟨⟨Z512,(R (R (R u32 (R Z1631 u31 31) 32) u64 64) u160 160),(R (R Z2804 u114 114) u126 126),Z512⟩,⟨(R u32 (R u15 Z787 15) 32),(R Z1984 u167 167),(R u63 Z3139 63),(R u32 (R u15 Z787 15) 32)⟩,⟨(R u82 Z1119 82),(R Z2196 u171 171),Z3935,(R u82 Z1119 82)⟩,⟨Z1337,(R Z2381 u126 126),Z4135,Z1337⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u32 Z1412 32),Z2488,(R u69 (R u65 Z226 65) 69)⟩,⟨Z612,(R u98 Z1826 98),Z2912,Z612⟩,⟨(R Z941 u17 17),Z2043,Z3491,(R Z941 u17 17)⟩,⟨Z1182,Z2250,(R (R Z4033 u62 62) u126 126),Z1182⟩⟩,⟨⟨(R u15 Z317 15),Z1467,(R (R Z2641 u119 119) u123 123),(R u15 Z317 15)⟩,⟨(R (R Z667 u73 73) u79 79),Z1886,(R (R Z3016 u114 114) u126 126),(R (R Z667 u73 73) u79 79)⟩,⟨(R u82 Z1007 82),Z2076,Z3756,(R u82 Z1007 82)⟩,⟨Z1227,Z2283,Z4059,Z1227⟩⟩,⟨⟨Z403,(R u32 Z1503 32),Z2736,Z403⟩,⟨(R (R (R u15 Z749 15) u31 31) u143 143),(R u98 Z1949 98),(R u128 Z3108 128),(R (R (R u15 Z749 15) u31 31) u143 143)⟩,⟨(R u69 Z1059 69),(R u98 Z2158 98),Z3913,(R u69 Z1059 69)⟩,⟨(R u18 Z1290 18),Z2333,Z4115,(R u18 Z1290 18)⟩⟩,⟨⟨(R u15 Z524 15),(R u98 Z1739 98),(R u63 Z2814 63),(R u15 Z524 15)⟩,⟨(R u32 Z797 32),(R (R Z2005 u111 111) u119 119),(R u63 Z3241 63),(R u32 Z797 32)⟩,⟨Z1129,Z2211,Z3944,Z1129⟩,⟨(R (R Z1363 u31 31) u155 155),(R u63 (R u15 Z2392 15) 63),(R (R Z4140 u62 62) u126 126),(R (R Z1363 u31 31) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
