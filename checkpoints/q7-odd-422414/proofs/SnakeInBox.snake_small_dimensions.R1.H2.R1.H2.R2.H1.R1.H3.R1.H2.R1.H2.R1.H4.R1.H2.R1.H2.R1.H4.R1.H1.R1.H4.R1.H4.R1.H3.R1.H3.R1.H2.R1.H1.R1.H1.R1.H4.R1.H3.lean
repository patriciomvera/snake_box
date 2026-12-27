import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1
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
private def s2397864 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 531454995955236886) (lf 132507057873069) (lf 131956428636256)) (node (lf 7674638256168252850316) (lf 14027399305) (lf 4722911483303528562776) (lf 7674638256168252850316)) (node (lf 10805797015) (lf 8855378520966094717072) (lf 85771570872336) (lf 10805797015)) (node (lf 12416524425) (lf 14832738461) (lf 548910) (lf 12416524425))) (node (node (lf 11208417415) (lf 67624059232307) (lf 7449927727) (lf 11208417415)) (node (lf 86321931657363) (lf 6241787981) (lf 16376496348) (lf 86321931657363)) (node (lf 53328528777233) (lf 7852433491) (lf 10939990040) (lf 53328528777233)) (node (lf 12685025453) (lf 63229100089443) (lf 15435874358) (lf 12685025453))) (node (node (lf 10403045515) (lf 576496490458316832) (lf 4501537041969656250418) (lf 10403045515)) (node (lf 14429642899) (lf 114912858300559) (lf 8658034801) (lf 14429642899)) (node (lf 1008894837687255184) (lf 14430126278) (lf 10469425180) (lf 1008894837687255184)) (node (lf 35737416622097) (lf 128108608643271) (lf 13825065024) (lf 35737416622097))) (node (node (lf 43433863536651) (lf 113812943986823) (lf 16712114357) (lf 43433863536651)) (node (lf 10537361547) (lf 114912858316945) (lf 3309861) (lf 10537361547)) (node (lf 98967590600866) (lf 1810525) (lf 1335360) (lf 98967590600866)) (node (lf 133052988022946) (lf 1080992019110232232) (lf 117661569302606) (lf 133052988022946)))) (node (node (node (lf 1204363) (lf 35737953558569) (lf 16175177901) (lf 16241279077)) (node (lf 1812127763) (lf 13893214411) (lf 16712106216) (lf 1812127763)) (node (lf 1319063) (lf 14430150867) (lf 9664151568) (lf 1319063)) (node (lf 32438747504683) (lf 1843297) (lf 827438) (lf 32438747504683))) (node (node (lf 84122371432583) (lf 549472143847800858) (lf 132507057856721) (lf 84122371432583)) (node (lf 954862087250813074) (lf 13758980237) (lf 134156258083004) (lf 954862087250813074)) (node (lf 53330676293657) (lf 14295916693) (lf 10201071640) (lf 53330676293657)) (node (lf 15906349229) (lf 133606435250403) (lf 16643981366) (lf 15906349229))) (node (node (lf 13624369291) (lf 614467) (lf 134156727763122) (lf 13624369291)) (node (lf 48932092846103) (lf 936862535504150670) (lf 8657969217) (lf 48932092846103)) (node (lf 811043) (lf 118211594469526) (lf 117658213859356) (lf 811043)) (node (lf 35737416572945) (lf 127008761233574) (lf 15704342592) (lf 35737416572945))) (node (node (lf 9731956871) (lf 127008023109831) (lf 8121147495) (lf 9731956871)) (node (lf 1269907) (lf 132506252353743) (lf 3260741) (lf 1269907)) (node (lf 56628540203047) (lf 15101304989) (lf 15033720928) (lf 56628540203047)) (node (lf 12148170901) (lf 4501501009324950700074) (lf 131955220676686) (lf 12148170901)))) (node (node (node (lf 1006706695) (lf 66524279136297) (lf 7584211051) (lf 133056342933606)) (node (lf 14161191059) (lf 13758980235) (lf 136905574121656) (lf 14161191059)) (node (lf 1269903) (lf 133604958691475) (lf 117657408552976) (lf 1269903)) (node (lf 94569476931722) (lf 4722803383716452892704) (lf 16241279022) (lf 94569476931722))) (node (node (lf 110511187435657) (lf 35738222026781) (lf 132506990739632) (lf 110511187435657)) (node (lf 47832446984211) (lf 14832738445) (lf 1056863) (lf 47832446984211)) (node (lf 15100813469) (lf 1098999269653364884) (lf 123155503644696) (lf 15100813469)) (node (lf 61026184060967) (lf 827491) (lf 14362001466) (lf 61026184060967))) (node (node (lf 95117487743115) (lf 1679561) (lf 13724904574675183108148) (lf 95117487743115)) (node (lf 720660063086346376) (lf 1712209) (lf 3227907) (lf 720660063086346376)) (node (lf 1859747) (lf 66526963769369) (lf 131951865233436) (lf 1859747)) (node (lf 97318323159184) (lf 136905372803303) (lf 13825065027) (lf 97318323159184))) (node (node (lf 13892706439) (lf 963883583378350214) (lf 7986896983) (lf 13892706439)) (node (lf 103914386186389) (lf 123709085556881) (lf 3309923) (lf 103914386186389)) (node (lf 2751782921) (lf 14832738461) (lf 16107462768) (lf 2751782921)) (node (lf 16443187381) (lf 129758144512202) (lf 14362124374) (lf 16443187381)))) (node (node (node (lf 13355786375) (lf 136901614182553) (lf 7449960551) (lf 136355146301546)) (node (lf 12013756563) (lf 15772246155) (lf 16443613405) (lf 12013756563)) (node (lf 18143888220177) (lf 16309182611) (lf 131951059927056) (lf 18143888220177)) (node (lf 11879686315) (lf 123709823778976) (lf 548918) (lf 11879686315))) (node (node (lf 1138699) (lf 103915929829532) (lf 1990771) (lf 1138699)) (node (lf 118207768879251) (lf 4058707078566841499662) (lf 974959) (lf 118207768879251)) (node (lf 88521223381137) (lf 4353854988144777773078) (lf 133051108442136) (lf 88521223381137)) (node (lf 495421800352890894) (lf 4353927054535982596166) (lf 15704342586) (lf 495421800352890894))) (node (node (lf 918828891648401546) (lf 1630279) (lf 136905641320629) (lf 918828891648401546)) (node (lf 828750302635262088) (lf 62127843434513) (lf 3162391) (lf 828750302635262088)) (node (lf 1482915) (lf 14765670602) (lf 1335350) (lf 1482915)) (node (lf 32439284424723) (lf 136904835915945) (lf 15704342595) (lf 32439284424723))) (node (node (lf 114908697059465) (lf 14027399367) (lf 7986667575) (lf 114908697059465)) (node (lf 8117414157133615939732) (lf 132505178546321) (lf 3342709) (lf 8117414157133615939732)) (node (lf 15637749927) (lf 15101305037) (lf 16644333688) (lf 15637749927)) (node (lf 31339772698647) (lf 1941613) (lf 133055269191766) (lf 31339772698647))))) (node (node (node (node (lf 1138823) (lf 1515577) (lf 15906726093) (lf 133055940280416)) (node (lf 7674638256168252850312) (lf 15638012041) (lf 4722911483303528431672) (lf 7674638256168252850312)) (node (lf 10805797007) (lf 1728595) (lf 10939924496) (lf 10805797007)) (node (lf 15637881001) (lf 6510338135) (lf 13825065006) (lf 15637881001))) (node (node (lf 13355901063) (lf 67624059232299) (lf 7449731119) (lf 13355901063)) (node (lf 99516339658901) (lf 14027432139) (lf 16376496316) (lf 99516339658901)) (node (lf 53330676293661) (lf 7852499029) (lf 10200924184) (lf 53330676293661)) (node (lf 11879686285) (lf 106993846205060452603936802) (lf 15704342582) (lf 11879686285))) (node (node (lf 11476787339) (lf 576496490458251296) (lf 134706483716307) (lf 11476787339)) (node (lf 14429642887) (lf 114912858267791) (lf 8658034785) (lf 14429642887)) (node (lf 319523) (lf 118211594469526) (lf 10469457948) (lf 319523)) (node (lf 62126769446959) (lf 127558852821190) (lf 14362001472) (lf 62126769446959))) (node (node (lf 43433863536647) (lf 127008023060679) (lf 16443416757) (lf 43433863536647)) (node (lf 1286299) (lf 123709085573321) (lf 3326245) (lf 1286299)) (node (lf 1368103) (lf 15101305045) (lf 13825761358) (lf 1368103)) (node (lf 7852171315) (lf 1117020816129196200) (lf 123159127523406) (lf 7852171315)))) (node (node (node (lf 1335435) (lf 35737953558553) (lf 132507057627309) (lf 16643981413)) (node (lf 5570224147) (lf 129206509478091) (lf 136905574121656) (lf 5570224147)) (node (lf 1319055) (lf 133605092925651) (lf 9664200720) (lf 1319055)) (node (lf 32438747488267) (lf 4722803383716721393744) (lf 15435874350) (lf 32438747488267))) (node (node (lf 110511187370119) (lf 1548349) (lf 132507057856689) (lf 110511187370119)) (node (lf 954862087519248530) (lf 14832771277) (lf 1056891) (lf 954862087519248530)) (node (lf 53330676293649) (lf 16443482325) (lf 10201096216) (lf 53330676293649)) (node (lf 15906218125) (lf 128658297348258) (lf 524346) (lf 15906218125))) (node (node (lf 13624500363) (lf 680003) (lf 133605831098546) (lf 13624500363)) (node (lf 84122774184073) (lf 114363102478478) (lf 8657838145) (lf 84122774184073)) (node (lf 1368227) (lf 66526963769431) (lf 123155772080156) (lf 1368227)) (node (lf 62126769446929) (lf 1908841) (lf 16107044928) (lf 62126769446929))) (node (node (lf 113809185431687) (lf 118211393151111) (lf 8121147479) (lf 113809185431687)) (node (lf 1269899) (lf 123709085573265) (lf 3277139) (lf 1269899)) (node (lf 88858040197222780681601030) (lf 1810645) (lf 15436374118) (lf 88858040197222780681601030)) (node (lf 16443154611) (lf 4501501009324950503466) (lf 133054732320846) (lf 16443154611)))) (node (node (node (lf 1543626759) (lf 66524279136281) (lf 7584211047) (lf 136354877866086)) (node (lf 10403111059) (lf 15772278987) (lf 8255332459) (lf 10403111059)) (node (lf 1237135) (lf 16309215443) (lf 123154966773776) (lf 1237135)) (node (lf 128654404575394) (lf 123709890896033) (lf 16643981358) (lf 128654404575394))) (node (node (lf 900812294115631238) (lf 35738221977629) (lf 132506990543024) (lf 900812294115631238)) (node (lf 47832446984199) (lf 15906480269) (lf 1007735) (lf 47832446984199)) (node (lf 10805780625) (lf 1761367) (lf 126454038577176) (lf 10805780625)) (node (lf 495422350444281894) (lf 893029) (lf 15033172026) (lf 495422350444281894))) (node (node (lf 95118293082253) (lf 1745097) (lf 13724918087123332661300) (lf 95118293082253)) (node (lf 828750302635278484) (lf 53331750412361) (lf 3293443) (lf 828750302635278484)) (node (lf 10773348927599370633250) (lf 14832787659) (lf 133051376877596) (lf 10773348927599370633250)) (node (lf 131953275011240) (lf 132506789404873) (lf 14362001475) (lf 131953275011240))) (node (node (lf 927820697673220230) (lf 1035941177416278150) (lf 7986896951) (lf 927820697673220230)) (node (lf 103914386186381) (lf 132505178579089) (lf 3342691) (lf 103914386186381)) (node (lf 11879653543) (lf 1810589) (lf 16241279011) (lf 11879653543)) (node (lf 12685058197) (lf 129758144512170) (lf 126458199326806) (lf 12685058197)))) (node (node (node (lf 10134610055) (lf 101716906541208) (lf 7449960527) (lf 133057014022256)) (node (lf 14161240211) (lf 1053955576194228362) (lf 16443613373) (lf 14161240211)) (node (lf 35736342732825) (lf 1089988771796639890) (lf 133050571571216) (lf 35736342732825)) (node (lf 12684992683) (lf 15101198496) (lf 13825065014) (lf 12684992683))) (node (node (lf 2885902347) (lf 35738222010417) (lf 4501537042520553046098) (lf 2885902347)) (node (lf 10268893319) (lf 4058707078566841466894) (lf 974943) (lf 10268893319)) (node (lf 123705863938201) (lf 4353854988144777674774) (lf 136349643374616) (lf 123705863938201)) (node (lf 1450033) (lf 4353927054535982596134) (lf 16107044922) (lf 1450033))) (node (node (lf 918828892453707914) (lf 56630687948871) (lf 16443662549) (lf 918828892453707914)) (node (lf 1269787) (lf 62128917192721) (lf 3293463) (lf 1269787)) (node (lf 1417385) (lf 14765670554) (lf 475171) (lf 1417385)) (node (lf 63225878470707) (lf 136905372803273) (lf 16107044931) (lf 63225878470707))) (node (node (lf 6493974569610265067656) (lf 15638012103) (lf 2039929) (lf 6493974569610265067656)) (node (lf 8117414157133615939724) (lf 132506252353681) (lf 3252619) (lf 8117414157133615939724)) (node (lf 12416589993) (lf 123709890863261) (lf 442414) (lf 12416589993)) (node (lf 531455546046693414) (lf 13429734148748914294828) (lf 136353804124246) (lf 531455546046693414))))) (node (node (node (node (lf 1204359) (lf 35737953558581) (lf 15906726061) (lf 136354475212896)) (node (lf 7674638256168252833928) (lf 1044949476249747592) (lf 4722911483302723125304) (lf 7674638256168252833928)) (node (lf 1319067) (lf 63227757748243) (lf 9664053264) (lf 1319067)) (node (lf 15637749897) (lf 6510338127) (lf 14362001454) (lf 15637749897))) (node (node (lf 13356032135) (lf 549472143847866410) (lf 1974385) (lf 13356032135)) (node (lf 117108525703317) (lf 14832738507) (lf 16376365244) (lf 117108525703317)) (node (lf 35736342700049) (lf 14832804051) (lf 10200989720) (lf 35736342700049)) (node (lf 15906250925) (lf 106994141352965631956762658) (lf 16107044918) (lf 15906250925))) (node (node (lf 13624270987) (lf 576496490189815840) (lf 134156727894226) (lf 13624270987)) (node (lf 963853893275631750) (lf 113813078204559) (lf 8658034753) (lf 963853893275631750)) (node (lf 352291) (lf 14430126230) (lf 10469507100) (lf 352291)) (node (lf 62125695688721) (lf 127558852821158) (lf 15033172032) (lf 62125695688721))) (node (node (lf 9731956875) (lf 118210990497927) (lf 1117027414004367540) (lf 9731956875)) (node (lf 10537361555) (lf 132505178595529) (lf 3260711) (lf 10537361555)) (node (lf 30239724216359) (lf 15101305037) (lf 14362001443) (lf 30239724216359)) (node (lf 12416622771) (lf 1117024664621220008) (lf 126457662455886) (lf 12416622771)))) (node (node (node (lf 1335443) (lf 66524816023607) (lf 15906480301) (lf 128658296356966)) (node (lf 10134659219) (lf 113813212455051) (lf 16712106168) (lf 10134659219)) (node (lf 10403111055) (lf 16309199059) (lf 9664225296) (lf 10403111055)) (node (lf 58827831894059) (lf 4722803383716721393696) (lf 15704342574) (lf 58827831894059))) (node (node (lf 110512261111943) (lf 35738222026805) (lf 132506789224625) (lf 110512261111943)) (node (lf 1237015) (lf 15906513101) (lf 1056887) (lf 1237015)) (node (lf 10805813401) (lf 14832803989) (lf 113259898847256) (lf 10805813401)) (node (lf 8707709976289488486540) (lf 133056343859362) (lf 548922) (lf 8707709976289488486540))) (node (node (lf 7453250302387237781643) (lf 811075) (lf 2007157) (lf 7453250302387237781643)) (node (lf 101715631349911) (lf 114363102445710) (lf 3162371) (lf 101715631349911)) (node (lf 1400995) (lf 53332287348761) (lf 126454307012636) (lf 1400995)) (node (lf 132503030833297) (lf 66528037642343) (lf 16241279040) (lf 132503030833297))) (node (node (lf 13892722831) (lf 127007486173319) (lf 8121147447) (lf 13892722831)) (node (lf 1286173) (lf 132505178595473) (lf 3318163) (lf 1286173)) (node (lf 92370185240710) (lf 14832803997) (lf 15704342563) (lf 92370185240710)) (node (lf 12685090997) (lf 4501501008774590709802) (lf 136353267253326) (lf 12685090997)))) (node (node (node (lf 4764917767) (lf 66524816023577) (lf 7584211023) (lf 131957099724906)) (node (lf 12013723795) (lf 13893197963) (lf 8255332411) (lf 12013723795)) (node (lf 87971266216078) (lf 14430134419) (lf 126453501706256) (lf 87971266216078)) (node (lf 1417261) (lf 15101296848) (lf 475190) (lf 1417261))) (node (node (lf 900812294652502150) (lf 12685058205) (lf 132506722107568) (lf 900812294652502150)) (node (lf 10256777027746147745798) (lf 1695823) (lf 1007727) (lf 10256777027746147745798)) (node (lf 15100813465) (lf 52232641470487) (lf 128653061865496) (lf 15100813465)) (node (lf 495422350444281870) (lf 958565) (lf 827450) (lf 495422350444281870))) (node (node (lf 112710479126669) (lf 1745101) (lf 16712114419) (lf 112710479126669)) (node (lf 828746454143238280) (lf 62128917192783) (lf 3326211) (lf 828746454143238280)) (node (lf 1384611) (lf 14832722075) (lf 136349911810076) (lf 1384611)) (node (lf 1466419) (lf 132506789404841) (lf 15033172035) (lf 1466419))) (node (node (lf 79724190736521) (lf 1035945575462789254) (lf 7986798679) (lf 79724190736521)) (node (lf 6936696433977169445004) (lf 132506252353737) (lf 3342701) (lf 6936696433977169445004)) (node (lf 12416524455) (lf 15101305045) (lf 16241680498) (lf 12416524455)) (node (lf 16443220149) (lf 129758144315562) (lf 128657222615126) (lf 16443220149)))) (node (node (node (lf 11208351879) (lf 136351858458792) (lf 7449960495) (lf 136355548954736)) (node (lf 14161436819) (lf 1679437) (lf 16443482301) (lf 14161436819)) (node (lf 53328528777241) (lf 1744981) (lf 136349106503696) (lf 53328528777241)) (node (lf 11611234445) (lf 123709823778976) (lf 14362001462) (lf 11611234445))) (node (node (lf 5033385995) (lf 292766964886405152) (lf 4501537042520553046066) (lf 5033385995)) (node (lf 14429659287) (lf 4058707078016750108686) (lf 909407) (lf 14429659287)) (node (lf 123705863938193) (lf 4353854987594686316566) (lf 10940022812) (lf 123705863938193)) (node (lf 35737416622125) (lf 4353927054535982366758) (lf 16241279034) (lf 35737416622125))) (node (node (lf 1171471) (lf 118211393167559) (lf 16443662517) (lf 1171471)) (node (lf 1270030489893355530) (lf 123709085573325) (lf 3244315) (lf 1270030489893355530)) (node (lf 1482921) (lf 14765605018) (lf 1335354) (lf 1482921)) (node (lf 133602810945683) (lf 136905372803241) (lf 16241279043) (lf 133602810945683))) (node (node (lf 7674566190327676371080) (lf 13490512009) (lf 66528440164409) (lf 7674566190327676371080)) (node (lf 8117414155484147122316) (lf 8855446076609906966728) (lf 3187075) (lf 8117414155484147122316)) (node (lf 11879653513) (lf 15101304989) (lf 475182) (lf 11879653513)) (node (lf 531455546046693398) (lf 16175177963) (lf 126458870415456) (lf 531455546046693398))))) (node (node (node (node (lf 1335431) (lf 31339772813337) (lf 16175177933) (lf 15704342629)) (node (lf 1204243) (lf 1663051) (lf 136905641238713) (lf 1204243)) (node (lf 10805764239) (lf 12470512450370236071954) (lf 9664118800) (lf 10805764239)) (node (lf 1400875) (lf 6376054863) (lf 15033172014) (lf 1400875))) (node (node (lf 7305658333200028598407) (lf 549472143847866394) (lf 62129856716849) (lf 7305658333200028598407)) (node (lf 117110136348821) (lf 15906480331) (lf 15839494332) (lf 117110136348821)) (node (lf 53328528744465) (lf 16443416787) (lf 10201022488) (lf 53328528744465)) (node (lf 12684992653) (lf 106994141370980030466244642) (lf 16241279030) (lf 12684992653))) (node (node (lf 11476885643) (lf 581699) (lf 134156727894194) (lf 11476885643)) (node (lf 1253401) (lf 114363102478534) (lf 8657969249) (lf 1253401)) (node (lf 417827) (lf 14430027926) (lf 113260167282716) (lf 417827)) (node (lf 35737416605713) (lf 127558852591782) (lf 15435874368) (lf 35737416605713))) (node (node (lf 113809185431691) (lf 127007083520135) (lf 8121147507) (lf 113809185431691)) (node (lf 10537361547) (lf 114912858284177) (lf 3350935) (lf 10537361547)) (node (lf 30239724199943) (lf 1843421) (lf 14362632278) (lf 30239724199943)) (node (lf 12685058227) (lf 1925227) (lf 128656685744206) (lf 12685058227)))) (node (node (node (lf 89070240874630) (lf 31339772715033) (lf 1080994218401956012) (lf 131956831289446)) (node (lf 10403094675) (lf 15772262603) (lf 16712007864) (lf 10403094675)) (node (lf 1269911) (lf 14295916691) (lf 113259361976336) (lf 1269911)) (node (lf 129204227498123) (lf 4722803383716721328160) (lf 16107044910) (lf 129204227498123))) (node (node (lf 92919001391241) (lf 35738222026797) (lf 132506990739664) (lf 92919001391241)) (node (lf 47832447000599) (lf 15906611405) (lf 1056879) (lf 47832447000599)) (node (lf 10805813393) (lf 16443416725) (lf 117657945423896) (lf 10805813393)) (node (lf 26941189349415) (lf 133056612294818) (lf 13825065018) (lf 26941189349415))) (node (node (lf 86321394720907) (lf 11953940565911115726914) (lf 66528306159669) (lf 86321394720907)) (node (lf 6789122479188201341064) (lf 113813011087502) (lf 3187075) (lf 6789122479188201341064)) (node (lf 1466531) (lf 66526426882073) (lf 128653330300956) (lf 1466531)) (node (lf 132503030800529) (lf 66527500755017) (lf 16643981376) (lf 132503030800529))) (node (node (lf 13892706443) (lf 127008023044231) (lf 7986896999) (lf 13892706443)) (node (lf 86322065875085) (lf 132506252353741) (lf 3162467) (lf 86322065875085)) (node (lf 126455045701766) (lf 1810637) (lf 15704809578) (lf 126455045701766)) (node (lf 12416622741) (lf 130307900334283) (lf 123159664394326) (lf 12416622741)))) (node (node (node (lf 11208302727) (lf 136901614280857) (lf 7584210991) (lf 133056611369066)) (node (lf 14161207443) (lf 129206509461643) (lf 8255266875) (lf 14161207443)) (node (lf 1318945) (lf 133605092909203) (lf 128652524994576) (lf 1318945)) (node (lf 4094042157) (lf 15101296800) (lf 524342) (lf 4094042157))) (node (node (lf 900812294652559497) (lf 12684992669) (lf 1085497268139327664) (lf 900812294652559497)) (node (lf 10268893331) (lf 4058707078566841499718) (lf 1007711) (lf 10268893331)) (node (lf 15100813457) (lf 4353854988144777773126) (lf 131951596797976) (lf 15100813457)) (node (lf 495422350444249102) (lf 1892455) (lf 15435874362) (lf 495422350444249102))) (node (node (lf 112711552868493) (lf 14228750536) (lf 136905641320661) (lf 112711552868493)) (node (lf 828750302635278472) (lf 53331750412305) (lf 3350935) (lf 828750302635278472)) (node (lf 1417379) (lf 14161633435) (lf 1335342) (lf 1417379)) (node (lf 32439284441139) (lf 136904835915977) (lf 15435874371) (lf 32439284441139))) (node (node (lf 114908697059469) (lf 3837319128084159971336) (lf 7986798647) (lf 114908697059469)) (node (lf 8117288054694580748428) (lf 123709085524113) (lf 3285391) (lf 8117288054694580748428)) (node (lf 11342766217) (lf 123709890928797) (lf 16643981347) (lf 11342766217)) (node (lf 16443154581) (lf 129207784521898) (lf 131955757547606) (lf 16443154581)))) (node (node (node (lf 13355835527) (lf 33539064487979) (lf 7449927759) (lf 136355683172466)) (node (lf 7748434236364146507923) (lf 6241755211) (lf 15906611389) (lf 7748434236364146507923)) (node (lf 35736342732817) (lf 6241820755) (lf 85772107743256) (lf 35736342732817)) (node (lf 15906218155) (lf 1859683) (lf 15033172022) (lf 15906218155))) (node (node (lf 13624254603) (lf 576496490458316848) (lf 4501537042520552914994) (lf 13624254603)) (node (lf 118207768879239) (lf 114912858300615) (lf 576527830432464990) (lf 118207768879239)) (node (lf 123705863905425) (lf 118211661586583) (lf 10469359644) (lf 123705863905425)) (node (lf 35737416622121) (lf 4353927053985891008550) (lf 16643981370) (lf 35737416622121))) (node (node (lf 43433863553039) (lf 127007486189767) (lf 16712114389) (lf 43433863553039)) (node (lf 10537361555) (lf 132505178595533) (lf 3178789) (lf 10537361555)) (node (lf 1482925) (lf 14094516378) (lf 524323) (lf 1482925)) (node (lf 98968060313746) (lf 136904835670185) (lf 16643981379) (lf 98968060313746))) (node (node (lf 7674638247921714299016) (lf 15638077641) (lf 70926621122649) (lf 7674638247921714299016)) (node (lf 8117414157133615890572) (lf 8265082710607389065360) (lf 83572547584016) (lf 8117414157133615890572)) (node (lf 15637815465) (lf 14832803997) (lf 524334) (lf 15637815465)) (node (lf 531455546046595094) (lf 132507057873101) (lf 128657893703776) (lf 531455546046595094))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15fa310c3130681 0x142a311c1c50396 0x188e31185050386 0xb5420a8385056d) (w 0x104c20a85e48c4b 0xb3c13c82ca8c4f 0x18ae23483b88c53 0x18b630784170b15)) (q (w 0x18b420984210b1d 0x18be0e082448c5b 0x1812318c169077d 0x912319c5fd079a) (w 0xea41e141cb8396 0xf3423484808c6b 0x18e610681fa8c6f 0xf9231dc29306b1))) (q (q (w 0x6c166463d82f2 0x95c146800e8c7f 0x95a320c25d04d6 0x95a321c2e105ce) (w 0x96419b4645851a 0x19260b481b28c8f 0xfc2325c2d10721 0x70c122464d8886)) (q (w 0x194611885508c9f 0xd1a329c319001d 0x11ac2c24655817e 0x11e42d446578b26) (w 0x11b42ce465988d6 0x168232cc6590bf6 0x184a32dc46908da 0x196e32d85a908ee)))) (q (q (q (w 0xd1a32ec18d0369 0xb7c12b465f84f2 0x77a330c27904e6 0xd9c2e2466383ca) (w 0x199e1fe842e8ccb 0x1222334c3fd07e1 0x159c007466b87b6 0x19be17a839a8cdb)) (q (w 0x19c62d584cb0b65 0x3a339c561001d 0x157400745698ad2 0xdd417182568abb) (w 0xe5c1cd867586f2 0x19e613482c68cef 0xde433dc37504ad 0x19fe14a85c08cfb))) (q (q (w 0x1a061b7828906b9 0x178a341c367072d 0x3a342c56900de 0xe0c2b385e100de) (w 0xe1c2f745678d0a 0x159e2b38687870a 0x170a344c20303fd 0x1612345c5c50706)) (q (w 0x95a346c5870706 0x1a462e0868f85ba 0x1a4e07480eb001d 0x1a562f6846d0b35) (w 0x1a5e2e184790b2d 0x17ea2acc559001d 0x1a662e1859d041a 0x16a234dc36f04ad))))) (q (q (q (q (w 0x1a762cf859d0696 0x167c2e2820d0c09 0x54c26b84e28d3f 0x138e14a835c89af) (w 0xb3a350c4550919 0xe0c2d846a3867e 0xc541a246a58b66 0x170403786728d4f)) (q (w 0x165c23685ce8d53 0x167c23686048d57 0x1abe22a84468d5b 0xe52358c3a907e5) (w 0xf6c33e825705de 0x123424786b388be 0x1ade26285fa8d6b 0x173a35cc4550911))) (q (q (w 0x17ca35dc4c10992 0x173a35ec5f707a2 0x181235fc5c50986 0x1afe35f84cb098a) (w 0x16f2360c29506b1 0x1702361c5530462 0x1b1e2bf86c58846 0x3a364c557001d)) (q (w 0x198421a45638ac6 0x5cc0bc84348cc3 0x10c413f83e28d97 0x10742c746cd8866) (w 0x10442c646cf8c2a 0x164a367c6cf082e 0x17fa368c5850696 0x1b562c386d3883a)))) (q (q (q (w 0x1b5e17283d30509 0x1b660cd81a907e9 0x18ba36dc26d0599 0xd3c24146dd8962) (w 0x1b860ed82268dbf 0x1b8e0ad815f0439 0x1b72372c17b03a1 0xd4424146e78256)) (q (w 0x1bae0ed843c8dd3 0x1bb606180c1001d 0x1332377c1db0401 0x54c00084df09fa) (w 0x10fc19a81fc8de3 0x8342e44335896e 0x7040da46f38c32 0x133400046f5897a))) (q (q (w 0x9e413a44cd899e 0x1ba610986e8899f 0x89237bc0230599 0x3a42b446f983b6) (w 0x1bf610981fe8df7 0xb2a37fc20b03fd 0x7f2267c2cf099e 0x8ac120470183aa)) (q (w 0x1c160b181fe8e07 0x14ea383c1bb0489 0x164a384c20b041a 0x15fa385c5bf031a) (w 0x17aa386c57b041a 0x166a387c603070a 0x17b2388c59f070a 0x7fa389c605070a)))))) (q (q (q (q (q (w 0xb9412b471582d2 0x1c660b481b88e2f 0x1c6e345820b0a5d 0xfda1d6c1510759) (w 0xb3a38ec0470092 0x1141fb471f8526 0xe0c2f047218086 0x1a1c14987238bc6)) (q (w 0x1c9e0b481b68e4b 0xfca394c20d0489 0x1134250472b87fa 0x1cbe11882408e5b) (w 0x76c0fd47318962 0x1cd611584a48e67 0x110239bc3fd0941 0xdac34d473983b6))) (q (q (w 0x1c8a39dc3590d37 0x2e41a146878d0e 0x1cf60ed81fc8e47 0x128239fc0ad03fd) (w 0xefa3a0c4a703ea 0xe142b14743897a 0xc9c18d47458ad2 0x1d2617282cc8e8f)) (q (w 0x14423a5c3f9094d 0xf4c217474d8266 0x12f425b83ec8e9f 0x1d4e11582428ea3) (w 0x17923aac32b094d 0x17023abc5fd070a 0x1c4c34f820d070a 0x1d6617483948e27)))) (q (q (q (w 0xd7a3adc0710d91 0x12c40e5475d8526 0x1d8622f84a48ebf 0x1d8e2c781c10a31) (w 0x188c3b147658386 0x26c07586728ec7 0x5ba3b3c35906ba 0xd8c1b2825704be)) (q (w 0x1a2c2b080250ece 0x170c1c385c10526 0xb7433d87668ed3 0xb3c163807105c6) (w 0x170434582930ed2 0xb1a3b4c5c3070e 0xd8c1b2825705c6 0xe1c2e0868b0ece))) (q (q (w 0x6340d9476b8b86 0x1dac03882ce8edb 0x1dae2e183870b82 0xb8c3b7c10b0735) (w 0xd741b1836504ae 0x15843b580250d26 0x1a2c2e183870b82 0xd9412b82e30596)) (q (w 0x94349835d06c6 0x170c1c385c10d16 0x1db23b5c5610ed6 0x84c2e747718c46) (w 0xfac115874a8ee7 0x1dc42e543eb8452 0x16ac2bf82eb05d2 0x58c25e8025059a))))) (q (q (q (q (w 0x17043b485c90d16 0xf0a3a5c5c3070e 0xc3c1d7825704be 0xa5400782890ca6) (w 0x1dc612f82cc8ca7 0xd6c1b1825705c6 0x5b40b781790ca6 0x15843a586930512)) (q (w 0x17043b587690d16 0x1d42329c5c3070e 0x5e40c683c3073e 0xb140b7816d0b56) (w 0x158432980710afe 0x17242e183870b82 0x194e3b582870ed2 0xd1a3a5c25d068d))) (q (q (w 0xd7a3a8c021004a 0x9a416747698626 0x170417186908ed7 0x1dd602082ca8d23) (w 0xd0a3bbc25d04ad 0xd7a3bcc021004a 0x194c2b087790d26 0x1df612e82c68ef7)) (q (w 0x1aa62e080710d51 0x1d9a3bfc6fd0b9d 0x1d46329875106ce 0x1aa42e08025059d) (w 0x1d442e28385062a 0x1dda3c0c6530ef6 0x1d9c16582cf0556 0xc5418486a90f02)))) (q (q (q (w 0x1d442e283850b82 0x5ba3a8c6530ef6 0x94329856104d2 0x19cc14882568ecf) (w 0x98c1a283150612 0x1dde2b0802502de 0x98c12b836306b5 0xcfc376829102de)) (q (w 0xe142e286930eee 0x194c2b087670b82 0xd023b3c0250ea2 0x3c3b38653062a) (w 0xf5c3bf47778ac2 0x58c25d816f0786 0x2f429480ad0b2e 0xd0418983af068e))) (q (q (w 0xa642b086530ece 0x19fa0b7c7770ea2 0xc241a0467f870a 0x1d9c329829104ae) (w 0x5be3a8877702de 0x843b383470ca5 0x8e4253416f82de 0x56c0ae840f0ca7)) (q (w 0x9c17182e9006e 0xfaa01bc16f059a 0xf8a0b7c4bd096e 0xf8e217843302fe) (w 0x1a2a1f5c1050731 0xfae15f83eb068a 0x1a2c3a8c105072d 0x1d9e1ab83550692))))))) (q (q (q (q (q (q (w 0xa6c1ab835507d5 0xa940b743558092 0xa1c2e4876706aa 0x170a0b7c5ab01b6) (w 0x17041c38357068a 0x68411c43558526 0x5bc0c6857e87d7 0x5be2d583550b92)) (q (w 0x95a1aac26b0691 0xe541a382a304f2 0xd1418483530ecf 0xe141c385c50b86) (w 0xc5432083468eef 0x17041a285610612 0x12ec37e46418eee 0x1a24247477b815e))) (q (q (w 0x171c0b4877b0b9e 0x95c166825f04f6 0x2bc25d83630726 0xdc187800e8d13) (w 0xa542b082bf0d22 0x14a4149868906b6 0x165c0988137026a 0x170c34581150afe)) (q (w 0x19043bb85c10512 0x14a4344839502de 0x45409a857f0b2e 0xa2432085c30d16) (w 0xde3bb85c102de 0x5be01b82c10edd 0xd24320c3150d51 0xad4162816f0d16)))) (q (q (q (w 0xa941ad4037806e 0xdc3bb85c082df 0x1a4418786a8806f 0xd642e082c7059e) (w 0xdc1a385c3070e 0x170435482ce8d13 0x17141a48385062a 0x1a2601b86890d16)) (q (w 0x95a3b7c691058d 0xd8c3b74777864a 0x170c34583870b82 0x1a2601b8689068e) (w 0x1584165801f0d25 0xe523b7c689006e 0x1a4c132877b8cfa 0x1dbc2e083870b86))) (q (q (w 0x19923b7c6890ac2 0x1dbc1ae877f8712 0x1d441ae476f806e 0x6d23c0c0370ea3) (w 0xaac33d478380be 0x1a243b782790f02 0xaac3bb83448edf 0xd7a3bbc25d06ba)) (q (w 0x1a4c3bb82cb0c82 0x170401b856104d6 0x1a2c34485c5070a 0x1bc35140378ede) (w 0x17042b086ed0cfe 0xd7c01b85c5070a 0x1714376867f01d6 0xeea320c0370ac2))))) (q (q (q (q (w 0x1dfc320467f82d2 0x1a8e15f83408d13 0x19043b7c109072d 0x1222320c0370d12) (w 0x60c1f04689889a 0x1dba3c0c489091a 0x43c01b4785864a 0xe6c08480368f0f)) (q (w 0x1a2c1c383630d22 0x19042e1878706b6 0x1e263b7868a8f0f 0xdc320878706a6) (w 0xdc32087888f0f 0x25c35482ca8f13 0x1e241b18691006e 0x170c1c385c10d16))) (q (q (w 0xb223c5c7870c82 0x1a4e349810d0046 0x1a44349878b06bd 0xdc2b0878906c6) (w 0x170c1c385c10d16 0x1a3a01bc7870c82 0x434167456185c6 0x1486290800e821b)) (q (w 0x19060eb81d90de1 0x12f425d83cd0cfd 0xd1419283968cff 0x5560aa800e8d17) (w 0xe5a347c2f504ad 0x1612348c39b0556 0x912349c583070e 0xe142ff46f18962)))) (q (q (q (w 0xe142c347878bce 0xb6c1c847898b06 0x45402482ce8f17 0xc4c1a2478d80de) (w 0xdbc147835c8f1f 0x1e4e19584448f23 0x90a3cac30d06b6 0x12ac12047978462)) (q (w 0x1e6e14982c68f33 0x12323cec3670949 0x186a3cfc4890306 0xd7a3d0c4950626) (w 0x11b4374416f82de 0x1e8e23384be8dd3 0x1e9613f8279078d 0xa6a3d3c1a90941))) (q (q (w 0x1ea61ad83590092 0xc023d5c4c50481 0x94c1ca8397027a 0x132425f47ad84aa) (w 0x105416a82b88f5f 0x6413e80348f63 0x10d23dac1810f67 0xbbc34747b787a2)) (q (w 0x1dd602487748d1f 0xb323dcc40307e1 0xb5c15c47bb80da 0x1efe05280ce8f7b) (w 0x11123e0c41f097d 0x18dc2c747c388b6 0x18b41e6862a8c6f 0xe3a315c58b0b1e)))))) (q (q (q (q (q (w 0x10a424447c585a2 0x1f261b583588f8f 0x162a3e5c3ef0f85 0x8c1a246378c6e) (w 0x7c16347cd8682 0xb441c547cf8596 0x1f263e587c88fa3 0x9ce3e682730681)) (q (w 0x9d23e5c06d0a09 0xe5213ac2c70f9e 0x95a3e9c2ad055e 0x1f263e487d58806) (w 0x1f523ebc25b066d 0xab41ca47d9861a 0x1f76368838c8fb7 0xf641e28175091d))) (q (q (w 0x1f8623c857a8fbf 0xf0c1e2802504e1 0xf0c31e83c88fc7 0x1f263ec87c88c7b) (w 0xb323ecc3d10911 0x115425047e5803a 0x155e2ab86ec8fcf 0x1f9a376c12b0afd)) (q (w 0x1fa626385870cfa 0x1fae226839f0889 0x1fb612b828f0e75 0x1f2a3f7c1290afd) (w 0x96c1dc47f18256 0x1fce02c80fc8773 0x12823fac45b0fd9 0x1fb43e487f786d6)))) (q (q (q (w 0xdd425047ed8fea 0x12823fcc45b0feb 0x66c0c847fb8cfa 0xa9415183948ffb) (w 0x1ffe1348340854b 0x1f5a400c3d1085d 0x8543d547d788ea 0x201610582449007)) (q (w 0x1fa63f484c10b25 0x5b21d5c1510755 0x5441d7416d8296 0x6460a68190875f) (w 0x7820c9c14d0325 0x53c0ef41e1829e 0x198e0a7866283bf 0x1ff23adc06f0eb5))) (q (q (w 0xed422847fd829e 0x114e1da845288a3 0xfea0a1c14302d5 0x92c183416b8766) (w 0xe960a483a4860f 0xe9a1d1c1490745 0x97c36b43a78292 0x1b5e26186e887f7)) (q (w 0xcd2374c4c70f15 0xddc3d6433588e6 0x1eb6265838c8f17 0x12fa403c4c70715) (w 0x134c000480988f2 0x135626a800089a7 0x54a000c4d10001 0x13840a944d189be))))) (q (q (q (q (w 0x93e274824e82a7 0x136226fc4fd09dd 0x13ec00044d989fa 0x138627b84e48003) (w 0x136a127c4f7049d 0x13b426944db89da 0x135627384d489a7 0x3a0a5c14b001d)) (q (w 0x544007415982b2 0x5360a6800e82a3 0x3a0a7c14f001d 0x15ac007415782ae) (w 0x139e2ba800e89cb 0x3a274c571001d 0x15e400744ed8a7a 0x13de2b7800e89df))) (q (q (w 0x582007c503001d 0x2c0b04007800e 0x3600681608017 0xe8a0b0c24d0749) (w 0x9341d343a3849a 0x5861d88160874b 0xe921d1c3b10745 0x11b431c43a58762)) (q (w 0x13ee1c287b0874f 0x1fea27ec3870fad 0x1f243f68257064e 0x110c15283f08a07) (w 0x14f63e487fa854b 0x1fb428187c90549 0xb2c02186c8854b 0xa96152853c8a07)))) (q (q (q (w 0x15fa29ec419097d 0xc343e1456b898a 0x15be15283ab04ae 0x15c60058007029d) (w 0x9022bac2150e61 0x11dc2bd45798e6a 0x1cd6057857a8c73 0xd723d8c8030a45)) (q (w 0x4141ae47c38522 0xd9434883950546 0x200e05783388faf 0x163a2b7c7d70add) (w 0xe5415682ef0fd2 0x1e4e19287928faf 0x1fa622383270895 0x12fa405c6cf097d))) (q (q (w 0x11b42bd480d8836 0x204632b84be901f 0x77a409c2150481 0x264252881583ce) (w 0x95c1ba844906b6 0x103a40bc25708b6 0x206e25288198352 0xc3440b47f58fea)) (q (w 0x4141ad481784ae 0x207e22b87d8903b 0x191a410c30b0ffd 0x1c1c21948238606) (w 0x3400386c8904b 0x2b408a48278016 0x1f6e3ed87e69053 0x15f4415c497097d)))))))) (q (q (q (q (q (q (q (w 0x195c152882d8b1a 0xbbc1ac86cf0626 0x205c1b282a50546 0xf540d081d0905f) (w 0x101c2178433094e 0x129c11587aa9063 0x205c1b283949067 0xa8c1ac482f905e)) (q (w 0xd943ed882e906b 0xc4c34947db902e 0xd9415182dd06b2 0xd6418c875a905f) (w 0x1a4e34982890596 0x1b24061826f0691 0x5bc1ac829101d2 0xd9441786930626))) (q (q (w 0xd962b788170fb6 0xdd422d82a50fe9 0x15ac2c942a584ae 0x95c152881f0ad7) (w 0xd943eb856f06ca 0xe8421d42a58cfa 0x15be20a84be86cb 0x1a4e2bd8473097d)) (q (w 0x10ea3ebc1250489 0x8542bc47db889a 0x205e02286c88af3 0x202a40fc303066d) (w 0x119c31d858d0926 0xc9c3a9879c905f 0x15fc3118301105e 0x95c1a78523027e)))) (q (q (q (w 0x163c15285910cf6 0x24c3644753822e 0xd6c02483450f9a 0x20e6184883786b2) (w 0xc0241dc67b04ae 0x19ec1cb8395026e 0x20fe24984be907b 0xcdc20782590e3d)) (q (w 0x1d6c3ce84a10352 0x20bc1818327061e 0x20ec2c28753107a 0x19ec12b8397072a) (w 0x1d4e152859108ce 0xd5c3ba87cf0d91 0x1d4e3a98592905f 0x129c11581350f61))) (q (q (w 0x1d643d4857f07fa 0x1ec633d8397022e 0x15fc09a85790a45 0x45c12b87b1064e) (w 0x164c3a9867b072e 0x1d4e24a84be8af3 0x148c2bf85750af9 0x45c09881350a7e)) (q (w 0x1c8c05f86c88aeb 0x15d41cb43438686 0x15d62c9867b0af2 0x15e607580e90d91) (w 0x15ea3d8c56f0b1d 0x7b4413483b88e6 0x12842528405107b 0x210622f879f091a))))) (q (q (q (q (w 0x210e12b85750cf6 0x128425287c71031 0x15d433d839508be 0x12822bac84304ae) (w 0x206622f867b9036 0x1632421c45f0941 0x7d4253480d901a 0x211e0fa8464908b)) (q (w 0x129a424c01f0691 0x1eb2423c4a1108e 0x14fc2bf884b8246 0x101c2508381109b) (w 0x15f40ed857a909f 0x214e05e834490a3 0x21561bf838104ad 0x129a42bc39f0881))) (q (q (w 0x135c27a48598342 0x216e0e6882689eb 0x4a4291485d839e 0x21861e983c290bf) (w 0xe7c21e486384c6 0x219e13183c290cb 0x218a434c263068d 0x9e4217486b8752)) (q (w 0x9fc218486d84f6 0x2f41a3486f8866 0x21ce1d483f090e3 0x21d622d830b0889) (w 0x5c400881f90285 0x9dc15d83bd090a 0x138412782d3079e 0x4620f85810b12)))) (q (q (q (w 0x4427587a3060d 0xa8414f82b68023 0x10c442e82fe8287 0x211c1298255085e) (w 0x11340fa84810796 0x5c62c984a70942 0xc7c04581430021 0x107c12d83370676)) (q (w 0x1b4432b85850b26 0x50e091857e8023 0x7e63e483d30c69 0x95c1ea886d0c69) (w 0x7d422d828f104e 0x128435888730336 0x1fb2127c3fd094e 0x93a13bc257061a))) (q (q (w 0xa7e20d858d06c2 0xad40b8c3fd02e1 0x1b4432b83610712 0x204420d858d053e) (w 0x1112008c0110b16 0x443d8429f8606 0x21ac3f640118cae 0xa3c1f842a18626)) (q (w 0x20e442342d387fe 0x1634150830787fa 0x105420d858b0b1e 0xc7e0088361083e) (w 0x12fa1e7c2a900f9 0xc4c41b431f863e 0xc7c233859109c3 0x4600883610b26)))))) (q (q (q (q (q (w 0x106c2c783070b19 0xf5442d431f882a 0x106c0b8858c89d7 0x10e42c78389056a) (w 0x195c2b785930f46 0xf4c3e8866682e3 0x106c2c5858d0d36 0x195c2b7858f083e)) (q (w 0x164c3d181710022 0x21cc14782768023 0x5c631a81f907a6 0x208c3f683fd10d9) (w 0x106c2c5858d02e2 0x15bc2c78585083e 0x12fc00885910cae 0x840b640118cae))) (q (q (w 0x199c0b9865f03f3 0x21bc13183d3078e 0xa8418f83fd0d36 0x107c20d858b0b1a) (w 0x442b784bf0b1e 0x5b2008c593101e 0x21bc32a83c702e6 0xc1c34d826307a6)) (q (w 0x66c0c842a187fa 0xd0a18fc4a7060f 0xc7e18f869b10da 0xc7c1848353108d) (w 0xeb41f883f30532 0x1332150c3fd0542 0xa8440640398072 0x441a885230da2)))) (q (q (q (w 0xc4c42942a18b26 0xd4429186d10542 0x1a6a008c5930022 0x443d842a184c6) (w 0xc7e07387688023 0x462c9880f0021 0x15f21a1c29906b9 0x442c88589892a)) (q (w 0x1e8e0f581de8caf 0x112c1ad84450132 0x1a408a47b18752 0x1414406c0bb01c6) (w 0x48c09585230a7e 0x203e2bf81170fde 0x11c1fb48118722 0x2044364829906ba))) (q (q (w 0xb541d487b10632 0x195c368824f0b1e 0xf2413d83c4849f 0x140ad816c8f63) (w 0x1ac414c81df0322 0x11140f5849910e6 0xea434d87b10896 0x163c16a88069023)) (q (w 0xd84408882302e2 0x161400884b3049e 0xe420b8c6570da2 0x125c2be424f85aa) (w 0x5c600881710b1a 0x8e2408c6250b1d 0x21bc22e81a101c6 0x20441fe8737094e))))) (q (q (q (q (w 0xd641ad82870fda 0x96c2be84970b1a 0x161432b81710b16 0xdcc42648118022) (w 0x2046368881106c2 0x19361fe864d0e6d 0x162c12d881f1021 0x161400884b302e2)) (q (w 0x126422241718da2 0x208e13783469023 0x195e0b884e10cad 0x20de1fe886d0681) (w 0x148a426c4970b1a 0xe2c1a88345017a 0x1a6c426858f05aa 0xd8424a85910626))) (q (q (w 0x442c986570afa 0x2e4364401182e2 0x26c18d40b9817e 0x1a3c1ca40bf86ba) (w 0xbd4177857482e3 0x442c38657872a 0x443418586909b 0x2176203884690b7)) (q (w 0x15fc311870d0489 0x163c2c4856e8e1b 0x164c2c884670cae 0xd722b7c0110b0e) (w 0xc6c004809b0536 0xd9c2b7486b8f52 0x2aa2b7c0110b0e 0x23606b80d9011a)))) (q (q (q (w 0x164c1ca82f70e19 0x442c3856f054a 0x21342c7885b022e 0x46008858706ce) (w 0xe3a06cc0c31045 0x11bc3e0456f85aa 0x5ec247470d8b16 0x10fc1eb86888f83)) (q (w 0xd6c3c8830304ae 0x89c118853e8d13 0x210434480db01c6 0x15f42bd847303b6) (w 0x164438680110afe 0x163c1ed86668afb 0xe3a344c2d105aa 0xdcc29f86890286))) (q (q (w 0x442be83610d36 0x106c349457d8b0e 0x106e2be85910b1a 0x1282012c02502d9) (w 0x941e1457d880e 0x162420d4025878a 0x1f7c012441b8b22 0x1c361ff83f08d13)) (q (w 0x642426c3db04ad 0xf5c1e1485b808e 0x219e1eb886690ef 0xd6243cc17b104d) (w 0x1b6425340bf817e 0x1f5425346d9880a 0x1b6442d83f68fab 0x396072835a8db3))))))) (q (q (q (q (q (q (w 0x1a2242dc17502d9 0xa3c3dc487b87a2 0x1b6636c835c8f73 0x163c20a86930b21) (w 0x162420d83670cae 0x8dc25344158b22 0x10c22c4c4050837 0x195e1fe83dd0f82)) (q (w 0x15d242fc85f0afd 0x148a2bac25304aa 0x199a39ac2190e6a 0x8dc413487d8d1e) (w 0x1034253487f846a 0x10cc0e685049103 0x162a441c2d105ae 0x1a6c3f346398c72))) (q (q (w 0x1eb609487ac910b 0x221e20581cd086d 0x222643f81430a7d 0x222e0f2809903bd) (w 0x223615782a706b1 0x217a447c2ab04ad 0x21e242fc827042e 0x21e621784350802)) (q (w 0x80c11588890481 0x14fc091838e9123 0x15fc44884a506e6 0x12343cf858705aa) (w 0x2246008841508aa 0x2224449c4090945 0x220c41e489590be 0x1f9a441c3fd0946)))) (q (q (q (w 0x1a6c44bc257080e 0xeac2228899861a 0xf6c44a838f1106 0x161c448858f07a2) (w 0x115424684890f3e 0x20f2441c011082a 0xd843f384a50352 0x11543cf848d1106)) (q (w 0xe5241ec011082a 0x122413f888386ce 0x105441e82a508aa 0xf442c540118022) (w 0xa962c684190d9e 0x2fa20ac2690785 0x67c0c8483d8512 0x9ac31f83469123))) (q (q (w 0x94c22f87808c7f 0x106420a858a9137 0x22762c683af054a 0x1b2244fc32704ad) (w 0x114a450c06b00ce 0x228e21d844103c6 0x217c44484050945 0x7260e484d6914b)) (q (w 0x160c1498113059d 0x227441f48a78022 0xd1c453883f8b1a 0x164441d858504d2) (w 0x2fa44ec0110b06 0x18ea454c69b1082 0x22a2455c32b064e 0x22b614982c704be))))) (q (q (q (q (w 0x216a401c34d1005 0xf5c167848f003a 0x22b4454825f0f4a 0xccc00885830526) (w 0x124c349489d913a 0x206412b46938b1a 0x20f612a883c9033 0xf5c1e8869b1032)) (q (w 0x1a22456c3af0d12 0x22741d78693054a 0x10c0c842a58b22 0x9fc24446938596) (w 0x1b6434d889d8932 0xfc41fb819f0d26 0x160c2c2883f0526 0x67e2c8883b0022))) (q (q (w 0x2fc349c4990911 0x9d4163825304f6 0x20fe1d6829307e2 0x20fc36c889d1151) (w 0x20fe1d6829307e2 0x227634d884304ad 0x22a62c684930a79 0xeb40cf8333107e)) (q (w 0x160c41d82a50b16 0xb320cfc5910022 0x9a433c863f102e 0x205e42a835c854b) (w 0x9a41528097068d 0x155c1a342a58ffe 0xfdc02182ca8aaf 0x229c1a3483b852e)))) (q (q (q (w 0x20fe008858304d2 0xeb412e869b0db1 0x22be1498679058e 0x1a6c12e88a70cbd) (w 0x22bc41f83ad0db2 0x229e00885830526 0xe34457c7f10afd 0x22c600885830596)) (q (w 0x160c14986d10fa2 0x1f2c16548b38022 0x1b4440382d105b6 0x67c2c3858f114e) (w 0x1f2e00885830526 0xa4c41f83ad0cd1 0x22cc3e580110b06 0x148a334c19f0b0e))) (q (q (w 0x2e61a883470172 0x1d6a386c28b0e19 0x20ba3e5c63b062a 0x18ec1ae88078136) (w 0xa942c1482f8526 0xe2c2c3483f8022 0x5b241fc83f05a2 0x5e441f80b90006)) (q (w 0x161c13484150792 0x19a41d7819f0b26 0x5b241fc0110b06 0x22ce0bc88a7803a) (w 0x160c1e483c3059a 0x3a41ad48b58022 0x22de12b830f0d36 0x22d4136825f0d92)))))) (q (q (q (q (q (w 0x160c4588289052a 0x1cb2458c3af0022 0xf2c21484810d36 0x1f44458448188ce) (w 0x67c2c3883f0da2 0xa542ab472d8cd2 0x14f42c54557858e 0x19a42c684930e5a)) (q (w 0x16440cf859308ce 0x14f612e87ec833f 0x1b243f6831104ad 0x2292334c26d04be) (w 0x11541c6848d0f3e 0xb9c41082568e5b 0x1bb4152850505c2 0x22840d5807c8fa3))) (q (q (w 0x222414183170946 0x1e7c3c0844510be 0x14141d5848d0912 0x45c16882db054a) (w 0x442c1838d0716 0x164c39684550b1e 0x201a410c587033e 0x1a6c40c483f855a)) (q (w 0x15e4166868104be 0x442c1880f00da 0x1414168838d0e5a 0x217e2c7838b05b6) (w 0x442c186470599 0xd4c40d87e69113 0xb2240dc4550512 0x274450881b0c8e)))) (q (q (q (w 0x11d422284470606 0x141442f858b0756 0x16141c582d105b6 0x164c22a872d1042) (w 0x67c2c380110b06 0x9fc16342c98b1e 0x1ee413b825f0c6a 0xd6a13bc3a90526)) (q (w 0x116c18684490132 0xa2434d82570d92 0xb2c136825f052a 0xb6c282806d059a) (w 0x442c1838b05a2 0x18d60cf858f0b0e 0x1cb612e869b09c1 0x160c1c582d10aae))) (q (q (w 0x1fac31545578022 0xb3412c881f0c6e 0xb4416d850500da 0x163c00885830716) (w 0x155c2c2858b08d2 0x67c2c382c90c6a 0xb443e8838e8593 0xa5c1654557854a)) (q (w 0x14f629e83408c57 0x1e0413d827f0f35 0x1224008858304ee 0x18d62c9819f08aa) (w 0x161c00885570b05 0x1f842c28639033e 0x18d4367882c8aaf 0x1cb431045578aae))))) (q (q (q (q (w 0xb242ab847b0da2 0x67c2c380110b06 0x155e16f87168593 0xfd416f863f0a05) (w 0xc5c18587c904ae 0xb943be45038a7a 0x18de18b83448c6b 0x1224247845910f1)) (q (w 0xf6c14b850288b3 0xc5c31f84590d92 0x14f418585570a7a 0x140e04a866288b3) (w 0x1fb229ec17b0869 0x1e4a31cc737064a 0x95c3f386390756 0xf6c3ec82df0f8e))) (q (q (w 0xe3231cc4550912 0x1154246879f112a 0x10cc0d084a28e2f 0x79420388270e5b) (w 0xeac43a844704ae 0x1f643cf848d08b2 0x18e422a848907b6 0x209c204872c83cb)) (q (w 0x16141a68523042e 0x1e7c31c871703ca 0x161c2c98455091a 0x442c182c9033e) (w 0x1b2400e83c883cb 0x95c3348311059a 0x1fb41d4870d1076 0x116622684488623)))) (q (q (q (w 0xb1c02280b90719 0x442c180b9859a 0xeac43a82568c73 0xf8c3e48669880e) (w 0x442c1863904d2 0xf8a31cc7c508f6 0x1292188c3fd0622 0x18e43ee470d86fe)) (q (w 0xc5c391463988f6 0xf8a38bc2cd1142 0xc4438b82690cd2 0xbb43dd466985da) (w 0xf8c22e84ea8e2f 0x101c427842f0866 0x1c32275c6d105da 0x50c413853f03ce))) (q (q (w 0x10bc21a8409039e 0x116c22484450782 0x116c40f84450756 0x1c5c12c84eb04ae) (w 0xc4433485850da2 0x14142bd82ed08da 0x18e43f786ed0a46 0xc46008858308f6)) (q (w 0xc44172825d0171 0x112205cc0110b06 0x209c364845d03ba 0xf1c20486cb003a) (w 0x1f720eec3d3085e 0x21ba05cc47b0172 0xb943dd44eb87fa 0x117414f88888c73))))))))) (q (q (q (q (q (q (q (q (w 0x73c2bf88270fe2 0x199c33084090756 0x98443685850da2 0xfec31c825d04f6) (w 0x14142bd803108da 0x2e43f786ed0a46 0x11ec188825305ca 0x442c182c903ca)) (q (w 0x202a05cc19f0b0e 0x9b4167419f88e2 0xb441c8858683cb 0x160c05c8361105e) (w 0xc3c1ad429f8022 0x39618c80e48593 0xb941e987e5078d 0xc34364825704da))) (q (q (w 0xd741ad82950512 0xd1c04b87fe8623 0x5cc1e343fb84d2 0xd1c0bc81f88af7) (w 0x7e613483c90786 0x217231cc44d087d 0x864247466184aa 0xb3a1ecc3d90cd3)) (q (w 0x2e41b082930f96 0x1bb6008858304d2 0xb3a386c77902d9 0xc5412b82890eb6) (w 0x9fc134870d0612 0x10541e482a502f2 0x160c13486ed075e 0x210436842a58022)))) (q (q (q (w 0x161c149829f017e 0x442c180b906c2 0x97c43b4415854a 0xafc365816c8ddb) (w 0xf441e183c504da 0x67a386c6ed1032 0x161420a858d0926 0xd6a0cfc591054a)) (q (w 0x2e41b083030222 0x1c5c24082cc8e2f 0x164c2c883c307a6 0xc0c1ac82890e1a) (w 0x2e41b08415075e 0x67e0088583033e 0xd6c0cf826d0af1 0x442c183610606))) (q (q (w 0x3a43ad419f8172 0xf2445983c28903 0x160c1668415075e 0x161423886470022) (w 0x192c0cf8591054a 0x22b4368419f8b0e 0x161c1528415033e 0x1b620cfc0110b06)) (q (w 0x2e41b088a90526 0x11bc1d680110b06 0x67e2c8819f0b16 0x67c05c836109c1) (w 0x1a0441f888c854b 0x105625281a9081e 0x138613b84550fce 0x9de13b84150941))))) (q (q (q (q (w 0xa24340880706b1 0xc64240835a882b 0xb3437485051142 0x161c20a825704be) (w 0x160c0cf80b906c2 0x9dc22d864b0022 0x2e41b085870b1e 0x9de0088583033e)) (q (w 0xd6c22480991029 0xc4417288068903 0x1204186831904ae 0xc4625084a5080e) (w 0xf0c14a844303b9 0x97c1e982c7059a 0x155c22d841504ae 0xd8413b831108b6))) (q (q (w 0x67c00885830172 0x11543ec84e083bb 0x442c181dd0da2 0x67c05c83610b0e) (w 0x106441641dd854a 0x161423a829f0b1a 0x7760ee858b054a 0x8e213bc2610599)) (q (w 0x129443f82170352 0x1f9c3cf848d0a46 0x1614368834d08aa 0x161c0cf82a503ba) (w 0x3420cfc0b906c2 0x37c08a41dd80ea 0x2dc14a86c8853f 0x38c08a880f06ba)))) (q (q (q (w 0x160c3f78523022e 0x67c05c83610022 0x161c0cf88af0b0e 0x50c29f80110b06) (w 0xd0205cc587033e 0x10ba0a1c31304ba 0xe5433e83db0d26 0xa962b08882833f)) (q (w 0x442c180b90aea 0x2e6230848c8023 0x1282188c4cb0afd 0x1a3c22f83750852) (w 0x1056347845f0912 0x120618888830b0d 0xc4400844e18022 0x13242bf45058b0e))) (q (q (w 0xcf229fc0110b1e 0xc0c0f688270e6a 0x162c3d4849104b6 0x1cdc2c284090852) (w 0x20e444e87d90f3a 0x1a3c17782f508be 0x12b428283670a7e 0x15ac27085830022)) (q (w 0x210440c44e18022 0x158417182e906c6 0xc442c3848105ba 0xd8e1b387588623) (w 0x130c26085870b1e 0x4427083110b26 0xc461cf83ba8023 0x52a154c2a900b1)))))) (q (q (q (q (q (w 0x1562240c021012e 0xb141af44e181be 0x16a2282c3150692 0x2f4292453f842a) (w 0xe242d4869d06a2 0x15d61d483f68ad7 0xd541358357059d 0xd5607084e084d7)) (q (w 0x1342270c1c30485 0x95a2bcc1bd037e 0x1d821bbc37b06ee 0x11bc3a9437b86fe) (w 0x1ed40c2848e8aff 0x2c2ac458b8f66 0x71c0e4458d801a 0x726003858c838f))) (q (q (w 0x12922c6c41f0b35 0x26c1ac458f83ce 0x8d4252459386ba 0x192e17583988c8f) (w 0x1f4040817d0f65 0x3ec04780fe8da3 0x6840d284a68db3 0x1c360d084328dd3)) (q (w 0x3dc07c81a700b1 0x1a0412f82568e2f 0x1cd60c683e88e47 0x6da3a9c69b06b5) (w 0xe7c1f6476182c6 0x1df617282c68ef3 0xd1a3dac7db0911 0xf223e2c3410902)))) (q (q (q (w 0x6341f647058e0a 0x1f2e15182fe8f93 0x12c43e8c20b0481 0x7f23eec2310fb7) (w 0x2540a747e18416 0xd74192888e829f 0x1e8c22247e586be 0x1bfc01b47a38896)) (q (w 0x1f4611887d08dff 0x180c3f5c3130895 0x112a3f6c1d503b6 0x1fbe189844503d6) (w 0xc4c3f781df0895 0x1f8625d87e08fdf 0x1fc607580e90e89 0xf0c1e4817902d9))) (q (q (w 0x201e134834682f3 0x17fa405c0e10229 0x1f72407c229031a 0x47c3cb481b8236) (w 0x207e05080d28f2f 0x70430082ed0a25 0x12ec0ff48218386 0xb3c14383ec904f)) (q (w 0x20b625b84bd00da 0xe7c41687d70a25 0x161c41084b10792 0x31404987e48faf) (w 0x20be1368269057e 0x17fc149810d0fc9 0x31c3d2882f0fae 0x15a403881e4821b))))) (q (q (q (q (w 0xa4c3f280eb01d2 0x1bee07586fa83cb 0x1f5c13682c3022a 0x1e940f285ff021a) (w 0xafc37d87e4821b 0x2dc2b442bf84da 0xa5416081150176 0x1e5c2a542c18fca)) (q (w 0x1f5e25880e30b66 0xb04298820b0219 0xe7c41685130fae 0x7942ff82bf0792) (w 0x58c0b485fd0f4a 0x16ca086c5871042 0x1e940f285ff031a 0x5a42fe8163021a))) (q (q (w 0x95a086c5870b3e 0xd7c12f82af061e 0xa4c3cd83f506ba 0x6d40c3818d0bfe) (w 0x144c34281c10b66 0x12f402e806d00e2 0x167c0b485fd056a 0x1d4a15fc10d0b0e)) (q (w 0x97c14a8569012e 0x45416682cb04da 0x167c0b485fd057e 0x1b6a15fc10d0b0e) (w 0xafc37d87d780e2 0x161c0b485fd021a 0xa4c407410d8b3e 0x36c2c384b70f9e)))) (q (q (q (w 0x16cc071854b0462 0x12c412142bf8df6 0x1e0433f8604901f 0x794455839f0bfa) (w 0x6342ff829307ee 0x6cc3008587030e 0xbb417082e704ae 0x2084407811f0a26)) (q (w 0x16cc2a58231057e 0x167c2c384bd01c6 0x9fc24741e5821a 0x82c29882c1057f) (w 0x7942cf82030d3e 0x7fc02e88288583 0x12f441082c1036e 0x4342cf85870976))) (q (q (w 0x73c041410d83ca 0x16420780710062 0x15a412b80a9000e 0x24419481f70356) (w 0x12942538293052a 0xd6c1ae80f901f6 0x8c42a5868106e6 0x794258823f0456)) (q (w 0xa542b442c1821a 0x45416580bb016e 0x1e5c40f854a85c3 0x1c408985130d0a) (w 0x82c29882e100da 0xad425882c10406 0xb0608681e50b3e 0x61416682e10f65))))))) (q (q (q (q (q (q (w 0x144c21a806d0106 0x6ec0e181c10c02 0x7942c3810d0582 0x1a9c2b4410d8b66) (w 0x44c343806900ca 0xb0600f834683cb 0xb8608681130d0e 0x12c43cb83730a95)) (q (w 0xd742c381c10b66 0x144c1708073008a 0x1c3a0f2c10d03ca 0x12ec18982e18e7a) (w 0x14c410580ad0b66 0xb9e3888687017a 0x16cc38884bb05c1 0xb843bc87ee85c3))) (q (q (w 0xa1c14c8787031a 0x1d1410582e706be 0x30c05e80c10a62 0x12f40f28115015a) (w 0x1c443438587096e 0x1d0a0f2c5b3021a 0x89a170c1690976 0x1d5c170839f0fda)) (q (w 0x12dc1a4825904de 0xb8638886870b0e 0x5a42fe826f0791 0x1b8438742e782c6) (w 0x152c11882e10626 0x36c07187f1021e 0x12dc38885b303ca 0xfc2086c10d0d0e)))) (q (q (q (w 0x17120f2c3f71122 0xb042f0410d821a 0xb0608683850706 0xeb4170c86904ad) (w 0x1e1c1fa83f7055e 0x143c1ae86f5031a 0x158c03280450086 0x178402e8309062a)) (q (w 0x16bc01b85830706 0xb0408683850222 0xe142f083450626 0xb06089810d0706) (w 0x19fe29780c10a41 0x3a340c2690791 0x1b4037875b0dba 0x97401946dd80e2))) (q (q (w 0x1b74101834701ae 0x1b4007810d0256 0x1bc038856702aa 0x148408982c1006e) (w 0x159e160807100de 0x24434d827d01a1 0x1bd6162859306be 0x1cf6163828101a1)) (q (w 0x1976149865d0be9 0x70425e82570e7a 0xc3e18780910a22 0x94414487e5058d) (w 0x12f432e835e8e7b 0x1cf4187465d8382 0x1a9432e852f0dea 0xdc282868d0a22))))) (q (q (q (q (w 0x4341c1856701d2 0x44c160806d00ba 0xdc38d86e6861f 0x141434685110b3a) (w 0x1b4086838301d2 0xc3c06381130582 0xdc10586dc8a0b 0x49c038806f0ab2)) (q (w 0x1c41878505001e 0x434160806f00da 0x34c18480aa8583 0x80c105852110a6) (w 0xc3c0918730861f 0x15642ae84ed02b2 0xd1c00c80d6861f 0x1cc4101820b0a5a))) (q (q (w 0x1c442d785470246 0x4341c2830f04d6 0xdc08a80eb01c6 0x7dc05540198582) (w 0x1c6c069848d065e 0x45407182030d32 0x9ae08683830b3a 0x1cc2187c259077d)) (q (w 0x1a942a4812304d6 0x45407180370032 0x66160810d0706 0x43408e87dd0d49) (w 0x634324426b806e 0x4341c1871a8a0b 0x17cc0b488268acf 0x1f6a32ec5850f4a)))) (q (q (q (w 0xd6c19480f90456 0x4a432e885504ae 0x38c166873d006e 0x14bc2b3826b0a92) (w 0xb0405d80210046 0x4341c18687015a 0x159e13c87e484d7 0x3ac32ec2cf0596)) (q (w 0x9ac2ce46dd852a 0xe0c34386dd0cda 0x9ae00c82c1021a 0x15640b484bb0dfd) (w 0x52c0a883c909ca 0x2154276466d8dba 0x15741ad81290fba 0x97419f810f006e))) (q (q (w 0x2f433f80ad0cda 0x30c36e85590706 0x19b606186dd0d92 0x3ea364c34104d5) (w 0x98c12b46dd86e6 0xa641d5832b0dcf 0x11241ad816f0d92 0x1c3c18987690fde)) (q (w 0x16bc3f081d503b6 0x1fc4388852d006e 0x2f4061866d0ac6 0xe1400c80ad04d6) (w 0x152200cc2c1021a 0xd6c09487dd06e6 0xdc352859d0a5e 0x45406080b7012e)))))) (q (q (q (q (q (w 0xe0c160801901d2 0x9a40bc4019821a 0x161c0e185c4821b 0xb06082801884d7) (w 0xb3a2c3c1090031 0x2012336c2cb0eee 0x5a41de46c98386 0x1bfe13483c68deb)) (q (w 0xd14184874b04ad 0x1cc4144866c8e63 0x1f92160c2c10b0e 0x9ec1a3466d8cbe) (w 0x80c24787128e63 0x10d40dd86f10e7b 0x1c4408b869b0e62 0x414336835d006e))) (q (q (w 0xe142f482c10032 0x1cf438846f18582 0x10d40dd873d848a 0x1bc4300869b0e62) (w 0x45c258835d0cda 0xdc1608019020a 0x45c258873c8cdb 0x1db2378c0370032)) (q (w 0x1d141d7878705ce 0x1cc412b8291051e 0xc243c484bd0de2 0x1c441a283130b66) (w 0x14c43e8854a85cf 0x7042898133025e 0x45c25885b305ce 0x6401b87110f12)))) (q (q (q (w 0x95c148856285cf 0x1d5c1e4886304de 0x12f63c4816302d2 0x7ec101848d0e25) (w 0x10fc1cf844d097a 0x12ee25b84bb0882 0x8c4296812d0a8d 0x17a40ed84ba897b)) (q (w 0x19b417383850b5e 0x1c3c18483030e22 0x12ee16083450626 0x45c36484bd0485) (w 0x12c41c285af0386 0xdc25d80190e22 0x1a6a25ec2c10f12 0xb9c378835d0e62))) (q (q (w 0xdc25d81c3097a 0xb043c48019020a 0xb9e02f81b68583 0xb062c386a70581) (w 0x12343cf81ed0435 0x12f60c682248977 0x161e0c684b70449 0x19b600e801f0791)) (q (w 0xc3a378c2c503c9 0x42c160430f82d2 0x1a3634682c18032 0x1c3e071837306b9) (w 0x1c4600180090189 0x1972389c1c3006d 0x1c9616086870e4a 0xdc00c8117101d))))) (q (q (q (q (w 0x14bc364859c8e7b 0x1cf41188549025a 0xe0c38986a5006e 0xb0400c81170962) (w 0x1b242cf47138d1a 0x1a3400c81170962 0x152c09685310e26 0xdc38980190462)) (q (w 0x1c4c135873c8e87 0xc9418d426b8e86 0xb0413586a48e27 0x17dc1c1860084d7) (w 0x17f2135c26b0582 0x2443f9473d82d2 0xd6c25387470812 0x15240978373094a))) (q (q (w 0x17e437c822b0462 0x102405487f28df3 0x129c072832708ba 0x4bc1b984a506b6) (w 0x8ac1188549025a 0x7043a6871a8e87 0x45c25882430482 0x167401b868d0032)) (q (w 0x9843a4471b8582 0x1be43a1871a84c3 0xa2414a85f5031a 0x12dc2ce865d0e4a) (w 0x42c343826b0d1a 0x6408286a5006e 0xc343a944b78582 0x20441ad46f984ae)))) (q (q (q (w 0x1c8c43683190756 0xb9413082cd0ad2 0xa2439286f904a6 0x12dc1c1865d052a) (w 0x64082810b04d6 0x17fa135c2c10d0e 0x41408587250b0e 0x180c0ed868d0032)) (q (w 0x167c16086a504d6 0x1f82085c4b70706 0x152c0968531015e 0x180c0ed810b0462) (w 0x12dc1c1859f04d6 0xb0400c80370d4a 0x42e1e883c48033 0x62135c0af0df9))) (q (q (w 0xf6c21742c1872e 0x274331848c896f 0x161e22a8447088a 0xa9e1f982a707ed) (w 0x167a127c4c7049d 0x11e440146638e7a 0x2c00384e68d0f 0x2c003855c8d1b)) (q (w 0x3433946a5801a 0xe3a37ec0070016 0x1ec4138471b85ae 0x1c8e1d483c884e3) (w 0x1c962e3825b0b85 0x119239ec3a90789 0x10141f947438eaa 0xb5c16d85e88e8b)))))))) (q (q (q (q (q (q (q (w 0x1d26347843485b7 0x128a3a5c3fd0861 0x1143b4474d88aa 0x1294157840e8eab) (w 0xbdc12b42af8946 0xcac44742f185e2 0xa64073835c8eaf 0x1db612a82fe8eb7)) (q (w 0x1dde1fe88450e6d 0x1d5e2518757094d 0x12fa3bcc3d10861 0xf6c34d47878996) (w 0x1f461fe84a28f13 0x1ff23edc2f904ad 0x1f7635888730096 0x77a3f0c3a90b0d))) (q (q (w 0xf5c12b47ed813a 0x1fce14982ca8fe3 0x1ff62df834f0a4d 0x200e1a5834f0a61) (w 0x200c29d834d0c09 0x17bc1a8852e9007 0x94c12a8300900b 0x200c40285fa901f)) (q (w 0xd0413d8272900b 0x9f613e80329023 0x166a323c45d0c8d 0xe5a40fc5a505aa) (w 0x2b406b436986d2 0x209e1b985409043 0x1b72231c46304ad 0x48c12146dd81c6)))) (q (q (q (w 0x2ec2ac48298462 0x154329482d816e 0xfc15442b38566 0xaa622d87f6807f) (w 0x15c23fbc2f3110d 0xb9425b4571801a 0x93e1c2824e905f 0x1cd22b7c4c70add)) (q (w 0x130c4094735892e 0x20e61c383369027 0xaca41dc4c30721 0x1314412405780ae) (w 0x1c1623687048567 0x1a1a3dac4730f69 0xe142b743838706 0x15be20e8734870b))) (q (q (w 0x204a343c4c90d91 0x132432746c98252 0x15e15880568e6b 0x1972158c01b1091) (w 0x4742a248138526 0xf143d883e4904b 0x1be434d87c2907f 0xfc402581909083)) (q (w 0x6640c843f187e6 0x211635888730096 0x178a130c07104c1 0xf22424c51305b2) (w 0xa5c267427184e2 0xa0c01a484f8006 0x10243a1889290bb 0x2c00681508e87))))) (q (q (q (q (w 0x340a5485f800e 0x21de18987cc90d3 0x19fa43cc3670031 0x148233fc3330186) (w 0x21fe003800b001a 0x13da3d3c7a70949 0x221e006800b000e 0x222600680070299)) (q (w 0x3400580070ac5 0x17940b4859a911b 0x101c3ab8432911f 0x108420e860c9123) (w 0x15be1d0856e9127 0x1b8244ac3d10049 0x19f41cb46e1892a 0x11dc0b487329143))) (q (q (w 0x22a602f85ea914b 0x22b624a84930b71 0xef2457c4770c21 0x7f21dec16908ee) (w 0x168a458c1db08e6 0x15a2459c595031a 0x22d6005800d000e 0x3a45cc4730e65)) (q (w 0x1c27248bb8016 0x17f245ec00b001a 0x167c2d985ff0a0a 0x3434645059126) (w 0x16a40b486128d1b 0x23061768434917f 0x1882461c27b0c41 0x76410048c584f2)))) (q (q (q (w 0x1afa044c089118f 0xf4424748c988c2 0x23362ab86669197 0x1292376c6ed04ad) (w 0x23462a488cf86e6 0x234e23984790bf1 0x188e3b286230b95 0x1d96211841d0bcd)) (q (w 0x187246ac17b03a5 0x74a46bc4c9098a 0x2366040807d02fa 0x236e10b82191119) (w 0x237612d841f0575 0x6ca46fc1350735 0x1ec412b48e18312 0x1ae03586da91c7))) (q (q (w 0x1f3a36dc2930b25 0xf4424547cf8526 0xffc14583f48917 0xffe0b183a68517) (w 0x1ca2472c2f10735 0x21bc34d48e7898a 0x23ae22a879e91d3 0x114a414c4cb1051)) (q (w 0xbec1ce43218642 0x114e0988396873b 0x17e2476c4550949 0x108425f48ef892a) (w 0x6341d248f188ee 0x4c00a81b9077e 0x15e426f84d9016a 0x7fc39981d703b2)))))) (q (q (q (q (q (w 0x89a00ac16903f6 0xe6a044c1d90112 0x14440ecc13705f6 0x13660e181c10bee) (w 0x7ea479c7330bf1 0x12e439948f582ca 0x84447a41b18362 0x1b2400a823e8423)) (q (w 0x23d621084770996 0x38c43787910df1 0x48c2fb854907fa 0x8fc12081bb0386) (w 0x1a6447a48f78996 0x17bc2b285f10bf6 0x23c247ac59d0b86 0x16742f784cb0032))) (q (q (w 0x1d2c1ed888491e3 0x6ec0e185f707fa 0x23e610186a0910b 0x17d42fc8885047e) (w 0x23d44788497092a 0x170c26585850b62 0x1f743f448858bde 0x10cc43785570eae)) (q (w 0x17841fe83a9108a 0x107421185f70bea 0x1ac23eec585082e 0x61c0c685f507fa) (w 0x136c05a80130372 0x6f40eb85f702a6 0xe9c0ff81c3037e 0x1f7404486c9047e)))) (q (q (q (w 0x16742d885650be2 0x23cc2f784cb0b0a 0x17d2044c59d0b62 0x137c0b088f707da) (w 0x75c3208579007a 0x6f40d782250452 0x174c21c87dd047e 0x132c2d885650be2)) (q (w 0x5940b385f30bde 0x8fa01ec5850b3a 0x76c11280b5835e 0x16c4044803d0bf2) (w 0x17bc26585850b3a 0x23dc2fc40898be6 0x22424b85f5092a 0x1a6444285fb0cb2))) (q (q (w 0x16c42c285ef0b86 0x70c3bc85f68113 0xfa40d983f90376 0xe7c1d485f5031a) (w 0x101c12b41618b0e 0x5860b085f2830f 0x1f740b088f90079 0xf62d885850be6)) (q (w 0x12240b0c45f0aad 0x1af42f083fd1002 0x17cc20b84230bee 0x10f419084408373) (w 0x135c26f84f90746 0x75e104820509a2 0x6240eb80b503f5 0x234c0ed84bd044a))))) (q (q (q (q (w 0x15942f8803d0bf2 0x132c2c2859d0b62 0x17e201ec47b0bde 0x125c24a85f50fc2) (w 0x22142f98089007a 0x114201ec5c30b62 0xd4436b87ad0646 0x6fc26b84f9002a)) (q (w 0xe9c399821f0366 0x8b4117842102d2 0x21541e988cc802b 0x17841fe84a706fe) (w 0x107421185f70bea 0x542f984bf082e 0x16142ce85650be2 0x8ac2f784cb0032))) (q (q (w 0x16c401e82310a92 0x1a6432c85fb0b86 0x2260b483a6802b 0x17cc1d483ff0f61) (w 0x116c20182570112 0x17e41b984a5094e 0x125c24a82210bea 0x16142ce85fb002a)) (q (w 0xf411885490456 0x23b200ac5c30b62 0x113446840b586e6 0x4c269808b087e) (w 0x54c0d981b70316 0x1ccc10082090476 0x5a405a85f903b6 0x17c42e984770842)))) (q (q (q (w 0x8b4117822b0aca 0x17d2009c2310a92 0x234c25f841d0372 0x132c00c8013016a) (w 0x8c42a4822b0bde 0x234422a85f88027 0x8c400a8013092a 0x16c42e1803d0456)) (q (w 0x10f2009c5850b3a 0x13c40a983a3089e 0xf61fe8432802b 0x238a045c1370739) (w 0x144205ac3a908b6 0x45c092839b05f6 0xdf422941b9847a 0x87e118854903af))) (q (q (w 0x4d4114c66f1141 0x8bc0dc852e845f 0x136411f84c90bee 0x1a0a0dcc21f0b0a) (w 0x82c297821f826a 0x16742d885c30372 0xea413840138026 0x1c84023865c8373)) (q (w 0x9c614981e507ee 0xbee0cc81a507e9 0x10cc21a840b1099 0xbce17987da8643) (w 0x14c04043218642 0x7c40f684a28647 0xe8e17c874e873b 0x5aa05ac4030169))))))) (q (q (q (q (q (q (w 0xbe421a416b89ea 0x118415743e987a6 0xffe1b08384855f 0xe5a205c13f0735) (w 0x704394413f827e 0x113e1018706887f 0xcf2228c3d51181 0x18c226bc2470496)) (q (w 0x6843bc44d984b6 0x108c2f144db8352 0x13c6141803289bf 0xb6c28782d50a31) (w 0x108c21085e485b7 0x11e423a85a089eb 0xf740e784348a23 0x14fc292456585da))) (q (q (w 0x1dcc294453f8e12 0x2c44445858e12 0x118410b848c8bc3 0x17c62108726842f) (w 0x17aa2fdc20d0c9d 0x1e0a34cc5e70926 0x105c2f446b18382 0x83428346bd8846)) (q (w 0x9040e086d78a3a 0x17c28547098486 0xcbc05547278b82 0x132c2e1408f811e) (w 0x96c37a45ef8bde 0x1cce43787ca8deb 0x193a191c1cd0645 0x14c07d47738996)))) (q (q (q (w 0x1c00688ba80a7 0x1e0e17683228ef3 0x20620d6c22b0359 0x12542f547ad880a) (w 0x14e11b80528fb7 0x28e051823501f1 0x10d2385c70b0c31 0x8c428047dd87aa)) (q (w 0x17ee26285fa908b 0x1382228c1cf08a1 0x4ac280484d8992 0xd2c24248858246) (w 0x1362444c4cb041a 0x8342f644d988f2 0x11dc2ce48bb8b36 0xe12288c5110be6))) (q (q (w 0x8d435245f38246 0x3427448c1846e 0x151a466c00b000e 0xe7c37548d18246) (w 0x23c624a85aa91c7 0x139a479c1990bc1 0x1c005800d08e6 0x11bc2d048f58392)) (q (w 0x22bc2d348f788e6 0x125c44348af91ee 0x125c30b48fb8d4a 0x179a47ec8ad0b7a) (w 0x18622f3c5af092e 0x34247fc5bf092e 0x125c2d149018042 0x11b430e49038b2a))))) (q (q (q (q (w 0x11dc29949058b4a 0xcb405449078a4a 0x792196c0f501f6 0x15c435749098526) (w 0x185424b85ba9217 0x243e1fe83f0921b 0x24462db84970c19 0x21a6005800710d1)) (q (w 0x119420683270f51 0x55a489c4a5094e 0x23bc2d849158eea 0xfde0a683f6922f) (w 0x1ec04082810069 0x147402f85ec806b 0x22a6454851a9233 0x23a42ec18510b9))) (q (q (w 0x2f433f408f83ee 0x23761c388dc8cff 0x84236fc46b0dbd 0x11b4444421188da) (w 0x136620f84d89113 0x1d0a3fac3750fe9 0x11b4135474382be 0x12f624b84bc84d7)) (q (w 0x1bd248dc4230d61 0xecc0b546f5883e 0xece261848282d7 0x190248ec4230369) (w 0x11a42424641828e 0x56233801488d3 0x10fa3fac45b0fe9 0x11d437a443f898a)))) (q (q (q (w 0xc860e683208deb 0x14223b6c2530ed9 0x149a48fc51b092a 0x149a490c539092a) (w 0x16c2491c535092e 0x135c2e947fd8ffa 0x17d41a7853489af 0xe661b38398924b)) (q (w 0x16c62d8834b0b65 0x189c307841f0bd1 0x249e18983588c4f 0x1b9a345c68b05e1) (w 0x1a32348c3470d22 0x16da352c6a5092a 0x180a494c611092a 0x16ea495c5b3092a))) (q (q (w 0x24be30d892d892a 0x187c498c4950b7d 0xd2c47785b09267 0x16fa477c92b1266) (w 0x125c49245b18b62 0x17fa3fec7fd11fe 0x24d62d98925892e 0x1cd249bc2990ed1)) (q (w 0x49c2854215842a 0x16ac0948526824f 0x18ae033862a9273 0x11f625f847d0e69) (w 0x14a23edc7db0b5d 0x4e40674127824e 0xc2c224493b8142 0x24fe09c80f4927b)))))) (q (q (q (q (q (w 0x12fc1c884270489 0x25061b9835a884f 0x13da018c03100f9 0x1d0a20cc4e50832) (w 0x250e487872b0336 0x2516395819b121d 0x163a474c49f11d1 0x1c942e041eb83d6)) (q (w 0x55c0aa88fa8b1f 0x25262ab82c6928f 0x112a4a5c1ed0471 0x13fa04dc0990136) (w 0x18aa4a6c12b0252 0x48c276494f85da 0x1514090850a92a3 0x1f943cd4121910a))) (q (q (w 0x9b41d649538526 0xc149871f03ca 0x255e3e9884692ab 0xb3249ec45b1279) (w 0x21142844959808a 0xd623afc2410ebe 0xe542b083090d46 0x6a448946a38032)) (q (w 0xc24423840f02be 0x255c00c83670f52 0x244e1488358908b 0xb224abc32901a1) (w 0x3ac27142c981d2 0x12c6258875e89c7 0x1a023afc0eb0f85 0x9a41fd87c502a2)))) (q (q (q (w 0x244e48987a88f87 0x256e3d4829906b1 0x6241ac8350f51 0x1582422c68f108a) (w 0x1fd617482dd0fea 0xa14365801702d9 0x621e9c3d3078e 0x97433e495d8cea)) (q (w 0x1234281844892bf 0x1ffc3c04503868a 0x13fa195c3250656 0x4041ad4961823e) (w 0x206c2d74963868a 0x46c09285009037 0x18de06086368a03 0x14da4b0c9610a3d))) (q (q (w 0x20fa4b2c519024a 0xd0a4b3c14b02aa 0xe1c2a3434381d6 0x1c0c3ce45498a92) (w 0x16e0d1805a8e07 0x166a4b4c6e70c41 0x14ba2cec59d070e 0x206a4b5c52d070e)) (q (w 0xe1e2ce8013070e 0xe522cec54912d6 0xe5a40dc01910f2 0x25be00c896d826a) (w 0x25c622a84bb11d9 0x117c25d87c70951 0x12a600c881b0d1e 0x1fd600c87f51035))))) (q (q (q (w 0x21124b9c377072d 0xd9c41a83130612 0x206a422c81b0032 0x2114351c6a312ba) (w 0x21e43b78018908b 0x3641f0848e92bb 0x8e40ad81570436 0x1d7c3ab84a103ea)) (q (w 0x257432f8819055a 0x4c42548835062a 0x1a8c43c896f072e 0x7d640d8019108a) (w 0xdc09881350b39 0x7d443c8019072e 0x169410680368953 0x1a8e40d801905d2))) (q (q (w 0x113419a81db0b75 0x1fd433d86a30c36 0x7d42fb861d0b4a 0x12a417482dd10f2) (w 0x12c219ac81b0032 0x45c09881350a7e 0xbac19a8397006e 0x206c00c88790952)) (q (w 0x6433a82c0866b 0xe1c01b44b19036 0x25ac00c81310a92 0x641b3839703ea) (w 0xba4171881883eb 0xd9c19a881b05ba 0xfac1f50032 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(8,770094),(9,1753174),(10,549916578125628597215060713394414268252194),(12,1835103),(18,127558852821160),(24,62871558931738411075223692),(26,435805674616520401644369838214),(27,778304),(28,14352192925980401221638),(30,132506923434160),(31,111611974123661),(41,8117346603139205382289),(43,112712022630541),(45,918831641232777354),(53,1040445877024596103),(68,4464575972337149952047),(69,132506252443793),(70,64079857652130375701569672),(71,134700644655253),(77,133605830647955),(81,8117382631936224346265),(90,9039999101135031689382),(92,16711614645),(95,1089992070465749194),(108,15503908999),(114,133605428011155),(133,1121528813870399654),(134,1040455773166624902),(144,85771571437601),(147,684626314707599393),(159,123709823328401),(161,133605092876489),(165,91819019944070),(166,94018043199622),(167,98416425255046),(168,124804368777350),(169,14905419600110310195234),(170,92918531571846),(171,95117554827398),(172,99515601338502),(176,1121531013564604623),(181,33853944681719847509622818),(182,11275657350),(183,14094540954),(184,132506252443860),(188,127008761233542),(195,132507057684680),(200,11544125578),(201,15704883371),(207,136905372737744),(214,8707655931444491026493),(216,34760712756848120325087279),(220,73450914551752541345202310),(227,123616354697173141394046993),(228,98967590600758),(229,4722875425365424341009),(235,1843357),(236,16175079569),(238,48362678163893039809028237),(239,12081062034),(240,16241819827),(242,129207784521866),(245,14765433011),(250,15704719455),(252,127008761372879),(264,544965794837422121),(266,4464621008332886638617),(267,16711590041),(271,1843353),(276,16175079584),(279,16175079577),(295,508960090113040416),(304,132505044328583),(309,544983387358937113),(312,15772434639),(313,1035946125889749192),(314,8486466158589753508040),(315,936862535436583047),(318,896308694488260742),(325,1085496716705767594),(335,720662262109593742),(336,127008425828551),(338,15101231311),(339,129207784546474),(340,16309387477),(343,9187559541273404022956),(344,118211594018951),(345,72846488431799445993488416),(351,136903225057464),(352,14765260895),(356,14765695123),(361,132506923581645),(365,1080977169931051089),(368,1040449725651320982),(371,4058639506978097119249),(376,123709286916241),(377,132505379938449),(381,129206173704365),(387,12684976266),(391,60148413452881787332517935),(392,8375353294700285845542),(399,1094492920508293259),(400,1121528812594897041),(401,72845455256526777952116878),(405,75264487703579776154984648),(406,465519862336850895076083253388),(417,15772385419),(426,86322065752118),(433,16175079631),(434,36876591452328371157786706),(436,15100805277),(443,123709890822301),(445,136903493386397),(449,436896998114123801),(450,508960090381475872),(460,15101198496),(462,15839207605),(465,1085497268072161425),(466,194621209395299),(467,544971292731129894),(469,15705358563),(470,16242229475),(471,16242262243),(473,4464643554371925901368),(476,35667370430758769427931215),(478,4058752127206894788655),(487,62871706699349633019265160),(489,1085494517749588166),(492,136904701190297),(497,9150670557827942711496),(500,1085494517279621265),(501,103915929870492),(504,129758144512172),(507,8670987639219748421766),(509,127008023109779),(511,995357646566055968),(517,123709018022033),(522,136905372737745),(524,8634112134683976319087),(525,129757137445021),(531,21270122678718304475098229727021170720),(543,4464404830053214715921),(551,833263246433067040),(552,1085494517682217105),(553,15101296797),(556,133604757094517),(561,134703866249397),(564,4722911475606074622008),(574,21270122686145945190425857842619998240),(576,116009685147786),(581,1121530463808970936),(596,15705161823),(600,13892845663),(603,1121528814205796553),(605,136905573769368),(606,481918149437308975),(614,14351864145614343323654),(615,8486466158039661658246),(616,14315123789751604543522),(617,14942159955973048975366),(618,15089733908562725388294),(619,963835197752107030),(620,3800470679781707800623),(621,1121528813870096557),(623,1008919573678522415),(624,4722875425365692899360),(625,14765645963),(626,1035908187906162790),(627,1089951383434608754),(628,1080944184179867760),(629,132506923376816),(630,702641815480746012),(631,1116972981198831736),(632,1049431081818857606),(634,126457662529583),(635,1053922586415644778),(637,508960089509019662),(638,463919145969926223),(640,702640711069343769),(641,1121530463943057618),(642,8634112177562110525487),(648,15436791927),(656,684627416971264024),(670,1085495067505270953),(671,136349642924089),(683,132505379938511),(684,80273610948662),(686,80273610948666),(688,123709286916303),(689,927821796849270862),(690,1121528812259319953),(691,114912522723482),(692,1008886590141939808),(693,1116975727226069046),(695,4243237584543737667631),(696,98968060395688),(698,1094503917571096746),(700,117269494144196338226946082),(701,1044962120431968425),(702,134156593627341),(703,4722884457306845331515),(706,136349642858551),(707,16712098018),(708,129207381631133),(709,136902553567369),(710,113257147588662),(711,1035945575864393792),(713,14765605011),(718,7896134290843034705985),(728,1117015867252219962),(752,98967590625448),(755,128656685883470),(759,123159664664662),(760,463901001410535438),(761,4169401060405050613789),(765,4464621008333423632416),(784,16309215430),(785,131951059410991),(786,508960089509019718),(787,131956832059503),(788,113813011112078),(789,1058460275534078091),(790,16108011631),(791,4722659247634904252433),(792,35667370426252419142180911),(793,9150621011627119288416),(794,1085485721589465289),(795,16309215379),(796,9039454100151123722290),(797,129207381934287),(798,9150666051479267770566),(799,118211460325511),(800,2028404386284037923462673126735878),(801,116562259992721),(802,954876934080757899),(803,133605428207773),(804,4058747597217511890986),(805,1013430876330262673),(806,8966203116540420317386),(807,4722875425365424463904),(808,8855139778499468304443),(809,1062970470419497116),(810,118210788794503),(811,136905372819625),(812,16644751479),(813,16644882551),(814,113813010727054),(815,118211527385238),(816,1117025764669882573),(817,1035951066040360999),(818,14831845440),(819,132506923630800),(820,136904768299161),(821,136905574195401),(822,127008760782983),(823,132506252288160),(824,15033442362),(825,80273610948672),(827,15101190304),(828,1040449725382910154),(829,1099010266179010764),(830,15101305032),(831,118207634554904),(832,1040455773166624934),(833,1843360),(834,8264798949191549976654),(835,4169256924873861890073),(836,136904768807138),(837,8302003221998886633617),(838,1089970077414260850),(839,132506252378321),(840,8523409190181699584150),(841,136905104359645),(842,136353267245134),(843,14362271808),(844,1089999766509543502),(845,1810632),(846,1117015867252219958),(847,136354475016249),(848,16712097976),(850,1089970077414260859),(851,14429634707),(852,80273946034240),(853,16643973184),(854,136354475204704),(855,136905506963634),(856,4058639516323945988113),(857,1121531013564801249),(858,136905372737720),(859,1117010363989803073),(860,16712098024),(861,16644055153),(862,131955220668463),(863,16644833409),(864,120960373612683),(865,1089956879381569597),(866,113257147269167),(867,13825335360),(868,544988885588344857),(869,132505111175335),(870,9150670557827942449320),(871,16108044399),(872,62871485144761566481203340),(873,1053965465556877359),(874,128657893744736),(875,1116971876787626000),(876,8117414157133615882380),(877,129207381909651),(878,103364831715468),(879,4722911482202070384665),(880,517946946456313882),(881,16644513965),(882,101716705247376),(883,1040449725651321031),(884,14765400237),(885,36876591452328370553446455),(886,9187519004480322003148),(887,4353949547791886106646),(888,8670987641972084301962),(889,1117021357562339383),(890,3837386685927263756335),(891,936862532081139847),(892,133604354621594),(893,123155705282656),(894,98967590600768),(895,1044962121573064870),(896,806209208243904534),(897,9003024488259526262816),(898,69823804902845401987997718),(899,797207507151290400),(900,74958714054896727640891424),(901,136355146301483),(902,1085497266528559277),(903,1654941),(904,117657945956491),(905,1089992620221554834),(906,4353895502947090292758),(907,544755278406032920444406988938),(908,4058747597217444741134),(909,38689205319407381053177873),(910,129207784136843),(911,129206509420686),(912,129207784038539),(913,1094503917571063974),(914,1035945567341568064),(915,927820692370874383),(916,4722911454162376327200),(917,132506923581610),(918,1099010816068944045),(919,4722659249284775673885),(920,128107534688406),(921,596758433823993266230007300240),(922,508942495779250208),(923,134156593750236),(924,36876591447815424003498039),(925,14094516424),(926,1094503917638443174),(927,680108418677530662),(928,15839494325),(929,1117025764669620397),(930,129207784284330),(931,1103514963975757970),(932,1085495068646342832),(933,132506923630768),(934,136905507045564),(935,1085497268072218825),(936,15101296842),(937,14094499994),(938,1094492917286953099),(939,129756399468732),(940,132506252443855),(941,129207381500043),(942,129206710821018),(943,14765629579),(944,752161614132011022),(945,131951059542065),(946,128656685785135),(947,8302025743299048464534),(948,133605092835482),(949,1040449725315760270),(950,1008923428546789520),(951,15101296791),(952,1040445877025054862),(953,4169401045560099987488),(954,114363102093451),(955,132506923532469),(956,810742502202146832),(957,15101198536),(958,1085481323207401670),(959,15101304896),(960,1121530463741853896),(961,72845418363038630533013646),(962,123709354041495),(963,4501537039220810170433),(964,136905372803293),(965,1080987619922919581),(966,932353985255489675),(967,16309215382),(968,15772262554),(969,133605831188693),(970,133605831123098),(971,4722659249284238778385),(972,553978492321464352),(973,129206576603334),(974,16376406204),(975,16712106153),(976,8855405545307201470523),(977,133605831098514),(978,127007620407462),(979,16376365229),(980,1053963273178300620),(981,544971293066723360),(982,75264487775640118367944877),(983,4501537040870950027329),(984,127008761258150),(985,109412682498185),(986,75264192109763250392547383),(987,1121528813870252208),(988,15772434637),(989,114363102445713),(990,33249039131134402605752334),(991,64382089016960390979043464),(992,136904768364713),(993,1040449725315235974),(994,118210788909194),(995,1121530463809020113),(996,36876296263881447094837295),(997,8265082710607321956496),(998,14430126215),(999,129206576603271),(1000,134156593750204),(1001,15906644173),(1002,1058466872939839676),(1003,127007553347719),(1004,136905574195431),(1005,133054732394574),(1006,1085494517749383337),(1007,136904701657257),(1008,136905507037415),(1009,8560329705974331457736),(1010,114912522731674),(1011,136905507045596),(1012,133605831123122),(1013,133605831139506),(1014,14161445043),(1015,133605831139474),(1016,1121524415823773900),(1017,129206576603278),(1019,1085495067303846033),(1020,133606502310101),(1021,134156258123976),(1022,9150639020530688024665),(1023,127008023134415),(1024,1121528814205984976),(1025,1117015863091470423),(1026,1117015867252736089),(1027,127008023109782),(1028,4722915982503632887863),(1029,720662262109552779),(1030,720662262310903943),(1031,1080981022584717456),(1032,1049465171444646094),(1033,129206509060238),(1034,12685041810),(1035,111064097464474),(1036,9187559541275551695048),(1038,14765670561),(1039,1080977166776803382),(1040,828750302635163671),(1041,127008022642823),(1042,702614872478982169),(1043,14831501340),(1044,436884901942657053),(1045,4722897968105995878459),(1046,84122774093878),(1047,1121528814205788361),(1048,8892371096002165842064),(1049,8707854061233745887264),(1051,1085496717242679497),(1052,4353827965996922167366),(1053,4464548966684519170080),(1054,1089992070465708237),(1055,9150666051479267508390),(1056,133604085809291),(1057,136905037152469),(1059,1117025764334338260),(1060,8265069165717538734161),(1061,3579091739248066830365),(1062,508942496047685664),(1063,8671005660219421343883),(1064,7717937198),(1065,14430126233),(1066,14832697501),(1067,8375371313497579864114),(1068,129757137477805),(1069,12416508038),(1070,128103306305670),(1071,124806650757288),(1072,1085494518957547718),(1073,1085494518957662409),(1074,8375371313497647243314),(1075,1121523315976626377),(1076,98967590600871),(1077,73148646153821141134328012),(1078,132506990485703),(1079,132506990485680),(1080,14430027929),(1081,1094504467595583690),(1082,133605831139541),(1083,16309215367),(1085,136905372786914),(1086,1085496718383653076),(1087,810742502202212376),(1088,120960037912749),(1089,1843408),(1090,702640713217089569),(1091,1053941280395296874),(1092,4464580493531110973495),(1093,12416606363),(1094,927840490828922958),(1095,1035941169227751463),(1096,1085480223561449648),(1097,128658296397871),(1098,1121528813870399656),(1099,9187573055922724569288),(1100,1121529914052993224),(1101,136905305669845),(1102,136905037021384),(1103,134704336044232),(1104,15101132960),(1105,921064265893571236389595021394),(1106,4243215040154167599151),(1107,11275657359),(1108,8929151952371149299727),(1109,134705946730703),(1110,15704481907),(1111,16242229367),(1112,517946396499173398),(1113,128646484713515),(1114,1008905284121591904),(1115,13691846803),(1116,517946396499173414),(1117,1117005962520567865),(1118,1035926881885814886),(1119,1117019159478525991),(1120,103915124400186),(1121,133606300901577),(1122,133605092892873),(1123,4353697344012589121555),(1124,134705208270977),(1125,136905372786872),(1126,1080962878159519856),(1127,16376103069),(1128,7600761173241754034209),(1129,133055269232695),(1130,131953811923116),(1131,136355549028417),(1132,72543223797119520225738892),(1133,9187406391946964574286),(1134,463918595744325646),(1135,15101198489),(1136,4058549434985549766694),(1137,68611041800172726217302071),(1138,123709286514833),(1139,544971292731113504),(1140,132505983754416),(1141,16712097961),(1142,136905506914492),(1143,9150675054829425877081),(1144,8255332416),(1145,98967926169768),(1146,1089970077414260855),(1147,15436013683),(1148,16712097849),(1149,1053941280395296891),(1150,16242262139),(1151,136355146326136),(1152,6161933180681942270087),(1153,15704481846),(1154,136355548946544),(1155,126454038716440),(1156,129207784562826),(1157,9187573047673702678696),(1158,131957099815024),(1159,132506923581612),(1160,128658296496230),(1161,1053963273178300555),(1162,7674777874904198037638),(1163,133055269265494),(1164,9150512881256066572303),(1165,355820107844632593),(1166,355810761995796494),(1167,133050571644944),(1168,133051108515864),(1169,128653062004760),(1170,1053965466362183739),(1171,133605428486346),(1172,133056343007334),(1173,133055940354144),(1174,131949650665584),(1175,133057014095984),(1176,136347697217651),(1177,136355683197048),(1178,128657893843040),(1179,1094503916496961675),(1180,83569393745953),(1181,55616380669045303061651592),(1182,133605092925618),(1183,56825306493165181198278796),(1184,14094147738),(1185,1117025764670005474),(1186,132506923581629),(1187,8633886954702607794299),(1188,1085484072322023622),(1189,103916265373852),(1190,684626314707607585),(1191,1085496716705276043),(1192,47153494035810483368894497),(1193,1058459725308936346),(1194,1090000316332621959),(1195,7859263322892843270280),(1196,936862535571259531),(1197,990907380568522891),(1199,1013431426623332551),(1200,5756068777309939965976),(1201,120960709181601),(1202,8855121781696299016225),(1203,74962256293718157952106630),(1204,1094501717474181324),(1206,15101296793),(1208,136905506914456),(1209,123708481208477)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2397864,get4 s2397864 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2397864 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7d409a84b10951 0x24405441f58032 0xb8e136871e85bb 0x34406b81ef0155) (w 0xd741848766866b 0xb04082810912c6 0x62160c01906ce 0x167401b438783ae)) (q (w 0x6410f83870582 0xa4c1b38750806f 0x6600c81f5006e 0x150a01bc50112c1) (w 0x12fa0fac5270236 0x16142cb42c18032 0x12a60c6891c870f 0x12c600f801b068d))) (q (q (w 0x178c2e0812b0a1d 0x14060958516897f 0x15262e481290a69 0x1c121c6c0190719) (w 0x14042ff42138426 0x167600c871a8a03 0x253429881250a25 0x170420f85c68ceb)) (q (w 0x179423b859a883f 0x183c23b85a48d47 0xe3e00c838e8e0b 0x17b2205c2f70815) (w 0x172a38dc5c1098a 0x195235dc6bb11ae 0x15242ff465584ca 0x1d46155842e8a93)))) (q (q (q (w 0xd143d180950895 0x1e1e00c87868feb 0x131e26384cb0b95 0x49e33a81270b89) (w 0x172a40dc8d10b81 0x18bc28946518ca2 0x211609b839a906b 0x188c173487985ee)) (q (w 0x206c2f142e78a16 0x154409186009037 0x23462fd86008aa3 0x235e1fe875707c5) (w 0x187a485c85f1215 0x16a24a6c46d08e6 0x119e4a685a708ce 0xe4219bc019066d))) (q (q (w 0x641c543918032 0xcee00c833a8717 0xce219ec0190679 0x6415c43398032) (w 0xaee00c82ba8573 0xaf215bc019056d 0x6440442bd8032 0x15fe00c857e9013)) (q (w 0x20ea008c0190021 0x64415483b8032 0x212e00c884a9057 0x1ef23d7c0190f5d) (w 0x6426b47bd8032 0x109e00c842689af 0x1a4a00cc01908f9 0x10540cf447d87b6))))) (q (q (q (q (w 0x10560578338833f 0xcea4aec0af0675 0x19ac44b496184b2 0xbec219466b88aa) (w 0xa1c15c44018802 0x25ae12d833a92c7 0x19e3b580670f85 0xa4c1d787c50d01)) (q (w 0x22bc469800304d2 0x22bc14a87c28d03 0x1f0a340c68111a6 0x7143b047c38962) (w 0x25244a9861b0f4a 0x16440868309075e 0x1f0c03380410a36 0x1dac02e87ff0962))) (q (q (w 0x12e413486810cf2 0xaea033c8af11a6 0xaea0e2c34704b2 0x22a4301825905ae) (w 0x4cc09a83470a36 0x19c2f584b9017a 0x1a42033c59111a6 0xe3a134c397064a)) (q (w 0x13c07b467986c2 0x22bc13188708d03 0x129a348c69b11a6 0x23d412b840d09b6) (w 0x25343ec846108be 0x10343d64761915e 0x1dae11584e0881b 0x186c20684a70b22)))) (q (q (q (w 0x2f41a382630ec2 0xf64348821711ea 0x253446988af095a 0x220440c440d8b9a) (w 0x23d43b08589046e 0xd1c131821710aa 0x180c091855307b2 0x19c05e885304d2)) (q (w 0x10344a688d3115e 0x117c3ec40678b9a 0x10360f8821a84d3 0x1a462e686870b21) (w 0x14e23b0c3850c05 0x154a348c0670d22 0x4a408d860306d2 0x14e434885cd022e))) (q (q (w 0x1c1c3a5469180ce 0x1f7a3d6c4ad0e0f 0x82c1e887ad075e 0x173403385390252) (w 0x253445786910c36 0x225438383ae8f5b 0x173410581290f5a 0xf440338539095a)) (q (w 0x22bc4a686910c36 0x86c0bd87488e0f 0x1f6446581f108be 0x186c1e887070c06) (w 0x253445780670d22 0x1a46092862e80cf 0x1c1e25387d30601 0x123c24683db113d)))))) (q (q (q (q (q (w 0x1eb641485528e93 0x232a398c73107c1 0x102438647c38406 0x20040d287b68e1b) (w 0x6600c8390834b 0x1ede25984b9095a 0x8fa033c0670b4d 0x134c0a98205045a)) (q (w 0x5940b381890316 0xf20a9c1b7036a 0x23f41b982c905e6 0x6ec0e1861b0582) (w 0x1b42f5842302a6 0x21c06f811500ba 0x19c2b985dd0c12 0x16442de85a70996))) (q (q (w 0x48c2a9812b0a36 0x1942734165822e 0xbcc03e418b80d2 0xb2620b82c0836b) (w 0x62c2b9c0e30229 0x154c095851b02ca 0xb020b2c1170246 0x186c20b84cb00ce)) (q (w 0xa6438745918b22 0x6d2440c8fd1033 0xc20dac0cb014a 0xc61bf885505e6) (w 0x3da44ac4230581 0x22042c881b50062 0x62c273804f01c2 0x146c0b280b70176)))) (q (q (q (w 0x48c09585390aa6 0xe2a018c1170252 0x17320b2c4c30696 0x45c1cb40318062) (w 0x47c205851a8317 0x180c1be867d0aa6 0x180c0c585cd0062 0x1324164418b8062)) (q (w 0xdda2c8c61b0987 0x3da1bbc39710f2 0x154a440c04f01c2 0x49408d851b06ee) (w 0x180c2e6818b0a72 0x162018c1170062 0x16607e80f9025e 0x171207ec2590679))) (q (q (w 0x30433941258f7a 0x83c0b5418b8186 0x69c042416b840e 0x12ac21d42078342) (w 0x244055420f895a 0x50442980bd01aa 0x244144870e8123 0x1bf426588b48123)) (q (w 0x246464809081ab 0xe0407d86d91229 0x22940b5856e8283 0x173429485970ce2) (w 0x10942af85c70b92 0xeb43958195053a 0x5ac265850482d7 0x68c3958141011a))))) (q (q (q (q (w 0x66400880910e1a 0x18fc12b803301aa 0xf6c1ee83ad1192 0x123c465848d0aae) (w 0xce0dd86b50d42 0x352048c3630d7d 0xf6c20484891192 0xe7406a4141905e)) (q (w 0x5ec0a08257080e 0x1cb4048803306c6 0x95c203842f090e 0x155c1b1817b0282) (w 0x61a019c0910066 0xcc21a843307b6 0x19ca019c0910aae 0xb1c02284e90992))) (q (q (w 0xd1c04b863f059a 0x13242e2416b8682 0x5aa0c3c4c70c02 0xe544af81870ac2) (w 0xce01981870ac2 0x123406684bb0949 0x117c1958677100e 0x94c35d81871136)) (q (w 0xc94429821a819b 0x117c3cf848d03da 0x102425080cd0122 0x1e7c1b181ed01aa) (w 0x334048845f091a 0x1a6c252416b8066 0x24422f816b032b 0xce0198253019a)))) (q (q (q (w 0x3362e684c50c3d 0x1222048c0910d75 0x132c2e3416b88be 0x132c2e4429d8bfa) (w 0xf7429e42c78bfe 0x1c340f680d48657 0xe0623e882e86ef 0x10962cf84cb0b2d)) (q (w 0x129c3a0870d01a9 0x233426486fc8877 0x121e38a801088fb 0x7b406a875908f9) (w 0x12943cf848d0f4e 0x1a6a1b5c45f06d6 0xcac24743818702 0xa2412b83db0282))) (q (q (w 0x155c1c0866b017e 0x61a0a0c36b06c6 0x5061b58141054a 0xa2630184cb0b99) (w 0xce01981410121 0x24630c84c50b91 0x50635f832b06ed 0x14a2107c3a1041d)) (q (w 0x17da152c5370992 0x12321b1c5c30992 0x35446484a50282 0x61c2b2843b0812) (w 0x50601983950d7e 0xcc17682eb030d 0x61c1c086be8067 0x170a175c0330282))))))) (q (q (q (q (q (q (w 0xd9c175436b8d6e 0x178a019c0330282 0x50601985c10996 0xbae22a849910d5) (w 0xdde25684ab0dd5 0x17c39384cb0a25 0xd9221dc1410066 0x12841638303089a)) (q (w 0x12b425582d306b2 0xa2417f82ad0f96 0x61c019876d112e 0x1c9c15c42ff8d7e) (w 0x14a4057859688fb 0xe1e29f83868977 0x171a263c2310dc1 0x183a262c613098a))) (q (q (w 0x17a2282c5c70992 0x14f601985c10992 0x4f61be813d072d 0x12bc143847d0021) (w 0x4dc1ca82d10066 0x11f60c38367072e 0xe5416884af0389 0x1c9c23e835d0202)) (q (w 0xe5c09b80330022 0x1aea0e2c18706ce 0x14fe0c3836712e2 0x11f429f81c5017d) (w 0xe5c09a8137101e 0x61c0198367072a 0x4dc43c88a0838b 0xf1c42d82be826f)))) (q (q (q (w 0x1e7223ec27f04f2 0x86a29fc46103da 0x61c29f8397026a 0x364274421b8d76) (w 0xa8c2c980bf0ebe 0x123c15f830107c2 0x1aec019821b0d42 0x13240c3839505e2)) (q (w 0x1f4c329421b838a 0x4ec10c82bf0602 0x61c1cb83950066 0x4ee35d815b02ba) (w 0x40411c865f0e0d 0xe5c1ca803306ba 0x1dbc3b34101830e 0xbc40ad815d0202))) (q (q (w 0xe5c0988187072a 0x1412080c21b030e 0x16941e380af090e 0x9fc15f820302ea) (w 0x2fc151825704f2 0x4ec152810106c6 0xbc410d879f08aa 0x71426486bb095a)) (q (w 0x123205fc187072a 0x1e743d381019296 0xcc05f878b08be 0x61c1b381870d76) (w 0x8a41b3881c817f 0xc0c0cf813b8d7e 0xc843994187817e 0x117c11c870d0342))))) (q (q (q (q (w 0xcc2508741094e 0x101c1fe87a8833f 0xd641ad80e3033e 0xe74248419f8066) (w 0xf6c3e041c59192 0xe841bb421b817e 0xebc163887b053a 0x219439542a58512)) (q (w 0x664251844d054a 0x76c10d80d50342 0x12ac338886f084a 0x71435c8289095a) (w 0x61c0cf869b07b6 0x1a4c05f83030276 0x61c0cf869b07b6 0x61e05f83030276))) (q (q (w 0x19c4395844d11c5 0x3540d081990946 0x13ac0e284250436 0xa2425684ab07fa) (w 0x67c34d83db0d72 0x247210dc6bf017e 0x21bc17c81bb0876 0x1a6c338818d096e)) (q (w 0xb1c05f86bf033e 0xf6c34980110436 0x1afc05f819f0d36 0xa74226820e833f) (w 0x94c18d88630912 0x1ae41d78289058e 0x101c14d80090d7e 0x95a10dc03307fa)))) (q (q (q (w 0x1afc203821b02d6 0x12944a584908437 0x1afc12b869b08be 0x122435f42f18e1e) (w 0xa742b780108603 0xc0417588630ce2 0xebc10d82f104a6 0x1afc01986b90512)) (q (w 0xb1c203840907f2 0xee42f7421b87fa 0xa7418482890742 0xf6c1e882571132) (w 0xff4163821b0796 0x2fc25784ad080e 0x86e0cf86bf030e 0xa242268365058d))) (q (q (w 0xeb414e857d05a6 0xf4444e869b1132 0x1afc25684ab07b6 0xa7417f8436858f) (w 0x129c26d81a1075a 0x1ae4128836f0fee 0x684218429d8d7e 0x127424442eb894e)) (q (w 0x109417d82a485e3 0xbc4251844d10de 0xa7444e82eb06a6 0xa7633886bf0d72) (w 0x35434d87c110dd 0x35635f81c5053a 0x76c06a86390941 0x12b42558671084a)))))) (q (q (q (q (q (w 0x86c16386b90512 0x1afc05f8187033e 0xff41d7887a81ab 0xf6c214877a833f) (w 0x7143498170838b 0x7140b580d5017e 0x10ba0e2c0bf01aa 0x3540e2816b0d1e)) (q (w 0x1a3c400416b817e 0x1acc1ed87fa8437 0x2fc06a81c502d6 0xcc19987e282d7) (w 0x13e40e3823c838b 0x14ec28e88a30192 0x11fc0a381e30b9e 0xed419e83370882))) (q (q (w 0x12ac12d83a1041e 0x45c09b8187095a 0x2fc0b58229026a 0x71426240c981aa) (w 0x2441d784290192 0x1cdc250836b0456 0xc7419383090f3a 0x4ec1ca817105ea)) (q (w 0x2fc0b5843906ce 0xbd437c409181aa 0x33406a8229020a 0x2fc203816b0122) (w 0x4ee44180d48193 0x4ec34780c90ff1 0x24406680d5017e 0xd9c0b8409182d6)))) (q (q (q (w 0x32634984b6817f 0xeba066c4090835 0xf7435c87df0cae 0x4ee421817081ab) (w 0x5020a3c2690435 0x14f4019871b0276 0x5c422f87c70122 0x504019871b072a)) (q (w 0x32209dc0910a7a 0x4ec33e83db0726 0xcc38d81410452 0x160a019c0910a7a) (w 0x51c28784bf0c5e 0x170444684090642 0x118406a82690066 0x24646582030fb2))) (q (q (w 0x200442f84070dd9 0x11840488557034a 0x2463ec826901aa 0x11bc064c0330581) (w 0x22f420c813b8926 0x2c00388870d1a 0x10241958461001a 0x199c217848f0912)) (q (w 0x11bc16041418d72 0x1064357868d0926 0x1c2b88887117a 0xff442f800d0016) (w 0x5041ee80330812 0x1abc09d868c828f 0x106427b885f0ae2 0x1c2f088bd0e56))))) (q (q (q (q (w 0xf7442f800d0016 0xe04374413b8282 0x4ee0a3813b0866 0x118424681ed0329) (w 0x4ee0a083db0276 0x4ea0a0c82f1139 0x1f1c0a0413b8122 0x4ee09d816105be)) (q (w 0x12820a0c3fd0ead 0xb020a3c4890f12 0x1a8c1604161892a 0x5ae01980910276) (w 0x51e1d68455028d 0x4ec0b584f50b05 0x161c3ed416b8122 0x4ec1fe8147030f))) (q (q (w 0x1a620a3c16b0122 0x5ac0a383ab0b0e 0xeea048c0910276 0x179425984b5111e) (w 0x1ae42c183cb073e 0x1f6a09dc187075a 0x4ee09d85e70fc2 0xf0a0b5c4750581)) (q (w 0x17020c3c7e304f2 0x19bc4b941c59176 0x78e1b0838c838f 0x168a107c0a101ed) (w 0x74a10dc5f508f2 0x123a11ec15d02be 0xeca134c489081a 0x8ac3cc4289889a)))) (q (q (q (w 0xa9609a8676853b 0x4fc163c40b0cf9 0xabe0af82ae827f 0x7ea16fc20d0f55) (w 0x107416041fb8476 0xbae21086488477 0x16aa178c3870481 0x74a17ac5bf041a)) (q (w 0x187a17dc15702aa 0xbfe2d385cd0bf6 0xc060ad84090d99 0x257218ec4730581) (w 0xa5432e4321869e 0xc417f861a8657 0x20ca17fc47b0022 0x17342d3820d0062))) (q (q (w 0x154a1a7c2ff07fa 0x16f4018837f0e5e 0x17342d3820d0066 0xf043a8825686c7) (w 0x1b0c364436590da 0xd1c05e83730a72 0xeb41b183650b9a 0xff423d8943069e)) (q (w 0xd2c1c6436385fe 0xd841b185f906cb 0xd3e0198031069e 0xd3c30b88fd0475) (w 0xd3e019801100ce 0x239c0e081d90a35 0x44018834f0c06 0x76617f85cd0b4e)))))))) (q (q (q (q (q (q (q (w 0x12f217fc4230121 0x184031864103f6 0x6cc38c81bd037e 0x18242ee8617031a) (w 0x6ce0b485bd00ce 0x66425384eb0d35 0xff4395890f128a 0xeb430881b3037b)) (q (w 0x4417f85cd0b4e 0x6ce0ec861f0122 0x232c0cf844f0861 0xcc01881b307a2) (w 0x67e0ec861f0b9a 0x1b0a0d9c76b094d 0xcc1f782430e1e 0xc40cf861b0386))) (q (q (w 0xcc0d985cd0022 0x44018819f0c36 0x75c3b041fb8b9a 0x7ec1b084e10d86) (w 0xc40cf861b0066 0x1b0a0fdc5cd0022 0x1a321a7c4e110aa 0x90c23086c30b12)) (q (w 0xd3c3278203091a 0xcc34487df07ae 0x186c0e181d90c3e 0x17340088031033e) (w 0x67c2c841d983f6 0x7ee2e680670022 0x164c088895509cd 0x17ac14984e306ba)))) (q (q (q (w 0x1eb4301411183b2 0x4442de836706e6 0x440cf861b0386 0x6ac25341118b9a) (w 0x44447e87ae83b3 0x440cf861b082e 0xbaa088c5cd00ce 0x7ec111c2430446)) (q (w 0x44430885bd0062 0x186c2e681c30b4e 0x4460088033033e 0x155c34d88ab0e6d) (w 0x1b0c270419f85ca 0x90e15183ce83f7 0x205c39b82930f15 0x93a175c32711fa))) (q (q (w 0x1e2c17e434f8696 0xf40bf866685fb 0xdae1b987d486c7 0xdcc19380e306b5) (w 0xdcc47e836b094a 0x96c31e85b686d7 0x23bc2d7883904b2 0xa4c1f7879f122e)) (q (w 0xd74181830905d6 0xff41b984b31282 0x230424d80e311fa 0xdde19384a085d7) (w 0x25021c0c3cb1111 0xdcc17580e306ee 0xbae088849506d6 0xbac12b80e30f21))))) (q (q (q (q (w 0xf7c33442eb91fa 0xdde129884706d7 0x1f1425880c3004d 0x157418d802d04ca) (w 0xe0c2ca402d84a6 0x245c49081d71256 0xddc181802d062a 0xbac46080e31282)) (q (w 0xb61b98111092a 0x129a02cc0e300b1 0x162016c373005a 0x23f41b9858904a2) (w 0x11940fb802d0936 0x25020fbc2eb04a6 0x944071805905ba 0x23f417582530b12))) (q (q (w 0x1184016849b06e6 0x1184352836b03ee 0xdcc175858903ee 0x20b202cc8cf11fa) (w 0x454499823f041a 0x45c49c805d06d6 0x440e184e10572 0x2304229892b05aa)) (q (w 0x16bc02c822b0b56 0x38c38782870526 0xbac01683fd0b76 0x23f41b98111092a) (w 0x502016c4b50956 0xef202cc03d09d6 0x190c3b841f7879a 0xae6255824484cb)))) (q (q (q (w 0xb0216ec34b0721 0x212430042eb8c5a 0x105c30042db85b6 0xc028803486d7) (w 0xdde39a85ba80a3 0xe4e16782a30599 0x6521dec36f1079 0x1d4a1e7c25308be)) (q (w 0x18621eec2530612 0xd2c1d943e18e52 0x16ac24b85c887f3 0xd2c49285b08817) (w 0xce2206c47b0026 0xf5c34d44198966 0x116c18684488837 0x142424b8516884b))) (q (q (w 0x10ee21288fc886f 0x113e241820d0815 0x1e9c156866b081d 0x23f422a87e7084a) (w 0x10dc095840a884b 0x19ec232c2f308a7 0x234491446f855a 0x1b7420586e30252)) (q (w 0x119420781ab022e 0xa04237845d0936 0x24d447e82ad04ae 0x4c1a5844e8357) (w 0x12cc2558257118a 0x113449a890311fa 0x12cc22742ad8942 0xd2c47f89030956)))))) (q (q (q (q (q (w 0x249c00988ff126a 0x128422682ad0546 0x10ec47f88fd0356 0x6ae08b8683084a) (w 0xa8e2a184970a9d 0x6aa156c1230815 0x24d415682a306e6 0x9da0d5c1170d06)) (q (w 0x95c14d815500da 0xbea02ac055009e 0x1f40e7806900ca 0x23ec0178055010a) (w 0xd6c029830d0146 0x39408b80e30e1e 0xab4151837311fa 0x4a4205408588a6))) (q (q (w 0x24d2042c0851246 0x45c0d580850732 0x6ae22a8444810b 0x220213bc36f0cc1) (w 0x1b0448942ad825e 0xe66360895a85f7 0x25aa028c15b00a1 0x94c132442588ea)) (q (w 0xbf612982fc84cb 0x6d2213c4cb084d 0x95417e41b58272 0xb9e21182e685fb) (w 0x1b7a111c4ab0445 0x24d2222c30308b2 0x12ac3ce84a503c6 0xfc03b805483c7)))) (q (q (q (w 0x4b438780fb022a 0xfe0ad80e306e6 0x34202ac43f086d 0x10fc008444f8176) (w 0x113c0998437886e 0x21414e803f0156 0x83421d80bb000a 0x15201fc90311fe)) (q (w 0x1b7221fc8ff0266 0x33c055837303b2 0x4405d8005087e 0xfc10e88fb053a) (w 0x23fc106843b010a 0x87c206403f9206 0xfc014843683b3 0xfe47f8903010a))) (q (q (w 0x243414ec7350021 0x21434d82570afa 0x23f422e8903041a 0x7cc08280ce881b) (w 0x1174252835d03da 0x127c0f1443791fa 0x103c130829b086e 0xccc0ec80bb0006)) (q (w 0x94447e845d02be 0xe3449a402b8056 0x12ac250836106ce 0x103401588fd08ba) (w 0x23fc21d81d9007e 0x1f62015c333010a 0x23e439a403f88aa 0xfc4868011010a))))) (q (q (q (q (w 0xac47e86af0756 0x240c1c189228057 0x1c0c49a41d98606 0x12ac22a844903b2) (w 0x248c105808511fa 0xce20ecc9030056 0x23f425984ab088a 0x240c491820b015e)) (q (w 0xac0ec87fd11fe 0xe4268402b8666 0x7662ad855d0073 0x125c2b6803909ed) (w 0x6fc008403983b2 0x1c3c0228114837f 0xa8c073812d03b3 0x39e11682330aba))) (q (q (w 0x78e30384970b69 0x16b2116c34b0831 0xe2119c5d9092e 0x9041228197037e) (w 0xe611981e30956 0x248c01c80e70481 0x2b405780b10166 0x12ac1818319045a)) (q (w 0x112201cc20d11fa 0x12cc1a580390512 0x834015808511fa 0x251a01cc90311fe) (w 0xd6c17d845d01d2 0x2161b388fd0892 0x87c49187fd0829 0xe449a80850606)))) (q (q (q (w 0xac48183330966 0x21041eb86b88073 0xeac18c815101d6 0xe435784550892) (w 0xae20588fd0056 0x54201cc16904d5 0x1d4c39d82910126 0xd141d5826312d2)) (q (w 0xc4c3f588770c42 0x23f40158013127a 0x21649c85b28057 0x1652073c46d0581) (w 0x1cd4300419785ea 0x23b40d487e6837f 0xd74389835e8353 0x3ac074867283c7))) (q (q (w 0x9861b08736845b 0x169a144c8050671 0x8e2148c595092a 0x1d04023819b005a) (w 0xdbc3c883f5094e 0x11e47e828f0806 0x23f41b9875b0059 0xa8e18383f4805b)) (q (w 0xe1401881611271 0x9ec3cd87db125e 0x1f44495836104fe 0x7b429f84a5032a) (w 0x12ac10b80b90912 0x118447e84b3096a 0xf3c2028100832b 0x40612b889d08be))))))) (q (q (q (q (q (q (w 0x23f41b3839504fe 0x23f210bc02d008e 0x40601680470202 0xeb447e87450d49) (w 0xc54061815685eb 0x23f40c788110e62 0x17c03f891e85f7 0xbec48b88dd00ba)) (q (w 0x4417a88f3033a 0x1e6c35287db05aa 0x9ec14183df1252 0x24ac08083d704fe) (w 0x24bc0ca88fd042e 0x150c2f985aa80ff 0xb40888101892a 0x7ec2e6419d925e))) (q (q (w 0xb425581010062 0x24bc1b3892b06c2 0x66c25380110fb6 0x23f40ca86a5080a) (w 0x97c45383c68203 0xa4c3148909075a 0x227403f818f0202 0x23f40ca86a5080a)) (q (w 0x48c0d94101808e 0x12ac1ca892b0b56 0x12542a188fd080a 0x24aa0c7c02d0222) (w 0x6761b08367033a 0x22744978279031e 0xfd414987db008e 0x65435284050202)))) (q (q (q (w 0x344134418f91fa 0x2ac0ce835b020a 0x1f1400280210636 0x63c1e3816d002e) (w 0x94c03f802d0022 0x1f6c14c8047113a 0x101408083f50526 0x2ae47e81950d4a)) (q (w 0x2ac08083ad07e5 0x23f40ca86a5080a 0x16ac24a85cc8157 0x24ac09482b88203) (w 0x420c7c92106ce 0x129c080818f0386 0x6763b98010831f 0xe5417b81cb123d))) (q (q (w 0x676255819d1256 0xb4018849503e9 0x80c0ce892e8063 0x56c4a583cf04ae) (w 0x4040188047005a 0x63a018c0ab0432 0x1fc49784890932 0x56c4a582190406)) (q (w 0x123c018802d0156 0x19e4253403180fe 0xbcc495888507d6 0x12dc437887d05a2) (w 0x40444e825307b6 0xb40ca803107fa 0xc625588fd008e 0x242023c3db0d72))))) (q (q (q (q (w 0x11c34d407f856a 0x12cc25a83b8808f 0x17f42f9854c8157 0xe7c055860f0b8e) (w 0x4c3cd813b0b0e 0x230c1eb827f04f6 0xd8401886b90796 0x2ae1b3869b008e)) (q (w 0xf5c18c83ab0355 0xac15786b903be 0xc434d80470156 0xe1409d40ab86e6) (w 0x172c332840b0f36 0x406255824106c2 0x152c2e2811f0a25 0x45c10381218242))) (q (q (w 0x8ac02383670202 0xa0c13d827f0406 0x1e7c48582370d72 0x1a6c24f839d08aa) (w 0xc435080ab0062 0x172c16a85c0808f 0x40614c831e8157 0x112a09dc0290241)) (q (w 0xd6c0a7809302a2 0xc4c3e68299068a 0x4cc068418f924e 0x23ac01841958052) (w 0x242c0f686a0833b 0x11c0d488ed033a 0x256431a40318062 0x4a023c25d0aae)))) (q (q (q (w 0x16e20cec34b10ee 0x168a0d9c5bb0822 0x1fc20e5c5c907c2 0x3420fdc37906ea) (w 0x18120f7c0d703de 0x48c29d851d027e 0x1472103c11b023e 0x134210bc6050256)) (q (w 0x814104857911c2 0x2c605888c6840b 0xc34224888b0919 0xb942ab87e508ae) (w 0x7b448542098526 0x86647686a111d6 0x14a204dc3a90135 0x97628f85310246))) (q (q (w 0x74215cc11b0a95 0x1d720e8c03d06c6 0x1704354831901d2 0x163c1fe83a285cb) (w 0xad427d82bd0b96 0x16741b9812085eb 0x17141b080330a16 0xbee0c5878e85ef)) (q (w 0xd7c143869b05ea 0x194339822d0632 0x17425a82f700d2 0x5ac2e342f58b8a) (w 0xb020b5c5c30066 0x19436382fb0d2e 0x1ca17bc2b50066 0xbd417b816b0cda)))))) (q (q (q (q (q (w 0xaf2039c2e5056a 0x1dfc03942f78e4a 0x1ce17282b50d8e 0x7400f83c905ed) (w 0xa1c18c86730d8e 0x174039835d06b6 0x165a039c2e5056a 0x1aa400885c709b2)) (q (w 0xd9c17a42f7800a 0xe7c1d482f685eb 0xbde2e1800300e6 0xad436383b702d5) (w 0xc7e39185c6860f 0x8b400e801f060e 0x1c84039430785ca 0x107c0b540738752))) (q (q (w 0xb9415a830700e6 0x8b43aa82fa80e7 0xd720b5c3130562 0x1cc172804505ea) (w 0xbd41ad42b182d6 0xbdc15886730632 0xac60b5807305ca 0x142c14383970249)) (q (w 0xb6446e831e824b 0x4941ac864d0b96 0x7c034850b05ea 0xac41168103003a) (w 0x5ac2e18073096a 0xefa00ec05d05ca 0x86200fc1690842 0x61427840738352)))) (q (q (q (w 0x49605080d08207 0xb720b5c1410ccd 0xa448042198066 0x14a41a8883a8563) (w 0x170a16cc5cf017a 0x2ec08a42dd8432 0x7cc07d42e580d2 0x3ee004804f0152)) (q (w 0x1bda0f9c34b066d 0x6ec0d642f58036 0x1d720d6c2450482 0x252217bc0970126) (w 0xd043a48327051a 0xbee345839a851b 0xc1e1e28183107d 0x616141818507c9))) (q (q (w 0x13ba141c3cd1111 0x112218fc0c30182 0xfb219bc815093a 0x18643f7839f0e16) (w 0x3ac1af82870532 0xc4c3c780c1063e 0x11e400984b30972 0xc7e236847300ce)) (q (w 0xd4607080650229 0xdd60bc833f0f45 0x11cc033803f063d 0x21a442f810a807f) (w 0x9cc08987f28217 0x1e3c3fa83ab106e 0x11e4009803f0626 0xeaa1bcc47300ce))))) (q (q (q (q (w 0x23143fa82730412 0x11e4009831306f2 0xfc32d847300ce 0xc2c22b8502807f) (w 0x204435c420984ae 0x11e400983130cb6 0x1392139c47300ce 0x1d7417b82ab0eea)) (q (w 0x50c1d582570c76 0xc4c3c788770fea 0x19c23c801304e6 0xfc44d847708e6) (w 0x4bc1a840678cb6 0xaae4b1835e84e7 0xff401e885903a1 0xbde474873683a3))) (q (q (w 0x11a21a8c17f0af5 0xb021afc3cd0982 0x94c02342c19246 0x1f340498520808f) (w 0xc241ee8399068a 0xd9c1ca817105de 0x14d4409852c82e3 0x4dc27f882b1236)) (q (w 0xcc0b88537082e 0x2482177c5270a52 0x63429a80c9126e 0x14dc291841705de) (w 0x1ae20c6c52702e2 0x7ee088807303f6 0x241c23982ef863e 0x420c6c525031a)))) (q (q (q (w 0x3ac0c64379882e 0xe363b48920831b 0x14d42ba831d0221 0xe342f885330952) (w 0x14b429187630a4a 0x19403780410086 0xde40c6805d008a 0x14a401981710a6e)) (q (w 0x18dc29040418a4e 0x11cc033811101b2 0x6363c789208087 0x149429180430985) (w 0x63429481710a6e 0xbc2020c0410cfe 0xfbc1e240438066 0x10ac1f94171885e))) (q (q (w 0x20c0c881710782 0xc8c22887b302da 0x253c035806d0596 0x14d40b8c2ed0f76) (w 0x107429b85330a5a 0x148c20b84210846 0xbc63918110831b 0x9ca07dc0fb0559)) (q (w 0x204c16043238e22 0x38c0c684cb00da 0x974292852f08f2 0xb0608b86750a62) (w 0x76c45c81af0449 0x11e43c38530835f 0x1c8a1c6c5250a5e 0x96c08a85330902))))))))) (q (q (q (q (q (q (q (q (w 0x148441c806904b2 0x250440180e50606 0xb4491803106e6 0xc8c071818d071a) (w 0x974292852f08f2 0xb0429681170cea 0xc540348520831b 0x96e33f8345022a)) (q (w 0x96c1b983dd01f5 0x19d412e80e3031a 0x1fac088418d822e 0x26404e835a84b7) (w 0xac1b381eb03be 0x246446e86128133 0x944448409d8bda 0x9761b3835a84a3))) (q (q (w 0xb061da83b10879 0x12ea18ac961078d 0x14a21c6c0af031a 0x4ac0074399831a) (w 0xb2e32182ca873b 0x58218ec0330639 0xcc44a41618066 0x39e01980e68747)) (q (w 0x442189c3130221 0x111c08843b188ba 0xee62248110876b 0xeba1d4c3a90221) (w 0x110c08843af8872 0x9160198244877f 0xe4211fc033047d 0x116c08843918066)))) (q (q (q (w 0xf6e0198484878b 0x442185c30b0221 0x10e418d430d861a 0xc6618c81108637) (w 0xe3a18bc3170221 0xcc1c5438f8066 0x78621c81e08717 0x442120c0330481)) (q (w 0x10e43a343df8ed2 0xeb621c83ac87c3 0x20221f2c7950221 0x21d408843ed8066) (w 0x10363c9811087df 0x442207c7e90221 0x21cc08842a98552 0x105631081108823))) (q (q (w 0x44220cc0330afd 0x39408841438286 0x107e3f7811081cb 0x442215c0330f2d) (w 0xcc41544378d5e 0x10fe43b81108877 0x442221c4390e85 0x1e8c08844458e9a)) (q (w 0x11264628110888f 0x442225c78f0221 0x23b4088444f9186 0x11563f0811088a7) (w 0x11a205ac0b50221 0x24f408844578066 0x116e21c894288b3 0x255213bc43904ed))))) (q (q (q (q (w 0x10e4233445d8872 0x1196493811088c3 0x54a233c9690221 0x6ac08841538066) (w 0x11a635c81108357 0x1cba236c0330d21 0xcc384446f8066 0x11fe39e811088f7)) (q (w 0xef21b2c03306c9 0x10e40f143bd8872 0x6a60d4811083c7 0x4420c7c18f0221) (w 0x10e414844838c8e 0x8ee019823a8523 0x442016c4390059 0x404088419d833a))) (q (q (w 0x72e01981ca8203 0x44204dc09b0221 0xcdc088401d803a 0x10e60198834866f) (w 0xbaa164c0330591 0xcc00c42eb8066 0xdd61ba81108033 0x6b2039c0730221)) (q (w 0x6e408840338066 0x4461048110835b 0x118a0dcc6d70a15 0x82625384a5080e) (w 0x42203c3910b89 0x11c40644463883a 0x121e18e85a4890b 0x322248c6cf0191)))) (q (q (q (w 0x4fc283449391ee 0x4d609a83868933 0x167a24dc8290a81 0x215433e8541023a) (w 0x12860948596823b 0x150408c88790a0d 0x474250859f06fa 0x12642cf411d8a4a)) (q (w 0xdf62cb8123023e 0x13c416411d823a 0x209a24cc11500fa 0x83c2ac411d823a) (w 0x1dc032806906aa 0x109418a85a08943 0x123c00986590d3a 0x2b405e817f02e6))) (q (q (w 0x14c08a81d311aa 0x166c17984a1027e 0x35a0b9c0a50c86 0x38441686e911aa) (w 0x5ce05282f302e6 0x20b40e4817b019d 0x3fc1568235046e 0x3fe250807b02e6)) (q (w 0x4541aa80ef0329 0x128407f804f105a 0x3bc416819481ff 0x1f424c804f06aa) (w 0x4942ac40ef81fe 0x3bc0328069105a 0x14c05181c881df 0x3bc014802f06aa)))))) (q (q (q (q (q (w 0x1502029c11d022e 0x165a029c05306fa 0x14c29285410236 0x4a409e859e81df) (w 0x3bc02985250b2e 0x4ac0eb859e80a7 0x3be02985070b2e 0x3bc2a0811f0b2d)) (q (w 0x872029c0530a0e 0x8ac02c40ef83da 0x3fe0bd826880b3 0x6a422281a111d1) (w 0x113c224842e823b 0x71416b81b8827b 0x5ce1a583f91076 0x5cc2e2869f0565))) (q (q (w 0x17b416b809c82e7 0x1e6c0b986050a3a 0x276436874f0756 0xaaa0b9c38f0c09) (w 0x1c9c363808d020a 0xfe41068585038a 0x1a7c019408d8022 0x5cc04681a98b8a)) (q (w 0x27416885570502 0x11341df813d0026 0x87409080110946 0x73447981a10346) (w 0xfc0ad815f10de 0xdcc1b084090552 0x6a2046c69b06ce 0x10ec2df409d86ca)))) (q (q (q (w 0x1cac04e861908c6 0x73447981a30242 0xfc204815b02be 0x21bc1b3837306c2) (w 0x23434d84090026 0x236204869b027a 0x20142e283b30b9d 0x44069847b070e)) (q (w 0xd74047810f020a 0x1e9c226822b007e 0x4840ad815f043a 0xbcc3e58465019a) (w 0x21bc386868f0aae 0xaa404684a70342 0x236204811d0812 0xc4047c03f0191))) (q (q (w 0x27417f8010813b 0x33606d86e0813b 0x45c09182290b65 0x16ac2a181970482) (w 0x1724044860c823b 0x76c11284bd0e16 0x116c00888ad023a 0x110c11b822b075a)) (q (w 0x8fa09ec08d013a 0x44385820d035e 0x8ac45681db044a 0x5ce046809d0886) (w 0x42066c0cd0ea5 0x76c0b985c9097a 0x23404e84430456 0x110c11b822b023a))))) (q (q (q (q (w 0x101a08ec08d013a 0x8a406988050066 0x8743a98105021e 0xb440d3815b02be) (w 0xc9c197819b0e1a 0xbdc437827704ae 0x110c0d0811d0812 0x65a019c08d013a)) (q (w 0x7d42d540cd819a 0x36c08786e1032a 0x48445b875302a2 0x33401981170452) (w 0x95c19783270682 0xfcc14c83c105ee 0x21bc218811d07ea 0x8dc0d0819b027a))) (q (q (w 0x27413b84430456 0x1552019c409011a 0x173a046c5cf040e 0x45c11440cd842e) (w 0x150c09185b2820b 0x21b4430411d8b56 0x57e1e583da827b 0xd020b9c1bb0489)) (q (w 0x4a415c41958da2 0x66c41285c48337 0x21e4285419b8732 0x1514294867d0232) (w 0xda0d1c3730336 0xdcc0cd81a3026e 0x6a61b381208347 0x6be0d482c70345)))) (q (q (q (w 0x17f42e381230a99 0x96c04a844a8373 0x24c2254095883e 0xd6c024843f0ab2) (w 0x1562024c31308ca 0x112c21f809301d6 0x25406081508127 0x112c04983df0532)) (q (w 0xa841d54093887e 0x24c0248415012a 0xaa409e82568093 0x24e1d482d307fa) (w 0x19ca09ec2d10721 0x35413441c992a2 0x3a4075855c81ab 0x81e20980c883a7))) (q (q (w 0x252210bc4210191 0x1392023c0470c8a 0x8762108893052e 0x95a114c4750591) (w 0xe4c1d787a5061a 0x6c1e4871f05ea 0x4e609c86808037 0x8fe12a83250e2d)) (q (w 0x13942ae83a10e71 0x1e142b0425589ee 0x25c46f80c484b7 0xe6c08382cc84ef) (w 0x9da083c25b067e 0x41e12d810705ea 0x8a630082290bf9 0x4212dc46d001d))))))) (q (q (q (q (q (q (w 0x200c19c42778872 0x167c23c8303015a 0xa4c048867a8503 0xf8415a83bd06a6) (w 0xa5e04b835300e6 0xa0213bc2ed04ed 0xa060838333052e 0xa7430082770599)) (q (w 0x4c061833f0d0a 0x1714298820b0502 0x41c04b82b50b3e 0xa06061810c84ef) (w 0xc0c05682890025 0x8744284289820e 0xa0418f80c903fa 0x30c04b80ad075e))) (q (q (w 0x420fec31f0512 0x11c3dd852104b6 0xcfc0fe830b0aae 0x25c18f82890186) (w 0x1c04015404780fe 0x11e05680470966 0xb441c880910ad5 0xcfc2ac806f059a)) (q (w 0x7f604b82b50186 0x3141a6813d05e9 0x11c29281fd0026 0x1d22023c277012e) (w 0x31403880230726 0x82c290413d812e 0xcfc246828d0ab2 0x80c1c3813d0186)))) (q (q (q (w 0xb62023c097008e 0xcfc16682d10122 0x25c15a86a904ee 0xe0c0094091808e) (w 0x11c29485970122 0x11e14982770606 0x19fc2ac86870021 0x30c04b84e90316)) (q (w 0x1aac3db85a88123 0x11c14a8090827b 0x8400d85108123 0x8400d418b8046) (w 0x24404b80c50046 0xf84129878083fb 0xd4c14480730636 0x7f404b80c50316))) (q (q (w 0x1572023c091008e 0x11e427b84630876 0x2ec14a80970ab2 0x11c05e80130526) (w 0x43c089865c808f 0x4a023c0470123 0x2b412c833f067a 0x7ac0ef40c58606)) (q (w 0x1bbc2ae418b8056 0x11c0298169015a 0xe720f5c0970022 0x11c20786730c86) (w 0x25c2b48151029e 0xb320a7c1eb020e 0x3160a78113018a 0x43400980fd02f1))))) (q (q (q (q (w 0xc0c05680c509ca 0x1392062c09702a2 0x11e423b801303f2 0x14c04b8151018a) (w 0x120400d40c5808e 0x8a200dc0c50046 0xe640c582ed0706 0xd5c4098011024e)) (q (w 0xb3c00983530036 0x8c06180bb05ea 0x25c18180c500e2 0x6e0238053020e) (w 0x6e00d82950121 0xeaa023c33701e9 0xc4c4a0409188ce 0xaec44781b6812f))) (q (q (w 0x3f603380c8818b 0x1f22083c02d0191 0x934124801108c6 0x44e2d683e70466) (w 0x53e3ff801b100d 0x1620f5c4790ba6 0x83412282df0376 0x93424a873880b3)) (q (w 0xcc1f841fd8496 0xff408985d90752 0x7f210ec1130bb2 0x8762d6821d08e6) (w 0x7ce125824703e5 0x16020fec1fd0b59 0x91c00f4229803e 0x91c114401f849a)))) (q (q (q (w 0x8742eb8477049a 0x8a600f85d6843b 0x175416888450a19 0xaf431282b700be) (w 0x174420b8249048e 0xad410e85db0b02 0x8ce1d48270843b 0x17440f5c1eb00cd)) (q (w 0x53c1144247843a 0x92610e85d10b02 0x135c05782a50a55 0x174412382490ba6) (w 0x11542eb40af843a 0x17640fe8581003e 0xea40fc401f8226 0x177c0f985d30452))) (q (q (w 0x44c0fe85d9003e 0x175410e85d10b02 0x8742e881eb015e 0xa4c0a1873a803f) (w 0x94c05f40af8626 0x7e00f8598817f 0x532089c2f30865 0x46c2374143862e)) (q (w 0xd144118142829b 0x100c20882a70096 0x12e1d483ef05c2 0x7c03180610999) (w 0x7ae32d80c88287 0x4bc14f41f38c5a 0x7f623a83ba83f3 0xbc210ec6430c55)))))) (q (q (q (q (q (w 0x86411802104de 0x5bc1d483fb0535 0x17dc18c809507be 0x242d2847908e6) (w 0x112a0b7c70501d2 0x1d7436742298182 0x92635e8010848f 0xc40b780c9048e)) (q (w 0xd92123c31901d2 0xc64074835b06c2 0x8a4300861d0bee 0x25041b38551048e) (w 0x172c18c80e906b6 0x24b40b780c88453 0x2442b8908848f 0xc0c114892d02de))) (q (q (w 0x24b40b784908497 0x92c3ae416f8452 0x16ec0ed80e902de 0x8a2074c5a50452) (w 0x3a60748249048e 0x4520b7c6f102f1 0x12a114c13300da 0x82c0a642478182)) (q (w 0x600f8000829b 0x1352105c01f09a5 0x7c0a9424b803e 0x2c623c80b0803f) (w 0x7da0a9c46b0641 0x19c12a41f78826 0x94e0a78012849b 0x956075806f0655)))) (q (q (q (w 0x54412a86db07ed 0xd6a12dc59304aa 0x1c7408a426f8626 0x9d63be827484ef) (w 0x1dda140c4f50191 0xec113428986ce 0xa4c12d403b844a 0x5c42e3425b8f9e)) (q (w 0x1b1c0cd85cb0a92 0x118c09480c7022e 0xe240088421082e 0x31e1c480c7024e) (w 0x14620b8c3790b95 0xa360b8812b06f2 0x3440bc818104f9 0x10d213ec3a901a6))) (q (q (w 0xb141e084010dca 0x40c06842958586 0x5b40698295078e 0xa5e12f83d28207) (w 0xa2c11f855704ae 0x56c0f08191013e 0x9f40b7810302ba 0x2dc06f80a1022a)) (q (w 0x9542874191801e 0xfc213ec0110846 0xf4421480cf0dc6 0x5e1e483c3002e) (w 0x9f40c8807105c5 0x108428b850f0a2a 0x45c00884630846 0xe2409080c70732))))) (q (q (q (q (w 0x1c422e4191851a 0x27c11f855680e3 0x5741a881e10fba 0x37c05081150206) (w 0x1e341d4807102a2 0x27e3638121022e 0xb0c067817d0fb9 0x28408a8103052a)) (q (w 0x9b408b812101be 0x19cc354880a819f 0xad404f826d019e 0x27e09081170d8e) (w 0x452067c06f04ed 0x33c33980df02de 0x5a067c11704da 0x5e43eb8557014a))) (q (q (w 0x45c04f86c7019e 0x108400840178242 0x118c2e4409f8b8e 0x19cc12a86c6819f) (w 0x33c00b80bb016e 0xa340c8812b013e 0x5e06383890732 0x24fc069814701dd)) (q (w 0x34204fc0a103ba 0x2840fc809f005e 0x44211854701be 0x108c008402f816e) (w 0x22c2067c563013f 0x136c46d40d3838a 0x34e24e80d30916 0x10340b682f30d95)))) (q (q (q (w 0x16bc06983a9035a 0x3d407b80ad017a 0x3840278273036a 0x4402984230a8e) (w 0xbc0678065022e 0x1a017c399022e 0xa40e781cd03de 0x20c0798140800f)) (q (w 0x151c003807b07d2 0xa417280110846 0x48c01780690176 0xe2406383990d8e) (w 0x111a003c117002e 0x1c124402f8752 0x2941bf82ac800f 0x29415840d3843a))) (q (q (w 0x2ec0148643004e 0x34c274806b04da 0x1b4008841701d2 0xde42a84027822e) (w 0x31c1cc8171004e 0x9e00380170712 0x9c176806d0fe5 0x7e2003c007002e)) (q (w 0x2dc0924017816e 0x8d442a8208804f 0x34e239810680d7 0xe5a077c31f0191) (w 0x3ce08b8369035e 0x3d619a89570689 0x17f207bc41702c1 0x40e2e385150256)))))))) (q (q (q (q (q (q (q (w 0x12c408a80e30241 0x25b2092c1170186 0x3d20a0c6550cfa 0xa408a800501c6) (w 0x30c2588141024a 0x4642a24005822e 0x10407180370a16 0x12c408a8005024e)) (q (w 0x66a07ac1170186 0x45407a82fb01c6 0x1406181170962 0x3d606086a6800b) (w 0x13b402984c70129 0x38c11681d302a2 0x1412e80db01d6 0x131c029412581ea))) (q (q (w 0x38c11681d309da 0x3d400280db01d6 0x1de206dc1250626 0x47c08d887f027e) (w 0x13b40ac815702aa 0xe6a08dc0f5000a 0x45402283470ace 0x239401b4045817a)) (q (w 0xde08b811b008a 0x10408c88e50a15 0xdc2a28673008a 0xda408b80f5000a) (w 0x45c092830901b6 0xaf412c8870806f 0x932020c0110846 0xa1c40b81e50f62)))) (q (q (q (w 0x174181814b0082 0x8a408a83450ac6 0x14c00783990cfe 0x5440958129012a) (w 0x3d400285690ce6 0x762007c037022e 0x137a020c117017a 0x441cc80d3018e)) (q (w 0xdc4048404584aa 0x9bc04a810106da 0x3c0208053008a 0x7242b4400f806e) (w 0x48405e811500ca 0x3d4002800f0336 0x1bea007c037022e 0x3c07580e30392))) (q (q (w 0x1600280f5006e 0x1340c9819900a1 0x9cc032804f017a 0x38407d400f81c2) (w 0x11606f820e8083 0x13611b82350015 0x25a028c30b0681 0xdc0cd80e3005a)) (q (w 0x2f42254091800a 0x125408e40918122 0xdc0028091005a 0x5440168094800b) (w 0x15642398094806f 0xdc06780c902a2 0x19c10b84e48123 0x54401b8091021a))))) (q (q (q (q (w 0x15ca01bc0110ab2 0x4bc01b80690186 0x77c22c403781ea 0x1ecc2c5815d08c2) (w 0x11c15640918682 0x2c13480a708c2 0x1ec0e7842d039a 0xbcc07080090122)) (q (w 0x13c13980bd032a 0x3a005c12f00ca 0xbc088858b0486 0x242438705120a) (w 0xd0413c84b30972 0x13c13980bd032a 0x1162007c12f00ca 0x5fc020848f08c2))) (q (q (w 0x684026885511aa 0x4bc11e81df065a 0x2f402780e10012 0xc7c09e404784e6) (w 0x11c03d858b0d5a 0xd040058279001e 0x4bc002819505a2 0x2f402780650022)) (q (w 0x1eda005c03704e6 0x1aac2d4869505aa 0x3e356831f120a 0x2174247818104d1) (w 0x9fc07f82be809b 0x13403d807d008e 0x440978005001e 0x2f402780650006)))) (q (q (q (w 0xdc139800b0036 0x73c21682688017 0x3e026807b00fa 0x3c18f84610091) (w 0x194001812f0016 0xdc13980bd009e 0xf4c27a81068017 0xdc419282f304ae)) (q (w 0xcfc00d800b0022 0x102007c03704e6 0x11e09782ad0652 0x2f4023800f0625) (w 0xd6a007c03704e6 0x3c0ca82f910aa 0x13c0708065025e 0x3e01b8273017a))) (q (q (w 0x236411e81a10659 0xdcc023407b8102 0x53c01682ea808f 0x215402082fd08b2) (w 0x1ec023834104f2 0x2407081df00ca 0x13c0978273017a 0x57411e80348083)) (q (w 0x2f4005800f0082 0xc0328273009e 0x62a001c12f006e 0x2e456837301ca) (w 0x3e2e481230a9e 0x443b283ed0b45 0x3e0028013001e 0x1404091880d0a9d)))))) (q (q (q (q (q (w 0xe2408b85490b92 0x1e0c0358886806b 0x224c367826508a2 0x24fa01bc011022e) (w 0x10640a81df03d2 0x294065864300f9 0x127408383b8808f 0xdc0238139127e)) (q (w 0x19410d800f0036 0x384027804104e6 0x45c002803509ee 0x172428081230a9e) (w 0x9a007c3890a92 0x37c050893f00ea 0x7b40c1800c8037 0x1d403b893b086a))) (q (q (w 0x1e4219400d834e 0x3402280d1093e 0x6ec0e186150036 0x8a402e8765003e) (w 0x2dc05080df002e 0x442dc800f010e 0x1404091854f0b46 0x181c2b685c90a92)) (q (w 0x115a006c1170712 0x57c21a400f8796 0xe4416882450376 0x172400684270c2a) (w 0x11a200dc8ad08e6 0x187200fc0730836 0x23fc06440278e6a 0xde2c685a0806b)))) (q (q (q (w 0x1061d882350fa1 0x1161d2824b09e5 0xa5a023c3610e81 0x13e1bf88550aae) (w 0x94a00cc6bd0031 0x10ac2a0405d8696 0x1ae0d980c880cb 0xe8a039c14f0cb1)) (q (w 0x1a6c12d4075892a 0x26c0174077833e 0xbe1d483e5061a 0x95c1ca827f030d) (w 0xbc1d483670f72 0x1ee237854e80f3 0x20601f80490cb1 0x1aa043c0990191))) (q (q (w 0x1642df406b8132 0x25e49880c88123 0x235c1f583010471 0x322050c0bf0512) (w 0xefc4a240a591e2 0x29e1fe8737094e 0xff4333827b07c5 0x31e1b3818e817f)) (q (w 0x1a3c3e580a706b1 0x13ac01e81130d36 0x63a01ec3fd0552 0x96a053c38506c2) (w 0xd9410c836105a2 0x67c43682748197 0xa4c05783fd00ee 0x4c1a584fc819f))))) (q (q (q (q (w 0xdcc4a0826f0606 0xd8c15482f281a3 0x117c17940d387fa 0x4a06dc6670912) (w 0xc424940df890a 0xd0418187b481c3 0x252a07ac3d704c6 0xcc4202848d01e2)) (q (w 0x117c1e783dd0612 0x3c634d8257113a 0xd6a07dc7b910ce 0x16fa04dc4470136) (w 0xc2437340e781ce 0x1b5207fc345068e 0x17fa080c463001a 0x524022400d801a))) (q (q (w 0xff4436879a808b 0x94a03bc19f00ee 0xa640f1410d88e2 0x6aa004c00901d6) (w 0xed2075c4370fda 0x54c29a411183be 0xf3429b41138c32 0x5444b340398072)) (q (w 0x46e00280128233 0x213a08fc31104e1 0x10642ca406f80de 0x4961d682708247) (w 0x29631380670149 0x81c016811d0539 0x83403385b70b76 0x189c0338161014a)))) (q (q (q (w 0x4943138097024a 0xeb422d409780ce 0x32c0094097812e 0x1cd42d540a5815e) (w 0x222408d40af832e 0x16ac1e68011015e 0x16cc2db85bb0b7e 0x8c4ab82ca815f)) (q (w 0x133c090813b0e76 0x743878629059e 0x46c13585290526 0x5a40528117000a) (w 0x171c2e785c50022 0x25c0524023812e 0x32e008802311a2 0xa4c387835f0371))) (q (q (w 0xa4c3874125841a 0x46c1a581250aa2 0x198c319811e824b 0x32c09285fd0c02) (w 0x8c03380110c5a 0x70c11182c88197 0x2034277411f8c3a 0x1bc036818d002e)) (q (w 0x14066808d0252 0x184c008811f022e 0x2bc01180cb0c0a 0x11bc2aa401780ce) (w 0x170405382dc8047 0x1be2e285cb0156 0x30c1a4839f061d 0x13a42dd87a1012a))))))) (q (q (q (w 0xe4307409581d2 0x8f402b805a8073 0x45403e808301c6 0xe405d80290266) (w 0x115c16882db00d2 0x67404a80130722 0x834313806709d2 0xb7a014c60f01d2)) (q (w 0xa41a183730ca2 0x7cc106829d0b76 0x4400b809700de 0x25c037820d037e) (w 0x7da014c011002e 0xe62e385cb0b1e 0xd0c07282e509c9 0x40c0dc837301c6))) (q (q (w 0xb942744057822e 0x14641b980e30686 0x15c14180e90aa2 0x45c0958129031a) (w 0xa4002811b0072 0xe604b80170022 0x18042f186330de9 0xa408d80390bfa)) (q (w 0x7ca014c011002e 0x70c30985bf0446 0x136201cc5cf0c3a 0x18c03080b1008a) (w 0xb5401c811b11ba 0x17b430e8613117e 0x4401485bf0c0a 0x5e04b83e7002e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1787947744971800582),(1,123159732002961),(2,1761313),(3,1058472913474953249),(4,129206978699379),(5,15704760443),(6,128657893703713),(7,1049405240543739960),(8,46),(9,1753174),(10,549916578125628597215060713394414268252194),(11,9150666053678559658039),(12,39881018352019772192298728357137604640),(13,579392512634829883031243128887),(14,129202213765184),(15,16711999602),(16,1058472920454586482),(17,74959156740725699584131104),(18,127558852821160),(19,74962255793730082587402272),(21,15704932475),(22,10537099379),(23,129208120156274),(24,2039931),(25,16174653495),(26,1117021358502363246),(27,126457662529590),(29,549472143847866379),(30,1085496716638421106),(31,16174211127),(32,1085496714960543858),(33,1116976274834161696),(35,15839174749),(36,14429339702),(37,1058472920454709362),(38,136899399327878),(39,1085494518622052509),(40,118211795796082),(41,442401),(42,579399464253508108728360362016),(43,71032878413523807229493281),(44,8892389055965251952672),(46,1040445321497026649),(50,5755676917412376477713),(51,15436013623),(53,1080992568529829946),(56,129206508904563),(57,136354945687671),(58,531487983250399279),(59,16175161551),(60,8671010169866832953458),(61,70727916309024102689472544),(63,16712081615),(64,136355616055410),(66,123155503333409),(67,128657960910958),(68,4464575972337149952047),(69,132506252443793),(70,136349911810081),(71,132499339329591),(72,74962293205132187288395808),(73,132506923622514),(75,9150643532931240190007),(76,15705317499),(77,8671010170416991453298),(78,16712081463),(79,909391),(80,9150670557278187036828),(81,8117382631936224346265),(82,8670902026294459637792),(85,1080977166776803392),(88,391845606865551379),(90,9039972078437486870642),(92,16711614645),(95,9150670557278186897607),(98,569514681809629102528514088974),(99,129207717519474),(100,8188248174),(102,1117015862554853409),(103,1085496718249287794),(104,47456020562047131636736079),(105,1085496714155139186),(106,1121528813937549464),(108,15503908999),(109,1121528814138884241),(111,117655932395630),(112,136904633639022),(114,120956816351346),(115,1116959785179627575),(116,16107331696),(117,136904365736050),(119,136347630026807),(120,1121525514261594312),(121,1843233),(122,616563962963207364032739426359),(123,531487985532100655),(125,1121525515335516375),(126,126452025376823),(127,127008023085206),(128,128657893744673),(129,1035951069262037025),(130,16175079457),(131,86319582568558),(133,9187564043223227007144),(134,127007485517939),(136,1099002565973131378),(137,74962034576938928217571383),(140,9150666051473898553478),(141,704545),(142,123155771768865),(144,123155772473377),(145,63229301415990),(147,123155504037921),(154,136354542657593),(155,1843345),(159,15100747921),(161,14351922699557398528015),(163,136905372819534),(166,292766415063326745),(167,15503909071),(176,64878904459323),(178,544988887400505424),(181,1085496718383448252),(182,11275657350),(184,16107036736),(185,97311141593120),(188,127008761233542),(194,136355549880457),(197,128657625596027),(198,1008889883777048600),(203,16643473465),(205,123155772538913),(209,14832304161),(210,1121528813870252205),(212,121506505031713),(216,34760712756848120325087279),(217,131957099716666),(222,16175161570),(226,136353266909241),(227,132506251952285),(229,1117021357562265632),(232,1085496717578207376),(235,1843357),(239,12081062034),(242,129207784521866),(245,136354877882478),(247,815239503753166984),(250,702645109116059681),(253,136904701649010),(254,4058752127208774098982),(258,64469789108232476598198605441363394594),(261,1823976541990764550),(264,544965794837422121),(265,69823804902845401920643094),(266,4464621008332886638617),(267,67078128984111),(268,544988887064903712),(271,1843353),(273,304564381902401096526481186848),(279,16175079577),(281,129208120107122),(285,67078129016879),(288,35738154893344),(290,35737886392352),(291,1058472920454684786),(295,508960090113040416),(296,132504910004400),(304,134156593750109),(309,544983387358937113),(312,15772434639),(320,1035941172181123119),(328,8255332406),(337,1062978718233239690),(338,15101190297),(343,1121528264315601077),(352,549504033443586098),(356,67078129066031),(367,544971293066715168),(371,8855085717161930776614),(373,131956831371382),(375,1040455216967598135),(377,132505379938449),(387,9150666051479267647654),(398,67077927714871),(399,16643973175),(401,963856642121801867),(413,531473140380385302),(417,15772385419),(423,4464621025927757422624),(424,127006882013353),(437,1080987063321100335),(442,69823804979423094368157810),(443,8854729921245959544864),(445,136903493386397),(448,8596727727235715833911),(453,53332488683600),(454,8264825939997686505495),(456,53332220182560),(460,123155503128600),(467,544971292731129894),(468,129208120270962),(469,15705358563),(471,15705333875),(482,16443416690),(492,136904701190297),(500,1085494517279621265),(504,129758144512172),(511,995357646566055968),(517,15704481856),(539,136904365719666),(552,1085494517682217105),(553,136903963148402),(554,136904970133618),(560,16643973235),(574,1121523314835660934),(575,1058473471284396146),(576,116009685147786),(577,120958427046002),(578,67077927714903),(584,131957099806838),(589,5755821035899322810416),(607,1008919575892967457),(609,549504033309073455),(620,3800470679781707800623),(621,1121528813870096557),(628,1080944184179867760),(634,126457662529583),(648,15436791927),(683,132505379938511),(692,1008886590141939808),(711,1035945575864393792),(760,463901001410535438),(765,4464621008333423632416),(785,131951059410991),(790,16108011631),(792,35667370426252419142180911),(805,1013430876330262673),(813,16644882551),(819,132506923630800),(826,1008889889078911009),(827,15101190304),(833,1843360),(836,136904768807138),(845,1810632),(846,1117015867252219958),(856,4058639516323945988113),(862,131955220668463),(866,113257147269167),(869,132505111175335),(871,16108044399),(873,1053965465556877359),(881,16644513965),(882,101716705247376),(889,1117021357562339383),(895,1044962121573064870),(915,927820692370874383),(922,508942495779250208),(927,680108418677530662),(933,132506923630768),(946,128656685785135),(963,549504033108009025),(978,127007620407462),(981,544971293066723360),(984,127008761258150),(988,15772434637),(991,64382089016960390979043464),(993,136905372786745),(1000,134156593750204),(1004,136905574195431),(1006,1085494517749383337),(1036,15771869323),(1037,1008919576698273825),(1039,1080977166776803382),(1040,828750302635163671),(1048,8892371096002165842064),(1055,9150666051479267508390),(1061,436899747295928349),(1062,508942496047685664),(1066,14832697501),(1071,124806650757288),(1076,98967590600871),(1091,1053941280395296874),(1094,927840490828922958),(1097,128658296397871),(1110,15704481907),(1113,128646484713515),(1115,13691846803),(1125,136905372786872),(1139,544971292731113504),(1144,8255332416),(1147,15436013683),(1153,15704481846),(1160,128658296496230),(1202,8855121781696299016225),(1206,15101296793)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2397864 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x155c10c80510b85 0x9641e5866705a2 0xe7c03386310776 0x171c0b48421037a) (w 0x1c9c02882f28053 0x1d2c33381bb0be2 0xeec12c858f0796 0x171c0b484210c62)) (q (w 0x19c2e785c50052 0x440de839f012e 0x13642f14029802e 0x16400b40398bfa) (w 0x6ec11140458052 0x184c0678217007a 0x19c01480450b7e 0xa600b8011012e))) (q (q (w 0x155c0b283c504c1 0x7f41e5866705a2 0x13642e040458b8e 0x17142108169008a) (w 0xe7c04b85c70b9e 0x46c00b8011037a 0x2fc16640458052 0x7fa028c2ed00da)) (q (w 0x1d2c0bd817d1042 0x10442f81fd0796 0x19d4090842102d2 0x25c03380510206) (w 0x440de839f0066 0x5c014811b022e 0x73c446405b808a 0x136440d84bf0082)))) (q (q (q (w 0x1d2a020c11b0066 0x63402b8041001e 0x46c10681290696 0x16c01c81bd073e) (w 0x6f41cf8097041a 0xa408d80170022 0x13642f6400f808a 0x3c30980cd00a2)) (q (w 0x6f41cf80290236 0x1702007c0170022 0x5e152813f05ce 0x13d404582e903a1) (w 0x4407e83670c5a 0x5c2944029801e 0x5a4063801304d6 0x239a00bc5c711e2))) (q (q (w 0x4400b81370c46 0x28200bc00f0052 0x5e007801703ae 0x1254016821f03e9) (w 0x3c07980168053 0x45c09a8022802f 0x16fc007868303ae 0xbaa007c0170b9e)) (q (w 0x5e033800f0062 0x3c00b82b5028d 0x19c00780310502 0xd3c2e0400f8022) (w 0x5e2e785c50b96 0x8e09f81a912d9 0x16fc2d585fb0b75 0x3dc2e5402d8022))))) (q (q (q (q (w 0xe60168011063e 0x125412281b10639 0xe40168011041a 0xe4164861c8073) (w 0xb424a8011063e 0x8e0eb80228073 0xc7c2d5817102c1 0x47420b81068083)) (q (w 0xe4008831f0b76 0x584003836a808b 0x3c008831f008a 0x105c07340458072) (w 0x192a028c0110b76 0x45c01189650346 0x1440b084170d7a 0x4418f80450052))) (q (q (w 0x582011c0410072 0x1b12014c5ab063e 0x8c008802900ee 0xc7c0b080908053) (w 0x17b201cc0290046 0x108c014805900ee 0xa600880230072 0x16cc08e8007020d)) (q (w 0x2cc0b38200800f 0x23410880148073 0x82c26e80dd01da 0x5140c480390002) (w 0x8ac11382250076 0x10f4182844d0fa2 0xedc1f382c10882 0x12540ed811b063e)))) (q (q (q (w 0x1c00881bd073e 0x3c18f80230052 0x60118029020a 0x6f42d5819706ed) (w 0x3c00083a90022 0x12c1238374800f 0x5a00ac3a90042 0x4c1d481bd0466)) (q (w 0x5e0078001002a 0x2ec19d825902f1 0x8843d54021815a 0x1ec40b180c9074e) (w 0xc7c01787b904ae 0x1c00780010752 0x1af2003c017041a 0x9a00bc3a904e2))) (q (q (w 0x3c00083a9037a 0x6da011c5cf0022 0x58c10280b10286 0x1ee40e282570f62) (w 0x70c0118233005e 0x173c2bb860b0c3a 0x5400980070b7e 0x441d481bd002e)) (q (w 0x1e2003c00f0002 0x3c00a80070466 0xd5c08a40078002 0x26c1a181e50902) (w 0xd841c540158752 0x2ac12b87b1002a 0x8cc01787b9003a 0x3c1d481bd022e)))))) (q (q (q (q (q (w 0x46c2e2834b0002 0x5dc0124015800e 0x5e1d4818508fe 0x21a200ac0150b9d) (w 0x35c0f786e302ea 0x11fa010c021003b 0xd2c1cc80210702 0x46c08b83a90252)) (q (w 0x1cfc00e4021802e 0x1c08b831f02c6 0x41d481bd002e 0x2d4088401d801e) (w 0x56c06b83f1016e 0x7441f830702ba 0x6f400b8007022e 0x7600780010752))) (q (q (w 0x95c07282670ad1 0x794147802f06e6 0x49c0cd83230426 0x8400e8399071a) (w 0x6f408d831f041a 0x3c00380050752 0x462002c0150002 0x35c05b80bb1032)) (q (w 0x4a41cc801d0406 0x540028605011a 0x6f400b8007022e 0x1a0c00780010752) (w 0x3c2000c007022e 0x3c000803101ea 0x129c1a182a2800b 0x1e201836f051e)))) (q (q (q (w 0x407d839f0009 0x1c42744005801e 0x32420b86bd01d2 0xc400380050012) (w 0x16000801108e6 0x1d2c06d86e51195 0x400283d10066 0x11540004005801e)) (q (w 0x153a000c005001e 0x72a002c535029a 0x1242004c6150386 0x3e2398001115a) (w 0x10dc07581e7055d 0xeaa00ac00f0002 0xb2200bc01503f6 0xffc229401d8062))) (q (q (w 0x16bc010c84d0456 0x7423c8013029e 0x3c01680150756 0x442dd85ab0002) (w 0x5c2df401d8b66 0x16ac000800f0bf6 0x5e00e80110b76 0x46c23c800100d5)) (q (w 0x39405181de803b 0x4015837301c6 0x21408e80c9022e 0x11e400081b3001e) (w 0x5a011c0170236 0x124200bc023003a 0x4200ec31f0002 0x102c24b800d0012))))) (q (q (q (q (w 0x2600b8001003a 0x541d5800f003d 0x21c004c0090002 0x19a00ac0010d9e) (w 0x24007801505de 0x3e11d80108013 0x102c004803f0b92 0x400540158002)) (q (w 0x5404489108017 0x401581d50022 0x7616f8014802f 0xfa445b869b0315) (w 0x5cc000800904a2 0x8340088055002a 0x5c00e822b002a 0x401a80ef0002))) (q (q (w 0x1efa00bc009007e 0xcec12b812d015a 0x96412f80130226 0x1b941a8817d0dfe) (w 0xf543ee86cb1062 0xe4444382d108a2 0xcc00d804f0906 0x17403d86190de6)) (q (w 0x1b4c2dc86f30c32 0x5c449841d0eca 0x54004803f0002 0x125c08e40178022) (w 0x324000800d0016 0xfc00080170202 0x264047400b8012 0x3600480010016)))) (q (q (q (w 0x19dc15281310009 0x3420e87650b72 0x40058011002a 0x404e80088003) (w 0x1609881c68003 0x48a004c7c30481 0x2942cf400b8002 0x3600085a900a6)) (q (w 0x854006821f0a49 0x16942d485a10016 0x18b4000859700a6 0x240c064400b8022) (w 0x2c31680010cb6 0x168421081ea8017 0x33a006c0110002 0x3400089030522))) (q (q (w 0x4029400b8016 0x165c14884c2801b 0x1cc00882330002 0x1dc00580010b4a) (w 0x168c039800e802b 0x5400580011206 0xc426180108017 0x105c06f400f8016)) (q (w 0x18b4070800a802b 0x6e0008596802f 0x6c000800f0b49 0x760008048801f) (w 0x3e00b800f0a22 0x130c086801f0015 0xc400085970b4a 0x3e008800f0016))))))) (q (q (q (q (q (w 0x2e007807f0015 0xa12003c00701fd 0x36423e83d704c6 0x3e41bd80a8801f) (w 0x80c2a080b910aa 0x213439a822b0462 0x424087804d001e 0x36400380c1017a)) (q (w 0x16a416488f70b2a 0x6400085970522 0x1694005881f0522 0x1e00080110b2e) (w 0x1ac428380030935 0x165435e80071166 0x2c00881c30b36 0x5400085a50b2e))) (q (q (w 0x4400085a50522 0x1c000859e800f 0x166a007c01d000f 0x5600580010042) (w 0x42cd869d049d 0x52007c00f0016 0x3c008801b000e 0x42cf80010b4a)) (q (w 0x16540328506800f 0x1a0c09880010b2e 0x4dc003400f8c46 0x14c0038011001e) (w 0x401b40078002 0x118403a400f8016 0x2c00085950b36 0x27c2cd40158022)))) (q (q (q (w 0x5200bc00b0002 0x2c2cd842301c2 0x5aa00cc0110002 0xebc0d284db0f4a) (w 0xf64344810b02da 0x232c3ec81f107a2 0x641e880d5000e 0x31200dc007002a)) (q (w 0x96402f81c105ae 0x36406183470a0e 0x167c2cb80130006 0x4005859b0846) (w 0x166c211801b090a 0x14018800b0002 0xe0088015000e 0x16542a082310011))) (q (q (w 0x5400380010b2e 0xe00680190006 0x2c2cd80e301a1 0x16a42cf80030002) (w 0x11c42540058002 0x6f406981cd10be 0x1e1c481803d07fa 0x1a741c882d70a0e)) (q (w 0x2c2cd80070092 0x165c00285410b3e 0x10a002c0030002 0x15041188007045e) (w 0x3c002800983ae 0x16542cb85a10cb6 0x240c3c340058002 0x1400180170126))))) (q (q (w 0x42cf8597000e 0x2400380030102 0x14c00085950b2e 0xc00f80058002) (w 0xc402480c90a22 0x400b8003000a 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h79 h91 h95 h97 h108 h109 h114 h126 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u79 Z1589 79) 95) 127)
  have u93 := (R u127 (R u95 (R u79 Z1595 79) 95) 127)
  have u87 := (R u127 (R u95 (R u79 Z1599 79) 95) 127)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u164 := (R Z3654 u209 209)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2397864 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1367 u31 31) u155 155),Z2783,Z4137⟩,⟨Z403,(R u98 Z1838 98),(R Z3092 u188 188),Z403⟩,⟨(R u79 Z751 79),Z2060,Z3896,(R u79 Z751 79)⟩,⟨(R u82 Z1010 82),(R u126 Z2375 126),(R Z4020 u87 87),(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1454,(R u63 Z2824 63),(R u65 Z128 65)⟩,⟨Z486,(R u34 Z1916 34),(R (R u126 (R Z3224 u125 125) 126) u128 128),Z486⟩,⟨Z792,(R u34 Z2125 34),Z3921,Z792⟩,⟨(R u82 Z1113 82),Z2499,(R Z4044 u91 91),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1629 u31 31) u160 160),(R Z2938 u185 185),(R u65 Z231 65)⟩,⟨(R u79 Z551 79),Z1988,(R u63 Z3269 63),(R u79 Z551 79)⟩,⟨(R Z829 u96 96),(R (R (R Z2217 u108 108) u111 111) u123 123),(R Z3944 u91 91),(R Z829 u96 96)⟩,⟨Z1190,Z2623,(R Z4067 u96 96),Z1190⟩⟩,⟨⟨Z316,Z1779,(R u126 Z3004 126),Z316⟩,⟨(R u79 Z646 79),Z2041,Z3495,(R u79 Z646 79)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2329,(R Z3988 u96 96),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨(R (R Z1283 u91 91) u93 93),(R Z2696 u114 114),Z4103,(R (R Z1283 u91 91) u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1399,(R u126 Z2794 126),Z4147⟩,⟨(R u1 Z417 1),(R u109 Z1880 109),(R (R (R Z3118 u108 108) u123 123) u128 128),(R u1 Z417 1)⟩,⟨(R u95 (R u79 Z756 79) 95),(R u109 Z2091 109),(R Z3902 u93 93),(R u95 (R u79 Z756 79) 95)⟩,⟨Z1025,Z2435,(R Z4026 u87 87),Z1025⟩⟩,⟨⟨Z172,(R (R Z1471 u31 31) u157 157),Z2897,Z172⟩,⟨(R Z509 u66 66),(R u98 Z1938 98),(R (R u126 Z3229 126) u128 128),(R Z509 u66 66)⟩,⟨Z796,(R u98 Z2152 98),(R Z3925 u96 96),Z796⟩,⟨(R u82 Z1120 82),Z2525,(R Z4048 u91 91),(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u34 (R u1 Z1666 1) 34),(R (R Z2961 u123 123) u125 125),(R u65 Z238 65)⟩,⟨Z575,(R Z2006 u111 111),(R u63 Z3273 63),Z575⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2222 u111 111) u123 123),Z3950,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1199,(R (R Z2646 u119 119) u123 123),(R Z4074 u96 96),Z1199⟩⟩,⟨⟨(R u79 Z331 79),Z1789,(R u63 Z3023 63),(R u79 Z331 79)⟩,⟨(R u109 (R u79 Z657 79) 109),Z2045,Z3637,(R u109 (R u79 Z657 79) 109)⟩,⟨Z935,(R u109 Z2359 109),Z4000,Z935⟩,⟨(R u82 Z1322 82),(R Z2722 u181 181),Z4110,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1403,(R u63 Z2808 63),Z4155⟩,⟨(R u65 Z441 65),(R u109 Z1887 109),(R (R Z3123 u108 108) u128 128),(R u65 Z441 65)⟩,⟨(R u95 (R u79 Z764 79) 95),Z2100,Z3907,(R u95 (R u79 Z764 79) 95)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z2460 u176 176),(R Z4031 u87 87),(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨Z185,Z1503,(R (R Z2907 u119 119) u128 128),Z185⟩,⟨Z528,(R u98 Z1949 98),(R u63 Z3235 63),Z528⟩,⟨(R u79 Z807 79),(R Z2166 u108 108),Z3931,(R u79 Z807 79)⟩,⟨Z1136,(R u34 (R u18 Z2551 18) 34),(R Z4054 u93 93),Z1136⟩⟩,⟨⟨Z276,(R u98 Z1735 98),(R Z2990 u62 62),Z276⟩,⟨(R Z613 u108 108),Z2011,Z3321,(R Z613 u108 108)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2242,Z3957,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1229 u87 87) u96 96),Z2678,Z4079,(R (R Z1229 u87 87) u96 96)⟩⟩,⟨⟨(R u79 Z344 79),(R Z1794 u97 97),(R u63 Z3030 63),(R u79 Z344 79)⟩,⟨Z703,Z2052,Z3773,Z703⟩,⟨(R u18 Z973 18),(R u109 Z2364 109),Z4010,(R u18 Z973 18)⟩,⟨(R u82 Z1329 82),(R (R Z2747 u119 119) u125 125),Z4116,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1440,(R u63 Z2817 63),Z4160⟩,⟨(R u65 Z449 65),(R u109 Z1898 109),(R u126 Z3220 126),(R u65 Z449 65)⟩,⟨Z788,(R u109 Z2109 109),Z3914,Z788⟩,⟨(R u82 Z1103 82),(R (R Z2485 u111 111) u128 128),(R Z4036 u91 91),(R u82 Z1103 82)⟩⟩,⟨⟨Z194,(R (R Z1547 u93 93) u96 96),Z2912,Z194⟩,⟨Z542,(R Z1982 u167 167),(R u63 Z3241 63),Z542⟩,⟨Z814,(R Z2193 u171 171),Z3937,Z814⟩,⟨(R (R Z1155 u31 31) u151 151),(R Z2615 u179 179),(R Z4060 u93 93),(R (R Z1155 u31 31) u151 151)⟩⟩,⟨⟨(R Z296 u66 66),Z1746,Z2995,(R Z296 u66 66)⟩,⟨(R Z617 u108 108),Z2021,Z3422,(R Z617 u108 108)⟩,⟨(R u82 Z903 82),(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z3984 u91 91),(R u82 Z903 82)⟩,⟨Z1247,Z2682,Z4093,Z1247⟩⟩,⟨⟨Z386,(R u98 Z1826 98),(R u63 Z3037 63),Z386⟩,⟨Z720,Z2056,Z3849,Z720⟩,⟨(R u82 Z1000 82),(R u126 Z2369 126),Z4014,(R u82 Z1000 82)⟩,⟨Z1349,Z2753,Z4121,Z1349⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1394,(R u126 Z2787 126),Z4138⟩,⟨Z404,(R u98 Z1841 98),(R Z3094 u188 188),Z404⟩,⟨(R u79 Z752 79),Z2064,Z3899,(R u79 Z752 79)⟩,⟨(R u82 Z1011 82),(R u63 Z2388 63),(R Z4022 u87 87),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1456,(R u63 Z2826 63),(R u65 Z129 65)⟩,⟨Z497,(R u98 Z1932 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z497⟩,⟨Z793,(R u34 Z2134 34),(R Z3922 u87 87),Z793⟩,⟨(R u82 Z1114 82),Z2511,(R Z4045 u91 91),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1630 u31 31) u160 160),Z2946,(R u65 Z232 65)⟩,⟨(R u79 Z556 79),Z1991,(R u63 Z3270 63),(R u79 Z556 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2218 u108 108) u111 111),(R Z3945 u93 93),(R u18 (R u1 Z833 1) 18)⟩,⟨Z1191,(R (R Z2641 u119 119) u123 123),(R Z4068 u96 96),Z1191⟩⟩,⟨⟨Z319,Z1780,(R u126 Z3010 126),Z319⟩,⟨(R u109 (R u79 Z648 79) 109),Z2042,Z3496,(R u109 (R u79 Z648 79) 109)⟩,⟨Z917,(R u109 Z2356 109),Z3994,Z917⟩,⟨(R u18 Z1297 18),(R Z2697 u114 114),Z4105,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1400,Z2795,Z4149⟩,⟨(R u1 Z421 1),Z1881,(R (R Z3119 u123 123) u128 128),(R u1 Z421 1)⟩,⟨(R u95 (R u79 Z758 79) 95),Z2093,(R Z3903 u96 96),(R u95 (R u79 Z758 79) 95)⟩,⟨Z1037,(R Z2456 u176 176),(R Z4028 u87 87),Z1037⟩⟩,⟨⟨Z176,Z1500,Z2898,Z176⟩,⟨(R Z510 u66 66),(R u98 Z1942 98),(R u63 Z3232 63),(R Z510 u66 66)⟩,⟨Z797,(R u98 Z2160 98),Z3926,Z797⟩,⟨(R u82 Z1121 82),(R (R Z2537 u97 97) u114 114),(R (R Z4050 u93 93) u96 96),(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2964 u123 123) u125 125),(R u65 Z239 65)⟩,⟨Z593,(R (R Z2008 u111 111) u119 119),(R u63 Z3274 63),Z593⟩,⟨(R u82 (R u65 Z859 65) 82),Z2229,Z3952,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1202,Z2647,(R Z4075 u96 96),Z1202⟩⟩,⟨⟨Z333,Z1790,(R u63 Z3024 63),Z333⟩,⟨(R u109 (R u79 Z659 79) 109),Z2046,Z3703,(R u109 (R u79 Z659 79) 109)⟩,⟨Z938,(R u126 (R u109 Z2361 109) 126),Z4006,Z938⟩,⟨(R u82 Z1323 82),(R Z2724 u181 181),Z4111,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1404,(R u63 Z2811 63),Z4156⟩,⟨(R u65 Z443 65),(R u109 Z1892 109),(R u63 Z3135 63),(R u65 Z443 65)⟩,⟨(R u95 (R u79 Z767 79) 95),(R u109 Z2102 109),Z3909,(R u95 (R u79 Z767 79) 95)⟩,⟨(R (R Z1071 u87 87) u93 93),Z2476,(R Z4032 u87 87),(R (R Z1071 u87 87) u93 93)⟩⟩,⟨⟨(R Z190 u66 66),Z1512,(R (R Z2909 u119 119) u128 128),(R Z190 u66 66)⟩,⟨Z532,(R u98 Z1950 98),(R u63 Z3237 63),Z532⟩,⟨(R u79 Z808 79),Z2170,Z3934,(R u79 Z808 79)⟩,⟨(R (R Z1151 u31 31) u151 151),(R u34 (R u18 Z2560 18) 34),(R Z4056 u93 93),(R (R Z1151 u31 31) u151 151)⟩⟩,⟨⟨Z287,(R u98 Z1736 98),(R Z2991 u62 62),Z287⟩,⟨(R Z614 u108 108),Z2016,Z3325,(R Z614 u108 108)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z2307 109),Z3958,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1230 u87 87) u96 96),Z2679,Z4081,(R (R Z1230 u87 87) u96 96)⟩⟩,⟨⟨(R Z349 u87 87),(R Z1795 u97 97),(R u63 Z3031 63),(R Z349 u87 87)⟩,⟨Z705,Z2053,Z3774,Z705⟩,⟨(R u82 Z997 82),(R u126 (R u109 Z2365 109) 126),Z4011,(R u82 Z997 82)⟩,⟨(R u82 Z1331 82),(R (R Z2748 u119 119) u125 125),Z4118,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1441 u91 91) u96 96),(R u63 Z2820 63),Z4162⟩,⟨(R u65 Z450 65),(R Z1901 u97 97),(R u126 Z3221 126),(R u65 Z450 65)⟩,⟨Z789,(R Z2114 u97 97),Z3915,Z789⟩,⟨(R u82 Z1107 82),(R (R (R Z2486 u108 108) u111 111) u128 128),(R Z4038 u91 91),(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z211 1),Z1617,(R Z2933 u185 185),(R u1 Z211 1)⟩,⟨(R u79 Z543 79),(R Z1983 u167 167),(R u63 Z3242 63),(R u79 Z543 79)⟩,⟨Z816,(R Z2195 u171 171),Z3938,Z816⟩,⟨Z1182,(R Z2616 u179 179),(R Z4061 u93 93),Z1182⟩⟩,⟨⟨(R Z298 u66 66),Z1763,(R u126 Z2997 126),(R Z298 u66 66)⟩,⟨Z618,Z2031,Z3428,Z618⟩,⟨(R u82 Z906 82),(R (R (R u109 Z2325 109) u111 111) u125 125),(R Z3985 u93 93),(R u82 Z906 82)⟩,⟨Z1248,Z2690,Z4095,Z1248⟩⟩,⟨⟨Z400,(R u98 Z1828 98),Z3071,Z400⟩,⟨Z721,Z2057,Z3854,Z721⟩,⟨(R u82 Z1007 82),Z2370,(R (R Z4017 u87 87) u91 91),(R u82 Z1007 82)⟩,⟨(R (R Z1363 u31 31) u155 155),(R Z2779 u62 62),Z4122,(R (R Z1363 u31 31) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1395,(R u126 Z2788 126),Z4139⟩,⟨Z405,(R Z1850 u108 108),(R Z3096 u188 188),Z405⟩,⟨(R u95 (R u79 Z753 79) 95),Z2080,(R Z3900 u87 87),(R u95 (R u79 Z753 79) 95)⟩,⟨(R u82 Z1012 82),(R u63 Z2390 63),(R Z4023 u87 87),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1469 u31 31) u157 157),Z2859,(R u65 Z130 65)⟩,⟨Z498,(R u98 Z1936 98),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z498⟩,⟨Z794,(R u98 Z2148 98),(R Z3923 u91 91),Z794⟩,⟨(R u82 Z1115 82),Z2512,(R Z4046 u91 91),(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1631 u31 31) u160 160),(R (R Z2959 u123 123) u125 125),(R u65 Z233 65)⟩,⟨(R Z562 u91 91),Z1997,(R u63 Z3271 63),(R Z562 u91 91)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R (R Z2219 u108 108) u111 111) u123 123),(R Z3946 u96 96),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1192,(R (R Z2642 u119 119) u123 123),(R Z4070 u96 96),Z1192⟩⟩,⟨⟨(R u79 Z328 79),Z1781,(R Z3015 u114 114),(R u79 Z328 79)⟩,⟨(R u109 Z651 109),Z2043,Z3503,(R u109 Z651 109)⟩,⟨Z922,(R u109 Z2357 109),Z3995,Z922⟩,⟨(R u82 Z1316 82),(R Z2699 u114 114),Z4108,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1401,(R u126 Z2799 126),Z4153⟩,⟨(R u65 Z434 65),Z1882,(R (R (R Z3120 u108 108) u123 123) u128 128),(R u65 Z434 65)⟩,⟨(R u79 Z761 79),(R u109 Z2096 109),Z3904,(R u79 Z761 79)⟩,⟨Z1038,(R Z2458 u176 176),(R Z4029 u87 87),Z1038⟩⟩,⟨⟨Z177,Z1501,Z2904,Z177⟩,⟨Z512,(R u98 Z1943 98),(R u63 Z3233 63),Z512⟩,⟨(R u79 Z804 79),(R u98 Z2161 98),Z3928,(R u79 Z804 79)⟩,⟨Z1126,(R (R Z2538 u97 97) u114 114),(R Z4051 u93 93),Z1126⟩⟩,⟨⟨Z244,(R u34 (R u1 Z1669 1) 34),Z2965,Z244⟩,⟨Z597,(R (R Z2009 u111 111) u119 119),Z3317,Z597⟩,⟨(R u82 (R u65 Z862 65) 82),Z2230,Z3955,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1224,Z2652,(R Z4076 u96 96),Z1224⟩⟩,⟨⟨(R u79 Z335 79),Z1791,(R u63 Z3025 63),(R u79 Z335 79)⟩,⟨Z671,Z2047,Z3756,Z671⟩,⟨(R (R Z964 u87 87) u91 91),(R u109 Z2362 109),Z4007,(R (R Z964 u87 87) u91 91)⟩,⟨(R u82 Z1325 82),(R Z2726 u181 181),Z4112,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1413,(R u63 Z2814 63),Z4158⟩,⟨(R u65 Z446 65),(R u109 Z1893 109),(R u63 Z3137 63),(R u65 Z446 65)⟩,⟨(R (R u79 Z772 79) u111 111),(R u109 Z2103 109),Z3912,(R (R u79 Z772 79) u111 111)⟩,⟨Z1076,(R (R (R Z2482 u108 108) u111 111) u128 128),(R (R Z4034 u91 91) u93 93),Z1076⟩⟩,⟨⟨(R Z191 u66 66),(R u126 Z1545 126),(R (R Z2910 u119 119) u128 128),(R Z191 u66 66)⟩,⟨(R Z534 u15 15),Z1958,(R u63 Z3238 63),(R Z534 u15 15)⟩,⟨(R u79 Z810 79),Z2183,Z3935,(R u79 Z810 79)⟩,⟨(R (R Z1153 u31 31) u151 151),(R u34 (R u18 Z2561 18) 34),(R Z4057 u93 93),(R (R Z1153 u31 31) u151 151)⟩⟩,⟨⟨Z288,(R u98 Z1739 98),(R u126 Z2992 126),Z288⟩,⟨(R Z615 u108 108),Z2019,Z3327,(R Z615 u108 108)⟩,⟨(R u82 Z901 82),(R u109 Z2311 109),Z3959,(R u82 Z901 82)⟩,⟨Z1235,Z2680,Z4085,Z1235⟩⟩,⟨⟨Z380,(R Z1796 u97 97),(R u63 Z3035 63),Z380⟩,⟨Z718,Z2054,Z3817,Z718⟩,⟨(R u82 Z998 82),(R u126 Z2367 126),Z4012,(R u82 Z998 82)⟩,⟨(R u82 Z1332 82),(R (R Z2750 u119 119) u125 125),Z4119,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1442 u91 91) u96 96),(R u63 Z2821 63),Z4163⟩,⟨(R u65 Z452 65),Z1905,(R u126 Z3222 126),(R u65 Z452 65)⟩,⟨Z790,Z2117,Z3916,Z790⟩,⟨(R u82 Z1108 82),(R (R Z2487 u108 108) u128 128),(R Z4039 u91 91),(R u82 Z1108 82)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1627 u31 31) u160 160),(R Z2934 u185 185),(R u1 Z212 1)⟩,⟨(R u79 Z545 79),(R Z1984 u167 167),(R u63 Z3244 63),(R u79 Z545 79)⟩,⟨Z818,(R Z2196 u171 171),Z3942,Z818⟩,⟨Z1184,(R Z2619 u179 179),(R Z4062 u93 93),Z1184⟩⟩,⟨⟨Z300,Z1777,(R u126 Z2998 126),Z300⟩,⟨(R (R Z640 u15 15) u45 45),Z2039,Z3445,(R (R Z640 u15 15) u45 45)⟩,⟨(R u82 Z907 82),(R (R (R u109 Z2326 109) u111 111) u125 125),(R Z3986 u93 93),(R u82 Z907 82)⟩,⟨Z1271,Z2691,Z4097,Z1271⟩⟩,⟨⟨Z401,(R u98 Z1829 98),Z3081,Z401⟩,⟨Z722,Z2058,Z3866,Z722⟩,⟨(R u82 Z1008 82),(R u126 Z2371 126),(R (R Z4018 u87 87) u93 93),(R u82 Z1008 82)⟩,⟨(R (R Z1364 u31 31) u155 155),(R u126 Z2781 126),Z4135,(R (R Z1364 u31 31) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1397,(R u126 Z2793 126),Z4143⟩,⟨Z406,Z1852,Z3112,Z406⟩,⟨(R u79 Z755 79),(R Z2089 u45 45),(R Z3901 u91 91),(R u79 Z755 79)⟩,⟨Z1023,(R u63 Z2399 63),(R Z4025 u87 87),Z1023⟩⟩,⟨⟨Z139,(R (R Z1470 u31 31) u157 157),Z2869,Z139⟩,⟨Z504,(R u98 Z1937 98),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z504⟩,⟨Z795,(R u98 Z2151 98),(R Z3924 u93 93),Z795⟩,⟨(R u82 Z1119 82),Z2513,(R Z4047 u91 91),(R u82 Z1119 82)⟩⟩,⟨⟨(R u65 Z237 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2960 u123 123) u125 125),(R u65 Z237 65)⟩,⟨Z565,(R (R Z2005 u111 111) u119 119),(R u63 Z3272 63),Z565⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3949,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1196,(R (R Z2645 u119 119) u123 123),(R Z4073 u96 96),Z1196⟩⟩,⟨⟨Z330,Z1782,(R u63 Z3019 63),Z330⟩,⟨(R u109 Z653 109),Z2044,Z3613,(R u109 Z653 109)⟩,⟨Z934,(R u126 (R u109 Z2358 109) 126),Z3996,Z934⟩,⟨(R u82 Z1319 82),Z2700,Z4109,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1402,(R Z2802 u114 114),Z4154⟩,⟨(R u65 Z437 65),(R u109 Z1886 109),(R (R (R Z3122 u108 108) u123 123) u128 128),(R u65 Z437 65)⟩,⟨(R u95 (R u79 Z762 79) 95),(R u109 Z2097 109),Z3906,(R u95 (R u79 Z762 79) 95)⟩,⟨Z1059,(R Z2459 u176 176),(R Z4030 u87 87),Z1059⟩⟩,⟨⟨Z184,Z1502,(R (R Z2906 u119 119) u128 128),Z184⟩,⟨Z522,(R u98 Z1948 98),(R u63 Z3234 63),Z522⟩,⟨(R u79 Z805 79),(R u98 Z2163 98),Z3929,(R u79 Z805 79)⟩,⟨Z1130,(R (R Z2539 u97 97) u114 114),(R Z4053 u93 93),Z1130⟩⟩,⟨⟨Z275,(R u34 (R Z1729 u2 2) 34),Z2969,Z275⟩,⟨Z612,(R (R Z2010 u111 111) u119 119),Z3318,Z612⟩,⟨(R u82 (R u65 Z864 65) 82),Z2233,Z3956,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1227,Z2655,(R Z4077 u96 96),Z1227⟩⟩,⟨⟨(R u79 Z341 79),Z1792,(R u63 Z3029 63),(R u79 Z341 79)⟩,⟨Z702,Z2051,Z3765,Z702⟩,⟨(R (R Z969 u87 87) u91 91),(R u126 (R u109 Z2363 109) 126),Z4008,(R (R Z969 u87 87) u91 91)⟩,⟨(R u82 Z1328 82),Z2732,Z4115,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1436,(R u63 Z2815 63),Z4159⟩,⟨(R u65 Z447 65),Z1894,(R u63 Z3139 63),(R u65 Z447 65)⟩,⟨Z777,Z2106,Z3913,Z777⟩,⟨(R u18 Z1087 18),(R (R (R Z2484 u108 108) u111 111) u128 128),(R (R Z4035 u91 91) u96 96),(R u18 Z1087 18)⟩⟩,⟨⟨(R Z193 u66 66),(R u126 Z1546 126),(R Z2911 u128 128),(R Z193 u66 66)⟩,⟨(R u79 Z539 79),(R Z1979 u167 167),(R u63 Z3239 63),(R u79 Z539 79)⟩,⟨(R u79 Z812 79),(R Z2191 u171 171),Z3936,(R u79 Z812 79)⟩,⟨(R (R Z1154 u31 31) u151 151),Z2594,(R Z4059 u93 93),(R (R Z1154 u31 31) u151 151)⟩⟩,⟨⟨Z289,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2994,Z289⟩,⟨(R Z616 u108 108),Z2020,Z3328,(R Z616 u108 108)⟩,⟨(R u82 Z902 82),(R u109 Z2320 109),(R Z3982 u87 87),(R u82 Z902 82)⟩,⟨Z1236,Z2681,Z4091,Z1236⟩⟩,⟨⟨Z383,(R Z1824 u164 164),(R u63 Z3036 63),Z383⟩,⟨Z719,Z2055,Z3823,Z719⟩,⟨(R u82 Z999 82),Z2368,Z4013,(R u82 Z999 82)⟩,⟨(R u82 Z1334 82),(R (R Z2752 u119 119) u125 125),Z4120,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1452,(R u63 Z2823 63),Z4165⟩,⟨Z455,(R u34 Z1910 34),(R u126 Z3223 126),Z455⟩,⟨Z791,(R u34 Z2122 34),Z3918,Z791⟩,⟨(R u82 Z1109 82),Z2488,(R Z4041 u91 91),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1628 u31 31) u160 160),(R Z2935 u185 185),(R u65 Z227 65)⟩,⟨Z547,Z1985,(R (R u63 (R Z3247 u31 31) 63) u191 191),Z547⟩,⟨Z821,Z2211,(R Z3943 u87 87),Z821⟩,⟨Z1187,(R Z2620 u179 179),(R Z4063 u93 93),Z1187⟩⟩,⟨⟨Z310,Z1778,(R u126 Z3003 126),Z310⟩,⟨(R u79 Z645 79),Z2040,Z3488,(R u79 Z645 79)⟩,⟨(R u82 Z910 82),(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z3987 u96 96),(R u82 Z910 82)⟩,⟨(R (R Z1282 u91 91) u93 93),Z2693,Z4099,(R (R Z1282 u91 91) u93 93)⟩⟩,⟨⟨Z402,(R u98 Z1837 98),Z3083,Z402⟩,⟨Z723,Z2059,Z3895,Z723⟩,⟨(R u82 Z1009 82),(R u126 Z2374 126),(R (R Z4019 u87 87) u96 96),(R u82 Z1009 82)⟩,⟨(R (R Z1366 u31 31) u155 155),Z2782,Z4136,(R (R Z1366 u31 31) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
