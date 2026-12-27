import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 97318524510375) (lf 120960373571738) (lf 3309929)) (node (lf 114910844559501) (lf 8120639543) (lf 1908841) (lf 131951999451166)) (node (lf 10537361547) (lf 1745101) (lf 67627817787443) (lf 15704342595)) (node (lf 417827) (lf 132505178546321) (lf 139104664527069) (lf 417827))) (node (node (lf 13355835527) (lf 132503030849705) (lf 16980353181) (lf 117657408552976)) (node (lf 14161207443) (lf 549472143847866394) (lf 1117024664621220008) (lf 15704809578)) (node (lf 6936696433977169445004) (lf 1646791) (lf 66528306159669) (lf 126458199326806)) (node (lf 10847144904496058220550) (lf 16309182611) (lf 974959) (lf 10847144904496058220550))) (node (node (lf 5033385995) (lf 133603213598867) (lf 576514084926357584) (lf 123155503644696)) (node (lf 47832447049751) (lf 8389107771) (lf 139104396091627) (lf 15704899690)) (node (lf 10671579287) (lf 6241755211) (lf 8121147495) (lf 16912449637)) (node (lf 12416524455) (lf 531476438915268630) (lf 3227907) (lf 12416524455))) (node (node (lf 43432789811215) (lf 31339772698647) (lf 133056612294818) (lf 128653330300956)) (node (lf 12416393365) (lf 1499295) (lf 7449960527) (lf 138550679928886)) (node (lf 6509830173) (lf 61028197523471) (lf 16712114361) (lf 6509830173)) (node (lf 8633859947400709554314) (lf 16711852185) (lf 3350935) (lf 8633859947400709554314)))) (node (node (node (lf 1204363) (lf 11745452199) (lf 53332555767837) (lf 3277175)) (node (lf 7674638247921714299016) (lf 8120639513) (lf 108807751488355205353373736) (lf 1425443)) (node (lf 12550660251) (lf 56630687948871) (lf 4501537042520552914994) (lf 16912449603)) (node (lf 1466531) (lf 1080978823225868432) (lf 139104597410012) (lf 1466531))) (node (node (lf 7305658333200028598407) (lf 797232803100295312) (lf 123709890863261) (lf 131951059927056)) (node (lf 7748434236364146507923) (lf 12685107355) (lf 4501501009324950700074) (lf 16241680498)) (node (lf 8117414155484147122316) (lf 15638077641) (lf 136905641320661) (lf 136353804124246)) (node (lf 127004935774343) (lf 1745107) (lf 8658067577) (lf 127004935774343))) (node (node (lf 13624270987) (lf 8929061901273685835922) (lf 15101305041) (lf 133051108442136)) (node (lf 100615985504407) (lf 8389107741) (lf 139104127639725) (lf 16912859260)) (node (lf 18144022470673) (lf 15906480331) (lf 7986896983) (lf 136354877866086)) (node (lf 15637815465) (lf 118211594469526) (lf 3178789) (lf 15637815465))) (node (node (lf 96216999387275) (lf 531455546046595094) (lf 61029808365607) (lf 138548935098396)) (node (lf 6789122479188201341064) (lf 32989107322912) (lf 62129856946225) (lf 123157785346106)) (node (lf 88521357631633) (lf 4058707078016750108686) (lf 8389615675) (lf 88521357631633)) (node (lf 7315267629) (lf 16711753881) (lf 3293509) (lf 7315267629)))) (node (node (node (lf 1105927) (lf 3288702993) (lf 15101305045) (lf 83572547584016)) (node (lf 1204243) (lf 136901614280857) (lf 136904835915977) (lf 12482723875)) (node (lf 33537051025421) (lf 127008023044231) (lf 134706483585203) (lf 15435874382)) (node (lf 1384611) (lf 12470386349580669698066) (lf 1139544861982818492) (lf 1384611))) (node (node (lf 92919001391241) (lf 32439284424723) (lf 9298167940976408625308) (lf 85772107743256)) (node (lf 954862087250813074) (lf 12550824091) (lf 129207851638955) (lf 12215238710)) (node (lf 18144022454287) (lf 58829174300683) (lf 134706483601589) (lf 131956428636256)) (node (lf 6715398561535624495238) (lf 2007253) (lf 8658034801) (lf 6715398561535624495238))) (node (node (lf 86321394720907) (lf 16443154611) (lf 123709823778976) (lf 11678220316)) (node (lf 118209782145171) (lf 139100905971869) (lf 132507057627309) (lf 117659958689846)) (node (lf 2214846489) (lf 14027432077) (lf 7986667575) (lf 136355146301546)) (node (lf 58827831877675) (lf 15101255881) (lf 3309861) (lf 58827831877675))) (node (node (lf 783713206245908614) (lf 12282388631) (lf 4353927053985891008550) (lf 100066161770526)) (node (lf 32437673631771) (lf 70372502667296) (lf 132507057660081) (lf 131953878499386)) (node (lf 88521223381137) (lf 62128917192783) (lf 13946297033705831350330) (lf 88521223381137)) (node (lf 15906218155) (lf 1117015867118911640) (lf 3162451) (lf 15906218155)))) (node (node (node (lf 2617434119) (lf 7583703057) (lf 16980353237) (lf 100065222246416)) (node (lf 12013707411) (lf 1531963) (lf 132506789159081) (lf 14362001443)) (node (lf 86322065875085) (lf 1646665) (lf 134156727763122) (lf 16643981390)) (node (lf 1482925) (lf 16309199059) (lf 1056863) (lf 1482925))) (node (node (lf 900812294652559497) (lf 133603213615283) (lf 6376054863) (lf 102264782405656)) (node (lf 47832447000599) (lf 1548349) (lf 1062978719843958954) (lf 14362722390)) (node (lf 423355959239458830) (lf 15772246155) (lf 1135043461982863540) (lf 15435874405)) (node (lf 7046766631) (lf 47834326425623) (lf 1056881) (lf 7046766631))) (node (node (lf 918828891648401546) (lf 16443220149) (lf 106994141352965631956762658) (lf 10469621788)) (node (lf 10268893333) (lf 1532087) (lf 7584211051) (lf 128655075131446)) (node (lf 6509830175) (lf 44535523139655) (lf 4722911483303528562744) (lf 138554572243056)) (node (lf 129204227498123) (lf 14430052505) (lf 3244331) (lf 129204227498123))) (node (node (lf 2951695242168969052172) (lf 1515577) (lf 127558852821190) (lf 117658348077086)) (node (lf 87421711769739) (lf 811075) (lf 132506990543024) (lf 639043)) (node (lf 725166411895472272) (lf 123709085556881) (lf 4722929499901061333084) (lf 725166411895472272)) (node (lf 12684992653) (lf 14765670602) (lf 3162467) (lf 12684992653))))) (node (node (node (node (lf 1138823) (lf 11879702699) (lf 14094516378) (lf 3285391)) (node (lf 114910844690577) (lf 66524279136281) (lf 66528037642343) (lf 133051511095326)) (node (lf 12550643867) (lf 14228750536) (lf 64329148424243) (lf 16107044931)) (node (lf 811043) (lf 132506252353681) (lf 139104664527037) (lf 811043))) (node (node (lf 11208417415) (lf 132503030849681) (lf 139103322218709) (lf 123154966773776)) (node (lf 12013756563) (lf 549472143847800858) (lf 1925227) (lf 16107044899)) (node (lf 8117288054694580748428) (lf 15638012103) (lf 68727329415253) (lf 128657222615126)) (node (lf 96218610196615) (lf 1089988771796639890) (lf 974943) (lf 96218610196615))) (node (node (lf 10403029131) (lf 6863008549520194945170) (lf 576514084926357536) (lf 126454038577176)) (node (lf 87421443301523) (lf 4094074909) (lf 132507057873101) (lf 16107552880)) (node (lf 720663361889681550) (lf 6241787981) (lf 8121147479) (lf 128658296356966)) (node (lf 11342766217) (lf 4353854987594686316566) (lf 3260675) (lf 11342766217))) (node (node (lf 43432789794827) (lf 65424767508503) (lf 827491) (lf 131951865233436)) (node (lf 10805780617) (lf 1433759) (lf 7449927759) (lf 12482797626)) (node (lf 2214797329) (lf 4058707078566841499718) (lf 136905574121656) (lf 2214797329)) (node (lf 1417261) (lf 16711950537) (lf 3178821) (lf 1417261)))) (node (node (node (lf 1335435) (lf 11745452175) (lf 68725987057741) (lf 3187075)) (node (lf 7674638256168252850316) (lf 136901614297269) (lf 136905372803303) (lf 1425571)) (node (lf 12550627475) (lf 47834057990151) (lf 4501537041969656250418) (lf 14362001486)) (node (lf 1859747) (lf 1728595) (lf 139104597409980) (lf 1859747))) (node (node (lf 84122371432583) (lf 1080961229026328744) (lf 139103322218653) (lf 133050571571216)) (node (lf 86321931657363) (lf 103916399648939) (lf 130307900334283) (lf 16644333688)) (node (lf 8117414157133615890572) (lf 1908937) (lf 136905641320629) (lf 138552827412566)) (node (lf 127005875364007) (lf 14832804051) (lf 8658067569) (lf 127005875364007))) (node (node (lf 11476885643) (lf 12416622771) (lf 15101304993) (lf 136349643374616)) (node (lf 100615582834823) (lf 139100906021045) (lf 130307900154029) (lf 102266795671606)) (node (lf 2214846493) (lf 13758980237) (lf 7986896951) (lf 138553901154406)) (node (lf 15637881001) (lf 15101255893) (lf 3195173) (lf 15637881001))) (node (node (lf 87420906365063) (lf 531454995955236886) (lf 61029808136231) (lf 10603487262)) (node (lf 1269787) (lf 70372771168304) (lf 62129856913457) (lf 12483076154)) (node (lf 123705863954589) (lf 1712209) (lf 8255332459) (lf 123705863954589)) (node (lf 11879686315) (lf 1117015867253227720) (lf 3342661) (lf 11879686315)))) (node (node (node (lf 1006706695) (lf 7583703085) (lf 15101305037) (lf 85771570872336)) (node (lf 3422740499) (lf 136901614182553) (lf 136904835915945) (lf 12483584058)) (node (lf 51131384569883) (lf 126458200129735) (lf 133605898215603) (lf 15704342606)) (node (lf 1417379) (lf 12470512450370236071954) (lf 1056891) (lf 1417379))) (node (node (lf 110511187435657) (lf 63225878470707) (lf 6510338135) (lf 86871619387416)) (node (lf 1237015) (lf 12550758555) (lf 129758144512202) (lf 12483674170)) (node (lf 18144022421519) (lf 12175328511995280900106) (lf 139104933028053) (lf 133055940280416)) (node (lf 8486322024707362447522) (lf 16443482325) (lf 8658034785) (lf 8486322024707362447522))) (node (node (lf 95118293082253) (lf 12685090997) (lf 1859683) (lf 100066027552796)) (node (lf 118208171532423) (lf 139100905906333) (lf 1080994218401956012) (lf 123157516910646)) (node (lf 53328528793625) (lf 15906611405) (lf 113038991888536552793096246) (lf 138554169589866)) (node (lf 58827831861259) (lf 16711950551) (lf 3162407) (lf 58827831861259))) (node (node (lf 783713206178758790) (lf 100617327796375) (lf 128108608643271) (lf 102265185058846)) (node (lf 32437673615379) (lf 581699) (lf 132506990739664) (lf 133053390143546)) (node (lf 123705863938201) (lf 53331750412305) (lf 2072701) (lf 123705863938201)) (node (lf 12685025453) (lf 14832787659) (lf 3277139) (lf 12685025453)))) (node (node (node (lf 13355786375) (lf 11216124826914660876304) (lf 14832803997) (lf 102264245534736)) (node (lf 14161191059) (lf 67624059232283) (lf 136904835670185) (lf 14362632278)) (node (lf 103914386186389) (lf 7047094345) (lf 133605831098546) (lf 16912449614)) (node (lf 98967590600866) (lf 16309215443) (lf 1007735) (lf 98967590600866))) (node (node (lf 2885804043) (lf 133602810945683) (lf 6376054815) (lf 10201096216)) (node (lf 30238650327059) (lf 4094124085) (lf 129207784521898) (lf 15033811040)) (node (lf 423355959239426062) (lf 128656552321162) (lf 1117027414004367540) (lf 16107044965)) (node (lf 3825606697) (lf 65426780905495) (lf 1056865) (lf 3825606697))) (node (node (lf 918828892453707914) (lf 16443154581) (lf 133606435250403) (lf 117658213859356)) (node (lf 10268893321) (lf 1532079) (lf 7584211047) (lf 131953610063926)) (node (lf 2214830105) (lf 61028331806791) (lf 576527280676700216) (lf 136355683172466)) (node (lf 129204361715851) (lf 16711868569) (lf 3309867) (lf 129204361715851))) (node (node (lf 79724190736521) (lf 3825655861) (lf 127558852821158) (lf 123155906297886)) (node (lf 10671595675) (lf 11953940565911115726914) (lf 132506722107568) (lf 14362001475)) (node (lf 1008894837821505688) (lf 132505178579089) (lf 4722929499901061333052) (lf 1008894837821505688)) (node (lf 15906349229) (lf 120960373571738) (lf 3309923) (lf 15906349229))))) (node (node (node (node (lf 1204359) (lf 11879702695) (lf 1810525) (lf 3309935)) (node (lf 6493974569610265067656) (lf 8120639541) (lf 66527500755017) (lf 136350046027806)) (node (lf 10671579283) (lf 1630279) (lf 4501537042520553046098) (lf 16241279043)) (node (lf 1368227) (lf 1080987069898653896) (lf 139104664395965) (lf 1368227))) (node (node (lf 13355901063) (lf 132503030833297) (lf 123709890928797) (lf 126453501706256)) (node (lf 14161240211) (lf 549471593488007194) (lf 61030076801067) (lf 16107462768)) (node (lf 8117414157133615939732) (lf 13490512009) (lf 68727597867093) (lf 131955757547606)) (node (lf 127005338443943) (lf 1744981) (lf 909407) (lf 127005338443943))) (node (node (lf 13624254603) (lf 8929061901273753084066) (lf 4722803383716721328160) (lf 128653061865496)) (node (lf 118207768879251) (lf 8389107765) (lf 132507057873069) (lf 16241770610)) (node (lf 1318945) (lf 14027432139) (lf 8121147447) (lf 131956831289446)) (node (lf 15637749927) (lf 14430134471) (lf 3293443) (lf 15637749927))) (node (node (lf 43432789794823) (lf 531455546046693414) (lf 860261) (lf 133051376877596)) (node (lf 12416458905) (lf 102266796621982) (lf 13503521126143666995278) (lf 12482887738)) (node (lf 6509830169) (lf 4058707078566841499662) (lf 8389615731) (lf 6509830169)) (node (lf 3288703019) (lf 15101141145) (lf 3195205) (lf 3288703019)))) (node (node (node (lf 1335443) (lf 792729753094504590) (lf 53332555702301) (lf 3219847)) (node (lf 7674638256168252850312) (lf 136901614297257) (lf 132506789404873) (lf 12214255651)) (node (lf 12550627467) (lf 127008023060679) (lf 134706483716307) (lf 15033172046)) (node (lf 368681) (lf 63227757764691) (lf 139104597278908) (lf 368681))) (node (node (lf 92918464454791) (lf 1466419) (lf 139103053717661) (lf 136349106503696)) (node (lf 99516339658901) (lf 103916399648923) (lf 130307900334251) (lf 16912449571)) (node (lf 1302559) (lf 1646729) (lf 139104664576213) (lf 126458870415456)) (node (lf 127005338427527) (lf 16443416787) (lf 8658067553) (lf 127005338427527))) (node (node (lf 13624369291) (lf 12685058227) (lf 123709890896033) (lf 138548666662936)) (node (lf 118207768879239) (lf 139100906021037) (lf 139104396091597) (lf 12214362166)) (node (lf 53328528793629) (lf 14832771277) (lf 7986798679) (lf 131957099724906)) (node (lf 15637749897) (lf 16711868629) (lf 3227941) (lf 15637749897))) (node (node (lf 96216999387271) (lf 12416639155) (lf 4353927054535982596166) (lf 10940039198)) (node (lf 17044376608787) (lf 70372771168288) (lf 62129856716849) (lf 126456320278586)) (node (lf 123705863954585) (lf 53331750412365) (lf 8255332411) (lf 123705863954585)) (node (lf 12684992683) (lf 1008923978503880856) (lf 3244363) (lf 12684992683)))) (node (node (node (lf 1543626759) (lf 3288670225) (lf 16980386013) (lf 86871082516496)) (node (lf 5570224147) (lf 833265998702641304) (lf 136905372803273) (lf 639011)) (node (lf 88521223397517) (lf 117661167575174) (lf 134156727894226) (lf 16107044942)) (node (lf 1417385) (lf 14430150867) (lf 1056887) (lf 1417385))) (node (node (lf 110512261177481) (lf 92487031319405306755432466) (lf 6510338127) (lf 11678187544)) (node (lf 30238650343447) (lf 102816351084699) (lf 129758144512170) (lf 1425475)) (node (lf 52228882915351) (lf 15772262603) (lf 139104933028021) (lf 136354475212896)) (node (lf 3288670247) (lf 1761367) (lf 1056889) (lf 3288670247))) (node (node (lf 112710479126669) (lf 16443187381) (lf 63229100089443) (lf 102265050841116)) (node (lf 118209782145159) (lf 851282596235411612) (lf 1135037413930401964) (lf 12214640694)) (node (lf 2214846481) (lf 15906480269) (lf 2039929) (lf 133057014022256)) (node (lf 10994736873683535806474) (lf 15101255833) (lf 3260711) (lf 10994736873683535806474))) (node (node (lf 1187857) (lf 12282290327) (lf 128108608643239) (lf 10603749406)) (node (lf 32437673615371) (lf 614467) (lf 132506990739632) (lf 136351925076026)) (node (lf 123705863938193) (lf 62127843434513) (lf 68727732084797) (lf 123705863938193)) (node (lf 11879686285) (lf 14832787611) (lf 3342675) (lf 11879686285)))) (node (node (node (lf 10134610055) (lf 132503030849709) (lf 16980353229) (lf 9664225296)) (node (lf 10403111059) (lf 270248416591036442) (lf 1080992019110232232) (lf 15033172003)) (node (lf 103914386186381) (lf 468418346611163144) (lf 2007157) (lf 123159664394326)) (node (lf 1368103) (lf 14430134419) (lf 1007727) (lf 1368103))) (node (node (lf 5033287691) (lf 133603213631667) (lf 6375989279) (lf 10201186328)) (node (lf 47830836371475) (lf 4094124077) (lf 1941613) (lf 1425509)) (node (lf 423355409148067854) (lf 1679437) (lf 1135043461982617780) (lf 16241279077)) (node (lf 7046897705) (lf 531476438915366982) (lf 3162371) (lf 7046897705))) (node (node (lf 1171471) (lf 1499191) (lf 128658297348258) (lf 123155772080156)) (node (lf 12416393367) (lf 1532063) (lf 7584211023) (lf 133053121708086)) (node (lf 53328528777241) (lf 44535523106831) (lf 576527280676601912) (lf 138554706460786)) (node (lf 129205167022219) (lf 16711950549) (lf 3211569) (lf 129205167022219))) (node (node (lf 114908697059469) (lf 3825655849) (lf 127558852591782) (lf 126454441230366)) (node (lf 10537361555) (lf 1679561) (lf 1085497268139327664) (lf 15033172035)) (node (lf 319523) (lf 132506252353737) (lf 4722929499901061201980) (lf 319523)) (node (lf 15906218125) (lf 14765670554) (lf 3342691) (lf 15906218125))))) (node (node (node (node (lf 1335431) (lf 11879702671) (lf 68725987057749) (lf 3252619)) (node (lf 7674566190327676371080) (lf 8120639529) (lf 108807456308923179341512744) (lf 138549069316126)) (node (lf 10671579275) (lf 47834058006599) (lf 4501537042520553046066) (lf 16643981379)) (node (lf 1400995) (lf 1008921229187940496) (lf 139104127525053) (lf 1400995))) (node (node (lf 13356032135) (lf 132503030800529) (lf 139103322218701) (lf 128652524994576)) (node (lf 14161436819) (lf 12685107379) (lf 4501501009324950700106) (lf 16241279011)) (node (lf 8117414157133615939724) (lf 1712329) (lf 139104933028083) (lf 133055269191766)) (node (lf 127005875314855) (lf 6241820755) (lf 576527830432464990) (lf 127005875314855))) (node (node (lf 10403045515) (lf 8929061900174174208146) (lf 576514084926259232) (lf 131951596797976)) (node (lf 87421443301511) (lf 4094009373) (lf 139104127639757) (lf 16644423800)) (node (lf 18144022470681) (lf 14832738507) (lf 7986896999) (lf 133056342933606)) (node (lf 12416589993) (lf 14430134423) (lf 3326211) (lf 12416589993))) (node (node (lf 87420906365067) (lf 531455546046693398) (lf 1892455) (lf 136349911810076)) (node (lf 12416393353) (lf 4094107697) (lf 1974385) (lf 117660227125306)) (node (lf 6509830161) (lf 4058707078566841466894) (lf 8389615723) (lf 6509830161)) (node (lf 4094042157) (lf 16711950489) (lf 3260741) (lf 4094042157)))) (node (node (node (lf 89070240874630) (lf 1450033) (lf 68725987057693) (lf 3244411)) (node (lf 7674638256168252833928) (lf 136901614297241) (lf 132506789404841) (lf 12215148598)) (node (lf 6862900449933387776138) (lf 127007083520135) (lf 134706483716275) (lf 827470)) (node (lf 10773348927599370633250) (lf 63227757748243) (lf 139104060407996) (lf 10773348927599370633250))) (node (node (lf 110511187370119) (lf 32439284441139) (lf 139103053652125) (lf 138548129792016)) (node (lf 117108525703317) (lf 12550824107) (lf 130307900137643) (lf 16912769148)) (node (lf 18144022454295) (lf 1663051) (lf 139104664576181) (lf 128657893703776)) (node (lf 127005875298439) (lf 1810645) (lf 1056893) (lf 127005875298439))) (node (node (lf 13624500363) (lf 12148170901) (lf 15101206689) (lf 86871887822876)) (node (lf 118208171532435) (lf 139100906021021) (lf 139104396091565) (lf 12214452278)) (node (lf 18144022437905) (lf 15906513101) (lf 7986798647) (lf 133056611369066)) (node (lf 1400875) (lf 14430150809) (lf 3260709) (lf 1400875))) (node (node (lf 783713206245908618) (lf 12282388647) (lf 4353927054535982366758) (lf 11678236702)) (node (lf 17044376608779) (lf 70372771102752) (lf 132507057856689) (lf 128655343566906)) (node (lf 123705863954577) (lf 53331750412361) (lf 8255266875) (lf 123705863954577)) (node (lf 11611234445) (lf 1117010369560772760) (lf 3342667) (lf 11611234445)))) (node (node (node (lf 2617368583) (lf 7583703081) (lf 15101304989) (lf 11678122000)) (node (lf 5570453523) (lf 1116994424628740264) (lf 136905372803241) (lf 1335374)) (node (lf 103914654638235) (lf 126457260597382) (lf 134156727894194) (lf 16241279054)) (node (lf 1482921) (lf 133605092925651) (lf 1056879) (lf 1482921))) (node (node (lf 900812294652502150) (lf 133602945179827) (lf 6510338079) (lf 100065759117336)) (node (lf 47830836387863) (lf 846779546229620890) (lf 129758144315562) (lf 1425486)) (node (lf 423355959239458838) (lf 13758980235) (lf 139104664330421) (lf 138553498501216)) (node (lf 2751782921) (lf 52232641470487) (lf 8657969249) (lf 2751782921))) (node (node (lf 774704907479523466) (lf 12685058197) (lf 106993846205060452603936802) (lf 10469531676)) (node (lf 7896026205551422750854) (lf 1135011022429913260) (lf 1135039063399170220) (lf 126456051843126)) (node (lf 53328528793617) (lf 8707854109071898132620) (lf 576527280676700264) (lf 136355548954736)) (node (lf 129204361732267) (lf 16711868617) (lf 3309863) (lf 129204361732267))) (node (node (lf 44532435656719) (lf 828762948696850582) (lf 127008828350631) (lf 10603839518)) (node (lf 87421711769747) (lf 680003) (lf 1085497268139327664) (lf 138550948364346)) (node (lf 123705863905425) (lf 132506252353741) (lf 68727329366109) (lf 123705863905425)) (node (lf 15906250925) (lf 14161633435) (lf 3318163) (lf 15906250925)))) (node (node (node (lf 11208351879) (lf 97318524493969) (lf 14832738461) (lf 9664315408)) (node (lf 12013723795) (lf 549472143847866410) (lf 1117020816129196200) (lf 15033720928)) (node (lf 103914654638221) (lf 14027399367) (lf 68727597867123) (lf 14362124374)) (node (lf 10846928731713944436742) (lf 133605092909203) (lf 1007711) (lf 10846928731713944436742))) (node (node (lf 2885902347) (lf 133602945163411) (lf 1843297) (lf 117657945423896)) (node (lf 30238650327047) (lf 4094124061) (lf 68727060930667) (lf 15436464230)) (node (lf 10805829787) (lf 5436448843) (lf 8121147507) (lf 16643981413)) (node (lf 11879653543) (lf 531476438915366934) (lf 3187075) (lf 11879653543))) (node (node (lf 17043571204103) (lf 31339772796951) (lf 133056343859362) (lf 126454307012636)) (node (lf 10268876937) (lf 1499311) (lf 7449960551) (lf 136351656640566)) (node (lf 2214830097) (lf 61028331806735) (lf 16712114409) (lf 138555109113976)) (node (lf 6862972516324592599178) (lf 15101239449) (lf 3326259) (lf 6862972516324592599178))) (node (node (lf 97317584773261) (lf 3825655833) (lf 127008761233574) (lf 128653464518686)) (node (lf 102814874558603) (lf 1745097) (lf 1990771) (lf 15435874371)) (node (lf 352291) (lf 123709085524113) (lf 4722929499900524331068) (lf 352291)) (node (lf 8707709976289488486540) (lf 14765605018) (lf 3211625) (lf 8707709976289488486540))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd8a3b0c2190c2d 0x10d41b1476389ba 0x1c423b2c37109ba 0xc0a3b3c4db09ba) (w 0x15042364769864e 0x1afc26d86c28ed7 0x1dbe10c82f08edb 0xfc23b8c2810ab1)) (q (w 0x116c23c4773864e 0x1dde1ec83028eeb 0x111a3bcc28905e1 0x169a3bdc159086e) (w 0xa04132477d89b6 0x1e060e284a08eff 0x111a3c1c3450ed1 0xc141de478582ce))) (q (q (w 0x1e261b584468f0f 0x1c823c5c2bf0cc5 0x1d123c6c5410a86 0x1ca23c7c4d909be) (w 0x1e463c687490a9a 0x1e4e36385430d71 0x1e562a185510dbd 0x1e5439485450da1)) (q (w 0x15042a286d68f2f 0x1b7c2a787488f33 0x55431147998f32 0x904007479b82b2) (w 0xb0417542418312 0x1e76241855c85d7 0x162a3cfc24b0485 0xbb23d0c1ed03e2)))) (q (q (q (w 0x16b40ac87a38582 0x1e9e26084f28f4b 0x11443d4c3a90f05 0x11ea3d5c3ff07fa) (w 0x149c28c47ad8356 0x1ec62dd867a8f5f 0x3a3d9c5bb0cb9 0x1ba23dac0fd0202)) (q (w 0x16bc39b47b78b76 0x1eee0b987b98b76 0x1ed608186930f69 0x3a34fc69f001d) (w 0x108c18146938d26 0xf3c3bb47bd884e 0x1efe20a87aa8eef 0x1f0633b843b0e15))) (q (q (w 0x1f0421e84390cf1 0x11443c183f88f83 0xd3c2c447c3882a 0x19e23e2c3030a76) (w 0x3a3e3c6710aa2 0xa04394468f8d1e 0x107418147c98da2 0x1b4c14087348f97)) (q (w 0x1c742a187348f9b 0x1f462b2857c8f9f 0xbea34dc69b0335 0x1abc0cd47d38bc6) (w 0x19e42a186848d5f 0xf541f387968fab 0x19c42a286848faf 0x1a0426e86768fb3))))) (q (q (q (q (w 0x1b4c2a287348fb7 0x1f7e29385168fbb 0x1c823f0c45b0969 0x13e23f1c7250916) (w 0x16d439a47e5899a 0x123c23e47e78b76 0x122c36147e9834a 0x10f433747eb8d7e)) (q (w 0x136433f47ed8d6e 0x138c33b47ef8d02 0x138433f47f18cfa 0xafc33447f38cee) (w 0x15942d347f58582 0x199415f86f28fef 0x194416486c88ff3 0x1a1421e87188ff7))) (q (q (w 0x1ffe345800e8ffb 0x200638584e30e41 0x48a34bc697001d 0x13442794803883e) (w 0x6fc0e284fa900b 0x13d4194849e900f 0x136c3a6480989f2 0x151c393480b89be)) (q (w 0x3c432f480d8a9a 0x13ea407c6ed0cfa 0x1b02408c3270656 0x1182409c6c309b2) (w 0x12da40ac04d096e 0x156a40bc1ed03f6 0xb2417648198a3e 0x207611982a09037)))) (q (q (q (w 0x1352254c4bf0951 0x13ec27a881f869e 0x6540cc82969043 0x20961ca83029047) (w 0x3a413c2330a0d 0x1e72067c0d3019e 0x182c2de479d8b32 0x63c00085c91053)) (q (w 0x20b628f86849057 0x167c28483b704cd 0x20b64168686876f 0x2417c2c905dd) (w 0x156a2dec5bf0b7a 0x14742bd45bf8506 0x20ce119829e9063 0xbba41ac7c905d9))) (q (q (w 0x16643d14837841e 0x20ee10782f09073 0x20f613f82810c95 0x1ac20d9c1850365) (w 0x4241fe483f8502 0x117e0c5845e9083 0x210e025804d0975 0xe1a422c4bd0af5)) (q (w 0x211e27a84f90652 0xbc21dbc51f076d 0x130425a48498502 0x10d421b86769097) (w 0x1c3421e867a909b 0xafc176484d909a 0x992428c599109f 0x13042c448538466)))))) (q (q (q (q (q (w 0x215e119850a90ab 0xfe43e5c4190f95 0x216e05a826690b3 0x8cc133485d8506) (w 0x218628e858c90bf 0x1622431c10b07f9 0x134a432c58f04b2 0xae4177486789e2)) (q (w 0x21ae1d9858e90d3 0x178c2f8c60b0be1 0x1dbe2cc876e90db 0x1e72437c7610d85) (w 0xc84181479d8b46 0x21ce1d4830290e3 0xffa43ac39b0805 0x104c18148778826))) (q (q (w 0x21ee20983f890f3 0xf2243ec4830ab1 0xc0a43fc023004e 0xd341938881875e) (w 0x22161e883029107 0x127a443c321062d 0x127e27984f90392 0xcea444c3b10605)) (q (w 0xf2c442488b809a 0x22360f982d4910b 0xff2447c16b08a1 0x224e1818891875e) (w 0xff244ac3e30605 0x12f42bc4897868e 0x226620988848af3 0x21e244dc24d05a9)))) (q (q (q (w 0xea41fc48798822 0x227e1258294913b 0x1464450c51d0ab5 0x441485e29147) (w 0x8c4415482985f6 0x644007422f845e 0x8c61be83028323 0x1622452c32708a1)) (q (w 0x10e430f48a78762 0x10e435c48a98c42 0x10e438a48ab8d6e 0x166417848ad8e4a) (w 0xd601a8302915f 0x22c635b84350d75 0xffa459c3210629 0x145245ac41d066a))) (q (q (w 0xe641fe88b78766 0x22ee15f82ee9173 0x110a45ec59305d9 0x163245fc59f0b26) (w 0xc841e448c1882a 0x225e44b84029187 0x4da462c5450b7d 0xa82463c43b016e)) (q (w 0x14fc2d348c98582 0xca418f847c9197 0x233e22d8514919b 0x1622468c0f1118d) (w 0x222c1fc48d383f6 0x16bc40d488b87fa 0x23562da82ec9037 0x129a46bc35309a9))))) (q (q (q (q (w 0x23662b384d9097e 0xde00d8325006d 0xc0a192c48b09f5 0x225246dc3e507be) (w 0xddc118489587ba 0x13cc0fb88d68463 0x18409c48d789f6 0x237e078813691bb)) (q (w 0xf02470c4c70965 0x18409d48e38172 0x239e06083c091cb 0x11ea474c0c1026d) (w 0xdbc22348eb891e 0x23be240846c91db 0x110a478c373088d 0x53432848f3880a))) (q (q (w 0x23de0a9863491eb 0x1afc47cc4e30b4d 0x23f607588c691f7 0x169a2f5c5eb05f5) (w 0x23d409b48ff8ad2 0x23aa47ac0eb0206 0x6a60cd84d70352 0xbb23b5c4830ed5)) (q (w 0x1acc16088eb82ca 0x240e1b584449203 0x902482c2c10d65 0xb74337490783ba) (w 0x242e1d885149213 0xdac220490d8956 0x19bc16e8904921f 0x244e47f86b29223)))) (q (q (q (w 0xebc1fc49158562 0x116c485490d921a 0x245e44a86ba9217 0xf0248cc5ab0b4d) (w 0x247631a891b816e 0x247e1a9834907f1 0x1102486c90d0606 0xb0414f492186e2)) (q (w 0x249618483bc9247 0x10cc1de49278d6e 0x1afc2a686b70612 0xe2c35d839b0d72) (w 0x22ac4924929921a 0x1ae42a6838b0d6e 0x1afc486892907a6 0x24ae0bb86349253))) (q (q (w 0xbec2fc860b0bc5 0xc242a083bc8bc7 0xe6c35c86b71156 0x24a4363890d0716) (w 0x9b428b45f98d7e 0x8f448086349253 0x11ea480c279051e 0x145a496c493034e)) (q (w 0x77a497c52b046e 0x12ec1ff804b0566 0xc0c1a483530996 0x116c486868b0732) (w 0x9c18a45f98bf2 0x24c623c890d88f6 0x1e0623c878108fd 0x1622499c165088d))))))) (q (q (q (q (q (q (w 0x23dc33749358a4e 0x3c06780c511ef 0x57422140cf8d16 0x24d4202842f0ca2) (w 0x1adc4588920926f 0x10fc19a83f9080a 0x1aea49cc6c30606 0x110249cc93907a6)) (q (w 0x2d409b493b880a 0x24fe0a68442927b 0x1b2435d87bd1269 0x11024a0c5ab0b6e) (w 0x23d24a1c3710866 0x1acc084866f0182 0x10cc44b85a70ad2 0x1ae42a6876d0606))) (q (q (w 0x21ea47ac6b10d7e 0x251635d887b866a 0x250449c830311ea 0x24d247ac5f90d86) (w 0x23d436489478f96 0xb6448948f58bf2 0x1ae42a6876d0866 0x17e436189411272)) (q (w 0x146247ac8f50d7e 0x25124a4c52b046e 0x1ada47ac30311ea 0x101421386bb1286) (w 0xc0c47a86c9126a 0x1b0c4a089390d72 0xa3c1f648f58bf2 0x17a417d49398ac6)))) (q (q (q (w 0xdc42d884408bd3 0x251619a83f89287 0x1adc4588943080a 0x1b1c36183030d76) (w 0xa2431a48f591ea 0x146c128853c9287 0x21ec47a494b8a2a 0x56c17648f58606)) (q (w 0x16c42ab494d8512 0x110a4a7c4830a82 0x12224a8c63502ca 0x122623684710372) (w 0xd340ef81eb09f1 0x225c1fc82b30096 0x23be47784f292a7 0xcd425b868b12a5))) (q (q (w 0x21b643682fa8d17 0x17e4181868b11e9 0x23d606082668d17 0xebc48ac91507f9) (w 0x106449a49538a9a 0x254c2d6891692ab 0x1ae435b84e31156 0x1b2418086bf079a)) (q (w 0x14a428c85f912aa 0xec434549178d16 0x1adc271891492a7 0x17e41d785890d92) (w 0x245c36385410d16 0x24564a985190d7e 0x22aa4a9c4190b11 0x1a2c48a88b10796))))) (q (q (q (q (w 0x24560ac84429163 0x16224aac1cf053d 0x1aec29689578846 0x22c42d485b30d92) (w 0x17e434589170d8e 0x22c6271846c8d17 0x162248bc3af08a1 0x242c34549598f7a)) (q (w 0x256e19a83029217 0x1a2c22d84b31216 0x122c279468b8bf2 0x25762a689249217) (w 0x1b1a4afc28911a9 0x11724a0c9410b62 0x624123445d8316 0x6c60c281b0848f))) (q (q (w 0x77a230c18b08c1 0x61c0f041df830e 0x9260c4824883c3 0x90a122c1890489) (w 0x6243cf42438312 0x7560bf81d48f3f 0x1dea232c465090d 0xbd419944878b76)) (q (w 0x8d60c082348667 0xe4a0cfc17d033d 0xbdc1c8439385ee 0x5f60be81a08723) (w 0x115a0d0c18308b1 0x16cc46244578306 0xede2a183b688b3 0xf023bdc18b1029)))) (q (q (q (w 0x16ec22148158866 0x25862b488c8918b 0x23724b1c435088d 0x10dc09b48dd887a) (w 0x259e2db844092cb 0x169a473c55111cd 0x1c0d449698aa2 0x17162e280008353)) (q (w 0x22e3c5c70001 0x170c00045c18b82 0x170e2e4818e8003 0x63a2e4c5cb031d) (w 0x173c0c745cb8b9a 0x63e2e8818e8b9b 0xbea2e7c5e505f5 0x181427242fb8bce))) (q (q (w 0x154e304855289cb 0x174a2b8c60f0ae1 0x18342e445d18c16 0x173e30685ce8b93) (w 0x172a2e0c6070b81 0x180c2ea45cb8c0e 0x630180008ba7 0xbea2e6c6030b99)) (q (w 0x17dc2e242fb8c06 0x17562fb85e88b8b 0x171a2efc5e10bbd 0x61400745c78bc2) (w 0x62e0c5800e830b 0x3a0c3c187001d 0x64c00741898312 0x1786336800e8327)))))) (q (q (q (q (q (w 0x3a2f2c6a9001d 0x1aac00745e78d4a 0x3e350800e8bd3 0x66a003c0070335) (w 0x340cd400b8016 0x66e17c81a0801b 0x66a0d0c2f908ad 0x118c0d0419b88c6)) (q (w 0x115e1a788668343 0x1dfa175c5af05d5 0x10ec47445f78a8a 0x1816025877a8c07) (w 0x2372303c14711a1 0x10ec473460982ae 0x18362a888e28c17 0x1a2a307c43912b9))) (q (q (w 0xe2c1de466d90e6 0x1afc27186b68d43 0x1aa62d786c88d4b 0x1afc2a682b31225) (w 0xcd425b841307fe 0x14344ac86c90b5e 0x1ae435284b31156 0x1a2c2fc839b066a)) (q (w 0xcd443942b38cda 0x1a9622d84b30d16 0x1452159c2b30bf2 0xc0c1d882b308ba) (w 0x622355c3030752 0x25623bdc00b000e 0x133424f477f899a 0x234616082ee90cf)))) (q (q (q (w 0x1ac2473c2e10cdd 0x2e4337891385c2 0x257c31a495d816e 0xab408b810f02da) (w 0x1b1c4a5858f0572 0x257e0a2851b0146 0x19bc08488c90d65 0x1ae431a8567118e)) (q (w 0x149c1e983e70d92 0xd14228814512be 0x3ac11683370692 0x225c28a851b07f2) (w 0x104c18086c108ba 0x257e06083be9193 0x1534493496b8cde 0xe2c1cd86b91156))) (q (q (w 0x1aac15986bf1192 0xddc4a086c28d57 0x18435b48c9869e 0x237c32881750c2e) (w 0x249e0a280b70276 0x22da4a0c5670b4d 0xeb428d48b78756 0x204c2d3496d8a2e)) (q (w 0x25c627085a692df 0x222a4b9c7930b4d 0x25d61598303075e 0x13cc27d81f709a9) (w 0x25de14482ec89ab 0x25e636088d90d85 0x25ee2c681fb09a5 0xea44ba495792ae))))) (q (q (q (q (w 0x114c46c49758606 0x1d843fd82ee92fb 0x26063b0877892ff 0x5d422849838c6a) (w 0x261e2148379130b 0x5140b78761105d 0x241616c8904905f 0x13e23c3c38b0f0d)) (q (w 0x1c3ff483b9076 0x156a4c4c00b001a 0x544463498b8512 0x263e24588d6931b) (w 0x2646245883709f5 0x1844c9c0c10275 0x19bc32886b10292 0x2656084810305b2))) (q (q (w 0x2654359856f0b4d 0x1e4c30b82b30d82 0x204c35b839b0d72 0xd141bb83f907fe) (w 0x25d420982b306f2 0x250427086b6932b 0x8a24cbc6c10d92 0x13e42c7848f03e6)) (q (w 0x20fa4ccc4cd09e6 0x1acc4cdc2f105b2 0x2664437896f0ade 0x1e4c1f78177132e) (w 0xc0435582b30d82 0x104c22881450d8e 0x25e24cbc975132a 0x1b244a584531076)))) (q (q (q (w 0xae446a4979828a 0xcbc1a489790b1e 0xe6c31a83f90512 0x11440a2899707aa) (w 0x25d420983010566 0x1aca4bcc9950d8e 0xbb432882c10206 0x3ec33749959036)) (q (w 0x56c0a88651132f 0x265614489951333 0xbbc46389970ff5 0x18d24cbc0eb02c6) (w 0xffc437899707ce 0xde41a283770c2e 0x159c4b749978826 0xff24b7c6c10d92))) (q (q (w 0xefc4cec0eb0716 0x19424cfc0b7118e 0xffa417c16b105e 0x23f444b49a191fa) (w 0x268e16c86b291fb 0x1ac4417866f124e 0x1b24361896f0aa2 0x19ba417c41308a2)) (q (w 0xd241ff813f1342 0x18d4417848b09e6 0x265c228814507ce 0xd141fc482f8826) (w 0x25be0a288c6924f 0x18d44b7813f0cdd 0xffc22880eb07ce 0x20bc49a8349069e)))))))) (q (q (q (q (q (q (q (w 0x104c4bc83d30d72 0xace4ba86ab0566 0x34c417c3110791 0xcdc3f681050ffe) (w 0x22ac1cd889707f2 0x1aac4ba82b30826 0x1aa24b7c5b90567 0x1b0c24584f3099a)) (q (w 0x1aac2da86c712de 0xace15989751192 0x169a354c0b3026d 0x2dc1df46ab89ba) (w 0x25be1d6858c9193 0x135a4bac1731305 0x260e25d897983e2 0x265e144853f1031))) (q (q (w 0x169a492c9250d7d 0x266417649a18ada 0x265436488c10572 0x231a4cac3fd0512) (w 0x265431a4999829e 0xc0c1d483df0762 0x15ea4cac6c71102 0x14fc4b844bf897e)) (q (w 0x41c08287fe934b 0x26a616088d4934f 0x1aac36149ab8512 0x26be05b813a935b) (w 0x26c635c85490b4d 0x1afc4d9c5470b4d 0x14cc4bd8588936b 0x26de07583fc92f7)))) (q (q (q (w 0x26e6360856b12e1 0xc0a4ddc5330b11 0x1b024dec99507ba 0x5144ba49bf92e2) (w 0x270612c858e92eb 0x25d24e1c2590a75 0x270c2c7497582ea 0x121c33749c38b12)) (q (w 0x23124e3c2e1138b 0x6f423249c982c2 0x10b42178302837b 0x11961d788a6885f) (w 0x89c4e5c2251311 0x273e23289c2939b 0x11e24d2c9a50d81 0x274e18689d1891a))) (q (q (w 0xc7c27949d588b6 0xca427a49d78646 0xcac279432989f2 0x276e22d894a93b3) (w 0xc2c1e0801506d1 0x277622d84b28617 0x277e29683970a29 0x278611b852f0a2d)) (q (w 0x6dc0098261033d 0xc741b3846f0aba 0x174c17d836f090a 0x4e27186b50d7a) (w 0x4c2f988cb0725 0xd0c1a083628027 0x13d44e68386836f 0x270c17f830109e6))))) (q (q (q (q (w 0x147412c85570902 0xc76363858f0b12 0xd8c01e80150b8d 0x6dc009401586ce) (w 0xef41e083a7012a 0x1ae436384e30612 0x2541c940138f26 0x17d20dbc3bd0782)) (q (w 0xf0404a8393002a 0x12343ba4095877a 0x275c3ba43938bf2 0xcd44c48303091e) (w 0x27740f682590a5a 0x13042c785890fc2 0x1216350894a88df 0x17e41c982ff060a))) (q (q (w 0x11bc22d87930d72 0x6da2e9c4e10d82 0x17d61ad836f10da 0xe84436c30f0ffd) (w 0xbfc246894b0eea 0x277402783350cda 0x116c23785d30fc2 0x174e27086c1080a)) (q (w 0xc724e6c0fb07f9 0x10fc18ec6c90982 0x156a4f1c793080a 0x17fc0dec557037a) (w 0x1ad435e85cf8b9e 0x17fe28f840b09ce 0xff407d81590cdd 0x1ae41de838b088e)))) (q (q (q (w 0x17fc1b783070f26 0x1b143c986b9080a 0x278c20786510d8e 0x25cc27086c10ba6) (w 0x1ffa2e9c0130d7e 0x11bc4e140a18142 0xe9420386c90982 0x25cc27086c10ba6)) (q (w 0x26b420280130d7e 0x25c1c840138f26 0x173a04bc5070a0a 0x275434545058a3e) (w 0xcd425945d38736 0x11f24eac4c30bff 0x3f43ff831110fe 0x278e1fc83fd0672))) (q (q (w 0x7ac30b837b09ed 0x40c33781df0c12 0xffc02580eb01f6 0xc0c2618335096e) (w 0x155c24089e3072a 0x147c32885050632 0x1ad435e840f0816 0x1b042e986c5080a)) (q (w 0x1afc26e86c309c2 0xec44e144f789c6 0x13da4f1c4c110aa 0x174c4f186c9080e) (w 0x138435f86c30d82 0x101436384e309ba 0x4043ff44f78026 0x27961fc83ff073a)))))) (q (q (q (q (q (w 0x279e18880cd0791 0x23da27bc4f70b4d 0x33e06780d3019a 0x21a417c0d5105d) (w 0x9dc1a580e501ce 0x185c3c1888b07e2 0xec422d832108ee 0x146428d83c90c12)) (q (w 0x28c068866f00e6 0x13441787ff134e 0xe6c1fc83fd01d6 0x14fc35f86b10d8a) (w 0x1b1c27b85410a8a 0x4e0098405087e 0x138436189e30d81 0xe341de407389ba))) (q (q (w 0xd6c1b7836d0a0a 0xc74072c44109c6 0x1ad435e84e10d82 0x13fc361843f0d8e) (w 0x1aac35c86c71196 0x1e9a073c0130f26 0x1b243e5848d121e 0x138407286bf0d82)) (q (w 0x1b1c35a86bd09c6 0x1e4c35586c30d72 0x1b1c46580e70026 0xdbc27185ce81cb) (w 0x1a844ed40e786da 0x39e1ad80e7074a 0xdb407385250be9 0x1ae436386b50d7a)))) (q (q (q (w 0x1384360846f0d92 0x1b143c986ab0d86 0x39e27186bf01ca 0x1dd41c9848d0d49) (w 0x4c0738440863b 0x1a2c26089d681cf 0x39c45b878713b6 0x1afc360845b063a)) (q (w 0x1b0c35c84e309c2 0x39436287930d56 0x20fa072c7930b4e 0x110c2ad815911ce) (w 0x1b042e986c50a3e 0x1b0c27186bf09c2 0x123419387a681cf 0x39c36480730f96))) (q (q (w 0x138435f86c10ba6 0x169c36186c709c6 0x1ce07280130d56 0xb6435982c10af9) (w 0x39e0ac82ec81cb 0xd6e4ed82ff0d15 0x1234461827508f9 0x24543374275861a)) (q (w 0x1cc2a286b105c2 0x1942009c0130d8e 0x1e2441d407382c2 0xb7441f866f02b2) (w 0x159436484c105b2 0x15ac360856d0d66 0x13de243890888ef 0x1b1c23b86c306e2))))) (q (q (q (q (w 0x4c362856d0d66 0x17e40ee886c88ef 0x77622d89dd0976 0xcd419c886d0cd9) (w 0x15a41d086b303ba 0xc7423786c906b6 0x7c417e84d683bb 0x116c4ee84bb0bf2)) (q (w 0x1416187847e88df 0xce412187ff04de 0xfe428a80a304a2 0x116c345851b07fa) (w 0x3ec03581428a4b 0x18d43288617018e 0x5140b2816102ce 0x257c22385d38cde))) (q (q (w 0x14941c589c70d62 0xffc02584ba8beb 0x17d43ff86a58672 0x149622d85250742) (w 0x8fc3ff81af0a09 0x166c292450588b6 0x1b0c1b884f706e2 0x11dc35c801303ba)) (q (w 0x27741c9846e83bb 0x1ae41ad83f30f0e 0x11fc191847a86b7 0x140ca81b08727) (w 0x1414157824303be 0x16044ee87e10672 0xe4c28d851504a2 0x259a282c45b0f96)))) (q (q (q (w 0x17d6361852586e2 0xd6c2828787063a 0x4c2cd81dd080a 0x163a0eec4770d72) (w 0xdc4223435b8552 0xd6a3c3c6c30a0b 0xff41fc888b0692 0x15bc35985670d92)) (q (w 0x20be00981dd0d82 0xb6435882dd12d5 0x15bc35986b90b36 0x4c0ee838b0d82) (w 0x24fc337482f905e 0x10142b786b305ba 0x1b2441784210ca2 0x4c0ee86c10ace))) (q (q (w 0x14bc24c89ca83bb 0x130442a87a70652 0x185c1b583710d86 0x19bc0ac860912c6) (w 0x1d94361482f85c2 0x20be417868a90db 0x7cc16a80fb05c9 0x21542c783290a5e)) (q (w 0xcbc345886d0982 0x3ac41783f907fa 0x15bc36486c107fa 0x1afc18486b30ad2) (w 0xb6447486b0905f 0x424328866f029a 0x20bc1fe80eb0206 0x4c35c847703ba))))))) (q (q (q (q (q (q (w 0x7c402781e0905f 0x19bc0a688c490db 0x15a44d148b785c2 0x22dc32848e78d92) (w 0x22de20288e70842 0x56441d836b12c5 0x12ac16e883f0cde 0x1a2c17f86c71296)) (q (w 0x101449086c3116e 0xbfc21881030806 0x159c360868b05fa 0x1acc21f882f08ee) (w 0x20fe00986c90ad2 0x22de21089c90ca1 0x20be4178405107e 0x20a241fc36b09e5))) (q (q (w 0x1a84417482980c6 0x166c0ee86bf0612 0x1aca0eec6b90026 0x111a27bc56d09ee) (w 0xdc427b407380e6 0x15ac36089e30d86 0x4c36285650d92 0x34c4b2866e89ef)) (q (w 0x2cc04e80cf0ffe 0x1b0434583210792 0xf22067c0eb0ade 0x3ac34583210d52) (w 0x19bc0818651029a 0x1aa61cd83fd0212 0x146c156c2ad0b1d 0x3341e4831108ba)))) (q (q (q (w 0xc041a486c907e2 0x1b04445856705fa 0x1acc08587ff0d52 0xff41fc804d019e) (w 0x4c21f84f70736 0x22dc36440cf83ba 0x1e9a27bc4050ad2 0x2762354c3270656)) (q (w 0x40c43a84ab064e 0xbf417f894b0862 0x1b242b386c10d16 0x2542417c39b087e) (w 0x20bc3e5840507b2 0x1b0c1b8893a905f 0x13dc3598477105e 0x4e0ee8013019e))) (q (q (w 0x33e1ff80a50745 0xc04209833510f6 0xf944cb863483bb 0x265400986bb0d8e) (w 0x1b1400986bb03ba 0x8c422844778d92 0xf94464863489ef 0x1e4c23b89be905f)) (q (w 0x22de190877488ef 0x1e4c47d82b3091a 0x11de23b80130d76 0x26fa473c3e51239) (w 0x1e4c4d6879308ee 0x1ac418488e288ef 0x18d418e82d90d7e 0x253218ec3e50642))))) (q (q (q (q (w 0x25fa471c6510ff6 0x23a630b865102be 0x25d447488e31255 0x1e4c18e86b891c7) (w 0x15a435985670d82 0x11dc2b286c50566 0xc7600986bb0d92 0x11be23783f313b5)) (q (w 0x120c1f289430ab9 0x1b1c452846f0d7e 0x1e4c36182b305fe 0x159436285670d82) (w 0x4c35d86c908ee 0x238c363446f863a 0xc7436180130d76 0xf2c27b431d88de))) (q (q (w 0x1fc0f5805688df 0x13e42598605022a 0x130c1ff8357096e 0x11bc4428377066a) (w 0x18161e882b288ef 0x238e17e848d09a9 0x1b142b284771349 0x1aec18e86c70d92)) (q (w 0x1aec4de84130026 0x1aec18e83d10026 0x14fc2b289ad0026 0x181436486c70d8a) (w 0xc7600986bb063a 0x11de1a783011385 0x10544528451137a 0x181600986bb063a)))) (q (q (q (w 0x1b04409856b1195 0xc744e184c7099a 0x204e18086c70d8a 0x26f2474c4cd1385) (w 0x204e00986bb1026 0x51436387611335 0x29419d83fe8ec3 0x23de44583a30012)) (q (w 0x1d8247dc53f133d 0x51447d866f02de 0x13742d3856d0d66 0x1aec40983e50c6a) (w 0x1b1c29f86050026 0x23dc26086c30d8a 0xbfc17e831d1386 0x204c1e886b91026))) (q (q (w 0xc7420a80130d76 0x2292302c0130d76 0x1aec30282b3082a 0x1e9a3b0c31d0026) (w 0x138435f86c1091a 0xc24473481389c6 0xdf440985a691cf 0xacc1e88793063a)) (q (w 0x204e00986bb0c0a 0xe2c16e882f0cdd 0x204c2b786b31116 0x1aa435c87930d82) (w 0xacc17e831d07a2 0xc7600986bb0c0a 0x1aec15983d112e5 0x1b0c26e86050026)))))) (q (q (q (q (q (w 0xb743594793863a 0x5140b789809027 0x23ec473866e91f7 0xc7436187930b36) (w 0xf4435c86c70ec2 0x181415983e50c6a 0x20ba473c0130d76 0x1ae417e888b0716)) (q (w 0x1afc3ba82b307a2 0x18d447d866f11ce 0x166c1f283210656 0x1b1c18e86c30f26) (w 0x4c35d86050566 0x1aec3b0844b0ec2 0xf8418140138026 0x112e1ff8335063b))) (q (q (w 0x2732302c9111321 0x103c1de86510716 0x18123b0c3090886 0x19bc3b086bf0f12) (w 0x1b1436480130a92 0x1b142a489ad0d76 0x269c1f4844a8c0b 0x4c0b285d30c6a)) (q (w 0x31c050444b8cde 0xce41b2805d0286 0x3ec1fe83ff065e 0x5840b286510c6a) (w 0x112c30240a1828a 0xfa4181444b8d76 0x18d4328841f0836 0xc0a2e9c16502c2)))) (q (q (q (w 0x4a302c41f0836 0x174e20284430ba6 0x12cc25d835312f1 0x1aec2e9844a8ec3) (w 0x174e1eb83028897 0x7523c9c9031321 0x794417c5cb0bb2 0xbbc01f81bb04f6)) (q (w 0x8cc14f82a105da 0xb7417086b30d62 0x1b1434486bd1222 0x239e36484a30cde) (w 0x239c0b283db0c69 0xdc422248e78026 0x112c47386b891f7 0x151c47c444b8d76))) (q (q (w 0x1e0c1ff48e78d7e 0x14d40f982d501f6 0x163c27984f50a66 0xb7426088550916) (w 0x4c337878711f3 0x2823c3c6c511ce 0x23e436184dd06e2 0x1e1c47380130cde)) (q (w 0x12543d340a18d8a 0x1e1e1b583710d86 0x19443c381610889 0x239e20287cb0842) (w 0x1aec009844b0142 0x169c2a589128143 0x129a225c6c109c2 0x112c33745778aee))))) (q (q (q (q (w 0x6c2050c0a10d8a 0x13342c4444b804e 0x11ec225847891f3 0xdc44c786c28897) (w 0x15b4409490386d6 0x286362866f0142 0x11ec0d783c51165 0xffc25584790896)) (q (w 0x3ac09c481387fa 0x185c0ac82271026 0xd7c1b984f309f6 0x1374361848b06d6) (w 0x204e27186bf0026 0x9c3ff839d1165 0x13ca484c47908f6 0xce448484ab0f52))) (q (q (w 0x1ea624583fd07fe 0xf141e6895b07f1 0x11ec01388b30642 0xdec279490988f2) (w 0x564223490f8986 0xea42e983a29223 0x24422e9c3f9014a 0x2442409c6bb1026)) (q (w 0x174c255883f907e 0x3ac3048617121e 0x4c24587a91212 0x2f41e145d38d76) (w 0x1254181438f871e 0xdbc1b688288f53 0xef41b18369071a 0xc2e184830b071e)))) (q (q (q (w 0xe361eb83cd0605 0x204e05088130b4d 0x12ec265804b03bd 0xdc424344cb8966) (w 0x174c484c6c31053 0x1b1440985470d7e 0x24c22e9c0a10d76 0xc72409c4790642)) (q (w 0x26dc301490f87d2 0x138c18549118716 0x101448a430b8a8e 0x245626184f29227) (w 0x1aea48ec0f10545 0x174e05085d31226 0x163a067c0cf07f1 0xc0a40bc4c9102e))) (q (q (w 0x24862c78913898e 0x20fa495c3e907c2 0xff241fc4c10916 0x1ffc1ce893b81fa) (w 0x264249fc9e5066e 0x24fc1fc87fb0f06 0x18d40a983cd071a 0x11e41ed83c50622)) (q (w 0x1184009848b1026 0x18d41ed89b08ff7 0xdc4223801302a6 0x1b143fd893f8d86) (w 0x26ca3fdc6c109c2 0x25a4a1c6c109c2 0x122418483590aee 0x1fec4a186be812f))))))))) (q (q (q (q (q (q (q (q (w 0x174c05086bb0d8a 0x13343c184f286b3 0xf141c683cd07f2 0x15de24584791026) (w 0x1fee29a828b0ac5 0x4c2708577127d 0x67c2e285d68aef 0xf0419881b90032)) (q (w 0x11b4238838f0c16 0x1ad435e83090616 0x11542a384e10d12 0xd642bb89b4833f) (w 0x118405086bb0d8a 0x6e62e986c109c2 0x101400989030881 0x18d41ed86b88617))) (q (q (w 0x1afc2218153033e 0x1b0436280130616 0x534479419f880a 0x6e40cf84210ca2) (w 0x53605086bb0ba6 0x16320cfc33511c1 0x1ac20dcc5350596 0xa4c14686350c1a)) (q (w 0x20fc484430b9312 0x2dc40a43318026 0xfa40cf831c86b3 0x117c18483590c6a) (w 0x4c35c83310d7e 0x22d4263835a863b 0x239c009831d071a 0x15ac36486b30d82)))) (q (q (q (w 0x5342cd85650ada 0x1b1400986bb0142 0x15240ee89b88143 0x28444a83d30d72) (w 0x163a050c6c50026 0xc76264814d85a6 0x1faa198c28d1311 0x12ca1adc4e309ba)) (q (w 0xb4c4c4438f88e6 0x594462457785a2 0x1a2611889148ba7 0x1ae42a689dd0d7d) (w 0xea4181839b066a 0x1ace195868b0bf2 0xc8440983c50d15 0x1a2a3f5c77508b6))) (q (q (w 0x153435c83d70736 0x28435987eb0d7e 0xdac27c46b38026 0x23861d0851a907f) (w 0x13f2473c5f9128d 0x1e4a481c4d1044a 0xa3c4a849098582 0xc9c47149158ac6)) (q (w 0x39628e80e4927f 0x1454361848b08b9 0x90a4a1c55f0a4a 0x92c051826d0562) (w 0x26224a6c5630a32 0x13f430b82271206 0x110427ec36b06e6 0x1494361894d0a56))))) (q (q (q (q (w 0xe3448f88971286 0x240e050839b0026 0x17d24a1c41d1269 0x24143c945f58916) (w 0x4c147863502ca 0x3942b1428f8d92 0x166c29286c3051e 0x1b242fa85510d62)) (q (w 0x240c35c854d0d7e 0x39600986bb0d66 0x39429385f51229 0x15442a686b10d7e) (w 0x1aec00989030d72 0x2592072c0a10d66 0x117423983c90166 0x18d40a9855f0a2a))) (q (q (w 0x14ac27e428f87b6 0x258c1b886c3129a 0x3ec3378153051e 0xff448f863501d6) (w 0xa3e1cd838d07b6 0x236418385e30335 0x3ec4e2419b8ec6 0x1af40cd832f07fe)) (q (w 0x102c20384ff0d6a 0x194414786b90a9a 0x2840728405081e 0x1b0435d83710026) (w 0x240428c419b8d66 0xc1e00980a10ac6 0x6bc13b850f1025 0x3f41f687ff0196)))) (q (q (q (w 0x222c1fe82fd0202 0x1ac418385610a52 0x66c361848b0aa2 0xa3c35c854d0d7e) (w 0x394202840f0ca2 0x4c05086bb0d66 0x143449c40cb8d92 0x204c49f80cb0752)) (q (w 0x1afc0cd86c30916 0x1ae42a8854d0d62 0x1b242078651051e 0x1acc35d80130142) (w 0xe32065c0e5080a 0x1ca0cdc39b123e 0x124c361857706e2 0xcc42b140738916))) (q (q (w 0x1ac435f80730ff6 0x66c35c85510a9a 0x149c49a858d03f6 0x4c07284050196) (w 0xc0a065c0a10d76 0x159c4b840e5869a 0xf5c34582778d82 0x28406580130736)) (q (w 0xcd44ee8924851f 0x1a2c2fc866d0716 0xc243508514860f 0x1b02198c6bf08ba) (w 0xcac1ad83071282 0x1ae405080cb0026 0x257431a4307851e 0xf041c5868b07d2)))))) (q (q (q (q (q (w 0x1fac35f8309077a 0x1ae405080cb0026 0x1b2413b8307051e 0x24dc31a42778196) (w 0x1aec1c683db098e 0xa3e05082770026 0x163426482530615 0xc242208405126a)) (q (w 0x1e1c2b187eb0d7e 0xa3c35c88e70656 0x9dc00985270d76 0x66c4a1428f8142) (w 0xa444c4419b871a 0x13ec31a84cf044e 0x1b0c30b816509e6 0x110c1b5837106e6))) (q (q (w 0x1aec2fa85630882 0x4c05082770a4e 0xa4c4758634860f 0x158c13c82531312) (w 0x163415c81fb00e6 0x1aec1838405126a 0x4c05082770a4e 0xa3c0cd86b90662)) (q (w 0x4c05082770a4e 0x133c2c540738196 0xc0c26689348197 0xa3e1cc87cb04ef) (w 0x28403983e30565 0x130c18140138026 0x286441858880e7 0x1772183c1f103bd)))) (q (q (q (w 0xc0a10dc21b0b92 0x26ec181430b92f6 0x18141ff43318f96 0xc0c26389c286b7) (w 0x1aa423283ea89fb 0x147c3e845258982 0x17261a388808aef 0x24ea2eec32b0f01)) (q (w 0xd2427945e38842 0x17e61cc85148beb 0x130435484650605 0x194612682428c2f) (w 0xca22fac5f509a9 0x147c2ab466d8982 0x1a861d0893a8d17 0x23a22eec5dd08f1))) (q (q (w 0x105c22846b38602 0xf4c20980ce8d7b 0x1ef427e46bf912a 0x4e00986b689fb) (w 0x1ef2360c3dd0461 0x157c2c4476387c6 0x1f46297858c8f0f 0x1fae181835309e5)) (q (w 0x13ca3ffc0b304cd 0x222a3c3c4cd0f0e 0x23a618188e78752 0x4a480c4cd0982) (w 0x13cc36149038b76 0xd242c4855f0b72 0xf4c1ee82b3019e 0x1b2420a83e3112a))))) (q (q (q (q (w 0x240c35d80130b5e 0xacc48089ce920b 0x16d43634901882a 0x33a482c013120a) (w 0x22541e983dd068a 0x24042d886c2922b 0xc9c15989150d8e 0x16bc3648415120a)) (q (w 0x4e00989030d76 0xc0c05883d90745 0x1b261a580588d87 0xffa480c45b0f01) (w 0x138436748f391e6 0x3dc34749038db2 0x103e20788c4920b 0x12ea48ac2890dbd))) (q (q (w 0x3e4482492588b6 0x24de10c82ee920b 0x171a49cc5690d95 0xbb22e3c0f301ea) (w 0xc0a49dc285058a 0x1f92212c429084a 0x151c4d047e586f6 0x34005868e927f)) (q (w 0x13cc28f85789283 0x16742cb88950dbe 0x1b5c3ba86dd05fa 0x1e9c370832109c6) (w 0x138436c84dd0db6 0x18622bcc32b064e 0x2044111844106e6 0x1b4c35885a50b2e)))) (q (q (q (w 0x15e626e86db0af2 0x88c30c816511e1 0xf8c31b86d31022 0xbf42d28597121e) (w 0x23c635884dd0db6 0x165c20584070b9d 0x173e26e84e30b42 0x1b4c1f2898b0c6d)) (q (w 0x165c36a86cd0b9e 0x147c2bc83190b42 0x1e9c37088f10dbe 0x1b7419384dd0db6) (w 0x1b5c27086d90eea 0xc66195832109c6 0x1b3a2bcc20508f9 0x1c4a043198632))) (q (q (w 0x16842cb868a8b9f 0x23c624086dd0d17 0x1a2a4a0c4e30d9d 0x1f2c359468b8902) (w 0x15e427d49438c2e 0x25324a8c48b129b 0x1b7c4a186e10d16 0x138c36b86b112a2)) (q (w 0x240c18c86dd0d9e 0x250e1d885f88d17 0x1ac24a0c9410dad 0x130c27c87e10402) (w 0x116c23f89430606 0x240c18c868b1282 0x1b6c26e86ce8403 0x19c2100c2010d17))))))) (q (q (q (q (q (q (w 0x3ac304894d85c6 0x186444186b107fe 0x1b6c1bb86d306f6 0x2546100834509ba) (w 0x1ac417184870ce1 0x2576100836b0da6 0x3ac17189990ce1 0xff436886370c32)) (q (w 0x257444288db0706 0x137436d82011106 0x254418183a90d62 0x116c4a142018632) (w 0x80610086ce92a3 0x16324aec8d10dc1 0x80c27c495f849a 0x1b4448d863692cf))) (q (q (w 0x16942d0888511b6 0xfe248dc201060a 0x16324b5c3ff014a 0x1a2444a497385a2) (w 0x1e1430c497587ba 0x130c485836b06f6 0x25d436985a50b2e 0x1b6c27186d70916)) (q (w 0x1b3c27086d909ba 0x1b441ac894c92f3 0x25e4487838d0c6e 0x168424589750da6) (w 0x138436c8201060a 0x137436d84e30dae 0x1e124bcc6cf0d62 0x1e16111861906e6)))) (q (q (q (w 0x1b6c2d2859709f6 0x25ee36786b109ba 0x121e4bd836b090d 0x25324bdc1a508f5) (w 0x23c2243c6b1090e 0x1b7c27186d7119e 0x1b8424383a912f2 0xc0c1d783b110aa)) (q (w 0x1b6426e86db0632 0x13e2243c6cf09c2 0x1b6426e86db0986 0x16942cb878509c2) (w 0x23c626e86db0d62 0xd143c2838f09e9 0x121c261820111e2 0x1b5c26e86db0d62))) (q (q (w 0x1b3c27086d909c6 0x13d21c7c5970b4a 0x12cc25b84730406 0x5544e7895c890f) (w 0x88c10186190fc2 0x138436c8597041e 0x1b6c4bc84e30dae 0x1b2c171867109ba)) (q (w 0x1e1636786b105b6 0x1e1427c83451235 0x1b4c35882e30ce2 0x1b3c26e86db071e) (w 0x137436d86b1090e 0x138436c84e30dae 0x121c2e482010d9e 0x138436c82010632))))) (q (q (q (q (w 0x1b6c35884e30dae 0x26aa100c6cf09ba 0xb6c33886cb02a2 0x236c370863705c6) (w 0x1b4c10084c30982 0x1ac44bc86df071e 0x138426e86d90db6 0x12f441f42018d9e)) (q (w 0xe3e4c388da8633 0x121e0f981f70b1d 0x1e164ee845b1305 0x204c41fc32b0605) (w 0x145a478c45b12a2 0x13e248dc2390a56 0x1f2c1fe495d83e6 0x25fe0ce847e92f3))) (q (q (w 0xbb24c0c345070d 0x260e15f859904fe 0x3924c4c09f0311 0x39620183ff0756) (w 0x146c28a82510485 0x221e44383c88757 0x146a4c5c39b0a35 0x26461cd851504a2)) (q (w 0xe6c4c882430a35 0x265610c88d09323 0x2132449c8971125 0x7140d8484d85c6) (w 0x260a4cbc47908fe 0x57c45d498382b6 0x1dbe0b1876e9177 0x18124cdc8c31125)))) (q (q (q (w 0x213435d499f87b2 0x12ec18384b28d77 0x2686195847c860f 0x1aec21a884d0d6d) (w 0x1aee3e482f08d6f 0x118e17c84631055 0x7e00f802108fd 0x861e4830d1125)) (q (w 0xffa415c8110605 0xeda426c0fb0842 0xe644bc43b78466 0x25bc4bc48938606) (w 0x11ea20cc2ff0832 0x10a4228496f8916 0x168c2cc881892f3 0xbae14082ea9347))) (q (q (w 0x16324d2c49509e5 0xabc15384bb07e6 0x269e29385150a2e 0x20fe3cf883f0ac5) (w 0x145c28a80a7134e 0xaac12149a78a4e 0x162c1a3824d0972 0x269a155c4c70b12)) (q (w 0x145405382ab1286 0x135a155c5270a2e 0xa540ca81c709f6 0xc0c3c1832b0ac6) (w 0x246c25a84bb121e 0x29c155883f055e 0xd1e4a185170a2a 0x12e625a83490975)))))) (q (q (q (q (q (w 0x20fe37889610eb1 0x86446e88d10d0d 0x231c30849a78b72 0x26ae4d386150c42) (w 0x26b630f89950e35 0x19ca4d5c5b91356 0x26c6372861b11ba 0x26c22d5c5ab11fd)) (q (w 0x3ac0a2883f1356 0xfb41ff808908a2 0xb8c23f8311006e 0x61c0ef801f035a) (w 0x90c0cc8197045a 0xc5201bc0a7055e 0xc0ed8997078a 0x188430586189357))) (q (q (w 0x26c44d689a70c2a 0x3a40a2883f0f76 0x93c3cf822d006e 0x2241888025060a) (w 0x3ac00f82030036 0x6b423f83ff021e 0x6640ef82e3030e 0x26ac05382af0486)) (q (w 0xd241aa84c3093a 0x65c17e8353069e 0x29c25c82af0486 0xabc3cf85630bfe) (w 0x29c15583470972 0x6e4a185170a2a 0x7e35b83d30f81 0xbba012c5b70a09)))) (q (q (q (w 0x15441df40378b72 0xcd443b42af8182 0x19dc0788658868f 0x3c433145058dca) (w 0x12d22ffc6f10d02 0x16e43ac47bb898a 0x21de3b083fe907f 0x1792491c5691245)) (q (w 0x1a4a4d3c00b000e 0x1a4e006800b000e 0x34003800b0bc1 0x26b61b984449357) (w 0x11ea4d8c45b08fd 0x21ac29d49b388b6 0x75c26484b490d7 0x14e64358538936b))) (q (q (w 0x13d2435c23109f5 0xe7c44349b78982 0x18bc28f862a910f 0x26ee293858a9373) (w 0x1b5a4dec3090d9d 0xd4c26949bf88aa 0xc0a4e2c58b0b1a 0x26aa1bcc37906fe)) (q (w 0x8744d5437f83e2 0x75c3dd49c78442 0x273608083fe9397 0xc041c349d98672) (w 0x1226184848893c7 0x279611282271355 0x238e17f823111c5 0xc0a4f4c5bb05e1))))) (q (q (q (q (w 0x270442a49eb92da 0x1f2c2c749c18982 0x27be24584f493db 0xdac0b385bb0889) (w 0x18541be867b0d6e 0x133c2c784050702 0x27c40f9832893e3 0x229c11849f1899e)) (q (w 0x229e26789f10f7a 0x19ec4f9c5bb088d 0x57c1b588a70d6e 0x27b4169864f0c2a) (w 0x27ca453c4cf13e2 0xe0c35b867b02c2 0x27b4169864f114e 0x229e267836b13e2))) (q (q (w 0xb2e29a82cb0b15 0x174a4f8c5bb0b4d 0x18ca4fac43f0d6e 0x1adc48785d38ba6) (w 0x19ea4fbc405087e 0xb2c1a989f70ec6 0xa4c2e941b98372 0x1d8c33d86b7080a)) (q (w 0x158c2c084f28ba7 0x174e24b88830ba6 0x23aa4fbc5bb05d9 0xa4c15c86330b76) (w 0x125c2b1858d04f2 0x67423d867c91d7 0x169c13483c108d6 0x19e4319827f0172)))) (q (q (q (w 0x11841c6890f0ad6 0x1adc26084cd0cfe 0x19c42dd8683087e 0xbbc10784f488d7) (w 0xae4167864f02c2 0xb642dd846b0b1e 0x174c4758527092e 0x152c16c867088d7)) (q (w 0x23ac293868308d6 0xddc3c3446b8ba6 0x174c235867b112a 0x162a0dcc1b91356) (w 0x1dfc44a446b8982 0x19e42a689f08eff 0x1adc2c484cd071a 0x15bc24a877f0cf6))) (q (q (w 0x157c42a867f09be 0x12543e5848b0cfa 0x19ea0dcc1b90ce6 0x1014266889513ea) (w 0x14d42b182910c66 0x26aa3bfc88309e6 0x174e0dc877f0ba6 0x13ec3bfc9c70cdd)) (q (w 0x19ec0b389f291d7 0xdac2328231003e 0x23ac4f284f10c2a 0x19ec2dd893289e3) (w 0x243c44a86330d6e 0xdac27884f5099a 0x1622278c1b911d6 0x94c2b148eb8a6a)))))))) (q (q (q (q (q (q (q (w 0x174c27885350b1a 0x59445f41b98372 0x174e1c0830289e3 0x6a499c10307f9) (w 0x22da494c45b1252 0x2418348b78656 0x69e0d381a50486 0x11ea4e3c49308f5)) (q (w 0x241c4d5848f034e 0x277425d878503e2 0x8418a41a788b6 0x77c0d2839313e7) (w 0x27d6027845b1356 0x75c225832313e5 0x28c04f89f5032a 0x14053823b047e))) (q (q (w 0xb7c0ef432388b6 0x75c33749f5832a 0x90c4fa89f99356 0xc0c1cc85150a62) (w 0xc8c2f0830f066a 0xc0a191c04f08b6 0xc3c22d83351172 0x13c1918241056a)) (q (w 0xc441cf85e08483 0xc3c1d085e0856b 0x90428d896d12b6 0x1782120c45b009e) (w 0x19ba191c3a10672 0x94426489ab034a 0xc8c28a851b1296 0x12d417f830f0726)))) (q (q (q (w 0x27ca1cfc45b0482 0x27ce00280a3013e 0x24c40ca87bb0941 0x27cc2f083110352) (w 0xe6428a85310a5a 0xc0c4b684b50672 0x116c12084b9073e 0x145429881a68483)) (q (w 0xc044b6839713be 0x244c4a541a788b6 0x116c18882b5034e 0x6a20d3c24113ba) (w 0xe6428a85310a5a 0x131c24241a98602 0x1f5418a81a90606 0x7c418286790f82))) (q (q (w 0x116c12084bb13ba 0x21d402581a68353 0x116c12084bb0352 0x124c1bf41a78642) (w 0x256c49884b913ba 0x116c15a83210606 0x6a60d3852b0a52 0x9c0d2890703bd)) (q (w 0x116c4d5849308f6 0x8fc2f04241834e 0x157c23d844b004e 0x12e4120819503ae) (w 0x69c29585290606 0x6a4190845b0a36 0x145c11b801a804f 0x256a120c45b0353))))) (q (q (q (q (w 0x90c16f830712a2 0x116c28a8517014e 0xad411e801a856b 0x29c2f0830f0482) (w 0x116c01385150a2e 0x1e843f04027834e 0x8dc49689ab0992 0x116c29382ab0a2e)) (q (w 0x90619c84ba847b 0x26ac22d802703b2 0x116c0d38237125a 0x241c25c8870856b) (w 0x116c294852b0486 0x69c01380090006 0x116c15a801b056a 0x76c33741a7834e))) (q (q (w 0xc19184ba856b 0x116c0d3851b004e 0xc0a013c027056a 0x1e120d3c4c3091a) (w 0x14bc0d384a105fa 0x8dc28b896d0a56 0x7644ee89971356 0x714001804f03b6)) (q (w 0x9c3ba845b08fe 0x29c0d685e083b3 0x246c28a851703be 0x6b40ef42b58a56) (w 0x145c05382390bc2 0xb640ef430f8a2a 0x12043b843158356 0x1a1c2d4851d0eea)))) (q (q (q (w 0xc543ec86710d0a 0x66415a830f0a5e 0x116c013847f03b2 0xad645384f883b3) (w 0x11fc0e281d913f1 0x766013877508b6 0x9c11e84c10bb9 0x8f622d81d9096a)) (q (w 0x6640d582db0485 0xbfc29e85170cde 0x1dd423f81c50942 0x12e426b8199004e) (w 0x116c0ec84b5047a 0xc0c29485f8847b 0x9c3ba823d0922 0x8f622d81d90972))) (q (q (w 0x1dd411e8951034d 0x116c0ec84b5004e 0x26ac11d896c847b 0x11fc0e287bb034e) (w 0x76425a80270eea 0x2402187c23d08b6 0xc0a18ac2ff0a52 0x132418a894b0922)) (q (w 0x29c11d85151356 0x9c3ba847f038a 0x116c0ec84b9096a 0x14f211ec30f047a) (w 0x135a18ac9ab0992 0x124418a81990a5e 0x8f428b896d0606 0x76425a84b9061e)))))) (q (q (q (q (q (w 0x9c3ba847f038a 0x1f042d3402788b6 0x19cc2b4868683b3 0x14440538246847b) (w 0xc041c4424784a2 0xd5402c430f85fe 0xc8e17e88da862b 0x20821aac0270d05)) (q (w 0x51c49e437f892e 0x18540b3867a873f 0x14bc4b944858f36 0x17e6263858e8bbb) (w 0x1eaa337c04500b5 0xd3c25b4771882e 0x1e6e21488da8f0b 0xa823d0c43d0d9d))) (q (q (w 0x14dc4b947bb81e2 0x16341a788888a6f 0x1f56193888313da 0x30e06180c70d1d) (w 0x21c617e830107d9 0x1b2222bc1f708ad 0x32406146c9808a 0x32629689528187)) (q (w 0x1dea444c5af11a1 0x16a42bb477b801a 0xabe21d82ae8aef 0x264a453c5a91275) (w 0x10d401248d18876 0x60e0c18462804b 0x1832231c5b711f5 0x16e44ca44338866)))) (q (q (q (w 0x103e0b0840e8c1b 0xdfa2dfc5510b7d 0x16a4465437f832a 0x16de2db86aa9197) (w 0x15f2355c43b1191 0x16cc4bb457d8b5e 0x10ee21d89ae9193 0xef247dc4d91231)) (q (w 0x16cc22349078872 0x1afe1ee86be9227 0x1c241dc5b51075 0x118a037c06f0006) (w 0x15944654071886a 0x16de21a85b688c7 0x2322465c5430d55 0x159c47d48c982ca))) (q (q (w 0x24262dd890891f7 0x145a3c9c5bb0f25 0x21aa29ec96d0a7a 0xb242be49198446) (w 0x1dae26d876a9237 0x2432496c40507f9 0x241a486c77508b6 0xc243a549078612)) (q (w 0xdc44b1493b8e36 0x11ec1c984a0927b 0x12cc02781de92a7 0x9642b1495b896a) (w 0x12d425c84d692e7 0x2c00685e892ef 0x147c39545e9800e 0x133c15a49938e4e))))) (q (q (q (q (w 0x265625684f4856b 0x32e26785390195 0x1c005800d0315 0x61600681848a73) (w 0x26be31583750e2d 0x277e3ac851f0ea9 0x14524f9c51f0dbd 0x40c1ff49f58736)) (q (w 0xf24190888093f3 0x24b61c5892c9103 0x2524fdc3090ced 0x9c33f40958612) (w 0xa3429c49fd8d06 0x13c43a49ff8516 0x226431f4a018096 0x24de16489369407))) (q (q (w 0x24da502c3d30d6d 0x280a49bc59902be 0x280e35b863d0872 0x3a469c8d30b19) (w 0x3e006800b000e 0x281e0068007030d 0x3400580070d2d 0x112e245844a8d2f)) (q (w 0x2072504c5270ac5 0x15ac377481d8ada 0x153c3a34a0b8ada 0x30405a863e941b) (w 0x8cc2a58266941f 0x284e2d984449423 0x2c00680070d3d 0x285e2a58852942b)))) (q (q (q (w 0x283c31b80b70da1 0x3600689a69433 0x17224d3c39b1335 0xe6c1fe88750656) (w 0x287621e83689437 0xe7a50fc0c104d1 0x5441764a2181e2 0xfc0ea4a2384fe)) (q (w 0x1c9a512c29f0542 0x169a513c54b0aa2 0x71c1154a298d6e 0x16e42da87569457) (w 0xc242718366945b 0x1c8c26c8724945f 0x28ce18e84cf1463 0x1752434c5bb10d1))) (q (q (w 0x20343fb4a35880e 0x101c2f547f78e4e 0x102c51a45eb8816 0x28940c6817c8817) (w 0x217c11988530032 0x24e0498234831b 0x1c2a11ac9930af5 0x264c413480d86e2)) (q (w 0x209e39585690e4e 0x289c429c45b0e41 0xe8443149938a9e 0x17662ec8a24946b) (w 0x5f62e185d102f9 0x17622e8c1d70fc1 0x25c438545cb8b96 0x25c640085a68bb3))))))) (q (q (q (q (q (q (w 0x2024512c20f1111 0xffc3d584af028a 0x15a4151841701d6 0x16aa51bc1cf0582) (w 0x122c2b14a3989b6 0x28f610788489477 0x65c4048a390e49 0x1e2427c4a3f8e42)) (q (w 0x28fc2b1832b093a 0x65c2d7843702b2 0x28fe20b83fe8f13 0x1e22419c8330e4d) (w 0x12b43d282790406 0x1c8c28b899308b6 0x203422347898da2 0x1f242b184970e4a))) (q (q (w 0x1e2434d87a504f2 0x10dc39181d70b5e 0x1f2446a478982b2 0x564160880d8e52) (w 0x271e0d289c69483 0x16bc1764a4388b6 0x15a44b84a458582 0x153c21b89718b5e)) (q (w 0x14ac34d8a430e42 0x75c36887891482 0x15a436888330e46 0x18fa21bc1cf0582) (w 0x196a3c4c6d11446 0xa8c07580f1147e 0xb042b485170962 0x28fe39181cf0cf2)))) (q (q (q (w 0x1c9451b891d0cb5 0xb042b487211472 0x13e248ec723039e 0x11ec4a98231034e) (w 0x247422d82090406 0x14ac29887c10e46 0x14f2298c679032e 0x1a6c4b8845b1486)) (q (w 0x1f040eb85730a62 0x19e421b871d147e 0x290c34d45318e46 0x1e5c2a7852b0e42) (w 0x75c3688a3f0a62 0x19e421b871d0e46 0xb042b486d11066 0x7c441041d7839e))) (q (q (w 0x119c39287e313de 0x16bc2b485d8886f 0x80c21b45318f82 0x14c42d087970952) (w 0x15cc28b845308ba 0x75c25181cf0ad2 0x87434d44a98dce 0x10de39284370442)) (q (w 0x14c6373853103ad 0x17663e085af11fd 0x14ac39084bf086d 0x147429887970a9e) (w 0x15a42b986d10952 0x75c25182c10b5e 0x1b440e788330dce 0x75e37382c10ad2))))) (q (q (q (q (w 0x116c25e88310a2d 0xb042d785690fc2 0x10dc40085d8886f 0x130c19a84b6886f) (w 0x28a225fc90f0953 0x1c8a298c5af0ad2 0x14744224437886e 0x1e5c4c9801b096a)) (q (w 0x16bc2b486d1086e 0x17f221bc7230582 0x209c00c81a10b8e 0x1bec2fb885f0542) (w 0xb042b485730d32 0x1f243938233144e 0x632413c6d10e52 0xfc2e285d70bb6))) (q (q (w 0xa7c15080190176 0x1bec119826510be 0x63616085690d32 0x20042338a270e4e) (w 0x1c9426e870a84cb 0xf9c38e44bf897e 0x9fc25f863e8baf 0x2004233882704ca)) (q (w 0x1ca2132c6d10e46 0x16bc2b48573046a 0x4d415042358582 0x15a43fb813590be) (w 0x8cc51382c10b5e 0x18fa25fc7210e4e 0x8d425f827f121e 0x117c25c84b5097a)))) (q (q (q (w 0x19e211ac6790da2 0x1b443938a27031a 0x22240f285ca831b 0x1c7c38e892302b2) (w 0x12fe16085690d32 0x9ec13f863f07ce 0x119c0c687c904fa 0x1c8c33c8265046a)) (q (w 0x10dc36887270466 0x1344110869a831b 0x1c2a11ac90b09f6 0x153c2ec443789c2) (w 0x172e21b86d10e42 0x17662d780e70e39 0x1fde310838f0cb5 0x5440aa814b0c7e))) (q (q (w 0x19e416085d9148a 0x8d624582348bb3 0x1e0c4b280eb0801 0x243c409850d046a) (w 0x28ec20285290a56 0x8d60ac848b0f26 0x5643c9c0250e15 0x14c413182350e4a)) (q (w 0x9e416086b70e3a 0x18fc1f3827f0c7e 0x172c2ec87c904fe 0x63433c86d1086e) (w 0x148c2f98390846b 0x3cc283850b0b9a 0x15a449182a103a2 0x8cc09a42638582)))))) (q (q (q (w 0xb042d785690b4e 0x1b443938a270cf2 0x9ac00b813a826b 0x7440798183017e) (w 0xa84131815903a6 0x1c7c35b871d1246 0x8cc16085690d32 0x9fc31f83e7002f)) (q (w 0x4d43e4827d04f6 0x8d43938a27086e 0x1b9c36881d7031a 0x1fdc38e418d8cf2) (w 0x18fc0ac81550296 0xa0452241d182a2 0x636171818c83a7 0x23c20ebc7bb0cb5))) (q (q (w 0x1c9411ac45b13aa 0x200427084dd0e46 0x3ac3b842638e16 0x992291c9610723) (w 0x15a4131843712aa 0x1b9c160818d045a 0x2fc2de42638cf2 0x2fc02f813a84cb)) (q (w 0x84413d85c30b7a 0x16bc44480e7042a 0x258407980f50582 0x5c435b871d0c42) (w 0x1a6438f86fb02e6 0x1b9c0c6822d0da2 0x5f828a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,1089970077414260850),(7,1053941280395296874),(9,1425502),(10,67959012582317134502898406325194252306),(11,2497974764713095158407817480850467028130398239),(13,9187577560622870315190),(15,16711401567),(16,1040449725516693654),(18,62128917176352),(19,1094503917570736158),(26,954875282531164297),(27,62126433894432),(47,35560621866095849555920994137914654751),(55,95668115996815),(56,508960090381475872),(57,1085497818096500936),(73,11289920815357093109783),(74,160632220916942990268645101688195985719330),(75,1213336651434722115686641546041782171391232590902872426775642896982088),(80,139104597410001),(97,716156463526002742),(100,139104530301141),(101,76473708765689468830515373),(103,1089992070465749194),(114,114912522731674),(115,576514082644361247),(154,4908873017432472911956243636510776),(166,1139540462862180509),(190,252569993078367505851036745734),(193,29922832695026112912244742),(194,6641602578041531351174),(195,94018043199622),(196,98416089710726),(197,124804368777350),(198,64684394357931081261359190),(199,14905419600110310195234),(200,92918531571846),(201,95117554827398),(205,139104933011671),(207,139103993348301),(208,194620672491619),(211,8892398125847945208020),(212,9187577560622870315189),(216,819750800968704134),(217,1035927981531660455),(219,102158585702499601122754630),(220,9335174030106943537182),(222,891355518376345020433892687944),(232,117653515804703),(233,563016477834666016),(234,1342130966025822218),(235,529885489422500624737031831583),(236,7895918102665745055854),(238,1090000317541171405),(239,837765199746654346),(240,1053937981860438154),(256,12214722614),(269,277328793864097631546246447120),(279,16616688732438838669006218255830958086),(280,132506252378321),(282,1094507216374653142),(286,1135009371282956318),(288,129207784259723),(289,837769598330101906),(290,1089973376620331187),(291,134704335896755),(292,1089973376620322962),(305,529894558580157897548323741782),(306,963137299869344482792256454666),(314,8892371093253520957623),(315,76473745663681218024734920),(327,9335174031211086110920),(341,9335174031210683580598),(342,9335115471767922434203),(343,47834259185695),(345,133605763907758),(346,9335137965575863779358),(357,1139547610761617589),(373,563016477834666032),(381,14794739153262386675778),(387,8670987639222433071242),(389,76473745650166570851860680),(391,131955691233424),(394,1067447679351627914),(396,132502963200081),(398,1139539913106366621),(401,15101141145),(402,1121528813870252208),(404,132506990485680),(408,1139547610761756872),(409,1486246156249423882),(419,129207717437594),(426,1058472916629209118),(428,4353868498392762802201),(429,111064097464474),(444,123709286916241),(447,9298280541963685331113),(454,16711868620),(455,123705595469969),(456,123705796829211),(457,127008761258150),(463,3468235600881277681689),(469,8966135548799832473746),(475,309521584070567438007828676663),(517,122408351372412926619615298),(519,68725987065885),(524,139102516641946),(530,123709890822301),(535,139103053611165),(537,436896997308817433),(541,391830761847857166),(549,75264524642109965081100456),(555,130307833077937),(556,544999333096251417),(558,15705358563),(559,16242229475),(560,16242262243),(561,563016481593213022),(562,16980476117),(565,1139544862318485692),(567,1085491220020125856),(571,9335169527060293624013),(578,123155906691105),(579,139102986313901),(580,490026549179689826174310546110334603223112),(591,9150670557827942711496),(596,132506923409578),(604,129207784546474),(607,37222724627149875427447900444251455519),(613,71032730754029767500349595),(618,9298244509318241714380),(626,14905473675745592918094),(632,67626475421721),(635,1085491220020101280),(638,76473708765686172778922184),(642,837756402579128347),(657,8301755495429729378354),(658,9335169526511544565974),(664,1008875043927474235),(667,1139531666299461789),(668,124806650757288),(670,9298276039463032750258),(681,120897009716031642428686390),(696,14610379820359375208506),(699,563016481593065532),(700,1044962120431968431),(702,563017031415988284),(725,4612217505313207337019),(731,549504033309335631),(735,4722911482202070376473),(736,14647012050793696149510),(737,14315123789751604543522),(738,14942159955973048975366),(739,123615100291544634567647238),(740,14832722120),(743,819754099772031030),(744,8966180598543021367469),(745,1085484072456257681),(746,14942313105852063088706),(747,1121513965227868246),(750,1139544311152943261),(751,3350835),(752,711649014735487006),(753,139102315061395),(754,1089951383434608754),(755,1080944184179867760),(756,1116991675178483832),(757,123315045737123898500644930),(760,3187027),(762,9298244509318241714379),(763,66524144877606),(764,1139539913106628796),(767,8855274911783164182555),(769,391843406298734618),(770,14832697501),(771,391845605254864921),(772,436892596644823057),(773,47833453879327),(774,563012079787966481),(775,56630687973455),(779,139104396075212),(808,851282596369686674),(822,1139543212648112304),(823,918845935957803149),(836,8892389116998885998797),(837,131953610055734),(839,819735405792378934),(841,837768498281513018),(843,98967590600782),(845,963869287847886934),(847,1008886590141939808),(848,133605428011155),(850,129207784669323),(852,139104396075209),(853,531472590288707609),(855,1135006073687965820),(857,9335169527061703000269),(859,1835103),(861,74961296842296063217238048),(862,123709018079389),(863,136905439846602),(864,136905372737745),(865,73147834456544001561632914),(868,111611974123661),(944,9298240006267967611082),(945,139104932864221),(946,508960089509019718),(947,15435964527),(948,14228791500),(949,544997684231815238),(950,131956831797359),(951,508958988453486609),(952,123705796829338),(953,1117015867118985368),(954,1094503917638443206),(955,14430077081),(956,576527275978391577),(957,98968060395688),(958,4722915986902954598494),(959,1085466478122352670),(960,9150666051479267770566),(961,14228791499),(962,1058460825156141226),(963,9335174030110165172429),(964,64684246648843008999915551),(965,1080949679992578107),(966,126458199482487),(967,131956831281259),(968,136354878636151),(969,963832449174519840),(970,136351656632407),(971,136353804632183),(972,136354878374007),(973,123709890470041),(974,544997684231790648),(975,837771247731761298),(976,100061933912095),(977,576529475740041248),(978,563003283695140895),(979,1139543212648366288),(980,1121528814004502732),(981,123709823385754),(982,1044962122311065775),(983,1139547611231568050),(984,123155906568222),(985,123155772350492),(986,86322065752122),(987,123157785616442),(988,16913268865),(989,4501275802401721540637),(990,139103322218696),(991,139103321718938),(992,14362591327),(993,1139534415011659936),(994,626472622208433566263493066932),(995,963870386419589150),(996,1117010367546572857),(997,16980353224),(998,1117015865104793657),(999,1117015867252465760),(1000,1139544311153000629),(1001,14315123807345938333762),(1002,16980254908),(1003,123707273191543),(1004,1116992773750186014),(1005,131951999442974),(1006,1117015865104982112),(1007,1139547611231699122),(1008,1094504467595583658),(1009,9187528005075795230806),(1010,1139543210634641553),(1011,16644833409),(1012,1085494517078286505),(1013,8892375600151817486536),(1014,11678236767),(1015,1080992564033478686),(1016,126454441304094),(1017,128653464559646),(1018,138548934582331),(1020,1089973374874959933),(1021,1139547610493149365),(1022,136350046027871),(1023,680108418677530674),(1024,126458199400534),(1025,7563885732483294199948),(1026,1085495067505434797),(1027,132505111175335),(1028,9150670557827942449320),(1029,131957099716711),(1030,9150548930941524869152),(1031,8486340030308973068315),(1032,16174882992),(1033,127558852821206),(1034,531478088182710294),(1035,1139539913106604205),(1036,4722929499351439794232),(1037,68723235094557),(1038,517946946456313882),(1039,1135037413930442924),(1040,9298244509318241452204),(1041,136351858475181),(1042,118211661627592),(1044,62128917176351),(1045,132505379897520),(1046,9298275992726473170974),(1047,262473513392650549699564290058),(1050,74961296842296063217336352),(1051,97315369484320),(1052,563002184183513120),(1053,8892393607397393236000),(1054,136349642858551),(1055,138554572284028),(1056,120960373448863),(1057,129207784136843),(1059,8892393616199057277072),(1060,576527276448284704),(1061,1139543212648317098),(1062,139101778206877),(1063,576493191654801437),(1064,427874403951575069),(1065,8966176090544206037078),(1066,1139544862318485724),(1067,36876591447815424003498039),(1068,139102315430088),(1069,4353683833214512390169),(1070,4464643520833666670617),(1071,4353949547791953354774),(1072,139102986403957),(1073,120960373448851),(1074,139104060407989),(1075,76473708761179823231574216),(1076,103910358777888),(1077,1085495068646342832),(1078,1067481768171782315),(1079,131953073455153),(1080,123159665287320),(1081,14161641672),(1082,133605092835482),(1083,9298240006267967455386),(1084,15101305032),(1085,129207717478605),(1086,38690090871222506590363704),(1087,118211594215559),(1088,995413729243398294),(1089,1810641),(1090,15101255884),(1091,8966153565944704819334),(1092,68723436552224),(1093,128657626120396),(1094,851282596235452572),(1095,1013430876397363357),(1096,14295908506),(1097,1139544310079357082),(1098,16711950540),(1099,14094540954),(1100,15101305047),(1101,851282596168302748),(1102,14765695178),(1103,833265998635532440),(1104,1103452285571088440),(1105,73449991975810790912344120),(1106,123709823721632),(1107,68727597342752),(1108,117657408626704),(1109,14362722399),(1110,131955757547615),(1111,52230560808992),(1112,4353900032388126859334),(1113,14362927238),(1114,139103993176218),(1115,133606435250377),(1116,133605831123098),(1117,576493191117905937),(1118,67623992098848),(1119,67626475421728),(1120,139104597319868),(1121,118211594494102),(1122,53332622934048),(1123,391830761847865369),(1124,66526963531801),(1125,544983389170819097),(1126,127007620407462),(1127,1099011915513651410),(1128,391843406298734606),(1129,139104597278893),(1130,66524480471072),(1131,9298244509318241820880),(1132,563012083009732682),(1133,15101165721),(1134,355801964828901393),(1135,3468253615829677219862),(1136,133605830836371),(1137,9298244509318174744777),(1138,3468343687822224572433),(1139,128657626144972),(1140,128657626071240),(1141,1139547610761887925),(1142,4722803383715848855584),(1143,596758433233287575521941274694),(1144,1094503917571195084),(1145,7453178230496528416800),(1146,4353823445353052389407),(1147,8929278094948869767372),(1148,1139544862318362829),(1149,563014832191529054),(1150,7748555796712526176281),(1151,4722929497701635309627),(1152,74962367014719950362837190),(1153,128655075172406),(1154,6715331001493094449206),(1155,531481386717691983),(1156,5050916748228279694519476251222048),(1157,1121528814205984976),(1158,8966176093294126874824),(1159,16711778457),(1160,8116959251233207746591),(1161,544988887534665760),(1162,1116992766971658265),(1163,123709354016928),(1164,8892375602350840471697),(1165,563017031415988253),(1167,15906521293),(1168,9335110968169972957372),(1170,1094503917571096746),(1171,120960373629133),(1172,9187577560622870356153),(1173,9335174026811630125209),(1174,10335526995),(1175,1121529913046130869),(1176,1044962122311319752),(1177,120960373448861),(1178,1139547611231781084),(1179,563012082203861009),(1180,837769594638655542),(1181,1135033558256771143),(1182,576522881220599840),(1183,4722884457306845331515),(1184,126456051916854),(1185,16309305557),(1186,129207381934285),(1187,1139547611231781064),(1188,1121529911972389045),(1189,9298276039463033012434),(1190,100067302621214),(1191,66528239034471),(1192,133606435250389),(1193,9150666051479267508390),(1195,626471413208890032881827225804),(1196,1139544861982859464),(1197,8707921672960638042284),(1198,1085497266528559277),(1199,1139544860908757171),(1200,68723436568602),(1201,576514083986726944),(1202,436866758121570326),(1203,1085497266528444587),(1204,4722915982503632887863),(1205,14765605011),(1206,133605831123122),(1207,1121528813870399654),(1209,1121523863249158325),(1210,1121528814138884321),(1211,9298240006267967209642),(1212,1013424279126278301),(1213,1044962122311000233),(1214,1022385842474016842),(1215,127008761233447),(1216,1008921229120831632),(1217,427874403884441625),(1218,1013430876397346961),(1219,123708816728209),(1220,98416425255046),(1221,133605831139506),(1222,47830836396057),(1223,76171514199766513923891408),(1224,8966135551548611543186),(1226,8892389116999019921579),(1227,8523413684433464967302),(1228,391830211756498961),(1229,118211594109078),(1230,14764630043),(1231,121510464561305),(1232,127007083511974),(1233,563016481593090104),(1234,1121528814205796553),(1235,133605092442262),(1236,563016477834674208),(1237,810742502202261534),(1238,38689205319407381053177873),(1239,1089950282312196177),(1240,1094503917571063974),(1241,1094503917638443174),(1242,1139539913509036205),(1243,1139543212648366256),(1244,9298248963432396005392),(1245,1139547611231781052),(1246,819711762869313590),(1247,8486321992267675230262),(1248,1139543212648267957),(1249,9335169527061367455956),(1250,9335151511563211866284),(1251,1121523315976298665),(1252,53332622934045),(1253,1085496717980590253),(1254,120959836332171),(1255,1139547061408858332),(1256,1085494518957547718),(1257,1085494518957662409),(1258,132506923581645),(1259,132506990485703),(1260,129207381500043),(1261,76171477315286115515269330),(1262,1094504467595583690),(1263,9298249016208954138736),(1264,1139544311555612853),(1265,1008923428546740368),(1266,8892141388778314014750),(1267,1040449725516685447),(1268,53330072436768),(1269,1094498967956816050),(1270,139104060244156),(1271,1121528814205984944),(1272,549504033108009054),(1273,9150404784419448447030),(1274,134156727894231),(1275,53330340937760),(1276,120959836577949),(1277,711625371812421662),(1278,1040418382992457758),(1279,1121521114201645228),(1280,133605092581515),(1281,121506236194840),(1282,16711868511),(1283,810742502403670154),(1284,1139547611231748280),(1285,128655343706227),(1286,1089997561647743031),(1287,963853886832238615),(1288,517946396499173398),(1289,4464548966684787605536),(1290,1008905284121591904),(1291,517946396499173414),(1292,963870386016215063),(1293,133606300901530),(1294,4058639521273291726862),(1295,4353823445353052291103),(1296,3468253628474060939289),(1297,576493741343498265),(1298,97315168149536),(1299,133055269232695),(1301,1080965627274182828),(1302,16644964481),(1303,3800452665383265624078),(1304,1080992567791575126),(1305,626469296850745843748310999126),(1306,133605428256915),(1309,1121530463808970936),(1310,797207510909378592),(1313,9187573052624927580329),(1314,68723436617760)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2221bc1cf0419 0x75a2dec2c10b5e 0x8b42b485bd00be 0x1b9c33c82c1031a) (w 0x172e51286e680bf 0x243a298c43f0a61 0x122c4f784fb069e 0x176630686e68b9b)) (q (w 0x49c09182570485 0x243c30280550d42 0x1e5c2ec862107d2 0x3ac4b04257831a) (w 0x17660c6822d0dce 0x176412b85cd0e49 0x14c43cb854f0e42 0x1b9c02f85cb0da2))) (q (q (w 0x8b42b481d704c6 0x1b9c33c82c1031a 0x1c7429181d684af 0x634116856904ae) (w 0x17c37386790582 0x1b9c2de867903a2 0x5c25f405f8cf2 0x1f2413e827b07ce)) (q (w 0x1c9c51381350f12 0x1b4433c826300be 0xb042d7818d045a 0x1a6a00bc2e30dce) (w 0x20da02fc2d105a6 0x1c9209ac71d0b76 0x1f2410c8a09092e 0x63617682ef04f2)))) (q (q (q (w 0x10ba12bc48f136d 0x98e267858f0652 0x1c8c39084c90ba1 0x98c39284d909b6) (w 0x12fe107886884c7 0x26ec2c68353121d 0x12fc17887c90a4e 0x16ec00b872b041e)) (q (w 0x18842dc818c897f 0x17c110821f0e4a 0x12fc38e418d8572 0x14bc2c684bf8856) (w 0x1cac10e82210d36 0x149c35d4523802e 0x12fc2dc820f0b1a 0x1cac0c685230e4a))) (q (q (w 0x131c46d418d802e 0xe4a25fc56f0e46 0x148e39081a508b6 0x14c6263830310fa) (w 0x1ca42dec5b51091 0x83c2c484ef1412 0xdc39244ef8a5e 0x172e19487ca806f)) (q (w 0x130442a834d09f1 0x1f7c245845d121e 0x9e43e48a090a4e 0x1c722e8c2ed0b9b) (w 0x1766107827f13d2 0x147429384590e51 0x116638e863f0da2 0x188609b829b0b4d))))) (q (q (q (q (w 0x1c8a1cfc983073d 0x136c39289b709be 0x1aee0d281c50e42 0x4e4151805d086d) (w 0xbb221bc5a50b3a 0x136c39047f78b2e 0x173450487250926 0x17c3fb82790f92)) (q (w 0x16341f4842e8b9b 0x17343fb87c90a4e 0x13ec46687208b9b 0xc0c391849909be) (w 0x24823fbc4cd0982 0x136426d87230a46 0x1a6c35d87f70e4a 0x16342c7852d0a5e))) (q (q (w 0xae413184210a47 0x27dc38e45cd8b9a 0xd3c46d48278572 0x209c0b984511063) (w 0x235439448278b12 0x209e15c88270a4e 0x243c419c4c708b9 0x1f7c50489350926)) (q (w 0x17c41382790f92 0x16d42d348278842 0x1c94298869a908b 0x15bc39184c1063a) (w 0x14c62da86b7108a 0x16d429884bf03b1 0x14bc39487970f92 0x163c28e85270a5a)))) (q (q (q (w 0x173441384210b1a 0x5c39586e7031a 0x17c3e8869a831b 0x12fe2dc82f083b3) (w 0x121c0ec82210e4a 0x1cac10785d90856 0x288a0ecc6d104fe 0x98c29145318572)) (q (w 0x1cac36885970a62 0x1632131c63f002e 0x16ec51182b908b2 0x148e368863f0e3a) (w 0x14c615c87890cf1 0x1c9449a84cd1129 0x14c42da85b90e52 0x1e22291c6790a46))) (q (q (w 0x16d43e08a190c42 0x163429387290f2e 0x76439582630a46 0x1b9c00b863f0cf2) (w 0x5c395818d0842 0x94c2778036831b 0x196c15f86d105aa 0xde243820f0dce)) (q (w 0xdc2c685271019 0x196c15f80170e56 0x1c8a01bc6e7031a 0x76626c84db10a6) (w 0x98e38e85bb0ba1 0x1c7413187930e49 0x5c395865b057e 0xafc41a42638dce)))))) (q (q (q (q (q (w 0x16d40c686e70cb6 0xdc13183e70e52 0xfa43e44037831a 0x1c742dd87cb05da) (w 0x1cac01b8415057e 0x1b9c0c6865b002e 0x18fc078839e806f 0x63401b86790cb6)) (q (w 0x1ca201bc6d10dce 0xe7e2da826387ce 0x4d6107813505de 0x1a6c26c831d0e45) (w 0x1c8423d81c90fc6 0x11a6229819d08d2 0x3d4152803b0271 0x9ac05d80bf0306))) (q (q (w 0x15b4513850708d2 0x28c20c1c7270466 0x60a135c21d063a 0x9f42c6851d0a6a) (w 0x1cac36882f10f92 0xaec15e82b9041e 0x169c38e85bb0d6e 0x289c35b871d0b76)) (q (w 0x60e36887270ada 0x1c8c11089c10d35 0x9ac26e84e10e4a 0x15b451385a684d7) (w 0x9ac1cf82a58e4e 0x1b440c1870b0f82 0x1c720c1c6790e56 0x98e2dd85b504c6)))) (q (q (q (w 0x200209ac1830269 0x17142fd81a108ce 0x4ec28580bf094a 0x8341fe805d0716) (w 0x3ac07980f5039e 0x1a6437d8437053e 0x1c9c119856d144e 0x1b442c6805f0d76)) (q (w 0xa844ce85088307 0x1cac0c1851d0ada 0x1c9c1198a27002e 0x15620c1c6e70da2) (w 0x1ca43e482f109d6 0x6d40be426b8b2e 0x8cc2fb885f0032 0x1c8c26f82bb057a))) (q (q (w 0x9ac17887250982 0x1a6438f87290f92 0x165c3688727144e 0xae42c6851d0b1e) (w 0x136449587228033 0x1a6c35d87f70e4a 0x28cc00c85350a66 0x60c15c858d0b1e)) (q (w 0x6600b872b0dce 0x1b9c13182a50da1 0x1334487417d8f82 0x6413182a484d7) (w 0x1b4437387c1026a 0x6601b8679002e 0x19e209ac5fd0341 0x1c9c119856d0f76))))) (q (q (q (q (w 0x1eea152c2bf0da2 0x6432d839f857e 0x1c9c119856d0cf2 0x6637386d1006e) (w 0x20d221bc597106d 0x76428a44698b2e 0x90c13580a70e4a 0x149c49a858d05a2)) (q (w 0x5c395818308d2 0x167421b81d70b4a 0x6411686790dce 0x145424988328307) (w 0xa4c0538a09121e 0x1634168805f0486 0x5f441a8527126a 0x5c00c81830e56))) (q (q (w 0x16340fd889a80bf 0xa9441a8527126a 0x64395805f0cb6 0x17e13186e7002e) (w 0x4a42c881710629 0x2640cc8251024a 0x92412280090146 0x60e0fe831482fb)) (q (w 0x264092812902e2 0x91c1d580090146 0x5f42c6858f0a1e 0x17c15c82bf0cb6) (w 0x5c39586e70032 0x8cc01b87268033 0xde36886e7045a 0x9fc3c4859504cd)))) (q (q (q (w 0x18fc36886791432 0x5f6510865a80bf 0x75e3938a2710bd 0x4a422c81750305) (w 0x240518099024a 0x163c28782470756 0xae4395818d0b1a 0x6402f82bf0cb6)) (q (w 0xde3738017006e 0x75a02fc1ad0419 0x18fc50c827f006e 0x19e436886e70032) (w 0x16ec2eb87c88033 0xde10782ef05d2 0xf9c35b84430e39 0x105435b4099880a))) (q (q (w 0xbb404c87c88307 0x108c24a886a8133 0x1c7439487250f7a 0x2642dd85b50b72) (w 0x108432d4037806e 0x5f201bc037057e 0x60c01b863f0842 0x1cac36886e70032)) (q (w 0x19e40e88679002e 0x661ee84f6802f 0x215200bc2e3002d 0xec42c640378a3a) (w 0x11441ef83788133 0x60e293858c82fb 0xc0a0c6c56d0e4d 0x75e27c881106a6))))))) (q (q (q (q (q (q (w 0x1ae20ecc91709ee 0x22dc1814017802e 0x91605d826483fb 0x2252123c9871129) (w 0x16ec07342498826 0x98e266830281cf 0x141a132c45b0555 0x17ec0c781a10a42)) (q (w 0x6860538242831f 0x13e2135c52d0b19 0xe0c22842938982 0xba650c8678854b) (w 0x11f20ebc3af03ad 0x9142e143158642 0x114441889ce886f 0x131c44a4459882a))) (q (q (w 0x121e160857688d3 0x12960f581f7096d 0x13e427d84d10f51 0x13be1bd85d289d7) (w 0xb7c35c44eb89d6 0x94c2c54507802e 0x2754198450984aa 0x148629f87268a1f)) (q (w 0x13ea291c45b13c1 0x2712298c48d0702 0x1cc27c45338a6a 0x164620b898480e7) (w 0x22522d2c23f11c1 0x5dc0be45cd83ba 0x5ac07d87aa82fb 0x1e3c40587428ba3)))) (q (q (q (w 0x175e14082ec8ba7 0x17663a784e10e2d 0x1d6a2fdc2810ca5 0xaba2fec5430a92) (w 0xbdc1e146218716 0x943aa469985e6 0x159c2b2874e8d37 0x1fcc01387f08d77)) (q (w 0x1444289801a804f 0x144e2a888f48037 0x1c7e0fd81f313dd 0x1c8e27084d90e29) (w 0x1b5a3c4c49308f9 0xfb23c7c5510a9a 0x1e4e2b183af0656 0x1b6a3d4c22709f5))) (q (q (w 0x1f2636787bb804a 0x1f4641e89150c6d 0xed450c80b90c65 0x18f427086448fc7) (w 0x20060058a068fef 0x1dea405c6030da5 0x1862406c225044e 0x782413c62d0502)) (q (w 0x126427d41e1895e 0xce425b44998606 0x198c16487589063 0x1c762dd871c9067) (w 0x49a41ac0f10c05 0x9443bd405380a6 0x7fe15c81fe906f 0x21163ac85690de1))))) (q (q (q (q (w 0x1c5a424c0550245 0xb4c02948538ada 0x2b4168812480a7 0x162412c82d490bf) (w 0x21a624784fa84b3 0x184a435c53f0e2d 0x1ca244dc16102ce 0x1572290c5fd0a42)) (q (w 0x48a2fec5bb0502 0x17ec33348cd9106 0x1b3c14087188bf7 0x173c14085e891c3) (w 0x1c842a786d091eb 0xb4434947218f1e 0x58432c491585a6 0xb5c0fc8122923b))) (q (q (w 0x24ae4c0890a9247 0x242a200c38b0801 0x7ac4004955899a 0x1a0c2a5867092c3) (w 0x152c2a386d692e3 0x261450686dc930b 0x1a4c2b7800e9327 0x1bcc2b7874e933b)) (q (w 0x15ac3a9474f9416 0x1b942b78712938b 0x1bc443e86f493c3 0x15bc3a8487d8dda) (w 0x15bc33949e98dea 0x15a437749f78cfe 0x283607888dc940f 0x28862b785670ded)))) (q (q (q (w 0x28a6365856f0db1 0x28c637085450ebd 0x28ce33f85670d0d 0x1aba51bc56d0d05) (w 0x1d7251cc6930ad2 0x1bca51fc56d0ad2 0x290651f86f70aca 0x291e36585450de9)) (q (w 0x18ca524c1650c8d 0x1d5a525c15902ca 0x190a526c6db0a8a 0x2772527c6370a9e) (w 0x281a528c92503e2 0x1dec3ef4a079442 0x250c24d83ec94a7 0x15bc3784a559412))) (q (q (w 0x13044ad4a578e9a 0x296e075896494b3 0x1aee35d89c50eb9 0x27165108a070ea5) (w 0x281e37685410de9 0x1d1a1f8c30107e1 0x1d6a52ec53f0a82 0x297652e87490a8e)) (q (w 0x1d12435c86b0e31 0x1c0c245478a8e 0x63437340078016 0xcd43b080ce8017) (w 0x153439241858602 0x41c4d3418d8e8a 0x1b9e12e87e2820f 0x28ba3f1c2cf1229)))))) (q (q (q (q (q (w 0x154450f49158872 0x10d621a88ec943f 0x255a2fec5450bf9 0x66406548ed8846) (w 0x255e2d9855a8197 0x63a0c0c181045d 0x10e404a418f8a7e 0x8be2d98434812b)) (q (w 0x13aa2d9c52d11d9 0x27540c244eb844a 0x2562a68094830b 0x2002476c2ff13c5) (w 0x3ac15141f183e2 0x27ee4fd867c93c7 0x28be37683090dc9 0x297e315856d0c35))) (q (q (w 0x2986324856d0c71 0x298e322856f0c71 0x19a248bc91707dd 0x198a532c687028e) (w 0x13da0a3c681028e 0x1f142284a6787be 0x10544e747c58f7a 0x29ae23c86ec94d3)) (q (w 0x1142536c6990df5 0x138c38a4a6f882a 0x19323b3c7670e8a 0x138c3864a718a3e) (w 0x138c38d4a738e5a 0x184271862494eb 0x29e601286e494ef 0x29ee1cd887b1109)))) (q (q (q (w 0x1c4253ec39b07f1 0x29d43a54a7f89c2 0x1bc426d86ec94eb 0x28de51b86729503) (w 0x1a4e349856d0019 0x2a0e374856d0e65 0x1bd2542c56d0de1 0x2a263ad8a878ada)) (q (w 0x1cba53cca790dd1 0x1d22545c6e90ade 0x25da546c75709b6 0xdc448a4a8f830e) (w 0x23408f80889523 0x2a4e1448956823f 0x4a54ac1650c71 0x214c3724a9785be))) (q (q (w 0x2a660b880e890a7 0x76c1204a9b8156 0xe5e1cb85188483 0xbc2090c1710241) (w 0x13b62d3844709da 0x2a760b081590c9d 0xff254fc1590ced 0x56433e4aa18842)) (q (w 0x17860ac85e09547 0x199a552c0d1134d 0x219c1814aa78842 0x212c0f680ca90cf) (w 0x161c2e54aa994b2 0x1bb427186e48b97 0x946128895e9557 0x28ba3a1ca7f0e85))))) (q (q (q (q (w 0x1c4a4afc93b0ad2 0x1d0e3a184df09c6 0x28be33e84df0cfd 0x29605180a50a35) (w 0x184253fc5690e35 0x1632556c16702ca 0x1ada557c8d305aa 0x10f43884ab1910a)) (q (w 0x54431e4ab38cfa 0x1fb616f87ec956b 0x2ade340843d0e29 0x18f23f6c2e10fd9) (w 0x19a255cc633087a 0x2ac2428c6f710a2 0x2ac635b839b10f6 0x2562437c86f115d))) (q (q (w 0x1c6a457c2fd098e 0xe5a55dc687087a 0xcdc1fc43978a5a 0x2afe21e8716957b) (w 0x10f633f843d0e25 0x1ada55fcabf0d05 0xd240674ac19132 0x10e438c4ac38602)) (q (w 0x4a40bc47298e52 0xcdc08683fe958b 0x218e1ce8862958f 0xe6c1e284610f01) (w 0x2af655e888a9593 0x11de1e984771109 0x1ada565c1451111 0x1e843384acd8892)))) (q (q (q (w 0x206455d47a18fda 0x168c2cc86b31033 0x2ae41418885157e 0x1adc1e987fd07aa) (w 0x2062567c7a10f82 0x2ae414185a30b32 0x1ff43e086b707aa 0x2b2448f4ad18f42)) (q (w 0x2afc5678ad11386 0xf4c44283d10796 0x2062564c7c10d6e 0x168c2cc8ac909fa) (w 0xa0c1e883cb157e 0xf4c3fe83d51572 0x20663d087c10d6e 0xa0c567879d156d))) (q (q (w 0xf4c3fe83d51572 0x2acc3d087c10d6e 0x16642ad479d9032 0x249c44548198b46) (w 0x2ace14087a0924f 0x20ea55fc0b51421 0x236455b846f028a 0x1adc1ea8ab90506)) (q (w 0x1e741cd83f9065e 0x247c4a584530f42 0x1ff455d888b0602 0x249c3ce839b087a) (w 0x10f63e0879d0736 0x247c2c48ab31141 0x168c2cc87fd1116 0x10f63ce839b087a)))))))) (q (q (q (q (q (q (q (w 0x1f02174c6e705d1 0x1e7200fc01f087a 0x7e3e0801f1562 0x7a21ec32f12f9) (w 0x4fc00fc7c11582 0x18dc144883a8b33 0x1b1a2d1c7ed0dbe 0xd242d1883d1076)) (q (w 0x5141ea859907fe 0xb8c35b888508a2 0x1fb43584599803e 0x5bc0a2886e8b47) (w 0x168c41e86b7003e 0x7c17186b707aa 0x166635b84510b32 0x1bda021c04300ad))) (q (q (w 0x7c3fa82c905ba 0xf2c53d84fc80af 0x1b9e0ad881a8b47 0x2b042cc479d8506) (w 0x1e863b7862e8b33 0x198c309876f0c61 0xc041cc888a8f83 0x20f64c186e48ffb)) (q (w 0x184a437c4390e35 0x206a450c15b02c6 0x1adc0a2816d0fa2 0x191a46cc01f0fda) (w 0x184a4bec62902c6 0x167c4dc862f1236 0x26e60c98a8e9307 0x26e24c1c9830c59)))) (q (q (q (w 0x21bc39549b98316 0x196c21c865890df 0x7c17188aa8cb7 0x1c5a2ccc599151f) (w 0x1f02558c7270872 0x10e436747c191b2 0x18fa368c7ed0da2 0x204a31fc63d0872)) (q (w 0x10e441e4ab38916 0x20f636887ed002e 0xf4c32d863f05ba 0x7c0b6816b0b32) (w 0x6fc1bf4ab78d6e 0xdfe225848b08f6 0x2adc1f1887908a1 0x246a2ccc5990d6e))) (q (q (w 0x2b342cc459f8b3e 0x2ade1ea86b69237 0x11341188395124d 0x198a226c6b70b32) (w 0x7c0b5844d11b2 0x21e4493444d8d6e 0x166435b83270736 0xdf443c846e91b3)) (q (w 0x198a1bec5990d6e 0x1adc20284170b3e 0x20cc07d81268b3f 0xd444be88d50572) (w 0xf541e5888506f2 0x1d5c14089df0b3e 0x1fb435b837d0db6 0x113446c8599003e))))) (q (q (q (q (w 0x1d641bb888486fb 0xdf62cc86b706fa 0x5ac3f687d10f81 0x1adc00f816f02da) (w 0x1922226c37d09ce 0x260a2cfc62b0ede 0x1ddc50187d10ede 0xd34208841706f2)) (q (w 0x16643f686b7080a 0x167a3b7c8d906fa 0x1b743ad8281156e 0x2adc3e8459f8fda) (w 0xcea3e0c9a30fda 0x1eac35b4833868a 0x199c0af860c92fb 0x3ec3e0862d0dea))) (q (q (w 0xde42cf897d0212 0x1adc3b78927072a 0x23642268599003e 0xde43d0444d86fa) (w 0x1adc55b864d0796 0x1b843af82810b32 0xdf61be844d0fda 0x1054493839b08ed)) (q (w 0xf4c2cc86b706fa 0xedc372437d8d6e 0xdf61be8a8e876f 0x196a226c0b91421) (w 0xd3c49a459f907a 0x10e414183b68c1b 0x21bc00b87291562 0x22121dbc7ed0da2)))) (q (q (q (w 0xdf435b8a7d066a 0x1ca43ce86d08873 0x7c2e886b68e53 0x1dbc394865a8edf) (w 0x18fc48d843910de 0x20e221cc91b0872 0x1ca60a287ed0fa2 0x1f44394881b0ca9)) (q (w 0x7c0b581450fda 0x5140b588510d6e 0x1fb43e8801f0d6e 0x195402b88d48e53) (w 0x228442888390dea 0x1eac07d83cb06f2 0x166400f86b70e52 0x1f4421c83b71236))) (q (q (w 0x26c05840578fda 0x147c3e88818876f 0x193432487ed0c96 0x1b9a02bc43900ae) (w 0x1dbc32d86d104fe 0x2814437863f140a 0x7c16e80571236 0x236a21ccab700af)) (q (w 0x1b4635b859906ee 0x246c0be89371151 0x21bc35b80fb0cb6 0x15c36888ad003e) (w 0xd1c46d44398872 0xdf435b80570872 0x1adc23b859880af 0x29ec1be443980ae)))))) (q (q (q (q (q (w 0x7c17188ab0d6e 0x15c20a843888ef 0x174400f44398d6e 0x166635b8057082a) (w 0xb7421c859f0c7d 0x10e623b8599003e 0x5b455b85cd08b1 0x1adc00f84770872)) (q (w 0x169c00fc37d00ae 0x1c8c26e874c80af 0x5540a5861286fb 0x11de14087a48873) (w 0x1cba2ccca9f0e19 0x169e33f859f82b2 0x222437085bd0ebd 0x17460a886308b9b))) (q (q (w 0x110a2d5c01f0b55 0x7c4d64443803e 0x19040b186228c27 0x289427c4631955a) (w 0x1c8c1be87128c7f 0x1d142a786da86fb 0x111600f84448cb7 0x187a2e8c14b0ba1)) (q (w 0x19ea30fc67702aa 0x19fe54e865d0296 0x1ade38684e10e5d 0x14c209bc01f026d) (w 0x7c4f846d18446 0x1c4e03485e08dcf 0x4da391c6a90605 0xdc45244729816a)))) (q (q (q (w 0x16bc2da875e8e8b 0x18cc0ad864e8e9b 0x52c33445d18ba2 0x1df600f877c8edf) (w 0x4e203cc11100f1 0x184c3174111803e 0x6943c441398e36 0xc440d6847e8f13)) (q (w 0x1e8607581108f3b 0x23723e0c5af107d 0x7c47247ed82aa 0x108c21387229033) (w 0x193c0af86148847 0x206e48e870c8e47 0x1a1241cc2dd0cfd 0x19c241ec73502b2))) (q (q (w 0x27b241fc6d302b2 0x14e452948518982 0x21f6503887c90df 0x1d6a21cc4390e45) (w 0x1b7a391c5450a96 0x228639186dd0a7e 0x22a638c84e10ea1 0x22ae38d84e10ea5)) (q (w 0xef209dc01f0275 0x7c22343bd803e 0x4f600f813c888f 0xf02220c01f0881) (w 0x7c1e143c1803e 0xefe00f83be8787 0xd9a1b2c01f06c9 0x7c1b14367803e))))) (q (q (q (q (w 0xda600f836886c7 0x118a456c01f1189 0x7c46f4463803e 0x236600f8968918b) (w 0x6da00ac01f0029 0x7c48441b7803e 0x239600f893e91bf 0x103a009c01f0025)) (q (w 0x7c47d440f803e 0x242600f891291f7 0x284a489c01f1391 0x7c47f491b803e) (w 0x1a6600f869891ff 0x2a5a48ec01f14d9 0x7c2764927803e 0x7e00f88f289db))) (q (q (w 0xf8c3de87871129 0x23cc2d7875c91e7 0x3c408848f38d82 0x27fc0e3889e926f) (w 0x11742458a3b09f6 0x117244fc4d10986 0x225444f890b10f6 0xf9c28c85150462)) (q (w 0x28641748670913f 0x1cae2d7872a85d3 0x16bc2ca893b0779 0xefa49fc3d30e56) (w 0x16bc32686e10172 0x13444ff872b0b2a 0x225449f890b1476 0x9dc1f383d30462)))) (q (q (q (w 0x24fe44f838b07c6 0x6ca4b4c3d31565 0xb920d9c20504de 0x1dec114823902de) (w 0x4a416e817882df 0x7cc11282430162 0xb8c56240b18332 0x5bc126824f0446)) (q (w 0xa2058c0b10ef6 0x9c4406806f0072 0x2c411b82e105be 0x13e424b81890366) (w 0xd2c2fa83f7066e 0x29c13b83e70692 0x11441f183d30626 0x4540214029912a))) (q (q (w 0x13e41ab807f03ea 0x10e136879e8073 0x8dc00b82e9077d 0x10c2b184970ef6) (w 0xac409f803909a2 0x22544ea802907fe 0xe2c1f3859508a2 0x227c28b80a712d2)) (q (w 0xa611883d3127e 0xefa01cc38b0779 0x884159406f8716 0x208429585af0d5e) (w 0xa42af83e304ee 0x157c1188895100a 0xba41e0407f8052 0x157c4ba807e8163))))))) (q (q (q (q (q (q (w 0xa647983dd0052 0xa203fc32f06c5 0x144c33b40298492 0xd9208ac70b0d9e) (w 0xf0209fc3f9065e 0xf6c513416f8612 0xb8c00941b38e46 0x9b640c862a846f)) (q (w 0x1c8a137c2db0025 0xe32138ca2707a6 0x88c4f784fb069e 0x4c51387230916) (w 0x1d52159c25d1326 0x16541598313927a 0x6cc32481510e2e 0x9744b882710e66))) (q (q (w 0x2d438b815104da 0x6cc324825d12e2 0x1840a7813a8367 0x9c617186c484db) (w 0xddc4aa41b38366 0x3ac09b42b3912a 0xfde49386dc8697 0xd2418141b38366)) (q (w 0x17d6261838c89a3 0x110a357c2d90db9 0x133c4ae45eb8bd6 0x242c0fb83248e17) (w 0x131626289ee83ef 0x564138c2710d05 0x206040812a8e47 0x1ef2402c9331481)))) (q (q (q (w 0x1e6c332480d87ca 0x18ac391873302be 0x23ce26e8056913f 0x52c138493d8e2e) (w 0x1c8c399838f0cca 0x1aea44fc89f127f 0x37c047495d83ba 0x1d7206fc0550246)) (q (w 0x1f1436e86f305d6 0x86405682e105ba 0xddc1a887550246 0x57c33281550d06) (w 0x236c452893f0c56 0x5141f3875b07be 0x11443918733113e 0x227c3918733028a))) (q (q (w 0x1a0c0af866501f6 0xbae49f862b02aa 0xbac324815104e1 0x14407c812284e3) (w 0x1924463872681f3 0x1cca175c3df0796 0x1c5c1758723804a 0x1d3c34188550eaa)) (q (w 0x2a8449980eb01f6 0xea440283b104e2 0x4940b4805885d7 0x26c36147c58252) (w 0x1ccc464875a8d87 0x1ddc442838d0c92 0x1d544478722913f 0xcd43c187170c2e))))) (q (q (q (q (w 0xb74520874f109a 0xc4a391c2eb04e2 0x1d3c19a87170c2e 0x163a189c59304e2) (w 0x4a416d81ef03c2 0xe8c053809b056e 0xc4c16789330206 0x1d5204dc73305d6)) (q (w 0xadc257802509e6 0x290416d86c483c3 0x1aac324409b8136 0x20144ae838b11b6) (w 0x1c9c39186830366 0xe2c55041ef8136 0x2dc4cc83bf01d6 0x5d40b9862b0c92))) (q (q (w 0x1c9c04d81ef08a2 0x1e0c39186830366 0xd244e7409b85d6 0x1a6a0f7c88507a6) (w 0x9c438b833b0c2e 0x273c1a481ef0e66 0xcd43a741ef8136 0xe341a4858f059e)) (q (w 0x1aba0f7c09b03de 0x1a0c0d9828910b6 0x9c40f0822d0c92 0x1ccc181832b0f06) (w 0x78415c88c883c3 0xe3432487330eb6 0xcd438b8777110a 0x7bc52086bb0206)))) (q (q (q (w 0x26e39182eb0136 0x27e20f0c9f91481 0x21844ab41ef8136 0x1d6c144889f0572) (w 0x22141c686490e66 0x1dca189c1b30eee 0x72c0e684fd01d2 0x47400683570f12)) (q (w 0x17e416881170236 0x67c22f81ad08fa 0x1b1418982fd098e 0xf1c1e285e5063a) (w 0xfe44b580cf07fe 0x26c0f081ef0e9e 0x93c36141e185d6 0x1140278129056e))) (q (q (w 0x2b1c49989f90752 0x1aec3a780ff059e 0x110a022c1e113b2 0x4241ff404f84e2) (w 0x6ae0d5847e81ff 0x7860f981f9011d 0x1afa0dcc1b90d09 0x1f043a6802909fe)) (q (w 0x115447741ef8f72 0xa42cb85950ea6 0xd24485893b0e96 0x1f0444a837703de) (w 0x1ee43a683d30e56 0xf4c01484ff03ba 0x1ee43e0874d112a 0x77627f81dc83df)))))) (q (q (q (q (q (w 0xfe20f7c5af03dd 0x16ec50a407f80fe 0x16ec2dc8730849f 0x162c166824e85d7) (w 0xb2e24b81ef0596 0x202a189c5bb0e59 0x94c12743c78b76 0x144a22ac1ef0e16)) (q (w 0x8cc378458b8466 0x28b41f182ea8b2f 0x1aae2da85e88d37 0x191a357c5b90d01) (w 0x16e439246bb8b72 0x1afe2dd870c8b73 0x29c021832b0ac5 0x149c3ef8515051e))) (q (q (w 0xf1c07887b28d87 0x88c17184850f62 0x1c742c684210026 0x93c1c684550ff6) (w 0x158c26784cd038e 0x1f9c17584f309f6 0x1e1c47443c783de 0x16041e347238f96)) (q (w 0xcac4d283d711ee 0x1b0c39182fd05fe 0xbac3f381ef08ba 0x1f2c3c343c78532) (w 0x7bc1e386a90c2e 0xb2a1e3c2eb0fce 0xbac3f384f30abe 0xb6416e80b08597)))) (q (q (q (w 0x1c74184871d0b2a 0xb2c266890f071a 0x7bc18983c70f6e 0x2c635f82eb0fce) (w 0xc8423e82050025 0x11542c683af0606 0x11842938a09038e 0x1e9c266838d1026)) (q (w 0x2c424583251216 0x2c617587e703de 0xb2e1d486171115 0xbac0f784ef06f6) (w 0x93a189c0b11106 0x7bc10e822111d6 0xd92127c2eb0fce 0x157c47c43c780ba))) (q (q (w 0xe1c1a7824f09ea 0x220c19380130626 0x7bc3f382eb0162 0x7bc23284f68163) (w 0x93e058844f0892 0x93c26088e709ed 0x113c1bb844903de 0xebc165424f8162)) (q (w 0x23da175c30103de 0x2c40f78885082a 0x112621386b28627 0x7bc22486170625) (w 0x2254189c0b105d6 0x109c3c3444f8162 0xc4c12781ef089e 0x45c16a43138162))))) (q (q (q (q (w 0x7bc2338866889f 0xc4c27f802905d6 0x115619580b1049e 0x1aaa232c5b50e91) (w 0x1154232848f0e16 0x2c427f8029049e 0x7bc189858f10ca 0x5e222ac24f09e6)) (q (w 0x14bc2c682d105c6 0x246440882210d56 0x236c181832b0026 0xbac22a84cf099a) (w 0xc4c27f802903de 0x1054058824f08a2 0x1142014c0b103de 0x2dc03741ef86f2))) (q (q (w 0x8dc35783e70d76 0x2c42ca83d30b72 0x54447e8029145a 0xf4c2dc82370d5e) (w 0xf7418183e70d76 0xa4058869b145a 0x2c6260850e8053 0x15a0a6c4cf0299)) (q (w 0x15ac02b424f8052 0x1ba4427865c85d7 0x15b402b43138052 0x24c418f847888ab) (w 0x11960a58658863f 0x4f609e83b906d1 0x15a1dcc2dd0cf1 0xac046450f8f2e)))) (q (q (q (w 0xee4283456b80da 0x10a442441d183a2 0xc8c2128a668773 0x160620288ac884b) (w 0xa5e2b08255052d 0x23a2b0c07d1199 0x48a2dcc05506f6 0x94c4b946798156)) (q (w 0x1aae1d485188d37 0x15a357c56700ad 0x4243df46bb8aca 0x1b0e406817c8d7f) (w 0x1092299c1990a65 0xa0c4ab442582e6 0x1c7614088d48507 0xac628882b107f9))) (q (q (w 0x5e00b82db0d71 0x1ae630c8a0d0ca5 0x111a391c7d105d9 0x15a42bf44478052) (w 0xf442d1472b8582 0x1d360a5884e8b47 0x34606880d50bcd 0x1bd206ac14b0cc1)) (q (w 0x1fbc02b47738502 0x64411547b18052 0xf9443c41938326 0x9c4468422b82fa) (w 0x20223d9c6dd0d06 0x15a3dbc195099e 0x129c38047b98a96 0x1ca253c2f505f2))))))))) (q (q (q (q (q (q (q (q (w 0x10d42f5407389de 0xf6c5118648886b 0xb7c36e82370d06 0xf022f5c6c50582) (w 0x6cc02b87b306c2 0x1c9c34186dd0182 0x8dc36282df0bd6 0x1efe20a8a408bd7)) (q (w 0x1d74215804f0e65 0xa437987f90582 0x6cc49e404f880a 0x243c3ad47c18052) (w 0x1f9e13f82810c92 0xa414085eb0eb5 0x17ae3ae82df0dba 0xa4138875d0f46))) (q (q (w 0xae43f382ec8f47 0xa4c25b834510a2 0x82c3d184c10cda 0x1c5c0148271040e) (w 0x15e2103c2df0dba 0x13044eb866d091a 0xd143f382f08f47 0x9c44db87a7041e)) (q (w 0x28f43ad47e78052 0x1f9c23a848b041a 0x9c442584b708be 0x130416f86dd0052) (w 0x27bc22f80b08fcf 0x1d6a058c66d0982 0x214415c80b10bae 0x9c43f382030cda)))) (q (q (q (w 0x81c16f86dd0052 0xc1406083c28fcf 0xe2c412847f0e4e 0xd6c1fe84b1066a) (w 0x3c43a386650c0a 0x15c15184e301d6 0x1c5c11b86830366 0xb7c36e8209039e)) (q (w 0x266c25488248fdf 0x1ecc05980eb0e4e 0x9c4030881911ba 0x1922402c2370d06) (w 0x202639380b50eee 0xc040ce8a1f04d2 0x18ac1118073041a 0x1a0c3f785eb100a))) (q (q (w 0x81c16f86dd046e 0xa43f3875d0582 0x2022039c7170366 0x18ac03088190f66) (w 0x1d1c03982fd0da2 0xb7c36e805709c6 0x8dc34182710366 0x4c38b87550052)) (q (w 0x1cc2ec805680e7 0x1bcc0d980290f82 0x81e182860a80e7 0x22ec43284210cc9) (w 0x88c10e862b001a 0x13042c986f30d8a 0x1e9c14981c9041e 0x726039874f1482))))) (q (q (q (q (w 0x4fc02e820d0d89 0x270c00683ad03da 0x1f2c4f688551382 0x13d4336825708ea) (w 0xdac38b84c10162 0x1f2c4e08692827f 0x1b143d18221043a 0x1cc3a786f3147e)) (q (w 0x272c4e0880088eb 0x4fc3e5884b1552 0x11d4058866d04ae 0x1d3c3798a3f0b3a) (w 0x1b7209fc1c900e6 0x27b416f82b90bae 0x2c4336875b1552 0x117c260859304e2))) (q (q (w 0x1cc51f874f027e 0x80c52c40b18de6 0x117c42580b103d6 0x1d3c3798a3f027e) (w 0x10dc09b40b180e6 0xaec13e813f80c6 0xbc41b2829b057a 0x7262ce859305de)) (q (w 0x5d405a88c50cc9 0x10540be8a6f0c92 0x10de1b889af0e66 0xcbc38b81c906d6) (w 0x80c16f84bb0dba 0x1c14353820f0d8a 0x8dc51b82710e7a 0x28fc3a780b10eaa)))) (q (q (q (w 0x10da23ac6f300e6 0x10de38b8a3f04e2 0x1cf438286a70391 0x28dc36282df0dba) (w 0x1bcc138823700e6 0x9f409f81108393 0xbc414d82bd0576 0x1b1416f86dd05de)) (q (w 0x9c439e87050d4e 0x1cc11b8a370b26 0x5ea09fc7170de6 0x5ee04580890066) (w 0x105421087cb0cde 0x6441d685e28bb3 0x1a4c08f802d006a 0x163c432858905aa))) (q (q (w 0x12d4259820b0bb2 0x90423a819f046e 0x1cc51f874f136a 0x16c0bd402d8de6) (w 0xd620a84210f96 0xffc4b58045021d 0x12bc1058035008b 0x90423a819f046e)) (q (w 0x1cc51f874f136a 0x22f2016c02d0de6 0x2d413f81370536 0x3429b8302806b) (w 0x5c404681c30066 0x9c410680350c92 0xf1c16f86dd147e 0x38c044400d8b3a)))))) (q (q (q (q (q (w 0x19241b2805d0116 0x164c3fc866f1446 0x26d438b84750b3a 0x10dc01684bb065e) (w 0x28fc0cf82df0dba 0x18ac3798237146e 0x1b14039874f0432 0xd60588755027e)) (q (w 0xcbc01a84210019 0x10dc4da802d0976 0x18ac36282df0dba 0x8dc51b813f0432) (w 0x1d3c0cf80b10eaa 0x11d43798073147e 0xc9c1c2400d8e2e 0x1fe451186490d86))) (q (q (w 0x67c51b85930136 0x18ac12086f3147e 0xdac19781c90432 0x2c43aa8717001a) (w 0x8dc12e82e50e9e 0xb6006888300e6 0xd603982370089 0x101420a84450e65)) (q (w 0xb94120802d006a 0x164c138823704ba 0x1bcc0398a3f0e9e 0x361fb800d06d6) (w 0x171414e85db03a9 0x18c03280bb0302 0x1c143538111026e 0x85c10982710e7a)))) (q (q (q (w 0x12b402f85e4805b 0x13c2c789d901fa 0x3ac01682b90ff2 0x117c3a78a3f0ade) (w 0x1b1416f86dd001a 0x28dc05887550e2e 0x83c3798073046e 0x163c25583fe806b)) (q (w 0x1bcc51f82b9009e 0x11600680730e9e 0x83443281a50d25 0xc741ff84b10956) (w 0xb407886650842 0x28fc2b78035008a 0x1b74006845f0e9e 0x1d5438b86c505be))) (q (q (w 0x1cc11b8a370162 0x1c9a016c20f0de6 0x9c41fe839d11a2 0x1ccc1b88444806b) (w 0x164c01a8405082a 0x17416f86dd147e 0xb4034806d0316 0x1c5c36282190c56)) (q (w 0x8dc51b80b10eaa 0x34379807304e2 0x28dc016805d0f42 0x4fc0398271046e) (w 0xb6184807e801b 0x1b9201aca9314c1 0x130437880459052 0x1084490404f8e9e))))) (q (q (q (q (w 0x16e210874f0132 0x298202fc3a91541 0x221446d800b131a 0x3ac180804f1506) (w 0x13e02f80fb146e 0x1bc202fc3ad0b11 0xc0430b8069804a 0x1ce0ac874f0dca)) (q (w 0x28dc0398a691505 0xc04027833101f6 0x1cc02f8aa080e7 0x342b68421009e) (w 0x72c06680e8809f 0xc4423e8a61039a 0x67c365845f1446 0x28dc0ef82df0346))) (q (q (w 0x46c08b80cf096e 0x22d419a87b501f6 0x1f8c0278303098e 0x164c02d82b905a6) (w 0x342b684210e9e 0xb7c51186ca809f 0x17e17e890e80b7 0xf8c35480691505)) (q (w 0x270c02f8a6102a2 0x13c17f856d0e9e 0x342b684210dca 0x1a611b8a3680bf) (w 0x3ec3e2405f80be 0x1640b8803480e7 0x2a242cd8129024a 0x2a242cd803480b3)))) (q (q (q (w 0x297c0598a98806b 0xbc372860912ca 0x56402c80eb0f6a 0xbe17e8073146e) (w 0x2a0a02cc1731149 0x108418e8059005e 0x1474006856d0e9e 0x96c12a805f0b06)) (q (w 0xbe02782ff0a76 0xd6017851d0069 0x51452f82190ef1 0xd454188a502ea) (w 0x164c544802f14c2 0x13043788421009e 0x17c006856d0e9e 0xd617e8894805f))) (q (q (w 0xd64255830914d5 0xf5c190800b019e 0x2a0c372849b0b36 0xc7429a8693006a) (w 0x13c017842105fe 0x342b6874f00be 0xedc550400b94c2 0x2c51b80fb00e6)) (q (w 0x13c17f831d05fa 0x17c2c184210e9e 0xbc487802f0a6a 0x2a0a005c04f05fa) (w 0x13c2108059008a 0x1d3c02f84c10de2 0x16a017c00d0ada 0x15b415c80130b26))))))) (q (q (q (q (q (q (w 0x16340178a61001a 0x2e034800b0842 0x216a017c66d10a1 0xf9427e404584fe) (w 0x14042df404f87be 0x20c04040598b26 0x17e44181d680b7 0x19ea034c21d0ef5)) (q (w 0x1ce525864102a2 0x1fe221892d077d 0x1df2040c3450f09 0x15a43a540838a82) (w 0xf8414a40898dda 0x66427585291476 0x1b040fb408b832a 0xa2c2958a3a8133))) (q (q (w 0x2c605181868137 0x1d3a071cab50ced 0xe4a08bc01305b6 0x18403c411f835a) (w 0x4a62c985d680f3 0x21b209fc49709f5 0xc4a0bdc2b705b6 0x166c1df4181917e)) (q (w 0xe6c45140b7816e 0x6b629686aa8347 0x19fa0e1c59b00dd 0x15bc37441c99542) (w 0x189a0e6c59f02b2 0x21620eac61b0ade 0x6b408b41d7868a 0xa042ad420b938a)))) (q (q (q (w 0xc0c1a789590a3a 0x166c2c989e90416 0x105445289271452 0x183444a4213938a) (w 0x271408b84150426 0x115c41584d28427 0x24d40d688d3069e 0x9564e281170a4e)) (q (w 0xfaa12dc16703a9 0x1da417e834514fa 0x84c12a820b022e 0x15bc330420b828a) (w 0x108410542558caa 0x2a2c4e2816104aa 0xcea105c1450426 0x64a109c05500a2))) (q (q (w 0x87c113806b00ce 0xc4109808f010e 0x2134029885f133a 0x5140e689f701f6) (w 0x108408b86a1087e 0x96c4e2816104aa 0x64c0b28a628327 0x7345378a8a839b)) (q (w 0x7360a289c50416 0x10842c7817b07fd 0x10e20bdc2cf0206 0x105435f85d102fa) (w 0x7340bd81451072 0x5f60ac873682f7 0x1a22105c59f0ace 0x149c28a42138602))))) (q (q (q (q (w 0x89e18085b2843f 0x3e212dc41d0d65 0x5d41dc40f982d2 0x9c61a98ac282d3) (w 0x20ba0c2c19f0309 0x15241e0417f82fe 0xa562a6816e8517 0x1572027c3e7009d)) (q (w 0x5c406f429d8b62 0xc4e2dd84ec81bf 0x15a04ac4e30129 0xa4177431d8b6a) (w 0x20e2d8808285df 0x1caa1a2c1551031 0xf4c2d143658b5e 0x21e41f285d0870b))) (q (q (w 0x82c0a287ab0ee2 0x5ec0e682dd1466 0x1dbc2b380d48417 0xb74519820b0206) (w 0x207a06ac1cd02f6 0x22e4f783250116 0x27820bdc26f1389 0x15bc37141cd804a)) (q (w 0x3040e1420b8e02 0x28a411b89f70387 0x164c14088a3124e 0x249c51481170b36) (w 0x149c0e18518875b 0x28a44fb83ad13d2 0x8dc0bd8927022e 0xeb617e888a8387)))) (q (q (q (w 0x101420a84430e69 0x1ebc06a8593075a 0x70a06ac11702f6 0xa0433841c384de) (w 0xee601286d2876f 0x244415743c78db6 0x10de188818a87ef 0x5c2cd85930345)) (q (w 0x68e08b89270386 0x2b1c43189e70315 0x11741ec87770f96 0xa04514839b1316) (w 0x70c00b817b0fa2 0x11162aa8117124e 0x269c1e48105086d 0x68a083c39b020e))) (q (q (w 0x16141fe41a3888a 0x13442c742a98552 0xe6c1cb8a7d075a 0x45c49381c3002e) (w 0xe6c06a87cb02f6 0x5ec49381c3002e 0x14644f482a9022e 0x5c0bd839b0f5e)) (q (w 0x68c08b89270386 0x13dc1bb82ca81ab 0x15a4374417b94de 0x2a5437441a38e6e) (w 0xaa6128877a8387 0x1bd2165c9230249 0x15a1bbc6390512 0xedc34243978a8a)))))) (q (q (q (q (q (w 0x10de3b986ca875b 0x111636d82810ead 0x115e365854f0dd9 0x7ee0c181fb1269) (w 0x185223ac2c11445 0x11d224dc6810432 0x14bc3af44758052 0x31405444ad8a56)) (q (w 0x195416486f68153 0x88403444b18fea 0x1c64271874880d3 0x12cc0f884ba896b) (w 0x127e1e8849e83e3 0x12ce36b80c10cf9 0x12ee365856d0db9 0x12c0f6800b05a9))) (q (q (w 0x22d425b858f10ca 0x45c19a84c7083a 0x70c01241ed9482 0x185c4878a830de2) (w 0x290408b81ed112a 0x2a0f6c00d0ada 0x290408b842113b2 0x7b60f688528017)) (q (w 0xfa454584f114c5 0xbf420287630c2e 0x134649c86e0896f 0x28e209cc5930271) (w 0xbfc27583810f52 0x184c3724381892a 0x164c09c85690c36 0x4e448786308273)))) (q (q (q (w 0xd41c081a305fa 0xe201ac4b7080a 0x141c28c803992be 0x158c49483d70496) (w 0x12dc4e280350a56 0xd60f6859b092a 0x4e61d788830fd5 0x166c1c0c95f0779)) (q (w 0x225c1c58507096f 0x80c0ef8a010096 0x172418184a50952 0x4e424583af00be) (w 0x1f2c01a81ed138a 0x148c1324035806a 0x12760cb869b093a 0x87c3d7824b0a71))) (q (q (w 0x206c00f870c894b 0x1d14220401f8b26 0x2e432144d38886 0x7c48383bf0dae) (w 0xe2c1f9801f87ea 0x166c0cb87fb094a 0x10a1fac41503da 0x10e3d784030146)) (q (w 0x12ac021838b003d 0xfd4437828d0556 0xf5c19585070f26 0x166c26488b707d2) (w 0x10543e581ed0a4e 0x58420288be803f 0x7c20a8a8b04aa 0x282200fc1ed1376))))) (q (q (q (q (w 0x108400f40438656 0x142421082d4803f 0x9e40c042558b0e 0x784318418187c6) (w 0x9541698181028a 0xfa419383e3065a 0x7e00f87cb080a 0x226c32e815f0c45)) (q (w 0x1f2c00f80428303 0x15a431c401f83da 0xf5c28340438c9a 0x7b4182877512be) (w 0x29fc3724255938a 0xfd62198042865b 0x68c2c983e909a5 0x7c1968035080a))) (q (q (w 0x141a252c2fd112a 0x288c060804307b6 0x19fc07884b112ca 0xb7c17184d1047a) (w 0x19a40d185930026 0x7c25286050ad2 0x68c03888448993 0x181432a8161065a)) (q (w 0xd420281a30992 0x129443c84a5003e 0x166c01c83f8803f 0xf6c283801f006b) (w 0x243c19a81ed14a2 0xe2c25b4039938a 0x7c19a8034894b 0xd64e281ed1486)))) (q (q (q (w 0x141a09fc221027d 0xe0201aca39006a 0xc0ef8381924a 0x271419a85070b36) (w 0x64402583808007 0x141c0f6859b0006 0xfe41c583ff12d6 0xd400f89c5066a)) (q (w 0x243c1ed80391472 0xd622d84b68007 0xe2c2cd89070111 0x271419a83f90073) (w 0x6a025c32d003e 0x12c22d8517125e 0xc1fc81ed0a56 0x243c19a83db0a0e))) (q (q (w 0x6a2001c01f138a 0xe2c01a801b8a56 0xbf418083ed10f6 0x7b44e28003076a) (w 0x23c44af83f4806b 0x22540d18003076a 0x12e0f689c5006a 0x12c26884a51291)) (q (w 0x7b44e2803511e2 0xe443d4035876a 0xe64e2832d112a 0x116c26589c703e1) (w 0x22541a383350072 0xe601a89c503da 0x12e05182df0485 0xff20c8c3590479)))))))) (q (q (q (q (q (q (q (w 0xe6428c80350096 0xed401c83ed0762 0x4c0f6801f0006 0x186c2b4862e806b) (w 0x166c17181908073 0x9541f181a30086 0x4c01a80030656 0x29f419a838c8007)) (q (w 0x7c0f680030a0e 0x6c0f84003938a 0x295c0c981cc8037 0x243c13b8a8b069e) (w 0x24d41f483e107ce 0xd60f68003003e 0x29541ff844f14dd 0xc2c22e8349069e))) (q (q (w 0x282419584970926 0x1dec0cd8183126a 0x7c0fd80d504a2 0xd601a81ed0006) (w 0xa343cf86a105a9 0x354128877b006a 0x7c0f6818303f6 0xba403740358006)) (q (w 0x12ac2cd884d07f2 0x7ec14682d50556 0x141c48781970306 0x24d401a84c7071a) (w 0x12e001801f03da 0xcac255889d0605 0x22540258a0914aa 0xd4263890f071a)))) (q (q (q (w 0x7c0f68003126a 0x1a6c195849c8097 0xd4260804b10de 0xc0fd89350306) (w 0x1462001c1ed003e 0x7e297825110e6 0x7c3bd853913d5 0xabc4de84b2803f)) (q (w 0xef44fd83bf077a 0x12e241829c806b 0xa7c01f81e502fd 0x261c442403f8542) (w 0x646271863c8307 0x64e37884d90ddd 0x4f20d4c2bf0cb1 0x55430c413d865e))) (q (q (w 0x3e270800e839b 0x198a0efc22104ad 0x4520f6c6810296 0x84c442411591c2) (w 0x956002888683e3 0x35212bc8970719 0xc9211cc1170472 0x1212146c9ef069e)) (q (w 0x29214ec14509ee 0x10b413542ab88b6 0x133420e858e84d7 0x21fc13a81b0855f) (w 0x11f440382050736 0xc0c186848d1022 0x1b620d8c7d5055e 0x96c30b4275937e))))) (q (q (q (q (w 0xe2c09e83f8855f 0x27bc0df844a827b 0x55434041bf92de 0x734338430b8c52) (w 0x5542128610839b 0x25440fe432b82a2 0x26041a683f883fb 0xcb6193839b070e)) (q (w 0x31e03580c70285 0x7fa0f0c1e105ad 0x7fe17882ed041e 0x10e42e8822b0cfd) (w 0xd3e26e86588693 0xd662d684e90afd 0x41c08281091321 0xb8c3634107934e))) (q (q (w 0x151434281098a8a 0x41c0a082568703 0x152c0d981090736 0x41e12e8551002e) (w 0x25ba084c28d0719 0xb92003c0070a72 0x506083829904ba 0x92c28c83c50af1)) (q (w 0x874003852b1476 0x122c08481410442 0x6cc12e8551002e 0x55444441098a96) (w 0x9441d781b08497 0x12b428c823b0ca2 0x18b42f4824b1462 0x5c1118221043a)))) (q (q (q (w 0x152c0d9825d0aa2 0x151408486850532 0x5041cd820f020e 0x6cc12e8551002e) (w 0x2941fe41078a96 0x154400b839b1322 0xa642a581b304ba 0x1e0c48f84f88213)) (q (w 0xe6c1fc87fd1116 0x116c12e8551002e 0x41c084854b0366 0x424083805e8213) (w 0x5741ed8a4e80bf 0x9743cc8551002e 0x4261eb8604820f 0x153c08383d30e59))) (q (q (w 0x9743cc8551002e 0xf4c221872c820f 0x1654084865f020e 0x101402f87990a9e) (w 0x41e12e8551002e 0xeac28d809f04a9 0x4244a2845c8213 0xe3414c854b0366)) (q (w 0x1e640838551002e 0x6cc1cd805f04ba 0x9742a880170a96 0x29f4202844080bf) (w 0xdc42ca838d066a 0x17c32d854f0e22 0x1e641cd810908ba 0x5c2a581b30532)))))) (q (q (q (q (q (w 0x153c396825d0aa2 0x1e642a8801707a6 0xb8c342410784ba 0xb6c00641098d8e) (w 0xc8c43c8a66801b 0x57612480188283 0x25720d8c02905e1 0x45c46d83d5009e)) (q (w 0x3600686c4809f 0x191a0d9c0291445 0x253a11dc63d09ba 0x192c00684fd14e2) (w 0x190c1e583d114f6 0x130c24f424987a6 0xf4c12486470462 0x18da124c3cb110a))) (q (q (w 0x80c4ad82d90b7a 0x130c22d87e103d6 0x155a125c145041e 0x14fc326851f0b52) (w 0x11bc125800d09fa 0x12041e9864b07a2 0x221426184f90426 0x21e412483cb0462)) (q (w 0x118c006421387a2 0x191c26e83d30c96 0x276a125c63d0426 0x15cc1258901078a) (w 0x9241e583d107a6 0xe1432642138426 0xac446042138426 0x1ef402b80d5054e)))) (q (q (q (w 0x18dc2a282eb001a 0x18f4270802905b2 0xf4c32582130c8a 0x1abc326424987a2) (w 0x18dc01485450492 0x13841e9864b05b2 0x92631e82130c8a 0x13841248a6300ad)) (q (w 0x15e31e82130c8a 0x151431b82df0c69 0xa41e9864b00ae 0x84e014872280af) (w 0xd92124c9b10019 0x262c006424b897a 0x6460c886428533 0xa9e30c80610d9d))) (q (q (w 0x2e632380b90db5 0x90c05180a707f9 0xb6606a841504a2 0x15a0bdc41502f5) (w 0x10541fe42eb816a 0xc8e21189c085e3 0xc521b2c7af0019 0xbac50743158922)) (q (w 0xebe303863685d7 0x321e2c0290a1d 0x88c0ec425584aa 0xf86115843887a3) (w 0xa447f43e98ba2 0x4fe09f801287db 0x18421fac02911e5 0x18ca211c61502a2))))) (q (q (q (q (w 0x108e211816302aa 0xfa216c2c11039 0xfe0dd823304f6 0xd8609d83611029) (w 0x1152220c0290f71 0x16dc36944438052 0x1aea225c6cf0db6 0xa41cb444f8052)) (q (w 0xe6e1cd800c872f 0x3222ac52b0019 0x145c006446f8a5e 0x125e28c800c8923) (w 0x118222dc45b0019 0x1434006446189fe 0x127e293800c893b 0x156a252c52d0019))) (q (q (w 0xa42ab44ad8052 0x12de01485588967 0xe8a1ccc3990019 0xe8400643a389fe) (w 0x1326288800c8743 0x32265c0290af5 0xa4176423f847e 0x134e43a800c85db)) (q (w 0x3222fc4ff08bd 0x252c00644e99172 0x13b6014896289d7 0x2362278c9350019) (w 0x89c00644f78052 0x13f64ed800c844f 0x6f2280c7750019 0x25b400641bd8052)))) (q (q (q (w 0x326064800c8a13 0x23da286c9dd0019 0x66c006450f89fe 0x33e27f80ce8337) (w 0x273a147c28f0019 0xa4472451189fe 0x145e480800c8a2b 0x3228cc9430019)) (q (w 0x2644006451b8d42 0x149e449800c8a47 0x32294c0291175 0x1f7c006452b91e2) (w 0x14be29e800c8a5b 0x3229bc90d0019 0x13fc065453b93ea 0x14f627f89de8197))) (q (q (w 0x322a6c9bb0019 0xeac00645579412 0x1566500800c8757 0x322adc9470019) (w 0x269c006455d9436 0x116627f84588acf 0x32132c2650019 0x28d40064579924a)) (q (w 0x15fe521800c8af7 0x1482013c0270019 0xa443e452189fe 0x161627f8a5c8b07) (w 0x322c3c4ff10d5 0x13fc5204593919e 0x166e53d800c8b2b 0x320c2c4ff0309))))))) (q (q (q (q (q (w 0x13fc138459f8b4a 0x96e27f825a84e3 0x322d1c4ff146d 0x29400645a5954a) (w 0x16a627f88a0814b 0x322d6c7fd0019 0x13fc22445af94fa 0x87e10f800c8893)) (q (w 0x1d3213bc2770019 0x13fc3df45b18052 0x16d6014884e8b67 0x322dbc9b30019) (w 0xa403f42b18562 0x26e04d800c80ff 0x45a045c08b0019 0x6b4006411789fe))) (q (q (w 0x7ee0fd800c835b 0x12ea2ddc5dd0019 0xa421a44bb89fe 0x2e27f800a886b) (w 0x3200fc01f0019 0x9ac006401b8036 0xaae155800c84d7 0x13a0fec1fd0019)) (q (w 0xcb4006404f89fe 0xa601481fe865b 0x320ffc4ff055d 0x1e2c378400d846a) (w 0xabe0b88802846b 0x93a27fc743049d 0x14742be45bf822e 0x172613f82ec8afb)))) (q (q (q (w 0x175e37284e10ddd 0x1bc22ecc5a9049d 0x9436745db94f2 0x178e10085d88bbb) (w 0x132a2f2c8ad0da5 0x80423145eb897a 0x1b9a306c6df0c0f 0x184625d82010b52)) (q (w 0x962309c2010dcd 0x1f24266858f0e3e 0x12ec2028613130a 0x9bc308865302c2) (w 0x9663298161115a 0x15c3e8815b05d9 0x96436983d307aa 0x9bc3658653057e))) (q (q (w 0x58417640578dc2 0xe343bb86d30fa2 0x1b2c32982bf110a 0x103c329425984de) (w 0x1832308c25900ae 0x15c30886d307a6 0x16a4221405784b2 0xfc617e83f084b3)) (q (w 0x143e44583a90a1d 0x152410085250b7d 0x149621f8057002e 0x242c36b82750911) (w 0x80436a850f04e2 0x1b6c02b80170a92 0x185a244c6cf0aaa 0x180424445bf8f0e))))) (q (q (q (q (w 0x1b54367836f0baa 0x16fc204840d0d9a 0x111c1b586db0a4a 0x5842ee84050ca6) (w 0x107406744098ca6 0x194a206c301066a 0x1862204c4091226 0x80412744898d86)) (q (w 0xfe41d480ce8a4b 0x5c2a4852487f3 0xb7417445bf80ae 0x1b4c2df84bb009e) (w 0x19c2027c0570812 0x210407585bf826e 0x56c1df838b07fa 0x105400b85490976))) (q (q (w 0x9c446d824f0c6e 0x152432982010a22 0x10243698415002e 0x11e2306c04f00ae) (w 0x157c14586d7060a 0x1b3c2c48461052a 0x183444a8271081a 0x10243698415009e)) (q (w 0x1b82027c057002e 0x5c2a4804f089e 0x1b3a027c20100ae 0x18dc123861904da) (w 0x1b7c1e983e71432 0x15e338804f0c0e 0x19c4138c2a70275 0x18640a7804f048e)))) (q (q (q (w 0x19c41e982471432 0xada14ac637009e 0x12bc20c83a3014e 0x40c4fc83851266) (w 0x2c08b8511059e 0x1b8414a85e30856 0x1162053c04f00ae 0x1b8405383e702e6)) (q (w 0x1dc202bc04f00ae 0x13c053c16b01f6 0x10142f2805780ae 0x19c402b86d302b2) (w 0x59420a86d282d7 0x122436942958c6e 0xa5415bc16102be 0x21c02880c2852b))) (q (q (w 0x108432942cf8286 0x1b0c41f4295852a 0x241433c868e8747 0x1f603e806700d6) (w 0x36603e80d90285 0x36606c811b0fa9 0x30c2e781c701d1 0x4ac07c82d105a6)) (q (w 0x36603e808501b2 0x30c0a1811d0fa9 0x1f603e80d900a2 0x3a42c681c7052d) (w 0x14408c811d0186 0x1f40468087059e 0x1b3 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(1,16711630971),(3,9187564043223227007144),(5,102265118482547),(6,1085496718316454002),(7,8633886968998272032847),(9,174),(10,8295777898883607280199393268129810),(11,14362787926),(12,1121528813467697312),(13,9187537018878160076914),(15,76472675576862014193336434),(16,1040449725516693654),(18,62128917176352),(19,86869069914142),(20,8707642418994327519264),(22,66498668206768152319230031),(23,1139543212648005808),(26,8486322015907913326674),(27,1139543212648267893),(28,1135009370343432208),(31,2474738729894763268035623556407345),(33,1135009370880303128),(34,531454995955179545),(37,545000433682014264),(39,100066028052534),(41,76472675437228434505547921),(43,123707272880182),(44,37178933583177474428526617),(45,66498631664601462463430801),(47,132499137585207),(52,1085466478256726191),(55,116006396289046),(56,508960090381475872),(57,123155906756641),(60,1622788381256230504685617648197649),(62,344402313333348075911838510790016433717302),(63,5682128652790724296726),(64,129206643695786),(65,67078330392679),(68,1135033562417815654),(69,5111783787106199814651092227203186),(73,11289920815357093109783),(74,282281462007033594558177361954),(75,1213336651434722115686641546041782171391232590902872426775642896982088),(76,1121528813870391469),(77,9187564043223428407410),(80,139104597410001),(82,124255217016946),(83,15100797085),(84,64987511238522682488291475),(88,806238351946498182),(91,553990588425560089),(92,8855256894083166822423),(97,716156463526002742),(99,5903674260600472608903),(100,139104060350578),(101,9335169526508390031475),(103,990909579994415219),(104,8855405529915917942896),(106,15704932475),(108,344402312785668546949209592712596198326326),(111,544756488992145071750031548561),(113,86871619780641),(114,114912522731674),(115,53330340937759),(124,8117283551094550700171),(127,120959836577951),(131,126451823632439),(132,16643981342),(136,17594266632206),(138,9150548930946356854834),(139,15704481907),(143,1040455772226838663),(144,56825306493165181198278796),(148,554009278647033888),(154,224307486441571),(155,17594266632214),(156,132506722214088),(157,17594266599438),(158,544726865955714034285242695694),(159,136905372598441),(160,132506251952281),(163,8855148809891132743705),(166,1139543211641249949),(174,136905372737696),(180,8301958157414907936913),(181,995395583811149878),(183,531481386717667350),(189,139104395993248),(190,1135030259721445407),(191,32040223802813787805122570),(192,123155772473377),(193,123709487816849),(194,1058470171608981619),(195,94018043199622),(196,98416089710726),(197,124804368777350),(198,1080990368768385136),(199,549916578125628597215060713394414268252194),(200,126454038650904),(201,1080992565912526906),(205,139104932782194),(207,139103993348301),(208,950361788171845811),(209,1135030263882932320),(211,8892398125847945208020),(212,85767141957691),(213,1040455772025577647),(214,139102516559986),(216,3758489632),(217,32989040074777),(219,12470530481261688553542),(220,9335137963375833579550),(222,108807788408870998656204872),(223,75264524664630714949877934),(225,1008908581313396769),(228,9335061423072889487393),(230,819742003264143393),(232,14362001441),(233,563016477834666016),(234,1053944577050763280),(235,1139526168473084104),(236,1085491219214500000),(238,1058469621853167731),(239,9335137998015349252265),(240,623984650916158647625929859208),(246,1080950782457413665),(247,1013430876665806993),(248,1085496718383653079),(251,1121528813870252205),(253,1139547609687761010),(254,129208120082546),(255,1139547061341741171),(256,12214722614),(259,109407245885471),(261,128655343706179),(265,1116992773347049504),(269,277328793864097631546246447120),(271,1139547610090717298),(275,9335133493865563725938),(277,15100747921),(279,544988886527975456),(280,132506252378321),(282,1080966175620202557),(283,159),(284,128655411290235),(285,131951596789784),(286,1135009371282956318),(287,100617327632498),(288,129207784300683),(289,837769598330101906),(290,117570471175457090184601610),(291,136904298438801),(292,1058472919313989746),(293,130300517253179),(295,8188248174),(296,139102986346675),(298,1035946121862733938),(299,136903627784346),(300,1116992770864431163),(301,1139547061341495411),(305,1139543212782420168),(306,9335174026812368273522),(309,1139527816330846322),(310,355801414670401553),(311,187),(312,6715263390865579827222),(314,8634112154473641828406),(315,76473745654662473360932978),(321,4464643554371925631001),(325,63227757641750),(326,1121528813870227632),(327,9335174030109561127026),(329,1139543212648169648),(330,1139532213973860385),(332,124259243802738),(334,8892321552004862312481),(338,1085491220019675281),(339,819734300642762767),(340,1139531664017686696),(341,1058472916428152946),(342,9335115471767922434203),(343,61963241226527355190780044),(344,1103502867535650930),(345,1139547611097522401),(346,9335137965575863779358),(347,9334872240545478221853),(357,623988277582909994478114914452),(359,34563173469656785476223921910176612406),(364,9335106467317379678331),(372,963870386419859479),(373,1013393482733314071),(374,4026990624),(375,4026925088),(376,139103322128538),(381,14794739153262386675778),(387,8670987639222433071242),(389,1080950781652107297),(391,131955691233424),(393,4501537040870077300768),(394,136904701452454),(396,132502963200081),(398,67078330433646),(399,1044962122311319761),(401,1139543212648308917),(402,1121528813870252208),(404,132506990485680),(405,8892344039765488967711),(406,1008924528057909362),(408,1139547610761756872),(409,1486246156249423882),(418,43432789852177),(419,129207717437594),(420,10604478497),(421,85214298890262),(423,85769491177500),(426,1058472916629209118),(428,309521886228307428464094838833),(429,111064097464474),(432,292187400541904257735882694678),(433,495439944778072134),(434,1139547609016713330),(435,495439944778039310),(436,495439394686681102),(443,1116994972370288697),(444,123709286916241),(446,16108044399),(447,623997044324487282064853745838),(448,136347428249630),(450,139103993340119),(454,16711868620),(455,123705595469969),(456,123705796829211),(457,127008761258150),(459,67078330368055),(460,14295916658),(461,14430134386),(463,549471593487917085),(464,14161174642),(465,76471273417120989072244769),(469,8338874179505261527154),(470,1116992773749678110),(471,55011732994509641951207453),(475,819742001720664094),(476,8264961062281769566240),(478,64877025181766),(479,64877025181718),(480,64877025083414),(481,531472590289027094),(482,1117010367546867822),(483,8855446061757975937056),(488,8892344067805116891281),(496,1013396788047192097),(500,123705662603297),(502,68727396483131),(504,136354475909272),(506,67078129066063),(507,990839750468567071),(508,120960642007155),(512,120959836307539),(517,122408351372412926619615298),(518,1139539912703975539),(519,8389402653),(529,86871620321313),(530,132506251927705),(534,563013179299782682),(535,139103053611165),(537,436896997308817433),(538,123315045737123897561071648),(539,1116994974383554617),(540,86871888756769),(541,391830761847857166),(542,1022428724232855659),(544,67077927714871),(545,64878904459323),(546,1117024661197946937),(547,6510215200),(548,9335169526510873321587),(549,8855446061760862142518),(550,4243142982560129671193),(554,136905640812658),(555,1035930181091385402),(557,129208120270962),(558,15705358563),(559,15436898419),(560,15705333875),(561,68727597850734),(562,85767141728287),(564,1139547610829119713),(565,1139544862318485692),(567,139104664068210),(570,562982392705572889),(571,4612231007312573554719),(578,123155906691105),(579,563016481593065531),(584,134155586650226),(587,134154512908402),(588,8892285521011907362985),(589,1080950781651591198),(590,134705409843314),(591,139104933027954),(594,139104664330354),(595,1053909390396850243),(596,132506923409578),(598,66528373276728),(600,138550948626493),(601,66528373276776),(602,136354877866095),(603,545000433883349048),(604,129207784546474),(605,837769594504372278),(607,62126165458976),(610,9187564045425672847533),(612,134704335839346),(613,563017031416119356),(616,1135009372893569078),(617,118211057238130),(618,9298244509318241714380),(626,14905473675745592918094),(628,124259109388402),(629,9298276030116244635762),(630,53331683303456),(631,132505379938449),(632,1139547610761887858),(635,67077591982135),(638,76171477279255118197964914),(639,128658296488054),(640,1058473471284658290),(642,837756402579128347),(643,14362820694),(644,124259109585010),(646,1062978720179503218),(647,1053963273446719603),(649,391843957598208031),(650,63229301415995),(651,74962256311735308865028210),(652,15168348274),(653,120956816351346),(656,136353804116083),(657,8338896697503398379634),(658,100063746375734),(659,1139522869333803122),(660,32438814482449),(661,1058472920388042866),(662,1139547610090455154),(663,9298276030114096889970),(664,1085494517279621265),(665,9335174029561348718773),(667,8671014676764995158130),(668,124806650757288),(669,134155586953330),(670,9298239943588489093232),(675,1080990362393010288),(678,1139547610761625714),(681,120897009716031642428686390),(683,1139547610493157490),(684,118208976740466),(685,1139547610761724018),(686,128107534303346),(688,63172277740117775260721295),(691,118207835979890),(693,62870636662092568835793031),(696,14610379820359375208506),(699,563016481593065532),(700,1058472919582457970),(701,120958829617266),(702,1103450636370542652),(703,9187537021625127215218),(704,14831853600),(705,74962256289192566078259256),(706,136354877857907),(707,136347428741198),(709,4243142982560129671199),(712,123709018054801),(713,1099007517198532722),(714,138550948356211),(715,8855274888140710928435),(716,123155906150433),(717,129207717519474),(719,124257096065138),(721,837756400364838942),(722,968374535534567538),(723,1053965468711075873),(724,136351656632435),(725,563014832191553595),(726,128657626144882),(727,120960709116018),(728,32439351369757),(729,1013431424676487283),(730,32439351377949),(731,1058473471284396146),(732,72845344589573134576918664),(733,1139531664151781490),(734,66524144861216),(735,6715326441260362973206),(736,14647012050793696149510),(737,14315123789751604543522),(738,14942159955973048975366),(739,123615100291544634567647238),(740,32989040082969),(741,1139543211708489904),(742,9298276005916719841312),(743,819754099772031030),(744,86871888822305),(745,131957100691567),(746,14942313105852063088706),(747,128655343607866),(748,1116992771334234222),(749,1080987068353953824),(750,819717261098401824),(751,3350835),(752,5829828728713110102049),(753,1116992771334234166),(754,1008906378263576608),(755,1080944184179867760),(756,1116991675178483832),(757,1067421839351775292),(760,3187027),(762,1121528814273126615),(763,66524144877606),(764,1139539913106628796),(765,1116992773615460380),(766,66527433596983),(767,8855274911783164182555),(769,391843406298734618),(770,14832697501),(772,436892596644823057),(773,47833453879327),(775,56630687973455),(779,139104396075212),(783,86871082909729),(784,116004315652127),(799,8892393607397661696032),(813,1080990366620901488),(822,1139543212648112304),(831,123155906789409),(837,131953610055734),(839,819735405792378934),(843,98967590600782),(844,64877025058838),(847,1008886590141939808),(850,129207784669323),(852,139104396075209),(859,128657893744736),(860,450657327719861500639225053215),(862,123709018079389),(865,139103321661585),(868,111611974123661),(872,1085494517279613073),(901,1139543210836074669),(905,433326771706860244160326934561),(910,66524480462880),(912,126458199982199),(916,247715573772009497),(929,15705358447),(944,9298240006267967611082),(945,139104932864221),(946,508960089509019718),(947,16108011631),(949,544997684231815238),(950,131956831797359),(952,123705796829338),(955,14430077081),(959,1085466478122352670),(960,9150666051479267770566),(961,14228791499),(964,1121523314097250473),(965,1080949679992578107),(966,126458199482487),(967,126456051982423),(968,136354878636151),(970,136351656632407),(971,136353804632183),(972,136354878374007),(973,123709890470041),(974,1040455773166362759),(976,85214298890254),(978,563003283695140895),(979,1139543212648366288),(982,1044962122311065775),(984,8855491084562996314142),(987,9335169526511208628397),(989,8855256863844382195744),(990,139103322218696),(993,1139534415011659936),(995,963870386419589150),(996,1080963972637048864),(997,16980353224),(998,1117015865104793657),(999,1117015867252465760),(1000,136351656902713),(1001,14315123807345938333762),(1003,123707273191543),(1004,1116992773750186014),(1005,131951999442974),(1006,1117015865104982112),(1010,1139543210634641553),(1012,1085494517078286505),(1014,43432789884945),(1016,126454441304094),(1017,128653464559646),(1019,128653061906456),(1023,680108418677530674),(1024,98967590625448),(1027,132505111175335),(1031,8486340030308973068315),(1033,127558852821206),(1035,1139539913106604205),(1036,355801964828868625),(1038,517946946456313882),(1040,9298244509318241452204),(1041,136351858475181),(1042,118211661627592),(1043,1116992772810154000),(1045,132505379897520),(1046,9298275992726473170974),(1048,129758144053387),(1049,128656887865482),(1050,3209999211442194341917),(1051,134702188298408),(1053,8892393607397393236000),(1054,1117015863494377505),(1055,1008906382692761633),(1057,129207784136843),(1058,1135039059975954544),(1059,8892393616199057277072),(1061,1139543212648317098),(1062,139101778206877),(1064,1139543212648104124),(1067,36876591447815424003498039),(1068,139102315430088),(1070,4464643520833666670617),(1071,76472675473257231524511897),(1074,139104060407989),(1076,1085494517749383337),(1080,123159665287320),(1083,9298240006267967455386),(1084,15101305032),(1085,129207717478605),(1088,995413729243398294),(1089,1810641),(1090,15101255884),(1092,68723436552224),(1093,128657626120396),(1094,851282596235452572),(1096,14295908506),(1098,16711950540),(1099,14094540954),(1100,15101305047),(1106,123709823721632),(1107,68727597342752),(1108,136355146301551),(1109,138554169589871),(1110,6510313504),(1111,1139544861915750605),(1112,4353900032388126859334),(1113,14362927238),(1114,139103993176218),(1118,67623992098848),(1120,139104597319868),(1121,118211594494102),(1122,265729972281516054),(1124,66526963531801),(1125,544983389170819097),(1129,139104597278893),(1131,9298244509318241820880),(1133,15101165721),(1134,355801964828901393),(1135,616566985867709923647262515232),(1136,136351656296505),(1137,9298244509318174744777),(1141,1139547610761887925),(1142,123159598211216),(1146,9150404814659709632569),(1148,1139544862318362829),(1149,68727396507755),(1153,128655075172406),(1154,6715331001493094449206),(1155,531481386717691983),(1156,66526963695648),(1157,1121528814205984976),(1159,16711778457),(1162,463918595744325646),(1163,74961702814824861019668632),(1164,8892375602350840471697),(1165,544988887400448032),(1166,117655663566870),(1167,15906521293),(1171,183),(1173,616566986052654815771297906832),(1177,120960373448861),(1179,265729972281516046),(1184,126456051916854),(1190,100067302621214),(1193,9150666051479267508390),(1194,9335174030110903369933),(1195,545000433883291704),(1197,8707921672960638042284),(1199,9298194943326745714759),(1200,98967926169768),(1202,436866758121570326),(1203,1085497266528444587),(1205,14765605011),(1210,1121528814138884321),(1211,9298240006267967209642),(1212,1013424279126278301),(1213,1044962122311000233),(1215,127008761233447),(1216,1008921229120831632),(1218,126456051982451),(1220,98416425255046),(1223,76171514199766513923891408),(1226,8892389116999019921579),(1227,8523413684433464967302),(1231,121510464561305),(1232,127007083511974),(1236,563016477834674208),(1237,810742502202261534),(1242,1139539913509036205),(1244,9298240006262598221958),(1248,1139543212648267957),(1250,138554170097787),(1251,1121523315976298665),(1253,1085496717980590253),(1254,120959836332171),(1256,1085494518957547718),(1257,1085494518957662409),(1258,132506923581645),(1259,132506990485703),(1260,129207381500043),(1265,698125016478736426),(1266,8892141388778314014750),(1268,1117021362931589240),(1271,1121528814205984944),(1273,9150404784419448447030),(1275,1053944577990287390),(1276,120959836577949),(1278,1040418382992457758),(1283,1117019163908300858),(1285,128655343706227),(1288,517946396499173398),(1291,517946396499173414),(1294,4058639521273291726862),(1295,391843957598109727),(1296,138550948356203),(1300,1053944579600900150),(1301,1080965627274182828),(1303,1053968767246000158),(1309,1121530463808970936),(1314,68723436617760),(1315,1116994974384054330),(1316,1080947480969617441),(1317,86871619936289),(1318,1117024661198004336),(1325,698111270704111638),(1330,9297870667660967288857),(1335,139103322112160),(1337,126458870489184),(1338,138553901154415),(1339,8486150853280932290575),(1344,1080990366889271354),(1346,1080966173405634672),(1347,1116994970424639603),(1349,1053965470590263392),(1350,1117024664419237999),(1352,4169428084752130891790),(1357,55616380669045303061651592),(1358,86871888371745),(1360,139102315061402),(1361,1035914782559707169),(1363,1139547059998621724),(1365,126456320352314),(1367,9335151500564874297500),(1369,1121528813870399702),(1374,128657626120331),(1375,4243016880121228550169),(1381,88519075127344)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11f436d8a910dad 0x1ddc45984fb002e 0x71c0e081cb00aa 0x2ac54d85cf0246) (w 0x2414347805310be 0x19c03586cf0186 0x1b4c03e80d900ba 0x217c2e7405d8d86)) (q (w 0xac018890500a6 0xa540a283a300ba 0x14c15b865280a7 0x18dc0ad865280a7) (w 0x29c369405d80a6 0x174029863702ca 0x1740a8867080bb 0x734029c0530c6e))) (q (q (w 0xf7c3c1884c80bb 0x58c369863708a2 0xa540a2805d02ce 0x194a02ec0530c32) (w 0x14c30c805d02be 0x17607f84d080a7 0x18640ad822b0c6d 0x194c0b086d302be)) (q (w 0x3a4061883e80fb 0x20fa07fc14501b3 0x236c07f8119059e 0x514043805500a2) (w 0x31c41f40ff80fa 0x51408c80ab0d1e 0x51406c807d00a2 0xd4446d807d00a2)))) (q (q (q (w 0x20fc07c80c2818f 0x1f40a280e91106 0x7cc16e82d681b3 0x514441812681f3) (w 0x20fc07c80fb00fa 0x2141c780d9015a 0x14c0a280ff018e 0x1ac34740ad80fa)) (q (w 0x5a446d406b80ce 0x30c347809d107e 0x514074801d00fa 0x5ac26940c3815a) (w 0x12402380d70246 0x30c004806700a2 0x1f40a280e9003a 0xe3c41f401d815a))) (q (q (w 0x2ac035807d008f 0x7603e80ad003a 0x21404384ef1455 0x1ac07b82ae8093) (w 0x208c41f82e30092 0xf3c1ed877700aa 0x38403e814507aa 0x94c0f04051803a)) (q (w 0x3dc0a181210ac2 0x11c07080dd05ba 0x7403e8053028a 0x71c12985ce808f) (w 0x10a4411808f0256 0x1f40a2824706f2 0x7cc02d40678602 0x21404380491106))))) (q (q (q (q (w 0x19c41f82e300d6 0x1f40a28301008e 0x93a00ec01d01c2 0x1e5c16e804789a2) (w 0x12646d890f107e 0x1441008053003a 0x7402a8048803b 0x144100807d00a6)) (q (w 0x2ac3028122803b 0x51441f806b120a 0x1ec015803300fa 0xce03e838f003a) (w 0x236a024c38f00f9 0x36c0a1405180aa 0x1f40a2883f120a 0x124019801d0056))) (q (q (w 0x1b3c02e83f4803b 0x1b6c1ef87d70f06 0x59c369842508a2 0x1f40298145039a) (w 0x1b4a019c01d0c32 0x186403e81670f36 0x19c200ec033003a 0x7431b8151014e)) (q (w 0x594369403380fa 0x7600e86370066 0xde41d488831265 0x1262d586e08067) (w 0x14e36586db0402 0x14c13582b90425 0x741c183790066 0x60c1238797071e)))) (q (q (q (w 0xce0ba86bd00ae 0x5c00e843b0ce1 0x1844a686b080a7 0x221419a85ae80b7) (w 0x225a02ec05700a6 0x74442839b0f42 0xe2c445406780ae 0x5c1f788cb05fa)) (q (w 0x18dc02e85ad00ce 0x19c402b84170dbe 0xcc30c805b014e 0x138c127405b8d9e) (w 0xbe15c802e80bb 0xf9c1e982e91031 0x19c40198619003a 0x16a033c6cf014e))) (q (q (w 0x237202dc06707aa 0x1864367801d0722 0x19e05386710066 0x19c0b980530c6d) (w 0x19c401982a7076a 0x16c00b4033814e 0x17c52340338066 0x15340f985ca80a7)) (q (w 0x1f34014405b83f6 0x7d40c088ad04ba 0x6540cc822512c2 0x10542108405099e) (w 0xa63e584cf0652 0x13bc4c085af07d5 0x7cc194870b0462 0x133c06480290b1e)))))) (q (q (q (q (q (w 0x93a014c4cf00b6 0x220c279405b8006 0x19e26787cb092a 0x1002035c55f09e9) (w 0x7cc035407b81d6 0x133c033858f11a6 0x5840bd86e880cf 0x195421b82ed028a)) (q (w 0x4bc17182b480d7 0x20740f982ed1422 0xa403380cb0572 0x17ec078810880fb) (w 0x2074009807d0502 0x32c16982b904ba 0x12da03ec02900ce 0x1f403540858a3a))) (q (q (w 0xb4c16682b904ba 0x19e01480670196 0x1ba2035c4e1049d 0x274203ec65502c2) (w 0xa04508408f93ae 0x2b614084b6814f 0x2682061c4210cfd 0xbc40e440c78642)) (q (w 0x29404f85668197 0x225a052c5230532 0x13ac209891f055a 0xa641cd83d3110a) (w 0xac429d40d78a32 0x179206cc0a50532 0x1014052801d01ae 0xb6c35840d781b2)))) (q (q (q (w 0x1b6c30b804681b3 0xe34276879906e2 0x11742cd83350da6 0x741e483110d9e) (w 0x8042d780d70736 0x34c2df404781b2 0x3ac00e80470166 0x112a023c39b07fa)) (q (w 0xed42aa83d30aa6 0xf543e885b481a7 0x1b6c06980250da6 0x18c032800109e6) (w 0x28a450e846708e6 0x247c19a86cf062e 0x8041d887830606 0x194c24b83050642))) (q (q (w 0x28c36586710792 0x15ec082809d0a36 0x134023868f0122 0x1a342d783fd065e) (w 0x35c1cd801d0d9a 0x7444c85e48003 0x194a000c001080a 0x8ac35c4047918a)) (q (w 0x1c2048c01d0066 0xf42f783330682 0x1a343b28367002a 0x1374251801d0d9a) (w 0x17c40db401586e2 0x4006403d8fa6 0x8bc1b6803c81a7 0x1b3436a86df1212))))) (q (q (q (q (w 0xf60008017003a 0xdac1bd82a706cd 0x114c236848109e6 0x35e27189d50986) (w 0xf445683a7120d 0x243c0008017003a 0x1c8409682e901ae 0x5436d80d30dae)) (q (w 0x560008017017a 0xf626086a90ab5 0x1b2c00a80910da5 0x56000812d05d2) (w 0x12626e80490d95 0x99428b83e50771 0xba400e86db0092 0xc2436b83bb025a))) (q (q (w 0x541828001002e 0x144e589968093 0x14242c983ab106e 0x275424683030732) (w 0x92428081c50092 0xc1418486d708b6 0x160008017002a 0xc6c2ea86010379)) (q (w 0x111c1a184070966 0x1b7c2d489f3115a 0x1b3436a846706fe 0x15cc02b86d3003a) (w 0x111a00ac4610db6 0xe3400b404986d6 0x80412785490b52 0x1b3c30b87ba8123)))) (q (q (q (w 0x24408b85650dc2 0x24602b86d3003a 0x45c081833506b5 0x24417e804f0976) (w 0x1492069c5e3017b 0x1b6c266890b130a 0x2f402b86d306e2 0x34c367836b0122)) (q (w 0x1b4c00e84470dc2 0x742ee40d780ae 0x9d206cc0570da6 0x24422989d5002a) (w 0x36e06c86db01ae 0x1b6400a80970dad 0x180406d80d30aaa 0xdbc17d85f30816))) (q (q (w 0x1b5422380d90d9e 0x80400e88ad080e 0x35c02b86d3017a 0x25e3668091067a) (w 0x25c19a84c306ad 0x1b3c1b9861900aa 0x10141b580d90db6 0x13c00e88ad088e)) (q (w 0x25e04880570da6 0x5426180491215 0x15c369801d0db6 0x261406980d70122) (w 0x1b4c00e85dd012e 0x88c146401580ae 0xdcc36d8619012f 0x1a3a069c6cf06e2))))))) (q (q (q (q (q (q (w 0x37c2b580fd0202 0x1b6c30c822302e2 0x22b4202802506e6 0x1b3c00e844706d6) (w 0x111a027c015009e 0x74048801501a6 0x93c4c280570da6 0xfc200ac0bd0402)) (q (w 0x1b4c00a8091009e 0x1374378401580ae 0x741e386ce809f 0x88400786968123) (w 0x1364127400f86fa 0x34e26d824e817b 0xc4a06bc4df049d 0x137422140d98502))) (q (q (w 0x3762f0869e81b7 0x115a06fc9c5049d 0x2c12740e1820e 0xc0419a80ce81d3) (w 0x3de1a688d6819f 0x5a07cc05f049d 0x30448e40ff89ee 0x30434c41038df6)) (q (w 0xd8c18c84a6820f 0xbd417982db0416 0x1c1a08cc4e10946 0x1dc25e85bd1216) (w 0xda41b184a706d6 0x138425182f505e6 0x35411c806880ef 0x88c30e80770416)))) (q (q (q (w 0x1a62518119041e 0x4a03bc2dd0ce9 0x19d2034c6f900d2 0x3f4092411985c6) (w 0x5d41e8411b8c0a 0x9b430e411d8706 0x109431d82eb023a 0xb6c49b86e2823b)) (q (w 0x6ca030c0610292 0x5dc384863b0592 0xe0c11181d90526 0x47432b80610c3a) (w 0x41a030c0690e02 0x116c05241078aa2 0x15a442b811d85b6 0x17c12e82f705f2))) (q (q (w 0x1a438082db0dc6 0x20406383868243 0x242c1118203040a 0xba040c4c113de) (w 0xa040d8871d041e 0x10bc01b80ac805f 0x130427a866d0902 0x2040178706806f)) (q (w 0x1a438081210e12 0x41c37d408180c2 0x18437e81590102 0x20616d86e280c3) (w 0x215a030c0610df1 0x2b617b82f90ada 0x7f2030c0610d69 0x48622d810793aa))))) (q (q (q (q (w 0x13a203bc06100ed 0x14bc18182430146 0x256c0cc806713aa 0x116c12e808f037e) (w 0x1a438082e300ee 0x7f203bc0610cea 0x1a438080770986 0x1a42a580ac80d3)) (q (w 0xbdc17983bc80d3 0x1a416e86e280ef 0xa72030c0610cea 0x3243d3842109de) (w 0x1c1c38484c1005e 0x16c400185690cae 0x18437f854f049e 0xb6c17186e30cea))) (q (q (w 0x1a427186f880d3 0x1a603086ff0902 0xbcc03488b10df1 0x18437f854f05f2) (w 0x1bfc2a780ac80d3 0x1a6040806100d2 0x212047c0ad0dc5 0x1a435a40858902)) (q (w 0x9841ed891c80d3 0x9fc383863b08e2 0x153c17c82f30502 0x1be427180610dfe) (w 0x1a603480610dfe 0x35c056c2db0415 0x1c0403086ff0a9e 0x1be2030c6b500d2)))) (q (q (q (w 0x1c0c17a82f30eca 0x35e3b5870680d3 0x1de37d855100ed 0x35a093c2db0d69) (w 0x40c08c40d78006 0x1c0c06986fe8207 0xbe417980d700c2 0x49c03087030dfe)) (q (w 0x1ad42b6808081a7 0xb6c05280768103 0x2b435a825d08b6 0x1de35a80d30102) (w 0x23a040c0bd0e01 0x294081408f824e 0x34c04782db08b6 0x1dc040825d0d6a))) (q (q (w 0x1a203bc0610e06 0xf4c37e406180c2 0x154438386fb00c2 0x1b32030c0770a8a) (w 0x1432030c06105be 0x18435a40698496 0x654250853680c3 0x13bc27c407789ae)) (q (w 0x23e1ca88908103 0x43a056c3d50c99 0x18ba069c3ff12d6 0x54c0a787370306) (w 0x124206bc68714ca 0x35422d85b7010a 0x99c134822d033a 0x21644e240858a8a)))))) (q (q (q (q (q (w 0xc440c4810d009a 0x159c46183c90146 0x7f2026c0d50736 0x43622d8103833e) (w 0x43e188839b0791 0x1b6c3ab81d30de1 0x2c414c41198eb2 0x7f425c85590ace)) (q (w 0x93a058c45b021e 0xc4412441278f32 0xbb2011c10f0046 0x51c394410f846a) (w 0x180c392412b8d02 0x4141cf8680825f 0x8cc54280fd0cc6 0x50e36d810b0de2))) (q (q (w 0x42c54287670881 0x9520a3c9270db6 0x1a04075812f013a 0x51c49386db020a) (w 0x27608280fd03da 0x4dc087825f0541 0xaac06a82350de2 0x4c16f81430db6)) (q (w 0x1a0408580a301d6 0x41407e81ed013a 0x100c22d833a813b 0x241d0859f112e) (w 0x34401040a3813a 0x28c2a48725073a 0x28e04e80090db6 0x293439283a104ad)))) (q (q (q (w 0x28c12e85510a96 0x151c2d240a3813a 0x28c04e818d0cb6 0x1d5c14187308147) (w 0x1cc2082c3d71132 0x414181410b882e 0x191c24b851d0766 0x28c2b380c5013e)) (q (w 0xe8404e83fd112e 0x28c05c807e813f 0x1b6c04f8725013a 0x27444b8731121e) (w 0x27444b88950742 0x225c44a40b98742 0x2922087c3a1013a 0x225c0878731121e))) (q (q (w 0x2e605c83a1013a 0x43e33181ed1189 0x105c33181ed1069 0x1d62097c6810de2) (w 0x1c7411a82c11542 0x1a04097873102b2 0x1bc41d0809d07fa 0x8dc3ab809f0e4a)) (q (w 0x125c160857c813f 0x4be3ac83a1047e 0x27e36d80b9013d 0x2e63788845025d) (w 0x2e420a88ad0e61 0x27c04e83fd080a 0x56408540b98742 0x2e417086810692))))) (q (q (q (q (w 0xe8404e83fd013e 0x28c127409f84de 0x43c34040b9950a 0x43e0ac86808217) (w 0x2afa097c53d0ead 0x17fc095414384fe 0x51e06288808257 0x2e604f826f0171)) (q (w 0x7e402886c907fd 0x5cc20b81250246 0x1bc404e810b0156 0x8cc022405184de) (w 0x14432386db008b 0x28c49386db0182 0x1a0404f826f0de2 0xd7c22340518e4a))) (q (q (w 0x3040ac81238276 0x1cc439286810e2a 0x1b6a028c0b900a2 0x412028c051124e) (w 0x2a8430283d7025e 0x34432386db0256 0xff444b8021028e 0x1441ce80b90ece)) (q (w 0x27c051809d0012 0x1bc2004c23704de 0x1842e0402188ea 0x27603085c480a3) (w 0x252051c0610b8d 0x184122409580c2 0x18603084348173 0x382049c09304d1)))) (q (q (q (w 0x97402940d184ba 0x3860ab881880a7 0x36201ac78f0069 0x1f643d840d98a86) (w 0x12141958438820b 0x4be2c2824e8257 0x51e09d835d0781 0x2b20a4c39b07f9)) (q (w 0x5f434340ad81ae 0x99a056c0ad01af 0x53e14084ad0a06 0x93a0a0c16d0281) (w 0x1f6c12741538f22 0x56e3f8824e82af 0x14120afcaab049d 0x191a0b0c80f09c6))) (q (q (w 0x5640a88731071e 0x58e34081ed0616 0x1c4a0b2c45b0755 0x564339416780da) (w 0x5ae0ac868682d3 0x2341068995063d 0x5b624781a50442 0x182c33584630129)) (q (w 0x742cc830909c6 0xe9404682df06d6 0x185c0b5890f107a 0x12140188a9d0b72) (w 0x8840a28a4b087e 0x46c16d82d6811b 0x59c17f8195032e 0xc42dc80af0c2e)))))))) (q (q (q (q (q (q (q (w 0x292c2428221153a 0x2a8a04ac43f028a 0x74404a816d011a 0x10fc2428031028a) (w 0x23652583cf1496 0x16e404684ef0931 0x12145258a9d0062 0xc621f81450442)) (q (w 0x1b6a046c1db1061 0x137438d40958b2e 0x8cc42e40af8eb2 0x1bd414186388237) (w 0x196032813a82cf 0x4ee37a84630ded 0x1dda0b5c381049d 0x247c3bb416d8bf2))) (q (q (w 0x34412741718736 0x136058804c82e7 0xd240a289791109 0xf640394177846e) (w 0x1b4009417d8c0a 0x5143bb8055010e 0x1cc242802b0cfe 0x1cb2015c23702ee)) (q (w 0x5a437440559546 0x21e0c1842280db 0xdf412741698ba2 0xf5411b816882ef) (w 0xf3c3c189f882d3 0x1cc33f802b1106 0x3a20c0c23702d2 0x13740c085af0a7e)))) (q (q (q (w 0x13bc3c1859902c6 0x220c1ed83cf107a 0x5a4039867f090a 0xfea015c2370056) (w 0x3720b1c39d01fa 0x19fc0158163139a 0x2b20b4c67f02fa 0x19fc1ce80fd0196)) (q (w 0x32e19b8776815b 0x1cc01580ad01ba 0x32c03940ad82d2 0x49412682ca8197) (w 0x2ac1ce80a9133e 0xac0a280cb01ba 0x2a62b9867f00e6 0x2a408080fd01b9))) (q (q (w 0xac33f8169015a 0xac04383d50057 0xae11b802b07d2 0x21e32a814b0ce5) (w 0x4a054c0c504a9 0x15b404340ab8446 0x9bc01540878016 0x209c0aa83ac8057)) (q (w 0x62c00580a4815b 0x32e11b85a6818b 0x3f602885ed0665 0x255a03fc0eb00fd) (w 0x152402d41258a3e 0x5f63c4801282d3 0xc720c0c4210cb9 0x111a0c6c0170f2a))))) (q (q (q (q (w 0x2141274147828e 0x9e013824e832f 0xfa0a7c14f077d 0x666508803f85ce) (w 0x4520d2c5a106c1 0x8cc00b80c10246 0x259403d83be822b 0x6660cc888880f7)) (q (w 0x53a0dbc9c11355 0x2a04127414f8182 0x1d2426f8750837b 0x20e0418680837f) (w 0x70636d84db0dad 0x1d4a0e2c0c1032d 0x23ea0e4c75909b2 0x1cc439b872f0aa2))) (q (q (w 0x138c36b41cb8da6 0x11bc168846a839b 0x240c0e985d683b3 0x1436741db9152) (w 0xdcc22340058182 0x7b6060861903c3 0x7420f9c1d31155 0x74c39b41f589ee)) (q (w 0x1d7a0fcc7350da6 0x1bda0fec6df085a 0x112430b4125824a 0x12602488688417) (w 0x2cc06080b10a0d 0x1b3c0e9871a841b 0x14e2109c6e50e32 0x1a5a0a6c14d0b76)))) (q (q (q (w 0x3e2dd800f0092 0x18fa024c22110d1 0x8be28f82c10bd6 0x38c2cc842508c9) (w 0xfd43784235825a 0x238418942398dca 0x4d609a850a847f 0x91600e87cd0b15)) (q (w 0x362124c193049d 0x49206cc507010a 0x1ba421b86f50b52 0x249c37a86cb005e) (w 0x14a455389c0824b 0x194a125c62d0bd2 0xafc2c78421005e 0x272129c4c10572))) (q (q (w 0x94c1774255817e 0x249c0ef821d0496 0x1304423820f024a 0x95210ec01304b6) (w 0x15b401f424b81e6 0x1cfc36f875f0f4a 0x27407a860884ab 0x99c05d80bf031e)) (q (w 0x8cc1408211042a 0x1b8435687410c5e 0x5204ec56d08ce 0x16a404e8477124e) (w 0x49410e85cd04aa 0x92a04ec4a3124e 0x10b450884e501ea 0x1b3c470871b049e)))))) (q (q (q (q (q (w 0x128c233809d0d2a 0x15b449385a909ce 0x8740fc821d024a 0xfa04ec927024a) (w 0x22243d2856d0946 0x2ee36f875f0e7e 0x6ec10d81e90995 0x147c4538889148a)) (q (w 0x1b5434686e10582 0x6d450b40bf8ada 0x139c15e82bb0436 0x1d04356828100ea) (w 0xa043d285bd0e3a 0x4940ff80bb017e 0x139c493809d00ea 0x249c09281ff03f2))) (q (q (w 0x276089807080eb 0x259405c80630221 0xb0c10b85c3013a 0x18e38e81b1058e) (w 0x93a04ec0750bb5 0xfd43ab40b98b2a 0x4d205dc5a90ada 0xe2c2f380110146)) (q (w 0x17fc550842113b2 0x15b4251812d01d6 0x5b2004c0090d46 0x1e2c32385070842) (w 0x207408d86030572 0x16a404a86db0012 0x16a406d84670176 0x2604e8075124e)))) (q (q (q (w 0x161c00982df047d 0x15b403a80090e2a 0x26a43ac4009813a 0x16a406d80bb088a) (w 0x2404e8075124e 0x4c16f8212812b 0x110a004c009012a 0x1cd438684dd0a7e)) (q (w 0x1d404e80090e62 0x51a03ac1210013 0x29428380050f2e 0x256004845b124e) (w 0x1f34106808507e9 0x1cc449387dd0da6 0x2404a873500ea 0x16dc421855c80eb))) (q (q (w 0x8c14c82731312 0x362011c45b0162 0x1b3c47080a5041a 0x1c340908715124e) (w 0x2422d80750e32 0x69c4b384a88013 0xf2c11881f1110a 0x1094333407585ca)) (q (w 0x3040a188c50c96 0x21628386f50dbe 0x1b2a04ac4b10e39 0x21428385a9029e) (w 0x24096892700ea 0x194c2fd858a810b 0x3c440e8014813b 0x162a04ec4b1013a))))) (q (q (q (q (w 0x27421280570fa2 0x1d4283808503fe 0x1d6493812d0012 0x21638c80bb0de9) (w 0x1bc426e83850275 0x27603a80090dca 0xa0450883d505d5 0x21404e800900ae)) (q (w 0x217204ec92700ea 0x1b0c31c831d00b2 0x3041a2861b0172 0x1b9437886cb09ba) (w 0x30405340598b52 0x274283805900ae 0x244938075010a 0x164011800c80b3))) (q (q (w 0x1d841f984fc80eb 0x256a042c45b0822 0xe4c4a98077032a 0xc1c4dc8335035e) (w 0xb7c22d859f0046 0x43404286a50047 0x16422d800900ea 0xe64155816480eb)) (q (w 0x3203bc45b09d2 0x12c2042c45b014a 0x186c1bc871d0b22 0x1b9437a86cb068a) (w 0x1d7c2b483f4813b 0x1c7402340a38eae 0x65a023c0a30962 0x137408c40a78502)))) (q (q (q (w 0x28c0238033014e 0x1dc042810d013a 0x2943cb8507000a 0x2402c807508b6) (w 0x16403a810d0426 0x74449382448013 0x4b40ac802b00da 0xfcc03440478012)) (q (w 0x106c21084fd01ae 0x8a02cc67f080a 0x1e02011c45b0206 0xf0c18282e5023e) (w 0x8c00281650716 0x276428d869f001a 0x19fc03681d100b2 0xac0ac87cf025a))) (q (q (w 0x36023845b0012 0x51409682a50255 0x16626e80e8808f 0xac290861f0616) (w 0x38c02c864680d3 0x11c0a88069071e 0x148409683e9082e 0x16600680090056)) (q (w 0xf0c182897f143d 0x1e5c00e845b015a 0xe2c01581d1000a 0x2764023802302ca) (w 0x341f484170a36 0x7bc02c812d0012 0x27640a2802300ee 0x341f48417008e))))))) (q (q (q (q (q (q (w 0x2602c812d0012 0x3620288ad0dd1 0x1ba437883711235 0x4a011c6e50dea) (w 0x166290830d0356 0x1a648181150d6d 0x1b8203ac12d04b2 0x3c440e81fd0aee)) (q (w 0x1f2c25882ed0bf6 0x1184006807513a6 0x3649384050012 0x341be84430045) (w 0x101400489270b52 0x12343d68012801b 0x175c09d402388c2 0x1d4034824e80eb))) (q (q (w 0x4b44e980230a42 0x8e004811708c2 0xdf4127846100b1 0x8c1be85d9022e) (w 0x45c00684210c0a 0x121c39b400d8012 0x20f433f81590842 0x4b4202800d00da)) (q (w 0x96c412888a801b 0x1762011c46113a6 0x1660048117124e 0x22aa034c12d0229) (w 0xa0403480230f4a 0x1adc2eb89271206 0x2402c837d1152 0x3a433f400d801a)))) (q (q (q (w 0x13840158521025a 0x4b400685a70b32 0x13643ab400d8012 0x14c12740698ea2) (w 0x22a449386df13d2 0x9439a40758012 0x20f403a87570e32 0x1fa40a64075825a)) (q (w 0xa62042c42105ca 0x146c55e81890316 0x222a04ec39b0842 0x1f9429880a38f96) (w 0x16f40f0820f0c36 0x2b6365839b0dca 0x6d42ef80930bed 0xb140f3821b00c2))) (q (q (w 0x1bdc2de80e703c2 0x1a4437584e7015a 0x141a030c6cb0dca 0x10dc5238061038a) (w 0x1d400485d70d96 0x1982030c00d124e 0x24e27082810b6a 0x29404e83110109)) (q (w 0x1ddc0eb883a810b 0x18f405981711186 0x14140d481b3026e 0x276140839b025a) (w 0x354026822d0ffd 0x274049804d872e 0xa042a2812d010a 0xe5c00040858002))))) (q (q (q (q (w 0x404289c503e6 0x249c030818d010b 0x24e00680750012 0x28a404ec0c1014d) (w 0x2143cb85070126 0x24006807500c2 0x10840074093924e 0xa42d881a50cb2)) (q (w 0x24c48182810182 0x249c03080850a0e 0x3e03a8009001a 0x244e289270789) (w 0x24e0ed88aa8053 0x184042800f0052 0x249c03a800d0012 0x3e493812d05ca))) (q (q (w 0x2a2c35b87dd049d 0x3e4938009001e 0x42a282810099 0x1e5c04e80908053) (w 0x1d400680290a0e 0x24007837d124e 0x1e5c2b7806a801b 0xac03685a70b32)) (q (w 0x240968927001a 0x3e03f8136801b 0xa602980010f2d 0x1634267846f11e9) (w 0x23e4181404d8b1e 0xaa447a81ad08de 0x1f2c024804d0e16 0x22b420283f6809b)))) (q (q (q (w 0x1b443f280a280c3 0x21e2035c2e50446 0x404419407591c6 0x105c228877107f2) (w 0x34004812d0692 0x1d203fc02b028a 0x1d6004800d082a 0x216454871d1205)) (q (w 0x2412d80230a1d 0x21402c402380ea 0x249c00480230962 0x93c50885d68047) (w 0x15c21287d105d6 0x2408b800d0046 0x16a40bb89270b52 0x8e4938009022e))) (q (q (w 0x20ac1818205018d 0x20ec38585e880af 0x133402688650b1e 0x8c4024805705fa) (w 0x37c026c4150b5a 0x24493802905ca 0x24c0968023001a 0x3400482e5009a)) (q (w 0xa60968023124e 0x3ac09b87d705d5 0x1e5c00088990292 0x8e0118927001a) (w 0x34026c2d9049d 0x24014837d124e 0xdf401180df0046 0x722011c0090052)))))) (q (q (q (q (q (w 0x8a014c06903a6 0x18843e1405780fe 0xdf406f4059844e 0xd2420b804700b2) (w 0x743cb8057025a 0x8c0a2802b03a2 0x360048927001a 0x8e006858509fd)) (q (w 0x4ba02bc1ff022e 0x16140de4059801a 0x1614543824e80eb 0x1b2c21b806280ff) (w 0x93c0058655124e 0x1bac03f85850dca 0x3402b86f10d22 0x18e00685850886))) (q (q (w 0x161403184430dd1 0x15c0068767001a 0x18e301850680af 0x1fe02b859500b1) (w 0xb04271871d0dad 0x29d425a89270426 0x15c006807f1556 0x82c0df824e80af)) (q (w 0x3454380570b0a 0x2a34127407f8ebe 0x342c28a8700fe 0x197c212864280ff) (w 0x2461058056810b 0x1b82049c2eb1421 0x109437b809305be 0x24e212864d0512)))) (q (q (q (w 0x3c440e89270dc1 0x4c04984b10cd2 0x15c03f80910dee 0xb7c0e040238046) (w 0x8c3b3805880ff 0x1edc16a4023801a 0x1aa41918851111a 0x15b41bb85828123)) (q (w 0x16542d9858d0a3a 0x86403c87ec8127 0x24c361861b06ea 0x1b9400586550572) (w 0x1e6542856d0b2a 0x1e41768927086d 0x15b400585950122 0x15c0068023022e))) (q (q (w 0x2c2b280588017 0x8c00684b48047 0x1e60068aaa80b3 0xa240c840938046) (w 0x1594117409d9352 0x794387817e8147 0x4441518a770076 0x28c1c1812d02c2)) (q (w 0xb0425185651112 0x15c00580230126 0x1641438285001a 0x24c04e84251352) (w 0x15c006802300b2 0x1d0c011403b8016 0x16aa01dc00d0076 0x161437a8757151a))))) (q (q (q (q (w 0x1662b2807480af 0x1db402b828100fd 0x15c02c80231352 0x2e006800b0076) (w 0x8e0068a07049d 0x5d41bc88a5122d 0xee21586c30306 0x199c210814902a5)) (q (w 0x15e07880eb0ebe 0xe6c3a58aa1101d 0x166075878d0a82 0x93a03ac4150301) (w 0x4b4011805700b2 0x142011c00b001a 0x128c2b886e500ca 0x3b449380a508ba))) (q (q (w 0x2a84059865501de 0x1a44075839b0ace 0x13241fe40518dee 0x22b415c84050b1a) (w 0x15e017871d01aa 0x1ba416c88b50c2d 0x15e36586f500ae 0x2dc29383e50c71)) (q (w 0xbc416c838b116a 0x1bc424185fd0dd2 0x141c49386cb00ae 0x1bd437b86ed00a2) (w 0x8c075800b001a 0x15e2fd88bc80a3 0x1663af812909a1 0x5241c580350a0d)))) (q (q (q (w 0x15c02c84211542 0x144078829b124e 0x3409680eb0046 0x1b0c31240238016) (w 0x1c3201ac72d0c86 0x15e398805187ea 0x1660068927024d 0xcd425580c90605)) (q (w 0x4dc05988c310b2 0x4da032c39b014a 0x8c0328507000a 0x18a002c00b124e) (w 0x19622e8a29014a 0x1cdc19a85810b5d 0x141c32683d50eee 0x1b8409b80c1016a))) (q (q (w 0x1644938065000a 0x16005800d0046 0xda419f804101f9 0x2a40624023922a) (w 0x15d44644041819a 0x93c020804302ce 0x1e642b986e90862 0x252020c6cb0dea)) (q (w 0xce40478041082e 0x134c0a4889708ba 0x341cd80a50ace 0x1bd400580050ae6) (w 0x10607589270d96 0x141c060800f0dd1 0xe2c4af83c2801f 0x254060841707fa))))))))) (q (q (q (q (q (q (q (w 0x104283800f049e 0x1e64002857301d6 0x249c365800d0dea 0x1952020c137001f) (w 0xcd420785af083e 0x18e41ea87770dd2 0x29422e8041016a 0x1b2c002800b001a)) (q (w 0x1b2c0078063124e 0x249c3cc83ed124e 0x1e4002c00d000a 0xa040e688e08017) (w 0x3c12982ec801f 0x2c25a8743124e 0x143b3800d000a 0x140068a75001a))) (q (q (w 0xb7c0078a448083 0x140058041096a 0x212002c013001a 0x52c3b3823509c6) (w 0x3cc011400b82a2 0xac0e883090262 0x4b40b78054801f 0x742011c02b03a2)) (q (w 0x4cc307802b027a 0x3c011802b03a2 0x15401587910e1a 0x44374856f0d3a) (w 0x1d428d89d901ba 0x68c54583490296 0x5640968059010e 0x222007c00d000a)))) (q (q (q (w 0x12740cf4011806a 0xc0c3e18023915e 0xe453788a5061e 0xd2420b814503aa) (w 0xe640164035810e 0x1b0c01d836b01c6 0xac0e8814514de 0x10a016c349082e)) (q (w 0x11c01a802d071e 0x440438349082e 0x56402c812d001e 0x34002815502a2) (w 0x3c0058a72801f 0x16002800d02b2 0x8a2005c02310f5 0x7dc1928807040a))) (q (q (w 0x31c09c801e801b 0xc944aa800d038e 0x3e245855703ee 0x23b4050832704c5) (w 0x158a007c49f001e 0x18f2008c4550522 0x17d427c401f8366 0xd611184ef0047)) (q (w 0x5201cc4c109e1 0x249c00280030882 0x10e0cf838c8083 0x247c2d780971255) (w 0x122c1c680f705ca 0x116c1eb819b0736 0x2d452d4047814a 0xf6c1c68639112e))))) (q (q (q (q (w 0x191a02cc0010736 0x1d6416083db0366 0x7a012c0250336 0x9438d82c107b6) (w 0x40cd804700b2 0x140208927025a 0x1ac368828e804b 0x3e172803d001e)) (q (w 0x88c36885370115 0x7b413840598916 0x3c02c80610d9e 0x104493812d05ca) (w 0x3e0128507000a 0x1861d582ab07f9 0x141c00784f70f91 0x144938003004a))) (q (q (w 0x4390805a801f 0x18e16c89c4804b 0x19638684dd0e61 0x7d2027c04f0dc9) (w 0x22941c4406b8056 0xcd4295407588a2 0x1fe2e9817280f3 0x2262d1854b02ad)) (q (w 0x22e29681a1043d 0x56a047c00302e5 0x8840094093847a 0x25e1048012812b) (w 0x4a04ec2030025 0x90400940a38afe 0x2a648c8012814f 0x4a056c9c70025)))) (q (q (q (w 0x1b4400940b18f3a 0x2d64da80128167 0x4a05bc97b0025 0x47400940b9823e) (w 0x23604680128177 0x4a018c0310025 0x12400940bf83be 0x16602c80128093)) (q (w 0x742009c0350025 0x12c34040358056 0xeb433e868501a2 0x1452025c25d000a) (w 0x1433e86730fe2 0x7643bf8036818b 0x7644f28080806f 0x130433d8a9d090a))) (q (q (w 0x31426080c9005e 0x24c00286850096 0x12e11b800501a2 0x278a040c0d102bd) (w 0xbc0414093839e 0x74c34340838cfa 0x143398083018b 0xec24d84be8107)) (q (w 0xafc460864f094a 0xee34082ed0572 0x168c01d80370121 0x12c0688083047a) (w 0x97400283ad0ce6 0xb40058388806f 0x10540bd8a6f114a 0x56c2ce8087047a)))))) (q (q (q (q (q (w 0x12c0688037028a 0x42411b80050cfa 0xb6047800b800a 0x9fc22640378ece) (w 0x12e0ee88948077 0x102041c2370909 0x11aa043c6731556 0x2544b082b90a6a)) (q (w 0xcc40e7866d053e 0x2464ea84c11096 0x128c04ac70f0331 0x1ce401f88888193) (w 0x284425180c909c6 0x27541c680170182 0x117c119809114ea 0x21c12787f104ba))) (q (q (w 0xdc005800301a2 0x15402e8598807f 0xc068803f00ab 0x39201fc2370016) (w 0x27409b84f901d6 0xbf425484c3066a 0xf6c00b80c1121e 0x97401b82370fe2)) (q (w 0xe3202ec02d0016 0xcb4011809d0952 0x7a009c3cd0026 0x4c00b82e9034a) (w 0xf453a82c100ba 0x1fc45558a7304ba 0xdc01f8237005a 0x34411b80550016)))) (q (q (q (w 0x18f2009c00b0006 0x2142718659084a 0x50441a87f0803f 0xec00fc191003e) (w 0xb455583d3002e 0x4c01b800b04ba 0xe63b180388047 0xee00580030101)) (q (w 0x29d416085c9003d 0xb41e980170072 0xdc009802304ba 0x57200fc03b0016) (w 0xdc009801f028a 0x8dc339400b8016 0x7e2d181568027 0x8dc00580090702))) (q (q (w 0x26a401786868047 0xb612e8685076e 0x6da017c5b50c9d 0x12b201bc0670186) (w 0xb40188037105a 0x1a141db83810cf6 0x2fc0db402d84ba 0x1a1406280670856)) (q (w 0x2cc48b4031805e 0xac0a284230706 0xdc21283e0806f 0xedc339802d0062) (w 0x2c004825d0d0a 0xd52011c2370046 0x2c0118009046e 0x8e022863c8013))))) (q (q (q (q (w 0x10448781a50bb6 0x5c0cf854b0182 0x7c12e80090086 0x16c004401f8a96) (w 0x22018c54b005b 0xc440be4037871a 0x58c40b818b0a72 0xcd4046886501a6)) (q (w 0x2c01b84c7083a 0x243c00440378012 0x48c011804e8073 0x97400b80c10a96) (w 0xdc020840d0072 0x8ea00fc089003e 0xc028402387b6 0x7c39880090a96))) (q (q (w 0x1c29a80a0803f 0x19c26080bf0f4e 0x2c004801f0916 0xe62498812803f) (w 0x243a00fc237003d 0x8dc039802b081a 0x200200fc01f0012 0x109c25c8865015a)) (q (w 0xee05a8895098e 0xb5201ec46910c9 0xd1c2fc803701f6 0xf401d889503ba) (w 0x24005801f082a 0x205c19a8894806f 0x2400f8415006e 0xde0b48008803f)))) (q (q (q (w 0xe3400b80c10515 0x11fc18280310fb6 0x9744bb8237012e 0xee005801f0012) (w 0x2401d838d1565 0x2c40c3403b8016 0x21dc3b0896b1086 0x275419a84b9030a)) (q (w 0xee00f800b0076 0x1f6c0a1890f0475 0xc40048237009e 0xc9c0558386807b) (w 0xc5201fc90b13de 0x4e444180b3001a 0x122c01f84ab07f2 0x2c004803d071a))) (q (q (w 0x50c011400d8076 0xc411b804f0fb6 0xd3c08540238012 0x13c3ed80c1106a) (w 0x107c11b867f006e 0x9740118017019e 0x2741464031801a 0x2400680310952)) (q (w 0x8dc036400d8016 0xde05784408063 0x25201dc54b00ad 0x86a01ec0c109ba) (w 0x1cec38a888901c2 0x9ec13e803d0d46 0xb0425180c105da 0xf411b87da807b))))))) (q (q (q (q (q (q (w 0x8c00b81e30882 0x8e401d803704ba 0xc00f800d0a96 0x12a41c3401f8012) (w 0x1314193822503d6 0x2400f802383ee 0x55a00fc00d0016 0x15c2a58159046e)) (q (w 0x7c2a580090006 0x3400580090046 0x241e9804a801b 0x13c007400d801a) (w 0xd2c43b401f8dd2 0xd6404f4023866a 0xe8403084051112 0x8c18180b91372))) (q (q (w 0xb403280af0582 0x2ec05380170aa2 0x7c22d800300ee 0x99425189fd041a) (w 0x974005800d0012 0x1e400d4023846e 0x116c01183d30072 0x8e006800b0012)) (q (w 0x1e42bc809310ed 0x34015845b04ca 0xc011825d0016 0x99406b82c10012) (w 0x9740058009001a 0xb611b80230062 0xcd420b824700e9 0xb411b801b0692)))) (q (q (q (w 0x8c0a2845b0146 0x41c0058009001a 0x26005800d08b6 0x2e0048a0b0881) (w 0x43a006c00906fa 0x32c26c8731046e 0x22c12685328037 0x34004825d0a5a)) (q (w 0xb600482488047 0xb400180050025 0xde1e980fe805b 0x974016801f08ad) (w 0x291c00b83d30026 0x4e12e802d0aa2 0x7e2a883d3002d 0x240c9825d0099))) (q (q (w 0x90a016c0350aa2 0x108407d851b10be 0x2412e80d51442 0x70c03e824f028a) (w 0x64c00686ef00da 0x4c01a85510012 0xe401680128073 0x4c01a855101be)) (q (w 0x5aa009c0090326 0xc4c397402d800a 0x93c03484d90502 0xd600283810012) (w 0x1401cc2370d01 0xe0405e4035806a 0x2401a80cb000a 0x27da01ac0050072))))) (q (q (q (q (w 0x240028035046e 0xe61be800e806b 0xd4004802308ba 0x1cbc26c805a8077) (w 0xee01d80350012 0xec2a8819b002d 0xee01a800d04ba 0x1f1a01ec2370f61)) (q (w 0xc01d803d0336 0x34004823704ba 0xe4398403b806a 0x117401d82370d02) (w 0xe601a80090046 0xe400dc01b00d5 0xe600480350006 0x2401c89c500fd))) (q (q (w 0x2401c80de8077 0x191a01ec00906fa 0x3c34340218042 0x1684007803a807f) (w 0x10f42d74043807a 0x19dc0388405014a 0x3401f804313fa 0x8dc2d0803b0072)) (q (w 0x97401e8551002e 0x1a041ed80208077 0x154400b803b0eb2 0xe412e803d046e) (w 0x11d43204021806a 0x5c11b867b07b6 0x97401087370396 0xd400480390026)))) (q (q (q (w 0xe44e2801a8043 0x41200dc0210012 0x240318005046e 0x5f2010c01b04ba) (w 0x16ec3d88539040e 0x7ec2a8845d046e 0x9440378364806b 0x1ef42a88035155e)) (q (w 0xf8c1f3801705d2 0x8c24f823707a6 0x2412e80630042 0xb2006c01b001a) (w 0x240068021938a 0x2400680130052 0x2400680de8027 0x4c00f800906fa))) (q (q (w 0x2714035801b04ba 0x24006837d0012 0x24505802c801b 0x8dc00480050fe6) (w 0x6e18e86848027 0x111c4d5836b0091 0xbc21080670b76 0xeb44fb801b145e)) (q (w 0x2412e86730cf6 0x4c0068053000a 0x8dc013401b846e 0x6c01880cb0ade) (w 0x3402980050012 0x14013401b8026 0x6c031801300a6 0x8dc006825d0012)))))) (q (q (q (q (q (w 0x19ca00dc08f0027 0x7e11b86e9001e 0x9e451d40238036 0x1c0ce8535142e) (w 0x19c23080ad08f6 0x3e401140278916 0xe0098003001a 0xe00180090e85)) (q (w 0x9c37484330c71 0x23ac266838d002e 0x28ec19082910272 0x2dc18280070a6a) (w 0x2412e846108f2 0x34009848b00ce 0xea409c82768047 0x8b40ce8365018e))) (q (q (w 0x155c13c8513143e 0x9740cd80170916 0x155403382370372 0x4c00680030046) (w 0x243a1801a8007 0x3400182b30037 0x118440940038026 0x122c001802b0012)) (q (w 0x8e00680130036 0x9e17e813911f1 0x243c44a823700e5 0x122c011849f004e) (w 0x3400980030036 0x4e00480df0007 0x6e004874301a2 0x8600480030041)))) (q (q (q (w 0x6c009805f003d 0x1640414013801a 0x97400580130056 0x84006801b0006) (w 0x271412e80368017 0x2c01080090006 0x1411b87f28017 0x21c2009c0090016)) (q (w 0x4fc26a80070022 0x1fda008c48b03ee 0x11840a18ab307b6 0x1fcc006801b0026) (w 0x7e00580090bae 0x44060878300f5 0x7c02385ad002e 0x1adc2eb88df080a))) (q (q (w 0x2412e88ab0fe6 0x168400d8003001a 0x4611b80130016 0x32c27082370b31) (w 0x4600580090022 0x83c4c78acb08a1 0x2641ee88210462 0x122c00888ab0bae)) (q (w 0xc00d800b0026 0x19c2001c009001a 0x2e0018009924e 0xc00a400d800a) (w 0x4e493801c8023 0x1a2c02040158006 0x5e49380030ce2 0x1a2c002800f0049))))) (q (q (q (w 0x249c00186710da6 0x5e1708005802e 0x1417080030f91 0x1400b86d2800b) (w 0xebc28340058006 0xcc32980010456 0x4400186190d96 0x19c432980f10fda)) (q (w 0xc36580330d9e 0x4c11b8927000a 0x10401240018006 0x2502002c003124e) (w 0x3400289270006 0x249c36940058016 0x802005c003001e 0x140058003124e))) (q (q (w 0x3e00683d30017 0x3c559897508c1 0x4002800d0916 0x26c019400f8016) (w 0x2a409f8179000e 0xf9c04c848b0006 0x225448583530032 0x3400083dd0462)) (w 0x24002800b001e 0x9bc11b80150006 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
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
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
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
  intro h23 h32 h95 h96 h97 h103 h108 h109 h114 h184
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u45 := (R u109 Z2276 109)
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
  have u214 := (R u184 Z3831 184)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3397 u213 213)
  have u143 := (R Z3460 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u164 := (R Z3654 u209 209)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1156,(R (R u109 Z2327 109) u125 125),Z3799⟩,⟨Z395,(R u32 Z1401 32),Z2647,Z3977⟩,⟨(R u109 Z653 109),(R u98 Z1739 98),Z2919,Z4093⟩,⟨(R u18 (R u1 Z838 1) 18),Z2056,Z3220,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1215,(R u109 Z2365 109),Z3907⟩,⟨(R u65 Z447 65),(R (R Z1470 u31 31) u157 157),(R Z2699 u114 114),Z4008⟩,⟨Z718,(R u108 (R u98 Z1827 98) 108),Z2969,Z4118⟩,⟨(R Z940 u23 23),(R u109 Z2109 109),(R u63 Z3241 63),(R Z940 u23 23)⟩⟩,⟨⟨(R u1 Z212 1),Z1280,(R (R Z2456 u44 44) u176 176),Z3931⟩,⟨Z531,(R u32 Z1504 32),Z2781,(R Z4029 u23 23)⟩,⟨(R u95 Z762 95),(R u34 Z1910 34),(R u63 Z3023 63),Z4151⟩,⟨(R u82 Z998 82),(R (R Z2195 u44 44) u171 171),Z3321,(R u82 Z998 82)⟩⟩,⟨⟨Z309,Z1349,(R (R Z2539 u97 97) u114 114),Z3956⟩,⟨(R u108 Z607 108),(R u127 (R u95 Z1598 95) 127),(R u63 Z2820 63),Z4049⟩,⟨(R u32 Z793 32),Z1977,(R u108 Z3113 108),(R u32 Z793 32)⟩,⟨Z1072,(R u108 Z2265 108),Z3613,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u95 Z1166 95),Z2342,Z3855⟩,⟨Z402,(R u32 Z1413 32),Z2673,(R Z3981 u23 23)⟩,⟨(R u109 Z660 109),Z1763,(R Z2935 u185 185),Z4101⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2060 u103 103),(R (R Z3224 u125 125) u128 128),(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z139,(R Z1229 u96 96),Z2370,Z3914⟩,⟨Z455,(R u95 Z1476 95),(R Z2722 u181 181),Z4012⟩,⟨Z722,(R u98 Z1837 98),Z2994,Z4122⟩,⟨Z953,(R u108 (R u98 Z2145 98) 108),(R u63 Z3265 63),Z953⟩⟩,⟨⟨(R u65 Z233 65),Z1287,(R u108 Z2472 108),Z3937⟩,⟨Z544,(R u32 Z1516 32),Z2788,(R Z4033 u23 23)⟩,⟨Z779,(R u98 Z1937 98),(R u63 Z3030 63),Z4156⟩,⟨(R u82 Z1009 82),(R (R Z2222 u111 111) u123 123),Z3488,(R u82 Z1009 82)⟩⟩,⟨⟨Z329,(R (R Z1366 u31 31) u155 155),Z2607,Z3960⟩,⟨Z612,(R (R u32 (R Z1627 u31 31) 32) u160 160),Z2863,Z4056⟩,⟨Z805,(R Z1984 u167 167),(R u63 Z3128 63),Z805⟩,⟨(R u18 Z1089 18),(R u108 Z2269 108),Z3639,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨Z88,(R u32 Z1196 32),(R u109 Z2356 109),Z3895⟩,⟨Z406,Z1436,Z2681,Z3985⟩,⟨Z679,Z1792,Z2948,(R Z4108 u103 103)⟩,⟨(R u82 Z901 82),(R Z2086 u45 45),(R Z3229 u128 128),(R u82 Z901 82)⟩⟩,⟨⟨Z184,Z1247,Z2381,Z3918⟩,⟨(R Z509 u66 66),(R u95 Z1485 95),Z2745,(R Z4017 u23 23)⟩,⟨Z726,Z1868,Z3001,Z4137⟩,⟨Z964,(R u108 (R u98 Z2157 98) 108),(R u63 Z3269 63),Z964⟩⟩,⟨⟨Z275,(R u82 Z1323 82),(R (R Z2485 u111 111) u128 128),(R Z3943 u23 23)⟩,⟨Z554,Z1545,Z2795,Z4039⟩,⟨(R u32 Z783 32),(R u98 Z1944 98),(R u63 Z3037 63),Z4160⟩,⟨Z1032,(R u108 Z2254 108),Z3495,Z1032⟩⟩,⟨⟨(R Z351 u103 103),(R u95 Z1379 95),(R Z2620 u179 179),Z3964⟩,⟨Z621,(R (R u32 (R Z1631 u31 31) 32) u160 160),Z2901,Z4061⟩,⟨Z814,Z2019,(R Z3149 u45 45),Z814⟩,⟨(R u82 Z1109 82),(R u108 Z2275 108),Z3697,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u32 Z1202 32),(R u109 Z2361 109),Z3901⟩,⟨(R u65 Z440 65),Z1447,Z2692,Z3995⟩,⟨Z702,Z1799,(R (R Z2961 u123 123) u125 125),(R Z4112 u103 103)⟩,⟨(R u82 Z910 82),(R u109 Z2096 109),(R u63 Z3235 63),(R u82 Z910 82)⟩⟩,⟨⟨(R Z193 u66 66),Z1268,(R u63 Z2399 63),Z3924⟩,⟨Z522,Z1500,(R Z2751 u125 125),(R Z4023 u23 23)⟩,⟨(R (R Z748 u31 31) u143 143),(R u109 Z1898 109),(R Z3013 u114 114),Z4141⟩,⟨(R u18 Z974 18),Z2185,(R u63 (R u32 Z3273 32) 63),(R u18 Z974 18)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1332 82),Z2512,(R Z3949 u103 103)⟩,⟨(R u108 Z595 108),(R u127 (R u95 Z1592 95) 127),(R u63 Z2808 63),Z4045⟩,⟨(R u32 Z787 32),Z1959,(R Z3093 u188 188),Z4164⟩,⟨Z1059,(R u108 Z2258 108),Z3521,Z1059⟩⟩,⟨⟨(R Z377 u136 136),Z1394,(R (R Z2641 u119 119) u123 123),Z3970⟩,⟨Z646,(R u34 (R u1 Z1669 1) 34),(R (R Z2909 u119 119) u128 128),(R Z4079 u103 103)⟩,⟨(R Z824 u96 96),Z2052,(R Z3198 u190 190),(R Z824 u96 96)⟩,⟨(R u82 Z1119 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3765,(R u82 Z1119 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u95 Z1157 95),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3823⟩,⟨Z399,Z1404,Z2652,Z3978⟩,⟨(R u109 Z654 109),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2922,Z4095⟩,⟨(R u18 (R u1 Z840 1) 18),Z2057,Z3221,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1218,Z2367,Z3909⟩,⟨(R u65 Z449 65),(R (R Z1471 u31 31) u157 157),Z2700,Z4009⟩,⟨Z719,(R u98 Z1828 98),Z2971,Z4119⟩,⟨Z949,(R Z2114 u97 97),(R u63 Z3242 63),Z949⟩⟩,⟨⟨(R u65 Z225 65),Z1282,(R (R Z2458 u44 44) u176 176),Z3934⟩,⟨Z539,(R u32 Z1512 32),Z2782,(R Z4030 u23 23)⟩,⟨(R Z772 u111 111),(R u34 Z1916 34),(R u63 Z3024 63),Z4153⟩,⟨(R u82 Z999 82),(R Z2196 u171 171),Z3323,(R u82 Z999 82)⟩⟩,⟨⟨Z315,Z1351,(R u34 (R u18 Z2551 18) 34),Z3957⟩,⟨(R u108 Z609 108),(R u127 (R u95 Z1599 95) 127),(R u63 Z2823 63),Z4051⟩,⟨(R u32 Z794 32),(R Z1979 u167 167),(R (R Z3119 u123 123) u128 128),(R u32 Z794 32)⟩,⟨Z1076,(R u108 Z2266 108),Z3632,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u95 Z1169 95),Z2343,Z3866⟩,⟨Z403,Z1424,Z2678,(R Z3982 u23 23)⟩,⟨(R u109 Z663 109),Z1764,(R Z2938 u185 185),(R Z4103 u103 103)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2064,(R (R Z3225 u125 125) u128 128),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z172,(R Z1230 u96 96),Z2371,Z3915⟩,⟨Z486,Z1478,Z2732,Z4014⟩,⟨Z723,(R u108 (R u98 Z1839 98) 108),Z2995,Z4123⟩,⟨Z961,(R u98 Z2148 98),(R u63 Z3266 63),Z961⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1316 82),(R u108 Z2474 108),Z3938⟩,⟨Z546,Z1533,Z2789,Z4034⟩,⟨(R u32 Z780 32),(R u98 Z1938 98),(R u63 Z3031 63),Z4157⟩,⟨(R u82 Z1011 82),(R u108 Z2250 108),Z3489,(R u82 Z1011 82)⟩⟩,⟨⟨Z331,(R (R Z1367 u31 31) u155 155),Z2613,Z3961⟩,⟨Z618,(R (R u32 (R Z1628 u31 31) 32) u160 160),Z2866,Z4057⟩,⟨Z807,Z2011,(R u63 Z3135 63),Z807⟩,⟨(R u82 Z1103 82),(R u108 Z2270 108),Z3641,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u32 Z1197 32),(R u109 Z2357 109),Z3896⟩,⟨(R u1 Z420 1),Z1440,Z2682,Z3986⟩,⟨Z681,(R (R Z1793 u97 97) u103 103),Z2958,(R Z4109 u103 103)⟩,⟨(R u82 Z902 82),(R Z2089 u45 45),(R u63 Z3232 63),(R u82 Z902 82)⟩⟩,⟨⟨Z185,Z1248,(R u63 Z2388 63),Z3919⟩,⟨Z512,(R u95 Z1487 95),(R (R Z2747 u119 119) u125 125),(R Z4018 u23 23)⟩,⟨Z729,(R Z1877 u45 45),Z3003,Z4138⟩,⟨Z965,(R u98 Z2160 98),(R u63 Z3270 63),Z965⟩⟩,⟨⟨Z287,(R u82 Z1325 82),Z2488,Z3944⟩,⟨Z556,Z1546,(R Z2802 u114 114),Z4041⟩,⟨Z784,(R u98 Z1948 98),Z3042,Z4161⟩,⟨Z1043,(R u108 Z2255 108),Z3498,Z1043⟩⟩,⟨⟨(R Z352 u103 103),Z1381,Z2623,Z3965⟩,⟨Z630,(R u34 (R u1 Z1663 1) 34),(R (R Z2906 u119 119) u128 128),Z4062⟩,⟨Z816,Z2020,Z3177,Z816⟩,⟨(R u82 Z1113 82),(R u109 Z2307 109),Z3703,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1205 u23 23),(R u109 Z2362 109),Z3902⟩,⟨(R u65 Z441 65),Z1457,Z2693,Z3996⟩,⟨Z703,(R u34 Z1811 34),(R (R Z2964 u123 123) u125 125),(R Z4113 u103 103)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u109 Z2102 109),(R u63 Z3237 63),(R (R u82 (R Z916 u66 66) 82) u114 114)⟩⟩,⟨⟨(R u1 Z206 1),Z1271,(R u63 Z2401 63),Z3926⟩,⟨Z524,(R u32 Z1501 32),(R (R Z2752 u119 119) u125 125),(R Z4025 u23 23)⟩,⟨(R (R Z749 u31 31) u143 143),(R (R Z1901 u97 97) u103 103),(R Z3015 u114 114),Z4145⟩,⟨(R u18 Z981 18),Z2190,(R u63 (R u32 Z3274 32) 63),(R u18 Z981 18)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1334 82),Z2525,Z3950⟩,⟨(R u108 Z600 108),(R u127 (R u95 Z1594 95) 127),(R u63 Z2811 63),Z4046⟩,⟨(R u32 Z789 32),Z1964,(R (R Z3094 u44 44) u188 188),Z4165⟩,⟨Z1065,(R u108 Z2259 108),Z3524,Z1065⟩⟩,⟨⟨Z380,(R u32 Z1395 32),(R (R Z2642 u119 119) u123 123),Z3972⟩,⟨(R u109 Z648 109),(R u34 (R Z1729 u2 2) 34),(R (R Z2910 u119 119) u128 128),Z4081⟩,⟨(R Z826 u96 96),Z2053,(R Z3199 u190 190),(R Z826 u96 96)⟩,⟨(R u82 Z1120 82),(R (R u109 Z2324 109) u111 111),Z3773,(R u82 Z1120 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u95 Z1160 95),Z2329,Z3824⟩,⟨Z400,(R u32 Z1407 32),Z2655,Z3979⟩,⟨(R u109 Z657 109),Z1746,(R Z2933 u185 185),Z4097⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2058 u103 103),Z3222,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1224,Z2368,Z3912⟩,⟨(R u65 Z450 65),(R (R Z1473 u31 31) u157 157),Z2713,Z4010⟩,⟨Z720,(R u98 Z1829 98),Z2977,Z4120⟩,⟨Z950,Z2117,(R u63 Z3244 63),Z950⟩⟩,⟨⟨(R u65 Z227 65),Z1283,(R Z2459 u176 176),Z3935⟩,⟨Z542,(R u32 Z1513 32),Z2783,(R Z4031 u23 23)⟩,⟨Z777,(R u98 Z1932 98),(R u63 Z3025 63),Z4154⟩,⟨(R u82 Z1000 82),(R u108 Z2198 108),Z3325,(R u82 Z1000 82)⟩⟩,⟨⟨Z318,(R (R Z1363 u31 31) u155 155),(R u34 (R u18 Z2557 18) 34),Z3958⟩,⟨(R u108 Z610 108),(R (R u95 Z1600 95) u96 96),(R Z2829 u23 23),(R Z4053 u103 103)⟩,⟨(R u32 Z796 32),(R Z1982 u167 167),(R u63 Z3125 63),(R u32 Z796 32)⟩,⟨(R u18 Z1077 18),(R u108 Z2267 108),Z3633,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1178 u119 119),Z2344,Z3868⟩,⟨Z404,Z1429,Z2679,Z3983⟩,⟨(R u109 Z664 109),Z1780,Z2946,(R Z4105 u103 103)⟩,⟨(R u18 Z890 18),Z2067,(R (R Z3226 u125 125) u128 128),(R u18 Z890 18)⟩⟩,⟨⟨Z173,Z1235,Z2374,Z3916⟩,⟨Z497,Z1479,Z2733,Z4015⟩,⟨Z724,(R u108 (R u98 Z1840 98) 108),Z2997,Z4135⟩,⟨Z962,(R u98 Z2151 98),(R u63 Z3267 63),Z962⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1319 82),Z2476,Z3939⟩,⟨Z547,Z1535,Z2793,Z4036⟩,⟨Z781,(R u98 Z1942 98),(R u63 Z3035 63),Z4158⟩,⟨(R u82 Z1012 82),(R u108 Z2252 108),Z3491,(R u82 Z1012 82)⟩⟩,⟨⟨Z332,(R u95 Z1368 95),(R Z2615 u179 179),Z3962⟩,⟨Z619,(R (R u32 (R Z1629 u31 31) 32) u160 160),Z2869,Z4059⟩,⟨Z810,Z2013,(R u63 Z3137 63),Z810⟩,⟨(R u82 Z1107 82),(R u108 Z2271 108),Z3665,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1199 32),(R u109 Z2358 109),Z3897⟩,⟨(R u1 Z421 1),(R Z1441 u96 96),Z2690,(R Z3993 u103 103)⟩,⟨Z699,(R (R Z1794 u97 97) u103 103),(R (R Z2959 u123 123) u125 125),(R Z4110 u103 103)⟩,⟨(R u82 Z906 82),(R u109 Z2091 109),(R u63 Z3233 63),(R u82 Z906 82)⟩⟩,⟨⟨Z186,Z1260,(R u63 Z2390 63),(R Z3922 u23 23)⟩,⟨Z518,Z1490,(R (R Z2748 u119 119) u125 125),(R Z4020 u23 23)⟩,⟨Z737,(R u109 Z1886 109),Z3004,Z4139⟩,⟨(R u18 Z971 18),Z2170,(R u63 (R u32 Z3271 32) 63),(R u18 Z971 18)⟩⟩,⟨⟨Z288,(R u82 Z1329 82),Z2499,Z3945⟩,⟨Z558,(R Z1547 u96 96),(R Z2804 u114 114),Z4042⟩,⟨(R u32 Z785 32),(R u98 Z1950 98),Z3071,Z4162⟩,⟨(R Z1046 u23 23),(R u108 Z2256 108),Z3503,(R Z1046 u23 23)⟩⟩,⟨⟨Z353,(R u95 Z1384 95),Z2624,Z3967⟩,⟨Z632,(R u34 (R u1 Z1666 1) 34),(R (R Z2907 u119 119) u128 128),Z4063⟩,⟨Z818,Z2021,Z3184,Z818⟩,⟨(R u82 Z1114 82),(R u109 Z2309 109),Z3706,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1212,(R u109 Z2363 109),Z3904⟩,⟨(R u65 Z443 65),(R (R Z1468 u31 31) u157 157),(R Z2696 u114 114),Z3999⟩,⟨Z705,(R (R Z1824 u44 44) u164 164),Z2965,Z4115⟩,⟨Z917,(R u109 Z2103 109),(R u63 Z3238 63),Z917⟩⟩,⟨⟨(R u1 Z207 1),Z1274,(R u63 Z2402 63),(R Z3928 u103 103)⟩,⟨Z525,(R u32 Z1502 32),Z2753,(R Z4026 u23 23)⟩,⟨(R (R Z750 u31 31) u143 143),Z1905,(R Z3017 u114 114),Z4147⟩,⟨(R u18 Z985 18),(R (R Z2191 u44 44) u171 171),Z3317,(R u18 Z985 18)⟩⟩,⟨⟨Z300,Z1341,(R (R Z2537 u97 97) u114 114),Z3952⟩,⟨(R u108 Z601 108),(R u127 (R u95 Z1595 95) 127),(R u63 Z2814 63),Z4047⟩,⟨Z790,Z1965,(R (R Z3096 u44 44) u188 188),Z4166⟩,⟨Z1069,(R u108 Z2261 108),Z3546,Z1069⟩⟩,⟨⟨Z383,(R u32 Z1399 32),(R (R Z2645 u119 119) u123 123),Z3975⟩,⟨(R u109 Z651 109),(R u98 Z1735 98),(R Z2911 u128 128),Z4085⟩,⟨(R u18 (R u1 Z833 1) 18),Z2054,(R Z3200 u190 190),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1121 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3774,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u95 Z1163 95),Z2341,Z3854⟩,⟨Z401,(R u32 Z1412 32),Z2670,Z3980⟩,⟨(R u109 Z659 109),Z1751,(R Z2934 u185 185),Z4099⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2059 u103 103),Z3223,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1227,Z2369,Z3913⟩,⟨(R u65 Z452 65),(R u95 Z1474 95),(R Z2721 u181 181),Z4011⟩,⟨Z721,(R u108 (R u98 Z1836 98) 108),Z2992,Z4121⟩,⟨Z952,(R u34 Z2122 34),(R (R u63 (R Z3247 u31 31) 63) u191 191),Z952⟩⟩,⟨⟨(R u65 Z231 65),Z1286,(R (R Z2460 u44 44) u176 176),Z3936⟩,⟨Z543,(R u32 Z1514 32),Z2787,(R Z4032 u23 23)⟩,⟨Z778,(R u98 Z1936 98),(R u63 Z3029 63),Z4155⟩,⟨(R u82 Z1007 82),(R u108 Z2200 108),Z3327,(R u82 Z1007 82)⟩⟩,⟨⟨Z328,(R (R Z1364 u31 31) u155 155),Z2594,Z3959⟩,⟨(R u108 Z611 108),(R u32 Z1617 32),Z2859,Z4054⟩,⟨(R u32 Z797 32),(R Z1983 u167 167),(R u63 Z3126 63),(R u32 Z797 32)⟩,⟨(R u18 Z1087 18),(R u108 Z2268 108),Z3637,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1182,Z2345,Z3869⟩,⟨Z405,Z1430,Z2680,Z3984⟩,⟨Z665,Z1782,Z2947,(R Z4106 u103 103)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2080,(R (R Z3227 u125 125) u128 128),(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z176,Z1236,Z2375,Z3917⟩,⟨Z498,(R u95 Z1484 95),Z2736,Z4016⟩,⟨Z725,Z1852,Z2998,Z4136⟩,⟨Z963,(R u108 (R u98 Z2154 98) 108),(R u63 (R u32 Z3268 32) 63),Z963⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1322 82),(R u108 Z2479 108),Z3940⟩,⟨Z551,Z1536,Z2794,(R Z4038 u103 103)⟩,⟨Z782,(R u98 Z1943 98),(R u63 Z3036 63),Z4159⟩,⟨Z1023,(R u108 Z2253 108),Z3493,Z1023⟩⟩,⟨⟨(R Z350 u103 103),(R u95 Z1378 95),(R Z2619 u179 179),(R Z3963 u23 23)⟩,⟨Z620,(R (R u32 (R Z1630 u31 31) 32) u160 160),Z2898,Z4060⟩,⟨Z812,Z2016,(R u63 Z3139 63),Z812⟩,⟨(R u82 Z1108 82),(R u108 Z2273 108),Z3670,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u32 Z1200 32),(R u109 Z2359 109),(R Z3900 u23 23)⟩,⟨(R u1 Z426 1),(R Z1442 u96 96),Z2691,(R Z3994 u103 103)⟩,⟨Z700,(R (R Z1795 u97 97) u103 103),(R (R Z2960 u123 123) u125 125),(R Z4111 u103 103)⟩,⟨(R u82 Z907 82),Z2093,(R u63 Z3234 63),(R u82 Z907 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1265,(R u63 Z2392 63),Z3923⟩,⟨Z519,(R Z1498 u125 125),(R (R Z2750 u119 119) u125 125),(R (R Z4022 u23 23) u103 103)⟩,⟨(R (R Z747 u31 31) u143 143),(R u109 Z1887 109),Z3010,Z4140⟩,⟨(R u18 Z973 18),Z2183,(R u63 Z3272 63),(R u18 Z973 18)⟩⟩,⟨⟨(R Z294 u66 66),(R u82 Z1331 82),Z2511,Z3947⟩,⟨Z564,(R Z1548 u96 96),(R Z2805 u114 114),Z4044⟩,⟨Z786,Z1955,(R (R Z3092 u44 44) u188 188),Z4163⟩,⟨Z1053,(R u108 Z2257 108),Z3505,Z1053⟩⟩,⟨⟨Z362,(R Z1391 u123 123),Z2636,(R Z3969 u103 103)⟩,⟨Z645,(R u34 (R u1 Z1668 1) 34),(R Z2908 u119 119),Z4064⟩,⟨Z821,Z2051,Z3194,Z821⟩,⟨(R u82 Z1115 82),(R u109 Z2320 109),Z3756,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1214,(R u109 Z2364 109),(R Z3906 u103 103)⟩,⟨(R u65 Z446 65),(R (R Z1469 u31 31) u157 157),(R Z2697 u114 114),Z4000⟩,⟨Z711,(R u98 Z1826 98),Z2966,Z4116⟩,⟨(R Z938 u23 23),Z2106,(R u63 Z3239 63),(R Z938 u23 23)⟩⟩,⟨⟨(R u1 Z211 1),Z1277,Z2435,Z3929⟩,⟨Z529,(R u32 Z1503 32),Z2755,(R Z4028 u23 23)⟩,⟨(R u95 Z753 95),(R u34 Z1906 34),(R u63 Z3019 63),Z4149⟩,⟨(R u82 Z997 82),(R (R Z2193 u44 44) u171 171),Z3318,(R u82 Z997 82)⟩⟩,⟨⟨Z305,Z1344,(R (R Z2538 u97 97) u114 114),Z3955⟩,⟨(R u108 Z606 108),(R u127 (R u95 Z1597 95) 127),(R u63 Z2817 63),Z4048⟩,⟨(R u32 Z791 32),Z1968,(R u108 Z3111 108),Z4167⟩,⟨Z1070,(R u108 Z2262 108),Z3561,Z1070⟩⟩,⟨⟨Z393,(R u32 Z1400 32),(R (R Z2646 u119 119) u123 123),Z3976⟩,⟨Z652,(R u98 Z1736 98),Z2912,Z4091⟩,⟨(R u18 (R u1 Z836 1) 18),Z2055,(R Z3201 u190 190),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1126,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3794,Z1126⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
