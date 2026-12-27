import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (lf 155655) (lf 132504104607917) (lf 136904298930377) (lf 3424633)) (node (lf 10403111059) (lf 136902151184537) (lf 136905372803241) (lf 10603749406)) (node (lf 1286173) (lf 1679561) (lf 1693419988130267224) (lf 128655343566906)) (node (lf 1417385) (lf 123709085524113) (lf 3359031) (lf 1417385))) (node (node (lf 11208351879) (lf 133602810945683) (lf 16980386005) (lf 102264245534736)) (node (lf 30238650343447) (lf 1548349) (lf 68727060930605) (lf 12483584058)) (node (lf 720663361889681550) (lf 1646665) (lf 2072701) (lf 15033172035)) (node (lf 127005338427527) (lf 16309182611) (lf 3260741) (lf 127005338427527))) (node (node (lf 10403045515) (lf 16443154611) (lf 1053968771944571042) (lf 105563317338136)) (node (lf 6715326495144419672198) (lf 139100906021021) (lf 1657386792259289136) (lf 12886327360)) (node (lf 53328528777233) (lf 12175328511995280900106) (lf 3350935) (lf 128657893703776)) (node (lf 102815948431499) (lf 1540278906820018198) (lf 3424599) (lf 102815948431499))) (node (node (lf 97316511015053) (lf 35737953558581) (lf 127558852821190) (lf 105563585773596)) (node (lf 17044376608779) (lf 1499311) (lf 133605831098546) (lf 123157516910646)) (node (lf 123708011454617) (lf 183623811153990) (lf 3522847) (lf 128658296356966)) (node (lf 15906250925) (lf 66526963769429) (lf 3359079) (lf 15906250925)))) (node (node (node (lf 1335431) (lf 132503030800529) (lf 1728715) (lf 3187075)) (node (lf 14161240211) (lf 4094124083) (lf 9150666052578913616040) (lf 15369224222)) (node (lf 86322065875085) (lf 1876181) (lf 136905641238713) (lf 138550948364346)) (node (lf 1876141) (lf 1080987069898621072) (lf 3522871) (lf 1876141))) (node (node (lf 13356032135) (lf 6863008549520194945170) (lf 16980385949) (lf 123154966773776)) (node (lf 47830836371475) (lf 68723839311931) (lf 132507057873069) (lf 14362632278)) (node (lf 35736342749213) (lf 14564270279) (lf 16980549869) (lf 16241279043)) (node (lf 3825606697) (lf 14564368595) (lf 3244363) (lf 3825606697))) (node (node (lf 13624500363) (lf 16443220149) (lf 893029) (lf 15369175064)) (node (lf 84628054252200188107210772) (lf 139101174472877) (lf 132506990543024) (lf 1425509)) (node (lf 53330676293657) (lf 1679437) (lf 3547567) (lf 138553498501216)) (node (lf 129204361715851) (lf 118761685926038) (lf 3318163) (lf 129204361715851))) (node (node (lf 7674566190327676371080) (lf 66524816023607) (lf 127008761233574) (lf 15369207836)) (node (lf 87421711769739) (lf 1581121) (lf 68727597867093) (lf 128655075131446)) (node (lf 352291) (lf 1712209) (lf 3260709) (lf 133056611369066)) (node (lf 11879702695) (lf 66526963769369) (lf 3539303) (lf 11879702695)))) (node (node (node (lf 89070240874630) (lf 32439284441139) (lf 1843405) (lf 3416479)) (node (lf 86321931657363) (lf 12685107379) (lf 130307900334283) (lf 133051511095326)) (node (lf 6936696433977169445004) (lf 5839052807) (lf 136904768684216) (lf 15369502784)) (node (lf 56628540153895) (lf 12470512450370236071954) (lf 3408193) (lf 56628540153895))) (node (node (lf 110511187435657) (lf 3557187605) (lf 193520556769312) (lf 136349106503696)) (node (lf 118207768879251) (lf 35738221912093) (lf 132507057627309) (lf 16241279011)) (node (lf 53328528793625) (lf 15638077641) (lf 139104597409980) (lf 14362124374)) (node (lf 12416524455) (lf 1777877) (lf 3457359) (lf 12416524455))) (node (node (lf 918828892453707914) (lf 1396146674501730326) (lf 1941733) (lf 133051108442136)) (node (lf 119309428007061) (lf 9298023808194401697964) (lf 7852679251) (lf 16107552880)) (node (lf 123705863954577) (lf 1679563) (lf 3522841) (lf 16107044965)) (node (lf 3020251149) (lf 53332287348821) (lf 3473761) (lf 3020251149))) (node (node (lf 1204243) (lf 106115288719513) (lf 66528037642281) (lf 136349911810076)) (node (lf 102814874558603) (lf 12953526449) (lf 136905641320629) (lf 138550679928886)) (node (lf 1400995) (lf 7584096337) (lf 3211559) (lf 136355548954736)) (node (lf 62126769446957) (lf 123709622509769) (lf 3375473) (lf 62126769446957)))) (node (node (node (lf 4764852231) (lf 92487031319405306755432466) (lf 1745053) (lf 86871082516496)) (node (lf 954862087519248530) (lf 12550824091) (lf 1062978719843958954) (lf 1425571)) (node (lf 1288047087694594062) (lf 127007083520135) (lf 942187) (lf 133053792796736)) (node (lf 127005338443943) (lf 16309199059) (lf 3522881) (lf 127005338443943))) (node (node (lf 1812062219) (lf 4094074901) (lf 123709555343520) (lf 10939990040)) (node (lf 118207768879239) (lf 139101174472891) (lf 1974385) (lf 16912449571)) (node (lf 18143888220177) (lf 15638012041) (lf 3260675) (lf 136353804124246)) (node (lf 12416524425) (lf 48934106488855) (lf 3277139) (lf 12416524425))) (node (node (lf 2080497671) (lf 12416639143) (lf 1612345848116297766) (lf 10940022812)) (node (lf 7969822190145161576584) (lf 1581215) (lf 134706483716275) (lf 102266795671606)) (node (lf 106113677893777) (lf 1941709) (lf 3408159) (lf 16643981413)) (node (lf 11879686315) (lf 66526963769431) (lf 3162467) (lf 11879686315))) (node (node (lf 3422773267) (lf 136902151184565) (lf 132506789404841) (lf 11678236702)) (node (lf 10671579275) (lf 680003) (lf 139104933028021) (lf 123157785346106)) (node (lf 10773348927599370633250) (lf 132506252353741) (lf 3277107) (lf 10773348927599370633250)) (node (lf 132503030849705) (lf 136903762043033) (lf 3539313) (lf 132503030849705))))) (node (node (node (node (lf 9518817198302440800262) (lf 132503030833297) (lf 123709622395033) (lf 3449251)) (node (lf 12013723795) (lf 136901614182553) (lf 132506789159081) (lf 117658348077086)) (node (lf 33537051025429) (lf 1745097) (lf 1693419988130267192) (lf 131953878499386)) (node (lf 1482921) (lf 132505178546321) (lf 3424567) (lf 1482921))) (node (node (lf 13355835527) (lf 133603213631667) (lf 15101239453) (lf 105562780467216)) (node (lf 47830836387863) (lf 35738222026805) (lf 110016824868412175078228012) (lf 12885426211)) (node (lf 1318945) (lf 5973352521) (lf 8389566573) (lf 15435874371)) (node (lf 127005875298439) (lf 5973385299) (lf 3293509) (lf 127005875298439))) (node (node (lf 11476787339) (lf 12685090997) (lf 1089997568963535010) (lf 10201096216)) (node (lf 7896026202252887867526) (lf 106115557138589) (lf 132507057856689) (lf 1425475)) (node (lf 53330676293661) (lf 15772262603) (lf 3449251) (lf 131956428636256)) (node (lf 129205167038635) (lf 119311441748167) (lf 3473751) (lf 129205167038635))) (node (node (lf 114910844559503) (lf 31339772813337) (lf 127558852821158) (lf 10469531676)) (node (lf 32437673631771) (lf 1499295) (lf 2007157) (lf 12214640694)) (node (lf 123708011454609) (lf 183623811153934) (lf 3178789) (lf 131956831289446)) (node (lf 12684992653) (lf 53332287332377) (lf 3424615) (lf 12684992653)))) (node (node (node (lf 1204363) (lf 132504104607889) (lf 1728667) (lf 3219847)) (node (lf 14161436819) (lf 4094124059) (lf 1925227) (lf 126454441230366)) (node (lf 103914386137229) (lf 125358554317000) (lf 136905574121688) (lf 12885450816)) (node (lf 1876149) (lf 1728595) (lf 3359035) (lf 1876149))) (node (node (lf 9740205152083120300038) (lf 8929043885775664726162) (lf 1135030265628426396) (lf 15369109520)) (node (lf 30238650327047) (lf 68723570860061) (lf 139104127639757) (lf 15033720928)) (node (lf 53328528793629) (lf 15638012103) (lf 139104664527037) (lf 16643981379)) (node (lf 3288670217) (lf 1745107) (lf 3342667) (lf 3288670217))) (node (node (lf 86321394720907) (lf 1499191) (lf 958565) (lf 126454038577176)) (node (lf 84628054252200188107210760) (lf 139100905971869) (lf 132506722107568) (lf 1876142)) (node (lf 53330676293649) (lf 7315497035) (lf 3178761) (lf 15436914790)) (node (lf 129205167022219) (lf 118761685827734) (lf 3375457) (lf 129205167022219))) (node (node (lf 7674638247921714299016) (lf 66524279136281) (lf 1908841) (lf 126454307012636)) (node (lf 10671595675) (lf 1441187618913452064) (lf 112434676543674628493180980) (lf 131953610063926)) (node (lf 417827) (lf 6510223437) (lf 3309861) (lf 136355146301546)) (node (lf 11745452175) (lf 123709622509781) (lf 3342697) (lf 11745452175)))) (node (node (node (lf 1006706695) (lf 30240126951443) (lf 2072801) (lf 3383707)) (node (lf 117108257235091) (lf 12685107371) (lf 129758144512202) (lf 136350046027806)) (node (lf 1302559) (lf 6912794631) (lf 1024115) (lf 126456722931776)) (node (lf 56628540137479) (lf 14430150867) (lf 3440961) (lf 56628540137479))) (node (node (lf 1138699) (lf 7852171315) (lf 193520556703776) (lf 138548129792016)) (node (lf 87421443301511) (lf 68723839311917) (lf 8855504637150434525356) (lf 16241680498)) (node (lf 35736342749201) (lf 14027399305) (lf 3162371) (lf 15369683030)) (node (lf 15637749927) (lf 16443449557) (lf 3490127) (lf 15637749927))) (node (node (lf 1171471) (lf 1396146124410372118) (lf 2007269) (lf 136349643374616)) (node (lf 6789122479188201341064) (lf 1581243) (lf 7852679219) (lf 16241770610)) (node (lf 123708011454623) (lf 1712333) (lf 3244315) (lf 16108003440)) (node (lf 4094042157) (lf 66526426882133) (lf 3490145) (lf 4094042157))) (node (node (lf 1812111379) (lf 136901614297257) (lf 108807456308923179341512744) (lf 138548935098396)) (node (lf 10537361547) (lf 869298094524989600) (lf 139104664576213) (lf 105565599039546)) (node (lf 1466531) (lf 6510223377) (lf 3227943) (lf 138554572243056)) (node (lf 62126769446953) (lf 123709622509721) (lf 3457393) (lf 62126769446953)))) (node (node (node (lf 11208302727) (lf 133602945179827) (lf 2072781) (lf 10939924496)) (node (lf 1237015) (lf 12550758555) (lf 129207784521898) (lf 12214255651)) (node (lf 1288047087694561294) (lf 127008023044231) (lf 942139) (lf 136352327729216)) (node (lf 127005875314855) (lf 16309215443) (lf 3547567) (lf 127005875314855))) (node (node (lf 5033287691) (lf 93091568025198314593337364) (lf 1859683) (lf 11678187544)) (node (lf 118209782161559) (lf 103916399665309) (lf 62129722695761) (lf 16912769148)) (node (lf 35736342732825) (lf 8560262142083443769480) (lf 3285391) (lf 138552827412566)) (node (lf 15637881001) (lf 1540279456911474758) (lf 3293523) (lf 15637881001))) (node (node (lf 9961376916589078724614) (lf 12282388631) (lf 1612345848116068390) (lf 11678220316)) (node (lf 7969822190145161560200) (lf 1532087) (lf 134156727894226) (lf 105565330604086)) (node (lf 123705863938193) (lf 1679501) (lf 3440927) (lf 16644874360)) (node (lf 12684992683) (lf 53332287348761) (lf 3228003) (lf 12684992683))) (node (node (lf 5570256915) (lf 136901614280857) (lf 136904835915977) (lf 100066161770526)) (node (lf 12550660251) (lf 811075) (lf 9150688575524852891828) (lf 12483076154)) (node (lf 1384611) (lf 123709085556881) (lf 3309875) (lf 1384611)) (node (lf 106114751783057) (lf 136904298930389) (lf 3342709) (lf 106114751783057))))) (node (node (node (node (lf 1138823) (lf 106114751733905) (lf 136903761928345) (lf 3506553)) (node (lf 14161207443) (lf 7084382990303170461848) (lf 136904835670185) (lf 123155906297886)) (node (lf 10478020867438799962132) (lf 1876169) (lf 1693419988130136120) (lf 133053390143546)) (node (lf 1876137) (lf 1008921229187940496) (lf 3473719) (lf 1876137))) (node (node (lf 11208417415) (lf 133602945163411) (lf 16980385997) (lf 9664225296)) (node (lf 47832447000599) (lf 35738222026797) (lf 139104396091627) (lf 12886237248)) (node (lf 18144022470681) (lf 7047159881) (lf 8389566525) (lf 15704342595)) (node (lf 6715398561535624495238) (lf 7852433491) (lf 3342661) (lf 6715398561535624495238))) (node (node (lf 13624270987) (lf 12416622741) (lf 827491) (lf 117657945423896)) (node (lf 7896026205551422750854) (lf 139101174472885) (lf 132506990739664) (lf 14362722390)) (node (lf 35736342700049) (lf 15772246155) (lf 3482023) (lf 133055940280416)) (node (lf 129204227498123) (lf 118761685926086) (lf 3490135) (lf 129204227498123))) (node (node (lf 114910844559501) (lf 66524279136309) (lf 1044962122311188646) (lf 117658213859356)) (node (lf 10404224881745549475850) (lf 1433759) (lf 68727597867123) (lf 15369420854)) (node (lf 8265006124671624773784) (lf 183623811121166) (lf 3195173) (lf 136354877866086)) (node (lf 15906218125) (lf 66526963769417) (lf 3457383) (lf 15906218125)))) (node (node (node (lf 1335435) (lf 8855301943827497320616) (lf 14094516378) (lf 3244411)) (node (lf 7748434236364146507923) (lf 3959840795) (lf 7315742819) (lf 128653464518686)) (node (lf 10537312397) (lf 1630279) (lf 136905574121656) (lf 117660629778496)) (node (lf 1026919682631073954) (lf 47834460741651) (lf 3350935) (lf 1026919682631073954))) (node (node (lf 84122371432583) (lf 3825639475) (lf 1843297) (lf 131951059927056)) (node (lf 47832447049751) (lf 35738221977629) (lf 139104127639725) (lf 15436374118)) (node (lf 18144022437905) (lf 13490512009) (lf 16980549821) (lf 16912449603)) (node (lf 7046897705) (lf 16443416787) (lf 3359055) (lf 7046897705))) (node (node (lf 95118293082253) (lf 1396146674501828646) (lf 1876195) (lf 128653061865496)) (node (lf 101715094462613) (lf 139100905906333) (lf 1990771) (lf 15436464230)) (node (lf 88521357631641) (lf 5436448781) (lf 3293455) (lf 15704342629)) (node (lf 6862972516324592599178) (lf 118211594469526) (lf 3408225) (lf 6862972516324592599178))) (node (node (lf 7674638256168252850312) (lf 66524816023577) (lf 66528037642343) (lf 128653330300956)) (node (lf 102814874558611) (lf 1441187618913386528) (lf 139104933028083) (lf 133053121708086)) (node (lf 811043) (lf 7583965261) (lf 3326245) (lf 138554169589866)) (node (lf 792729753094504590) (lf 136903762043093) (lf 3342701) (lf 792729753094504590)))) (node (node (node (lf 1543626759) (lf 32439284424723) (lf 1843357) (lf 83572547584016)) (node (lf 99516339658901) (lf 103916399648939) (lf 129758144512170) (lf 138549069316126)) (node (lf 17044242358287) (lf 127008023060679) (lf 1024107) (lf 128655746220096)) (node (lf 10846928731713944436742) (lf 133605092925651) (lf 3473729) (lf 10846928731713944436742))) (node (node (lf 1006739467) (lf 3825639445) (lf 1585320401054597152) (lf 85772107743256)) (node (lf 100615985504407) (lf 68723839311901) (lf 9298226494919463764140) (lf 16643981347)) (node (lf 53328528793617) (lf 15638143177) (lf 3187075) (lf 128657222615126)) (node (lf 12416589993) (lf 2007253) (lf 3539279) (lf 12416589993))) (node (node (lf 2080514063) (lf 12416639155) (lf 1892455) (lf 138548666662936)) (node (lf 7969714099905612644488) (lf 1581239) (lf 7718199347) (lf 16644423800)) (node (lf 88521223381137) (lf 15906513101) (lf 3391773) (lf 16241279077)) (node (lf 3288702989) (lf 48934106603545) (lf 3514795) (lf 3288702989))) (node (node (lf 3422724115) (lf 136901614297241) (lf 136905372803303) (lf 10603487262)) (node (lf 12550643867) (lf 581699) (lf 139104664576181) (lf 12482797626)) (node (lf 1859747) (lf 7583965201) (lf 3309863) (lf 138554706460786)) (node (lf 62126769446929) (lf 136903762043081) (lf 3482023) (lf 62126769446929)))) (node (node (node (lf 13355786375) (lf 102816485367955) (lf 1679517) (lf 11678122000)) (node (lf 17044108140563) (lf 102816351084699) (lf 1941613) (lf 12215148598)) (node (lf 10671579287) (lf 117661167575174) (lf 876603) (lf 138551351017536)) (node (lf 127004935774343) (lf 14430134419) (lf 3178821) (lf 127004935774343))) (node (node (lf 11476770955) (lf 12416622771) (lf 106994141370980030466244642) (lf 100065759117336)) (node (lf 118208171532435) (lf 103916399599773) (lf 1657386792527921232) (lf 12215238710)) (node (lf 53328528777241) (lf 1663051) (lf 3293443) (lf 15369764960)) (node (lf 10994736873683535806474) (lf 1540279456911474710) (lf 3342675) (lf 10994736873683535806474))) (node (node (lf 87420906365067) (lf 12282290327) (lf 1612345298024710182) (lf 100066027552796)) (node (lf 1269787) (lf 1532079) (lf 134156727894194) (lf 12214362166)) (node (lf 123708011454621) (lf 15906480269) (lf 3473695) (lf 16912449637)) (node (lf 15906218155) (lf 66526426882121) (lf 3309923) (lf 15906218155))) (node (node (lf 5570453523) (lf 106115288604825) (lf 136904835915945) (lf 102265185058846)) (node (lf 12550627475) (lf 696397) (lf 9298276040562678857908) (lf 15369453626)) (node (lf 1417379) (lf 132505178579089) (lf 3326259) (lf 1417379)) (node (lf 132503030849681) (lf 123709622493337) (lf 3252619) (lf 132503030849681))))) (node (node (node (node (lf 1204359) (lf 132504104607913) (lf 8265118743802991411352) (lf 3539321)) (node (lf 12013756563) (lf 9150449853405433594024) (lf 9150634525732254580904) (lf 10604027934)) (node (lf 10478020867438799962124) (lf 1745101) (lf 1693419987324829752) (lf 136351925076026)) (node (lf 1482925) (lf 1080987069898653840) (lf 3506487) (lf 1482925))) (node (node (lf 13355901063) (lf 133603213598867) (lf 15101173917) (lf 117657408552976)) (node (lf 30238650327059) (lf 35738222026781) (lf 132507057873101) (lf 14362001443)) (node (lf 18144022470673) (lf 14027399367) (lf 1711436585663037500) (lf 16107044931)) (node (lf 3288670247) (lf 5973385237) (lf 3162443) (lf 3288670247))) (node (node (lf 11476885643) (lf 16443187381) (lf 860261) (lf 123155503644696)) (node (lf 84626873552489231146975240) (lf 106115557073053) (lf 132506990739632) (lf 15033811040)) (node (lf 53328528744465) (lf 128656552321162) (lf 3514795) (lf 136354475212896)) (node (lf 129205167055019) (lf 972895731106496662) (lf 3539287) (lf 129205167055019))) (node (node (lf 6493974569610265067656) (lf 35737953558553) (lf 127558852591782) (lf 123155772080156)) (node (lf 87421711769747) (lf 864793395251757214) (lf 66528306159669) (lf 126456051843126)) (node (lf 319523) (lf 183623408467982) (lf 3227941) (lf 138553901154406)) (node (lf 11879702699) (lf 53332287234073) (lf 3506535) (lf 11879702699)))) (node (node (node (lf 1335443) (lf 1466419) (lf 1843413) (lf 3391869)) (node (lf 46732801187861) (lf 11584825526706189451290) (lf 7315742795) (lf 131951999451166)) (node (lf 12684861589) (lf 6912925767) (lf 136905573990584) (lf 123158187999296)) (node (lf 1368103) (lf 63227757748243) (lf 3375425) (lf 1368103))) (node (node (lf 92919001391241) (lf 4094074931) (lf 193520556769360) (lf 133050571571216)) (node (lf 87421443301523) (lf 68723839311925) (lf 139104396091565) (lf 15704809578)) (node (lf 35736342749209) (lf 14564335817) (lf 16980484285) (lf 123159664394326)) (node (lf 11879653543) (lf 14295916693) (lf 3440975) (lf 11879653543))) (node (node (lf 112710479126669) (lf 1396146674501828630) (lf 1908965) (lf 131951596797976)) (node (lf 119309428007063) (lf 7084401006900703232156) (lf 7852679267) (lf 15704899690)) (node (lf 88521357598865) (lf 14027432139) (lf 3424537) (lf 15705350250)) (node (lf 1417261) (lf 1777753) (lf 3440993) (lf 1417261))) (node (node (lf 7674638256168252833928) (lf 136901614297269) (lf 62129454243881) (lf 133051376877596)) (node (lf 10537361555) (lf 1441187618644951072) (lf 136905641320661) (lf 136351656640566)) (node (lf 1368227) (lf 6510223433) (lf 3162407) (lf 133057014022256)) (node (lf 1450033) (lf 119311441764505) (lf 3285391) (lf 1450033)))) (node (node (node (lf 2617368583) (lf 63225878470707) (lf 2072789) (lf 85771570872336)) (node (lf 117108525703317) (lf 12550824107) (lf 129758144315562) (lf 1425443)) (node (lf 1288047087694594070) (lf 118210990497927) (lf 1024059) (lf 131954281152576)) (node (lf 10847144904496058220550) (lf 118211795902611) (lf 3506497) (lf 10847144904496058220550))) (node (node (lf 2885787659) (lf 7852204085) (lf 15101206689) (lf 86871619387416)) (node (lf 118208171548823) (lf 106115557187741) (lf 9298240007367613317292) (lf 16644333688)) (node (lf 53330676293663) (lf 14564270217) (lf 3227907) (lf 133055269191766)) (node (lf 15637815465) (lf 1761367) (lf 3162451) (lf 15637815465))) (node (node (lf 2080497675) (lf 101717107957911) (lf 1612345848116297798) (lf 86871887822876)) (node (lf 7969822186296669536392) (lf 1581231) (lf 134706483716307) (lf 16912859260)) (node (lf 123705863938201) (lf 14027432077) (lf 3359007) (lf 16242221170)) (node (lf 7315267629) (lf 53332287348809) (lf 3539297) (lf 7315267629))) (node (node (lf 5570224147) (lf 106115288703129) (lf 132506789404873) (lf 10940039198)) (node (lf 10671579283) (lf 614467) (lf 134706483601589) (lf 117660227125306)) (node (lf 434217) (lf 62128917192721) (lf 3309867) (lf 138555109113976)) (node (lf 132503030849709) (lf 119311441666201) (lf 3506545) (lf 132503030849709)))) (node (node (node (lf 10134610055) (lf 133603213615283) (lf 2072733) (lf 100065222246416)) (node (lf 47830433718291) (lf 846779546229620890) (lf 68727060930637) (lf 12482723875)) (node (lf 10671579279) (lf 126457260597382) (lf 1702428836518248506) (lf 14362001475)) (node (lf 127005875364007) (lf 133605092909203) (lf 3227973) (lf 127005875364007))) (node (node (lf 13624254603) (lf 12685058227) (lf 133606435250403) (lf 102264782405656)) (node (lf 118208171532423) (lf 139100906021037) (lf 1657386792527724592) (lf 12483674170)) (node (lf 35736342732817) (lf 5167996939) (lf 3326211) (lf 126458870415456)) (node (lf 129204361732267) (lf 1540279456911376406) (lf 3359063) (lf 129204361732267))) (node (node (lf 87420906365063) (lf 1515577) (lf 128108608643271) (lf 102265050841116)) (node (lf 17044376608787) (lf 1532063) (lf 134156727763122) (lf 117659958689846)) (node (lf 123705863905425) (lf 5436399631) (lf 3490079) (lf 16913309820)) (node (lf 12685025453) (lf 66526426882073) (lf 3342691) (lf 12685025453))) (node (node (lf 12013707411) (lf 136902151184553) (lf 136905372803273) (lf 105563719991326)) (node (lf 12550627467) (lf 11953940565911115726914) (lf 2039929) (lf 126456320278586)) (node (lf 1482915) (lf 132506252353737) (lf 3424565) (lf 1482915)) (node (lf 106114751766673) (lf 136903762026649) (lf 3375481) (lf 106114751766673))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x128a3bcc39b0789 0x7d436044498892 0xdc41b044a38c3a 0x59c0b684588ef7) (w 0x1dfe197830a8efb 0x17823c0c4a30981 0x184c2ab47838c26 0x1e1608b858f0aaf)) (q (w 0x165a2ccc5490b31 0x1e1e2af82ef0a8e 0x164c3c4c6030c01 0x11823c6c5030f17) (w 0xfdc185478f887e 0x180430185ce8f23 0x10d23c9c4350c03 0x11b42804795826e))) (q (q (w 0x1e662ab85ca8f2f 0x184c2e5479b8236 0x115c3c185fe8f3b 0x162a3cfc46d0f2e) (w 0x15142f2458b8c26 0x1e8e0d984888f43 0x17c21a7c34f0efd 0x15242b047a58c26)) (q (w 0x19e40e3867c8a93 0x1e9e05c83ca8ac3 0x18a23c0c46d0f01 0x423d4c1370266) (w 0x9323d5c173044e 0x1e942f047ad84d2 0x1ec6193831e8f5f 0x1ece09880a10235)))) (q (q (q (w 0x14c23dac23d0451 0x1c723dbc1db03ba 0x13123dcc70f0826 0x13b426f47bb894a) (w 0x1efe23f850a8f7b 0x1f0616c82d70cf1 0x165c3e1c5d50ba5 0x16c23e3c4330f8b)) (q (w 0xdfc21c45b18bea 0x16ce2ea85b28f93 0x10ca2a1c5430b05 0x3cc00845838f32) (w 0x3be07a86a101de 0x42352c6a50021 0x1a8400846ab8d56 0x1094210830a8d43))) (q (q (w 0x10961f787908843 0x14c23c8c7c505d9 0x62c2288453059e 0x184c2c047cb8312) (w 0x1f3e3c585048f9b 0x161a3e8c7cd0b1d 0x151e2af82510a8e 0x156c2afc6030b81)) (q (w 0x16fa3e9c3bf0b83 0x150c2ad45bf8c26 0x1a7634e80108fab 0x1c3436f82690e71) (w 0x1f6620d830a8faf 0x1b8436f83d90ddd 0x1f762df85ca8fb7 0x1d1a307c6110c1d))))) (q (q (q (q (w 0x1f7e370870f04d2 0x15a410c853b0af1 0x1ccc354818c8a77 0x1aa62ce82fe8ad3) (w 0x1f8622884530a61 0x1aee3af86bb0319 0x15060bc85410ad9 0x8d617f82350b4a)) (q (w 0x13722b6c4ed0a1d 0x13723f1c44d08a6 0x10fc24a47e589da 0x184e30985ac8fcf) (w 0x13b428547e98b96 0x1fb62d8855c8fd7 0x1e842e147ef86ca 0x19e43f7811a8fe3))) (q (q (w 0x1b143e9811a8fe7 0x180c2d747d38cf2 0x1a44111867c8feb 0x1fde34a85130a2e) (w 0x1fe615482a70ce5 0x1fee33782a70e09 0x1ff632d82b50dad 0x423c3c7870235)) (q (w 0x114c26d47ff8d32 0x1ec42654801889a 0x6bc0d984ca8f63 0x113c229850c9007) (w 0xcbc19a84ca900b 0x20262a285f2900f 0x202e36283d90da9 0x20360c08187050d)))) (q (q (q (w 0x203e05f80bd0021 0x14ca25ac4510969 0xc2b188118c12 0x11ac281481382f2) (w 0x205e1f48504902b 0x14ce29a85330005 0x10aa29ac0f70d55 0x9a432948198756)) (q (w 0x9a4360465384ce 0x124a40ec6bd1037 0x9ac40b481f8876 0x110a40bc3e90f26) (w 0x141a221c175089a 0x129424a482188da 0x16b63d285ac9047 0x15162f985450b29))) (q (q (w 0x1f622f9c2690cfd 0x1f4412747a5882e 0x2c41e347d185d6 0x11dc26247d9884a) (w 0x16de30485b6904b 0x1c6a2d3c6090b4d 0xe6c206482784d6 0x20ae30185e29053)) (q (w 0x1982416c4110615 0xa41e642ab8556 0xec4185482f804a 0x20ce19483c89063) (w 0x131426481b7090d 0xfac1f8830a890f 0x20d6200830a87d7 0x103241bc40f1059)))))) (q (q (q (q (q (w 0x18e40084839868a 0x20ee2a1824e8c73 0xbfc00188110b39 0x84410a88129023) (w 0x14b412484fc842b 0x14b61d583c88493 0xc2a0bdc17b0021 0x99c31d483d86fe)) (q (w 0x1134220483f8d7a 0x1e463c884308883 0xf22420c5d50bed 0x10943d348438736) (w 0x21161da84da8f4f 0x20e436748478732 0xf6c21848398a32 0x142c0dd850e9093))) (q (q (w 0x20ce41983cc8377 0x134c29dc53b02f1 0x1e6421842338466 0x21361a8840c9097) (w 0x136a427c0a3022d 0xad41754851887e 0x1f3e3e782ea90a7 0x132a42ac7e9085d)) (q (w 0x1f7421a485788ea 0xff41854859877e 0xfec41a43fd8806 0xde61bc883c87f7) (w 0x4643ccc7990869 0x20f60718116906b 0x11b41f487930a0d 0x174e42085d28f27)))) (q (q (q (w 0x1b4a420c3710865 0xd8242dc5130736 0x217e21a885d8fd2 0x45c3eac7d5049d) (w 0xef42e0811a90c3 0x218e3cc81168b83 0x118a432c3710979 0x4c431d486788f2)) (q (w 0x21ae035861c90d3 0x219a2d2c5a505fd 0x6760c684b7033a 0x1602433c0bb0c75) (w 0x160612784310f3a 0x16023e0c7c10d81 0x1af4360881d026e 0x2940a488588b03))) (q (q (w 0x12f43d7845690db 0x17162ea85c48f5f 0x10e22eac1cb0f55 0xc7c1e2486f82be) (w 0x21ce28b86be90e3 0x214a43ac2df0cf1 0x162243bc5d70b32 0x9c1e445898b36)) (q (w 0xa644394879878a 0x105c1da84df0dae 0x12444234299881a 0x174c21742998532) (w 0x21e4438487b897a 0x21f61ac830a90e3 0xeea14cc6cb0532 0x2b408b487f861e))))) (q (q (q (q (w 0xa641cc887c9103 0x57c31d42998d96 0x1764304859c9107 0xe64185459d85fe) (w 0x221623684568bb3 0x221e2e7855f0779 0x11f423181b10a21 0x222e12a84dc9113)) (q (w 0x223623e819b08c5 0xc722cfc59f05fd 0x1184447c4630052 0x11843d184689123) (w 0x224e23a850a8f47 0x207413581610c75 0x21a433c48958d7a 0x4440780b110d3))) (q (q (w 0xcf424b46998d32 0x225e42986c0901f 0x1b5c24b829b10e5 0xa6442683430f4a) (w 0x1afa14dc6cb0616 0xb6c439489985be 0x227621d84569137 0xefc3eec7dd085d)) (q (w 0x168e2d182fe913f 0x13f2450c26d0c75 0x228e26d84e10482 0x2296136813b05d5) (w 0x10bc453c6010a01 0x1f02454c53109c6 0x18ea455c1310292 0xf3c1f483c90162)))) (q (q (q (w 0x22be3f48432915b 0x1032458c3ed10e1 0x21d435f48b381fe 0x16141278517015a) (w 0x115c35e85e50bea 0x143c235825f04aa 0xc3c10783b10a16 0x161636688b10d8a)) (q (w 0x125c206829d10e5 0x105c2c286d6853b 0x13bc26d843b09be 0x21543bd45858536) (w 0x17d616486c08bcb 0xa6a439c0ad049d 0xec414d48b1876a 0x1ebc291879e916b))) (q (q (w 0x1b34368846d06e2 0xda442a83608a47 0xa7419e8523090e 0x1b3436a86cb061e) (w 0x103c363880b0d8a 0xa7420b86d6853b 0xa6c14c88b510e2 0x136c21d84df0b0a)) (q (w 0x21dc218429b9162 0x1b3444286d0853b 0x207413688668a47 0x1fd42f145858d82) (w 0x178e36885230ef6 0x17922f0c79d0bc1 0x103419e830f06e2 0x1e76187877a8bcb))))))) (q (q (q (q (q (q (w 0x1e7e14d843f1089 0x1e7c3fac3430615 0xa6c21f84930d96 0x11d4262429b8532) (w 0x211602a81188f3f 0x1fbe02a87ef0231 0x692220c1750881 0x114c27d41a582de)) (q (w 0x8ae0b9822a89f7 0x8a20e6c1710399 0x114c27e422982e6 0x12ce22884b289fb) (w 0x12da244c44f0911 0x5cc3da44b788a2 0x9261da82488f6b 0x11ca0b4c1690379))) (q (q (w 0x112c27541bd888e 0xd0617b8340888f 0x65210cc16b0431 0xbe41c8419582ce) (w 0x65e0b381968723 0x8ca0b6c16d0879 0xf6c43642338896 0x676004819c887b)) (q (w 0xa225c53d0005 0x14dc00144738a7e 0xe29c800289d7 0x5e229bc56302f1) (w 0x159c0bc45398aca 0x5e62b581788a7b 0xbfa11dc57f0475 0x183428f42ff8b42)))) (q (q (q (w 0x14fe30885548a3f 0x8ea2a7c6030a9d 0x166c2a8423b8c06 0x1556304856e8aa3) (w 0x176a29cc60b0a71 0x17f42b945638bfa 0x13ae2fe84ea8acb 0x167a29ec5fd0a79)) (q (w 0x17bc00145678bfa 0xbfe2f782fe8007 0x16ea2a6c5c90a99 0x1724225456b8b92) (w 0x15be2e485a28897 0x11ca2b9c58d0af9 0x5bc00844738b1a 0x5fe0bf801082df))) (q (q (w 0x420bac1750021 0x5cc008417182e2 0x5f60be801082e7 0x422bec6770021) (w 0x1acc008457f8d5a 0x166e32c80108b1b 0x422cfc6b70021 0x186c00845a18d5e)) (q (w 0x26004818c8023 0x632006c00d0319 0xbec0b6400f801e 0x114c124416d888a) (w 0x8ce0b58232831b 0x115a0cec4510339 0x176414d42498fe2 0xf4c2b745a38d96))))) (q (q (q (q (w 0x95c3da45bb87ba 0x1b2c207830a84af 0x3400481728b93 0x176e15382ea8bb3) (w 0xbba2f7c3590991 0xb4c35f45fd84da 0x19e417186bc8c07 0x1f4a304c0a3014a)) (q (w 0x112c2bd460b80aa 0x18363f786788af7 0xeb626e83ad09c1 0xd9c308c7ed0231) (w 0x132c0f084b48c37 0x1ff417644b5898a 0x11cc2ef46598946 0xbbc3c585068cef))) (q (q (w 0x132426281ef08d6 0x3c00487fe8d5b 0x63c23346af801a 0x184630883628d67) (w 0x1afa35bc5150d9d 0x10442e4478b85b6 0x1fc618683608fa7 0x1b2c13c827f0d5d)) (q (w 0x12f42d6836090ab 0x1fc63f883c48b5b 0x126c433c1dd096d 0x21de05283bc90db) (w 0x1702458c49d0979 0x17061ef80a3025a 0xf2443c80810ffd 0x19e402a85c0916b)))) (q (q (q (w 0x17060b081530c76 0x1b4a45bc2db0d79 0x2e43ff48b98a26 0xc3c22b47d98fb2) (w 0x128c2fe863a9177 0x48c0ae81570d82 0x11ac262415d82b6 0x1abe36586ae8bfb)) (q (w 0x6f245ec1430f21 0x2dc1e441ad835a 0x13040d48502837b 0x11dc230447188e2) (w 0x692460c315117f 0xc5423048c38176 0x231e18a83ca918b 0x1312460c43f1181))) (q (q (w 0x131a464c32b064e 0x132a465c4c90662 0x10fc45148cd8416 0xefc00a8366919f) (w 0x161417743118622 0x124a468c3cd0d82 0x8dc22348d3887e 0xe5426d44478a0e)) (q (w 0x111c28048d589e6 0xec00a8472888f 0xe4246bc36506c2 0x23661dd83bf00ee) (w 0x1f0609581430f81 0x1dc1c888d70b79 0x1e3a03bc3bb077e 0xbfa46dc29908ee)))))) (q (q (q (q (q (w 0xe2c2dc829b0642 0x1b0c36483bb11b2 0xc643ff48d98da6 0x14040d6850491bb) (w 0x237e186878e835b 0x129c470c3430925 0xd8401d834091c7 0x2e443448e586ca)) (q (w 0x196a34cc699017e 0x168a434c41f0f82 0x11dc46988e78686 0x1872474c78f11b6) (w 0x48c01e804300d2 0x10bc21887ff06e6 0x173c19683270632 0x234c24d855f0532))) (q (q (w 0xe2c1d084090776 0x10aa01ec30d087e 0x1e92475c82901e6 0x1312476c7bb08ee) (w 0x1f1421848ef8a52 0xa6a478c2eb0f8b 0x23ce36588cf0606 0x11dc419825d08cd)) (q (w 0xcd41e2425d862a 0x23d614d83150f1e 0xd14180830311d5 0x230a475c39b0536) (w 0x1e9c1e58467035e 0x106c18a84771196 0x6be25286cb0f4a 0x23243ecc7d9078d)))) (q (q (q (w 0xd1420486cb0f4a 0x6bc22184930686 0xc543d241af894a 0x20a247bc3c51187) (w 0x13541de40f381e6 0x172c2c485bf049e 0x1ab41b484350bae 0x1af433c80ad026e)) (q (w 0xb6c16f86c1103a 0x144c36b84a505a6 0x1464367851b0d7e 0x1afc07f883891f3) (w 0x146c3c548398a36 0x11ac35987ac91f7 0x2074282850709a6 0x1b0447d84d38d7a))) (q (q (w 0x1e242eb858905a6 0x1afc359c42f0b9e 0x23e436883710a36 0x1e9407e88dc8f5b) (w 0xc343bd833d081a 0x172c30988390f5a 0x144c36b86cb085e 0x1b441b8851b0d7e)) (q (w 0x1e5433c47ad91f2 0x18143cac7c305be 0xb6c26986c091bb 0x146c35f82d30daa) (w 0x1f741dd44d38da6 0x161c269830d0fbb 0x1eb41c588dd0f2a 0x202c47c86d106e2))))) (q (q (q (q (w 0xb4c36086d50d8a 0x134e369851b0d7e 0x1e241dd84d10f2d 0x10bc2e585cf0b7e) (w 0xc3c47c86d106e2 0x1b1436a84d30d9a 0x16aa268c6d31016 0x23b436844d391ae)) (q (w 0x161e365836906e2 0xa640ee8301096d 0x1e5621f88d30936 0x1ffc0d1831908d1) (w 0x1e520d1c43f044a 0x102401e88d311b6 0x1eb640586c511e6 0x236e234832b08c5))) (q (q (w 0x73400381810349 0xd140d182970452 0x90429488d30fce 0x1e9446d84e109b6) (w 0x21ea0d1c43f0d96 0x127423586d106e2 0xf4469878f11d2 0x1b143d681a30812)) (q (w 0x220201ec4d11016 0x3ec33c812b1096 0x86412947ad81ba 0x14142388265032e) (w 0x15d41c883a5035a 0x112c2de85eb0af2 0x37c1af84730006 0x46c1de8311077e)))) (q (q (q (w 0x16fc4048789022e 0x173c2a485890c26 0x10c42eb85cb0ba2 0xb7c33c812b015a) (w 0x103419e83470066 0x1b0c16d86bd0f5a 0x202c36286d50d2e 0x1afc2688455099a)) (q (w 0x1e94190841b0a3a 0x1b5c20f865b0d96 0xe01e86cf0a2a 0x2b4019c8870861) (w 0xb7c36086790286 0xe2c16d86bd05a6 0x1afc20f865b0006 0x1b3c28a851d0dae))) (q (q (w 0xe40586c5007a 0x10ec24885fd08ad 0x1b3c14d83031146 0xf636586d70a2a) (w 0x1b0409582a70f21 0xb8c16a81ef0cf2 0x1e5a0d6c4a51196 0x1e2403b83bb074a)) (q (w 0x172c2e786130b7e 0x9961878371085e 0x1b3a188c89b0dad 0x196c3c5851d035a) (w 0x1b2c18887a5083e 0x1ab41b4885e835b 0x1b0440e8679026e 0x12441a3c2d305be)))))))) (q (q (q (q (q (q (q (w 0xc0c36a86cb1146 0x6b4187833d0536 0xc36682650da2 0x1b54362880b099a) (w 0x3d420686c30d2e 0xa6c18083030856 0x10b426885150d9e 0xd7e36b85170d7e)) (q (w 0xe96056820f0b01 0x14c2238c2a71179 0x81c35784f5058a 0x7bc23886c10402) (w 0x147436784a51196 0xc3c252834688e3 0x1b0c34b82650da2 0xe9433c43478d7e))) (q (q (w 0x1af416982df09c2 0x103419e83470882 0x196c23886bf0f5a 0x1af41af87a5083e) (w 0x99436886cb035a 0x134426680030d9a 0x1a5c36a86c51016 0x4dc21841ad8d86)) (q (w 0xb4c16f86c10cf2 0x145c35f855f0b9e 0x173c21888690dae 0x6b41c583bb0abe) (w 0x1b1400186cd061e 0xc6c1e540039016 0x99646483c4835b 0x1b5c23884a5079e)))) (q (q (q (w 0x1b4c28e86cf0a2e 0xbf422343478a36 0x15042f685fb0892 0x141c0eb81a9046e) (w 0x20243c484c10f2e 0x10bc43d85d10b9e 0x160c08b423788da 0x19e4071812b06bf)) (q (w 0xf2431d809b016e 0xdc411b83cf07d2 0x1b3432d83470da2 0xe6c0d187a5083e) (w 0x147436986d70d9e 0x1b24365851b0a2e 0x1f0435641a38d2e 0x82c1e386c10b0a))) (q (q (w 0xdcc3dd861d066a 0x129446488cb06d2 0xd1e16988d08417 0xe9619783350f75) (w 0x175c2cc87c1068d 0x7bc464820b085e 0x146436784a51196 0x82e36985130dae)) (q (w 0x124c22185870d65 0x68c35f820b0812 0x232420f865b0daa 0x1b5c36587a5094a) (w 0x1b4c28c86cf0a26 0x6bc31d83e90006 0x1b3c00186d5074a 0x144c36b87a50a32))))) (q (q (q (q (w 0x6520d7c6cb0da6 0x22a42aa82b91036 0x12740d483130a6e 0x141c291845903ae) (w 0x133c27384c1097a 0x1acc366879708da 0x144c36b86970d92 0x1e5a0ebc6d106e2)) (q (w 0xc5429186cd099e 0x20243c481d7061a 0x172c2e885cf0f06 0x1b441b881d7885e) (w 0xc4e36587d88417 0xc4c18b88ad0ffd 0x82c1e783e90c76 0x75c369420b9072))) (q (q (w 0x93a0ebc6d106e2 0xa7c189c589041e 0x125c219852f0bae 0x1b040e586bd0286) (w 0x1ffc04d80bb0b0a 0x1b2c3d383cb05a6 0xd1e16986c08177 0x22c424c43c78286)) (q (w 0x1b3422181cb08da 0x2ec18b83150ffe 0xf1c21985d11012 0x75c1e783e90c76) (w 0x82c1ce84090816 0x196c0d786d106e2 0x1b3c3d2841b083e 0x1b4c28985190dae)))) (q (q (q (w 0xc0d186bf0d96 0xcd426240bb8daa 0x124446483c5065e 0x228c21580f51052) (w 0x1b3c14d83010606 0x10b436586d70a2a 0xe9413241af8736 0x9ac12741d7894a)) (q (w 0x82e10782230d7a 0x162410588ef09bd 0x18ec45584310bae 0xfdc19783350136) (w 0x2322132c3c5079a 0xc5422084db0a52 0x9921e3c39b03ae 0x1e941e383c5079e))) (q (q (w 0xe6c36a86cb035e 0x18ec1358792835f 0xf141e683f70d32 0x20a419e85e3061a) (w 0x228c215843b01ea 0x23ac18083030d9a 0x1af4367829b11ea 0x1b2c36b83110a2a)) (q (w 0xdc41cd842d0daa 0x205c45b42658da2 0x162410584df09c6 0x10bc31d85d7027a) (w 0xf341e783f70136 0x178a105c371078a 0x8dc43d848f091a 0x11b41b886970d92)))))) (q (q (q (q (q (w 0x1b3a11bc6d10d9a 0xd142f185ad091a 0x1ffc07f8829067a 0x1b342368237115a) (w 0x82c1868317062a 0x14843d2841f0cb6 0x6bc368837104ca 0x1afc05d84cd0736)) (q (w 0xc36a86cb0346 0x2ee3c682ea8007 0x68e05c80b10ffd 0x236c18c88030349) (w 0x1b020d7c43f11d2 0x1ff4452420b8cb2 0x9961a382378cb6 0x196c360813f0415))) (q (q (w 0xc46169820b8c3a 0x1b0410582371105 0x102e3c786cc878f 0x9920aec15d078d) (w 0x2941df85c70b32 0x10541e784030c76 0x1af43e9837f0872 0x16f41c8426585b6)) (q (w 0xf0402c847307a6 0x46c07080df077e 0x16fc43a8881015a 0x196c429858f0aae) (w 0x1af434b86c3082a 0xb6c36a88950246 0x182a1e3c0030d8e 0x18ec30e80ad07be)))) (q (q (q (w 0x54c0b081630cf2 0x99409183c70d82 0x1af40d786cd061e 0x1b1436a837f05b6) (w 0x145c35f85150d9e 0x1b5c28986d30fa6 0x233a0d7c0030d8e 0x99636587950812)) (q (w 0x18ec3038599046d 0x8de1e784030a0e 0xe0410585450f01 0x228411b43c786d2) (w 0x11b41e384390806 0x1b5420a82650d9a 0x1b0436887d30606 0x144c36985150d9e))) (q (q (w 0x6bc00186c70dae 0x1b5c28b86bf05a6 0xdb424f84bc846f 0x23642748796878f) (w 0x5b42ee83c70b76 0x1b34187846d0a46 0x1e0c3c4880904ca 0x163c2c985950b7e)) (q (w 0x1b5436186c902ba 0xc0c28a86cf0d8a 0x1b5c28986d30fa6 0x6bc36880030d8e) (w 0x23cc3664265846e 0x17043f9838b061e 0x1874051805506ea 0x5840b186790c76))))) (q (q (q (q (w 0x8dc091826502a6 0x1b4c36781af0da2 0x1b5436285130a2a 0x54e36b80030d8e) (w 0xf120d7c8b90dad 0x1f4c1f8832710b6 0x1f4c1f886d70872 0x8de00186c702a6)) (q (w 0x1afc132c0ff1169 0x1e0c01e85171052 0x161442986cd0b1e 0xf2432d830d062a) (w 0x1b541cd8415078a 0x1f4c1f886c10dae 0x10dc0918153035e 0xf600186c7046e))) (q (q (w 0x10ec18683150a45 0x1b2c1cd88a3078a 0x163c3c183030daa 0x8dc01e86d102ba) (w 0x1b540d787d307e2 0xf600186c702a6 0x1b5c01e85170c05 0xe00186c70826)) (q (w 0xf620e84190615 0x124c24d835910cd 0x23942d386a882a7 0x1b4423f87ba82bb) (w 0x6920d7c36906e2 0x8de23184610052 0x1b4c33c851b1131 0x144412c82368833)))) (q (q (q (w 0x143212cc4631112 0xf0221bc2ef04be 0xc2a1c7c38f0152 0xfb4185444788fe) (w 0x11ec46243ed87ea 0xc541ce83c48893 0xd0c1a2830b0ffe 0xca444844598d96)) (q (w 0xffc185447188c2 0xd4c3bf43ff880a 0x10243f8448d8762 0x6d4357448f867a) (w 0x11ec0128466899f 0x116418581ad0636 0xc2a0d6c6cb0686 0xa0428844598956))) (q (q (w 0x1abc10086c089a3 0x232c0f781b505de 0x9bc28644e784be 0x15c40cb44e989f2) (w 0x94429c8059032f 0x7cc0f882ad0236 0x1af417782eb015a 0x1b2416982db0d82)) (q (w 0x152412f84550d2e 0x166427386d10b12 0x4ac0d784330bae 0x1b2c3d2841f0cb6) (w 0x68c06044e78006 0xe7416d81cb004a 0x23dc24b83cb08ce 0x139c36281ad062a))))))) (q (q (q (q (q (q (w 0x144428582470a52 0x1b2c20b87a508f6 0x1af2060c0030226 0x9cc360863b087a) (w 0x12520d1c8550506 0x19c30e41ad8526 0x1b42149c05300aa 0x10f6235847f097a)) (q (w 0x12640e181a30d5d 0x142c28884f90a52 0x16ac472834b087a 0xcf402b805908e6) (w 0xc3c1b08365071e 0x30436686970d86 0x20242e585bf0c26 0x196c09584330ba2))) (q (q (w 0x1b2c3d281af083e 0x21aa0d1c0030d9e 0x72c029805500a2 0x12640f7811b0386) (w 0xf2c24e84c10136 0xce4198843d0da2 0xc235847f0656 0x1af414987b2871f)) (q (w 0x6d40dc863b02ca 0x2154028828304e6 0x12640e181cb0d5e 0x142c28884f90a52) (w 0x68c362848f071e 0x17442a486131012 0x4ac21985d70b96 0x106c20f81af0cb6)))) (q (q (q (w 0x1b2c06084430f4a 0x1afc20c81130d8e 0x1b5c28c86cf0a36 0x30600186d30a26) (w 0x68e09880a310b1 0x119c0c78253116d 0xef418784d50d9a 0x28c0d185890b7e)) (q (w 0x18ec36285d70b96 0x101419a83f5085e 0xf3c3d281af0652 0x1b5c35f86cf0182) (w 0x1064289851b0a32 0x1b4c00186cb0d8e 0xa4e23985aa8183 0x1b4c28984130dad))) (q (q (w 0xc1c2e440c18182 0x29435e438f8606 0x106613982830c76 0x1aba273c3790f75) (w 0xa6a291c2cb059a 0x10fc19484710786 0xcac1e243c38f1e 0x8da2aac29b0a8b)) (q (w 0xe6c2aa45719112 0x11ec47387948aab 0x15e61d084e08aeb 0x1e9212cc43f04b1) (w 0x174c21945818d96 0xb240a186c08b07 0x90c29186af0cb6 0x161605081168a47))))) (q (q (q (q (w 0x161e36583350f49 0x1e922d3c3530615 0x1516365839b0a8a 0xe6c1fa829b0d6d) (w 0x115a2d6c0c10006 0xeec2e187a1103e 0xd0c46986cd061e 0xa6c14c85a30716)) (q (w 0x11ac19a86b70b77 0x16b436280c1079e 0x19e407d85e48b83 0xa6c202863b0346) (w 0xe2c3ee41a3879e 0xdc428b86bf0346 0x1b3418783cf0d8e 0x30400185c10786))) (q (q (w 0x18ea0d1c5ad0d8a 0xa6c2e4c4050c12 0xf3c1dd83bf0716 0x17961e7842e8bc7) (w 0x18ec2788149086d 0x82420286c10d5e 0xa6425481ef119a 0xdcc26284cb0c3a)) (q (w 0x16642e785e506d2 0x1b442f185c70abe 0xf0c366830f0346 0x1b1406086c70006) (w 0x1b5c35b85c10b5a 0x10de16d883e8347 0x68c00183f50b01 0x16ac17e88e48b5b)))) (q (q (q (w 0x184c2df88d700ee 0x10bc44f85cb013e 0x18ec1e186cd061e 0x16042028335035e) (w 0x1b0c24585ad0d8a 0xf3c36384cd0d2e 0x27e06081a30006 0x21d20d7c41b07d9)) (q (w 0x88c35e824f015a 0x16021e1c25f041e 0x137c1c583bd0b92 0x172c2c485bf0786) (w 0x1b1427683cf0bae 0x1aba0d7c6cb035e 0x12bc10483c384f6 0x22ac26284cb0c76))) (q (q (w 0xdc41b986d10c3a 0x6bc217843106d2 0x161c286851d0d7e 0x68c27683cf0d8e) (w 0x27c36780030182 0xc34187840a813f 0xeec1c684d28347 0x184c2df88d911ca)) (q (w 0x227c43d85cb093e 0x1b3c34b86c3085e 0x4dc02d41af86e2 0x10cc2a680170296) (w 0x1e0c3e185dd08b6 0x1ebc2f885f702da 0xec0ae849f078e 0x1b0c364879d06ca)))))) (q (q (q (q (q (w 0x6bc1e883d706e2 0x16740b6405b861e 0x17c422b83c70817 0x15362d786131056) (w 0xf442a6805b068d 0x1b3418781af07ae 0x1b0c36484b90aea 0x1b1423586d7099a)) (q (w 0x143a02dc6cf0aaa 0x135c31d81c30786 0x238c1a183db092e 0x168c2dd829b0532) (w 0x1b14235848108fe 0x16c36841af8aaa 0x1afc28a86cf035e 0x1dea02dc6d70a2e))) (q (q (w 0x23243688371115e 0x20a4270833d0922 0x22d43d5830d0d32 0x21e414d83c50792) (w 0x6be363839b11d6 0xbf41c682930681 0x1dc1dd803b002a 0x184c2df877b06ca)) (q (w 0xdc4217889f0b96 0x5540268066802b 0x128c35787fd0062 0x7bc14082830d82) (w 0x138c27885270a22 0x202430784bf0a16 0xa4e36b85d10b9a 0x10ca14cc13710e9)))) (q (q (q (w 0x127c14c85a30526 0xd940ae80530692 0xf441eb83710d92 0xf6c31d84d10d82) (w 0x1a5c26681a3002a 0x1afc0d786c50d86 0x1b5c28a86cf0a2e 0x30404f86c700b6)) (q (w 0xa6421942938006 0x1b0414985b10ba2 0x541ed863b09a2 0x133434b86c306e2) (w 0x1afc0d786c50346 0x1b5c28a86cf0a2e 0xc363809f00b6 0x70c40740158182))) (q (q (w 0x184c35783610952 0x10bc44f85cb0832 0x132c25484ce8527 0x52c3064299898a) (w 0xa7c30e82df01ba 0x131c26c81df0406 0x1abc25481c3092a 0x18ec26882830d82)) (q (w 0xa641b4829307b6 0x1b44285851109e2 0x6bc36281a3002a 0x145c35f85150d9e) (w 0x1b1c04f805b0dae 0x144200ac0030182 0x17d4357405b84be 0xa84291824305d6))))) (q (q (q (q (w 0x175c24e85990a62 0x6be12f842f10f6 0xa8429187c705d5 0x50c2c1429384be) (w 0x107c24e865b097a 0xa0436082930a62 0x1b140d783db0c76 0x6ec36383710a8a)) (q (w 0x13b4285846b0a1e 0xc00a80c1013e 0xa4e2578530835f 0x1b4414dc47f0f49) (w 0x13b428586cb035e 0xc060809f002a 0x70c11e86ae802b 0xcf421d849909ba))) (q (q (w 0x184c3c1836108ae 0x27c40488b0813f 0x1b04429858f0b2a 0x1004287825f05a6) (w 0xc00a80c10fa6 0x10ec24c409f8246 0x1e0c1b08457067a 0x57c41f41af8c26)) (q (w 0xb4c360820b10a6 0x196c09186d70b1e 0x17e42cc820a868f 0x14c21e82d300d6) (w 0xd9424e81e103ca 0xb6c1a38613035e 0x27c27886af0386 0x121419c846b0dae)))) (q (q (q (w 0x1554362830f0872 0x105432d847b0d9a 0x3043e984010662 0x204204fc0150006) (w 0xe406f801707aa 0x213c08d83bf08b6 0x28c2ab85bf0f06 0x163c21b8852835f)) (q (w 0x1b0433c863b035e 0x18740b1815102be 0x196c04f836d06ea 0x1b140918415061e) (w 0x1b3c35f85550872 0xcc436685150a2e 0x1b0c364846b08f6 0x1f4c20083210d2e))) (q (q (w 0x1b5c00180150182 0x79621f8448813f 0x184c24782651051 0x48c36088530b1e) (w 0xc9c32d843905a6 0x10041cd8779082a 0x8ea105c25f0fa6 0x654239808f0426)) (q (w 0x117423780170a7a 0x158c2b2816d08ae 0x23940ae85a90b56 0x183c293849f0942) (w 0x1ff442985910b26 0x105432d82d30d82 0x1b0c36484390246 0x138c19084cd0d2e))))))))) (q (q (q (q (q (q (q (q (w 0x964366825f0a16 0xd841b2803b0f06 0x82c36281a30c26 0x100428885170d7e) (w 0x1b3c00180150fa6 0x30404f86d70a2a 0x187402a8874811f 0x184c1b2808f0702)) (q (w 0x1afc10586c50346 0x1f4c20085110a2e 0x14543678003002a 0x23e060809f0dae) (w 0x105432d82d3112d 0x65612f84390246 0x6541c084150621 0x27c288808f0b1e))) (q (q (w 0x1afc00187d30802 0x23e00a86d70a2e 0x5b401c80df0ced 0x115c08d8117002e) (w 0xf24186809b08b6 0x656266839b0ef2 0x65436281a3035d 0x1e0c30785270976)) (q (w 0x214c2c785910aae 0x19e431d86c10ffa 0x5440af81630cb6 0x10e430e8123082a) (w 0x23c1b4836d06ea 0x145436782590d9a 0x142c28884e304be 0x1a5c36186c9013e)))) (q (q (q (w 0x3043e984010642 0x23e36b8003002a 0x144427882990969 0x1b441bc847f0a16) (w 0xc041c786cb011e 0x5406087d30802 0xe00a84130006 0x21da00ac1dd0399)) (q (w 0x16fc1dd408f87b6 0x236049808c813f 0x1502049c6010861 0x46a060c1f103e6) (w 0xd44418415f815a 0x68e27784da832b 0x136a0d7c47504b1 0xe94418420b8732))) (q (q (w 0x8ee11f82288427 0x99625e85d30869 0x143a14cc8a70869 0xd64262431189f2) (w 0x14421c7c30b068f 0x10fc3d143c384fe 0x94042816e87af 0xd341d38234804b)) (q (w 0x41c08281a903aa 0x5be073869c810b 0x1bba0d4c3f30795 0xdcc21941d584da) (w 0x5be074816e846b 0x23c220cc5170db1 0xc2a136c3e904da 0x1a7221bc4270846))))) (q (q (q (q (w 0x24372800f001a 0x11260f48466887b 0xece1d983a909b5 0xec4416445d887e) (w 0x10f6372843c88df 0x21b2247c2c70586 0xc2a24fc8d3087e 0x117423884a1866a)) (q (w 0x1eac2bc4471887e 0x13c426e44a38d3a 0x9f421e44b5843e 0xd2c25e44bb84ee) (w 0x179c2d9836d06c2 0xf2a1a5c7830be2 0x169a012c3c5004a 0x8a21b6c40d0756))) (q (q (w 0x138426d84bf8482 0xf24194831e899f 0xe6c270431f879a 0x136c12084e089af) (w 0x8a427044d98736 0x20c2291c39b09b2 0x6cc0d24527909a 0x14d229ec46108d2)) (q (w 0x20cc293453581f2 0x5424945458792 0xc5418540158936 0x1556402875a8a9b) (w 0x158e1a183590931 0x86010802308d1 0xf341e483150a4d 0x1400580c28a4f)))) (q (q (q (w 0x159623a84628187 0x17622bac47f0989 0x113c14b8495095a 0x6ec28587b5047a) (w 0x102424d45798a1e 0x13b426d84dd052e 0x62c250850c8b03 0x1604250c2290f6a)) (q (w 0x137426d808b0af2 0xa54114457989da 0x14c41a8823f0932 0xafc298423f8956) (w 0x8f422785d9095a 0x143c0dd850b0f6a 0xa541d98578852b 0x137426d808b047e))) (q (q (w 0x132c25b423f89da 0x14341428181036a 0xffc185834f066a 0xb4c24a849b08a2) (w 0x8fc2508297096a 0xecc26e84db0116 0x1c0c28b8772852b 0xd3e1ba87ee857f)) (q (w 0x238224cc5170e39 0x130214ac29506b2 0xdc413244a186ea 0x12d61ba862884cb) (w 0x188a260c0ad0779 0x15e6387867f026a 0x136a2c0c4a90929 0x1ed40e1849b0812)))))) (q (q (q (q (q (w 0x6ec287823d0bb2 0x22c14a850b089e 0xd8a0e1c4dd09b6 0x112c2bb429586e2) (w 0x34004858c8b07 0x2435045878eae 0x163600786fd001a 0x1a24004800d0af9)) (q (w 0x13ea2cec689001e 0x3c35244fb876a 0x168e3888009001a 0x11a2049c0930a09) (w 0xc3c38645a7887e 0x10fc23145ad8e26 0x16ee187809e8b5f 0x17060df84ad0929))) (q (q (w 0x132a2e4c3710869 0xe7c18f437986f2 0x17362768530863f 0x19c036835700a1) (w 0x12ce1ac84b280a3 0x14c22e8c3db113d 0xe0418544b38966 0x7742ce45e386f6)) (q (w 0x17ae0df85808bcb 0xe1e1c383010711 0x118c23083271005 0x8242ce43898906) (w 0xc406a44838406 0x17d628d86908bdb 0x14c21c2c3530709 0xe0c18545f7894a)))) (q (q (q (w 0x10fc44581c28bf3 0x17f628b86948bf7 0x1e3a300c5170cf9 0x52301c3350652) (w 0x66c0cc82290016 0x13c42ea859d0337 0x182621f84db09c2 0x167423c819b08c5)) (q (w 0x126c24f81dd0baa 0xc720cdc43f11a6 0x66446d84798a4e 0x10fc344859d039a) (w 0xcac23c41998092 0x6640c081bf046e 0x88411280870106 0x10fc34480070116))) (q (q (w 0x13cc3fb82288333 0xc2c1cc84db09ee 0x6642be83190686 0xa5c024843f0d12) (w 0xc6c1cf857c8333 0xc641d0857c844b 0x66427083ad0fea 0x66621f86890092)) (q (w 0xe7e1d083450af9 0x149e26d85291145 0x1a241818319073e 0x182e21f8199092a) (w 0x1c043808308f1 0x6042c0848888f3 0x15f418d819d1122 0x136c27b84f308f2))))) (q (q (q (q (w 0xeb424a83450732 0x6642b1860b0616 0x66a0ccc43f0d12 0xe5446a84db09ee) (w 0x66e21f8307075a 0x8940cd84591145 0x234c21f86890636 0x13cc0ce419b8332)) (q (w 0xc1c1cc84db09ee 0xf4c1ee8566860f 0x16fc47283bb0b52 0xdd425e85f10c26) (w 0x6dc1c5806b0c32 0x12ac34784891146 0xd24471835d06aa 0x8400e83070616))) (q (q (w 0x1a0c448831d08d6 0x122c34386810d12 0x77424e8693061a 0x10fc0cc849b11a6) (w 0x20a4023819a8043 0x10fc0cc849b0042 0x66e0e486788043 0x6de21f81990936)) (q (w 0x6dc2be83a10a4d 0x234c01083030632 0x8621f86890332 0x126c0ee88890b39) (w 0xca418c839f11a6 0x66601084f1087e 0x158c469847d0bc9 0x66418587f51122)))) (q (q (q (w 0x13bc21f8689044a 0x18220ccc02109e2 0x167423e84630052 0x8421f88d303ba) (w 0x1a2418585630686 0x10fc01084f109de 0xc643d586008053 0x10fc0cc84e10052)) (q (w 0x86c0e140298d2a 0x1fd20ccc43f09ba 0xb84287801508ba 0x1374045822904aa) (w 0x70a00ac43f09b6 0xc640cc80150446 0x136c26e808b0afa 0x8421f86890052))) (q (q (w 0x12b43db87e6802b 0x137410d888d0b3a 0xa621f84ed047e 0x540e283450935) (w 0x167421f80210052 0x10fc010821b111a 0x11ec16e85708333 0x17542b1830b0652)) (q (w 0x1a2427784f10452 0x540058005087e 0x70c0cc80210052 0x666010843f0332) (w 0x54002839f0935 0x66427080210052 0xa400a819b087e 0x11dc18540158042))))))) (q (q (q (q (q (q (w 0xc0424f4021894e 0x13c427a80210912 0x167410d84dd075a 0x7240e288d30a7a) (w 0x6cc34480050092 0x543c7843f08d2 0x15f40d081cc8053 0x136c26e808b043e)) (q (w 0x1a5428b85608333 0x11a40c3819909ea 0xa60148015087e 0xa42ce81bf0cf1) (w 0x1e3c21f84690366 0x6841cf4029802a 0x167427a84db0cf2 0x1e3c23481b3095a))) (q (q (w 0xa424a849b002a 0xb741144199887e 0x137433c8187033e 0x6cc244830309fa) (w 0x61c00a878f08d2 0x12540cc8563096e 0x82a0ccc43f0052 0x66423d830b09de)) (q (w 0x158c00a878f0d12 0x820ccc43f0052 0x1e3c3448199108e 0x10fc0148495002a) (w 0x167411083ac8333 0x6cc34485810042 0x125400a878f08d2 0x66e0cc843f0052)))) (q (q (q (w 0x67e18184ef07ad 0x67c451847b0615 0x88426d859d095a 0x11a40d986890116) (w 0x158c24a80150f1e 0x66c0cc843f0052 0x167425684fc8333 0x61c27a84b6833f)) (q (w 0xeb4185847b033e 0x158c0cd819909ba 0x11a40d98029092a 0x1a2421f80150f1e) (w 0xa62fe867c802b 0x66638383df0c7d 0x66e1e2832b10e1 0x67e18083fd0f91))) (q (q (w 0x136c041825b097d 0xeb41d983950792 0x5600a86908343 0x14420dbc1250b09) (w 0x142a0e1c3c50656 0x114c184844f080e 0x1f0c21741c5860a 0x18640a586848417)) (q (w 0x145c378421b8f52 0x88628d86ec843f 0x8160ff82050879 0x36a111c3eb0871) (w 0x107c32e4225812a 0x90c08e811084b7 0x47604a822501aa 0x1a72112c3f108dd))))) (q (q (q (q (w 0x12ea057c0af0166 0x86c2bc427184e2 0x2be05a80ae8437 0x8205ac00f0bb1) (w 0xfd40e1402188a2 0xc1e40088a28387 0x9b208ec14d0239 0x4ac339414d8292)) (q (w 0x1bf42c6426d8e92 0xeb427e84dc8613 0xd560fe83788633 0xd763c7843f111d) (w 0x131a1cfc3730c65 0x1d9a1d9c44f08a2 0x4f433043d3861e 0x124c02481cc87af))) (q (q (w 0x3c2cf43dd892a 0xf7e3ad8009001a 0x5d21f8c4fb0525 0x1134004800d001e) (w 0x118e236850288b3 0x21e2234c39b09b5 0x37c239446f8736 0x1f0c420447981c2)) (q (w 0x12261a288b288fb 0xf241e683291061 0x12de19e840c8957 0x116203bc30f00ed) (w 0x20a225dc26f04e6 0x18e2024c0470092 0x24324800d001e 0x242d044bd8c92)))) (q (q (q (w 0x12fe3a7800f001a 0x13ce007800902e1 0x13ee286852b098d 0x13f6288848d0995) (w 0x149e0c282070902 0xa6c27f855509f9 0x143214dc4ff0aaa 0x130e14d85310986)) (q (w 0x5c44118519097d 0x3c00680090b0e 0x114c27684f908b2 0xa6c10085270986) (w 0x130e16b86ae8537 0xae427ec51b0611 0x116405a87e50b0e 0xb2427f8555001e))) (q (q (w 0x1432162c29b058a 0x120427d452789da 0x81e14d82c5040e 0x12fc28e82d30611) (w 0x9fc13c84a5095e 0xae4298429b840e 0x9fc13c84c28573 0x142414942c5840e)) (q (w 0xb241008207098e 0x1c02103c29b058a 0x1912149c51b0a32 0x1aaa14dc0ad0142) (w 0xb16006800f0012 0x12be0a0813d0c29 0x18fc33e80a30ded 0x18f405186de8987)))))) (q (q (q (q (q (w 0x4c4314429b8536 0x3400844c7825a 0xb1639e82c48023 0x3400780090afd) (w 0x3c2c344fb8e96 0x14661cd85448a13 0xcae19583350ef1 0x14ae193832f0ef1)) (q (w 0x211c3bc845f0335 0x20a4195830b032a 0x94222fc39b109a 0x4bc1754561815a) (w 0x107c332456784ce 0x114c227850a8ae3 0x8360da820c8af3 0x22422bfc30f06c9))) (q (q (w 0x125a230c461064e 0x178a1a1c4a70686 0xff421c85818846 0x189c3328585884e) (w 0x163628b86f68b0f 0x4cc09485870e5d 0x19143998123026e 0x7d42504587825e)) (q (w 0x16760c782528943 0x167e2ab85cb1081 0x168627882790a1d 0x14ca2d4c5e30871) (w 0x107c39d45d58156 0x138c40a45d98b1a 0x17f646587a48bcb 0x45a300c557036d)))) (q (q (q (w 0x20ea304c557051a 0xa2608b855b0512 0xd41d3834d1021 0x10cc21880a70156) (w 0x20f408c8107020a 0x165c2ab853f0f86 0xd6071858f0b22 0x97c3eb84050a1d)) (q (w 0x1e94190803505d6 0x1ccc398871f0e5e 0xa9c34186df0d4e 0x1cba082c4130e1a) (w 0x1a9c398871f006a 0x1e2428183250826 0x1f5c3e782eb0b26 0x41427184ed0e72))) (q (q (w 0x1a0c2c6873b0dbe 0x1bdc2ec8665054e 0x38c30040358e1a 0x4142c78566820b) (w 0x1a0c3328645054e 0x1bdc2ec80350e1a 0x146c39b40358dbe 0x932192c6f7020b)) (q (w 0xd439b424d831e 0xd636f86f7042e 0x5a405380ab0b05 0x14740e88037107a) (w 0x162c29f828f020e 0x38c2c785910aae 0x143c20d83fe806f 0x1f5c082873309da))))) (q (q (q (q (w 0x2ae38682eb04be 0x2aa082c47f06f1 0x1c7c20f8665006e 0xde34186df0d4e) (w 0x1c3401b82a70ae1 0x199415387d0806f 0x191414d8267083e 0x1b7c37b8035006e)) (q (w 0x1a0c386858d0e76 0xb9438686830b0e 0xde23e8596806b 0x21f201ac2d70069) (w 0x1752055c4c9100e 0x109c1fd4107814e 0x12942fe41d18872 0xd601a86c4842f))) (q (q (w 0x8a21a6c43f047d 0x1294264408b8116 0xe9e14d868286f3 0x8a2055c3b10155) (w 0x125a23ec4db0742 0x111a281c1d903c2 0x111e26484cb0962 0x111c1bec37d0bf1)) (q (w 0xd417086c48963 0x91c12185308ae3 0x163619a850e8b07 0x1bda2c8c3831049) (w 0x132a2eac7350a3a 0x19722ecc4770706 0x15ec10c45f984d2 0x1fe03f80d68af7)))) (q (q (q (w 0x39206bc8410ee1 0xf02072c4eb0aa6 0x15ea2a9c2f505f2 0x22022bdc16b00f2) (w 0x13022fec0ad0faa 0xdc431646018b7e 0x1454378460b86e6 0xec419a84068c1b)) (q (w 0x132a203c50f0a1a 0x75431e460f8412 0x209c32041d58ca6 0x29431b461d8ca6) (w 0x13ca313c3b70536 0x9ec287400d801a 0x82405a44f389f2 0x20043ab42098406))) (q (q (w 0x14263ab85088c5b 0x18e631882690c3d 0x219231dc3710e2d 0x8ca2e9c8410ba6) (w 0x11d4288423380fa 0x2400780108c8b 0x4612080b48013 0x90617a82f70c35)) (q (w 0x1baa30dc04b00d1 0x52c30b46499082 0x16fc03b46538286 0x17e433840778c26) (w 0x196604b80da8bf3 0x143232dc30f0dfd 0x4ac330466589e2 0x19e628d86f28cef)))))))) (q (q (q (q (q (q (q (w 0x12fe184851d097d 0xa4c382851d0ed1 0x1c0c23187068527 0x14743b544638dfe) (w 0x147433e46978e0e 0x145c38046998d1a 0x147428a87088d4f 0x9b613686948d5b)) (q (w 0x1abe36c851d0dd1 0x1ace34685150d29 0x1ade18485170d75 0x1afe28d85170ee9) (w 0x1afc38485130e09 0x193c0a487168d8f 0x4dc09886408c9f 0x4dc0a486368d93))) (q (q (w 0x4c409586348d97 0x18dc09e86568d9b 0xc3c3b146cd8d9a 0xfa61f487068d9f) (w 0x185a004c62b0011 0x12be2578635028e 0x18da1f4c3e90c7d 0x1852315c135028e)) (q (w 0x18ae31586190262 0x7fe0ac81ff05e5 0x1f92353c6ad0d4d 0x12941ee46d1816a) (w 0x1ab4353876c87bb 0x1bfc28e87608d4f 0x7fe16381fe8dab 0x56615b815905e5)))) (q (q (q (w 0x1aea15bc3710d1d 0xf6c37b42c78a26 0x200428c46d78c7e 0x117a36fc39b01f2) (w 0x92c313445f889e 0xfc60c383f08c4f 0x1612082c3030209 0x5ac10a458582aa)) (q (w 0x8560c4844682d7 0x67a223c1890961 0xecc055419f860a 0x80e10184468157) (w 0xd8a14ec1430539 0x774006436386e6 0x111e28d862083bb 0x146c31f44b18c5e))) (q (q (w 0x147431f47018ca2 0x28c41e464d8c9a 0x1a5409286728e5f 0x1cce092883c8e63) (w 0x15fa39ac3fd0871 0x154c38f473786ea 0x1bdc1ec86f88e73 0x1cee09286668def)) (q (w 0x1d2e32881250cdd 0xdec2f183eb0a59 0xf7c1ec82c486f7 0x17d433e42c58ad2) (w 0xc2428d850887bf 0x1be428d87448613 0x1dbc28d87028a13 0x17d637b87068a5b))))) (q (q (q (q (w 0x1be437bc51d0e81 0x1b24365867e8eb7 0x51e0a386228ec3 0x1da637981490c7d) (w 0x1c623b5c2e10005 0x51c320476d8a36 0x1dfe28e8714828f 0x195a3c0c41f0cc1)) (q (w 0x554069478b883e 0x19dc33f478d8122 0x16ee2dd85ca8cef 0x195a3c8c1550221) (w 0x19dc3cac143026e 0x1a9409b857c8cef 0x208c0ed83f08f3b 0x208c18c41db87ba))) (q (q (w 0x5d40b8817f02e6 0xf4c28b865a87e3 0x196e172800287a7 0x226043808909c1) (w 0x18523d1c3b110e1 0x166a3d4c14b0292 0x1db437947ab8286 0x19840a086228edb)) (q (w 0xebc06a41418ca6 0x113c22884c48f5b 0xe9e31383a68f5f 0x200c0f4801b0349) (w 0x11dc26584670676 0xcee09f86148037 0x189e09d81450c2d 0x1de219dc33b0c69)))) (q (q (q (w 0xc9c1e247b38a9a 0x36412280988f6f 0x189c19d409981aa 0x189e30e86da8677) (w 0x185e09981290c2d 0x18ac32384c70d09 0x1d0409b8714898f 0x19fa346c68d0c57)) (q (w 0x1d063308641024a 0x1e123e0c12f0c69 0x224a2b3c5670142 0x51431447c989e2) (w 0x17ba3d4c7a90c8e 0xb5c00145ef86a6 0xd4428185ee8fa7 0x1f561c0843886a3))) (q (q (w 0x1f0212bc08304ad 0xe0443747c18252 0xc5e18b87a68faf 0x1a12262c3530989) (w 0x19dc38786670252 0x133c04184e08cef 0x151c08b47a78792 0x1f660fe85d88a8f)) (q (w 0x1f7604880b101a9 0x17ea3f7c4a51195 0x51c38747f189da 0x58c3ea41478f52) (w 0x10bc1b8864e82c7 0x4ec32b464f8862 0x1d063a087c10c6e 0x10e21d5c3ab0f45)))))) (q (q (q (q (q (w 0x1e1a1c0c38102a2 0x1af23c3c05503ea 0x4fc30c47a385ba 0x4dc33d47c18cae) (w 0x116436847d58dc2 0x1f0630b87c08da3 0x7bc029818f03d9 0x1624177811b04a2)) (q (w 0x1a423f9c5990a92 0x12041e147f585b2 0xa6c1d3867a8787 0x92612483ba8537) (w 0x8521d3c2550f69 0x54431942018402 0x85616a803482a3 0xa3dac0550235))) (q (q (w 0xf9c2d247f785ba 0x91c14243e387c6 0xf9e3f68294848f 0x215a3e3c7c705dd) (w 0x45a0f0c79f03c2 0x1ce04e80c900e6 0xb7c3cfc41f0d8d 0x4dc34881430cde)) (q (w 0x1ff607581208fdb 0x1e7a3ffc48d01b5 0x1a44095866f05a6 0x1fb63f6871905b2) (w 0x200606a848d00dd 0x20163f684150e89 0x1d2e402874b0fe9 0x1b1a3fac40302c5)))) (q (q (q (w 0x49c317480585a6 0x10a4210866f0fea 0x1d2c16c8691100a 0x1d2e3f687450eae) (w 0x100c09f87d70c5d 0x1d5c21484210cde 0x1d2c38c87ed0e8a 0x201620a866e8feb)) (q (w 0x1c643f68745027e 0x1b1a404c62f0e96 0x19bc094869105be 0x1fb43a287570b0a) (w 0x20243a587190fea 0x194409d88048d23 0x1d143a587190d22 0x152408d46918fda))) (q (q (w 0x10d43f483648e97 0x38c2fe47e986e2 0x77c0f1806e8fdb 0xa0c13d800c8feb) (w 0x7560ea8626801b 0x1c3c37c85db0ccd 0x12bc3d4870e8c4f 0x159e0978566895f)) (q (w 0x161c2b882df0d05 0x1c3416982148b0f 0x67c21b42158b0e 0x161e02b8106833f) (w 0x1442332c2790cc9 0x15b2123c50b048e 0x100c3eb468387fe 0x462210c4210807))))) (q (q (q (q (w 0x13e425945878b0e 0x55c0cf44b3830e 0x2ae24680aa82af 0xd601a82dd0d89) (w 0x1b9a0cfc8850e25 0x2392362c6ef1042 0xeec17e838d09a6 0x147430985bf00ee)) (q (w 0x1de18784350b96 0x4c0e982391025 0xbbc03980c90356 0x20da009c11b0196) (w 0x4a42ed407386fe 0x4e00982ea8197 0x1bca0d5c78505d5 0x1c3a11cc70704d2))) (q (q (w 0xe8c1c8437f8d92 0x1b1a1c6c3bf0782 0x21043a244d38826 0xaa420f87748d93) (w 0x1e92154c7050ff6 0x11dc224470d8eae 0x112625288c90fde 0x19ba386c7ef0e19)) (q (w 0xb5c3694775883e 0x1b4c22487a48f0b 0xa4c38286bf0eae 0x1afc38682928893) (w 0x79c1ee470d8e0a 0x110c411870d03b2 0xa4c38286bf0892 0xa3c2bb816883b3)))) (q (q (q (w 0x164053816b0896 0x162c08c811700ae 0xaa438c40a78aae 0x38c3ba41698f0a) (w 0x38c05385ca82d7 0x1d1433783710866 0x1ac40b48413083e 0x1afc28e87550e52)) (q (w 0x7cc0f882e10dda 0x1c640ec876f0da6 0x1a4432d83df0f0a 0x108436440a78e0a) (w 0x155c3e188450c5e 0x159c2c785970ca2 0xa3e348875705da 0xaa62a4809b022d))) (q (q (w 0x29c0b4816b051d 0x1dbc36982e10dda 0xf7c3c2871903b2 0x29e382865b0d7e) (w 0xc5a0aac1550bd9 0x3b408841698602 0x7661b8879282d7 0xdbc1b5840b08ad)) (q (w 0xa3e2d887a106ca 0x2d218bc8190819 0x4bc1bf436f83ee 0xdfe3b086470d0a) (w 0xf7630584b50e85 0x1d9a0e3c1c70929 0x16a2205c6ff0a2e 0x15430f44498af2))))))) (q (q (q (q (q (q (w 0xf6c05283be896b 0x5c604381708aef 0x10c2149c7f70525 0x7f4265458b87b2) (w 0x10d61ec84348b53 0x135643984d50981 0x18c20eec45103b9 0x1dfc37945ed80aa)) (q (w 0xf6437b85f48c17 0x189a317c4ff0ae2 0x230c22046319092 0x19be23d87a48ca3) (w 0x18ba358c41f0ced 0x104c353462f8826 0x1b2616c86988d7f 0x19b2300c38b0c01))) (q (q (w 0x1b22336c65f0a3a 0x1b260a1860b0256 0x1b24376c41f0cd9 0x1afe35f875b0d4e) (w 0x19da37bc4130eb5 0x104c20f82df05a6 0x49c31147058d7e 0x1c363e086610cfe)) (q (w 0x1c5238cc2d30d7d 0x4dc3a447158a2a 0x18ae31585150e3a 0x41226dc4ed09b5) (w 0x4943974105860a 0x2ae1d980aa8e53 0xeaa1d9c7af090d 0xc140b443ab8606)))) (q (q (q (w 0x121e099878682d3 0x100c30b87150e39 0x1f8c20a88370e82 0xb7c359862b0526) (w 0x185e38287190d7e 0x135c1e6831b0881 0x45c01a809b0736 0x185c3b582931102)) (q (w 0x1ace1fc846e8c57 0x141235fc7f70d4d 0x1ba2119c3bd0466 0x10c43ad460d8c1a) (w 0x107c16746e98826 0xf3c33787ea8e0b 0x16fc2e586e88cdf 0xce1ec80328dd3))) (q (q (w 0x1c563a6851d0df5 0x1c66392851d0de9 0x24a397c3d90f89 0xcc37b474587b2) (w 0x2b435f86170716 0x1dac357865b0d32 0x1afc1db862e8067 0x59c1178812876f)) (q (w 0x69c03d80390032 0x93c26083bf03a6 0xbbc440815f04a2 0x16642a485890b7e) (w 0x1f3c28286070bfe 0xcc26f84e3076e 0x1c5430b829304d2 0x2b43e9860b0e32))))) (q (q (q (q (w 0x1dac357865b0d32 0x2b437483bc8033 0x137c220838b0cde 0x1a5c3f284ed0fc6) (w 0xa4c35786990032 0x196c35f86170ed6 0xf9c08d40198fee 0x59e2f9867a8067)) (q (w 0xab401c80170af5 0x57c440856110e6 0x16642a4858905d6 0x138c1cd84de802f) (w 0xd42ff850503a7 0x8be149876b0032 0xd4149844109ad 0xf321dbc76b0032))) (q (q (w 0x26c1db839b1186 0x185c1178557022e 0x6401a87e30d7e 0x5d2117c2930ed6) (w 0x26c28c80ff01fa 0x1f3a1dbc62b022e 0xd430b82a703a6 0x74e149876b0032)) (q (w 0x1de21f3c31b02e9 0x1f8c35f84d70ca2 0xa4c3b58019006a 0x8be11783cf0983) (w 0x75426083f70f49 0x6401a87e30d7e 0xba427f82930ed6 0x3fc18d857c87ef)))) (q (q (q (w 0x15f61cd8519079a 0x14ec29c8001032d 0x1624128824f034e 0x15f2000c6870cea) (w 0x404d851901fa 0x115426682df0cf6 0xf3407b83e68003 0x3f61cd86df0a32)) (q (w 0x69c06480750a75 0x2dc128824f0c9a 0x1a6434f80fd0136 0xbbc00086af0e2a) (w 0xac42cc85510b12 0x14143e78607055a 0x11041e784e303a6 0xe6c26b84c109be))) (q (q (w 0xd43f18617099a 0x8bc149876b0032 0xb7c376400187ee 0x1bb435f40758d7e) (w 0x195c1db865c81fb 0x181c2a480fd083e 0x137c1e784e30a0a 0x185c1cd84d70982)) (q (w 0x6401a87e30d7e 0x1d41fb82930ed6 0x75404940018002 0xb4c20d87b9084a) (w 0x1f8c35f85210c2e 0x13041e7800109fe 0xd41cd84df09c6 0x1d6149876b0032)))))) (q (q (w 0x182a07ec26b0125 0x600080750fa6 0xe6c3de87f70d2d 0x1afc3b58019006a) (w 0x600080758526 0x324387810305d5 0x191c2cc855105a6 0x24c303875b0cce)) (q (w 0x107c03a86170a0a 0x104c28c809b079e 0x21343f184250d7e 0x138c260800101ba) (w 0x6401a839b09be 0x64c2930ed6 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15704932378),(1,174),(4,810742502202146832),(6,9187505471138766872729),(7,1026919682631073939),(8,1103507265045233832),(9,239478555724302879372056982676053456799775627191435274),(10,1058472916629209118),(11,589388002770738417019819339684221330645021),(12,15704932439),(13,72846304000435343800713398),(16,8892398125847945208020),(18,972895730300936330),(20,138550948642846),(25,34155733405747540530479118),(26,14362787926),(27,176479200354336),(30,15302459549),(36,133605092581515),(40,435806883542358030672054009992),(45,136904768684089),(57,132506453811409),(58,15704932472),(59,155185875094005305429377068496044394020887),(63,65288783467237556555505800),(66,25942769221037435847080815516898551768567796441114),(68,133605830647955),(69,950361788171845811),(70,64383048328715367900954771),(71,12618009843415447429145),(73,4464634536726706454560),(76,534854175943384603354314457224),(79,1860035030454779974),(83,16241868914),(85,16175014064),(87,716156463526002742),(90,1026919683100868776),(93,36574286156377732552261664),(96,123616834470152191827386402),(97,963870386017198219),(100,15704932408),(101,11806208973589243486237),(107,12987624852548561412128),(114,163425615864559321056148537350),(119,86322065752122),(121,1094492920508293259),(126,36574286124865179208646681),(130,1121528813467541680),(131,117570471175457090184601610),(142,65288672696703320975310984),(160,864776900026572833),(163,1008911879848984609),(166,544988885588344857),(168,9298172411587129737232),(169,1135039063265132746),(170,65289410557456870878118033),(171,1085492869622636697),(172,7121285486749087408273),(174,6774587281134231325916529580097602),(175,10551929453568162258958),(177,1013428676904624273),(179,7084369466306188484638),(180,118210990121095),(181,56826413324833400558870668),(182,194621209395299),(183,6715331001493094449206),(184,806238351946498182),(185,98416089710726),(186,124804368777350),(188,14905419600110310195234),(189,92918531571846),(190,95117554827398),(191,99515601338502),(198,16645005501),(202,125358889853128),(204,9150422813659485626426),(205,1049465171511795922),(206,623993417178057513059625566343),(207,886434588447054839993682411584),(208,1094498968695120058),(209,1121529913046376658),(210,819750800968704134),(212,1013428126947156118),(213,19647258430245742634549270),(214,1062978719843852475),(215,75264598474127207284015278),(219,10551785325185745502233),(221,136905573990569),(222,972895731106177177),(225,1121514518809747640),(226,1121522216330772632),(227,1062978719843836079),(230,837765199746654346),(232,9187505493131415257245),(234,1116998272919207993),(235,9335137998014275797193),(236,36574175471427282584993817),(237,626472622208528154501192302766),(238,130304208887976),(240,1121528813870252205),(242,9187573052624927908041),(255,869295894763380881),(256,9187564032779745763501),(257,1121528812594897041),(258,7121262966551994310710),(259,139104932995265),(260,8892357563211104788625),(261,235851754438736),(262,8855301948225745174700),(265,9335137998015148269772),(266,14362001441),(267,1139543212648333488),(268,11289920815357093109778),(269,1008911880251637793),(271,138550679396406),(272,133053121257526),(273,8412728725739174199456),(274,125359426838743),(276,837769598330101906),(277,1089971177462849682),(281,511841506800300719987525046715560516452374),(282,193520556310545),(283,8560329705972183711912),(284,9150449853946866901047),(285,851282596369686674),(287,9335174031210683580598),(288,301758769300455438),(291,75264192533143952200892568),(292,31435871780660690543067206),(294,1396207697464320050),(299,102266997989527),(300,75264598447103960252350638),(301,139100435169308),(302,8892371093253520957623),(306,4169450606599229603872),(310,9298167906338033598497),(312,869296444452053046),(324,151046518514938761147261861910),(327,578498967414728263587703776706993809014798),(329,1982698),(330,1504264404458881038),(332,36574286156395326617550880),(333,963870386419859479),(334,4612122915974116999197),(340,1950141653927059482),(341,7084252354570109820987),(347,1080950778497736734),(348,1139544861982597307),(351,138554572750960),(354,74961665921321318558793817),(355,1135006073687965811),(383,14794739153262386675778),(387,9298276039463033012434),(388,1089973376486047912),(392,1139547609419415733),(393,1950157048700657686),(395,9298167931629888307354),(396,9298276039463032750258),(399,8966153565944704819334),(402,133055269781590),(405,133606300901577),(413,702645114417717281),(416,1486246156249423882),(417,132506923409578),(419,132506722107597),(421,1616854395612930118),(422,9335174031210683621558),(423,4169279430226541232145),(424,132506923409581),(426,72846340947976033335107729),(430,8966176093294126874824),(431,3579028655864109285398),(433,1504255606821888014),(438,1026935627563204762),(439,72846193157825370428661928),(444,1139543212648169648),(445,8412728725739240865937),(446,1085492868750647441),(447,1008911880251703329),(448,1013428676904345745),(450,123159329702032),(451,131956429430928),(452,1085494518957547689),(454,103375628089502813068115986),(455,8892375604000108183752),(456,1522279351851835410),(463,1134986279256858705),(466,1139543212648243401),(467,102266997989522),(469,15436800213),(470,133605831123122),(473,9150670557827942711496),(481,1121528812863496361),(483,1657393389933232205),(489,1135033562417520711),(491,7084252339176946802713),(494,131956428898385),(495,133053390503966),(497,123314123386405014953541657),(500,9150422813660022513722),(501,1026944424662982860),(502,1121521666105204940),(504,74962367019223544285446278),(509,1121521666642092236),(510,1026944424662892697),(511,1121521666105114777),(513,123708548259985),(515,9187577550176100221080),(517,138553901662310),(524,102266796220470),(528,1139536065151049873),(530,1026940026482163865),(538,12987052816778589241376),(539,125359426699421),(542,819754099772031030),(544,15705358563),(545,16242229475),(547,102264246001680),(548,9187491977384999256209),(549,14942159955973048975366),(556,124806650757288),(558,1094503917571219669),(559,133606300901530),(560,1044962122311319761),(561,931005871798895159290219675704),(564,134156727894231),(567,133605160050823),(568,73450914551760238665187532),(569,15089733908562725388294),(572,123615100178952994481725446),(574,73753441132027985081565363),(577,8892141388778314014750),(579,4169256925422543880209),(580,129206710657163),(582,15302598865),(583,7121294492848293650486),(588,138551350526011),(591,76171292834334579537576138),(592,1657386792259166225),(593,73450582312183234219262006),(597,1026938926634991766),(599,8265006121922442952737),(600,133053390389264),(601,9335174029561348718773),(602,819734300642762767),(603,14094123083),(605,1121521114201645228),(606,810742502202212376),(607,1053944579467083944),(608,15705243826),(609,7896044219949998620695),(610,132506990739661),(611,1008893188151312417),(615,8966135548799832473746),(616,1121523865061171353),(617,16242188474),(618,846844682865367743344960528415),(619,133605831139506),(620,133605831139509),(621,1139547611231699154),(627,76473450479742294387597524),(628,1139547610493149365),(629,14647012050793696149510),(633,1139547609419391129),(637,1035926881885814886),(638,837768498281513075),(641,129206173704365),(644,133055940870240),(652,1094500068206264470),(655,1783493629810917434),(657,8966135551548611543186),(659,1139547611231748280),(661,133605092892873),(662,133057014612080),(665,14351864145614343323654),(666,1008893738108371040),(667,14315123789751604543522),(669,2312442300355490579888528234397714),(670,8523413684433464967302),(671,3416349),(672,15089887040847405711394),(673,3449143),(674,1026938926634582166),(675,16926990787607296603275286),(676,3547423),(678,8523422700980582056135),(679,3449113),(680,3547417),(681,188022327369750),(682,15369437304),(683,3383583),(687,3449175),(688,11437373169657520111647),(689,129207784546474),(690,1121528813870399654),(691,2398346975798534291481),(692,963869287847886934),(693,3318099),(694,1139547611231617208),(695,14942313105852063088706),(696,14362820694),(697,3350835),(698,1121528814205796553),(699,12618009843414642122777),(700,16711983320),(701,282270278373146871828672757766),(703,1504258906229702670),(704,1026944424125636753),(705,139104060121269),(706,1026944420635943057),(707,7890565457472276351062194079875095),(708,3547447),(709,1585333595798167584),(710,1121530463271854264),(712,1085497268072161425),(716,3547457),(717,702641815480746012),(718,1396207697397170198),(719,157787502682144),(720,1121529912375124149),(721,864790096045736000),(722,15052993570294320398402),(723,1094503917571063974),(724,1085495067505189009),(726,1035945574924869696),(727,1094503917638443174),(728,3481935),(729,3514703),(731,3187027),(733,1589827299216908370),(735,3383639),(736,1139539913509036205),(738,3514711),(740,1585329197751664672),(742,1139547611231781052),(744,3579060207452397182998),(745,508966138500882464),(746,128657223270486),(748,1085494517279621265),(749,11806208973589243494429),(752,2941281),(753,1026944424327389329),(754,1693488165703065656),(757,1085496717980590253),(758,1116971880478400527),(759,16174915760),(762,9150593984536695742522),(763,1139544862318485692),(764,9150404801458388541468),(765,9187577560622870356153),(766,26296202859679909463449626),(768,15237960912789815353375),(769,1094503917571219657),(772,15237276345301798739990),(773,128655746875456),(774,138554170064950),(775,1085495067505139857),(776,2951812335760220307470),(777,3383631),(781,62870046285209169762017416),(782,1116998270905163831),(787,792349332072929274772731658272),(790,15369650290),(792,58492522740264639844386443922277400601),(796,9150404794861318774800),(797,1080969470195408960),(802,1121528813870317752),(804,12987588791864161386528),(806,128655343943704),(807,12987588797365410865240),(809,702640713217089569),(812,65289853400915678606860424),(813,159),(818,1121529913448865973),(822,128655343976476),(827,1008911880251736097),(828,105565599457344),(833,76473745663674070125183129),(838,8634085138376321482785),(840,16241279009),(843,136355146842232),(844,128655343992862),(846,819735405792378934),(848,837749804301860922),(850,864771402066083904),(851,16913350842),(852,14315123807345938333762),(853,1008886590141939808),(854,16912957547),(855,128655344189494),(856,1139533863913242657),(857,1121529912307687559),(859,1135009372759752872),(861,1135006073687965820),(863,2064618),(866,931005871429744064899861381174),(867,16913416378),(868,1053944573895909405),(869,711652310518341665),(870,711654513232846881),(871,1080990361923018823),(872,76473745663674068514472104),(874,128658297012326),(875,7896044216647773003834),(879,1094492917622554763),(896,133053390454808),(898,9334917296341820801196),(902,864778000343892001),(908,15704997955),(916,10551929455767118389273),(919,1445722007349682208),(920,9297870667660967288857),(921,10551803339584254976022),(922,8412728721890614706329),(923,12322934004626560786446),(924,188030850195478),(925,8264843959342521901081),(928,864778000343957537),(930,4464634536726639345696),(933,1950076232918024206),(941,128657894359136),(948,7084387477404552478753),(949,183),(950,133053793386560),(956,133605160050886),(957,1504264404458881094),(958,196819561537571),(960,139101106339868),(961,3383655),(964,3449209),(965,139098824359964),(966,55616380669045303061651592),(967,1094503917638443206),(968,56825306493165181198278796),(970,711654509541597217),(971,13872496542763753201752),(972,1292586425275514912),(973,1589788262728384526),(974,58034269170230913495998497),(975,16241868957),(976,3481959),(977,12550848566),(978,16980410568),(979,73450582442805770187129014),(980,1008889889078911009),(981,47153494035810483368894497),(982,65289853522512868277403784),(984,8892375605098747134086),(985,73450766964290252902662348),(986,1288047087694561297),(987,972895731106586825),(988,105561438552128),(989,1139543212648366288),(990,1139547611231568050),(991,1121530463808848073),(993,3514721),(995,3579028674007729045536),(996,9187573055923462799541),(997,1139536612692541596),(998,3383607),(1000,19647258430258388293386262),(1001,193),(1002,8264961087019841667105),(1004,1085494517279613073),(1005,9150593984536427307062),(1006,65289927079803932852248712),(1007,9150593972441799458873),(1008,16980418748),(1009,16309330098),(1011,1094504467595583658),(1012,4169401058205423108110),(1013,1139547611231748312),(1014,215419400557778545337688121373),(1016,9335174031210683621561),(1017,8782716688776668839248514517295126),(1018,7674696810111240904840),(1019,187),(1020,1134992872366907451),(1022,720663362091008142),(1023,68916483285806976186089608),(1024,4624825192889087474409777593942152),(1025,132505111175335),(1027,132505715417264),(1030,1116998273120780461),(1044,133605092835482),(1047,118211594215559),(1049,118211594494102),(1050,29319698112917294823981070),(1051,15302664392),(1054,10551803340134145040406),(1056,193521630584864),(1057,133605160050838),(1059,16309305557),(1060,1585320400987095065),(1062,14094540954),(1063,10551929440923711389721),(1064,1099011915513651410),(1065,11806479192865420607517),(1067,1121528813870252208),(1068,29319698144468883111936022),(1070,194069171617862),(1072,16926990841650492131721238),(1073,29319698112917294823981078),(1080,1035946675981140168),(1084,118761685926023),(1087,1540287703315832914),(1088,10551929453568162258970),(1090,13208413754460270772294),(1102,1612413468148555846),(1117,1612345848116297815),(1119,1085494518957547718),(1120,8966203116541158547657),(1123,1040450275608436886),(1124,132506990485703),(1125,132506990485680),(1127,623996742166823858302160109778),(1129,1094504467595583690),(1131,1012735900393173226457181380626),(1135,1094503917638443079),(1137,132506923581645),(1144,3579064702805016510496)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c357826b0c99 0x1ef421280c903aa 0xe6c2608075109a 0xd43f1800101ba) (w 0xa4c3b586bf0032 0x1d2428b86f88003 0x1e0c1e984568033 0x3263b486f880eb)) (q (w 0x40e366873b0c8d 0x1a4a0cbc071099d 0x8e436c416782ce 0x1c5c1348770834f) (w 0x2c43c641d38dd6 0x8e621287dc845f 0x7620fac1f50f8d 0xad438441d984d6))) (q (q (w 0xdba135c7f90cbe 0x77424d41f983f2 0x88436c41dd8926 0x6140c483088443) (w 0x106c36342b58316 0x135417283de86df 0x172c2c485bf0006 0x3242e482670bae)) (q (w 0xc9428487030e02 0xfb41fd821307fe 0x1b1c14986f306de 0x29c28d83cf056a) (w 0x99e3e9876b0442 0x174c348851b0ed1 0x17dc24e85090a5a 0x160c13c841308d6)))) (q (q (q (w 0x13cc188850b0486 0x1b1c27c82670526 0xad43d286c684f3 0xc242e080028623) (w 0xc4423d84850886 0xc4613c86c70526 0xa1b7c0a50ba1 0xa4c13c8309037e)) (q (w 0x10844208508837f 0x1fcc24385d70962 0x119c0128325015a 0x9609482b50d8e) (w 0x12c43bd84210a11 0x2b43f984870b6a 0x941868315064a 0xf7c12386f30252))) (q (q (w 0x197c00182e505ae 0x1e7c13380a70a36 0xad43d283110a5a 0x6fc24b8345067a) (w 0x1b1c13c8309095a 0x1252012c2210526 0x12b401281bf0886 0x1b1c14982790612)) (q (w 0x99c288876b04be 0x14c14a40258622 0xc2e5861303da 0xa4c24b833d1082) (w 0x6fe36384130a12 0x1420f6c37703e9 0xb940f581c902ca 0x12c43cf82930006))))) (q (q (q (q (w 0x1424380814903da 0x6fc363876d0826 0x1b1c20985090292 0x142c294876d0e02) (w 0x97c188852d04ce 0x6d413f82830362 0x1b1c01281810372 0x9613383110a22)) (q (w 0x175c2cc805b05dd 0x7bc28486530866 0x232c273836906fa 0x1e94181847f0aea) (w 0x9410384a50eda 0x1b1c15a82670f3e 0x7bc05540258526 0x21242eb859905de))) (q (q (w 0x1d6c32685d50292 0x84c20283f50c16 0x81c20987eb04be 0xc1418080250a4e) (w 0x12a435b405188fe 0x14442ba81b500b7 0xc041fd8073020a 0x144353847f060a)) (q (w 0x41642e843280e7 0xa0dcc4190de1 0x6fe0da86b703ee 0x7263d484990191) (w 0xc0f5c2e50051 0x102a0fac05503db 0x7d42bf836511be 0x7d621985cb0c26)))) (q (q (q (w 0x18cc3538025073e 0xf140df87b083ef 0xfb443c81e50386 0xc1418080250736) (w 0x1ada0e1c6a708fe 0xc0c10183830c1e 0xdcc0fa41e588fe 0x940fb85170c42)) (q (w 0x16c46541f58d4e 0xffc28881bf0506 0x70c2b881f50392 0x1a9c23f83050602) (w 0x134202dc1e50032 0x80422c41bf87fe 0xfb429587a70786 0x131c0fa80350736))) (q (q (w 0x16c16a82d9037e 0xc04039801903ca 0x14423f83050606 0x196c1bf405b804a) (w 0xeec2df85cb0862 0x15c426f83d30716 0x10041fa823d0032 0x14342fd83cf080a)) (q (w 0x16c27886650a16 0x9423f80510d4e 0xec41a3842a80a3 0x142c41b803d091a) (w 0x140a02dc18b09e2 0x6d435b8189032a 0x1a9c02d850d0156 0x12341c7405b804a)))))) (q (q (q (q (q (w 0x16e02d84530762 0x13bc21583590989 0x15e42858837007a 0x1ada02dc02500b6) (w 0x13bc278830b06a2 0x120422786a7004a 0x2124320407380b6 0x48c2c785cb05de)) (q (w 0x10c2b8812100ea 0xb9c02480c3008e 0x12ec0f381cd001a 0xd0c0f782f10876) (w 0x11ac2f7835111c6 0x20dc00c84750816 0x94353805b089e 0xa006c25f00a2))) (q (q (w 0xd841b484c903f2 0xcf422b85e70b66 0x12a401a831707a6 0xe9c05a83c9010e) (w 0x10ec12b823d04aa 0xc2c1cc81a309be 0x1204235850f001a 0x20dc23a840b007a)) (q (w 0x1a9c039805b089e 0x922006c051004a 0xe2c2b8840b07a6 0x7340248047109a) (w 0x238c1a1843b03ce 0x2ac0ca830b0a06 0x11d400683cf0762 0x1a9c02d846b089e)))) (q (q (q (w 0x11a2006c051004a 0x1e92021c7a5089a 0x34103841f0f96 0xa04167400d80a2) (w 0x6240e287e10aaa 0x107c3d280430316 0x9427684ff0826 0x1ef411e84588087)) (q (w 0x196c14d404789b6 0x115c2f385c50782 0x50c2e94051861e 0x1d8c389873f0cd6) (w 0x9ec11f843b00a2 0xe2c36885a104de 0xcac23d80470ae2 0x1fac2b681bb08d6))) (q (q (w 0x146182802509da 0x1c3c323813b0c4d 0x16642e5864f0cce 0x192a02dc5c70b7e) (w 0x21fc1de86e7014a 0x11c02dc38b00b6 0x940c1866509d2 0x11e12f8413001a)) (q (w 0x1ef42068087074d 0x9fc11f849100b6 0x97c02386d104e6 0xfd419a8571080e) (w 0x1441e78603080a 0x94276800d095a 0x104c24e8043060a 0x23c12a86ae808f))))) (q (q (q (q (w 0x442485cb0b7e 0x16e1cd84aa80a3 0xc1412b80510ae2 0x1b2402183010002) (w 0x11c209875b0cda 0x101a028c0250b9a 0x104c27685270656 0x119c12686ae80e7)) (q (w 0x175c194858904aa 0x15c423d88490fd6 0xe2c26d84ab0882 0x1cc12f825700a2) (w 0x10c18083050c9a 0x19b43648001041e 0x173402384130eb6 0x110426d4051804a))) (q (q (w 0x1fac114847b0742 0x144202868304ea 0x3402380010966 0x173402183050602) (w 0x1c12023c41f004a 0x160c01286d104fe 0xb8c34240518a5e 0x10c437c86670e52)) (q (w 0x163c2cb85570f86 0xfd42b88401079e 0xdc403b83be80e7 0x1fc42df87130b5a) (w 0x182c37986a30b96 0x189c31887170e16 0x94266807305d6 0x15c420083cf04be)))) (q (q (q (w 0x1fd4257407387ea 0x23c4323408f8246 0xa1404780730c82 0x1440c082cd0592) (w 0x10141978401066e 0x10c182800d079e 0x14bc2c1825f0542 0x1dac1424051808e)) (q (w 0x13b40dd86d10592 0x11c182852f0b06 0x1ce01280510086 0x16b442085e108ad) (w 0x182c389823f0876 0x11ac29087170f72 0xa3a047c0250fd6 0x1c9c3b186cf00a6))) (q (q (w 0xf741b8806b0ea2 0x110423e40ab8916 0x2aa061c0250002 0x2ae218843307a2) (w 0x1f0c05588bb0e7d 0x163c2ca85970f06 0x11ac266808f05d6 0x10ec2b884130fd6)) (q (w 0x18a2047c025047e 0x504333870f027e 0x23c09187f50157 0xcac03982750186) (w 0x97c150800d0826 0x1fac19c833108f6 0xb240f181df059a 0x13b402881bb0da2))))))) (q (q (q (q (q (q (w 0x10c182852f0b06 0x15c2023c047004a 0xcd42b64051815a 0x9402180470a4e) (w 0x195428b863e8087 0xf740ff864e808f 0x1ce1ed842d085e 0xb8c19e877b0dd5)) (q (w 0xe2c01480eb081a 0x15dc1df83bb0146 0x1cc2e586130b7e 0x3421683db0856) (w 0x15c41e983030602 0x13c435b847b0656 0x11c24280250b1a 0xe2c0cb40738086))) (q (q (w 0x9426683c1071a 0x23c1a5889c811f 0xa2047c56b0ade 0xe341c0807b1102) (w 0x1aa41ba85b70c42 0xd2c2a485b302ba 0x5b422b85e90bce 0x1bec381808f0bba)) (q (w 0xc843568025099a 0xa203dc3c10372 0x574399837502a2 0x179c1a585490b66) (w 0x17740b684570bd2 0x1d743b98673011e 0xefc1ea807b0a2e 0x1ab401284cd0e72)))) (q (q (q (w 0x6e405281230642 0x1024270407b8ae2 0x98c1278153041e 0x5b40c885df0a82) (w 0x115c22d843b088a 0x170c2c487a10efa 0x6e4052807b0b8e 0x1a9c0068025099a)) (q (w 0x10c20a85710d5a 0x28c171802880f7 0x10e43b5807a8147 0x11ac02380730032) (w 0xcc41e9840b066a 0x73c23d832b0ae2 0x942c684f10d6e 0xbfa039c4850086))) (q (q (w 0x145c3ae87730696 0x16e42de85730432 0x94c116807d071a 0xe8c2f485890ac2) (w 0x179c2e283c1077e 0x844127407b815a 0x1c74047817904c2 0xe8c0dc85170ee6)) (q (w 0x6203ec3c1077e 0x57431083710806 0x1c0c37983c70942 0xc84356807d0e12) (w 0x1f61e083bf0746 0x2963ae85170df5 0x16242d9819100f9 0x17a42f3807b0be2))))) (q (q (q (q (w 0x17740b6845700ea 0x1ae43b98075811e 0x2943568025099a 0xefc1d1840b0642) (w 0x6e405683d30782 0x1a7c03a870280f7 0xefc1d1807b0a2e 0x9426683c10e72)) (q (w 0x102c19080a50d5a 0x15c40dc80ad07a6 0x1384041807e80eb 0x10ec0ee8409099e) (w 0x1d42e187a108ae 0x196c014800305ae 0x1adc0e780730ed6 0x15c41e9858d09e2))) (q (q (w 0xce4242832b0816 0x94235833508f6 0x1ce02186a7001a 0xf4c2b883f50ef1) (w 0x1a9c012830d0f1e 0x1ee1a280f280eb 0xafa03ec0730a21 0x642b8836f06e2)) (q (w 0x101420083f5008e 0x1cc03a800d00fa 0x28c1df407d8086 0x11c2b885cb0b7e) (w 0xf3c20283f50c9e 0x3400c851105aa 0x1f40dc807300ea 0xfec28840758086)))) (q (q (q (w 0xc04182807300ea 0xe6c1fc83c880e7 0x26c05680470ae2 0x38c135835f0ace) (w 0x6e401486770e3a 0xc17082e505ae 0x6415f8371004a 0x1d7c01e85170ce6)) (q (w 0x10c00680730a2e 0x112c02c811a80eb 0x1f607080df020e 0x14dc03e858706bd) (w 0xb840dc826102f2 0xbac0f981f10006 0x1f4c379826b05da 0x1bd434f8371014a))) (q (q (w 0x175c2a485990cbe 0x1f601480191082 0xa203fc2bf0cb6 0x4ac379808f85b2) (w 0xf432f807f0286 0x3400c80750dfa 0x1c7203ac0730086 0x16642ed807f8fa6)) (q (w 0x97c28b88410bae 0x30e14080468147 0x28c0a1813d0e3a 0x20dc339801900ea) (w 0x1d7c00682bf007a 0x23a051c0430a2e 0x23e14080470262 0x23c38e813703d9)))))) (q (q (q (q (q (w 0x9d4023408f8032 0x41c22581b9013a 0x4641af805700b2 0x7cc0bc853703d6) (w 0xc14582a3054a 0x1cb405282eb05de 0xdc412f85170d72 0x21042eb85490b32)) (q (w 0x145c15f808f00fe 0x28c039800d0032 0x83c3f6407f8086 0x138409180290372) (w 0x102421c82e505c2 0x127c23082590ae2 0x943d9847b087e 0xc043af86a7001a))) (q (q (w 0x1004039825f0606 0x1fc20a86730146 0x18ca047c5170086 0x27609181270892) (w 0xc341e987790ae1 0x11c135856681e7 0x18cc0b184030e3a 0xa4071809d069e)) (q (w 0xc0c00682bf0cb6 0x3cc28b84150ce6 0x28c03f8401011e 0x6e203fc0250086) (w 0x1fe021807f0ed6 0x4c4047c0c30de5 0x1e6c424409d826e 0xca051c5710986)))) (q (q (q (w 0xe6c43c80ef096e 0x12ac04d83f5004a 0xafc01280a30736 0x196c014809d001a) (w 0xf420e801900ea 0x10c023807f0dfa 0x1c4072835e8147 0x26c1b8805700b2)) (q (w 0x1ec25588790d42 0x1a9c01283f50736 0x1bd434f800d057e 0x1d432d8029013a) (w 0xf420e81010032 0x30e021807f0dfa 0x154442780390025 0x21242eb85990a92))) (q (q (w 0x30c2b884c30dae 0x1a7c05280470146 0xa404e825f0dea 0x196c3e986f30032) (w 0x4e03f804300ea 0xabc0f980790a75 0x162417582ef049e 0x175c2a481170b32)) (q (w 0x30c2b880ad1082 0x1a7c0528025099a 0xa404e825f0e12 0x196c3e986f30032) (w 0x6e403f800d057e 0xa0c35b81cf04ea 0x1d4009827b0086 0x15c404d805a8073))))) (q (q (q (q (w 0x167c02dc15f0236 0x4c13a81b90072 0x3415f8025083a 0x196c014809d0dfa) (w 0x10c03f801900ea 0x6e413a84c28027 0x4c03e40398a32 0x1d432d8029013a)) (q (w 0x1fc00682bf0032 0xac063400d8086 0x14cc0bb82310a96 0x6dc12780df0af6) (w 0x100c0dc80470142 0x164001862105c2 0x1f342a7805500ae 0x214c2c785930aae))) (q (q (w 0x9426687d30de6 0xc8438486f50d3e 0x26c01c40138052 0x46408d805b01ba) (w 0x97c0098029004a 0x104420a865f00e6 0x1fc00686fd106e 0x1f4c37940138086)) (q (w 0x4c2ab858f10a6 0x97c20a865f0e12 0x10c006883700e6 0x4e32d807f0dfa) (w 0x188409f8139011d 0x1cc00981230892 0x103c41b83fb0cbe 0x1bf400684150822)))) (q (q (q (w 0x1ada006c04300fe 0x4e0c581850312 0x9632f85170ce5 0xae016814f01a9) (w 0x21201cc5bb0b91 0x16040e840438646 0x1ce201883680b7 0x88a03ac09102d5)) (q (w 0x35203cc4270b02 0x10c203ec0d9048a 0xbb417584330086 0x155c29f858f0b96) (w 0xc7a021c2a70ab2 0x9740d2407f800e 0x200c0f4839b105e 0xc5423b880708ce))) (q (q (w 0x1f84246841b0616 0x191c0a18640810b 0x4ec333408f8c6a 0x2c405c86a4813b) (w 0x1174301830a8147 0x30e2958384814b 0x31e02f80b30241 0xb42072c3a901a9)) (q (w 0xebc07240ef8fea 0x6140c484be81cb 0x1a24094866881e7 0x63426f41018e22) (w 0x1edc438411b8476 0x5060ad8078827b 0x36a053c2dd014d 0xf641df410d821a)))))))) (q (q (q (q (q (q (q (w 0x29c369414f861e 0x78423a8460814f 0x56e0b0873482a3 0x57616a82e10d81) (w 0x11a0afc52b106d 0x11c20b0c7f70826 0x29a0b1c43f11c6 0x8fc053416b8b4e)) (q (w 0xb7c20f804682db 0x191c36582e9011e 0x5de26b80a6811f 0x19ea008c4530021) (w 0x15439b417985b2 0x1fe03f80a68303 0x1c3408084210931 0x1ca0c6c6770e82))) (q (q (w 0x19dc38687410202 0x23e04786408203 0x18520c6c18d0de5 0x18da097c619025e) (w 0x4be09781450266 0x1bfa099c19f0e2d 0x21420a2c703110a 0x29a0cac8cf09ee)) (q (w 0xe6c05341978fce 0x68e27a80a6833f 0x29a0d2c4dd014d 0x10fc05341b789be) (w 0x6fe266822a8377 0x29a0e1c4ed014d 0xe6405341c5872a 0x73611380a68393)))) (q (q (q (w 0x110a0e7c829014d 0x211c05341d1899a 0x78618380a683bb 0x29a0f1c8cf014d) (w 0x1e3c05341e59182 0x7ae1d680a683d3 0x29a0d7c1af014d 0x1de405341ed91a6)) (q (w 0x7d629180a683e3 0x29a0fbc4d9014d 0x128c05341f9893e 0x80618c80a683ff) (w 0x29a101c35d014d 0x11a4053420788de 0x6860d080a68423 0x29a109c4cf014d))) (q (q (w 0x117c05340498092 0x88e29580a68433 0x29a113c519014d 0x21440534229869a) (w 0x8b626686c68457 0x1422118c6df014d 0x13340ed423d899a 0x8fe1f880a683b7)) (q (w 0x29a122c4cd07bd 0x1f2405340898112 0x9263d980a6848f 0x29a126c4cd09a5) (w 0x133414942538b5e 0x95e35980a684ab 0x88212cc7e3014d 0x13343cf4221899a))))) (q (q (q (q (w 0x1ee03d80a684bb 0x29a12fc4cd0569 0x2940534085810a 0x46e08d80a6814b) (w 0x29a130c843014d 0x57c05340c38186 0x58e0b180a682bf 0x1b6a053c195014d)) (q (w 0x5e20cac67b05b2 0x1fdc11042638256 0x9be210861e84cf 0x652139c4130dc1) (w 0x65213ac1310292 0x10a432e813b024a 0x65631e82750dc2 0x4fc137c26f0dc1))) (q (q (w 0x9ba13cc6e50286 0x5e4372812b024e 0x6560ca82790db6 0x484034804b015d) (w 0x6560ca825a84df 0x1b8212dc4150dc1 0x1ca131c65d04c6 0x18f4093861f0dca)) (q (w 0x197416c867b024a 0x1cc31e412584c6 0x1b8409f861f0276 0x197409286db0286) (w 0xff408641258dca 0x1b6c0fd86bc821b 0x48c06980af0faa 0x9bc3ea86da83f7)))) (q (q (q (w 0x7ec04a8109040a 0x1b4027804b021a 0x49409186e500d2 0x1b6c06387d480db) (w 0x42404882f30d3a 0x49402581230216 0x48c37287ff0217 0x19642f1406580ca)) (q (w 0x1b941ab806507fa 0x812032c1250246 0x1b943ff41fb8586 0xb7c0dc42638246) (w 0x81436d826f8faa 0x19c2c28263012a 0x48c372806d00ca 0x1a72032c125032a))) (q (q (w 0xbca036c05d00be 0x1b43ea86db021e 0x161403280630122 0x18e3728123024a) (w 0x104040801f0d39 0x1b9403187fe821f 0x109c1fe40638246 0x1bc0fd879084c7)) (q (w 0x6e20fdc1250246 0x1b6c0fd806102b2 0x1a7404082630faa 0x4940ca86e5015e) (w 0x34c00f80db00c6 0x73a030c0650246 0x11402080c504ce 0x7c030800b00ba)))))) (q (q (q (q (q (w 0x186032812301a6 0x1b6c069c5850fa9 0x36e09286e5040a 0x1bc027810d0215) (w 0x18c09281230dca 0x25406d406380c2 0x2440368063024a 0x186092806500c2)) (q (w 0x1b9413b82051001 0x18e06880cf0246 0x19c034837d0419 0x123412180ee80cb) (w 0x34416f80e70f22 0x65409186e501a6 0x33e36d8061024a 0x3460da82430879))) (q (q (w 0x1a206dc4270249 0x36c3ea806d091a 0x1b6c09186e5019e 0x36e1fe826e819f) (w 0x1b6c0ca86e5019e 0x33c02780da819f 0x4940ca86e50db6 0x9c40268062819f)) (q (w 0x18e0308125019e 0x24408480c70d39 0x18c09180af01aa 0x1b6c06981250096) (w 0x494372804d04e2 0x108c09240c780c2 0x1e440ef82d0819f 0x3a403382df023a)))) (q (q (q (w 0x33c3ea80af00ba 0x4940ca812305d2 0x18406680c700c6 0x19c0878110819f) (w 0x9dc13e8205091e 0x34e06681250246 0x1e4440680d100dd 0x1f54040805b0bc6)) (q (w 0x48c37280af0d3a 0x1b6c06780cd024a 0x2be03080c701a6 0x1040628513039d) (w 0x2bc005805d008a 0x7e0ca86f1003e 0xb943c881df00c9 0x178c3ea80b302de))) (q (q (w 0x33c00f806700d2 0x1b9406680d30db6 0x31c03081250246 0x178c3fe87d4803f) (w 0x25c06386e500d2 0x18c091801f01aa 0x6d40374041824a 0x1f5402d85e3050e)) (q (w 0x1b94174804100da 0x25c03e80c700c2 0x48c00f80d50122 0x6e200fc12500c6) (w 0x7c36d82d3032a 0x494372803c803f 0x96a00fc01f0062 0x187c09286db0296))))) (q (q (q (q (w 0x10541c34041803e 0x5e202dc01f024a 0x55c02ec6e1026a 0x7c30f812500b6) (w 0x56a02dc6e50082 0x10402d805d084e 0x7c30f81250dca 0x10620a8124803f)) (q (w 0x1b8400f82750c79 0x50c37c401f8082 0x22fa020c6f30cbe 0x9a405d405b9192) (w 0x142a6853c80bb 0x44c2098102800b 0x52404e4061883e 0x18c1eb870e80c7))) (q (q (w 0x107c2098063811e 0xb64366868480cf 0x19c030841f0826 0x19e20986b080c3) (w 0x1e5c21d84e30421 0x92418686e7110a 0x46a036c6e503e2 0x6dc15c85310106)) (q (w 0x1e5c13284e3093a 0x1b9c36281d508da 0x1bac03680a5084a 0x106c0cf84ab03ae) (w 0x1e0c37287a5082e 0x10c42e787890b96 0x89a036c6ef003e 0x7d40bb80890106)))) (q (q (q (w 0x24c16981d480df 0xfb41f586ef0dc2 0x138c00f83cf084a 0x1104372806f0422) (w 0x1aa03ec19f109a 0xdcc375861f0412 0x7c08286e506e2 0x1b84209860c8113)) (q (w 0xcb4022803f0112 0x81c0f8869d061a 0xc2c19e822300fa 0x67c0ee81cf109a) (w 0x1bc0bb81cd03ee 0x122401fc6e50882 0xfb410382490d3a 0x5dc0e6819f109a))) (q (q (w 0x59203ec6e500de 0x12d4034806b040a 0x26c02983cd003a 0x19ec00f81170232) (w 0x10c42e580fb0aae 0xd6c1038257079e 0x3fc21581ff06a6 0x78403e80dd01ea)) (q (w 0x1bc0fb819f003e 0x760ee842d0dca 0x106c2eb82a90955 0x894370801d0862) (w 0x7fc33d8207079e 0x67c00f80ff01f6 0xfa00ec6e500de 0x9c1e7846500da))))))) (q (q (q (q (q (q (w 0x89c10c8207105e 0x78420986e10dca 0x9e0cf81dd00fa 0xb742448005007d) (w 0x67c42680270d3a 0x1b940378177039a 0x37400e400583ba 0x1e8c0dc4005800a)) (q (w 0x9e37287a5003b 0x1b840dc806d0d5d 0x9c1fa83cf044a 0x1b82013c7a30dca) (w 0x1bc420987bb0c92 0x20f42ab85cb0a2e 0x1ec36c867b0cba 0x20434e848901f2))) (q (q (w 0x98404d8207003e 0x140dd813d0336 0xf8a01fc19f004e 0xdac02c805708e6) (w 0x172c1b083670862 0x14e2ae85570b62 0x20f432e841f0371 0x14c35e82dd0db2)) (q (w 0x7c36e869b0dc6 0xcf40f8809b061a 0x19ec058863d00e2 0xd140028175017a) (w 0x81c130803f039e 0x104c00e403f804e 0x183200ec03f0dc2 0x1422083150f4a)))) (q (q (q (w 0x74372802703e2 0x7600687da800b 0x7c36e869b00ee 0x10b436c8005006a) (w 0x1f6c04f402786e2 0xe44420816d0b96 0xd041a482fd03f2 0xcf401d85ab0b7a)) (q (w 0x1a6c3bd836511ae 0x1401a801f0dba 0xdc425c842d0916 0x742e4403b8376) (w 0x1b9c01d86130b96 0x10b4002801f004e 0x19140d8843c803b 0x9e123856502a2))) (q (q (w 0x1401a801f0b15 0x105c02d830a8077 0xfe0dd88e3094a 0x78423583030405) (w 0x8ac271803f0a02 0x16fc3c483bb0716 0x1f6c01d85cb0b9e 0x6ec0b180270dde)) (q (w 0x10b400280350dca 0x70c1d287be804f 0x7f435e403b8f4a 0xda41b983790c3e) (w 0x6e401d87db00ee 0x7437580270dce 0x7c36e869b085a 0xd405486d90dca))))) (q (q (q (q (w 0x104c10f401d800a 0x7600e86e10db2 0x138c0f684090455 0xdc41328299093a) (w 0x8a437784130dc2 0xee400f86eb0372 0xc3c37381e908d6 0x741868005006a)) (q (w 0x1c2f5853c803f 0x7ac11582130022 0x238c23b830b0392 0x5ac0f481b3003e) (w 0xc3418786e70376 0x1401a86e5003a 0x763d586a48023 0x1a8200fc26905d5))) (q (q (w 0x1c72013c0f701f2 0x7a01dc26b0556 0xa5c24a40538e5e 0x1d3c228844d00d7) (w 0xb1c009851504b2 0x62c0c284130d76 0x71c001406d8312 0x1144226801300fb)) (q (w 0x1144226807c8103 0x50c20f866880fb 0xe2c10184fb0072 0x8443168569058a) (w 0x20403e800d04be 0x113c2298305089a 0x6240c581850b46 0xe63a9806d0e7a)))) (q (q (q (w 0xe40c587f701e5 0x9540d685f68073 0x11340c584fd058e 0x11440c48453030a) (w 0x1f84148825880db 0x1f84382803900da 0x1d3a03ec1890316 0x1aec009851500d6)) (q (w 0xe4036825900fa 0x62c0c28451089a 0x22c31640138312 0xb5428d818b04b2) (w 0x4e00982d30dfa 0x1e7435540398842 0xec13586f280d7 0x1b600981408077))) (q (q (w 0x109203ec0130615 0x4c3d240818026 0x22e00981e28113 0x1232007c013001d) (w 0x4c01e409d8026 0x27e0098544807b 0x2d2054c01306d9 0x4c2f140af8026)) (q (w 0x2d600984aa8167 0xdea05dc013044d 0x4c1aa40c58026 0x3360098836818f) (w 0xdf2067c013086d 0x4c40040d18026 0x36e009815681a7 0x29203cc01300f1)))))) (q (q (q (q (q (w 0x4c10b40a58026 0x1ce009807281cf 0x29a074c01302bd 0x4c03240a78026) (w 0x3be009823880cb 0x892037c01300dd 0x4c01f40f38026 0xfe16e87188027)) (q (w 0xb7c34040fb8916 0x3ee07d80028207 0x20f4082c2dd0de9 0x2b42a985c70a92) (w 0x1bd407182408217 0x43602a812705ba 0x43431287d90199 0x8aa087c4150cc6))) (q (q (w 0x1741c984e309ca 0x1cac23580210e5a 0x215c26584c906f2 0xd7a02ec0fb0e4a) (w 0xfbc1c983c90136 0x190c02e836901a2 0xb5c38582a70ace 0x1bd407181fd0256)) (q (w 0x43c390866305ba 0x1c7c331810d0c4a 0x1c84331812b0216 0xb5c385405d821e) (w 0xb7428b86f48217 0xbbc0f780e6821b 0x9740cb410f84d2 0x1cb425280e703ce)))) (q (q (q (w 0x3ec39282dd021a 0xed403e405d80ba 0x6ec0f288e30422 0x17602e86c2821b) (w 0x238c03e41038206 0x1c940dd81e50342 0x1f2081c10301f6 0x6ec02d88e303ba)) (q (w 0xc7202dc0fb0e4a 0x674057853d0712 0x129c25281bb0402 0x72401040af8952) (w 0x2bc0c180a7046e 0x129425380a5035e 0x1a0412582e500b6 0x3ec39281bb00ba))) (q (q (w 0x1bd2010c51b0206 0x174340802105be 0x16e2d486248043 0x115c02a836908d6) (w 0x16c43d0836706c2 0xbd405687390b86 0x1c8c38f82fb05ee 0xb94340405d8042)) (q (w 0x107c396405d80ba 0x165406585170cc6 0x29e37a870b0d02 0xd8402a836900b5) (w 0xbd405385b106ce 0xb5c172868105ee 0x29e235805b85ba 0x141c057c00d0e55))))) (q (q (q (q (w 0x66c3c183cf0bfe 0x29c0cf805b08ae 0xbec17a805d05ba 0x41428d80210e46) (w 0xb7436140218d86 0x42c13480ae80b7 0x86361805b0042 0xf6402dc4130e41)) (q (w 0x1c7c17c82f50776 0x16e3bd805a80bb 0x1cb444285e70b66 0x1bd400685170e56) (w 0x1c8c17d82f705ea 0x1b0c16e80210e4e 0x1b0c28d8104814f 0xbdc17a805a815f))) (q (q (w 0x1bc02e85c30b62 0x3428b872b0e5a 0x92c0dd82dd0dea 0xfc36180210e4e) (w 0x8636180a7015e 0xfe0dd82dd00dd 0x8436e82e10d85 0x16e06884c88043)) (q (w 0x1d2202ec7f70459 0xe7404f40a7882a 0x32e20986f8815f 0x19fa046c3970119) (w 0x4bc3208623025a 0x524053867281a3 0x4c405340fb8276 0x3ec38e82d90d2a)))) (q (q (q (w 0x29c16c8730814f 0x18ca053c0fb0e3a 0x4c4096874900da 0x69207dc6950e62) (w 0x40dd82530bca 0x93c128820f031e 0x1a9a081c5430f12 0xc6c0b980ff0112)) (q (w 0x2ec41983cd010e 0x231a043c001033e 0xf3207fc07d014a 0xf22082c31b033e) (w 0x29605280ff038a 0x12405d817102ed 0x6ec08280a50ac6 0x29617082208093))) (q (q (w 0x3fe209858b0e85 0x2d2082c8330111 0x8427540b58162 0x46e01085a48217) (w 0x11e208ec0210a65 0x8408341258042 0x1de0108076820f 0x10a00bc021002d)) (q (w 0xc4c0db40218042 0x982021c4e30bae 0xf4136412781e6 0x67c130883307e6) (w 0x3ee02e80fb0caa 0x4ae37981370cf9 0x4b634a81370e39 0x18fa097c3d90f31))))))))) (q (q (q (q (q (q (q (w 0x3f638383e901fa 0x4c631981390ce5 0xf209ac25d00dd 0x1eb41e4413d82d2) (w 0xc5404440998132 0x97405d414183e2 0x47c16f81a90156 0x2fc3e9805f0046)) (q (w 0x1f4c07580aa8047 0x48c05f80230242 0x3360b480cc8157 0x424032800d1019) (w 0xac06c809901ca 0x48400387d3037a 0xb9406680ab005a 0x2fc01182e305be))) (q (q (w 0xd6c034402b8246 0xb4015808106a6 0x48c01180cd0156 0xae02480868047) (w 0x186011806100b9 0x314032c0f30871 0x1a4075806280d3 0x1f4c091805f0242)) (q (w 0x51a02fc023017e 0x8c030805f024e 0x19da011c7d3017e 0x8c3e9837f027a) (w 0x4aa02fc12300ca 0x186346875b0a3a 0x342034c12b0df1 0x1d041bf808780da)))) (q (q (q (w 0x86c067870c8157 0x17c19980230fa6 0xdfc0368740817f 0x8c3e980bf005a) (w 0x1f4c0438740805b 0x105404c406d8046 0x48c03680b907e6 0x1f2003c02d000e)) (q (w 0x35404b8169083a 0xdfc01681230172 0x1f4c01180070cee 0x3ea003c05f013a) (w 0x1f4c1bf80b100ce 0xb609687488047 0x17e05e80f7015d 0x3a405985130261))) (q (q (w 0x5840918439081e 0x2dc20a841301e6 0x146c0374067813e 0x3e4171802702ea) (w 0x19e02f800700ce 0x67c003851b004d 0x1cc004402780ce 0x5ec09f813b097a)) (q (w 0x1c2cd817f02fa 0xc9c054400980be 0x48402283cb0872 0x192036c0b707e6) (w 0x1b419d80658166 0x188a004c1230012 0x1b40b0813900ca 0x1f4c00486610d4a))))) (q (q (q (q (w 0x1054091805f000e 0x260338393004e 0x76075801d0a69 0x9e32f81290cf9) (w 0x2aa032c12300f1 0x2c403f40678fa6 0x19e004806680db 0x32428b841f014d)) (q (w 0x1f4c033808f00c6 0x2ec118801c80c7 0x2dc00387d300be 0x146c020401d80c6) (w 0x243e9801d04ba 0x7620a81008013 0x19e2020c0090fa6 0x9e12e851b004e))) (q (q (w 0x8c346807b00d5 0x10403485170a3a 0x1f4c00480270202 0x11430d4009800e) (w 0xf403580310446 0x67c0e7884d016a 0xdfc003812301ea 0x243e9821b0cee)) (q (w 0x25415d81108047 0xb6c0df829e804f 0x1ac07881c10063 0x61c02682bd00ea) (w 0xdfc00480070246 0x8c3e9821b0cee 0x240138030807b 0xb0402e40318246)))) (q (q (q (w 0x3c400580230062 0x243e9837f0cee 0x2c0e582548017 0x34a005c0230012) (w 0x3c017822f036a 0x3b40588091004e 0x1c091800b00d6 0x86c33b837f0012)) (q (w 0x232005c03d0fa6 0xbc03e800f043a 0x3b4058809102aa 0x13c035808101de) (w 0x86c01e800b0096 0x1f4c091837f0cee 0x194003c009000e 0x1c32005c7d30202))) (q (q (w 0x1f4c003800b082a 0x4d2003c00905be 0x10c3a2400982ea 0x107c333400b8862) (w 0x8e08185ce801f 0x172c2c48609049d 0xbe2e480278bae 0x172a018c5cf0b15)) (q (w 0x17da005c00b0c02 0x16a01ec1a30596 0x2b4008404183fa 0xdcc09787b48023) (w 0x1161f0811a8087 0x26c05680490ae1 0x8f411a84468093 0x1362c880888097)))))) (q (q (q (q (q (w 0x13e12580a50005 0x43c2cb87c30095 0x13c38386d9045a 0x1294026404b8a36) (w 0x1d2a025c04b045a 0x41c08e85d700b2 0x13607080df1082 0x20d419f83e50089)) (q (w 0xd7c08380570c22 0x7cc0608537009a 0x7c17782b1055a 0x69c12e865f006e) (w 0x1a7c37d876b0db2 0x1be4022c3710e0e 0x12e28d804b0e06 0x69c00881030061))) (q (q (w 0x4342b8876b0db2 0xc637c87070096 0x124011c0230869 0xfc36c81a70ae2) (w 0x1c0c1b8800305c2 0x12c38386f90062 0xfe28b87768063 0x156c00f828b1101)) (q (w 0x9a4081804d8b26 0x4401f81b9009f 0x4c08685710ed6 0x19c202bc0310096) (w 0xdc41af80e3083e 0x3fa02ec771007e 0x15c437581d3004e 0x1972013c1bb00de)))) (q (q (q (w 0xa2c2cc841f003e 0x172443185d701c6 0x1741ec802706e2 0x9e0dd806f0ae2) (w 0x6e415f8269005d 0x4402e83d9004e 0x15c3b5806f0ae2 0x9e018804b0376)) (q (w 0x124081804d0ae1 0x1dac37087df00de 0x6ec01880270e8e 0xbe33c80278096) (w 0xbc009c0130931 0x572018c0270de6 0x16740b5404b804e 0x175c186828d0b12))) (q (q (w 0xf6421a885910c6 0x1b6c03780490ae2 0x18ec01781bb0096 0x1c3c38d86f30062) (w 0xbe1268027804e 0x103c0a984090115 0x164a018c4130376 0xea024c01f0206)) (q (w 0x1b640d38049082a 0x9a4024404b8e0e 0x105401f803b0372 0x15c400884130096) (w 0xbc3b581bb00de 0x4c379403f804e 0xbc01f80270062 0x9e20984988027))))) (q (q (q (q (w 0xb620f85170059 0x4c08980690cee 0x4e0898013003a 0x952017c58b01ad) (w 0x4c34b40318026 0x88c042801a807f 0x8ec0448417062a 0x1a9c000802b0106)) (q (w 0x7f42ec80888037 0x2b402186a70c42 0x4c36c801b0ae2 0x6e018876b007e) (w 0x83c04d80e310c1 0x107c000802b0cda 0x10e353800504d2 0x15c435780ad009d))) (q (q (w 0xfc00d80438086 0x6e3b580130062 0xb9a024c0bb0ae1 0x1d6c3b581130036) (w 0xf3c0a0401b8026 0x173c04d81028097 0x1b6402585c90056 0x2b4011402b834e)) (q (w 0x1c0c1b8802b0ae2 0xfc01886d9034e 0xc4021801b0ed6 0x1a9c009876b007e) (w 0x184009875b0026 0x162a00dc0130226 0x2e05683d90016 0x104c009801b0c15)))) (q (q (q (w 0x63200dc0130d4e 0x2940ed4023882a 0xae12a801b03a2 0x7f4310805506c5) (w 0x43c2c7861301ce 0x76c01587070df2 0x7442528493067a 0xae12a851b0036)) (q (w 0x146c01580450e05 0x19e4126822d047a 0x1bc08784408057 0x104c0074031800a) (w 0x42c02c8032801f 0x122c0eb851f0e06 0x37c3b5806f0882 0xcf437c865f01c2))) (q (q (w 0x104c20f80890136 0x3740cf80bb039e 0x2162019c7090d3e 0xf641b887e9022a) (w 0x1c1c00580ca807f 0x1dac0d386d90ae2 0xac00d87090066 0x26c05680488017)) (q (w 0x17e432e80338fa2 0x6e413480328087 0x1dac021841f0eee 0x2c071828d0516) (w 0x7a005c02b01ba 0x7f40734033806e 0x10e14481aa806f 0x11625281d70765))))))) (q (q (q (q (q (q (w 0x412024c1d70111 0x67c024404b833e 0x1f7c01086708093 0x2b40218413083e) (w 0x2c08c80490ae2 0x1c1c35a87590056 0x863b586ef0d2e 0x842f680410005)) (q (w 0x8634b84a5082e 0x44373814f04e5 0x15c42ad855f021e 0xac2ab858f0062) (w 0x2b40a740498036 0x104c36a86af0eb6 0x163c01885710092 0x6c2ad85570abe))) (q (q (w 0x30c02240318056 0xdc0cf8413008b 0xac00d80110ae2 0x1abc03780508093) (w 0x45c00180490882 0xac00d80210062 0x15c2010c76b0016 0xc604d804b0022)) (q (w 0x12608b809b0209 0x1d1c42085d70a92 0x136209819f0ee2 0x10c37c88410e05) (w 0x104c2e5804b0136 0x122002c00504d2 0x67c02680050aae 0xe40178746800b)))) (q (q (q (w 0x10c0c0861d0c72 0x1d9438387710dde 0x16c4010876b0036 0x45c2ab85cb0aba) (w 0x17243b1402f8016 0x10a01cc3d9029e 0x104c37c86e10fbe 0x157c2e5802f0072)) (q (w 0x4408b855b0aae 0x2c00d80050ae2 0x16010802b0ed6 0x83c13485fd0ae1) (w 0x1a5c00086af00de 0x16642ed40018882 0x107421880250bae 0xf3c1f980810e92))) (q (q (w 0x2842b8865504c2 0x9a4021809b015a 0x1438487770de2 0x6c005876b0002) (w 0x1b400440018056 0x14940a640058172 0x10ac002804701fa 0x1b6438385210df2)) (q (w 0x5140638620800b 0x155c3c180030f6a 0x7c400f830d0b1e 0x1420a80f30076) (w 0x110404d83450756 0x8640e7884d0876 0x6c0cf806f0176 0x1c1c01580010a42))))) (q (q (q (q (w 0x1606e876b0db2 0x17d4049852500a5 0x262b887070df2 0x64c1c681250b79) (w 0x171c3e6856107a6 0x7c06f80170b1e 0x2420a803b0cbe 0x14840028571015a)) (q (w 0x1c1c34f802b0002 0x69c36c801b0dfe 0x81c11f40058ed6 0x14142318071079e) (w 0x6443c4807b0a76 0xec15782b30a4a 0x6ac2a388610ab6 0x1bec0008521022e))) (q (q (w 0x1b6437f87070d3e 0x1bc2208005034e 0x2e00d876b0056 0x1be414e841d0cbd) (w 0x18fc1e783f30102 0x2c04d80a104c2 0x69c36c80010056 0x36c0cc400b8ed6)) (q (w 0x1e242af823308c6 0xec15985250322 0x17f40d585470ab6 0x15c400480ad1102) (w 0x1b640d380050016 0x429087070dfe 0x428b801b0ed6 0x160cf80448003)))) (q (q (q (w 0x2637980e30f01 0x15c4002804105cd 0x45c2ad855f029e 0x105c004876b0062) (w 0x44c28b871d094a 0x6c389871b0de6 0x26000870f0056 0x2e2b885ad007d)) (q (w 0x1b6c05181d9008d 0x1dac05d807b083e 0x37407186610016 0x4ca005c7130de6) (w 0x1bc1e6843b061a 0xc08b82e10136 0x175c2e585490f06 0xac005819f1082))) (q (q (w 0x438d801b0e2e 0xf6403b88628023 0x5c0088570802f 0x2438b863b0016) (w 0x1c6c37986a30056 0x4387801b0e26 0x401386f28013 0x6000860b0012)) (q (w 0x4dc00c8129001d 0x4089801d0002 0x63401686f28013 0x2e00080090226) (w 0x44c00080090045 0x2600680018016 0x852001c0370005 0x82c3024007800e)))))) (q (q (q (w 0x1e2a005c46d0a0e 0xf640038033054e 0x19f434782b70016 0x19fc34586930d0a) (w 0x92c3e9800102ce 0x1f4c0008244800f 0xf4241805a8017 0x19fc34287950436)) (q (w 0x162c01a400f894a 0x1f0c3428003000a 0x105c007810f0b2e 0x19fc12580070016) (w 0xa43e980010d26 0xe32d87d30002 0x400184130051 0x19f2001c65b0fa6))) (q (q (w 0x3400140058cb6 0x1f4c00980048007 0x52002c0030a36 0xc3e980130cb6) (w 0x434c800d000a 0x6006865b0fa6 0x43e980090cf5 0x3fb865b0ed6)) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h39 h55 h59 h61 h95 h97 h109 h110
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u46 := (R u110 Z2329 110)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1223,Z2266,Z3860⟩,⟨(R u65 Z443 65),Z1439,Z2691,Z3967⟩,⟨Z671,(R u98 Z1735 98),(R (R Z3092 u59 59) u64 64),Z4060⟩,⟨(R u82 Z906 82),Z2055,Z3572,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1271,(R u110 Z2367 110),Z3902⟩,⟨Z518,Z1500,Z2768,Z3986⟩,⟨(R Z772 u111 111),Z1799,Z3177,Z4085⟩,⟨Z962,(R u109 Z2109 109),Z3637,Z962⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1323 82),(R Z2537 u97 97),Z3925⟩,⟨Z559,Z1536,(R (R Z2884 u55 55) u64 64),(R Z4019 u23 23)⟩,⟨Z792,(R Z1877 u45 45),Z3328,Z4136⟩,⟨Z1057,(R (R Z2196 u47 47) u59 59),Z3719,Z1057⟩⟩,⟨⟨Z382,Z1395,(R (R Z2641 u119 119) u123 123),Z3946⟩,⟨Z620,(R u127 (R u95 Z1597 95) 127),(R (R Z2964 u123 123) u125 125),Z4041⟩,⟨Z822,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3467,Z4153⟩,⟨(R u82 Z1115 82),Z2235,Z3784,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1227,(R u110 (R u109 Z2307 109) 110),Z3866⟩,⟨(R u65 Z450 65),(R u61 Z1454 61),Z2699,Z3974⟩,⟨Z702,(R u98 Z1742 98),Z3112,Z4064⟩,⟨(R u82 Z912 82),(R Z2062 u103 103),Z3579,(R u82 Z912 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1282,(R u110 Z2371 110),Z3909⟩,⟨Z525,Z1504,Z2783,Z3996⟩,⟨Z780,(R u98 Z1827 98),(R u110 Z3220 110),Z4097⟩,⟨(R u18 Z981 18),(R u98 Z2145 98),Z3665,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1332 82),(R u34 (R u18 Z2560 18) 34),Z3933⟩,⟨Z588,Z1541,(R (R Z2909 u119 119) u128 128),(R Z4026 u23 23)⟩,⟨Z796,Z1905,Z3339,Z4140⟩,⟨Z1065,(R (R Z2219 u111 111) u123 123),Z3756,Z1065⟩⟩,⟨⟨Z401,Z1401,(R (R Z2646 u119 119) u123 123),Z3954⟩,⟨Z646,Z1606,Z2977,Z4045⟩,⟨(R u18 (R u1 Z836 1) 18),Z2011,Z3493,Z4159⟩,⟨(R u95 Z1160 95),Z2242,Z3792,(R u95 Z1160 95)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1236,(R u110 (R u109 Z2357 109) 110),Z3875⟩,⟨Z486,(R u95 Z1474 95),Z2732,Z3978⟩,⟨Z718,(R u39 Z1764 39),(R (R Z3122 u123 123) u128 128),Z4072⟩,⟨Z926,(R Z2089 u45 45),Z3615,Z926⟩⟩,⟨⟨Z185,(R u18 Z1296 18),(R (R (R Z2458 u46 46) u47 47) u64 64),Z3916⟩,⟨Z542,Z1514,Z2795,Z4011⟩,⟨Z784,(R u98 Z1837 98),(R (R Z3225 u125 125) u128 128),Z4116⟩,⟨(R u82 Z998 82),(R u110 (R u98 Z2154 98) 110),Z3684,(R u82 Z998 82)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3937⟩,⟨Z607,Z1548,(R u61 Z2918 61),(R Z4030 u23 23)⟩,⟨Z812,(R u110 (R u98 Z1936 98) 110),Z3439,Z4145⟩,⟨(R u18 Z1082 18),Z2224,Z3761,(R u18 Z1082 18)⟩⟩,⟨⟨Z406,Z1426,Z2665,Z3959⟩,⟨Z652,(R u95 Z1637 95),Z2995,Z4049⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z2019 39),Z3500,Z4163⟩,⟨Z1197,Z2254,Z3826,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1260,(R u110 (R u109 Z2362 109) 110),Z3897⟩,⟨(R Z510 u66 66),(R u95 Z1485 95),(R Z2751 u125 125),(R Z3982 u23 23)⟩,⟨(R (R Z748 u31 31) u47 47),Z1782,(R u63 (R u61 Z3135 61) 63),Z4076⟩,⟨Z950,(R u109 Z2096 109),Z3619,Z950⟩⟩,⟨⟨(R u1 Z205 1),(R u18 Z1305 18),(R (R Z2486 u111 111) u128 128),Z3921⟩,⟨Z547,Z1530,Z2859,Z4015⟩,⟨Z788,(R u98 Z1841 98),Z3323,Z4122⟩,⟨(R u82 Z1010 82),Z2179,Z3703,(R u82 Z1010 82)⟩⟩,⟨⟨(R u39 Z318 39),(R u95 Z1372 95),(R (R Z2616 u55 55) u59 59),Z3942⟩,⟨Z616,(R u127 (R u95 Z1589 95) 127),Z2947,Z4034⟩,⟨Z817,(R u110 (R u98 Z1948 98) 110),Z3462,Z4149⟩,⟨(R u82 Z1103 82),Z2229,Z3765,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1433,Z2680,(R Z3963 u23 23)⟩,⟨(R u109 Z659 109),(R u34 (R u1 Z1668 1) 34),Z3004,Z4056⟩,⟨(R u18 (R Z900 u2 2) 18),Z2051,Z3559,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1215,Z2259,Z3832,Z1215⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1224,Z2267,Z3861⟩,⟨(R u65 Z446 65),Z1440,Z2692,Z3970⟩,⟨Z677,(R u98 Z1736 98),(R (R Z3093 u59 59) u64 64),Z4061⟩,⟨(R u82 Z907 82),Z2056,Z3575,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1274,(R u110 Z2368 110),Z3903⟩,⟨Z519,Z1501,Z2778,Z3987⟩,⟨Z777,(R u34 Z1810 34),(R u61 Z3182 61),Z4091⟩,⟨Z963,(R u34 Z2119 34),Z3639,Z963⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1325 82),(R Z2538 u97 97),Z3926⟩,⟨Z562,Z1538,Z2898,(R Z4020 u23 23)⟩,⟨Z793,(R u109 Z1886 109),Z3333,Z4137⟩,⟨Z1058,Z2198,Z3721,Z1058⟩⟩,⟨⟨Z389,Z1397,(R (R Z2642 u119 119) u123 123),Z3947⟩,⟨Z621,(R u127 (R u95 Z1598 95) 127),Z2965,Z4042⟩,⟨Z823,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3488,Z4154⟩,⟨(R u82 Z1119 82),Z2236,Z3787,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1228,(R u110 (R u109 Z2309 109) 110),Z3868⟩,⟨(R u65 Z452 65),(R u61 Z1457 61),Z2700,Z3975⟩,⟨Z714,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3118 u123 123) u128 128),Z4065⟩,⟨(R u82 Z914 82),Z2064,Z3589,(R u82 Z914 82)⟩⟩,⟨⟨(R Z164 u2 2),Z1285,(R u110 Z2381 110),Z3911⟩,⟨Z529,Z1510,Z2787,Z4000⟩,⟨Z781,(R u98 Z1828 98),Z3221,Z4099⟩,⟨(R u18 Z982 18),(R u110 (R u98 Z2148 98) 110),Z3670,(R u18 Z982 18)⟩⟩,⟨⟨Z275,Z1341,(R u34 (R u18 Z2561 18) 34),Z3934⟩,⟨Z590,Z1545,(R (R Z2910 u119 119) u128 128),(R Z4027 u23 23)⟩,⟨Z797,(R u34 Z1911 34),Z3351,Z4142⟩,⟨Z1069,(R (R Z2221 u111 111) u123 123),Z3758,Z1069⟩⟩,⟨⟨Z402,Z1404,Z2647,Z3955⟩,⟨(R u109 Z648 109),(R (R Z1629 u31 31) u64 64),Z2990,Z4046⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z2013 39),Z3495,Z4160⟩,⟨(R u95 Z1169 95),Z2250,Z3800,(R u95 Z1169 95)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1238,(R u110 (R u109 Z2358 109) 110),Z3881⟩,⟨Z489,(R u95 Z1475 95),(R (R Z2747 u119 119) u125 125),Z3979⟩,⟨Z724,(R u39 Z1765 39),(R u63 (R u61 Z3125 61) 63),Z4073⟩,⟨Z937,(R u109 Z2091 109),Z3616,Z937⟩⟩,⟨⟨Z194,(R u18 Z1297 18),(R (R (R Z2459 u46 46) u47 47) u64 64),Z3917⟩,⟨Z543,Z1515,Z2802,Z4012⟩,⟨Z785,(R u98 Z1838 98),Z3317,Z4117⟩,⟨(R u82 Z1000 82),(R u98 Z2157 98),Z3686,(R u82 Z1000 82)⟩⟩,⟨⟨Z300,(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3938⟩,⟨Z612,(R u127 (R u95 Z1583 95) 127),(R u61 Z2919 61),(R Z4031 u23 23)⟩,⟨Z813,(R u110 (R u98 Z1942 98) 110),Z3445,Z4146⟩,⟨(R u18 Z1087 18),Z2226,Z3762,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z411 1),Z1429,Z2670,Z3960⟩,⟨(R u109 Z653 109),(R Z1658 u128 128),Z2997,Z4050⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z2020 39),Z3501,Z4164⟩,⟨Z1200,Z2256,Z3829,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1265,(R u110 (R u109 Z2363 109) 110),Z3899⟩,⟨Z512,(R u95 Z1487 95),(R (R Z2752 u119 119) u125 125),Z3983⟩,⟨(R (R Z749 u31 31) u47 47),Z1792,(R u63 (R u61 Z3137 61) 63),Z4077⟩,⟨Z952,(R u109 Z2102 109),Z3620,Z952⟩⟩,⟨⟨(R u1 Z207 1),Z1311,Z2488,(R Z3922 u23 23)⟩,⟨Z548,Z1532,Z2871,Z4016⟩,⟨Z789,Z1850,Z3324,Z4123⟩,⟨(R u82 Z1011 82),(R (R Z2191 u47 47) u59 59),Z3704,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z321 u23 23),(R u95 Z1379 95),(R (R Z2619 u55 55) u59 59),(R Z3943 u23 23)⟩,⟨Z617,(R u127 (R u95 Z1592 95) 127),(R (R Z2959 u123 123) u125 125),Z4035⟩,⟨Z818,(R u110 (R u98 Z1949 98) 110),Z3463,Z4150⟩,⟨(R u82 Z1107 82),Z2230,Z3769,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1436,Z2681,Z3964⟩,⟨(R u109 Z660 109),(R u34 (R u1 Z1669 1) 34),Z3015,Z4057⟩,⟨(R u82 Z901 82),Z2052,Z3560,(R u82 Z901 82)⟩,⟨Z1216,Z2261,Z3849,Z1216⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1225,Z2269,Z3863⟩,⟨(R u65 Z447 65),Z1441,Z2693,Z3972⟩,⟨(R Z694 u46 46),(R u98 Z1737 98),(R (R Z3094 u59 59) u64 64),Z4062⟩,⟨(R u82 Z909 82),(R Z2059 u103 103),Z3577,(R u82 Z909 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1277,(R u110 Z2369 110),Z3904⟩,⟨Z522,Z1502,Z2781,Z3988⟩,⟨Z778,(R u34 Z1813 34),(R u61 Z3184 61),Z4093⟩,⟨Z964,(R u34 Z2125 34),Z3641,Z964⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1328 82),(R u34 (R u18 Z2551 18) 34),Z3929⟩,⟨Z564,Z1539,(R (R Z2906 u119 119) u128 128),(R Z4023 u23 23)⟩,⟨Z794,(R u109 Z1898 109),Z3335,Z4138⟩,⟨Z1059,(R (R Z2217 u111 111) u123 123),Z3722,Z1059⟩⟩,⟨⟨Z395,Z1398,(R Z2644 u123 123),Z3950⟩,⟨(R Z643 u45 45),(R u127 (R u95 Z1599 95) 127),Z2966,Z4043⟩,⟨Z826,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3489,Z4156⟩,⟨(R u82 Z1121 82),Z2240,Z3789,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1230,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3869⟩,⟨Z455,(R u61 Z1466 61),(R u61 Z2705 61),Z3976⟩,⟨(R u110 Z715 110),Z1746,(R (R Z3119 u123 123) u128 128),Z4068⟩,⟨(R u82 (R Z916 u66 66) 82),Z2068,Z3613,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z172,(R u18 Z1290 18),Z2435,Z3914⟩,⟨Z531,Z1512,Z2788,Z4006⟩,⟨Z782,(R u98 Z1829 98),(R u110 Z3222 110),Z4101⟩,⟨(R u18 Z985 18),(R u98 Z2151 98),Z3680,(R u18 Z985 18)⟩⟩,⟨⟨Z287,(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3935⟩,⟨Z594,Z1546,Z2912,(R Z4028 u23 23)⟩,⟨Z804,(R u34 Z1918 34),Z3388,Z4143⟩,⟨Z1070,(R (R Z2222 u111 111) u123 123),Z3759,Z1070⟩⟩,⟨⟨Z404,Z1413,Z2652,Z3956⟩,⟨Z650,(R (R Z1630 u31 31) u64 64),Z2992,Z4047⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z2014 39),Z3496,Z4161⟩,⟨(R Z1178 u119 119),Z2252,Z3817,(R Z1178 u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1247,(R u110 (R u109 Z2359 109) 110),Z3895⟩,⟨Z497,Z1478,(R (R Z2748 u119 119) u125 125),Z3980⟩,⟨Z735,Z1780,(R u63 (R u61 Z3126 61) 63),Z4074⟩,⟨(R Z938 u23 23),Z2093,Z3617,(R Z938 u23 23)⟩⟩,⟨⟨(R u1 Z195 1),(R u18 Z1302 18),(R (R Z2460 u47 47) u64 64),Z3918⟩,⟨Z544,Z1516,Z2804,Z4013⟩,⟨Z786,(R u98 Z1839 98),Z3318,Z4119⟩,⟨(R u82 Z1007 82),(R u110 (R u98 Z2160 98) 110),Z3688,(R u82 Z1007 82)⟩⟩,⟨⟨(R u39 Z309 39),(R u95 Z1368 95),Z2594,Z3939⟩,⟨Z613,(R u127 (R u95 Z1586 95) 127),(R u61 Z2931 61),(R Z4032 u23 23)⟩,⟨Z814,(R u98 Z1943 98),Z3452,Z4147⟩,⟨(R u18 Z1088 18),Z2227,Z3763,(R u18 Z1088 18)⟩⟩,⟨⟨(R u1 Z414 1),Z1430,Z2678,Z3961⟩,⟨(R u109 Z654 109),(R u34 (R u1 Z1663 1) 34),Z2998,Z4051⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z2021 39),Z3505,Z4166⟩,⟨Z1202,Z2257,Z3830,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1267,(R u110 (R u109 Z2364 109) 110),(R Z3900 u23 23)⟩,⟨Z513,Z1490,Z2753,Z3984⟩,⟨(R u95 Z762 95),(R (R Z1794 u97 97) u103 103),(R u63 (R u61 Z3139 61) 63),Z4078⟩,⟨Z953,(R u109 Z2103 109),Z3632,Z953⟩⟩,⟨⟨(R u65 Z226 65),(R u82 Z1316 82),Z2513,Z3923⟩,⟨Z551,Z1534,(R (R Z2880 u55 55) u64 64),(R Z4017 u23 23)⟩,⟨Z790,Z1852,Z3325,Z4134⟩,⟨(R Z1046 u23 23),(R (R Z2193 u47 47) u59 59),Z3706,(R Z1046 u23 23)⟩⟩,⟨⟨Z328,(R u95 Z1384 95),(R (R Z2620 u55 55) u59 59),Z3944⟩,⟨Z618,(R u127 (R u95 Z1594 95) 127),(R (R Z2960 u123 123) u125 125),Z4036⟩,⟨Z819,(R u98 Z1950 98),Z3464,Z4151⟩,⟨(R u82 Z1109 82),Z2231,Z3773,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z426 1),Z1437,Z2682,Z3965⟩,⟨(R u109 Z663 109),(R u34 Z1723 34),Z3017,Z4058⟩,⟨(R u82 Z902 82),Z2053,Z3561,(R u82 Z902 82)⟩,⟨Z1218,Z2262,Z3854,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1226,Z2271,Z3864⟩,⟨(R u65 Z449 65),Z1442,Z2697,Z3973⟩,⟨(R Z695 u46 46),(R u98 Z1739 98),(R (R Z3096 u59 59) u64 64),Z4063⟩,⟨(R u82 Z910 82),(R Z2061 u103 103),Z3578,(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1280,(R u110 Z2370 110),Z3907⟩,⟨Z524,Z1503,Z2782,Z3995⟩,⟨Z779,(R u98 Z1826 98),(R (R Z3203 u46 46) u64 64),Z4095⟩,⟨(R u18 Z971 18),(R u34 Z2132 34),Z3661,(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1329 82),(R u34 (R u18 Z2557 18) 34),Z3931⟩,⟨Z586,Z1540,(R (R Z2907 u119 119) u128 128),(R Z4025 u23 23)⟩,⟨Z795,(R (R Z1901 u97 97) u103 103),Z3337,Z4139⟩,⟨Z1064,(R Z2218 u111 111),Z3724,Z1064⟩⟩,⟨⟨Z400,Z1400,(R (R Z2645 u119 119) u123 123),Z3952⟩,⟨Z645,(R u95 Z1600 95),Z2969,Z4044⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3491,Z4157⟩,⟨(R u95 Z1157 95),Z2241,Z3791,(R u95 Z1157 95)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1235,(R u110 (R u109 Z2356 109) 110),Z3874⟩,⟨Z478,(R Z1468 u31 31),(R u61 Z2708 61),Z3977⟩,⟨(R u110 Z716 110),(R u39 Z1763 39),(R (R Z3120 u123 123) u128 128),Z4070⟩,⟨Z917,Z2080,Z3614,Z917⟩⟩,⟨⟨Z184,(R u18 Z1293 18),(R (R (R Z2456 u46 46) u47 47) u64 64),Z3915⟩,⟨Z539,Z1513,Z2794,Z4008⟩,⟨Z783,(R u98 Z1836 98),(R u110 Z3223 110),Z4115⟩,⟨(R u82 Z997 82),(R u98 Z2152 98),Z3683,(R u82 Z997 82)⟩⟩,⟨⟨Z288,(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),Z3936⟩,⟨Z601,Z1547,(R u61 Z2917 61),(R Z4029 u23 23)⟩,⟨Z808,(R u98 Z1932 98),Z3434,Z4144⟩,⟨Z1076,Z2223,Z3760,Z1076⟩⟩,⟨⟨Z405,Z1424,Z2654,Z3958⟩,⟨(R u109 Z651 109),(R (R Z1631 u31 31) u64 64),Z2994,Z4048⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z2016 39),Z3498,Z4162⟩,⟨Z1182,Z2253,Z3823,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1248,(R u110 (R u109 Z2361 109) 110),Z3896⟩,⟨Z498,(R u95 Z1484 95),(R (R Z2750 u119 119) u125 125),(R Z3981 u23 23)⟩,⟨(R (R Z747 u31 31) u47 47),Z1781,(R u63 (R u61 Z3128 61) 63),Z4075⟩,⟨(R Z940 u23 23),Z2094,Z3618,(R Z940 u23 23)⟩⟩,⟨⟨(R u1 Z200 1),(R u18 Z1303 18),(R u110 Z2476 110),Z3919⟩,⟨Z545,Z1529,Z2805,Z4014⟩,⟨Z787,(R u98 Z1840 98),Z3321,Z4121⟩,⟨(R u82 Z1009 82),Z2170,Z3697,(R u82 Z1009 82)⟩⟩,⟨⟨(R u39 Z315 39),Z1370,(R (R Z2615 u55 55) u59 59),Z3940⟩,⟨Z615,(R u127 (R u95 Z1588 95) 127),Z2946,(R Z4033 u23 23)⟩,⟨Z816,(R u98 Z1944 98),Z3460,Z4148⟩,⟨(R u18 Z1089 18),Z2228,Z3764,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z421 1),Z1432,Z2679,Z3962⟩,⟨(R u109 Z657 109),(R u34 (R u1 Z1666 1) 34),Z3001,Z4054⟩,⟨(R u18 Z891 18),Z2031,Z3524,Z4167⟩,⟨Z1212,Z2258,Z3831,Z1212⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1268,(R u110 (R u109 Z2365 109) 110),Z3901⟩,⟨Z516,(R Z1498 u125 125),Z2767,Z3985⟩,⟨(R u95 Z764 95),(R (R Z1795 u97 97) u103 103),(R u61 (R Z3149 u45 45) 61),Z4081⟩,⟨Z961,Z2106,Z3635,Z961⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1319 82),Z2525,Z3924⟩,⟨Z556,Z1535,(R (R Z2883 u55 55) u64 64),(R Z4018 u23 23)⟩,⟨Z791,(R u39 Z1856 39),Z3327,Z4135⟩,⟨Z1053,(R (R Z2195 u47 47) u59 59),Z3716,Z1053⟩⟩,⟨⟨Z331,Z1394,Z2623,Z3945⟩,⟨Z619,(R u127 (R u95 Z1595 95) 127),(R (R Z2961 u123 123) u125 125),Z4039⟩,⟨Z821,(R u39 Z1965 39),Z3465,Z4152⟩,⟨(R u82 Z1113 82),Z2233,Z3774,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z440 65),Z1438,Z2690,Z3966⟩,⟨(R u109 Z664 109),(R u34 (R Z1729 u2 2) 34),Z3071,Z4059⟩,⟨(R u82 Z903 82),Z2054,Z3566,(R u82 Z903 82)⟩,⟨Z1222,Z2265,Z3858,Z1222⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
