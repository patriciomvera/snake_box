import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2577496 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 102816619602099) (lf 121510263619740) (lf 119856968712216)) (node (lf 47830836371463) (lf 68723570810909) (lf 68726792478765) (lf 1335420)) (node (lf 87971601793174) (lf 1663051) (lf 3178789) (lf 14362312790)) (node (lf 15637749897) (lf 7852466261) (lf 3514795) (lf 15637749897))) (node (node (lf 95118293082253) (lf 12685090997) (lf 106993846205060452603936802) (lf 126454307012636)) (node (lf 7969822190145161576596) (lf 1548473) (lf 134156727894226) (lf 12214796342)) (node (lf 10805829777) (lf 630859) (lf 3359031) (lf 15436914790)) (node (lf 1053937981860438178) (lf 119311441748167) (lf 3391859) (lf 1053937981860438178))) (node (node (lf 113811198713999) (lf 100617260679318) (lf 1612345848116297798) (lf 126454441230366)) (node (lf 120409073885339) (lf 1679555) (lf 1693419988130267192) (lf 13826023502)) (node (lf 1384611) (lf 113813011087502) (lf 3547567) (lf 983152)) (node (lf 11142112670088899674150) (lf 66526963769417) (lf 3473791) (lf 11142112670088899674150))) (node (node (lf 5570224147) (lf 33539064422427) (lf 66528037642281) (lf 14630469667)) (node (lf 8117414157133615939732) (lf 127007486189767) (lf 3326211) (lf 117661569302606)) (node (lf 127005875314855) (lf 63228026216531) (lf 3162451) (lf 127005875314855)) (node (lf 11216124826914660876304) (lf 990912328639266970) (lf 9664503824) (lf 11216124826914660876304)))) (node (node (node (lf 4764852231) (lf 837769598330101922) (lf 6510338079) (lf 10201464856)) (node (lf 118209782161559) (lf 12685107373) (lf 7584194665) (lf 11677859886)) (node (lf 1318945) (lf 50033081278475) (lf 3162407) (lf 128657491050586)) (node (lf 58827831877675) (lf 14832804051) (lf 3342691) (lf 58827831877675))) (node (node (lf 17043571204103) (lf 31339772796951) (lf 8634112179769926238370) (lf 10469965852)) (node (lf 17044376608787) (lf 103366442483872) (lf 2007157) (lf 113262180548666)) (node (lf 1335331) (lf 630797) (lf 3178809) (lf 1015909)) (node (lf 4094042157) (lf 118761685926038) (lf 3375481) (lf 4094042157))) (node (node (lf 1187857) (lf 66524279136281) (lf 127008828350631) (lf 10604216350)) (node (lf 119859250970779) (lf 1745101) (lf 1711436585663037532) (lf 1597536)) (node (lf 1482921) (lf 6510207053) (lf 3293509) (lf 1015928)) (node (lf 97318524510375) (lf 119311374647496) (lf 85771570872336) (lf 97318524510375))) (node (node (lf 117108525703317) (lf 11584834534455803985946) (lf 1630362445917470794) (lf 1335397)) (node (lf 18144022454295) (lf 1035941177416278210) (lf 3514795) (lf 126457662455886)) (node (lf 1035927981128999074) (lf 102158438002440724053245970) (lf 3424599) (lf 1035927981128999074)) (node (lf 11879702673) (lf 53332555817037) (lf 133050571571216) (lf 11879702673)))) (node (node (node (lf 109962438312073) (lf 3825639475) (lf 6376054815) (lf 86871887822876)) (node (lf 117659959279767) (lf 12684992669) (lf 64329148555347) (lf 113261912113206)) (node (lf 53328528793617) (lf 99740291233316286277107722) (lf 3244331) (lf 827488)) (node (lf 58827831861259) (lf 16443449557) (lf 3359083) (lf 58827831861259))) (node (node (lf 25840603750411) (lf 11437260579666835849238) (lf 860261) (lf 100066161770526)) (node (lf 50031738724379) (lf 680003) (lf 68727329415253) (lf 12483076154)) (node (lf 811043) (lf 15906480269) (lf 3359035) (lf 133056342933606)) (node (lf 15906218155) (lf 53332287348821) (lf 3219847) (lf 15906218155))) (node (node (lf 720655664502898824) (lf 12416639157) (lf 127558852591782) (lf 12482723875)) (node (lf 51131384602653) (lf 56630687899719) (lf 778303) (lf 15436636262)) (node (lf 30239724216359) (lf 7583948817) (lf 3342663) (lf 30239724216359)) (node (lf 96768768688294) (lf 12765570287955625000986) (lf 95667175669776) (lf 96768768688294))) (node (node (lf 17044108140563) (lf 103366643826858) (lf 129207851638955) (lf 15704342563)) (node (lf 86441664369572614550798358) (lf 7047028807) (lf 3244303) (lf 13825409102)) (node (lf 3825606697) (lf 133605361377491) (lf 3440987) (lf 3825606697)) (node (lf 1466419) (lf 68725718605853) (lf 86871619387416) (lf 1466419)))) (node (node (node (lf 5033287691) (lf 12416622771) (lf 6510288929) (lf 113260167282716)) (node (lf 101715094446217) (lf 4228341791) (lf 1666395641519816754) (lf 12214640694)) (node (lf 88521357631633) (lf 129207314800843) (lf 3457327) (lf 16241279072)) (node (lf 129204361732267) (lf 12617996333166656897094) (lf 3375473) (lf 129204361732267))) (node (node (lf 43433863667727) (lf 100617327796375) (lf 1908965) (lf 117658348077086)) (node (lf 50029859659787) (lf 1728707) (lf 112434528969722038816768052) (lf 133053390143546)) (node (lf 1859747) (lf 43435743043599) (lf 3522875) (lf 133056611369066)) (node (lf 15906349229) (lf 53332287348761) (lf 3359103) (lf 15906349229))) (node (node (lf 792721505079361672) (lf 12416524441) (lf 62129454243881) (lf 1597603)) (node (lf 103914386186389) (lf 98530627489893313900199942) (lf 3195139) (lf 16241942642)) (node (lf 56628540137479) (lf 1728595) (lf 3342667) (lf 56628540137479)) (node (lf 1450033) (lf 120410684874907) (lf 113259361976336) (lf 1450033))) (node (node (lf 30238650327059) (lf 1548349) (lf 129207784521898) (lf 16241680498)) (node (lf 88521357615255) (lf 15638012103) (lf 3440927) (lf 14362124374)) (node (lf 11342766217) (lf 5973385299) (lf 3375457) (lf 11342766217)) (node (lf 32439284424723) (lf 68725718556701) (lf 10201096216) (lf 32439284424723))))) (node (node (node (node (lf 1589410) (lf 133602945179827) (lf 6510338139) (lf 10201333784)) (node (lf 47832447049751) (lf 68723570745373) (lf 68727060930637) (lf 102266258800686)) (node (lf 87971601793166) (lf 50033081294923) (lf 3260709) (lf 14630518874)) (node (lf 1400875) (lf 7852499029) (lf 3539297) (lf 1400875))) (node (node (lf 112710479126669) (lf 16443187381) (lf 106994141352965631956762658) (lf 128653330300956)) (node (lf 7969822186296669536392) (lf 1548465) (lf 134156727894194) (lf 12214829110)) (node (lf 10805813401) (lf 6241755211) (lf 3424567) (lf 917605)) (node (lf 1053944578930204834) (lf 118211661586583) (lf 3424627) (lf 1053944578930204834))) (node (node (lf 113811198828687) (lf 1515577) (lf 1612345848116297766) (lf 128653464518686)) (node (lf 120409073901723) (lf 1745091) (lf 1693419988130136120) (lf 14362894422)) (node (lf 1417379) (lf 13893189774) (lf 3178821) (lf 1015920)) (node (lf 11142112670088899674126) (lf 66526963769369) (lf 3506559) (lf 11142112670088899674126))) (node (node (lf 5570256915) (lf 32439015923739) (lf 128108407095464) (lf 14631067738)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 3350935) (lf 119860592590926)) (node (lf 127005875364007) (lf 50033618214931) (lf 3277139) (lf 127005875364007)) (node (lf 11879702701) (lf 120410617757850) (lf 126453501706256) (lf 11879702701)))) (node (node (node (lf 2617434119) (lf 1089971177462849698) (lf 6376087639) (lf 133051108442136)) (node (lf 118209782210711) (lf 12685107357) (lf 7584161841) (lf 11677925422)) (node (lf 53328528793629) (lf 58829979607051) (lf 3211559) (lf 14630649946)) (node (lf 32438747488267) (lf 16443416787) (lf 3359079) (lf 32438747488267))) (node (node (lf 25840603766799) (lf 30239992635415) (lf 8929260084949279064226) (lf 10469998620)) (node (lf 17044376608779) (lf 1597507) (lf 68727597867123) (lf 117660227125306)) (node (lf 319523) (lf 14832738507) (lf 3277113) (lf 1876092)) (node (lf 11879686315) (lf 118761685827734) (lf 3424633) (lf 11879686315))) (node (node (lf 2214731791) (lf 66524279119897) (lf 127558852821190) (lf 11678277678)) (node (lf 1286173) (lf 1026937276964864194) (lf 1711436585663037500) (lf 1597541)) (node (lf 1482925) (lf 6510207049) (lf 3342661) (lf 1482925)) (node (lf 97318524510351) (lf 119311240331416) (lf 86871082516496) (lf 97318524510351))) (node (node (lf 116560313385109) (lf 11584834533905444192282) (lf 1630362445917470762) (lf 1876131)) (node (lf 18144022454287) (lf 1035945575462789314) (lf 3547567) (lf 128656685744206)) (node (lf 1384489) (lf 102158438020455122562727954) (lf 3490135) (lf 1384489)) (node (lf 11879686289) (lf 68725987057755) (lf 9664659472) (lf 11879686289)))) (node (node (node (lf 1006739467) (lf 4094107701) (lf 6375989279) (lf 10940022812)) (node (lf 1253401) (lf 851282596235411612) (lf 64329148424243) (lf 117659958689846)) (node (lf 53328528777241) (lf 120410416455883) (lf 3309867) (lf 15435874400)) (node (lf 90067113590792198824411146) (lf 16443482325) (lf 3391851) (lf 90067113590792198824411146))) (node (node (lf 43432789794827) (lf 11437260579116744491030) (lf 893029) (lf 102265185058846)) (node (lf 32437673615379) (lf 811075) (lf 68727329415221) (lf 126456320278586)) (node (lf 1368227) (lf 1695823) (lf 3391803) (lf 15436021862)) (node (lf 12685025453) (lf 66526426882133) (lf 3375485) (lf 12685025453))) (node (node (lf 792713258540826760) (lf 12416639145) (lf 127008761233574) (lf 12483584058)) (node (lf 85837127663781805736280084) (lf 56630687948871) (lf 25636356158) (lf 15705071722)) (node (lf 56628540153895) (lf 7584096333) (lf 3162443) (lf 56628540153895)) (node (lf 96768768688270) (lf 12765570287955624935450) (lf 100065222246416) (lf 96768768688270))) (node (node (lf 17044108140551) (lf 103366643826842) (lf 129758144512202) (lf 15704809578)) (node (lf 86441664369572614550798350) (lf 729161) (lf 3490077) (lf 13825441870)) (node (lf 7046897705) (lf 981902380739748034) (lf 3490139) (lf 7046897705)) (node (lf 32439284441139) (lf 68725987057749) (lf 10200834072) (lf 32439284441139)))) (node (node (node (lf 2885902347) (lf 12685058227) (lf 12986944728738600517664) (lf 117658213859356)) (node (lf 119309428007061) (lf 4228309039) (lf 1666395641519685682) (lf 126456051843126)) (node (lf 10805829789) (lf 981897982156300482) (lf 3522863) (lf 983136)) (node (lf 129205167038635) (lf 12617996333166656897046) (lf 3457393) (lf 129205167038635))) (node (node (lf 81605370723237347941498886) (lf 101167352135846) (lf 1941733) (lf 119857371365406)) (node (lf 50031738740763) (lf 1859779) (lf 112434676543674628493180980) (lf 12483231802)) (node (lf 434217) (lf 12322848423038629232654) (lf 3178813) (lf 15704457322)) (node (lf 1433647) (lf 66526426882121) (lf 3383707) (lf 1433647))) (node (node (lf 1543675923) (lf 833265998702641304) (lf 66527500755017) (lf 13825064995)) (node (lf 121508719730843) (lf 98531217785703672605851654) (lf 3227907) (lf 983107)) (node (lf 88859811084653856798556166) (lf 50033618231379) (lf 3440975) (lf 88859811084653856798556166)) (node (lf 62125695688749) (lf 120960977617098) (lf 117657408552976) (lf 62125695688749))) (node (node (lf 47830836371475) (lf 68723570860085) (lf 1941613) (lf 983075)) (node (lf 88521357615247) (lf 13490512009) (lf 3473695) (lf 15369683030)) (node (lf 15637749927) (lf 6241820755) (lf 3408225) (lf 15637749927)) (node (lf 63225878470707) (lf 121510733455517) (lf 13087473688) (lf 63225878470707))))) (node (node (node (node (lf 1543626759) (lf 133603213615283) (lf 6510338135) (lf 10201374744)) (node (lf 100615985504407) (lf 11658900734476825231388) (lf 68727060930605) (lf 13087653934)) (node (lf 87971601760398) (lf 58829174317131) (lf 3309861) (lf 14630559834)) (node (lf 32438747504683) (lf 7852433429) (lf 3162467) (lf 32438747504683))) (node (node (lf 112161730035853) (lf 1499191) (lf 106994141370980030466244642) (lf 10469900316)) (node (lf 7969822190145161576584) (lf 1515697) (lf 134156727763122) (lf 12482797626)) (node (lf 10805813393) (lf 7315497035) (lf 3473719) (lf 16241279077)) (node (lf 3288703019) (lf 118761685926086) (lf 3309941) (lf 3288703019))) (node (node (lf 113261375783055) (lf 66524279136309) (lf 1612345848116068390) (lf 10604118046)) (node (lf 102265185861787) (lf 1679561) (lf 1693419987324829752) (lf 14631329882)) (node (lf 1482915) (lf 13893157006) (lf 3195205) (lf 16241328242)) (node (lf 11142112670088899641358) (lf 119311441764505) (lf 3539327) (lf 11142112670088899641358))) (node (node (lf 5570453523) (lf 11584834534455804051498) (lf 1925227) (lf 786467)) (node (lf 8117414157133615890572) (lf 127008023109831) (lf 3449251) (lf 13825212494)) (node (lf 819750800968704162) (lf 63227757748243) (lf 3293523) (lf 819750800968704162)) (node (lf 11879702697) (lf 1810525) (lf 128652524994576) (lf 11879702697)))) (node (node (node (lf 4765048839) (lf 1089973376486105250) (lf 6376087631) (lf 10201530392)) (node (lf 117658348617879) (lf 103916399599773) (lf 1657386792527921200) (lf 102266795671606)) (node (lf 18144022437905) (lf 99739700883462732043010058) (lf 3309863) (lf 14630715482)) (node (lf 58827831894059) (lf 14295916693) (lf 3424615) (lf 58827831894059))) (node (node (lf 43432789811215) (lf 11437260579666835947558) (lf 8929278099347788546210) (lf 10603487262)) (node (lf 32437673631771) (lf 581699) (lf 66528306159701) (lf 119859250413626)) (node (lf 352291) (lf 15906480331) (lf 3309881) (lf 128658296356966)) (node (lf 12684992683) (lf 118211594469526) (lf 3449251) (lf 12684992683))) (node (node (lf 79724190736521) (lf 11511025036863824265240) (lf 127558852821158) (lf 12214255651)) (node (lf 33537319477275) (lf 1630279) (lf 1711436585662906428) (lf 1876163)) (node (lf 1026919682631073954) (lf 7584096335) (lf 3162439) (lf 1026919682631073954)) (node (lf 97318524477583) (lf 1794139) (lf 9663963152) (lf 97318524477583))) (node (node (lf 116560313417877) (lf 103916399648923) (lf 1630362445917274154) (lf 15435874339)) (node (lf 18144022421519) (lf 598087) (lf 3383707) (lf 13825343566)) (node (lf 3825541159) (lf 133605092925651) (lf 3359067) (lf 3825541159)) (node (lf 11879653521) (lf 53332555816989) (lf 9664692240) (lf 11879653521)))) (node (node (node (lf 1812062219) (lf 7852204085) (lf 53332555800609) (lf 102265050841116)) (node (lf 101715094462613) (lf 4228341815) (lf 63228563054643) (lf 119858981978166)) (node (lf 53328528777233) (lf 129206509478091) (lf 3408175) (lf 15704342624)) (node (lf 90068884478223274941366282) (lf 1761367) (lf 3457387) (lf 90068884478223274941366282))) (node (node (lf 25840603750407) (lf 101717107957927) (lf 958565) (lf 13087522846)) (node (lf 50029859659795) (lf 1630403) (lf 68727597867093) (lf 128655343566906)) (node (lf 1400995) (lf 5302214671) (lf 3473723) (lf 15436054630)) (node (lf 15906250925) (lf 53332287348809) (lf 3391869) (lf 15906250925))) (node (node (lf 792721505079378060) (lf 12416639129) (lf 1908841) (lf 1597475)) (node (lf 85837127663781805736280076) (lf 47834057990151) (lf 3162371) (lf 917571)) (node (lf 30239724199943) (lf 7584096329) (lf 3195211) (lf 30239724199943)) (node (lf 96768768655502) (lf 12765570287405265141786) (lf 102264245534736) (lf 96768768655502))) (node (node (lf 30238650343447) (lf 103366643761306) (lf 129758144512170) (lf 917539)) (node (lf 86441664369572614550765582) (lf 860233) (lf 3359007) (lf 119861129461846)) (node (lf 11879653543) (lf 1089988771796639938) (lf 3539291) (lf 11879653543)) (node (lf 63225610018867) (lf 68725987057741) (lf 10939990040) (lf 63225610018867)))) (node (node (node (lf 5033385995) (lf 12148170901) (lf 1859683) (lf 119857237147676)) (node (lf 6789122479188201341064) (lf 4228309023) (lf 1666395090623021106) (lf 128655075131446)) (node (lf 88521357598865) (lf 1053955576194228418) (lf 3178801) (lf 1015904)) (node (lf 129205167055019) (lf 12617996333166656798742) (lf 3482023) (lf 129205167055019))) (node (node (lf 96217938927759) (lf 101167352135830) (lf 2007269) (lf 10603986974)) (node (lf 102815008792731) (lf 11953940565911115726914) (lf 134705476960436) (lf 12483264570)) (node (lf 434221) (lf 13893189830) (lf 3309885) (lf 15704490090)) (node (lf 26941189349415) (lf 66526426882073) (lf 3408255) (lf 26941189349415))) (node (node (lf 1812127763) (lf 1531963) (lf 66527500754985) (lf 13825761358)) (node (lf 6936696433977169445004) (lf 98531217821732469624815622) (lf 3260675) (lf 1597560)) (node (lf 88859811120682653817520134) (lf 63228026200147) (lf 3457359) (lf 88859811120682653817520134)) (node (lf 62125695688745) (lf 120960977617050) (lf 119856431841296) (lf 62125695688745))) (node (node (lf 47832446984211) (lf 68723570860077) (lf 68727060930667) (lf 1335416)) (node (lf 88521357582479) (lf 15638143177) (lf 3490079) (lf 14362214486)) (node (lf 15637815465) (lf 7852433491) (lf 3440993) (lf 15637815465)) (node (lf 63225610002451) (lf 121510733389981) (lf 113259898847256) (lf 63225610002451))))) (node (node (node (node (lf 2617368583) (lf 133603213631667) (lf 6510338127) (lf 126454038577176)) (node (lf 118208171548823) (lf 12685107381) (lf 130307430383788) (lf 11677728814)) (node (lf 87421510402190) (lf 58829979639883) (lf 3326245) (lf 126458467762266)) (node (lf 58827026571307) (lf 14564368595) (lf 3309923) (lf 58827026571307))) (node (node (lf 1171471) (lf 34638441930803) (lf 133606435250403) (lf 133051376877596)) (node (lf 1269787) (lf 1515681) (lf 133605831098546) (lf 13087752250)) (node (lf 10805780625) (lf 761933) (lf 3522871) (lf 983141)) (node (lf 4094009387) (lf 972895731106496662) (lf 3252619) (lf 4094009387))) (node (node (lf 113261375897743) (lf 66524279136297) (lf 1612345298024710182) (lf 10604183582)) (node (lf 119857371906203) (lf 1745097) (lf 68727329366109) (lf 786499)) (node (lf 1417385) (lf 113813011087502) (lf 3260741) (lf 16241361010)) (node (lf 11142112669538808283150) (lf 119311441666201) (lf 83572547584016) (lf 11142112669538808283150))) (node (node (lf 99516339658901) (lf 11584834534455804051482) (lf 59930565173291) (lf 1335392)) (node (lf 1302559) (lf 963883583378350274) (lf 3482023) (lf 13825253454)) (node (lf 1035923583082487970) (lf 102157552558725185994768402) (lf 3342675) (lf 1035923583082487970)) (node (lf 97318524493969) (lf 53332555817045) (lf 9664593936) (lf 97318524493969)))) (node (node (node (lf 109962438246537) (lf 1482805) (lf 6376087583) (lf 10201563160)) (node (lf 117659959230615) (lf 12685058205) (lf 1990771) (lf 13087719478)) (node (lf 53328528793625) (lf 99740291179273090748661770) (lf 3326247) (lf 14630748250)) (node (lf 58827026554891) (lf 14832836821) (lf 3457383) (lf 58827026554891))) (node (node (lf 43433863553039) (lf 11437260579666835947542) (lf 827491) (lf 10940039198)) (node (lf 50029859676187) (lf 614467) (lf 66528306159669) (lf 12483035194)) (node (lf 417827) (lf 15906611405) (lf 3326265) (lf 15435956326)) (node (lf 11611234445) (lf 1777753) (lf 3187075) (lf 11611234445))) (node (node (lf 97316510998665) (lf 11511308765289616048152) (lf 1044962122311188646) (lf 12215148598)) (node (lf 51129505521691) (lf 47834058006599) (lf 1711436585126035516) (lf 15435874371)) (node (lf 1368103) (lf 6510206993) (lf 3211591) (lf 1368103)) (node (lf 792729753094504590) (lf 12765570287955625001034) (lf 10939924496) (lf 792729753094504590))) (node (node (lf 1237015) (lf 103916399583387) (lf 1630361895557480490) (lf 15436374118)) (node (lf 17044242358287) (lf 5973286983) (lf 3211535) (lf 133054732320846)) (node (lf 7046766631) (lf 133605361361107) (lf 3391835) (lf 7046766631)) (node (lf 797232803100295312) (lf 68725718605901) (lf 85772107743256) (lf 797232803100295312)))) (node (node (node (lf 2885804043) (lf 7852236853) (lf 6510321697) (lf 13087506460)) (node (lf 119309428007063) (lf 4228341807) (lf 1666395641519816786) (lf 12214599734)) (node (lf 53328528744465) (lf 129207314784459) (lf 3440943) (lf 917600)) (node (lf 102816082665643) (lf 48934106587159) (lf 3285391) (lf 102816082665643))) (node (node (lf 43432789794823) (lf 101717107957911) (lf 1876195) (lf 113260301500446)) (node (lf 32437673615371) (lf 1663171) (lf 68727597867061) (lf 12483166266)) (node (lf 1466531) (lf 5302181903) (lf 3506491) (lf 15704391786)) (node (lf 12684992653) (lf 66526963769431) (lf 3416479) (lf 12684992653))) (node (node (lf 792721505079378056) (lf 12416622745) (lf 66528037642343) (lf 1335363)) (node (lf 86322065875085) (lf 56630687883271) (lf 3187075) (lf 1597552)) (node (lf 56628540203047) (lf 7584096273) (lf 3244363) (lf 56628540203047)) (node (lf 96218677297294) (lf 121510733439179) (lf 13087408144) (lf 96218677297294))) (node (node (lf 47830836387863) (lf 102816283967642) (lf 129758144315562) (lf 1335408)) (node (lf 86441664369572064459407374) (lf 14564270279) (lf 3408159) (lf 14362083414)) (node (lf 12416524455) (lf 1089990970954113218) (lf 3318163) (lf 12416524455)) (node (lf 63225878454323) (lf 68725987057693) (lf 102264782405656) (lf 63225878454323)))) (node (node (node (lf 5033517067) (lf 16443154611) (lf 63229100089443) (lf 10469769244)) (node (lf 7969714099905612644488) (lf 4228243487) (lf 133605898215603) (lf 12214730806)) (node (lf 10805829785) (lf 1053962173263995074) (lf 3162419) (lf 15435874405)) (node (lf 837765199746654370) (lf 12617996332616565440534) (lf 3359091) (lf 837765199746654370))) (node (node (lf 113810124972175) (lf 101167352037526) (lf 1892455) (lf 10604027934)) (node (lf 120407194837147) (lf 1646787) (lf 1693419988130267224) (lf 13825065027)) (node (lf 10773348927599370633250) (lf 113813011087502) (lf 3350935) (lf 16241279088)) (node (lf 25841409253391) (lf 66526963769429) (lf 3441023) (lf 25841409253391))) (node (node (lf 3422740499) (lf 33539064487963) (lf 66528037642313) (lf 14362632278)) (node (lf 8117288054694580748428) (lf 118211393167559) (lf 3293443) (lf 1597564)) (node (lf 100617059377319) (lf 63227623530515) (lf 3490127) (lf 100617059377319)) (node (lf 62125695688721) (lf 120960977551514) (lf 9664462864) (lf 62125695688721))) (node (node (lf 30238650327047) (lf 68723570860061) (lf 62129722712109) (lf 1015843)) (node (lf 87421577519247) (lf 15638012041) (lf 3522847) (lf 14362280022)) (node (lf 15637881001) (lf 6241853525) (lf 3490145) (lf 15637881001)) (node (lf 92484965266054652776169490) (lf 121510666338508) (lf 117657945423896) (lf 92484965266054652776169490))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a1a3a5c3710749 0x1bc23a6c5df03be 0x1d0438d874f869a 0xab415984408ea3) (w 0x4ac09884428ea7 0x162e2dd858a8eab 0x145a27ac5bb09e9 0x115c38d47578b5a)) (q (w 0xf0c30347598e26 0x1c5c1e186088eb7 0x1d6c389475d8e82 0x16b42d5475b8e66) (w 0x1d7e05d86ae8b57 0xb2a3b0c4270895 0x16b42be43c7878e 0x1d9622b84be8ec7))) (q (q (w 0x1d9e38380bb0d65 0x3d427ac4f50af1 0x1dae2e184d28ed3 0x3d43b6c4fd09d2) (w 0x13b42dc84d28edf 0x16a23b9c5a90ee3 0x16ec2dc47758b76 0x14c22dcc4d30af2)) (q (w 0xd5c2f145318b76 0xd5c2e547778e5e 0x14123bdc6450ef3 0xaf409f85490aee) (w 0x1dfe3b984c28efb 0x111c3c0c4e70b1d 0x1dce3b987648f07 0xf6a3bac7750a41)))) (q (q (q (w 0xb3419e47858632 0x1e26172833c8f0f 0xd0a3c5c17b08c5 0x13ac27f478d862a) (w 0x1e3e0ab81c089ff 0x13ea3c8c3570bd5 0xd1227dc5190b3a 0x1e560208793859a)) (q (w 0x1e4a3cbc03f0689 0x1bc11e4793804e 0x1e6e05d80f28f33 0xa3cec18d0385) (w 0x16bc28f479f826e 0x1e8604581068a3f 0xdb41d483910941 0x88e11184bc8f47))) (q (q (w 0x1e9625b827b0995 0x1e9e0ee84610919 0x15ea3d4c2a70209 0x4123d5c5b50b6e) (w 0x197c00147ad810e 0x193c00147af8d86 0x16042bf464f8d1e 0x15762ce855c8aff)) (q (w 0x148a2afc5810abd 0x16ec2b6468f89ca 0xa3d8c5790adb 0xa329c6a70ca6) (w 0x304331c6c50cc6 0x15b42d947b38ca6 0x1a0436f80028f6b 0x199c36480028f6f))))) (q (q (q (q (w 0x16fe2df84d28f73 0x14621e3c3c5078d 0x10143d747bb89ce 0x1ef604384058f72) (w 0x1a1a3dfc11f0202 0xa3e0c6e50086 0xae41ed466b8cd6 0x16b42b447c3856e)) (q (w 0x13e634784f88f8b 0x134c28c859d0b81 0x146a3e3c1c50a33 0xedc350451b89d6) (w 0x16d2349c6970d26 0x13a427e47c98b6e 0x1bec32f814c89d3 0x197e2a182bc89fb))) (q (q (w 0x1a0639586810299 0x138e09f84e30a0d 0x141e3dc84030cc5 0x1bee09981370481) (w 0xeb2395c0c30cc5 0x15ba3e5c2b50572 0xb941a247cd8b6e 0x1f4616f83448f9f)) (q (w 0xbaa3abc7570a45 0x36403642eb856a 0x1f4e1b0870681b3 0x1f5615a82bb08a5) (w 0xa3ebc4570889 0xa325c64b0d0a 0xa342c7cb0df6 0x190a32ec6c10cba)))) (q (q (q (w 0x87403646fb883e 0x199c204862e80db 0x10dc21e84a08ccf 0x71427d80f48fb3) (w 0x4cc0b347db853e 0x170e2c085c282cf 0x1f76143820104e1 0x1c0a2cdc4e70b35)) (q (w 0x1f7e30f871d07e2 0x1f8613f818d04d1 0x1f8e180835907c5 0x167a2d1c5ad0b45) (w 0xd5c2ee459f8b76 0xcf23f2c70b0b77 0x1c1a3f3c2b5056e 0x16623f4c69502ae))) (q (q (w 0x16a426247eb8b3e 0x1fbe1ab86fc8fdb 0x13523abc757038d 0x428087f18b5e) (w 0x61c0c787f3827e 0x63e1e184c2830f 0x71a2d0c5b70b41 0x9e426547f5831a)) (q (w 0x135c26a80008fef 0x13b42c8846a89ab 0x1646255849a89af 0x1a2a3fcc1ab0345) (w 0xe9a345c6bb031a 0x55c0e343a7859a 0x13ae27585388ff7 0x111a0c7c249031d)))))) (q (q (q (q (q (w 0x10dc215453982ae 0x14c42d9442b8272 0x13223ffc2670ffb 0x1ffc266480187ee) (w 0x92408f86028fff 0xc641a348038e36 0x201e18c8342900b 0xd5c2ec48098dca)) (q (w 0x20361ab86ec9017 0x203e0a7818303ad 0x1822408c19d03a5 0x1fbc2ed481386ae) (w 0x1b9440586ec8fdf 0x1fea40ac1211017 0x102431a47fb89a2 0x199e33380030f72))) (q (q (w 0x74a2cac59d0b29 0x74a0d9c1ad0366 0x7ec133459d82ea 0x164e2db8592902f) (w 0x101e3dc84070cb9 0xf8a40cc4eb04c9 0x158240dc2b70572 0x154a2b0c5430b5e)) (q (w 0x12ac37945538b5e 0x207e36e8002903b 0xf8a410c0430c95 0x11f426748238632) (w 0x209e1b883e2904b 0xb2a2c6c5ad0b19 0x10c1a145ad871e 0x20ae17b83a89053)))) (q (q (q (w 0x70422184670919 0x139c2cc85170b1e 0x148c29284ed09ca 0x92422b82310a42) (w 0x119e0ef815709a2 0xa272c043068d 0x150a273c5fb0bea 0x13b615e80010fe2)) (q (w 0x145e0f981f90fe5 0x10a20a0c1410005 0xdc41d44429886e 0xf741c984a08a43) (w 0xc6419e452386de 0x150e41583ac8a4b 0xf7227ac4f50835 0x3c2195c3e30656))) (q (q (w 0x129a2c7c41100ee 0x112421545f5840e 0x13de2db84f68bf7 0x106a3f8c4ab0efd) (w 0x1f342de45b98b72 0x20b626983cf1057 0x13b2417c40307d6 0xf6a418c3030612)) (q (w 0x11f42344833863a 0x20d617d801088d3 0x20de05d829901e1 0xf4c41b84f70add) (w 0xd6c27644f78176 0x2b4078456f86c6 0x4402c48398532 0x20ee17283ac8023))))) (q (q (q (q (w 0x75a41ec3eb07a5 0x1ec420d459d8b3a 0x14fc2ac47b187a2 0x20fe000830f09c2) (w 0x40a08ec11d0209 0x46601f8119017a 0x106a420c0bf0205 0xd022b4c5690ec6)) (q (w 0x170c2b54341804e 0x1d8e1ce85c389a6 0x134a421c76d106d 0xfdc2dc48458b7a) (w 0x21261f585b8908f 0x16d62da85b70b79 0x212e26485bd89a6 0x132a2a5c54b0579))) (q (q (w 0x1704269484d8b66 0x15ae2c0856a8b83 0x1d8e041829d0ec5 0x134c13584eb0b89) (w 0x149e2a0852684d7 0x1506269822f0b8a 0x16d626985b50995 0x8ca427c27f04cd)) (q (w 0xba41d248518a4e 0x129c10f84bc90a7 0x59c11d48558942 0x2166213885490af) (w 0x110242dc08301e1 0x94c11d485d88ae 0x112c3c5845290bf 0x14cc2db88448f17)))) (q (q (q (w 0xf4a2dbc2690a67 0x2241e548618176 0xaf2431c3a5075a 0xc5c1ed45498a92) (w 0x15862b082bc90cb 0x8ba2b9c5810ae5 0x14cc13348678106 0x134c41583d08a67)) (q (w 0x21a614582729057 0x110a435c2e50749 0xb4079486d829e 0x10ae15d842a90df) (w 0x10a22fdc2b50bf5 0x4dc10644298272 0x5960998164841b 0x10b21b9c2b906e5))) (q (q (w 0xad4173442d8272 0x82e09b820a85cf 0x68a0cfc135033d 0x4d40d041a3826a) (w 0xc6e15b831a8343 0xdda1bac2b906e9 0x4cc0b443778572 0xba615a82e882d3)) (q (w 0x88a09bc1370411 0x10f425e4209887a 0xc7e15b831e8447 0x118a18ec2b70639) (w 0x10ec243443d8872 0x118e09a87f88877 0x12ea0cac12d0329 0xab416e4487886a))))))) (q (q (q (q (q (q (w 0xc46157831085bb 0xc32187c2af061d 0x10d425c430d855e 0x7fe09781fe8973) (w 0xd9a1b5c2b106d5 0xac41b443678562 0x64e096819286d3 0x56a0aec12b02b9)) (q (w 0xab416d415b8256 0xb6615682d885b7 0x1082211c1310845 0x4c421244218262) (w 0x12ee2078836884b 0x207a25ec4031079 0xa7442d467d8cfa 0x207e157883e8ff3))) (q (q (w 0x20c20c3c12d030d 0x100c4244831855e 0x15be158856e906f 0x23d8c4030f61) (w 0x138400044df89be 0x136626c800089c3 0x226dc4db0001 0x140409f400189ba)) (q (w 0x1406281813e89bb 0xaf209fc505027d 0x151c15e45038a8a 0x134e2e284d2857b) (w 0x1612279c58109e5 0x16bc2a645058b5e 0x14262d785088a8b 0x13622a3c5b10aa9)))) (q (q (q (w 0x16c428144d98b62 0x136e2d384da8a07 0x1402000c5970001 0x165c15e45018b2e) (w 0x15362bb8564857b 0x152226fc57709bd 0x14fc28745498aee 0x14be29f852e8a1f)) (q (w 0xa270c53f09c1 0x51400141338266 0x4e609c8002828b 0xa094c1290005) (w 0x50c0014135826a 0x14fe32b80028287 0xa2aac6690005 0x19bc00145658c5e))) (q (q (w 0x160633c80028aef 0xa2c2c6770005 0x19cc00145978c26 0xe2e780028b4f) (w 0x108a0a6c6590299 0xacc21044238566 0x109615984248843 0x1082211c42f0845)) (q (w 0x10bc2124421885e 0x16be366866a884b 0x10b2214c2bb0851 0xaec09c442d886e) (w 0x4a632a81288273 0x155229fc2ab0a7d 0x1b340a645558d96 0x159631a8564829b))))) (q (q (q (q (w 0x16022bbc6d10aed 0x1b5c2c245818db2 0x165e30b85968b0b 0xa2d3c6d30b4d) (w 0x10443fc40038bae 0x171614b87e08b63 0x1d8a27bc40f09ed 0x3bc19d45cf8822)) (q (w 0x1f142ae83d5073e 0x21142df85c10f9a 0x175e058884e8abb 0x9dc13981ad0341) (w 0x128c1c584a6835b 0x184e18f833c8717 0x3d4040807b09c1 0x18be18083428c2f))) (q (q (w 0xb5616a82cf09d9 0x195e053835907b9 0x13a407846598736 0x1ed41e846698ed6) (w 0x19be0d8843a8cd7 0x19de239867388f2 0xe7233cc1f10f31 0x11f42da46cd8f26)) (q (w 0x1214241877c8b6b 0x19de18c8676890b 0xf423b1c3590751 0x9ca1f8c0af07e2) (w 0xb723c9c0a703e2 0x15841b442dd8a9e 0x1586183882c86d3 0x13223ccc0870751)))) (q (q (q (w 0x109c23947b588fa 0x131410a84868fc3 0x1eac20d4487897e 0x12ac3da44c5899a) (w 0x1ed603680a28f57 0xbe622982f90899 0x9dc13a821b0415 0x20b616983988ff3)) (q (w 0x11e4239819b0875 0x1d8e03787628337 0x8ea41ec31d07bd 0xfec165483f840e) (w 0xcbc33743fd87fa 0x1132197c47308f2 0x864106466f82ca 0xf6a424c241047e))) (q (q (w 0x82c138484f86ea 0x21c622a844a90b7 0x170e2e183611059 0x1e1a416c0ef07a1) (w 0xb2442747878602 0x112a33bc677065e 0xfc081484f85ca 0x21d61c3878490e7)) (q (w 0xc3a0d8c1b1033d 0x19da2a9c65f0aa6 0x7d424c46778632 0xe3c43a44b38966) (w 0x21d6170833c871f 0x1e2a43bc4ab0999 0x140c2a7487985fa 0x11740a984428a07)))))) (q (q (q (q (q (w 0x117604180f482a7 0x21ee2a485a50971 0x21ea43ec0270689 0x133c26482170702) (w 0x21ee10d81368703 0x169243fc301068d 0xd5c34448818a92 0x21e643c844a8d13)) (q (w 0xe62441c3610735 0x1e7c139488586c2 0xfdc08a84c4910f 0xd7c11381fe898b) (w 0x147c21084970932 0x121427184dd0b12 0x89e01f810483ff 0xd7e17e817d0879))) (q (q (w 0x147e25b84b50909 0x9fc230845f03fd 0x12fc3b282830502 0x13343d584c90986) (w 0x1f242bc859f0956 0x7fe2be85ab0af6 0x16e2140c0b107a1 0xd3434b428387ca)) (q (w 0xd3434f44c38d3e 0x7a40ea44c98d22 0x15f613f84ce8af7 0x12122cfc3d9068d) (w 0x16e2242c45f08c2 0x2dc27048898786 0x86c13b488b8166 0x30413a488d84ea)))) (q (q (q (w 0xe441c384a0911f 0x75a448c427070f 0x207a449c59d02d2 0x118c0eb481f8032) (w 0x814138446383aa 0x11d4196831a840b 0x2204243431b88f2 0x60417f80109103)) (q (w 0x109c339401180b2 0x103c07941818fc2 0xb8416540af815e 0x19ce08a861085ff) (w 0x9fc2e287fd1049 0x22562c684428fc3 0x1c5a44bc79f0949 0x87c09b474d8e9a))) (q (q (w 0xf2a44cc4a70942 0x1204265489b8592 0xea417b82e8913b 0xd442ef489f875a) (w 0x228e1b884a69143 0xdc4250821f094d 0x12860d387f2843f 0xdc410f8137094d)) (q (w 0x4d409981d6826f 0xad415b84e4914b 0x139402188a489cb 0x22a63338407114f) (w 0x112c229817b02c9 0x11e40d884728897 0x63c3ba822e8363 0x1edc33e84ab0492))))) (q (q (q (q (w 0x7ec329418f89a2 0x1bc24787f9031e 0x4dc2c044738c9e 0x22ae20281390eeb) (w 0x1ee407f847304ee 0x1e7c09a86670a0e 0x199c28380ff1036 0x199c045840488e7)) (q (w 0x22be1728452915b 0x139a239c8ad08e5 0x11ce33384730f7a 0x7ec13f83f70ffd) (w 0x194c2cb867d0956 0x29c06180bf1156 0x134432787bf0f6e 0x1a1433387b90a0e))) (q (q (w 0x1ef6239840509ce 0xa4c0f7825b0551 0x40434280c3017e 0x1f2c0a08143028a) (w 0x11cc3de8093080a 0x22a43338407007e 0xb34223425b8a0e 0x96c082866688e7)) (q (w 0x16040fd818e8f7b 0x40c0618653026e 0x1eda0c7c1390c9e 0x1bc0c747bf84fe) (w 0x63e045808709ce 0xcfe15a82b7067d 0x10123ffc2e30595 0x141c33387bd031e)))) (q (q (q (w 0x112a0c7c25b0f72 0xc6423c425b85ca 0x111c20f87bd8b4e 0x1efc13385350f02) (w 0x55c0fd813909a2 0x14d62cf83ac89a3 0xb3417284d10aed 0x193c09b85810a6a)) (q (w 0x4e432981350d0a 0x30c05f864b0b2e 0x8f209bc7cb014e 0x5240bb84d1841a) (w 0x16ea0bbc84902ce 0x4dc28345358242 0x199c454818f01f2 0x63c201853481f3))) (q (q (w 0xb6209bc6670f72 0xa281c2ad0a06 0x192c27385a708ce 0x22a409083430632) (w 0x41c043806f031e 0x19f409b866701f2 0x199c07c87a10c9e 0x4de2d0849a820f)) (q (w 0x8b2233c51b0381 0x213c390453583f6 0x112a21bc4370872 0x167e17284398272) (w 0x41c45487a10aee 0xd1207cc0f90cce 0x10bc3f941078742 0xb9422842b38566)))))))) (q (q (q (q (q (q (q (w 0x3e607c85848743 0x101a2ddc1570841 0x1f8c24e40f981f2 0x14542c985a108de) (w 0xf7a28ac41f0ff6 0x63428a4721865e 0x1e8625584c08a2b 0x16123dfc2e30755)) (q (w 0x14523f1c00306ae 0x194c45587bd03f6 0x193c12d82770aee 0x1e7c09c81351042) (w 0x3ec01388a90d0a 0x101c0c780fd0f96 0x1014283866701f2 0x3ee3cf823a81f3))) (q (q (w 0x1c4a07ec38906e9 0x9ec132418f82ae 0x132a202c29503e6 0x107c24c440788fa) (w 0x11d419684788a0f 0x1c5c1a785e6865b 0xe42e545158dda 0xac2ec402f805e)) (q (w 0x1b92017c02f0c6e 0xe43b746679142 0x63e0c786968f7b 0x18f23f9c0830735) (w 0x1a423fdc637069a 0xd3439744c38986 0x18dc05686189043 0xfdc20d48498d52)))) (q (q (q (w 0x1fee3fd86449153 0x22ae322834d0c6d 0x1b8637e834d0dc1 0x144a40cc81909a5) (w 0x9da0c9c19309be 0x4cc0e848ad8186 0x22ce0a681351163 0x161245ac26f03a5)) (q (w 0x22e632e88b7869a 0x197245dc3b70f61 0x1e7c13848bd86a2 0x215410548bf826a) (w 0x65c15c82c304e2 0x16bc09c88b3117e 0xa6c14a86530c96 0xa7432748c18c9e))) (q (q (w 0xa9415088c09187 0x230612a825704b2 0x2316251838b0411 0x9c2173c2f905cd) (w 0xd8445d42218442 0x65c0d982749177 0x86610c8220918f 0x1722110c34f1019)) (q (w 0x18aa406c62506ae 0x1aba464c3eb07da 0x232e35b85d506ae 0x1752110c2210005) (w 0x882466c6b706ae 0xd442c248cf89ca 0x234e1a686b691a3 0x1c2a46ac08b0d09))))) (q (q (q (q (w 0x180246bc6e3069a 0x193a46cc70d0786 0x16242114295852a 0xe9246ec4e311b7) (w 0xae415a82c30796 0x74c46fc135057e 0x2386460800303d2 0x2384471c03d0005)) (q (w 0xf8c195831c91c3 0x237e46088de863b 0x237e46f82a503a5 0x124472c2210f71) (w 0x12646f804311c2 0x237e325829b0c9d 0x232430e83f70e1d 0x23861a786e29193))) (q (q (w 0x1d0240ec81d0ddd 0x12ac39c48e78f22 0x17b425585e88e73 0x15a62b4888291d3) (w 0x15ba475c41f0d35 0x1592181c3090606 0x233c3dc48c39186 0xaa2467c1e9114a)) (q (w 0x237c08188cf116a 0x238a460c8c1116b 0x233e021865d11a2 0x139c46088d191be) (w 0xa742b248c19186 0xc6e0ce831a91db 0x1c5a468c8d10205 0x12445a48a19142)))) (q (q (q (w 0x24c46f80ff011e 0x22d2024c8d11182 0x237c02488cf0f52 0x1ea646487de8093) (w 0x230a3efc47d0c85 0x115c24640498092 0x23062d1849c916b 0x10f2464c30707a5)) (q (w 0x5fe0bf88cf85fa 0x1d82468c18d08d5 0x88a17ec2fd05ee 0x92111c4a30716) (w 0xbec02b8053024a 0x1e0c2e04025858a 0xef43014053883e 0xee438d42fb876e))) (q (q (w 0x17fa17dc2fb0c1a 0x17c21dec6f70786 0xef437f45ff8786 0x1a143d742fb85f6) (w 0x1bfe106823a877b 0x13943c1c34d0d81 0x4cc46fc5850f72 0x204e40985c691df)) (q (w 0x23c609984e50cb9 0x23ce1f283dd0f51 0x4ca216c2bb0859 0x10432548f58572) (w 0x23e604587ae91ef 0x218247dc03f0ac9 0x10443f94861881e 0x220e20588828fe7)))))) (q (q (q (q (q (w 0x21ba1f8c40f07e1 0x103c3cd486f8826 0x1176208845c8f37 0x20ca159c1310565) (w 0x1f6442a48338f86 0xda6158836890ab 0x170a157c2af0aa5 0x4b40c94553881a)) (q (w 0x121621884848327 0x185a28fc4330a3d 0x104c2ae44118822 0x170e0a6879e8abb) (w 0x221230bc2990f35 0xa7422e440b8816 0x1586206856088bb 0x1e6e26d84f10075))) (q (q (w 0x221638e810b0c55 0x110a47ec3e507b9 0xd3c2f648ff883e 0x94445949018de6) (w 0x1624212490384a6 0x1bcc1698734920b 0x242610d823c920f 0x242e22682f90879)) (q (w 0x161427288bd11c5 0x75414c81350aca 0xa642b248bd83a2 0x1cd422b874891c7) (w 0x22f447788e2921b 0x131625584c4917b 0x1de2471c0410689 0x22f43254779824a)))) (q (q (q (w 0xa5c32548bd852e 0x243e0cf847491df 0x176427288f101f5 0x23c60f482a50b96) (w 0x23c2488c13301f5 0x23bc45e82950532 0x2292478c357069a 0xd443e086e509ca)) (q (w 0x23c447782970bbe 0x18f447788bd03d2 0x10ea14bc29911e2 0x1d123e0c475065a) (w 0x2292478c73108ae 0x78c0f28913829a 0xb9e1738452922b 0x1bda272c4e51221))) (q (q (w 0x139248bc7031106 0x23bc021891504a2 0x7a428a8295117a 0x191414b88ef117a) (w 0x22ca14ac299052e 0x1f7214bc289050e 0x8f214cc14b0342 0x81c46244e58112)) (q (w 0x88c0b084288a2b 0x22f61b084968fbb 0x1edc477c4ab0b01 0x8042e149198cfa) (w 0x1d0c255873e9237 0x12643f5848c923b 0x66a3f5c41f08ae 0x66e15d82b70582))))) (q (q (q (q (w 0x2a605580a909c1 0x9dc13a828d1235 0x7ac0f6891a8157 0x7fe0ff841a851b) (w 0xeb43e582f70b59 0x6d423a45ad8752 0xd6447e491f8f82 0x8fc0b0891a91fb)) (q (w 0x16f443b4921847a 0x8ba491c0f90b7b 0x157c19d492583f6 0x4e411149278ed6) (w 0x1ba40ab86909253 0x185c056861c9257 0x63434e492d81e6 0x22242fb492f8d1a))) (q (q (w 0xa444c0f90d5e 0x171a498c597022a 0x14d208ac1150226 0x2ec3084535852a) (w 0x43c2ef49338162 0xc04236410d821a 0x119e23384d2926b 0xdc419585ad07b9)) (q (w 0x24e619384ec926f 0x128249dc2950b81 0x12860e281c1002e 0x14ca49ec2430551) (w 0x9444944533852a 0x25060fc8232927f 0x4fa198c3310875 0x10ee21a816d042a)))) (q (q (q (w 0x1f6a4a1c0390dc9 0x8c1ff47db8072 0x159206ec0e101ba 0x11f446843ff853e) (w 0x9c411a81d0928b 0xae41618854928f 0x12435449498576 0x53c485494b852a)) (q (w 0x253e01580f2929b 0x3e43b849518176 0x25561f9854892a7 0x24d20d1c1af0345) (w 0x1040e983430306 0x17d447a883e835f 0xfd41f9854a8beb 0x145628a85f4926b))) (q (q (w 0x108a1fac3f512a9 0xd5449a45f58b0e 0x70c003815c92ab 0x2c0ad415d8382) (w 0x6be0f481ae8017 0x138e123824509c5 0x119a4abc16301f5 0x9c31749598306)) (q (w 0x135e26b85a88c5f 0x11aa4adc2790551 0x138449a495d8b2a 0x1bde3f786f692bf) (w 0x1dba3f7c0b709a9 0x2b430d496180de 0x11f44ae893a8c37 0x129c1c5837292c7))))))) (q (q (q (q (q (q (w 0x259603f84d48717 0x16c00282f309d9 0x13341948013070a 0x34c07980f10836) (w 0x13a42bf85b301aa 0x99c29b853109e6 0xa5413f80ad07ee 0xfb414040138812)) (q (w 0x34e14a881680b7 0x6c206ac76d10dd 0x54411643298632 0x3bc1194385848e) (w 0x2cc3f74409838e 0x5540a884dd09e7 0x994202840904fa 0x13ac293851b04d6))) (q (q (w 0x2592298c29509a6 0x63440c453780f2 0x12bc24c47ef852a 0x12be2c3813f0842) (w 0x205e01a803109bd 0x6d60d581b508ed 0x258a23bc18d04c9 0x19e43344819883e)) (q (w 0x21142c9846e8cf3 0xa543b8486f883e 0x18be317846c92cb 0x3d40a7806f047d) (w 0x12ac3154967838e 0xfac38646278c4e 0xd5c3a1462b8e92 0x3d427d81c692d3)))) (q (q (q (w 0xab4158839e89f7 0x13361f584cc855b 0x25ae375834d0e6d 0xfc24b6c2870299) (w 0xb43b743f186c2 0x106c1f588e092df 0x1d0c1a686f291c3 0x79c0af81d492e3)) (q (w 0x25ce0a6813483cf 0xe5e2b9839707a1 0x19a23e3c1570f8d 0xe5e2dc876b072e) (w 0x25d63a183eb0e15 0x25de2f683eb0bb9 0xe5a4bcc3350979 0x58437f43978176))) (q (q (w 0x10d421884be92f7 0x1bd4041869492fb 0x1f3419083d28deb 0x1623e6c3e9108a) (w 0x2ec34640598132 0xfec03480de92ff 0x26060bc823e81bf 0x112a345c68b0e75)) (q (w 0x24d24c1c2bb056a 0x1d5c11949858696 0x261e0fd85328eaf 0x1bb24c4c2d3088d) (w 0x1aa24c5c6eb08fa 0xd8424e48d391a6 0x1b543be498d83f6 0x19723bec6750e46))))) (q (q (q (q (w 0x2604052498f869a 0x260625e8284814b 0xf521f0c3e507c1 0x25ca185c0b90616) (w 0x42c30a49918356 0x26560ab88fe9327 0x187401c810b1259 0x265e35686e30c76)) (q (w 0x266608581110b91 0x265a1c5c5c30715 0x221432440af815e 0x1adc0c687369337) (w 0x2243da84e4933b 0x5240a581ee8f6b 0x266433985ca933f 0x1aa401c86328ce7))) (q (q (w 0x26864b987c09333 0x24b4057c0af0c29 0x186e30d86aa925b 0x25424d1c41f11a1) (w 0x13a443089770222 0xedc3c849518ae6 0xe2e09c838a934b 0x1bc23bcc7790c89)) (q (w 0xd344d3c5fd0786 0xffc49649a98eba 0x1c3405d86ba925b 0x26b61e186ba9357) (w 0xd3c2f583c30b8d 0x17224d7c41b134e 0x45608a85ef022e 0x17be30783c30e91)))) (q (q (q (w 0x2be3198999015d 0x18a24d6c9ad0bed 0xfdc37949b187ee 0xfac48046198c32) (w 0xfdc31249018836 0xd5c4ba49b38e86 0xfac2f7497592ee 0x26c43a449b5935e)) (q (w 0x24064da89009363 0x176e2ed894f0c71 0x17c231cc9a90835 0x171a2f8c111022e) (w 0x253e2f885cb021e 0x12341a6898b0de5 0x8d611a890a9353 0x12ea4dac7f10b01))) (q (q (w 0x257a27ac3eb09ea 0xd5401880350166 0x1b9c376876f0cd2 0x1dc24dbc6bf0cb6) (w 0xaa24dcc57907fe 0x26f609289bb83d6 0x16fc33487c50cb1 0x1b324dfc0770cb3)) (q (w 0x1b362df876f0f8a 0x12fa0aec18502b9 0x16fc2d5884b0912 0x27061a687428913) (w 0x1b8a4e1c35712ed 0x1ba227ac6a909ea 0x212433448219042 0x26fa4e2c3ff0f7a)))))) (q (q (q (q (q (w 0xee408785b907ca 0xe0e1c18880937f 0x1b8a440c3ff137d 0x43c4b888370f7a) (w 0x220436680770772 0x1dc1dc810f07fe 0x5244bd842a9103 0x1e8c11c88a292e3)) (q (w 0x1f64213890b10b2 0x4cc11d47a386e2 0x25243cf894910b3 0xb1c1c88852937f) (w 0xe1e1c383ca858f 0x227a163c2c70411 0xb1e16384a5046e 0x20ca1c8c3711292))) (q (q (w 0x225c10482c90726 0x1ebc1b883910f46 0x82644089bf1292 0x8261048253137d) (w 0xcba1c8c79f10ad 0xdc418c87850272 0x21ac09c88788727 0x1e7c45143cb85ca)) (q (w 0xe4c4a483cb0852 0x8243d783710fb2 0x12ec4cb42099102 0x2be2c184ff015e) (w 0x1a0432983eb09ed 0x2bc31c43938cc6 0x265a057c3ff0f52 0x13fc2b6892d105a)))) (q (q (q (w 0x2bc31c85830af2 0xe4a1e5c3ff0f52 0x198c32e85a7060e 0x1c3c46c88e08977) (w 0x13de4d7890112ee 0xfac05d83c30f61 0x198c34086530cfa 0x170c4944583821e)) (q (w 0x242a3d1c2510c73 0x252421387b18266 0xbc3b484f68fb3 0x269c27a44f787fe) (w 0xa3c25d44f58de6 0x1f6c0ec82a90522 0x53c27b812509ea 0x12ee11e823b00de))) (q (q (w 0x1f6425d849f0f61 0x8241ac83cb1292 0x4227ac093021e 0xe8c27b84510042) (w 0x2524099824100de 0x4424f82348023 0x94415382a50b06 0x24c1ac83cb09ea)) (q (w 0x43c44082090dc2 0x109c25d80ae8023 0x8d611e84a700de 0xeb2120c2911379) (w 0x13da25dc23f0892 0xe1a057c0af0482 0xeb41d484bb05c6 0x80c2e180af00de))))) (q (q (q (q (w 0x25240a14235846a 0x4411a83878f46 0x220410486e10126 0x9041104011821e) (w 0x43c04983cb0b06 0x170c03780ae846b 0x80c11a8359113e 0x1b8404981bb10ae)) (q (w 0x4408788810412 0x88406480dc815f 0xd641b683cb00d6 0x220410486e10126) (w 0xa841538251021e 0x4405782c7015e 0x4644086e11292 0x1ae24f83a308a5))) (q (q (w 0x4600889490281 0x1c3a057c9750835 0x1d7206ec6bd0176 0x82604983c30f22) (w 0x1ac22888cf10d5 0xe4417288590472 0x443d781bb1292 0x21e41d5406b9102)) (q (w 0x20ec1728437093e 0x8f411f8167087e 0x22040dd87af00d6 0x82405740118022) (w 0x94411b892880d7 0x8263d485b8815f 0x443d780af0d09 0x464a481411102)))) (q (q (q (w 0x2be0a487dd10bd 0x4411ac1390a29 0xfdc05687e08023 0x1a044da867c858f) (w 0x18a21c8c67d0786 0x19ec39387490026 0x1c2a1e5c6bb0db6 0xd5c01586b70c2e)) (q (w 0x1cfa228c41b12ee 0x186224fc7430fe2 0x1bca25dc41b069a 0x188227ac6ef0fe2) (w 0x1cf227bc6270eca 0x1bb228ac6bd031a 0x26dc37945838f7a 0x160e2c1834d0d52))) (q (q (w 0xadc0a281430725 0xb943c485250602 0x26e41e1841b0b06 0xe4e08783ff0cfa) (w 0x9c01c87cf0de1 0x13ee0dd868b09f6 0xffc4dc85830835 0x21e447a886a8b07)) (q (w 0x242c21f82e5086e 0x10dc1e18582886f 0x10b4485814f09f6 0x1bc08783ff0726) (w 0x1edc41b86628727 0x19f41e185830652 0x6ec215810f07fe 0x1a2c40c874089f7))))))))) (q (q (q (q (q (q (q (q (w 0x1d243a287330e76 0x8c18f46198d76 0xf74035812500a2 0xd0c1d1883511e6) (w 0x9c053857f068a 0x1dbc334876b07ca 0x18641e185830b72 0x6ec037839309f6)) (q (w 0x1ebc008810f0126 0x197a028c88107fe 0x1bb41f984d50696 0x1d0c36a86750e46) (w 0x257c379406b864e 0xd54373865b0d7e 0xef2035c06b069a 0x1d02028c88100a2))) (q (q (w 0x6c07940938e9e 0x134c274851b038e 0x1fc218fc0310ed6 0x8fc35e86b90486) (w 0xc7c079814f016e 0x1cc274806b0062 0x160c3b585b900e2 0x1ae08783ff0126)) (q (w 0x268a038c14912f5 0x17a42f685d508fa 0x160a039c5e50bce 0x1ae087806b00de) (w 0x9c1a282b50281 0x43c1ff806f01ea 0x1dac274817700a2 0x94c03883ff00d6)))) (q (q (q (w 0x1ae0dd801100a2 0x186418fc19f0f81 0x25c4038806b0786 0x6ec028814704a6) (w 0x13d437840518022 0xffc3de865c80d7 0x1f2c099439380de 0x127c3a043f3847e)) (q (w 0x90c035834d09eb 0xffc3d7839307e6 0x1ae08788810022 0x1ac3d78139086d) (w 0x59c11f43939102 0x179c474876489f7 0x4d22c1c5eb0eee 0x29c1a28275056a))) (q (q (w 0x1bc3b78669004e 0x246c27d868b8512 0x1a2c34246bf90ae 0x1afc12182510722) (w 0x6ec1c988b90f5e 0x44440810f07fe 0x494154439180a2 0x1f540a043938516)) (q (w 0xe4c479468582c2 0xd142c183a303da 0x16a405380270056 0x16e43b886690ede) (w 0x1ac1de825300de 0xffc1c887af0d0a 0x1440088881021e 0x441e1867c8023))))) (q (q (q (q (w 0x1460a681328023 0x1b8a035c7710fd9 0x3c401c89990176 0x1aa078c3ff01ea) (w 0x494070439188ae 0x1a1620b8488877b 0xe0a008c0110ac9 0x1dcc2d4835306aa)) (q (w 0xe0e22b87710b72 0x139a345c3570bd9 0x4c31246bf8022 0x1adc36a86750e46) (w 0x7c41ab86db8e86 0x1b860158961047a 0x1d0439d82c70c51 0xffc36689c48ddf))) (q (q (w 0x119c20e894c8e77 0xaa23a2c18d12c6 0x186c2ed474f8526 0x11f425745db87fe) (w 0x93409e87a503ee 0x117c23083f50a5a 0x16a42d985a1097e 0x1fc43b888450912)) (q (w 0x1824305860d0956 0x17cc2fc85f70c1e 0x1494228413d8c0a 0x1dac2bc84e90442) (w 0x1bfc48f85fb0ee2 0x6ec0f7899f0356 0x274037866883ef 0x394070804f014e)))) (q (q (q (w 0x19c02886fe809f 0x9042dc83e5009e 0x48c03882a903ee 0xa4409c89a0813b) (w 0x1c404e81f7851e 0x4421f89bf027a 0xba04ec22507fe 0x1eec4bb81c50632)) (q (w 0x12ac49d814f0912 0x17b42ea81b50dfe 0x267c2f385e90bd6 0x7641ff81bb03de) (w 0x14240ae8500805f 0x5cc12685290a56 0x19d424f891d097e 0x25f4269851b0d6e))) (q (q (w 0x243a0aec7710b52 0x1222198c3310272 0x1b7c0a2450191de 0xcc407283e50a02) (w 0x83c033867d02ba 0x444017824103b2 0x6ec0fb82a9013a 0x4421f813d0246)) (q (w 0x26fc038822507fe 0x53c4ac891e805f 0x76401786ff0272 0x48c03881f70552) (w 0x4421f89bf027a 0x1222017c22507fe 0x179c2f688e907ee 0x16e204ec6e10b92)))))) (q (q (q (q (q (w 0xffc339809d1362 0x57609c8328813b 0x6ec2dc87a91172 0x1a12107c3ff005e) (w 0x266c31286290c4e 0x26fc017820f0216 0x1cec3d7402f87fe 0x86c48484e500de)) (q (w 0x169c0c68652841f 0xaa40ec84670663 0xbc216890b029e 0x26fc09e812300e2) (w 0x8941ff8011087e 0x24642da86808913 0xa3c14885a70b0a 0xbc038848904f2))) (q (q (w 0x1852244c3ff137e 0x14541fb86230e8a 0x1342280c467133a 0x6dc02a802712c2) (w 0x764154820f0526 0x242c0a785b90a02 0x2740938071085a 0x26fc09e802f0912)) (q (w 0x8941ff8011087e 0x16cc3fb82a880ab 0x11f43a2877103b2 0x18a431186150c4e) (w 0x154085899b0c4a 0xbc244809d024e 0x8944df8071027a 0xbe21f801107fe)))) (q (q (q (w 0x156088802b12cd 0x83209ec0111025 0x22427280a100ce 0x1ebc1db867c836f) (w 0xebc09189bf036e 0x3c10e80a2836f 0x13941d582e3041a 0x239c1db87af0112)) (q (w 0x1c401786bf075e 0x2b433c400f937e 0x1c635d86290796 0xea4050838d00d9) (w 0x1c2036c08909ca 0x1ebc1db86290216 0x6dc007812700da 0xbc1d783ff0d7e))) (q (q (w 0x1d2437786ba801f 0x1b60448176805f 0x11420dbc08909f5 0x1dc411085790632) (w 0xaa40f781b50eda 0x50409181bb03ee 0x25442ee420f9292 0x170a149c3010632)) (q (w 0x7dc10182a9036a 0x1764149814110ae 0x179c2ea876b069a 0x6ec1ff820f0222) (w 0x3c09e81231292 0x83e1db88e6836b 0x6ec0db82938f5e 0x294044829285c7))))) (q (q (q (q (w 0x48c0da83af05c6 0x1722052c00f027a 0x1b842dc85ed07ee 0x2941ff8673036b) (w 0xedc0db87ae8527 0xb8e42b81f10796 0x8fc1b681790f69 0x1c2228c0890752)) (q (w 0xb8c22887af076e 0x2943398293075e 0x3c09e83ff0376 0x7bc0d5891e80e3) (w 0xc7a052c1f70552 0x27409180a5028e 0x3c038842b027a 0x83c2ed409d8376))) (q (q (w 0x60c02a41f78ce6 0x51c1db87c10bd6 0x7dc09180a50f5e 0x13a428d809d00da) (w 0x1c4215876b09a6 0x3c09e83ff0376 0x14ac1aa82bc80e3 0x1ac25a84b7049a)) (q (w 0x115c1a985a90eca 0x80c2e1409d8ee2 0xf2a09ec857014b 0x1d3a107c6290216) (w 0xa4e0a4814703da 0xc7a0b3c1670dfd 0x247a15ec42b0482 0x52c10d82a9033e)))) (q (q (q (w 0xaf4149885702ce 0x1afc09389bf0856 0x1c6038800f0376 0x17942f3847d1169) (w 0x267402a419f8bda 0x146c0cf805586ae 0x1dac269859909d2 0xaa40ec87770ee2)) (q (w 0x80c31c88e70522 0x80e09181bb10ae 0x86e2ea87ef0bc9 0x8fc088802b12c1) (w 0x16640ec8175033e 0x15410d42bd8ee2 0x146c15e82a904f2 0x7c43b584d309d2))) (q (q (w 0x80c3bb80af11ce 0x6ec09e40af8246 0x9044a48141027b 0x1c400783ff015e) (w 0x4c31040af8d7e 0x1cd433686cf0e3e 0xb8c0da40138d66 0x1afc00783ff0376)) (q (w 0x7da101c0af0ce6 0x6d427483af08a2 0xffc33982030ed6 0x18820dac0af0d7e) (w 0x1acc39a872d058e 0x131c3d341f78e5e 0x25f43a98383013a 0xb8c22b87650b72))))))) (q (q (q (q (q (q (w 0x123c00882250db6 0x16640dd885703e2 0x16fc2c687710b52 0x49c149802f03ee) (w 0xffc05786bf036a 0x1852017c00f00e2 0xbc08586230fde 0x4f40f582a904f2)) (q (w 0x49c149885703e2 0x3c0dd80af036a 0x13a017c6bf00e2 0x1cb43d583e5082e) (w 0x16cc39787350e62 0x1b43d740af8ee2 0xa0c027406d876e 0x1cdc48e8506809f))) (q (q (w 0x11f439c413d8e7e 0x1e74075826a836b 0x145435e84d30a36 0x22d43b281b50e7a) (w 0x2bc036804f027a 0xaa430c81d903de 0x7c40a5828f00ce 0x48c0dd885702ce)) (q (w 0x16843b885a90b32 0x154039404f908a 0x12ac20340558eee 0x1cbc39a87310e5a) (w 0x274248874680cf 0x163422b87650886 0x1dc42d4897d0b7e 0x844296824c80e7)))) (q (q (q (w 0x127c09e887707ea 0xb4403987430e7e 0x1ebc156839b073a 0x89411e84e500de) (w 0x16843b5856b0b66 0x1dc42d4897d108a 0x18640368067041a 0x53c0ba82a904f2)) (q (w 0x13c0a4816b0dfe 0x6ec09187710b66 0x3c038801107fe 0x152027c02f0d7e) (w 0x2114274851b0b26 0x1c41ff876b09a6 0x1c0202ac02f001e 0xfdc03780890cb2))) (q (q (w 0x16e427b817707ca 0x7c410782e30412 0x19e3b885a910ae 0x19c085841909ed) (w 0x21142d485a1027a 0x7c410781f70ee2 0x154093829310ae 0x6ec35f802f009e)) (q (w 0x1594007807107fe 0x3c12a84e6801f 0xd34374400f8022 0x12ec4d985b88023) (w 0x212a017c7710af2 0x2524099404f88fa 0x66c4884055907e 0x1b60a6891080cf))))) (q (q (q (q (w 0x1c60b0817d0899 0x9040e2802b0005 0x764269851b00da 0x6ec14c828b0552) (w 0x10b4038890b029e 0xa2c09182a900ce 0x954033406d84aa 0x1ce00786bf00e3)) (q (w 0x165c2d383f70f55 0x2763db85850b02 0x1b403987710b66 0x19f435f825500aa) (w 0x178a02ac3ff001e 0x3cc0158073833e 0x4d423c40af814e 0x160c1ab89b28293))) (q (q (w 0x5863b885a90b72 0x59e0b083b70ded 0xaa20b5c255137d 0x59a0bac28b0246) (w 0x2bc0554177836e 0x5d40ec81ef0356 0x9540bb81bb04aa 0x1dac27487710b32)) (q (w 0x1afc02a816b00e2 0x6ec1ff800f0cfa 0x5d415e87768157 0x19f402a807104aa) (w 0x1afc05583ff001e 0x1ed41c680a280e3 0xebc11f83a902f2 0x1c40b381610112)))) (q (q (q (w 0x1540b582550156 0x1c61ff867d0d7e 0x170c14682890551 0x954044c8570402) (w 0x19c04e40a3824e 0x1c405181ed02ea 0x5ac12a87710b66 0x6ec1ff800f0d7e)) (q (w 0x26ea038c67d00aa 0x19c0cf40a38512 0x1dc42cc806d0bc6 0xffc339817503b2) (w 0x1c40b5811104aa 0x1b6007867d0d7e 0x6ec00781090111 0x189413c85b48113))) (q (q (w 0xaa4311899b0c4e 0x2240f6806702ea 0x42c0b5806d00aa 0x1afc12a80710212) (w 0x159400783ff0cfa 0x156412870a801f 0x882033c9690bd9 0x22c1f9406d868a)) (q (w 0x12fc438857680e3 0x16ac33e84ab0ee6 0x1ebc15a83b90b7e 0x4e42c080711222) (w 0x22632982950b0a 0x139a045c4ab0ee5 0x26fc00787b70112 0xb0c1e480a08113)))))) (q (q (q (q (q (w 0x1c4106821d057e 0x47c042823d1222 0xb0420083da80e3 0x2ae15c82c3056e) (w 0x3c04489bf00e1 0x22644486ba80e3 0x1c4057c253070d 0x1edc14a87f082c3)) (q (w 0xbec2c0867d0ca6 0x954121800f11aa 0x198a038c16100e2 0x1bc2c088f90ad2) (w 0x10e021856482c3 0x139a07fc0ff0ac9 0x214273416b810e 0x5e6095843a82ef))) (q (q (w 0x9a20bec29504cd 0xa5413241b5852a 0x7be14a85d6836f 0x16a0fbc2950f39) (w 0x103c185405b8806 0x80e103893e8403 0x9aa103c29b0f8d 0x4bc28b4209852a)) (q (w 0x84620987bc841b 0x1d5a10dc2950b6d 0x103449342658536 0x35620980d484cf) (w 0x1eb2134c29f0811 0x46c420426b823e 0xa3614a89248507 0x219a149c29b0709)))) (q (q (q (w 0x10344644299853a 0xaf614a8476855b 0x1eda108c29f0421 0x165c001867d098a) (w 0x4843f1429f8b02 0x4f439742c1801e 0xd5c2c142c78e82 0xe24164883c85c7)) (q (w 0xb8a185c31d06ea 0xbec0b0431f8b56 0x1ea41bac101010a 0x9d40d581a0870b) (w 0x6ae05e828b0552 0xe1e061881b1221 0x19f43d788bb0b01 0xdd41c4c0a70e56))) (q (q (w 0xf26089859686eb 0x19aa1e5c10102ee 0x1ebc2c0809d06c2 0xf2c053872b0cfa) (w 0x6ac1c387a906ea 0xb04038800f0376 0xe143d48388813b 0x6ae038800f0582)) (q (w 0x2f4145819b110d 0x4d43cf8276870b 0x6aa1c3c0c31036 0x2741c383851262) (w 0x15da0d5c00f00e2 0x15c449085ab0eca 0xd8408983d102ee 0x16042cb83b70956))))) (q (q (q (q (w 0x19f42c287af0f6e 0xdd41e580a70e56 0xe1c0d580a30f52 0x1c4007809d070a) (w 0x9ca04ec9bf0582 0x2f41458101046e 0x165c08984e682ef 0x6ae1c387a906ea)) (q (w 0xb04038800f02ee 0x274101809d04aa 0x3e00788d500e2 0x1ee2038c47d0e29) (w 0x1214265400f801e 0x16ac3e483f9097e 0x16fc42285bd0496 0x12ac14a827f0fe2))) (q (q (w 0x80e0608868813b 0x243203bc0771071 0x223a11bc06b0fe2 0x10bc46e424b8516) (w 0x11f44a287a70f4a 0x6e60dc87c08583 0xa7e33e83b7053d 0x242a1bac1e31235)) (q (w 0xa54465438582c6 0xfac171870a8713 0x1dc42dc80670b52 0x1aac1db86ae8797) (w 0x6740cd88b087b7 0x31e06382728337 0xfce23e841f09ad 0x8de035823711e1)))) (q (q (q (w 0x199438c809d0c05 0x183a04ec8470d8e 0x13dc04e864900ee 0x1dc43b585a909d2) (w 0x27611b84f480ef 0x211c3bb81250c41 0x1abc4238614846f 0x8dc38943f58d7a)) (q (w 0x1c0211bc1090e6a 0x8ea1fcc71d076e 0x16640f8858b10da 0x110c006850287ff) (w 0xad416188628803 0x130422b85768587 0x22d2201c5851232 0x115c23e87eb07fe))) (q (q (w 0x1ad435984ab083e 0xa5435e86b90d6e 0xbc42a882d887ff 0x25bc014888b0886) (w 0x179c35b841f00a6 0x1cfc36a87370e5e 0x19a43b785bf0b1a 0x44c1e188468053)) (q (w 0x22bc0bd8436880f 0x263c3dc417b909e 0x60c0db44098b0a 0xedc3dc440d84f2) (w 0x1c5a207c4fd0cfa 0x104e3a086fd076e 0x118a1edc3db0d75 0xfdc0ff4419829e)))))))) (q (q (q (q (q (q (q (w 0x3e007864a83ff 0x217221bc10b03fd 0x237c488443b859a 0x11461538910889b) (w 0xedc0b381ff0b09 0x1b2c36e86d90b2e 0x1ebc22882ab0caa 0x10dc20341ff8212)) (q (w 0x155433e85850b2e 0x139c2c081290a7e 0x15940ff812705f6 0x1f8a0ffc2a7089a) (w 0x11420ffc1ff024a 0x5820ffc1ff0dbe 0x79c4b64161870e 0xf405182a91222))) (q (q (w 0x4540b040a383d2 0x3c051808505f6 0xaa2042c3870f52 0x8f408281cd04da) (w 0x40a051c101047e 0x2f415482750396 0x3c05180850516 0x21412a81aa810b)) (q (w 0x2140bb800f03fe 0x2442042c00f03fe 0xdd406340a38156 0x28e15481e50146) (w 0x1ebc0518279053d 0x28e00781ff010a 0xfdc1db84370b79 0x14fc2aa85850f6e)))) (q (q (q (w 0x165c33e85810252 0x28c0f482a904f2 0x21400781ff0aca 0x72413840858f5e) (w 0x78c0f2891b0476 0x21414582a90147 0x100a042c00f03fe 0x169c2bb868107e6)) (q (w 0x65c2c0867d0b0a 0xa840cd89470306 0x90c12882a504a6 0x21600780850157) (w 0x31e15f82b90585 0x8d404281159222 0x2ae11a80aa810b 0x28e05184510551))) (q (q (w 0xa8c14b815f01f5 0x2ac04286c90146 0x65c4a34085801e 0x255c15282a11206) (w 0x3c04281630faa 0xa541ff86ba810b 0x239c1ab80728147 0x16842cd82c700e7)) (q (w 0x2ae05188450b82 0x57e08785f10b8d 0x21411c81450dfd 0x7243e080aa82c3) (w 0x7a40f181d9047e 0x5de2158085001e 0x161414a83b70115 0x1b7436f86d90aee))))) (q (q (q (q (w 0x7c40bb81610d4e 0x1b20b0c7af010a 0x15ac1db839d059a 0x1f0405188e70ed6) (w 0x8ec03781cd0392 0x7643d78161047a 0x21400781e903c6 0xd5c0cf41618856)) (q (w 0x166c039802882ef 0x28c05585c1025e 0x57c0a781c90f82 0x139411d806f0aca) (w 0x31c46a879f047a 0x2142158161072a 0x3c0f481e303b2 0x7940f180a48053))) (q (q (w 0x3c014894910b2 0xb8c33b813c8053 0xedc11083cb046e 0x21142d0842b0212) (w 0xe2447385bf0b56 0xc7c2df40738f5e 0x7c408a80728147 0x1ce04280290552)) (q (w 0x194435c84370c29 0xa5435e86b10d4a 0x29403b83f4814b 0x29203bc7af05f6) (w 0xd12052c295135a 0xeac1d7802f11ee 0x16fc2c68445059a 0x3ec0a78239014a)))) (q (q (q (w 0x1b6c22b8077018e 0x49c2b2820f0026 0x7c403981250242 0xaa4084800f0376) (w 0x1912009c0850052 0x884051811b0d9a 0xe241db810902ce 0x2162017c7af11ce)) (q (w 0xaa40178073818e 0x8f403780850052 0x1cc046402f8026 0x8f40178121024e) (w 0x4e01482a90026 0x216400989490f3d 0x22a009c0131292 0x161436e83b70712))) (q (q (w 0x244436f86d90aee 0x4544df87af010a 0xd1401282ea8053 0xa8c45c80410366) (w 0x454014800f0026 0x1f544ab40138f72 0x4e009800f02c6 0x1e82012c2950ca5)) (q (w 0x1d742d4860b08ae 0x1dc41e1875b0bde 0x4d43e04029813a 0x2140128028805f) (w 0xa600982550486 0x19f401480af0025 0x664057842c8053 0xa940b181d11206)))))) (q (q (q (q (q (w 0x94c0078029070a 0x472007c7b90026 0xb343094013807a 0x4bc098849c8053) (w 0x1de48f81d280e7 0xe92042c7c30291 0x22ba045c2b9056a 0x1642046c1330272)) (q (w 0xdbc41940a386b2 0x50c01740a58592 0x2be0a0890a8157 0x2aa063c1390266) (w 0x22c3ff40ab8272 0xae444c40fb8e96 0xab438741158576 0x1c2208ec73d0de6))) (q (q (w 0x2ec1e8405580aa 0xb42f6412581f2 0x180c086863c827b 0xd34357410d929e) (w 0x55c28c81c68293 0x5643eb415f81f2 0x58e3ef864482c3 0x174a038c0710e2d)) (q (w 0xe9a0b3c5e302ae 0xefc1b441ab86b2 0x1aa40a486b68367 0x1bac4c5846a8293) (w 0x9640ba41c98de6 0x1cbc0ab869e8397 0x79e07c882a839b 0x48411081211141)))) (q (q (q (w 0x3a0ffc1211016 0x2074378400f81f2 0x5f43fe8876841f 0x3d607c80f48443) (w 0x106a11ac0f90731 0x3e4079423781f2 0x3de07c80f681e7 0xf4211cc0f907a5)) (q (w 0x3e41e7423b81f2 0x8fe07c839c847b 0xe6a128c0f9073d 0x3e41ea425381f2) (w 0xa5e07c833a84ab 0x16e214fc0f90edd 0x3e43f842a381f2 0xaae07c8540854f))) (q (q (w 0x134a161c0f90efd 0x3e42df42e381f2 0xc7e07c884485d7 0x170219dc0f90ed5) (w 0x3e4104437581f2 0xe1607c86688413 0xa021c3c0f912c9 0x3e4029428181f2)) (q (w 0xe2607c877280a7 0x14ca1ccc0f91095 0x3e44b1439b81f2 0xe7e07c87ee873b) (w 0x21ba1d2c0f90a61 0x3e423343a781f2 0xe5e07c83968797 0x1f32103c0f9040d))))) (q (q (q (q (w 0x3e410d43cf81f2 0xf4607c89868437 0x2721c1c0f90705 0x3e41c8409d81f2) (w 0x13e07c804e8723 0x1aa1e9c0f91151 0x3e4078406b81f2 0xf5607c884681e3)) (q (w 0x8fa07cc0f91085 0x31440d43f38ad6 0xdec03184ec818b 0xdee274833a80c7) (w 0x29c07b43f581ee 0x100e3e4831e87ff 0x402203c18d0411 0xbdc2924101823e))) (q (q (w 0x106e1b081e685ef 0xa3221bc36104a9 0x86442d444589f2 0x22e04586c28433) (w 0x94211dc3610475 0x15ac128444d86c2 0x4de09b831e88a3 0x118e096813108dd)) (q (w 0x942233c03901ed 0x11de12a80f70672 0x9d2242c3eb046d 0x78c45842758516) (w 0x16541ba4197832e 0x11f44a9884c8913 0x5a60b481d08923 0xd0c1a2831305fd)))) (q (q (q (w 0x127e1f6823885ff 0x3cc07a807f0151 0xde400c84ec8153 0xf3c140886100c2) (w 0x13a407980050ae6 0xbcc05683850676 0xc8418642818546 0xec41da854a85e7)) (q (w 0x127e058849e861b 0xb4c1f9c3f30675 0x12ee2558398896f 0x11ba262c56b0675) (w 0x1bd431d44898912 0x1ada205c40b047e 0xb8a263c70b0176 0x12ac24c44d190a2))) (q (q (w 0x135e0fd820889a7 0x13962e382490bd5 0x8fc128837906d5 0x13b644a82ea86d7) (w 0x1f1415188fd04a5 0xb4c22644f585d6 0x100e2018824889b 0x1b0227bc37b0c2d)) (q (w 0xfac1cb44f98fce 0x39c47683f4872f 0x13ee453856487eb 0x13ec11288151295) (w 0x1a242e844fb8aca 0x1a0c02486870242 0x13ec14d8225052a 0x896007864f0aca))))))) (q (q (q (q (q (q (w 0x39c27dc00f1185 0x4841134225844a 0x13f61db8236844f 0x49c0f682590551) (w 0x141e14d878e8a03 0x3e2078c0e701e1 0xac403140f9852a 0x2a614e80a880c7)) (q (w 0xa0214ec3950815 0xa6c0af4281852a 0xd341ab803a82bf 0xac601c864a852b) (w 0x2272205c1430341 0x2c430f450984fa 0x14561b085908163 0x1f0a09ec13d0c91))) (q (q (w 0x316062881b01b6 0x36e30080750d29 0x1c6c12480750555 0x38228bc63d0c06) (w 0x1aa2091c2790246 0x146631b86e30176 0x5a228bc5170d2d 0xd3428c41698332)) (q (w 0xfb41404199898e 0xfb64a1863c8503 0x1bb2294c3eb0de5 0x1b8a295c6450072) (w 0xb4c11a45298a52 0xf7c07e83e2846b 0x1a6c45a86a081fb 0x261411b45318d3e)))) (q (q (q (w 0x14ce0c6821a846f 0x4da2a0c97f0d29 0x15461b0841b0f26 0x2392200c4010881) (w 0x1f44a045698666 0x15c61ac823c80fb 0x5ce0b9816d0885 0xf161b683c50751)) (q (w 0x141a2c1c8eb0d39 0xbdc165458b831a 0x157c14b42f7871e 0x166e1bd80f2871f) (w 0xb2a102c2870409 0x1be217ec89105fa 0x10bc3828725117a 0x14542f645a1886a))) (q (q (w 0x6c228ac5dd0bd6 0xedc0354315862a 0x6e423a45ab88ae 0x141c40b85f48373) (w 0x108a2dac18d03ee 0x4fc282881702be 0x16d40ed81dd09ba 0x402282c18d128a)) (q (w 0x45c0014101810e 0x7a4472416b82d6 0x1dc102842a8b6b 0x1de0ce8811122a) (w 0x12409085690449 0x9627d800f004a 0x126096813108d5 0x66a27dc9550545))))) (q (q (q (q (w 0x9520cdc19d123e 0x15cc05a838500c2 0xedc11f419d8676 0x1ec23b456985a6) (w 0x159c1b5447786c6 0x33c06688768b6f 0x33e2558490819b 0x197a1cdc27f0735)) (q (w 0xe921f4c3e707d2 0x7e428245b9831a 0x146c2ca81fb03e6 0x141617183750b72) (w 0x7ec26b8657026d 0x17ac01686f08b7b 0x17ac088871a8b7f 0xd5c0b345c18c8e))) (q (q (w 0xb3443f4167839a 0x129e25385808b93 0x17aa2e4c5c9088d 0xcd411c45d183d2) (w 0x166e01c859a8ba7 0x4b4097812b04c9 0xfbc241839884cb 0x11de05a84768907)) (q (w 0x135c0fd81bf09a1 0x17fc323429b8536 0xdc61b8858089a3 0x1602251c4a30b01) (w 0x109c2c044a5894a 0x10b6247842c884f 0x1602105c48f0415 0xdbc2c0436d86da)))) (q (q (q (w 0xdde247837686df 0x10aa2ebc8270b01 0x148c2c0442b891e 0x176642a85808a47) (w 0x19da2edc7610b01 0x87c2c045e5891e 0x6060c08580843f 0x16022f4c48f0ff1)) (q (w 0x88c2c045ef918a 0x17c6247891c8447 0x16022f9c48f1231 0x22642c045f59292) (w 0x148629085808bf3 0x2722fdc9370b01 0x123c163409d891e 0x2960528580858f))) (q (q (w 0x160207dc0fb0b01 0x123c1074115822a 0xc2e247830a841f 0x8621c5c38b0b01) (w 0x123c42d4219891e 0x3f624780fc8bff 0x1602102c2050b01 0x123c2d042fd85fa)) (q (w 0xf161e28580891f 0x4140138331038d 0xe6e1cd871c8663 0x16061ba841f12b9) (w 0x168638183b70e19 0xaaa300c45711fd 0x7ec203460383f6 0x182e01b80f68c0b)))))) (q (q (q (q (q (w 0x226a089c11307a9 0x131444142c5858a 0x12960f884a4898b 0x66a307c3590bb1) (w 0xac1034613884e 0x2c605887028057 0x2e117800b0459 0x8be3dc810b0b2d)) (q (w 0x18563dc81110005 0x1c0a14dc29b07e9 0x71230bc61d0216 0x14dc26e815103ba) (w 0x6a40e141c581da 0x18661308213050a 0x186e21081790931 0x18640db839f030a))) (q (q (w 0x55426f85870a7a 0x2dc07580b302ae 0x7ec14d82ab0466 0xb8c27585270a36) (w 0x126229ec2eb0b46 0x84c10b85350b76 0x62c26f81c50b0e 0x101c1e884d7030a)) (q (w 0x14f403f807901d2 0xbac28d85270b46 0x129229ec1fb05c6 0xb4422044a58952) (w 0x87410542d185ea 0x1c6a070c27301c2 0x114419d421d8c56 0x3c10c82a885eb)))) (q (q (q (w 0x114623e85808433 0x3fa015c1df0055 0x3fe013806f07fe 0xccc112887d053d) (w 0xbd21ffc06f03bf 0x1eba2ddc333044a 0xd642dd461984a2 0xe8c166806f0f5e)) (q (w 0x24600780908b77 0x1eda1fcc3f90e91 0x4442ee461d905e 0x188e0ef85648c43) (w 0x188c313c6150ac9 0x188e04883a300de 0x17da314c2b90155 0xd122fbc633021e))) (q (q (w 0x232315c0910746 0x7ec46046398572 0x15dc329841f05d6 0xe8c1ff46558b4e) (w 0x194a1ffc0910aca 0xfd40c680a704ea 0x169c2bb822f02be 0x192c31580270816)) (q (w 0x159431482b900de 0xffc32780910c72 0xe8c31188e3001e 0xb3417a40918122) (w 0x23e007808e87ff 0xb26164831306e5 0x229c32781ad0ca9 0xdc41ec86390f3e))))) (q (q (q (q (w 0xd6415c8333044a 0x198a0d6c091001e 0x894189c7b90c3a 0x6b418083590666) (w 0xc64189408f811e 0xd641998225011e 0x5141c5408f8602 0xc641bb81430282)) (q (w 0x24404780870572 0x89401482f4835b 0x1ebc03783590666 0x24404780870592) (w 0x103c27a4029835a 0x1ee40a18141028a 0x21c3d7802907b2 0x1bc1998225011e))) (q (q (w 0x1642014c0910572 0xe8c30c408f83f6 0x6b61ac806f059a 0xa601485bb0679) (w 0x29c05e87a903cd 0xb2645682770cc6 0x5c417a82d70419 0x81c3d781a50316)) (q (w 0x1e5c013816b02be 0x6b41188233068a 0xcec175856b0d1e 0x1bc0ab82c90ca6) (w 0x3c014864f06b2 0x4d429f87b90f3e 0x229c32585550572 0xa619982250122)))) (q (q (q (w 0xccc11283ff0895 0x96c3d7835900de 0x24445380290aee 0x14a014c00f0272) (w 0x193c2bb85a702ae 0x5ae2d782ca8123 0x1e2a0d6c5af078d 0x16bc1fe42258b5e)) (q (w 0xb262d785ac8573 0x3ea165c5af0bf5 0x16bc17f40fb8b5e 0xbf62d782fc85af) (w 0x21aa17bc5af05ed 0x184c3ba42ff8c72 0x2e40794313884e 0x6ac24e43738066))) (q (q (w 0xf5c16441ab8882 0x159445282b08593 0x175a158c0270cba 0x3c32743778632) (w 0x51e0a381688717 0x1d0a0b4c06304a5 0xe8e41b82a31386 0x1eba19bc337047d)) (q (w 0xf1e16682e50b9e 0x1f2c0b582fd0f7d 0xf641b683a887b3 0x4d217ec7cb05fa) (w 0x109c17e832d0f96 0xcb643f823885fb 0x116c22082ef097d 0xf6625484a286db)))))))))) (q (q (q (q (q (q (w 0x8f412a80151271 0xeec1d9883104ce 0x8f6012853f06c2 0x4ac09889890cd9) (w 0xff601284ec84cf 0xfa21bdc02506f5 0x13a41a583730a6e 0x9429f833b0546)) (q (w 0x13641a582dc87ff 0xa7c2af807f052e 0xb76012853f0676 0x1c5a16ac53f05a9) (w 0x102e31286450216 0x8cc0bc815909bd 0x9429f80830532 0xc7e012831e8533))) (q (q (w 0x6da207c41f0e6d 0x1034154444184f2 0x944a9440d83a2 0xa8e01282a288b7) (w 0xb0a20dc0250835 0x14ac1fa42c3804a 0x940e144a38c8a 0x70601281c08387)) (q (w 0x3d20e3c025038d 0x9407940f5804a 0x3de01280f681e7 0x8b2118c0250461) (w 0x94119422d804a 0xa7e012829e8467 0x163a0c3c53f030d 0x9415344a9804a)))) (q (q (q (w 0x13b60128836854f 0x1572155c0250555 0x94171452b804a 0xbae01282ea85c7) (w 0xdd219dc0250675 0x942b04375804a 0x136e29f84da8abb 0x137a000c53f0001)) (q (w 0x14fc27044df8a7e 0x9429f841089c3 0x152629f85488823 0x152a2afc53f0cbd) (w 0x14fc26a454b8a7e 0x136629f84d889ab 0xe021c2c0250709 0x942a943818a7e))) (q (q (w 0x147e29f851e8aa7 0x64a2b0c53f1115 0x9402941938a7e 0xe26012838880a7) (w 0x12821ccc0250731 0x248a250c0250a7e 0x14fc49a458f804a 0xe9629f83a48b23)) (q (w 0x14da2d6c53f102d 0x14fc10645378a7e 0x13ce29f84f2841b 0xe9a06ac02501a9) (w 0x941e543a7804a 0xf3e01283ce8797 0xe0e29f80250705 0xe4204ec0250139))))) (q (q (q (q (w 0x940274391804a 0x1ae012806a809f 0x79a1eac02507a9 0x14fc05441e7804a) (w 0x12ee01284ba8153 0x124225bc025096d 0x14fc1864491804a 0x12260128488861b)) (q (w 0x13d2140c53f0501 0x941f944f5804a 0xe5e012839687e7 0x4da2d7c53f0f35) (w 0x9428b4137804a 0x1f6012807c8a2f 0x8da27bc02509ed 0x9404442378a7e))) (q (q (w 0x154601285508113 0x13ee29f802509f5 0x14120cec0250339 0x120a282c53f004a) (w 0x942cd4483804a 0xfa629f83e88b37 0x11da2ddc0250b79 0x940674477804a)) (q (w 0x16e629f85b8819f 0x16aa048c0250121 0x9422845ab804a 0x44e012811288a3) (w 0x3fa2dec0250ca9 0x9417a40ff804a 0x175e012860285eb 0x119a262c0250989)))) (q (q (q (w 0x943054467804a 0x100e01284028bf7 0x1fd22c0c0250b01 0x940e24603804a) (w 0x9400541c58a7e 0x14fc012853c8017 0xcc601283308a7b 0xe8a1b9c02506e5)) (q (w 0x149c1184025804a 0x1a7c32581cd05c6 0xb0c25282aa839b 0xa0608582808747) (w 0x212252c2610385 0xdc41ee40858272 0x23fc3c083748a7f 0xbb419380628c17))) (q (q (w 0x6dc00d817c8c27 0x187626a84dc8c33 0x892311c3190109 0x1912112c2bf056a) (w 0x17e215fc5e70222 0x149c17145e7884e 0x18ae05384d68c53 0x4d43dc834d0dad)) (q (w 0x106a27cc13509f2 0x3b40758883082a 0xed41d888308c73 0x154c1b084770a56) (w 0x15cc2b584e905a6 0xd24186452b8676 0x86c13f85968cab 0xcea05fc0a7017e)))))) (q (q (q (q (w 0xbda13fc2d3071e 0x5ec17f82bb058a 0xd2c29b83e8858b 0x19fc39484e906e6) (w 0xfac25d42f787d6 0x157c1df82a2871f 0xffc1df855e8caf 0xcec27483730a6e)) (q (w 0x19664c9863287ff 0x1836306810f0c8d 0x17ac27283c300d5 0x9242eb83a289cb) (w 0x194c03780290786 0xc08c82270cfa 0xe007864f022e 0x190408bc3910c89))) (q (q (w 0x134408688fb0f9e 0xc3068249021e 0x3c32788b90792 0x43629382328007) (w 0x146c13d818b0389 0xa6c17183d109ae 0x466007864f0a7a 0x14f408c827d07a1)) (q (w 0x139a08cc00f0c9e 0xd640f340038006 0xe00187b8838b 0x126426a843509b9) (w 0x4b40fd81850316 0x8321c8c2b30493 0x5f410d81850316 0xb8a0c5c2e309d6)))) (w 0x1372086c18f021a 0x4641d284f3030a 0x3c327853d03f6 0xe9626c854e8747))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805962143481282566),(1,14429650977),(5,767611684168065468537604784168),(7,183),(8,1035941171577012321),(9,788217356233130129),(18,8043428987816127430688),(20,14161666199),(21,4169428061659701960721),(23,129207784456364),(33,113811198697502),(36,199018853261347),(39,563013732679901276),(40,98967590600871),(41,517972787932479526),(42,114856586921469712085499964),(44,55919313131750608111542412),(45,12765583798204147130397),(49,2028471242300489109506482273075206),(51,9664692321),(53,66527433523256),(54,108861315989601),(56,128651249950816),(57,203417369329699),(59,1058472368820052110),(62,11437373171306787553299),(66,129207382008010),(68,837753099749113888),(69,14497112150),(70,127008023109826),(71,111830250545370408382062647),(72,8634112154473641590831),(73,13825409121),(78,1035894442466934840),(81,13651540942794041221170),(82,8634067138824910782578),(84,1012721392360838498943123038222),(85,1925314),(87,127008761200806),(88,981870487116668955),(95,8080390061846075760682),(98,986395533462945950),(99,1892546),(102,114852565094406978030247963),(103,4612231017211802509372),(105,11585073225236054728730),(106,355801964828901393),(108,954867036932235413),(109,8043600154838469697559),(110,981886981669904411),(111,66196547657538609962229900),(112,544750443698991235197847158899),(120,708167596529302768272017711126),(121,1288047087694594062),(122,1288047087694561294),(123,1288046537603203086),(124,409860003831472150),(125,69823546729544850863652978),(126,986405979695562867),(127,157240565883023),(128,118208171557017),(131,977399330801049742),(134,69519949675059811975553046),(137,563003285641076761),(138,107214867447922),(139,5829716119477885009950),(140,19109944599299219558812586751127945242),(142,104580717454789896468922394),(145,8117274542246364086333),(146,12765561280206010277919),(148,35),(153,1589415),(154,1589419),(155,63779392602162),(156,227),(158,711647914283884559),(159,14905419600110310195234),(160,1589417),(161,1589421),(162,1589429),(163,8671005642625155195053),(164,13825949754),(166,107214464712872),(169,13208413748962376736809),(173,10847144907794660253702),(174,1058466322848366766),(175,463901001343385614),(176,108203325476538536287461383),(177,1053929182612791326),(178,100067236446375),(179,8486322008209922318375),(180,3813563557349565451057300626683036591835922438),(181,116561924391106),(185,1612345298024603689),(186,842274297200484505),(187,911194596387694629045058412592),(188,1819518574713471015),(189,127008761372879),(190,1414163272303001626),(191,15638143161),(192,1058472919716937842),(195,264949393471234821048244518918),(197,247606143921333798935885725702),(199,1035927976296177703),(201,17531121683048928624328710),(202,10994736874783114616842),(203,106665178685613),(204,65894058065312056976072731),(205,129207784399023),(206,409868250168680467),(207,111229809129357253850562576),(208,128654538801323),(209,128655344099469),(213,61484056442545548688442607980019204146),(214,977399330331181209),(215,13356375050705580163179),(216,1058470170803519662),(217,20106885878558996460207921833785753618),(218,1414163272302936090),(219,1414163272303001642),(220,129207784415402),(224,1360113478899417126),(225,1360113478899417102),(226,116004651491354),(227,1360112928808026126),(228,13356496664934795034666),(229,842269898684211353),(230,8486322024703603441686),(239,932353976664580118),(243,50583642456090),(247,11585118278274758623261),(251,11142315338119512449038),(255,13825745055),(256,12765628834200420605963),(257,120409074057373),(258,102816485294194),(259,463901001410535438),(260,32438948806682),(261,100067639189619),(262,247605841542286926641138581510),(263,113257550340174),(264,355810211233259542),(268,6936818041613542752371),(269,32989308600346),(270,14630715485),(271,1017933926738862194),(272,309521584070553912365539541018),(273,124256894992498),(274,15503999171),(275,113810125013137),(278,1396146674501828646),(279,10469253151),(280,1396146674501730326),(281,1396146124410372118),(282,12618036865563303231567),(283,1010265462141132823407404638240),(284,1558296054712582170),(285,12765664863547799822362),(286,3858193635121068443402515334027711944998404102),(287,1540279456911376406),(288,101166680875153),(292,503637012683250568798615480422418822086662),(293,120409073991837),(296,1540278906820018198),(297,1540279456911474710),(298,1558295504352788506),(301,8523413693780991590574),(306,247723820377620494),(307,1612415116274950179),(308,6288294709540321106910483858055195),(309,118208171548814),(314,102815746990234),(319,463918595677175822),(320,30226724568576032986357789),(321,120407194837134),(326,11437499272096421175318),(329,11437526291494759424041),(330,81606662225022581280423942),(331,1504245711217672206),(332,421969577030705656456758333513648002187274),(333,34758794277445106609111062),(334,846816880043695580120248672326),(335,17594266599438),(337,53332488683552),(339,563016481593032760),(341,30790016974870),(342,12765628834750780792858),(343,262473514573395310948597170186),(344,113262718074895),(345,29922832695026112912244742),(348,995415927595483293),(350,11585037196439035723823),(351,711647913478725665),(352,34714767716475112885402438281566097306805923577890),(353,66528238829624),(354,8671010166568365187224),(355,13651644583309428523058),(356,8154447287109207810198),(357,986406526230118514),(360,1612345298024849481),(362,2028456387322359838346022978994186),(363,8523382166934332653710),(364,12027664488512367419398),(365,12027736546106405347334),(366,1137470048974230552620429335710878773922611210),(369,432),(371,1040455773099507878),(372,126457663258823),(373,420),(377,1486237360290619402),(378,47834259308566),(379,8701393908445070944922853961883671),(380,127008761258150),(381,14362542169),(382,1058472920454709362),(383,127008090284239),(385,2028466291749516073564784185065478),(389,8634062632476034154611),(390,15052993577442018517068),(391,12175328513094859710474),(392,12175328519691929477130),(393,71032915284528045936205938),(394,8670987641972487307438),(397,8670987648019868377263),(398,1053962723422486682),(399,416),(404,8670987648569691291822),(405,120410617782426),(406,104579721240502737086144538),(407,129207784677578),(408,747786512751726600627364945958),(411,12617969311018599497743),(413,428),(415,13893132430),(416,113813011087375),(431,15638143153),(435,12470404365078758055954),(436,282280555275775397087943393298),(437,846853145309220564801958363154),(438,113652235457531251960594505),(439,120410819158130),(440,120410953375858),(441,10551947481160811274251),(442,424),(443,8670956121173276180594),(445,287),(448,63140865398124028221031242144504447048),(449,2515318406800869481699318296150048),(450,17594266632214),(451,3383355),(452,544999334170386520),(453,54),(455,4612231017211466883163),(456,4125794401421121043079227024865435404541706246),(457,842274297200484497),(459,37782510941182860168790047),(460,68727262249052),(461,432378003176267802),(462,4612194984015730008106),(463,481918149437308975),(464,1044962121573064870),(465,1282446673161905833061823545805127997584539654),(466,1472695771055865862),(467,517972787932512298),(478,8117414155484147122321),(482,968391028141899890),(483,8523328116583991533599),(485,26391433527334),(487,53332421484570),(488,517946946456313882),(489,12987070831177165439005),(490,563003285641101341),(492,124256760275058),(493,117660227149882),(496,986403780672307293),(500,14315123814493904920648),(502,927828391099752463),(504,104576695600647841765384221),(505,48384350666774),(506,247715023680618510),(508,14362312793),(510,57181517660198),(511,1349331213576606419231832020547063060069867543),(512,59485062437019639940397353020015870024),(513,563012083009683516),(514,11585118260682304167978),(515,481917599077490714),(516,206),(517,86871888494625),(518,777481961752963220729441509426),(519,1053905542240329827),(520,1012721393541430119660534218762),(521,14362214489),(524,1053944579131293735),(525,517964540790104090),(528,194620672491619),(529,194621209362531),(530,194621209395299),(531,129208120270962),(532,15705358563),(533,15436898419),(534,15705333875),(539,12765664862997775466522),(540,127006882054318),(541,13208765039629923311714),(542,15638003880),(544,1414234190802993194),(546,10588949044705781800982),(549,1040455772025569454),(550,103367400792108542871592982),(552,4612203994514123972650),(557,413),(558,10551929453568162258958),(561,199018785882147),(563,10551893420373029634070),(564,13356005721448725102666),(569,1612398074918617126),(571,856757880895007686586643243027),(577,563013732679770189),(578,12987070831177367224352),(579,931043344219167655751412547668),(580,58830449360938),(583,1666451723256750181),(584,563013732679901244),(591,12765583798203610259485),(592,411077715827796721407849408258558233034758),(593,62265509385714092705267734),(594,91276150149420264703877134),(595,124258908258418),(596,10551929440923711389721),(599,549957784193497929607120731413282958934050),(601,13651153627726985224245),(603,463919145969901590),(604,13724918087124272185396),(605,563016481593196636),(606,12765709902292852490266),(609,13825916982),(610,517963990832963606),(611,981886980864598043),(612,113261912268854),(614,14020088509750865256508),(617,13651153631026661310514),(618,1751918947952836614),(619,517946396431958042),(620,1769933346462318598),(621,1787947744971800582),(622,14315123789751604543522),(623,1823976541990764550),(624,1841990940500246534),(625,123617129618052973334986786),(626,45944494276076828241371152),(628,3514655),(629,3547451),(630,563003285842886688),(633,14351832620417824284678),(634,66194370657973198062354454),(635,409860003831472142),(636,171),(637,123315045795672343192469536),(638,12987052816778924843040),(639,3547423),(640,103365435662481),(641,247614002861602096447494873094),(642,2535581007247792588184223685558303),(643,11142297321521979711530),(644,14020088509751536082989),(647,3350823),(650,111833681743350910123655184),(651,819742003801358386),(652,8043708259925788049435),(653,3547439),(655,309521584144435491191459741730),(656,986407080079573106),(657,1017933926604423282),(658,129207314800838),(659,3547447),(660,981897974974750798),(661,19109741775214669460946880811434762246),(663,3350841),(664,13577839566227331530800),(665,481918149437284378),(666,11437499272096421175334),(667,14351814606019314769930),(668,13208332681418425950255),(670,168799163937384777097687824325432559525916),(671,990912328974418034),(672,8043618185727237677083),(673,118211594494102),(674,3187015),(675,3219787),(676,1824012830304206920),(677,1837523629186318408),(678,3318099),(680,56826413126651923451830359),(681,4243215057748501389391),(682,101),(686,481935743771099215),(687,1747451636638908488),(688,15089702383366206349318),(690,1294366),(692,103367622153040725921095702),(693,3514711),(694,3383643),(695,2028466291749516060052333485178886),(696,1558361475721683018),(697,3514715),(699,1884262),(701,96218408689806),(702,14020088505352482938909),(703,3514721),(704,517973337956999210),(705,8634112154473641828406),(706,112),(709,91277847448039477437923375),(710,3449191),(711,563016481593065532),(712,15053106169082507141192),(713,3416427),(714,3481963),(715,1277980),(717,355810211233259546),(718,96218677321870),(719,1040449725315596462),(720,119852807954519),(721,3449203),(723,1917034),(725,4464621029226963460152),(726,14942074387581001416719),(727,193132550029904561722414415878),(728,10551929453568162258970),(730,13825876143),(731,1010262439420710375717817466898),(732,2535566149850188328264132368547871),(733,66499000275189672045895722),(734,8634112156672664944695),(735,927820696128839695),(736,86871083253793),(737,98968060395688),(738,94905289007684416478355482),(740,108206498447123605403295782),(743,396364600662482975),(744,97318524092432),(745,12765561280205808680975),(748,124259042738290),(749,1058473471284658290),(754,8670987648570161225843),(755,8671010161618616500338),(756,842273197286178931),(759,124257230536818),(760,66528306159728),(761,958579),(762,1597554),(763,6862900447730471485473),(764,1017928976990388338),(765,10551893411576601034759),(767,6936818044912748806259),(768,108203325485551235583762470),(769,11142315338119445266446),(770,4243233054552609906714),(773,517972787999858726),(775,124259041951827),(777,247616118444861385610975330310),(778,9663946783),(779,981870486713802783),(780,1414163272303001611),(781,67133519155187911042231414372339908647),(782,247603725516224686323537100806),(784,8043428987816059871263),(785,129207382008015),(787,10604380193),(788,311),(789,698121168120897578),(791,13356375013869389955087),(796,846785747067592254316488155151),(805,1425454),(807,1490998),(809,1523770),(810,15052993577442018517071),(811,960678044181284150342656262176),(812,6862900449929494741025),(814,1687630),(817,1785946),(819,113259362263136),(823,8560329705972183711912),(830,120),(832,98967590600828),(837,79173159624801),(839,3449143),(841,117659958714422),(893,8633787858466026315806),(912,1058470171944501402),(917,102815008776282),(934,95667176079409),(936,1687672),(938,196819561537571),(940,126451421356128),(942,10201464921),(943,837722313356206107),(945,118761684885527),(947,8486484160886587252763),(954,8338914727845095194738),(955,126453501706337),(956,725166411962130462),(957,86871083065374),(958,33853022344527157685223464),(960,3481959),(961,113262784815201),(962,1058466873409683663),(963,13892149319),(966,129206509478030),(970,113811198713927),(972,972895731106177177),(975,1589427),(978,14020088512500382261301),(980,14631010397),(981,114852565094406983399596124),(982,968361891486441614),(983,1753174),(985,86322065391674),(987,124),(988,96),(989,3481903),(992,129207784276138),(994,3449175),(996,3416445),(997,14430003350),(999,127008023109774),(1000,118211393167502),(1001,8486484121853924925523),(1003,13208413754460270542886),(1010,119856431898714),(1011,1695939),(1012,8486484158686758821927),(1017,12617969311018801094687),(1021,13825720350),(1024,14020088509751603503133),(1025,725166957623975991),(1026,1058466322848465038),(1027,129207314800782),(1028,1058466318485553230),(1030,85771571437596),(1031,96216797241383),(1037,14698438810),(1039,262466865186225991416331493382),(1040,126457662455905),(1041,1058466323049865370),(1042,14020088508102268911676),(1044,113813010899103),(1053,1040449725517127830),(1056,986376289995956366),(1060,7600896314770914394139),(1070,13208413754460270772294),(1072,12765561280205473407007),(1074,1058466873409683661),(1076,102816283861146),(1078,1612380482799722594),(1080,127008761233513),(1081,932333094467485841),(1082,127007486197961),(1085,103916332564659),(1086,13893156879),(1089,12618090910408166268950),(1090,85770228736031),(1091,106665245892762),(1094,102816485294234),(1095,986391685037899933),(1097,1035927981598785678),(1103,1035946125889749142),(1106,13020553358),(1107,13892968607),(1109,113260301656094),(1113,810744701695393960),(1115,794703),(1119,13020659899),(1123,842269349196808334),(1126,102264245854266),(1128,13355929156955920621615),(1129,113262180704314),(1131,119860592648282),(1133,224308023312483),(1137,113812742463633),(1138,1687696),(1146,1728679),(1147,113809185431598),(1149,113809185431582),(1154,224308023345251),(1155,1035941172315086919),(1157,127008760987814),(1158,126452159619177),(1161,810744151738220686),(1163,103371201321300480420937750),(1167,129207784317098),(1173,8486430115490425069607),(1175,8633913996085943459883),(1177,711654509138894875),(1182,103365905481785),(1197,101166882226237),(1205,128656685744225),(1209,98967590625448),(1212,104576695519583047935803407),(1214,206716307021912),(1216,57495520299320238845096499909224529946),(1217,127006680727726),(1222,111829881506892948957519927),(1224,98967926169768),(1226,108203104088588605979025455),(1228,7600896314764337471503),(1234,648580475258609751),(1236,111229809408576032768532528),(1237,981886981401468955),(1248,8322293839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577496,get4 s2577496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0e14d899907e9 0x11e42fa860b0da5 0x113c368845702ae 0xd7c36b864b02ca) (w 0x53414782a903d2 0xadc15a82bb001e 0x25c12086dd09f2 0x22e3e583950116)) (q (w 0x1b141f580bb0441 0x31408a86df03f6 0x14040e582790d4e 0x1b2436e808b03da) (w 0x504045c00f0c6a 0x424007864f0006 0x95c0108680812f 0x1a02062c2a901c6))) (q (q (w 0x3120a6c28f0522 0xc04b814d0192 0xfac3dc40c58212 0x3161f280c50cc6) (w 0x3fa02cc05901c9 0x6b404f806f088a 0x164011804d01ae 0x3c09c86530eea)) (q (w 0x1612026c2a90486 0x4a40e7864b0232 0x25cc02887750aaa 0x3c2b281390ca6) (w 0x29c00182570196 0x193c045804d0286 0x3141f28097001e 0x13600181090552)))) (q (q (q (w 0xb7c02b81d1008d 0x25cc028816b0756 0x1a404d8099012a 0x38c1de80230042) (w 0x22c1548257009a 0x424007864f0006 0x4da010c3e5012e 0x8e1ac81fb0be6)) (q (w 0x8c1ee80a707a1 0x9e409c86530eea 0x193c1f280c50042 0x163c33e4021801e) (w 0x9e40a681390eea 0x8e0108097001e 0xaac09b83af0ec5 0x194c0fd84ab0586))) (q (q (w 0x4e433e87750d02 0x90c04b800f0c9e 0x42401182a904ae 0xc04581430006) (w 0x8e084800f0c9e 0x17e2023c1390445 0x2ec3258119038a 0x155409485851166)) (q (w 0x50c32985650272 0x32c15482570cc6 0x3c32780030116 0x8c01080970212) (w 0x7ec110867c809b 0x194c09c82230176 0x34c1ec84cc80a3 0x15d42b684eb0b66))))) (q (q (q (q (w 0x194c05d8139024a 0x21ec028814c80af 0x9e414785650cc6 0x193c0108023009a) (w 0x17ba010c097001e 0x4e44b985c30432 0x5d414582570286 0x193c001808b0042)) (q (w 0x8604b8109001e 0x7ac4c885c304e1 0x3c327808b028a 0xc01080970212) (w 0x141448f85a68047 0x3c32787750a7a 0x4e44c886530196 0x11a026c1290aaa))) (q (q (w 0x198c05d81190b86 0x15942aa8129009a 0x8c0a286530b0a 0x193c001808b0196) (w 0x7ac04b8109001e 0x8e01081e90c96 0x15c023c359094d 0x198c05d83eb0232)) (q (w 0x1ee402685550252 0x53432985850272 0xa2c147856510f6 0x7a4325802304f2) (w 0x3c32780970042 0x42c3dc40218196 0x189c01085970aca 0x17b408886488043)))) (q (q (q (w 0x1e7c11140238e3a 0x21c3e5804d8272 0x512028c0030042 0x8404380510f96) (w 0x27433e40518006 0x1eb402281650742 0x4240108051001e 0xebc00182590486)) (q (w 0x50c459404582fe 0x8404387cb008a 0x116152800304b2 0x2ac138890b0b79) (w 0x82c09c84f90266 0x4e4337405786b2 0x114009803f05d2 0x150c1d483ad087a))) (q (q (w 0x1eb412c82a100ae 0x3c32780870f96 0x424001802100a2 0x12ac1c485768027) (w 0x4cc33e85851216 0x21c3e581390f6e 0x15c1c680d8808b 0x1141d787990142)) (q (w 0x1f2c08080130282 0x144007864f010e 0x51408480030042 0xc01080870f96) (w 0x4e27c84788007 0x8631985330c85 0x132022c1cf0c95 0x41c1d64051828a)))))) (q (q (q (q (q (w 0x6a426740578756 0x1524246813f082e 0xd5425a83530a3e 0x16a41238245097e) (w 0x116c03587c90b32 0x79a02cc3b7063e 0x1302035c3850ec6 0x155c1884087848e)) (q (w 0x151416d408b89b6 0x29c27a40958abe 0x26601b8560812f 0x149c01384190465) (w 0xe1204dc2e3053e 0x74244409d816a 0x7ec119401b8036 0x5c40b681c0813f))) (q (q (w 0x3160cb864a8143 0xcda064c8c70c95 0x34e19d829f0ad6 0xc0c270890505a1) (w 0x54193816881af 0xa8c2b582ed0012 0xcec1f98385053e 0x131433087050e06)) (q (w 0x1b9c32d861281b3 0x5400480d30546 0x15ac1298385053e 0x15ac372823f0676) (w 0x1ba200ac33b096e 0x11a200ac01501a6 0x78c0a340e38672 0x137c28640e5801e)))) (q (q (q (w 0x1d7c38140ff82b6 0x10dc40f80f28203 0xcec2b984e9079e 0xcc05b83f4820f) (w 0x91c0ad850b09b2 0x149c0fd828d0466 0x20c04f411985c6 0x49627686bc813f)) (q (w 0x71a009c2b70025 0xe0a094c12d0256 0x162099c3b7072e 0x20c261413788ae) (w 0xd3427e86f0827f 0xbd40f88046828f 0x10942708588829b 0x5960e9864a82b7))) (q (q (w 0x1c220b4c97d0e4d 0xd2c1ff41758a0a 0xd2435886bb0d1a 0xfac17b86a282ff) (w 0x13a407983850ba6 0x5fc35741978676 0xd2c0d9855c82ff 0x1ac435d86b509fa)) (q (w 0x3741a483eb090a 0x2d608080bb016a 0x1bc04182fd0f5d 0x1abc1ed84848367) (w 0x71601386028383 0x71e1e3887d07e9 0x72e1d782ff07b5 0xbbc00483b30129))))) (q (q (q (q (w 0x119c17a84c501ee 0x95419182e309fe 0x106c1b0833b0ae6 0x65426f8512812b) (w 0xdc2b08654839f 0x78e14f80d3070a 0x179a0f3c3e50c45 0x20c0f141eb86de)) (q (w 0x1c9c33d86a10e36 0x13f40a3874083db 0xd641db87f2828f 0x152c1df82368443) (w 0x2a11bc3490696 0x138c260853502de 0x14242dc82370a1e 0x114a0b7c1fb0956))) (q (q (w 0x14fa11fc09f029e 0xa8c1c283e5014e 0xebc41d806f0483 0x1762123c2ff06e2) (w 0x29605282578272 0x1eba07ac07f01e9 0x25c1c242598596 0xa3e0418097876e)) (q (w 0x26614f80990709 0x26403f807909c1 0xa8613182328523 0xb5a147c28f0f5d) (w 0xdb420042a58082 0x8241f384950926 0x6400b886104aa 0xcec2b9845b0b52)))) (q (q (q (w 0xc3a161c2eb0b1a 0xec0ce84ef0a8e 0x1c1426e403b8b5e 0x3ca0cec0bb09e6) (w 0x2ec0cb42d18066 0xf720cbc33b0ae6 0x132c1f2825f0146 0x28e05384ab0976)) (q (w 0x96216dc8d70201 0x5aa12cc06f0106 0x1e3430383c50fa2 0x1bc3e5869b00ea) (w 0x79e0f384fc85bf 0xfac27683af00d5 0xc8400e808a80d7 0x10cc265401d852e))) (q (q (w 0x80429b408b886a 0x1134040823c8403 0x13a42a982d308ee 0x8f619d85730ad6) (w 0x12dc14bc3bb0add 0x9fc07680370066 0x3b600187af04aa 0x9fe1568307064e)) (q (w 0x12dc184808101ad 0xcec2b9826704fe 0x1ebc1b182eb0b1a 0x13842db40818006) (w 0x17ec128803300ca 0x1962b584e901ee 0x159c2ad87c506d5 0x3ac0598561003a))))))) (q (q (q (q (q (q (w 0xc3d782d301d2 0x8d404080ec803b 0x1ebc1db823d0692 0xcec2b9856b0006) (w 0x35e01b80f48103 0x19fa074c06b0de5 0x4b40988671073a 0x5b409580fe81db)) (q (w 0x3de24288d681eb 0x1c3a07fc4550bb5 0x116c04c8579046e 0x1b8c07c87050cc2) (w 0x26607c870d0e06 0x116c1c285790169 0x15cc19a8570816b 0xcec14f83eb0bf2))) (q (q (w 0x2d421386ad0d7a 0x26435786ad0d52 0x15841684099801e 0x1c1438782370522) (w 0x15e40cb870d0cc2 0x2d619d84e908b6 0x5b603f800f0f72 0x1b8c372851901d1)) (q (w 0x3a604c80e702da 0x1944356817f0d51 0x266007809901d2 0x1c1438181e30dc5) (w 0x1aa2074c0f90cc2 0x20c07483db01a6 0x130a04cc0990f5e 0x26604c80e9801e)))) (q (q (q (w 0x2cc33080070231 0x3c411989ab0a32 0x39c14f838501f2 0xbac347833b09d2) (w 0x181400540f183f6 0xa1409d8245095e 0x1b9c372828100d6 0x14ec285816d0de2)) (q (w 0x5c29b84d909be 0x135c1e8812d034e 0x1a3c21f80bb09ee 0x1e40fd82eb0b46) (w 0x2d4371400b80fe 0x1fc3d7800b0e06 0x10fc00780f10106 0xfa432b400b8132))) (q (q (w 0xdcc0bf809d09aa 0x1aa41a5834901ae 0x194435d86af0d5a 0xcec274800b0d62) (w 0x65c34b400b801e 0x3c34686910d2a 0x3c00584c28133 0x4f42f0816e8017)) (q (w 0x14440f481950b7e 0x5c01384db03a6 0x3cc0968183034e 0x1e407384d707a2) (w 0x16cc2d4857900fe 0x1a3c19d84e9070e 0x1d2204ec64b05d6 0xd2c2af84ad0962))))) (q (q (q (q (w 0x1cc24d84f3086a 0xbac2d183a906b2 0x126c256874880e7 0x158403185910a96) (w 0xa8c0b4834b0cea 0xd2403983af069a 0x1bc21f809d016e 0x16a41a781fb00fe)) (q (w 0x18e17585a3070e 0x5440d4834d03c1 0xc441cf860303ee 0x2dc2ac851d05ba) (w 0x166c1a4856109e6 0x146c03180390252 0x10fc0fd82e3069e 0x1fc03c8083079a))) (q (q (w 0x1ee404187af11a6 0x4642e840638016 0x8cc0a7812b03aa 0xb401b80b30c96) (w 0xe14108868f004e 0x10fc0fd82eb053e 0x138411b86bc80e7 0x7540a7823303fa)) (q (w 0xdc32585d503d2 0x1a3c0138033005a 0xbac14f82110af2 0x1aec32886b108b6) (w 0x19743dc806300e6 0xa8c1f280a4805b 0xdc429083af0f72 0xb400581b300de)))) (q (q (q (w 0xc72019c0830f5e 0xde00783710626 0x1ebc06983b703d9 0x3c1c280a7006e) (w 0x1ee4469800b0f72 0xdc108864a806f 0x3ea01bc033005a 0x14fc19583af07f6)) (q (w 0x25c3d783710482 0x39c1c280a71092 0xcc01b86f10dca 0x8ca005c00b005a) (w 0x7ec14680b301ea 0x1c7403888d0805b 0x2c07440338d5e 0x1ebc3e5808c8017))) (q (q (w 0xde005806f0106 0xe1408083b701b1 0x9c4d587cf0f5e 0xdc005829f070a) (w 0x2c17281de80c7 0x2361e381de80e7 0x201c04d81fb0396 0x18c005829f004e)) (q (w 0x1a4091409b806e 0xe7c28b861f07f6 0x1c540fd80ad05ae 0x201c073800f0d5e) (w 0xe14013833f014e 0xdc031800b053e 0x93a034c09b0c96 0x2842d682130a5a)))))) (q (q (q (q (q (w 0x2cc0c6867b073e 0xedc1dc81fb051a 0x169c04687af07b6 0x1a3c28d8027100e) (w 0xbac171829f070a 0xdc03180730016 0xe2c034809b0c96 0x150404b8696806f)) (q (w 0x18e35087af070a 0x122420e852305ad 0x201c18085a7031a 0x16c401380a70686) (w 0x17d41c5800b08ba 0x192c1bd87af006e 0xa7c01388a480d3 0x1ebc04180370bea))) (q (q (w 0x25c35d40738716 0x1ebc041807300d2 0x1ee2034c7b90716 0x1a40058037048e) (w 0x2c1db808c806f 0x1c0c1c580698106 0x20c01b80f90e1a 0x1eba039c38b0f5e)) (q (w 0x1cc35d838b00d2 0x198a034c0730d5e 0xdc3e7802709ee 0x492039c00b00d2) (w 0x2c03482ff075e 0x1abc03980370d5a 0x138446d400b80e6 0x164c0c684630912)))) (q (q (q (w 0x12ac3864037863e 0x892034c4990e1e 0x53c05780738576 0xbac347842d013e) (w 0x2c32780030f5e 0x21c402c408d801e 0x1adc35e86af078e 0x1ac432886bb0396)) (q (w 0x193c00187af011a 0x236216800f0016 0xf1c17a83610b41 0x131204dc083059a) (w 0x18aa04ec6ad0396 0xd9410a88230492 0x12640aa815106b2 0x1a3c2d1809f093a))) (q (q (w 0x20c0fd82eb0556 0x72c1e38524814b 0x1ebc05280ad8c9e 0xca420e864f0006) (w 0x234325800b001e 0xbac347823e811b 0x2c32780030f5e 0x42c1d140a5801e)) (q (w 0x12643858703042a 0x544052841d131a 0x27c146812b02aa 0x123c347808303f6) (w 0xc3d782eb0b46 0x274007800b0c9e 0x3c32780830136 0x23400580030f5e))))) (q (q (q (q (w 0x1042bd408d8c96 0x1a3c04f814f0c4e 0x3c32780e705d6 0x23400580030f5e) (w 0x37c0d181d2815f 0x1ecc15281e90082 0x17dc32c81110baa 0x2bc35386af015a)) (q (w 0x2c08480e7001e 0x1a2046c3cd011a 0x7ec052841d131a 0xbac04d85a3013a) (w 0x1ebc007864f0106 0x1a6046800b0006 0x70c0fb84210491 0xb8c28d82eb0b46))) (q (q (w 0x6f422082a8811b 0x85424c409b83b2 0x26c0fb808d0842 0x5540a885610b12) (w 0x13ac1218265013e 0x2cc34785a30a36 0xbac17182ab01d6 0x10fc07381fb0786)) (q (w 0x3c32780830212 0x1a400580030f5e 0x134a046c0690292 0x242c2e08023083a) (w 0x53c20681e503d2 0x168c2758243013e 0xbac17182ab0d1e 0x20c08480e703f6)))) (q (q (q (w 0xc3d7800f0c9e 0x192c034800b0292 0x162430d4023811a 0x2cc2b0818509be) (w 0xf4415e8619036e 0x13ac17585a303f6 0x1a60aa812b05c6 0x1a414d80eb0949)) (q (w 0x13ac28d81090136 0x20c155824305c6 0xbac347809f03f6 0x3c32780030f5e) (w 0xbd4166843880d3 0x17e2046c3dd06b2 0xf5c12b409b8272 0x23415c83fb10ea))) (q (q (w 0x1ebc08a8083014e 0x3c005864f0006 0xdbc04d408d8046 0x2341fa802705ae) (w 0x1ebc01181150106 0x3c005864f0006 0x23402088a4811b 0x236011800f022a)) (q (w 0x185204ec22f0015 0x236005809d011a 0x374132870502e9 0x20c07580bb098e) (w 0xc3204ec0030f5e 0x23441e38433064a 0xc0421183470066 0x16b427080370b0e)))))))) (q (q (q (q (q (q (q (w 0x10fc203812f03f2 0xd4013831f0b26 0x29604183f50062 0x2b605d86210201) (w 0x1ebc2d3809d0149 0x3fa052c64f0006 0x1c142d08059078e 0x40406e89ab04ca)) (q (w 0x20c07580bb098e 0x29400187af0c9e 0x1c443328296815f 0x95425e821d07de) (w 0x71c2d083f90472 0x15cc18a81810602 0xc401a84270676 0x2bc325808307ea))) (q (q (w 0x3c327864b014a 0x8c00580030f5e 0x11240a640a5811a 0x53c1a28233059a) (w 0x1a3c02081e903aa 0xf1c03640af85d6 0x17041fa83b7004e 0x39c3dc80af015a)) (q (w 0x1ebc007864f0106 0x8c052800b0006 0x454055406d811a 0x10cc1d8855e811b) (w 0x234416787f3060a 0xdac1ac81c90066 0x16242b383e30846 0xdc27985610602)))) (q (q (q (w 0x2cc132860302aa 0x20c05380eb016e 0xcec2b585a7031a 0xc7c2c982e30a36) (w 0xce1e680030f5e 0x3b437385050de5 0xcc01bc4a308ce 0x13a42d3808301ce)) (q (w 0x10fc00187af0676 0x193c325806d0046 0xda019c00f0016 0x13a404180e7013a) (w 0xcc00187af0676 0x2c007864f0b4e 0x129a019c64b00da 0x53c11981f111ea))) (q (q (w 0x109c18b816b05f2 0x1a3c21380830362 0x193c00187af05d6 0xcc00581eb1306) (w 0xb6a01bc00f0046 0xc040d8409d8176 0x15cc21386f3097a 0x119c1f686e30676)) (q (w 0xcec274809d07ea 0x3c327808301ce 0x1b400580030f5e 0xdc01180330c96) (w 0xfe420a84028067 0x8cc3f9825f0826 0xb9c2fc814f06b2 0xc3d7864f0106))))) (q (q (q (q (w 0x90c0a7840c806f 0xbac34782ab0466 0xb5204ec2e309d6 0xd6417a87f30762) (w 0xc04182843307c6 0x4bc131846f08d6 0x164c19d856b0106 0x2cc05b80a7063e)) (q (w 0xdc131841d0392 0x1a3c19d856b0b4e 0x1ebc18f859305d6 0x256a01bc64f0006) (w 0x8c40da80a58486 0x7540e9814f0306 0x20c08483f5004e 0xb8c27582eb0d1e))) (q (q (w 0x3c32780030f5e 0x20c01b809c815f 0x1ebc2da80af0212 0x1ee4007864f0006) (w 0x2c019806d0046 0x1ee42da80af0332 0xcc036800b01ce 0x194c011800f011a)) (q (w 0x24bc1ce86a28017 0x8e2c1869d0d3e 0x55c38f85b90e69 0x7ec30282690256) (w 0xbac347818d0046 0x3c00582e30a36 0x55c04f40238b4e 0xc3d7864f00d2)))) (q (q (q (w 0x141439a4033801e 0x22c39440378e3e 0x76c119825f041a 0xdc2c5815703ba) (w 0x93a034c0b701da 0x284202852d0772 0x1d0c2d684f5012e 0x1a433a8717039a)) (q (w 0x16cc2d3818d001e 0x146c175868f08b6 0x29c04182e309d6 0x117401a85b10166) (w 0x1a6325833b09d2 0x1b60ee81db0419 0x1dd43d780690715 0x3c214864b0046))) (q (q (w 0xdc39740698016 0x6340af82650117 0x76449e8230811b 0x22c050c58b02ae) (w 0x101c299812f04f2 0xbac347808d01d6 0x193c08482e30a36 0x22e3278083001e)) (q (w 0x3c3ba87af00d2 0x8c2d3800b0852 0x1ac3d740238c96 0x1a5434b86a3072e) (w 0x3c01180698a82 0x19843828504811b 0x34e05d84c701ba 0x1b4218842f0885)))))) (q (q (q (q (q (w 0x4bc175858d006e 0x1c2a01bc18d0796 0x1c5c06bc74300d6 0x1fc1158031006e) (w 0xe1420380f30f5e 0xcec27480d30b62 0x192c2d3800b011a 0x22c3d740238046)) (q (w 0x3c32580230006 0xf82011c5a70016 0xc0424e882506b2 0x1144234826304c2) (w 0xde053869b0b06 0x1a4c077841109f5 0xdc3ba87af00c6 0x1a643dc85a7016e))) (q (q (w 0x116c2d9869f0c9a 0xbac2d1833b09d2 0x2c214831f0b26 0x224a01bc00f0d46) (w 0x8c2d384510306 0x2c007869f0d36 0x14bc1264063804e 0x16ac3d284fb02e2)) (q (w 0x12a435086930a62 0x3cc03187750f5e 0x169c351847d006e 0x1a7c34c869b0f72) (w 0x13a422d85b30b32 0x2c00784290676 0x85c22c861c806f 0x127424c81ab00c2)))) (q (q (q (w 0xbac2d1858d02fa 0x18e03782e309d6 0xde007803700d1 0x1cd423e80a30e65) (w 0x168c22d85b30016 0xdf41b3406985d6 0x107c045c49d0932 0x1fc2b0856700d2)) (q (w 0x2ec17585a30106 0x1a607681fb0166 0x5e423f81890b01 0x137c016841f0932) (w 0xa7c1468233000e 0x1a3c0dd80ed00d2 0x2cc05b82eb0b46 0x168c0fd82c703f6))) (q (q (w 0x1cca016c00b05d6 0xd4c1c040698016 0x10bc18083df07ca 0x116c2d9839d08da) (w 0x23623e831f0b26 0x9840c482990921 0xbac347808d04c6 0xed404b80b3016e)) (q (w 0xfe4053808309ea 0x20c27a85a701da 0x1a420980a70f72 0x1ebc041809709ea) (w 0x10a4007802d0eea 0xdc01187b90b4e 0x11b2016c0a70016 0x1541a6826105e6))))) (q (q (q (q (w 0x116c2d985590b22 0x11f4382831f0b26 0x243eb89aa80ab 0x158403f8159053e) (w 0x374330835500aa 0x2dc0168767098e 0x16343dc85a70176 0xb6005803705d6)) (q (w 0x1ccc2558461010d 0x1c7c39a827b09ba 0x158c045841f0e5e 0x4b40c884d50002) (w 0xf440fd84d7034e 0x16a400783cd0eea 0x1ebc17585a308b6 0x1c1c03587348003))) (q (q (w 0x54c10e82a280ab 0x85c03184dd075e 0x64424c8537086a 0x7ec26b841f034e) (w 0xbac2d1858d07a2 0xa52031c38500fe 0x11b2034c4db09e2 0x11f40348019002e)) (q (w 0x13a4079831f0b26 0x8042af40198676 0xe0c1e083bf06d2 0x1c3c39483cf0e92) (w 0x169c07680630032 0x16c42b987b90376 0x1fc03c833b09d2 0x402a80d7070a)))) (q (q (q (w 0xe143d7807900fe 0x169c214802d0b62 0xcec27480230f72 0x1fca000c00b006e) (w 0xedc05181f1008e 0x11f40f48733013a 0x1c1c39a872f0bc6 0x44408485a70852)) (q (w 0x1ebc04180230f72 0x15ac22d85b30c9e 0xc17585a30676 0x2ec005800f0002) (w 0x62418083a6805b 0x4ac1ac829907c6 0x107c04f849d0932 0x193c00187af03f6))) (q (q (w 0x2cc05b80a7001e 0x170447186f0806f 0xb3416985f90442 0xc32787af01ce) (w 0x9ec25c4047801e 0xedc2d2804f0806 0x173c2a684150762 0x1ebc041804706d6)) (q (w 0x2ec19d856b0c9e 0x1a3c2d180370166 0x11e007800305d6 0xfe43f985230c1d) (w 0x3c32780030f5e 0x173c3ca86ec809f 0xafc3a084130ad2 0x39c01b804f008e))))))) (q (q (q (q (q (q (w 0x8c3dc85a70852 0x15ac32787af0106 0xbac2d1868f0676 0x2c00780010006) (w 0x26aa01bc02d014e 0x3743308705026e 0xb401b8047898e 0xc3dc864f0f5e)) (q (w 0xb605d800f0002 0xde2f181e9015d 0x1a3c26b880f013d 0x20c1fa802705d6) (w 0x7a40cf85ea809f 0x116c2cc80af03b2 0xb43dc8111006e 0x600580230002))) (q (q (w 0x10ac39083190021 0x42011c72f014e 0x1a6c399828f06ee 0x29c011800b001e) (w 0x1c4c00587670e5e 0x16ea011c0010016 0x1bc164834d041e 0x53c2bd88e4805b)) (q (w 0xb414f8233004e 0x60c0fd82eb0d1e 0x4ac0038068805b 0xb43d7845d013e) (w 0x13a405980b70376 0x1f04175868f0676 0x1c8418b831901ca 0x4005842b014e)))) (q (q (q (w 0xa4411b8740800f 0x19d439187430dda 0x43908319000e 0x15e421580b7014e) (w 0xba003c00b070e 0x2c215800101ca 0x1e05d80070d8a 0x150439083190985)) (q (w 0x2c007842b000e 0xa7a003c0a70002 0xddc165806f0562 0x19f2016c81b01ce) (w 0xb43d78083012e 0xf041df8400805b 0x15842c484fb084a 0x1984175858d016a))) (q (q (w 0x115c1a980bb0e0a 0xa7c00487d6805f 0xbac2c6807f02b2 0xbc18684fa8013) (w 0x26ac1a980090ac2 0x131c06e86610e0a 0x2ec0538465005a 0x3c00080070046)) (q (w 0x1e3dc800f0c9e 0x4b400b81a7039d 0x141e884d700f2 0xd3440386908013) (w 0x3cc01380090d3e 0x3c19d838509d2 0x1c00081bb08ca 0xf943c2889e802f))))) (q (q (q (q (w 0xdc429083af0546 0x4fc0f386a08047 0x1bc01187af0106 0x5c22d83850af2) (w 0x4003800b001e 0x107421d83ac802f 0x2438d877506e2 0x163403787af01e6)) (q (w 0xbac1c2808309d2 0x1a5c38987170676 0x1194005800f002e 0x5e00380010376) (w 0xea011c06b0d45 0x115c19982c306ae 0x1a6c00286a10132 0x1a541e7864d0d32))) (q (q (w 0x13a407980090d2e 0x6ec00583850676 0x41a016c00f08ca 0x1a54016807b0a56) (w 0x1a6432686970d3e 0x3cc00280090d36 0x3c19d838509d2 0x6ec00084650016)) (q (w 0x1eda004c017000e 0x20c3d7866300d6 0xb60038385002e 0x4cc00780230f5d) (w 0x1a6434f86950d42 0x2c007802d0d36 0x8e0048017000e 0x16242bd842510d9)))) (q (q (q (w 0xdcc06a82910bbe 0x3cc01382eb0b1a 0x3c34b833b09d2 0x8ac104402d8cca) (w 0x224c16681830fae 0x1ebc01686e500ae 0x1c0c38d87590106 0x8c34b87130e2e)) (q (w 0x163403780f3004e 0xcec175838509d2 0x2c00780170012 0x1e003800108ca) (w 0x26108892b0465 0x5c415982450ea1 0x57c1038535030a 0x159c045842102ae))) (q (q (w 0x3bc09485610b12 0x168c23280b70166 0x1fc1e682e30a36 0x10ac19480090106) (w 0xbac34781fb0002 0x3c00580070c96 0x137414986f0802f 0x61429b85350426)) (q (w 0x196c373892b0062 0x166c07983d109ae 0x3c1948009002e 0xcec274864b0002) (w 0x10ac00382eb0d1e 0xaa200bc1fb0016 0x49c10381d90372 0x3bc06d81830486)))))) (q (q (q (q (q (w 0x8cc13485350bba 0x1d9c26387e90056 0x1a3c325800f0176 0x10ac171851b05d6) (w 0x2602011c1fb0016 0x1c341a98281061e 0xe42015c7410e4e 0x155c109802b0526)) (q (w 0x135426d85350a76 0xc40968185037e 0xf4426b807900fe 0x8c2cd838501e6) (w 0x423281fb002e 0xcec2b984e90c96 0x1c17585a30d1e 0x98c0368506802f))) (q (q (w 0x1ba437386ed0047 0x9c01a88070012 0x2dc12c829f0422 0x146c175868f014e) (w 0x6b42fe400985c6 0xa8c1f2878510ca 0x1dd41b883af0576 0x1bc03a87af0a42)) (q (w 0x242cd83850b62 0x26aa004c33b09d2 0x774116819d048a 0x57c1038263030a) (w 0xbac34780ef00fe 0x3c00587e90ece 0x8a015c0bb0cc2 0xac14f8233006a)))) (q (q (q (w 0x1d9c26387e90e0a 0x1a3c00780bb016e 0x2c171851b05d6 0xae098815a8047) (w 0x24ac22184570de1 0xbac2c686e90dda 0x55c239402d8b36 0xac01682df00ae)) (q (w 0x1fc01380310f5e 0x3cc2d8806f00f2 0x5c0048023070a 0x192c0008465001e) (w 0xbac2c6833b09d2 0x193c3dc800b000e 0x7a43134007801e 0x3c3278109013a))) (q (q (w 0xc3d7808301ce 0x26007864f03f6 0x2432586290065 0x115c02c86f28013) (w 0xd3432d86e70de2 0x3c32780030f5e 0x104c25b86ec802f 0x1ebc0418821002e)) (q (w 0x5e00780030c9e 0x8e40380410c29 0x40058007002e 0xbe0058820805b) (w 0xde0ab82a102bd 0x3ac01b815d005d 0x432787af0106 0xb4175868f0c96))))) (q (q (q (q (w 0xbe00780070006 0x110c0b98457049d 0x7cc2d6802b0a5a 0x24ac119823100fa) (w 0x3c25186e90cb6 0xbac2c6868f01ce 0xd419d84e908ce 0xee04183f50062)) (q (w 0xbc1fa8027100e 0x43c004802d0c96 0x20c005800108ca 0x1c32780030f5e) (w 0x17943334009801e 0xcc325809d03d2 0x20c084842b03f6 0x1a3c38b864f0f5e))) (q (q (w 0xb6007800305d6 0x1ebc00e82d302c1 0x8c372401d8006 0x19941e68465003a) (w 0x177c0f4809c803b 0x20c169835100ca 0x9c404833b0cca 0x42438d801d07ea)) (q (w 0xf3432787af0106 0xc175858d0e26 0x3ac01b401d801e 0x8e00187af0106) (w 0xfb401584731009 0xfd401380350062 0x4340c781f90046 0x1634016801d0c96)))) (q (q (q (w 0x1c4c38b82eb0d1e 0x423280e70012 0xc3d780830016 0x2600780070c9e) (w 0x13c04e81e90159 0x4240fd80330c96 0x2432787af0106 0x1c00182eb0d1e)) (q (w 0x11c3b3401d801e 0x2432787af0176 0x2c00780070006 0xfac166832c8047) (w 0x1ccc1db87350b9e 0x9c19d85730e0e 0xc3d7808307ea 0x8c2016c00f0c9e))) (q (q (w 0x60c0a7821b014a 0xbac34781d303aa 0xc09b87ae805f 0x17042f682bf0067) (w 0xbc0f485e10b9a 0x4240738017005a 0x20c1fa80270222 0x3c32780030f5e)) (q (w 0xfa422f8486802f 0x16b426a83eb0b4a 0xb341b1835b065a 0x1ccc1db85cf04a6) (w 0x1c7c336872f0e0e 0x15cc2b5845b0b52 0xc401a80270676 0xc3d7808307ea))))))))) (q (q (q (q (q (q (q (w 0x1282016c00f0c9e 0x10c40c5820d0352 0x7cc01583fd02e6 0x8cc118807d025e) (w 0xd4018802d02ae 0xfd400b864b0076 0x163428d801d0046 0x119417582e30d1e)) (q (w 0x1ebc041800b0002 0x24007864f0006 0x177a00bc007021e 0x42401781e90096) (w 0x8e013800f0c9e 0xac0c281730419 0x1b40fc82310796 0x4340c780350062))) (q (q (w 0x1a3c2c680230c96 0x404175801d07ea 0x5c38887130e2e 0x2c00084650012) (w 0x193c00187af0106 0xb62000c00f000e 0x20c03f8079074a 0x2601986bc800f)) (q (w 0x1592000c0010ca5 0x2e00080a710e6 0xb943d781e70c8d 0xca420e85390c82) (w 0x163419d857f0c96 0x5e166800105d6 0x12f418088fb0685 0x7631e863b0c92)))) (q (q (q (w 0xfac0e0826b0111 0x8e35786ad0d7a 0x45a015c1e9005d 0x8a43d78647076e) (w 0x190421480a10eea 0xb8c293851b001e 0x6ba016c0010c66 0xb2017c31f0b26)) (q (w 0x9e413e82c1087e 0x192c0108605080e 0x19143248163005e 0x18b4319863d0c8e) (w 0x116c2d985990002 0x169c005831f0b26 0x17143db40218156 0x165c329802b0c96))) (q (q (w 0x89c01f806f0506 0x2c17184eb0042 0x72010c0ab0b4e 0x8a00ec33b0ae6) (w 0x26a011c33b0afe 0x8c015864b0c0a 0x89c01f806f0052 0x2ac2d38021003a)) (q (w 0x2e000800f0016 0x40c013815f0aed 0x944d28412803b 0x3c2cf40218fca) (w 0x7405f87b68047 0x192c2d38653031a 0x2c3bd80ab114e 0x7da00ec0c70002))))) (q (q (q (q (w 0x192c3a6818d0c5e 0x2ac03885a7114e 0x7431e86af0e3a 0x164c171851b0002) (w 0x1eba00ec00b063e 0x59c0e240218042 0x18140bd80a70206 0xa41984025885a)) (q (w 0x8c21481670bf2 0x169c453864b004a 0x23343bd80210156 0xb8c28d8001001e) (w 0x193c3dc801d0016 0x43fd400b801e 0xedc07b89c0803b 0x860a38529043a))) (q (q (w 0x1ee445b800b0cb9 0x1b243f387828017 0x5a005c00b0dae 0x201c2e585250082) (w 0x431e800106ae 0xaba00bc0010c8a 0xf3c1aa801f06ba 0x24cc24f805b09ae)) (q (w 0xcec2b9863f0c22 0x1194199800b0ef2 0x18ec322863d0c66 0x1de4308401f8002) (w 0x963bc863c8047 0xca200bc017003d 0xf54033401f9052 0xc6400f402b85f6)))) (q (q (q (w 0xb140158596803f 0x48408f801f0856 0xb600580170236 0xbe2f681ef0bb9) (w 0xd5c3a181ef0e15 0x203446681fb005e 0x48401682e309d6 0xb600580170236)) (q (w 0x1c6c40182fb054d 0x1c7400f842b058a 0x2c41cd401f823e 0x1abc30f81fb003e) (w 0x2c00b811b005a 0x7e1fb857c802f 0x58c00f80250c21 0x18f422d85b30c92))) (q (q (w 0x5c00580010c66 0x7e23e801e804b 0x7c2cb402d8d16 0x161422d85b30f6e) (w 0x48400b85a7119a 0x1ee400580250236 0x2c0ff801d002f 0x42b24017802e)) (q (w 0x171c22b84e4803b 0x963bb83570bd6 0xbe3a1875d0225 0x46c01286090c4a) (w 0x2c00e811f0242 0xac0bd88e4803b 0x47c090811b0b2e 0x2c00e8565084e)))))) (q (q (q (q (q (w 0x5e3dc8001002e 0x1914324801f0045 0x16cc2d380010c66 0x16cc016401d88b6) (w 0xbc304402388b6 0x46c466880d0046 0x2c00e811f0242 0x2e3dc80170b4e)) (q (w 0x1ccc3e9808f0e69 0x7a432540178d66 0x8e0e8864a803b 0x192a012c1bb0341) (w 0xf4325402b83ae 0xbe2ce864a805b 0x96a01ac1bb0895 0xc6c32540378376))) (q (q (w 0xf6021864a8077 0x192a020c9130c95 0x1dc32540438336 0x12e453864a808f) (w 0x1922027c0030f5d 0x18fc31680578066 0x18f432386410c8a 0x1ada000c00b0002)) (q (w 0x194435786bb0012 0xaec00940098d62 0xcc37940138156 0x1b9c37686f10cb6) (w 0x13e40b240598dca 0x12c472801d005a 0x1aca025c001005b 0x9e405040098012)))) (q (q (q (w 0x414053806f0a66 0x146c0af80270206 0x16e0c682e30a4e 0xa442080170bf1) (w 0x1ddc007803f044e 0x7c2cb834d0dd2 0x16c38987350e5e 0xbac2d985a30012)) (q (w 0x169c214804b08b6 0x13c08480010026 0x1cc06340018016 0x212000c38b0002) (w 0x3f2004c319065e 0x103c397400b8632 0x5e240877c8027 0x10a00fc25d0001))) (q (q (w 0x10a014c0010856 0x1d2201fc0010272 0x1592025c73308a2 0x18e2cb805b8216) (w 0x165420f834d0391 0x2a2032c01106ea 0x4c11b8489066a 0x1c8c37686450e86)) (q (w 0x15e4032869f0cea 0x19617184ff08b6 0x5da025c04b0e81 0xac01188f703b2) (w 0x165a011c601029e 0x33c4008279111e 0x8c39a847d0956 0x16642c280010cfa))))) (q (q (q (q (w 0xdd43c0845b0b66 0x19e12580008057 0xa7c02e801b0325 0x694022802701e6) (w 0x26a40a7800d03b2 0x115c300885d1156 0x13fc22d8599083e 0x7c1ba878105c6)) (q (w 0x5a006c0650022 0x54c0fa8801077e 0x17c41a4834b07a6 0x1cbc3a18013058e) (w 0x15e4006869f0dda 0xdd43c0845b0b66 0x16c04982eb0b46 0x1ee401580670b2e))) (q (q (w 0x3601f84f90b4e 0x2008c2870001 0x30c00040178182 0x7e13680008037) (w 0x2015c0bd0001 0x9c400040458516 0x196139800080bb 0x2034c2770001)) (q (w 0x9bc000406b8512 0x1be395800080db 0x201dc03b0001 0xe4c00040718192) (w 0x1d645f800080e7 0x203bc5ff0001 0x21a4000407b84ea 0x216062800080fb)))) (q (q (q (w 0x2043c5e90001 0x81400040898aa2 0x10e02180008117 0x2023c0470001) (w 0x2234000408d8406 0x25e10c8000811f 0x204cc0e10001 0xbc0204001910e)) (q (w 0x1842c1849c805f 0xba020c07900be 0x29c013808f00e2 0x1d202fc5b108ba) (w 0x87c0264061808a 0x22c042802e809b 0x1ebc327805f007a 0x10a417184ff009a))) (q (q (w 0xf609a800d007e 0x3401f84290099 0xedc0418014801b 0x130c33e87b90aca) (w 0x3601e800d0f5e 0x1ee4006806100c5 0x11f41c7400d801e 0x1a8a00ac7070e6a)) (q (w 0x5201ec69b08a2 0x1ec2cb40158046 0x4d43cf80688047 0x1fc1bc8502809b) (w 0x125c115844709da 0xe141e785b106da 0x17c416380130e86 0x1cbc322870b0d3e))))))) (q (q (q (q (q (q (w 0x29c2d380150e46 0x19f417184ff0666 0x1e0422d85a90b32 0xa417585a306ea) (w 0xa6006804d026a 0x1dea02ec79f00b9 0xbc01388f701e6 0xb8c27f808b010a)) (q (w 0x4d402680a70052 0x7400a82be8053 0xdd404b85990f02 0x165c2d3804508b6) (w 0x16c084842b0086 0x22c11140158cfa 0xfc214805d003e 0x3409a8029002a))) (q (q (w 0x9c0234015809a 0xb8c27f88ab01e6 0x7600a804d014e 0x1c3c37982f70239) (w 0x15cc22b87550032 0x1e41ba87810676 0x1d2200fc38500fe 0x1e400f867b0032)) (q (w 0x1544b5838500fe 0x22ac26480210f5e 0x7422d85790b0a 0x5402680a7001a) (w 0x7609c803a8033 0xcc38389790dd1 0xfd4483847d0092 0xcec2b980830b9e)))) (q (q (q (w 0x13c1db83750b2a 0x18b402b8640803f 0x204376401f803e 0x19d439786450e16) (w 0x24c1db8169003e 0x116c2d4801d0b4e 0x64327804f014e 0x1ee4026800d002a)) (q (w 0x1a7a006c02d001e 0xe1200ac69d007a 0xcec27480f3000a 0xd8404182f4800b) (w 0x1ebc14e85a10d26 0x3200cc33b0ad6 0x1ac012400d818e 0x3410580ab00ca))) (q (q (w 0x1cf44868994803b 0x74043401f8e6a 0x7e00f86a2803b 0x600e80110001) (w 0x70a003c2f1000d 0x1f02008c3750f76 0x76215814b09f2 0x6e2010c4f900ed)) (q (w 0x74215802100da 0x1c221401d8002 0x1e0433a80130a72 0x61a003c15706ea) (w 0x12c259843108b2 0x169c20f89950c02 0xdd43c08007003e 0x168c02080050b36))))) (q (q (q (q (w 0x3cc018838505d6 0x55c053833b09d2 0x34000801d0aee 0x19142458206800b) (w 0xdd43c08643132a 0x340028641003a 0x11a41808341000f 0x1bec1ba85950c8a)) (q (w 0x190c02982cd0c92 0x143208157003a 0x38c0034013801a 0x165400986370c8a) (w 0x14c32486fb06ea 0x19040ab801d0c86 0x1722002c00d000a 0x1a7c00a8469037e))) (q (q (w 0xc7c2c982eb0b1a 0x9c34e869b0b06 0x166c07986910d46 0xb8c27f80050c62) (w 0x34000801d014e 0xfe44414005818e 0x3c00240078e1e 0xbe423880fc800b)) (q (w 0x26411982b9029e 0x234033804503e2 0x193c0018109002e 0x1b9406684668027) (w 0x22142cb810b0e36 0x193c0418013002b 0xb8c293833b09d2 0x14027845b0b66)))) (q (q (q (w 0xfc42cb4013801a 0x1ca00ec04f0c2e 0xaac28a81d90486 0x1f40c181f10022) (w 0xe423380a70046 0x168c19d84e90106 0x444065804f05d6 0x1b8c29480888023)) (q (w 0x1140278011041e 0xecc24182d48023 0x12ac04a84770172 0x1b943328703122e) (w 0x7400887170e36 0x193c0418019000e 0xcec2b9856b09d2 0x13c17585a3091e))) (q (q (w 0x1400980118006 0xc2a009c00d087e 0x20c0018015002e 0x16cc19d84e90c9e) (w 0x14027801308b6 0x10fc0084013801a 0x4600680050026 0xfd401c80590dd1)) (q (w 0x14027864f0106 0x4400080a7001a 0x3443d54011801e 0x9c40385a7019e) (w 0x1c6c2d980cd07ea 0x165c442810b08b6 0x3c32780830816 0x4e0088005009e)))))) (q (q (q (q (w 0x5c00280030015 0x5621680348017 0x26415c82e10016 0x340098017008a) (w 0x4400780050212 0x1c6c30087128017 0x169c2cb810b031e 0x102c175858d001e)) (q (w 0x10ac0008009002e 0x14006800f0016 0x2ac00a40098022 0xc0078019059a) (w 0x2e00680050012 0x1c2c38180330e19 0x182a009c6610e0e 0xabc3898759031e))) (q (q (w 0x104c177837f07de 0x131411d84370c72 0x15ac00c80070026 0x168c247833b0ae6) (w 0xfd4018800305d6 0x13c007864f0106 0x2c0078001014e 0xccc002800d0012)) (q (w 0x2001c5650022 0x11ec1cc4001801e 0x4e423a85f30d02 0x5040a281430f52) (w 0xc00d802b026a 0x1e1c11c40058002 0x29c03787a90122 0x6c19d85730056)))) (q (w 0x4002842d006e 0x10240078003001a 0x1ebc20d806e800b 0x6c01587a9014e) (w 0x14400280030002 0x2001c2b50003 0xcf42044001856e 0x30002))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h40 h55 h59 h61 h67 h69 h73 h95 h96 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577496 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1262,(R (R Z2381 u112 112) u126 126),Z3930⟩,⟨Z530,Z1519,Z2762,(R Z4016 u126 126)⟩,⟨(R (R Z773 u95 95) u111 111),Z1852,Z3488,(R Z4123 u126 126)⟩,⟨(R u82 Z1012 82),(R u34 Z2131 34),Z3763,(R u82 Z1012 82)⟩⟩,⟨⟨Z287,(R u82 Z1325 82),Z2511,Z3955⟩,⟨Z614,(R u128 (R u96 Z1645 96) 128),(R (R Z2959 u123 123) u125 125),(R Z4048 u124 124)⟩,⟨(R u96 Z811 96),(R u40 (R u34 Z1906 34) 40),Z3572,Z4142⟩,⟨(R Z1072 u69 69),Z2198,Z3835,(R Z1072 u69 69)⟩⟩,⟨⟨Z336,(R (R Z1393 u95 95) u123 123),(R (R Z2615 u55 55) u59 59),Z3975⟩,⟨Z654,(R u98 Z1731 98),(R (R Z3093 u59 59) u64 64),Z4080⟩,⟨(R u82 Z901 82),(R (R Z2007 u104 104) u119 119),Z3620,(R (R Z4163 u120 120) u124 124)⟩,⟨(R Z1151 u55 55),Z2240,Z3884,(R Z1151 u55 55)⟩⟩,⟨⟨(R u1 Z421 1),Z1455,Z2665,Z3997⟩,⟨Z720,Z1778,Z3327,Z4103⟩,⟨Z952,Z2076,Z3697,Z952⟩,⟨(R Z1208 u32 32),(R Z2327 u125 125),Z3910,(R Z1208 u32 32)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1282 u73 73),(R u63 Z2392 63),(R Z3936 u120 120)⟩,⟨Z548,(R u96 Z1528 96),(R u40 Z2871 40),(R Z4030 u120 120)⟩,⟨Z777,Z1867,Z3498,Z4128⟩,⟨Z1032,(R u98 Z2148 98),Z3774,Z1032⟩⟩,⟨⟨Z305,Z1344,Z2537,(R Z3959 u124 124)⟩,⟨Z619,(R u96 (R Z1653 u95 95) 96),Z2965,Z4053⟩,⟨Z830,(R u40 (R u34 Z1918 34) 40),Z3581,(R Z4151 u126 126)⟩,⟨(R u18 Z1087 18),(R (R Z2219 u111 111) u123 123),Z3858,(R u18 Z1087 18)⟩⟩,⟨⟨Z353,Z1404,Z2636,(R Z3980 u126 126)⟩,⟨(R (R Z670 u69 69) u73 73),(R u98 Z1739 98),(R (R Z3198 u61 61) u64 64),(R Z4086 u112 112)⟩,⟨(R u82 Z907 82),(R u40 Z2013 40),Z3639,(R (R Z4167 u124 124) u126 126)⟩,⟨Z1156,(R (R Z2270 u112 112) u124 124),Z3896,Z1156⟩⟩,⟨⟨Z498,(R Z1471 u61 61),(R (R Z2721 u55 55) u61 61),Z4003⟩,⟨Z725,(R Z1795 u67 67),Z3337,Z4108⟩,⟨(R Z967 u67 67),Z2088,Z3719,(R Z967 u67 67)⟩,⟨(R u96 Z1216 96),Z2331,Z3915,(R u96 Z1216 96)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R u18 Z1290 18),(R u63 Z2401 63),Z3940⟩,⟨(R (R Z564 u67 67) u73 73),(R u96 Z1540 96),Z2920,Z4038⟩,⟨Z786,Z1877,Z3521,(R Z4133 u112 112)⟩,⟨Z1043,(R u98 Z2157 98),Z3801,Z1043⟩⟩,⟨⟨Z314,(R Z1366 u59 59),(R u34 (R u18 Z2557 18) 34),Z3964⟩,⟨Z628,(R u34 (R u1 Z1668 1) 34),Z2971,Z4057⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1950 98),Z3589,Z4155⟩,⟨(R u82 Z1109 82),Z2224,Z3868,(R u82 Z1109 82)⟩⟩,⟨⟨(R Z401 u104 104),(R u96 Z1421 96),(R (R Z2645 u119 119) u123 123),Z3985⟩,⟨Z687,Z1754,(R u63 Z3246 63),Z4092⟩,⟨Z922,(R u40 Z2021 40),Z3651,Z922⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z2299 u61 61),Z3900,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z513,(R (R Z1495 u95 95) u125 125),Z2745,Z4007⟩,⟨Z747,(R u34 Z1802 34),Z3385,(R Z4112 u124 124)⟩,⟨(R u18 Z981 18),Z2102,Z3737,(R u18 Z981 18)⟩,⟨Z1235,Z2339,Z3919,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),(R u82 Z1316 82),(R u40 Z2453 40),Z3949⟩,⟨Z605,(R u63 Z1569 63),(R (R Z2934 u59 59) u61 61),Z4042⟩,⟨Z805,Z1892,Z3540,(R Z4138 u112 112)⟩,⟨Z1053,(R Z2191 u59 59),Z3826,Z1053⟩⟩,⟨⟨Z320,Z1381,(R u98 (R u82 Z2583 82) 98),Z3970⟩,⟨Z633,(R u98 (R u65 Z1694 65) 98),Z2989,Z4062⟩,⟨(R u82 (R u65 Z866 65) 82),Z1971,Z3596,Z4159⟩,⟨(R u82 Z1120 82),Z2230,Z3880,(R u82 Z1120 82)⟩⟩,⟨⟨(R Z405 u104 104),(R u96 Z1437 96),Z2654,Z3992⟩,⟨Z703,Z1768,Z3319,Z4098⟩,⟨Z937,Z2064,Z3670,Z937⟩,⟨Z1182,Z2320,Z3906,Z1182⟩⟩,⟨⟨Z524,Z1500,(R (R Z2752 u119 119) u125 125),Z4012⟩,⟨Z751,(R u98 Z1828 98),Z3463,Z4116⟩,⟨(R u82 Z999 82),(R u34 Z2119 34),Z3758,(R u82 Z999 82)⟩,⟨Z1247,Z2348,Z3926,Z1247⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),Z1265,(R u63 Z2385 63),(R Z3931 u112 112)⟩,⟨Z531,Z1520,Z2767,Z4018⟩,⟨(R (R Z774 u95 95) u111 111),Z1854,Z3493,(R Z4124 u112 112)⟩,⟨Z1023,(R u34 Z2134 34),Z3764,Z1023⟩⟩,⟨⟨Z288,(R u82 Z1329 82),Z2512,Z3956⟩,⟨Z615,(R u128 (R u96 Z1647 96) 128),(R (R Z2960 u123 123) u125 125),(R Z4049 u126 126)⟩,⟨(R u96 Z815 96),(R u34 Z1910 34),Z3575,(R Z4145 u120 120)⟩,⟨(R Z1074 u69 69),Z2211,Z3837,(R Z1074 u69 69)⟩⟩,⟨⟨Z346,Z1394,(R (R Z2616 u55 55) u59 59),Z3976⟩,⟨Z660,(R u98 Z1732 98),(R (R Z3094 u59 59) u64 64),Z4082⟩,⟨(R u82 Z902 82),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3632,(R (R Z4164 u120 120) u126 126)⟩,⟨(R Z1153 u55 55),Z2242,Z3885,(R Z1153 u55 55)⟩⟩,⟨⟨(R u1 Z424 1),Z1464,(R (R Z2699 u120 120) u124 124),Z3998⟩,⟨Z721,Z1780,Z3328,Z4104⟩,⟨Z961,Z2077,Z3703,Z961⟩,⟨(R u96 Z1210 96),(R (R Z2328 u111 111) u125 125),Z3912,(R u96 Z1210 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1285 u73 73),(R u63 Z2394 63),Z3937⟩,⟨Z557,(R u96 Z1529 96),(R u40 Z2878 40),(R Z4032 u124 124)⟩,⟨Z781,Z1872,Z3500,(R Z4129 u120 120)⟩,⟨Z1037,(R u98 Z2151 98),Z3784,Z1037⟩⟩,⟨⟨Z308,Z1355,Z2538,(R Z3960 u126 126)⟩,⟨Z620,Z1659,Z2966,Z4054⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),Z3585,(R Z4152 u126 126)⟩,⟨(R u82 Z1103 82),(R (R Z2221 u111 111) u123 123),Z3860,(R u82 Z1103 82)⟩⟩,⟨⟨(R u40 Z362 40),Z1410,(R (R Z2641 u119 119) u123 123),Z3982⟩,⟨Z671,(R u98 (R Z1745 u66 66) 98),(R (R Z3199 u61 61) u64 64),Z4089⟩,⟨(R u82 Z910 82),(R u40 Z2016 40),Z3641,(R u82 Z910 82)⟩,⟨Z1158,(R (R Z2275 u112 112) u124 124),Z3897,Z1158⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R Z1473 u61 61),(R (R Z2722 u55 55) u61 61),Z4004⟩,⟨Z726,(R Z1796 u67 67),Z3339,Z4109⟩,⟨Z970,Z2089,Z3722,Z970⟩,⟨(R u96 Z1222 96),Z2332,(R Z3916 u124 124),(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),(R u18 Z1299 18),(R u63 Z2402 63),Z3942⟩,⟨Z565,(R Z1551 u126 126),Z2922,Z4039⟩,⟨Z790,Z1880,Z3524,(R Z4135 u112 112)⟩,⟨Z1044,(R u98 Z2160 98),Z3803,Z1044⟩⟩,⟨⟨Z315,(R Z1367 u59 59),(R u34 (R u18 Z2560 18) 34),Z3965⟩,⟨Z630,(R u34 (R u1 Z1669 1) 34),Z2972,Z4059⟩,⟨(R u82 (R u65 Z859 65) 82),Z1958,Z3591,(R Z4156 u124 124)⟩,⟨(R u82 Z1113 82),Z2226,Z3873,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z402 u104 104),(R u96 Z1425 96),(R (R Z2646 u119 119) u123 123),Z3986⟩,⟨Z694,Z1763,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4094⟩,⟨Z926,(R u40 Z2025 40),Z3661,Z926⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2300 u61 61),Z3901,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z517,(R (R Z1496 u95 95) u125 125),(R (R Z2747 u119 119) u125 125),Z4008⟩,⟨Z748,(R u40 (R u34 Z1810 34) 40),Z3456,(R Z4113 u126 126)⟩,⟨(R u18 Z985 18),(R Z2112 u73 73),Z3739,(R u18 Z985 18)⟩,⟨Z1236,Z2341,Z3920,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R u82 Z1319 82),(R Z2458 u64 64),Z3950⟩,⟨Z607,(R u63 Z1571 63),(R (R Z2935 u59 59) u61 61),Z4044⟩,⟨(R u96 Z806 96),(R Z1900 u69 69),Z3543,(R (R Z4139 u112 112) u124 124)⟩,⟨Z1058,(R Z2193 u59 59),Z3829,Z1058⟩⟩,⟨⟨Z323,(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3971⟩,⟨Z634,(R u98 (R u65 Z1695 65) 98),Z2990,(R Z4063 u124 124)⟩,⟨(R u18 Z891 18),(R Z1984 u55 55),Z3598,(R Z4160 u124 124)⟩,⟨Z1129,Z2231,Z3881,Z1129⟩⟩,⟨⟨(R u1 Z408 1),(R Z1444 u124 124),Z2655,Z3993⟩,⟨Z707,Z1769,Z3321,(R Z4099 u124 124)⟩,⟨Z940,Z2065,Z3683,Z940⟩,⟨Z1186,(R (R Z2323 u111 111) u125 125),Z3907,Z1186⟩⟩,⟨⟨Z525,Z1507,Z2753,(R Z4013 u124 124)⟩,⟨Z752,(R u98 Z1829 98),Z3464,Z4117⟩,⟨(R u82 Z1000 82),(R u34 Z2122 34),Z3759,(R u82 Z1000 82)⟩,⟨Z1248,Z2362,Z3927,Z1248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1268,(R u63 Z2388 63),Z3932⟩,⟨Z544,(R Z1526 u32 32),Z2768,Z4021⟩,⟨(R (R Z775 u95 95) u111 111),Z1855,Z3495,Z4125⟩,⟨Z1025,(R u34 Z2137 34),Z3765,Z1025⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z1341,Z2513,(R Z3957 u120 120)⟩,⟨Z616,(R u128 (R u96 Z1650 96) 128),(R (R Z2961 u123 123) u125 125),Z4051⟩,⟨(R u96 Z817 96),(R u34 Z1911 34),Z3577,Z4147⟩,⟨(R u18 Z1077 18),(R (R Z2217 u111 111) u123 123),Z3848,(R u18 Z1077 18)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1398,(R (R Z2619 u55 55) u59 59),(R Z3977 u120 120)⟩,⟨(R (R Z665 u69 69) u73 73),(R u98 Z1735 98),(R (R Z3096 u59 59) u64 64),Z4084⟩,⟨(R u82 Z903 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3633,(R Z4165 u124 124)⟩,⟨(R Z1154 u55 55),Z2253,Z3886,(R Z1154 u55 55)⟩⟩,⟨⟨(R u1 Z426 1),(R Z1469 u61 61),Z2700,(R Z3999 u112 112)⟩,⟨Z723,Z1789,Z3333,(R Z4105 u112 112)⟩,⟨(R Z964 u67 67),Z2080,Z3704,(R Z964 u67 67)⟩,⟨(R u96 Z1213 96),Z2329,Z3913,(R u96 Z1213 96)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1286 u73 73),(R u63 Z2396 63),(R Z3938 u124 124)⟩,⟨(R (R Z560 u67 67) u73 73),Z1534,(R (R Z2881 u55 55) u64 64),Z4034⟩,⟨Z782,Z1874,Z3505,(R Z4131 u124 124)⟩,⟨Z1038,(R u98 Z2152 98),Z3787,Z1038⟩⟩,⟨⟨Z309,(R Z1363 u59 59),Z2539,Z3961⟩,⟨Z621,(R u34 (R u1 Z1663 1) 34),Z2968,Z4055⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),Z3586,Z4153⟩,⟨(R u82 Z1107 82),(R (R Z2222 u111 111) u123 123),Z3861,(R u82 Z1107 82)⟩⟩,⟨⟨Z380,(R Z1415 u32 32),(R (R Z2642 u119 119) u123 123),Z3983⟩,⟨Z674,Z1746,(R (R Z3200 u61 61) u64 64),Z4090⟩,⟨(R u82 (R Z916 u66 66) 82),(R u40 Z2019 40),Z3642,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1161,Z2276,Z3898,Z1161⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1479,(R (R Z2724 u55 55) u61 61),Z4005⟩,⟨Z729,(R u40 (R u34 Z1800 34) 40),Z3341,(R Z4110 u120 120)⟩,⟨(R u18 Z972 18),Z2093,Z3733,(R u18 Z972 18)⟩,⟨(R u96 Z1225 96),Z2333,(R Z3917 u126 126),(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),(R u18 Z1303 18),Z2448,Z3945⟩,⟨Z594,(R u63 Z1566 63),Z2932,Z4040⟩,⟨Z792,Z1881,Z3538,(R Z4136 u112 112)⟩,⟨Z1046,Z2170,Z3806,Z1046⟩⟩,⟨⟨Z317,Z1369,(R u34 (R u18 Z2561 18) 34),Z3968⟩,⟨Z631,(R u98 (R u65 Z1689 65) 98),Z2977,Z4060⟩,⟨(R u82 (R u65 Z862 65) 82),(R u40 Z1962 40),Z3594,(R Z4157 u126 126)⟩,⟨(R u82 Z1115 82),Z2228,Z3874,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z403 u104 104),(R u96 Z1426 96),Z2647,Z3990⟩,⟨Z695,Z1764,Z3317,(R Z4095 u120 120)⟩,⟨Z934,(R u40 Z2028 40),Z3663,Z934⟩,⟨(R (R Z1180 u95 95) u119 119),(R Z2302 u61 61),Z3902,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z518,(R (R Z1497 u95 95) u125 125),(R (R Z2748 u119 119) u125 125),(R Z4009 u120 120)⟩,⟨Z749,(R u40 (R u34 Z1811 34) 40),Z3460,Z4114⟩,⟨(R u82 Z997 82),(R Z2114 u73 73),Z3741,(R u82 Z997 82)⟩,⟨Z1239,Z2343,Z3921,Z1239⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u82 Z1322 82),Z2488,Z3951⟩,⟨Z612,(R u63 Z1572 63),(R (R Z2938 u59 59) u61 61),Z4045⟩,⟨Z808,(R Z1901 u69 69),Z3545,(R (R Z4140 u112 112) u126 126)⟩,⟨Z1064,(R Z2195 u59 59),Z3830,Z1064⟩⟩,⟨⟨Z334,(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),(R Z3972 u112 112)⟩,⟨Z647,(R u34 (R Z1729 u2 2) 34),(R (R Z3017 u124 124) u126 126),(R Z4064 u126 126)⟩,⟨(R u18 Z894 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3603,(R Z4161 u126 126)⟩,⟨Z1130,Z2233,Z3882,Z1130⟩⟩,⟨⟨(R u1 Z417 1),Z1447,Z2656,Z3994⟩,⟨Z718,Z1770,Z3323,(R Z4100 u124 124)⟩,⟨Z941,Z2070,Z3684,Z941⟩,⟨Z1189,(R (R Z2325 u111 111) u125 125),Z3908,Z1189⟩⟩,⟨⟨Z528,Z1509,Z2755,(R Z4014 u124 124)⟩,⟨Z755,(R u98 Z1839 98),Z3465,(R Z4120 u120 120)⟩,⟨(R u82 Z1009 82),(R u34 Z2125 34),Z3760,(R u82 Z1009 82)⟩,⟨Z1251,Z2364,Z3928,Z1251⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1274,(R u63 Z2390 63),Z3934⟩,⟨Z545,(R u96 Z1527 96),(R (R Z2805 u120 120) u126 126),(R Z4025 u112 112)⟩,⟨(R (R Z776 u95 95) u111 111),Z1866,Z3496,Z4127⟩,⟨Z1027,(R u98 Z2145 98),Z3773,Z1027⟩⟩,⟨⟨Z300,Z1342,Z2525,Z3958⟩,⟨Z618,(R u128 (R u96 Z1651 96) 128),(R (R Z2964 u123 123) u125 125),Z4052⟩,⟨(R u96 Z820 96),(R u40 (R u34 Z1916 34) 40),Z3579,(R Z4149 u124 124)⟩,⟨(R u18 Z1081 18),(R Z2218 u111 111),Z3854,(R u18 Z1081 18)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1403,(R (R Z2620 u55 55) u59 59),(R Z3979 u124 124)⟩,⟨(R (R Z666 u69 69) u73 73),(R u98 Z1736 98),Z3194,(R Z4085 u112 112)⟩,⟨(R u82 Z906 82),(R (R Z2010 u111 111) u119 119),Z3637,(R Z4166 u126 126)⟩,⟨(R Z1155 u55 55),Z2258,Z3895,(R Z1155 u55 55)⟩⟩,⟨⟨Z497,(R Z1470 u61 61),Z2707,(R Z4000 u112 112)⟩,⟨Z724,(R Z1794 u67 67),Z3335,Z4106⟩,⟨(R Z966 u67 67),Z2086,Z3706,(R Z966 u67 67)⟩,⟨Z1214,Z2330,(R Z3914 u120 120),Z1214⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1288,(R u63 Z2398 63),(R Z3939 u126 126)⟩,⟨(R (R Z562 u67 67) u73 73),(R u96 Z1538 96),Z2912,Z4037⟩,⟨Z784,Z1875,Z3506,(R Z4132 u126 126)⟩,⟨Z1039,(R u98 Z2154 98),Z3789,Z1039⟩⟩,⟨⟨Z310,(R Z1364 u59 59),(R u34 (R u18 Z2551 18) 34),Z3962⟩,⟨Z622,(R u34 (R u1 Z1666 1) 34),Z2969,(R Z4056 u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),Z3587,(R Z4154 u120 120)⟩,⟨(R u82 Z1108 82),Z2223,Z3866,(R u82 Z1108 82)⟩⟩,⟨⟨Z391,(R Z1420 u32 32),(R Z2644 u123 123),Z3984⟩,⟨Z675,Z1751,(R (R Z3201 u61 61) u64 64),Z4091⟩,⟨Z917,(R u40 Z2020 40),Z3644,Z917⟩,⟨(R Z1176 u95 95),(R Z2297 u61 61),Z3899,(R Z1176 u95 95)⟩⟩,⟨⟨Z512,Z1481,(R (R Z2726 u55 55) u61 61),Z4006⟩,⟨Z735,(R u34 Z1801 34),Z3384,Z4111⟩,⟨(R u18 Z974 18),Z2096,Z3735,(R u18 Z974 18)⟩,⟨(R Z1231 u120 120),Z2337,Z3918,(R Z1231 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R u18 Z1306 18),(R u40 Z2450 40),Z3948⟩,⟨Z601,(R u63 Z1568 63),(R (R Z2933 u59 59) u61 61),(R Z4041 u112 112)⟩,⟨Z795,Z1886,Z3539,(R (R Z4137 u112 112) u120 120)⟩,⟨Z1051,Z2174,Z3823,Z1051⟩⟩,⟨⟨Z318,Z1370,(R u98 (R u82 Z2577 82) 98),Z3969⟩,⟨Z632,(R u98 (R u65 Z1692 65) 98),Z2978,(R Z4061 u120 120)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 Z1965 40),Z3595,(R Z4158 u120 120)⟩,⟨(R u82 Z1119 82),Z2229,Z3875,(R u82 Z1119 82)⟩⟩,⟨⟨(R Z404 u104 104),(R u96 Z1432 96),Z2652,Z3991⟩,⟨Z702,Z1766,Z3318,(R Z4096 u120 120)⟩,⟨Z935,(R u40 Z2031 40),Z3665,Z935⟩,⟨(R (R Z1181 u95 95) u119 119),Z2307,Z3905,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z519,(R (R Z1499 u95 95) u125 125),(R (R Z2750 u119 119) u125 125),(R Z4010 u120 120)⟩,⟨Z750,(R u98 Z1827 98),Z3462,(R Z4115 u112 112)⟩,⟨(R u82 Z998 82),(R Z2116 u73 73),Z3756,(R u82 Z998 82)⟩,⟨Z1242,Z2345,Z3924,Z1242⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u82 Z1323 82),Z2499,(R Z3952 u112 112)⟩,⟨Z613,(R u63 Z1573 63),Z2958,(R Z4046 u120 120)⟩,⟨(R u96 Z809 96),(R Z1903 u69 69),Z3553,Z4141⟩,⟨(R Z1070 u69 69),(R Z2196 u59 59),Z3833,(R Z1070 u69 69)⟩⟩,⟨⟨Z335,(R (R Z1392 u95 95) u123 123),Z2594,Z3973⟩,⟨Z648,(R u98 Z1730 98),(R (R Z3092 u59 59) u64 64),Z4079⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2006 u104 104) u111 111),Z3613,(R Z4162 u120 120)⟩,⟨Z1141,Z2235,Z3883,Z1141⟩⟩,⟨⟨(R u1 Z420 1),Z1453,Z2664,Z3996⟩,⟨Z719,Z1777,Z3325,(R Z4102 u126 126)⟩,⟨Z948,Z2074,Z3686,Z948⟩,⟨Z1192,(R (R Z2326 u111 111) u125 125),(R Z3909 u112 112),Z1192⟩⟩,⟨⟨Z529,Z1510,Z2757,(R Z4015 u126 126)⟩,⟨Z761,(R u98 Z1841 98),Z3467,(R Z4122 u124 124)⟩,⟨(R u82 Z1011 82),(R u34 Z2128 34),Z3762,(R u82 Z1011 82)⟩,⟨Z1256,(R (R Z2376 u112 112) u126 126),Z3929,Z1256⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
