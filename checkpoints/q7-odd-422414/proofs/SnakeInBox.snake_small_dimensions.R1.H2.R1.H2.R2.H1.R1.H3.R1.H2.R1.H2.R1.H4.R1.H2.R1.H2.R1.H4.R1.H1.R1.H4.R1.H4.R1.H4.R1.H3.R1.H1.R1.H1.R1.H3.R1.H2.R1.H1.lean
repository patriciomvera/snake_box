import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2576215 : Store4 := (node (node (node (node (node (lf 155659) (lf 14564270279) (lf 3506487) (lf 155659)) (node (lf 7896026205551422750854) (lf 16443416787) (lf 123155503644696) (lf 7896026205551422750854)) (node (lf 129205167038635) (lf 1859683) (lf 123159127523406) (lf 129205167038635)) (node (lf 35737953558553) (lf 112434676543674628493180980) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 11208351879) (lf 14832738507) (lf 3424599) (lf 11208351879)) (node (lf 15100797073) (lf 1777753) (lf 10603937822) (lf 15100797073)) (node (lf 1360113478899417102) (lf 66528037642343) (lf 16107044954) (lf 1360113478899417102)) (node (lf 846779546229620890) (lf 136904768684216) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 25840603750407) (lf 53331750412365) (lf 3375473) (lf 25840603750407)) (node (lf 10773348927599370633250) (lf 123709622509721) (lf 105564793733166) (lf 10773348927599370633250)) (node (lf 132503030833297) (lf 130307900334283) (lf 16241361010) (lf 132503030833297)) (node (lf 811075) (lf 3293443) (lf 811075) (lf 811075))) (node (node (lf 14161207443) (lf 132506252353741) (lf 100065222246416) (lf 14161207443)) (node (lf 127005875298439) (lf 53332555816989) (lf 113262583201856) (lf 127005875298439)) (node (lf 12416622771) (lf 1657386792527724592) (lf 12416622771) (lf 12416622771)) (node (lf 118211393167559) (lf 3178789) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 1335431) (lf 14027399305) (lf 3440961) (lf 1335431)) (node (lf 50029859676187) (lf 16443482325) (lf 136349643374616) (lf 50029859676187)) (node (lf 6862972516324592599178) (lf 827491) (lf 136353267253326) (lf 6862972516324592599178)) (node (lf 35737953542169) (lf 136355885252788) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 13356032135) (lf 15906513101) (lf 3375457) (lf 13356032135)) (node (lf 15100780697) (lf 53332287348761) (lf 136350046027806) (lf 15100780697)) (node (lf 11879702699) (lf 136905372803303) (lf 126458870415456) (lf 11879702699)) (node (lf 1581243) (lf 1024059) (lf 1581243) (lf 1581243))) (node (node (lf 113809185431687) (lf 62127843434513) (lf 3539313) (lf 113809185431687)) (node (lf 1482921) (lf 136904298930389) (lf 105565330604086) (lf 1482921)) (node (lf 1466419) (lf 129758144315562) (lf 1466419) (lf 1466419)) (node (lf 1859779) (lf 3482023) (lf 1859779) (lf 1859779))) (node (node (lf 30238650343447) (lf 123709085524113) (lf 123154966773776) (lf 30238650343447)) (node (lf 3825606697) (lf 123709890928797) (lf 12885729344) (lf 3825606697)) (node (lf 1396146674501828630) (lf 132506990543024) (lf 1396146674501828630) (lf 1396146674501828630)) (node (lf 118210990497927) (lf 3162411) (lf 118210990497927) (lf 118210990497927)))) (node (node (node (lf 1597579) (lf 113813212455051) (lf 3547567) (lf 1597579)) (node (lf 157232243359758) (lf 1540278906820018198) (lf 126454307012636) (lf 157232243359758)) (node (lf 11879686315) (lf 1612345848116297798) (lf 126458199326806) (lf 11879686315)) (node (lf 106115288703129) (lf 1693419988130267192) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 10403045515) (lf 1504246261309030414) (lf 3539297) (lf 10403045515)) (node (lf 319523) (lf 66526963769417) (lf 12885426211) (lf 319523)) (node (lf 1450033) (lf 136904835915945) (lf 15435874405) (lf 1450033)) (node (lf 1532079) (lf 8389566573) (lf 1532079) (lf 1532079))) (node (node (lf 6420178585566483398790) (lf 132505178595533) (lf 3449251) (lf 6420178585566483398790)) (node (lf 30239724216359) (lf 136903761928345) (lf 123157516910646) (lf 30239724216359)) (node (lf 133603213598867) (lf 132507057873101) (lf 133603213598867) (lf 133603213598867)) (node (lf 1745091) (lf 3522841) (lf 1745091) (lf 1745091))) (node (node (lf 30238650327047) (lf 133605092925651) (lf 9664692240) (lf 30238650327047)) (node (lf 12416524455) (lf 123160135041180) (lf 12885917760) (lf 12416524455)) (node (lf 101717107957927) (lf 134706483716307) (lf 101717107957927) (lf 101717107957927)) (node (lf 127008023044231) (lf 3457327) (lf 127008023044231) (lf 127008023044231)))) (node (node (node (lf 1006706695) (lf 1053954476615417994) (lf 3457359) (lf 1006706695)) (node (lf 10671595673) (lf 118761685926086) (lf 100066161770526) (lf 10671595673)) (node (lf 15906349229) (lf 127558852821190) (lf 15033172058) (lf 15906349229)) (node (lf 136901614182553) (lf 136905574121688) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 1171471) (lf 114363102478478) (lf 3424615) (lf 1171471)) (node (lf 1368227) (lf 136903762043093) (lf 1335386) (lf 1368227)) (node (lf 62126769446959) (lf 1080992019110232232) (lf 136354877866086) (lf 62126769446959)) (node (lf 175926223011888) (lf 8389369917) (lf 175926223011888) (lf 175926223011888))) (node (node (lf 3422773267) (lf 114912858284177) (lf 3383707) (lf 3422773267)) (node (lf 127005338443943) (lf 6107586587) (lf 12214829110) (lf 127005338443943)) (node (lf 7852171315) (lf 131957301805228) (lf 7852171315) (lf 7852171315)) (node (lf 116561924391106) (lf 3440927) (lf 116561924391106) (lf 116561924391106))) (node (node (lf 118208171532435) (lf 5973385299) (lf 105563317338136) (lf 118208171532435)) (node (lf 15637881001) (lf 193520556769360) (lf 1015875) (lf 15637881001)) (node (lf 1515577) (lf 134156727894194) (lf 1515577) (lf 1515577)) (node (lf 7047028807) (lf 3309875) (lf 7047028807) (lf 7047028807))))) (node (node (node (node (lf 9518817198302440800262) (lf 15638012103) (lf 3522871) (lf 9518817198302440800262)) (node (lf 10330573028832560988180) (lf 14295916693) (lf 10201374744) (lf 10330573028832560988180)) (node (lf 129205167055019) (lf 106994141370980030466244642) (lf 13825253454) (lf 129205167055019)) (node (lf 66524816023607) (lf 136905641320661) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 13355835527) (lf 15906480331) (lf 3539287) (lf 13355835527)) (node (lf 15101075615) (lf 53332287348821) (lf 123155906297886) (lf 15101075615)) (node (lf 1360113478899384334) (lf 66528037642313) (lf 16241279066) (lf 1360113478899384334)) (node (lf 68723839311925) (lf 1024115) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 43432789794823) (lf 53331750412361) (lf 3457393) (lf 43432789794823)) (node (lf 1417379) (lf 136903762043081) (lf 11677679662) (lf 1417379)) (node (lf 132504104607913) (lf 130307900137643) (lf 16644014200) (lf 132504104607913)) (node (lf 1630403) (lf 3326211) (lf 1630403) (lf 1630403))) (node (node (lf 14161436819) (lf 123709085556881) (lf 105562780467216) (lf 14161436819)) (node (lf 6715398561535624495238) (lf 68725987057749) (lf 117660629778496) (lf 6715398561535624495238)) (node (lf 16443154611) (lf 1657386792259289136) (lf 16443154611) (lf 16443154611)) (node (lf 127007486189767) (lf 3227941) (lf 127007486189767) (lf 127007486189767)))) (node (node (node (lf 1597575) (lf 15638143177) (lf 3473729) (lf 1597575)) (node (lf 85232590957988797898440714) (lf 1761367) (lf 10201563160) (lf 85232590957988797898440714)) (node (lf 3288703019) (lf 860261) (lf 13825441870) (lf 3288703019)) (node (lf 66524816023577) (lf 2039929) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 1138699) (lf 15906611405) (lf 3440993) (lf 1138699)) (node (lf 15100780689) (lf 66526426882073) (lf 10604216350) (lf 15100780689)) (node (lf 11745452199) (lf 132506789404873) (lf 131956428636256) (lf 11745452199)) (node (lf 1581239) (lf 942171) (lf 1581239) (lf 1581239))) (node (node (lf 113810124955787) (lf 62128917192781) (lf 3309941) (lf 113810124955787)) (node (lf 1482925) (lf 136903762026649) (lf 113261912113206) (lf 1482925)) (node (lf 92487031319405306755432466) (lf 1062978719843958954) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 11953940565911115726914) (lf 3514795) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 47830836387863) (lf 132505178546321) (lf 126453501706256) (lf 47830836387863)) (node (lf 3288670217) (lf 123709890863261) (lf 126456722931776) (lf 3288670217)) (node (lf 1396146674501730326) (lf 132506722107568) (lf 1396146674501730326) (lf 1396146674501730326)) (node (lf 127008023109831) (lf 3244331) (lf 127008023109831) (lf 127008023109831)))) (node (node (node (lf 1335443) (lf 129206375243915) (lf 3293509) (lf 1335443)) (node (lf 157232243326990) (lf 119311441748167) (lf 131951865233436) (lf 157232243326990)) (node (lf 12684992683) (lf 1612345848116297766) (lf 131955757547606) (lf 12684992683)) (node (lf 136901614280857) (lf 1693419988130136120) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 11476787339) (lf 1504245711217672206) (lf 3162467) (lf 11476787339)) (node (lf 352291) (lf 53332287234073) (lf 1597603) (lf 352291)) (node (lf 35737416622125) (lf 136905372803273) (lf 16107044965) (lf 35737416622125)) (node (lf 1532063) (lf 8389566557) (lf 1532063) (lf 1532063))) (node (node (lf 7674638247921714299016) (lf 114912858316945) (lf 3539321) (lf 7674638247921714299016)) (node (lf 56628003282983) (lf 6241869907) (lf 12214640694) (lf 56628003282983)) (node (lf 6863008549520194945170) (lf 132507057873069) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1679561) (lf 3244315) (lf 1679561) (lf 1679561))) (node (node (lf 47832447049751) (lf 133604958691475) (lf 86871619387416) (lf 47832447049751)) (node (lf 15637749927) (lf 121510263619740) (lf 737347) (lf 15637749927)) (node (lf 12416639143) (lf 134706483585203) (lf 12416639143) (lf 12416639143)) (node (lf 7896134315035445444742) (lf 3506479) (lf 7896134315035445444742) (lf 7896134315035445444742)))) (node (node (node (lf 2617434119) (lf 5436448843) (lf 3490127) (lf 2617434119)) (node (lf 12953313437) (lf 118761685926038) (lf 105563719991326) (lf 12953313437)) (node (lf 15906218125) (lf 127558852821158) (lf 827482) (lf 15906218125)) (node (lf 7084382990303170461848) (lf 136905574121656) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 25840603766799) (lf 114363102445710) (lf 3539303) (lf 25840603766799)) (node (lf 1400995) (lf 119311441764505) (lf 16107044899) (lf 1400995)) (node (lf 62125695688721) (lf 1117020816129196200) (lf 15436054630) (lf 62125695688721)) (node (lf 175926222979120) (lf 3162371) (lf 175926222979120) (lf 175926222979120))) (node (node (lf 5570256915) (lf 132506252353743) (lf 85771570872336) (lf 5570256915)) (node (lf 127005875314855) (lf 12765561280206010400794) (lf 13087752250) (lf 127005875314855)) (node (lf 4094107701) (lf 1974385) (lf 4094107701) (lf 4094107701)) (node (lf 1630279) (lf 3473695) (lf 1630279) (lf 1630279))) (node (node (lf 6715326495144419672198) (lf 7852499029) (lf 113259898847256) (lf 6715326495144419672198)) (node (lf 8560118009301034123400) (lf 15101305049) (lf 1597564) (lf 8560118009301034123400)) (node (lf 35737953558581) (lf 134156727763122) (lf 35737953558581) (lf 35737953558581)) (node (lf 7047094345) (lf 3359031) (lf 7047094345) (lf 7047094345))))) (node (node (node (node (lf 1138823) (lf 14564335817) (lf 3350935) (lf 1138823)) (node (lf 10330573028832560988168) (lf 14832836821) (lf 126454038577176) (lf 10330573028832560988168)) (node (lf 129204361715851) (lf 133606435250403) (lf 126457662455886) (lf 129204361715851)) (node (lf 31339772715033) (lf 136905641320629) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 11208417415) (lf 13758980237) (lf 3391835) (lf 11208417415)) (node (lf 10537345169) (lf 53332287348809) (lf 126454441230366) (lf 10537345169)) (node (lf 1360112928808026126) (lf 108807751456828358694338600) (lf 16643981402) (lf 1360112928808026126)) (node (lf 68723839311917) (lf 1024107) (lf 68723839311917) (lf 68723839311917))) (node (node (lf 43433863667727) (lf 62128917192783) (lf 3482023) (lf 43433863667727)) (node (lf 1482915) (lf 119311441666201) (lf 131953073193006) (lf 1482915)) (node (lf 132503030800529) (lf 129758144512202) (lf 132503030800529) (lf 132503030800529)) (node (lf 1663171) (lf 3350935) (lf 1663171) (lf 1663171))) (node (node (lf 1237015) (lf 132505178579089) (lf 113259361976336) (lf 1237015)) (node (lf 8486322024707295297670) (lf 68725987057741) (lf 12885639232) (lf 8486322024707295297670)) (node (lf 1499191) (lf 132507057856721) (lf 1499191) (lf 1499191)) (node (lf 113812943986823) (lf 3260709) (lf 113812943986823) (lf 113812943986823)))) (node (node (node (lf 1204363) (lf 1663051) (lf 3506497) (lf 1204363)) (node (lf 8117414155484147122316) (lf 1540279456911474710) (lf 113260167282716) (lf 8117414155484147122316)) (node (lf 4094009387) (lf 958565) (lf 14362034262) (lf 4094009387)) (node (lf 136901614297269) (lf 66527500640313) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 1812062219) (lf 44535523139655) (lf 3490145) (lf 1812062219)) (node (lf 15100747921) (lf 66526963769429) (lf 12214255651) (lf 15100747921)) (node (lf 96218744414351) (lf 132506789404841) (lf 136354475212896) (lf 96218744414351)) (node (lf 1581215) (lf 876635) (lf 1581215) (lf 1581215))) (node (node (lf 113811198697611) (lf 62128917192721) (lf 3252619) (lf 113811198697611)) (node (lf 98967590600866) (lf 136904298930377) (lf 117659958689846) (lf 98967590600866)) (node (lf 133602945179827) (lf 129207784521898) (lf 133602945179827) (lf 133602945179827)) (node (lf 1646787) (lf 3547567) (lf 1646787) (lf 1646787))) (node (node (lf 47832447000599) (lf 132506252353681) (lf 131951059927056) (lf 47832447000599)) (node (lf 7046897705) (lf 123160135106764) (lf 131954281152576) (lf 7046897705)) (node (lf 1396146124410372118) (lf 1990771) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 118211393151111) (lf 3359023) (lf 118211393151111) (lf 118211393151111)))) (node (node (node (lf 1597587) (lf 129206509461643) (lf 3342661) (lf 1597587)) (node (lf 1302679) (lf 119311441748119) (lf 136349911810076) (lf 1302679)) (node (lf 15906218155) (lf 1612345848116068390) (lf 136353804124246) (lf 15906218155)) (node (lf 106115288604825) (lf 1693419987324829752) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 13624270987) (lf 114912858300615) (lf 3342691) (lf 13624270987)) (node (lf 417827) (lf 66526963769369) (lf 13825064995) (lf 417827)) (node (lf 35737416622121) (lf 136905372803241) (lf 1015909) (lf 35737416622121)) (node (lf 1433759) (lf 8389566525) (lf 1433759) (lf 1433759))) (node (node (lf 1812111379) (lf 123709085573321) (lf 3187075) (lf 1812111379)) (node (lf 56628540203047) (lf 6241869899) (lf 131953610063926) (lf 56628540203047)) (node (lf 3825639475) (lf 130307900154029) (lf 3825639475) (lf 3825639475)) (node (lf 1745097) (lf 3359007) (lf 1745097) (lf 1745097))) (node (node (lf 118207768879251) (lf 133605092909203) (lf 10200834072) (lf 118207768879251)) (node (lf 12416589993) (lf 193520556802136) (lf 1597530) (lf 12416589993)) (node (lf 12282388631) (lf 133605898215603) (lf 12282388631) (lf 12282388631)) (node (lf 8486430125394151096454) (lf 3522863) (lf 8486430125394151096454) (lf 8486430125394151096454)))) (node (node (node (lf 11208302727) (lf 7315628109) (lf 3539279) (lf 11208302727)) (node (lf 15100797085) (lf 118761685827734) (lf 113260301500446) (lf 15100797085)) (node (lf 1433647) (lf 127008761233574) (lf 15435874394) (lf 1433647)) (node (lf 12550824107) (lf 136905573990584) (lf 12550824107) (lf 12550824107))) (node (node (lf 43433863553039) (lf 113813011087502) (lf 3309929) (lf 43433863553039)) (node (lf 1466531) (lf 123709622509769) (lf 1015843) (lf 1466531)) (node (lf 62126769446929) (lf 1117024664621220008) (lf 15704490090) (lf 62126769446929)) (node (lf 1581233) (lf 3227907) (lf 1581233) (lf 1581233))) (node (node (lf 5570453523) (lf 123709085573265) (lf 86871082516496) (lf 5570453523)) (node (lf 127004935774343) (lf 1810525) (lf 12482986042) (lf 127004935774343)) (node (lf 4094074901) (lf 1657386792527921232) (lf 4094074901) (lf 4094074901)) (node (lf 47834058006599) (lf 3490079) (lf 47834058006599) (lf 47834058006599))) (node (node (lf 7896026205551489900690) (lf 14564368595) (lf 117657945423896) (lf 7896026205551489900690)) (node (lf 1400875) (lf 15101305041) (lf 117661569302606) (lf 1400875)) (node (lf 31339772813337) (lf 133605831098546) (lf 31339772813337) (lf 31339772813337)) (node (lf 7047159881) (lf 3424567) (lf 7047159881) (lf 7047159881))))) (node (node (node (node (lf 1204359) (lf 15638077641) (lf 3375425) (lf 1204359)) (node (lf 12416393367) (lf 16443449557) (lf 131951596797976) (lf 12416393367)) (node (lf 129205167022219) (lf 1053968771877191842) (lf 131955220676686) (lf 129205167022219)) (node (lf 66524279136281) (lf 134706483601589) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 13355901063) (lf 14832771277) (lf 3318163) (lf 13355901063)) (node (lf 12953297049) (lf 66526963769431) (lf 131951999451166) (lf 12953297049)) (node (lf 97318524510375) (lf 108807751488355205353373736) (lf 1015898) (lf 97318524510375)) (node (lf 68723839311901) (lf 1024091) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 113809185431691) (lf 53331750412305) (lf 3506545) (lf 113809185431691)) (node (lf 1417385) (lf 136903762043033) (lf 11677958190) (lf 1417385)) (node (lf 7084346957107568115856) (lf 129758144512170) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1728707) (lf 3449251) (lf 1728707) (lf 1728707))) (node (node (lf 17044108140563) (lf 132506252353737) (lf 9664413712) (lf 17044108140563)) (node (lf 3825541159) (lf 68725987057693) (lf 123158187999296) (lf 3825541159)) (node (lf 1396146674501828646) (lf 132506990739664) (lf 1396146674501828646) (lf 1396146674501828646)) (node (lf 127008023060679) (lf 3326245) (lf 127008023060679) (lf 127008023060679)))) (node (node (node (lf 1335435) (lf 129206509478091) (lf 3522881) (lf 1335435)) (node (lf 157232243359766) (lf 1540279456911376406) (lf 10469720092) (lf 157232243359766)) (node (lf 4094042157) (lf 1892455) (lf 123159664394326) (lf 4094042157)) (node (lf 136901614297257) (lf 1693419988130267224) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 2885902347) (lf 1504246261309063182) (lf 3514795) (lf 2885902347)) (node (lf 15101075601) (lf 53332287332377) (lf 12483584058) (lf 15101075601)) (node (lf 11745419407) (lf 136904835915977) (lf 15033401440) (lf 11745419407)) (node (lf 1532087) (lf 745531) (lf 1532087) (lf 1532087))) (node (node (lf 113810124955783) (lf 123709085573325) (lf 3424633) (lf 113810124955783)) (node (lf 1368103) (lf 136904298930329) (lf 12214550582) (lf 1368103)) (node (lf 133603213615283) (lf 1941613) (lf 133603213615283) (lf 133603213615283)) (node (lf 1679555) (lf 3424537) (lf 1679555) (lf 1679555))) (node (node (lf 30238650327059) (lf 1728595) (lf 136349106503696) (lf 30238650327059)) (node (lf 11879653543) (lf 123160135106716) (lf 136352327729216) (lf 11879653543)) (node (lf 12416639155) (lf 7852679219) (lf 12416639155) (lf 12416639155)) (node (lf 127007486173319) (lf 3440943) (lf 127007486173319) (lf 127007486173319)))) (node (node (node (lf 873787397950750854) (lf 927853687049044106) (lf 3359055) (lf 873787397950750854)) (node (lf 1302671) (lf 118211661586583) (lf 10469998620) (lf 1302671)) (node (lf 15906250925) (lf 1612345298024710182) (lf 14362312790) (lf 15906250925)) (node (lf 136902151184537) (lf 136905641238745) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 13624500363) (lf 114363102478534) (lf 3359079) (lf 13624500363)) (node (lf 811043) (lf 123709622509781) (lf 737315) (lf 811043)) (node (lf 35737416622097) (lf 132506789159081) (lf 131956831289446) (lf 35737416622097)) (node (lf 175926223011896) (lf 8389500989) (lf 175926223011896) (lf 175926223011896))) (node (node (lf 1812127763) (lf 132505178595529) (lf 3416479) (lf 1812127763)) (node (lf 56628003266567) (lf 6241869851) (lf 136351656640566) (lf 56628003266567)) (node (lf 4094074931) (lf 132507057627309) (lf 4094074931) (lf 4094074931)) (node (lf 1745101) (lf 3408159) (lf 1745101) (lf 1745101))) (node (node (lf 118207768879239) (lf 963886882651390098) (lf 100065759117336) (lf 118207768879239)) (node (lf 15637815465) (lf 193520556802128) (lf 15705071722) (lf 15637815465)) (node (lf 100617327796375) (lf 134156727894226) (lf 100617327796375) (lf 100617327796375)) (node (lf 8486466154191170060422) (lf 3277107) (lf 8486466154191170060422) (lf 8486466154191170060422)))) (node (node (node (lf 10134610055) (lf 14027432139) (lf 3359063) (lf 10134610055)) (node (lf 15100797081) (lf 118211594469526) (lf 117658348077086) (lf 15100797081)) (node (lf 1360113478899417126) (lf 1908841) (lf 15704342618) (lf 1360113478899417126)) (node (lf 12550824091) (lf 1121530463204868280) (lf 12550824091) (lf 12550824091))) (node (node (lf 25840603750411) (lf 1712209) (lf 3342697) (lf 25840603750411)) (node (lf 1859747) (lf 136904298930391) (lf 1335420) (lf 1859747)) (node (lf 132504104607917) (lf 1925227) (lf 16107143280) (lf 132504104607917)) (node (lf 12953526449) (lf 3285391) (lf 12953526449) (lf 12953526449))) (node (node (lf 12013723795) (lf 132505178595473) (lf 95667175669776) (lf 12013723795)) (node (lf 127005338427527) (lf 68725987057755) (lf 12483264570) (lf 127005338427527)) (node (lf 7852171285) (lf 1657386792527921200) (lf 7852171285) (lf 7852171285)) (node (lf 56630687948871) (lf 3522847) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 7896026205551489900678) (lf 14832804051) (lf 10201284632) (lf 7896026205551489900678)) (node (lf 90068884532266470469812234) (lf 123709823844560) (lf 13825163342) (lf 90068884532266470469812234)) (node (lf 35737953558569) (lf 2007157) (lf 35737953558569) (lf 35737953558569)) (node (lf 14027399367) (lf 3473719) (lf 14027399367) (lf 14027399367))))))
set_option maxRecDepth 65536 in
private def p2576215 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130609d813d0981 0x130422f813908c5 0x130610281d888bf 0x151611e81ff0471) (w 0x101c2a3c45907a9 0x152e22883ee8a93 0xcc028454d8872 0x154612982388a9f)) (q (w 0xf62207c3cd081d 0x10322a9c43908a2 0x15561ee81bb0796 0x10242abc451089d) (w 0x156e18283188ab3 0xfb2162c2c503b1 0x114421543ed88b2 0x151c214442b889e))) (q (q (w 0x10a22aec093089f 0x113c17c455f88b2 0x158e079833c8ac3 0x13022b2c01f0475) (w 0x159e11d84c1843e 0x7622b4c4590881 0x762129c25304b2 0xf341ef42118422)) (q (w 0x15ae1b8834484b3 0xf6a2b6c1390375 0xa722b7c3f1088a 0x159c11e457180ee) (w 0x2f40a880168acf 0x15d60c181668ae7 0x24a2bbc56f0121 0x5840a9457980d2)))) (q (q (q (w 0xf241f881228af7 0x15fe04983db0afb 0x24a2c0c2c70741 0x10b22a4c1b90a92) (w 0x16162068583885e 0x106a20cc4450831 0xff220dc3f3085e 0xe9c26f43c7878e)) (q (w 0x12e400b444589ba 0x13ec00b44b989ea 0x12bc00b44df897e 0xaec16244af89b6) (w 0x136e2c281b8858b 0x102a1f8c3c907e1 0x93c0ec457d8afa 0xfee22c83fa849f))) (q (q (w 0x101a2acc5590725 0x16260b5858787f6 0xf740b583cb0801 0x108622884208b17) (w 0x116420f458d87b2 0xd8c2b483d48b1f 0x15a61e383d887ab 0x16461b183cd0891)) (q (w 0x10a21e6c3cd07e9 0xf2c1ee458f8b1e 0x52c1df83f68797 0x12fc06643bf87ca) (w 0x3041e283e687bb 0x70c0e3829e878b 0x40e081834887cb 0x6e21f3c305068d))))) (q (q (q (q (w 0x116420b43f78afa 0x109622b8424882f 0x144222bc41907b5 0xff225fc5130652) (w 0xd402843fd8a96 0x7da288c23b046e 0x155404945138386 0x15561e484428a97)) (q (w 0x44e08981190691 0x8ea2c9c22906b1 0x4dc0dd459583de 0x166607a81468b2f) (w 0x166e26780d50a39 0xeea1fec3fd0249 0x30400183e108aa 0x167618f83908777))) (q (q (w 0x8ea2cfc2b50725 0x60c24445a1804e 0x95c0ec45a38302 0x167e0c3859e8b4b) (w 0xd322d3c0d5062d 0x102a2d4c033006a 0xf260dd84430792 0x59a221c58702d1)) (q (w 0x96c17f45ab81aa 0x131409b846c8b5b 0x13ba262c11d0272 0x78c11d4187830e) (w 0x16c60f0829c8b5f 0x8f221cc4510871 0x78411b45b383d6 0xda407b833a8b6b)))) (q (q (q (w 0xaf40ec45b786ce 0x7b414f42bd856e 0xb3616681d88b73 0xce22ddc27f03b1) (w 0x16f61cc839d01f2 0xfd2127c255049d 0x99c0ec42558b22 0xfd6180837884cf)) (q (w 0xbc226dc4db05e9 0x111a177c2ef03ae 0xb142b842f1885e 0xa261448376885f) (w 0x3e61cc80f90739 0xdbc1dfc3bf0181 0x1634146415982b2 0x113c17a436f811e))) (q (q (w 0x23a227c08f088f 0xc141bb457180d6 0x5a42b480928b23 0x17060d381b68b7f) (w 0xbe22acc559036d 0x170e147858f8b1e 0x99a164c2c90599 0x7ac14f426784c2)) (q (w 0xbc6178842c859b 0xa32216c3a7098d 0xf7c20f808f05b2 0x10c4214841108b2) (w 0xa342c6809285b3 0x107e196831a87bf 0x90c17c40db81b6 0x10b621684c288b3)))))) (q (q (q (q (q (w 0x107a20ac4150395 0x107e066835901ba 0x66a263c0290635 0x1cc0494087810e) (w 0x10c420785c08b8b 0x100e20884028b83 0x171e14c80270535 0x172611c8023046d)) (q (w 0xa622e0c5c105e9 0xbda2e3c5c703ea 0x17240fb45cb848a 0x9141b041f7846e) (w 0x173615f85bc8b93 0x23a2e7c2bf05fd 0x8a417f45d180e6 0x109c22545d38456))) (q (q (w 0xe060e583810826 0xc4618083210621 0xcc418d80f10741 0x5be0b7837881e3) (w 0x5361c2814d06f1 0xc6418d802903e5 0xc642b1831c8897 0x7de10781f68ac7)) (q (w 0xe220e5c4130395 0x104e1bb837d02c6 0x8ba2eac2bf0b8d 0xb2c1ce42d585aa) (w 0x176615b85c68baf 0xd1c1a28037042d 0x10de2af84368bb7 0xd9a2afc1eb0531)))) (q (q (q (w 0x6040dd45dd8652 0xc1e05f83068bbf 0x392071c0b901c5 0x71c13b40e58172) (w 0x7ce0e181f284ef 0x85a084c0bb0211 0x70c0fa4217838a 0x54e05e815283eb)) (q (w 0x130210cc1c50431 0x2f42bd44c1838a 0x3fe05980fe8af7 0xc9a192c30b0649) (w 0x2d40a543278616 0xc0e05b83028297 0x107a0acc30d02b1 0xf04001430d8012))) (q (q (w 0xf0e1e180028783 0x302001c3bd0005 0xf8c06043bd87c2 0xf3e22883ce8183) (w 0x10ca1e8c41107a1 0x11541f443e188aa 0xe226800287c7 0xf02060c44d0181)) (q (w 0x109c0e543c1884e 0xf0e20283c28397 0x5a05cc0b9002d 0x2fc00b40c5818a) (w 0x2ee05d8016817f 0x5a05ec0bd002d 0x2406640178186 0x3e00780cc8013))))) (q (q (q (q (w 0x332009c0130199 0x70418140c38966 0x72418340cd8612 0x2fe0e480be8383) (w 0x54a0acc0b502b1 0x42418e80cb01c2 0x2f40ce827703e2 0x7c413b430380c6)) (q (w 0x2f2183c063017a 0xde2184c00f0012 0xda21f4c27700c6 0xf041fc44058456) (w 0xa2613f82888783 0xfe61bc828106f9 0xd820d2c1a50789 0x5241fa44118aaa))) (q (q (w 0xd3408a835887eb 0x109e032829c883f 0xc620e5c1cb0879 0xc14209443383ce) (w 0x11361828344887b 0xa62228c3c5087d 0x161417a445583ce 0x17861da81b68967)) (q (w 0xc6a2c7c58f0519 0x176a2f1c31d0406 0x176e182844d0442 0x38a2f2c1f10539) (w 0x179e18d83190052 0xc6c07883a102e6 0xd44132836682e7 0x17ae1a883448bd3)))) (q (q (q (w 0x7622f6c33303b1 0xc62161c2c30572 0xcbc21945ef865e 0xc64100844a8867) (w 0xb4416581d88897 0xb462dd85c68597 0x51a2f8c35106cd 0x99c2f845f38222)) (q (w 0x17d6034808e8be3 0x10ca1f4c3e906ed 0xc140b945f7860a 0xf861f083bc82e7) (w 0x7622fcc1eb0631 0x45408445fb841e 0x7b42b2829c8bfb 0x17fe01982388acb))) (q (q (w 0x17aa300c215069a 0x10ac17a45eb841e 0x180e01080e28857 0xdda302c2150471) (w 0x182613886078706 0x7642a8c20f0aa1 0x183610782368c17 0x16d22d2c2510b49)) (q (w 0xca40b945b584ae 0x7de0e981f682e7 0x157a2ddc2210b75 0x183e0f5829d00c2) (w 0x184619881990741 0x7622f7c1e30bdd 0xbc41b146138452 0x7960f2823a8c2b))))))) (q (q (q (q (q (q (w 0x2e22b1c3050ac5 0x133a30bc02500c2 0xb0414e4619874e 0x186630c84d88c37) (w 0x170230ec3a709b1 0x62c26b42e785ce 0x187e182834c8b83 0x7b414e827d0acd)) (q (w 0x4d41de45b98b72 0xba40ec43bd8266 0x9f41bb462185d6 0x188e1828287850e) (w 0x9da312c04d0479 0x8a41a4427d84fa 0x36418d462783b2 0x1134182841e81b3))) (q (q (w 0x18a610581d8883f 0x18ae0a7838506f1 0x8ea316c0890121 0xc4a317c1ed0092) (w 0x185c14e46318872 0x95409146178532 0x16262c481ba84ab 0xddc319c16302a5)) (q (w 0x8040fa463586fa 0xeea0fac29f0536 0x6042c4429f821a 0xc7407980e28b13) (w 0x17f41a246378632 0x7ac18e45fd869a 0x18ee0ed83168c73 0xeea31ec1eb0c6d)))) (q (q (q (w 0x177a069c0d701a6 0x80c14e40d78272 0x8c18e45df8416 0x79c14e40218042) (w 0x14a606a85288047 0xd9a289c2030a25 0x18a41cd463f8666 0xdac1ac46298af6)) (q (w 0xe6c0cd80c701ea 0xb2c0ec84c10416 0x18ac0d48347069a 0x18c0e38629033a) (w 0x3d6143837906ee 0x66e1a382230699 0x180431b829303e5 0xc72082c005020a))) (q (q (w 0x71c05d80df060e 0x6740a980cb0212 0xd4419c810500c6 0x54c06481d30452) (w 0x416031819b033a 0x4ac1b4831d0671 0xfa408482930252 0x4141a28213043e)) (q (w 0x15ec06480cb0736 0x74c0cd819d02a6 0xde41bb806301ea 0x11422e40f5850e) (w 0xec2324105807a 0x13c2082c105093a 0x14620a9c4e5074e 0x13fa183c52f074e))))) (q (q (q (q (w 0x8c219cc50b074e 0x9241b1439b83be 0x14fc1d38520893b 0x14a629484d08983) (w 0x14ea314c0d50b11 0xd1a320c51d074e 0x1744253464386a6 0x59a25fc4d5097e)) (q (w 0x12fe26a84bf0ad2 0x59c1ff855506b9 0x33c25f81678c32 0x7bc11d831d047e) (w 0x52410a80bd0042 0x18da1aec30f063e 0x12fe10b800503e6 0x148425380890925))) (q (q (w 0xc7c0a4835d02ce 0x33c010823b047e 0x85405e81ef063a 0x6c40cf808d097e) (w 0x182414482830366 0x190c0bc85bd03b2 0x4641a7834d0336 0x15ec08083470236)) (q (w 0x3e41ce81610612 0x71c03180f50732 0x16fa046c37906ee 0xe9c250411980e6) (w 0x21c2ef411b8956 0x2340ea83e90352 0x3e41ce81610af6 0xddc03180f50732)))) (q (q (q (w 0x81c1cf406386f2 0x11424d4087840a 0x10ac1c9408d89c2 0x3e62f181f281eb) (w 0x138a0b0c3050639 0xc6a0b3c4eb03be 0x934283419f860a 0x177c19d4205848e)) (q (w 0xa0e133836a849b 0xbca0fac27503e9 0x76219dc1d303aa 0xbfa131c26304d2) (w 0xd7a134c2870512 0x99c17f435d8642 0x9ae13581d8873f 0x5be182816f00c5))) (q (q (w 0x156a215c2df0941 0x9da100c20b0402 0x48a105c1f3000e 0xcac0ec441b8836) (w 0xcbc0ec432b86a2 0x12fe103833c8927 0x138e15382ab0901 0x138c24482a90a59)) (q (w 0x143c15a847c89c7 0x13f2271c4e30a2a 0x412287c47b0552 0x18ca082c25b04da) (w 0xa6c1bb805f02ea 0x17e1fc828704e2 0x16ea0bac0450995 0x4c184426d838e)))))) (q (q (q (q (q (w 0x95e12b863e8613 0x16e2217c00b085d 0x2c406945158016 0x1f4003807e81a7) (w 0xd1c01b821680fb 0x30c184407f868a 0xfe41c483788613 0xc1426381f28af7)) (q (w 0x91c23844c78ab6 0x178c19e45b98a16 0xc842a145bb8636 0x44408445df8a76) (w 0x18261f3844d006e 0x1402192c4510649 0xd62228c4690492 0xc721a3c3470336))) (q (q (w 0xbac15e40f981f2 0x3c00980be8c67 0x4c05c46458012 0x117609d845c8c8f) (w 0x6360c6818f0c89 0x63e00980090175 0x192628280d50995 0xc4a325c54d0245)) (q (w 0x72c193454d8a9a 0x1cc034847c8397 0x11dc03584cc88fb 0x3542bf447d88fa) (w 0x135c06a8538899b 0x172c022855c8a73 0x8ce02282328abb 0xfd2326c07302d5)))) (q (q (q (w 0xe442ba831306fe 0xfd62ab83c70872 0x47a1e4c3c90939 0x4e40dc457581fa) (w 0x194602285008c9f 0x24a329c0450afd 0xec2a54655808a 0x117c2764657826e)) (q (w 0x744209445f898a 0x35a262c1c9038e 0x1432221c1810886 0x692286c517074e) (w 0xb8c20a41a38346 0xac422c41a585ca 0xd4410783488563 0x4f609e849c85c7))) (q (q (w 0x11661be83f904ed 0xbfa2cec37f0b39 0xccc1414659849e 0xc5c0fc83268cb7) (w 0x127a0fcc0cd0626 0x15bc090431388fa 0x3e618280f8864f 0x45e08881170691)) (q (w 0xda41b583570bd9 0x996132826a86af 0xcdc0ec426b86ae 0xe9c1d2851e866f) (w 0xe960c181b686af 0x127e2a183a70a49 0xe8e1d383a30a45 0xe8c29383ab0a81))))) (q (q (q (q (w 0x52e1e0814a8747 0xeae2a182df0a49 0x111a1e0c3b30ab1 0xe9c233444785be) (w 0x15a4326451f88e2 0xc1e9808a8a47 0x24c2b781248007 0xf4e01d857e8117)) (q (w 0x1640a54541826e 0xb4c1b74059816a 0xb4e1aa83488297 0x169a1aac1a70919) (w 0xdd4031436f83be 0x90c2e1437386e6 0xb4a0eec1dd054a 0x91423642d38202))) (q (q (w 0x113a102c20508ca 0xeb4293444f8112 0xdaa1abc3570a7a 0x11b612f8335028a) (w 0x11da0bac1750931 0x11e2246c5a30b82 0x11ca0c3c5a3030e 0x1b6145847d00da)) (q (w 0xa2e23f83a70915 0x195229ec1010c85 0x3c0c7455980d6 0x7142fd418f8186) (w 0xb842274569868a 0x11bc0c1846085c3 0x11be09c85c8889f 0xbc623782f10b95)))) (q (q (q (w 0x11be12286150b95 0x15be23882df08cd 0x15b2215c42b0955 0xb522c2c5cb0b0a) (w 0x4dc28f42d5883a 0xb5616a82f68b47 0xea61d783a90a4d 0x192c18a4445888a)) (q (w 0x35420d839a8b83 0x17602e81588837 0x5660e481c30631 0x52a18cc5870c99) (w 0xc640dd414b85ae 0xf061dc83c08633 0x52e16c814b05e9 0x5b216cc1630611))) (q (q (w 0xe141ce43fd87fa 0x14222e1c1930b0f 0x63a284c4cb0306 0x18b207bc0f70222) (w 0x4c22c45c9808a 0x117425345ed8612 0xf3412c81230122 0x1856184845888bb)) (q (w 0x1ae03582a90295 0x52e00986450c29 0x4c00780090971 0x18560ef85368027) (w 0x172624b85c90a15 0xf627f803d08cd 0x119c01e813b0245 0x1ac272403d8a42)))))))) (q (q (q (q (q (q (q (w 0x192e0f5829c8c5b 0x191a32ec1070699 0x30e00780c30012 0x16cc2b3c1c50acd) (w 0x159c11e45b383d6 0x191e22083628acf 0x117a2bbc5770241 0x594036445f823a)) (q (w 0x7de0e781f680db 0x196a192c30b0649 0x71c181465b83aa 0x17c60e785f08607) (w 0x9aa0e6c1cd0cb5 0x91c117426b8282 0x196e08a818e848f 0x145e29782a70a2d))) (q (q (w 0x197e260813b0a3d 0x762213c1db084d 0x2ec1a3445588aa 0x19860d78444868f) (w 0xece1da83b309b5 0x17fa26dc0470c09 0x2f42bd4037806e 0x138205ec0bf018a)) (q (w 0x169411b416782ce 0x17fe12f84da8af7 0x8ea302c28905d9 0xe0c2e64035806a) (w 0x71c0e182988b9b 0x15b409c857c8cc7 0x185c05f86388ccb 0x492307c1eb0c1e)))) (q (q (q (w 0x1b41894667879a 0xc4e15f866280db 0x5e05f8017068d 0xa621a3c3290895) (w 0x5431a41ff83fe 0x2ea334c1c9038e 0x61c2644107820e 0x13ac26684c8830f)) (q (w 0xbca335c49b011a 0x176c182822b0512 0xda419a85f28cdb 0x8842f885b70692) (w 0xbcc17e80a10ba6 0xcec33685c704fe 0xbb20d6c1ad036a 0x18120dac1d303aa))) (q (q (w 0xbf62ed83050456 0x16da202c2270809 0x19122dbc2270456 0x50c09f81bf0b0e) (w 0x4fe1158405068a 0xba417584930731 0x6fe2c185ca8287 0x10ba1ccc0690ab9)) (q (w 0x162c04741e983d2 0x8b611683108abb 0x178c14e80250c6d 0xbb2188c30503ce) (w 0x73c0e884c50626 0x7461aa850a839f 0xaf62db82bd05a1 0xf22168c27f0bb1))))) (q (q (q (q (w 0x284245851f0316 0x8b41b1409f813e 0x10e42aa834b05b6 0xf641ed80fd084a) (w 0x1142e4857707ae 0x4e404f811b0112 0x150c278853b0bbe 0xe9c260850b092e)) (q (w 0xb7417d85c704de 0x1114081842d057a 0xb44179822b0442 0xcec17783570cda) (w 0x2b40c5847e813f 0x4f41d884670722 0x102c2ab855506ba 0x4e4190864f0812))) (q (q (w 0x8ac1108103085a 0xb4428e852105e6 0x69c1ab866d057a 0x1374292848f09ca) (w 0xea404f84ff0a4e 0xbba04fc2ef0676 0x17d2050c09f0146 0x125425484d70112)) (q (w 0x112424e40a38912 0x2bc28f865f08ba 0x11404480d50982 0x125c29d85df09b2) (w 0xe9c260811b0a16 0x1114081842d0142 0xb4417982210456 0xbbc19d82bd0356)))) (q (q (q (w 0x2861ab866d013e 0xfb4124813b0c8d 0x148427f803d08ce 0xc8421680d5015e) (w 0x147429084cf0206 0x88405084dd0a4a 0xb4417981ab0456 0x27c1ab866d057a)) (q (w 0xf6177833b0752 0x27e243818109a9 0x12ac02280890aed 0x2861d3850b092e) (w 0x69c02280d507ed 0x139428e84a1099e 0x28427f8527091e 0x4a41ce842d031a))) (q (q (w 0x3f41b88131022e 0x4fc1a48345080a 0x8ac2ea826d035a 0xd5c33682d105e6) (w 0xbbc01e82bf0676 0x11ac06a84608143 0x2842b585bc815f 0xb4413682f30456)) (q (w 0xafc1ab866d0baa 0xf619d82ef007a 0x11541b884330c41 0xba417582bf0286) (w 0x7c406f831c8143 0x4a625980d6822f 0x40a09ec0690ca9 0x1112081c22b0442)))))) (q (q (q (q (q (w 0x1a4329413f8362 0x12ac245813701aa 0x142c278853b09b2 0x2a405583a70a3e) (w 0x6a40d98311085a 0xd5c0d786330c42 0x50e01e813f088a 0x171a0c6c18307e9)) (q (w 0xbb20d5c27f050a 0xbf40da81ab0b6e 0x11ba0d6c3570286 0x13c429781390bbe) (w 0xb741d384c10a16 0x50c0d6835705fa 0x122a116c13f085a 0x13642558399014e))) (q (q (w 0xe9c260850b0a5e 0x10b40a181ad05ba 0x4fc01e822d0136 0x166204dc445035e) (w 0x7341d080ab06a6 0x29e13383330c7e 0x10141a481310ae9 0x15340d6c2210456)) (q (w 0xe9c29d84d901aa 0xd9c1a2831f0602 0x10b4110822b044e 0x13520e6c2ed0206) (w 0x16f2116c53701aa 0xfca124c5c706e2 0xd2c07e811f037e 0x6fe09c850b0492)))) (q (q (q (w 0x6fa124c1810b09 0x354124848b058e 0x13c429d852f09b2 0x7341d384c10a16) (w 0x884115809b05ba 0xbb42228103085a 0x50c0da82fd0356 0x6a4222409b86ae)) (q (w 0x162204dc09b0287 0x198404d41bf80d2 0x119c03486568137 0x2a405584a108fe) (w 0xf40d884c3013a 0x13940c183a909ba 0x14820e6c09b099e 0x40c2db84c30b0a))) (q (q (w 0x13fc16e81ab05da 0x6d427283a909ba 0x26c28c835705fa 0x133c2728183039a) (w 0x13740d4809b0a4a 0x11fa0e6c09b0752 0xfb420380a901ae 0x128409c80450246)) (q (w 0x29c06a809d0a42 0x18840d8851d0986 0xf417482bf0142 0xea426e84ff06ae) (w 0x26c27281cd099e 0xc0418f8630813b 0x6b41a2836707de 0x286110822b044e))))) (q (q (q (q (w 0x11417883b707ed 0x92423f80990942 0x148204cc4e50272 0x130c06a80990142) (w 0x26626e82dd0206 0x147404c81ab05d9 0x2740da82fd0a32 0x149c27f8357007a)) (q (w 0x6a404d84cf0752 0x6bc1d4809b09ba 0xf604d83a909ba 0x102204cc58b0ca9) (w 0x1a404c409b879e 0x73c01e409d81aa 0x11f40368498807b 0xfa41c285ec80db))) (q (q (w 0x29e2c682908143 0x35e130836500fd 0x1052081c4270461 0x8ea0d5c2af0566) (w 0x8741b04047808e 0x92c214844105ee 0x6d61938092835b 0x26e2b6809b0105)) (q (w 0xbc00d80e7053d 0x244091812100ae 0x56c12c83cd0126 0xbe07683248037) (w 0x103c0dd801b0371 0x20c02a808e8037 0x6c4216405580ce 0x57c125838080af)))) (q (q (q (w 0xbd419183b304f6 0x160c1ca839305f2 0x26c204840d0aae 0x19e09c818b0ada) (w 0x16940ec85dd03ed 0xca40ac409184ae 0x39e24681868137 0x1fa090c33306d5)) (q (w 0x13820afc345043e 0x97c1b441878a12 0x6e616f82f48317 0x6da0e6c139037d) (w 0xa9420a41cf8346 0x5741dd41f78546 0x20c0758019021e 0x24c04281bb00aa))) (q (q (w 0xd440484019836e 0x604034854a8107 0x24612985ae810b 0x4dc01d857d0b2d) (w 0x1cc05385c481d7 0x43e21584a2814f 0x57632a84570465 0x6ee10284510a55)) (q (w 0x8f20fdc1fb005d 0x8ea102c1c3038a 0xbd210ec23d043e 0x11400d4227854e) (w 0x92633186168463 0x171a0f4c1d303d1 0x564225424b8cc6 0x95e0ea85cc82b3))))))) (q (q (q (q (q (q (w 0x19a048c1d50121 0x26c1a34067856a 0x35e12d80d684cf 0x176146805d0725) (w 0x13da07ac2a701e9 0x18ba12dc4f5075a 0x16cc124426d84a6 0x18e401081eb000a)) (q (w 0x184c11c427b8c7a 0x77c0ae427f8a8a 0xa7e1ac807e850b 0x57c1b480f706cd) (w 0x133a07bc19b06a2 0x1362151c47f00d2 0xa8c1d3848b00d2 0x9d40a8837c854b))) (q (q (w 0xabe0aa805882a3 0x141a159c6510945 0x166a15ac4a7008a 0xaf632080d50c3a) (w 0xd32168c65500ad 0x141a16dc3450cb6 0x91427042dd8c2a 0xb241d042df89da)) (q (w 0xe140a680628593 0x692174c2db029b 0x69617a82f90486 0x7842d280350b69) (w 0x90e1b683a2806b 0x20a0fac00703e9 0x1694090408383ae 0xaec14d412183b2)))) (q (q (q (w 0x9242f142bb84e2 0x92618281e70402 0x1892175c0fd0ccd 0xbb630781eb042a) (w 0x806311820103b1 0xbbe09b803b0035 0x69e29d81a70921 0x17f20b0c1610745)) (q (w 0x7c2d042f1841e 0x85401b834885e7 0x53e0a783a2806f 0x178217cc25f05e5) (w 0x3d417a8431081e 0x8fc2e781ba81eb 0x180c01285148377 0x76217dc6390c7a))) (q (q (w 0x9c412542fd843a 0x92a188c1d50572 0x1e416641ff83fe 0x13c02580bf04ea) (w 0x7ac17e404b8b66 0x77c153828e809f 0x7f41c681ca80f3 0x9c40ff40bf81da)) (q (w 0x3b62d682ff073e 0xe8a01ac1d50069 0x3a4091419f833e 0xf641e380d10c9a) (w 0xa2a068c3db07e2 0x4ec26640e980d2 0x48e01d853f0a76 0xe8a044c0890ab9))))) (q (q (q (q (w 0x9bc18081cb86fa 0x7fe2ed83a283fb 0x131a0fac1f50745 0xff2125c30501ae) (w 0x2d605980b50162 0xb3621e83870b21 0x53217ec3e70745 0xde41d1414d860a)) (q (w 0xc761bb83a28627 0xe8a191c37b0745 0x15cc1d14305860a 0xc9e1ba83a2864b) (w 0xe8a19dc3710745 0x9cc1d1427184e2 0x9d613a83a284e7 0xe8a1a2c3830745))) (q (q (w 0x10f41d143478826 0xd562ad83a28697 0xe8a144c2890745 0x17dc1d1435d87f2) (w 0x5ce0b983a286c7 0xe8a1b2c44d0745 0x158c1d1436787d2 0xa1e14383a286db)) (q (w 0xe8a1b8c6230745 0x107c1d1406380c6 0xdde31583a286eb 0xe8a0b7c16f0745) (w 0x131c1d1426984d2 0x17e02f83a286f3 0xe8a1bdc6350745 0x11641d1437d8c12)))) (q (q (q (w 0xe0e30f83a28703 0xe8a12bc2570745 0xf41d140bd817a 0x6360c683a2807b) (w 0xe8a1c2c6690745 0x52c1d1437386e6 0x28605083a28297 0xe8a1c3c6070745)) (q (w 0xba41d1415182a2 0x92612483a285d3 0xe8a100c2010745 0xaec1d1404b8096) (w 0xc4618883a28577 0xe8a07cc0f90745 0x170c1d140ed81da 0x92e12583a2871b))) (q (q (w 0xe8a166c2cd0745 0x113c231414d829a 0xd840fd835e872b 0x1564154856083f7) (w 0xd7e0d885e68553 0x6460c88195001d 0x14b20cac50f0a01 0x5ac26b43618756)) (q (w 0xe462ab83c70722 0xd601a82110af5 0x150a091c12308e1 0xa9c2c742118a2e) (w 0x4ee09d83d28733 0x1112091c12309b1 0x15bc17b405780ae 0x6a40a9439f88d2)))))) (q (q (q (q (q (w 0x10b415e83d3026e 0x584222851f0362 0x204013802500ca 0x8f21d1c0610cc2) (w 0x7c01380050432 0xeac1d1811a8757 0x9dc0eb86610102 0xe6428c43a380c2)) (q (w 0x29424b43998a4a 0xe641d3821105c2 0x16f4183850d00ca 0x8fc10c81610236) (w 0x1413782f3047a 0x75400f8027004a 0xbe413b828103ae 0x1f41d1827d015a))) (q (q (w 0x7e33080610102 0x11c25c83a709bd 0x1840e3825304da 0x9e00f8271052e) (w 0x11e08981a10889 0x119c290859b0275 0x1044116407d8942 0xe4049857f07b6)) (q (w 0x35419082548103 0x126425284a70952 0x3ea040c0390102 0x204098845f0322) (w 0x7641038047001e 0x39411f834f0452 0x8dc1a48327085a 0xd402680310066)))) (q (q (q (w 0x71c05e82150b52 0xc1431b403184e2 0x824313404785da 0x144288854f042a) (w 0x6c41d784ae8103 0x184026c04d0972 0x2940408030814b 0x9c138806100ca)) (q (w 0xa5414b8077008e 0xc60e38661003e 0x117c0a9854b0235 0x7640438179032e) (w 0xd41a4833b0452 0x14442a782150b52 0x71c138842d00a2 0x194018804d0072))) (q (q (w 0x1dc013829700c2 0x164c1a44031803e 0x85401a8033046e 0x18401880cb018a) (w 0x7c14b807704e2 0x169400b4031838e 0xc411e823b042a 0xa5c03081c700ee)) (q (w 0x48a018c01f04e2 0x19408d807d074e 0x940b08027085a 0x71c13882970b4a) (w 0x1984018807b0aca 0x4fc00f829500c2 0x160200fc09506ae 0x17ac07b4027866a))))) (q (q (q (q (w 0x157c00f864a8063 0x13ca01ac2c30067 0x802023c4f9074e 0xe72026c3050bd6) (w 0x14619981d9068a 0xe82030c34503b1 0xca028c2cb00a2 0xa1c13d4077857e)) (q (w 0x159a03ec3050066 0x2060f58033056e 0x16541278345097d 0xbf40cd8353042e) (w 0x58c0ce830905b6 0x3cc18e81cb06f6 0x2c003800506aa 0x58407083050042))) (q (q (w 0xdcc06b836c810f 0xc140ea835d04d2 0x28c151409586aa 0x155c1c883cb0726) (w 0x46c08f83ef07e6 0x39c0d980ab06fe 0x6f41be81470626 0x3f418181110262)) (q (w 0x66c130832b06d2 0x17940ec836d0542 0x25413b861b0492 0x3cc18f80cf010e) (w 0x94182800b06aa 0x37c2168005000e 0xbfa043c16101c2 0xe5c0ec821f0442)))) (q (q (q (w 0x18c19782e9068a 0xd540798305010e 0x21e0b080e10016 0x76401e820705fd) (w 0xe140cd80810402 0x6c4095812f00be 0xc1431b835502c2 0x9cc1c34081810e)) (q (w 0x8ec12780d7097e 0x28e07980b9042e 0x341bd809504ed 0xe141c1819b0146) (w 0x5840d8812b025e 0x21c182863706aa 0xd2a040c6610102 0x7642f181710592))) (q (q (w 0xd7a043c3050336 0x21c1bd834b01e2 0x85c006838104ee 0x7640f1820303ce) (w 0xc140cd82010706 0xe72043c0810386 0x66c100834502de 0xc1404380810386)) (q (w 0x2e410a8378812b 0x31c2dd833d0052 0xa60e1830506b2 0x16b410b800503e5) (w 0xbf413982710052 0x70c0cd82010706 0x21c14481d50102 0x132a051c095060a))))))))) (q (q (q (q (q (q (q (q (w 0x106411981870b7e 0x46c082809307b6 0x6a40d982ff00ca 0x7cc1bd842d0536) (w 0xc3406d832d01b2 0x76c32185ad05b2 0x8041c1820d05fa 0x75404081c30336)) (q (w 0x21c1ae81490512 0x28c1668305063a 0xd7c1bd40a5812a 0xa6c2dd833d02ee) (w 0x2941ac8029018e 0x66c100838305fa 0xd740ea80810386 0x28c04a8305010e))) (q (q (w 0x85c11a82688053 0x66c1c18029001a 0xa618280870102 0x82a043c24f02bd) (w 0x78c2fd40958526 0xe5c1bc40a38386 0x25418e834b0b9e 0x25617f8081060a)) (q (w 0x28c03f81ff03a6 0x2040e18305010e 0x8d417f408786ca 0x75c143828900fe) (w 0x2041828365010e 0x28e1828268810f 0x28c125819d00bd 0xd7414483750b5a)))) (q (q (q (w 0xc140ea81d7050e 0x17e01480870686 0x76411582290129 0x17c04380810386) (w 0x6bc0068108812b 0x49c16c85e70702 0xdd4141836701de 0x74c2f1820303ce)) (q (w 0xd0c04081c3060a 0x17c0148087022a 0x46c036808a801b 0xe2407882cf012e) (w 0xbc40d780e30192 0x3f4067812d085a 0x764114860103de 0xe418281eb06ce))) (q (q (w 0x70c006809504fe 0xa404383430102 0xcc41c4409780be 0x2842dd40a38192) (w 0x25c1b3831b0146 0x76404a85eb03d6 0x21c08a805f001a 0xc1404081c30052)) (q (w 0xa613185ce801b 0x17e23d857109f9 0x18ba040c20d02b9 0xb4157408784be) (w 0x17442e2816d0c9a 0x25602382590806 0xc140cf859d0625 0x5ac0a480cf06ae))))) (q (q (q (q (w 0x25e1e3855702d2 0xf940ec82010045 0xe3c1b082f48047 0xfbc1f985570b06) (w 0x4c402985a28143 0xc1c0a980a1023e 0xdfc1b2815f044a 0xdb418983510352)) (q (w 0x4040c78377029e 0x92408b842d088a 0xdc42d982a1000a 0x33c1aa831f0042) (w 0x3f40b080dd003a 0xf942f282010336 0x160f8800d060a 0x80401182710535))) (q (q (w 0x544083401d87ca 0x1400e819b088a 0xc8a00ec3e5060a 0x9d414d4021868a) (w 0x582011c075058e 0x16002802503e2 0x1052012c0470785 0x11c0694053808e)) (q (w 0xe02380028143 0x6a02cc04700b1 0x11c0d5401b808e 0x19e02380668147) (w 0x7da00cc0470031 0x11c11840a5808e 0x31602381a48173 0xbba05fc047017d)))) (q (q (q (w 0xc2c05f4047808e 0xd24175843a817f 0x31e18081c1062e 0x13ea064c64505b5) (w 0x2ee05d84b9074e 0x179a065c01b0861 0x94c11c40d3860a 0x86138802081af)) (q (w 0x7d200fc01f0531 0x5240fe40d980ea 0x36e06a836f02da 0xd32030c20f00c1) (w 0x5600a81c50176 0x2ce05980b10249 0x10d205dc5230b89 0xbda06ec0cd004a))) (q (q (w 0x31206fc24105ca 0x6241e280a38146 0x25c20440e181be 0x14c15680c481c7) (w 0x24a029c0df0562 0x11c20e40c580e2 0x3be0c6840881cb 0x3de16285b103b1)) (q (w 0x1fc07883530185 0xc140cf80310402 0xc604d8329029a 0x24a021c0430189) (w 0x105c21882590206 0xae4027407f8852 0x175a027c2050066 0x2dc06e409b868a)))))) (q (q (q (q (q (w 0x30e06a863a816f 0x5b40b5815500b1 0xb601680d50082 0x784162801f01ed) (w 0xb4049401f83b2 0x16612c8403011e 0x2e00580110029 0x18da008c11d02e5)) (q (w 0x47413d4015823a 0x31608e82fa811f 0x34a03ec11d00f9 0x72400540d3823a) (w 0x37615d801e8017 0x3c207bc1ed085d 0x7ea078c33102b2 0x18417440fb869e))) (q (q (w 0x12c047406180c6 0x12e01a803303ae 0x212047c2c70065 0x122c255821d0072) (w 0x23c025803503d6 0x762025c4fb02ca 0x74c027408f83c6 0x1340084035806a)) (q (w 0x95c01e8028809b 0x13e01e80ec8053 0xda2051c0df0145 0x53c22240df86a2) (w 0x40608084448207 0x3fa083c3250889 0x6cc22240ff8752 0x4460ce84448213)))) (q (q (q (w 0x1112089c3770889 0xea4001411585a6 0x45e32e84448007 0xefa02ec3a900b9) (w 0x14f4222411d8752 0x48e0a88444823f 0x111204ac3a90129 0xea4016412785a2)) (q (w 0x1661d48058805b 0x193404a8043030d 0x16f2021c0730806 0x60c05d4095868a) (w 0x4b612e862e8257 0x4be26c85ab0a75 0xe7a013c199004d 0x8ec11f810504be))) (q (q (w 0xa42082c03900ae 0x94430640db81b6 0x17e407980c48277 0x2ac0e840c58c72) (w 0x4d407081ce827f 0x10a4070c0a30266 0x3fc0924147880e 0x19542c68078824b)) (q (w 0x2841f1812480f3 0x2cc00d8133077a 0x85408b401b879a 0x2ae05581a68143) (w 0xc1400e812300f5 0x10c0ba809280f7 0x76c147842304b2 0x46c07c8015019e))))) (q (q (q (q (w 0x14341218057060a 0x1ee002807a8087 0x1324270809d09d5 0x19240e6409d8936) (w 0x27423c40f9827a 0x11e416f82a8813b 0xa092c4e709c2 0x1ac02f805505ce)) (q (w 0x12d423d81950a16 0x1141598547079e 0x101c204803f0082 0x143409c856d0a96) (w 0x151c0a3400380da 0x14fc26a85c50a96 0x141c24385330976 0x143400182b50a56))) (q (q (w 0x3ec17e400380da 0x3f4086815b0aaa 0x6d42a483db0162 0xc3c02286550ca6) (w 0x132a02ac0570272 0x27a02fc47b0302 0x494001805f00aa 0x1b4286811b00ae)) (q (w 0x99c008405580f6 0xc1402b838b00aa 0xc092401180f6 0x25c1ec40038a1a) (w 0x132427084ef024e 0xcb41bc40558236 0xd1c16681d50012 0x11ea004c305023e)))) (q (q (q (w 0xf4428184b50032 0xfc022840f04b2 0x9bc14683df0846 0x10c00180550012) (w 0x15c00880e709c6 0x1ec036850d0236 0x46071856c8007 0x1992001c00d0005)) (q (w 0x132a00cc045057a 0x151c00c847b01f2 0x27408d856d080e 0x6626080570006) (w 0x15602b82bd0ca5 0xa2c15181810c39 0x130402b813900aa 0x60424c405580be))) (q (q (w 0x640a9805508e6 0xf1405140198006 0x19ac04584290216 0x5f403480d50a8e) (w 0x13ac04e8579030a 0x138423c84f1011a 0x12c427484e70992 0x38429d40558936)) (q (w 0x14a406a84850a62 0x101c022854b0132 0x17e32a85470852 0x134423b80e109b1) (w 0x10a4059805f09a6 0xf6c2a383f1080e 0xa94022854b0caa 0x167c0fc405f80ae))))))) (q (q (q (q (q (q (w 0x68c1da8435087e 0x10ec2298407036e 0x6fc02c83fb026a 0x1414285806902d6) (w 0x140423d84cb0c92 0x90c02f8503096a 0x46c1ad8057067e 0x18640c0828a80bf)) (q (w 0x15400c805f00f7 0x3fa00cc0570006 0x5b41f5811d0002 0x22c08583c70182) (w 0x4f406a866b07b2 0x2740c280e902fa 0x138423c808d09d6 0x126c25884e90992))) (q (q (w 0x2ba000c0570486 0x186404c80d50156 0x195c2a38407036e 0x15602b82a50caa) (w 0x1194203813f036d 0x3a40b5865707f6 0x15c02a84cb0c92 0xcfc00180190002)) (q (w 0xc000807b0236 0x4241ab8661067e 0x74c19883788003 0x44c080829f031e) (w 0xafc0274003860a 0x11e431684e68033 0x135a027c50d0936 0x11dc26a84d100ce)))) (q (q (q (w 0x156121805709a6 0x11dc267806b09a1 0x1a4223809280bf 0x132427384e509e2) (w 0x6e2033c49b08f2 0x11d423f80698196 0x12c04284810906 0xd401c807700ae)) (q (w 0x1362025c0330542 0x134c26784d100d2 0x198402b804b095a 0xa8401a803900ee) (w 0x4a4251404b8066 0x12c2398499021e 0xe415080670272 0x1dc01a80330982))) (q (q (w 0xce000866100ae 0x52401c835d0c15 0x147c09c8443010a 0x15c0c086570982) (w 0x13c02f80358516 0x46c182800d0bde 0x1984019806d0a1a 0xd5a019c3570002)) (q (w 0x402b8033009a 0x4e415e81be8067 0x12e30c80570516 0xcc0a984c10cc2) (w 0x18a4252404f8236 0x4e402584730932 0x17e02b806d0982 0x41c06f80210241))))) (q (q (q (q (w 0x21c12f85ff0262 0x15c15e851f037e 0x15c0c086570cc2 0x18641ab80e90516) (w 0xcc0a9804f0cc2 0x182010c11b0002 0xda411c81d50682 0x97c09880390242)) (q (w 0x147c0df80bb08da 0x15c32b828b057a 0x6041ab80830cc2 0x1b408d850d0516) (w 0x54c01086190cc2 0x43308033009e 0x15c03e83568043 0x12404840338cc2))) (q (q (w 0xd40f1851f002a 0x1984073865700aa 0x3418280570002 0x541ae808e806b) (w 0x1263308057020e 0x58408180f30611 0x1c0f7838106aa 0x47c2f580078092)) (q (w 0x418280a1006a 0x84019806d06ae 0x46c0a980010cc2 0xc0406181048067) (w 0x2f41e581230126 0x21c218843b0802 0x147c02c816b0bfe 0x198402b8641057a)))) (q (q (q (w 0xd602b86570486 0x39c02584c10c32 0x1984010803302a6 0xd5c33082a50002) (w 0x1084155805c8093 0x34429c81330aae 0x46405d854b07b2 0x16c05b404b8b8a)) (q (w 0x8ec0ed82910b4e 0x10401f84230876 0x1642ae825f0072 0x190415e851f0096) (w 0x195c12186610516 0xcfc02f861900ae 0x124036850d0066 0x4330802101ce))) (q (q (w 0x42408d835702a6 0x75404a40018286 0x14ac09c857e8043 0x128c27385290566) (w 0x152c02286488067 0x154c2d3403f8632 0xad416e85370b8a 0x9141ea4041894e)) (q (w 0x5ec1f04049824e 0x194c04c80cd0216 0x1cc2e280d10116 0x141c11685330082) (w 0x129c27682b50976 0x36a020c0570486 0xf64211843b078e 0x13ac0b385c500b2)))))) (q (q (q (q (q (w 0x90c02b808d09c2 0xf0407a404b80e6 0x434017404f854e 0x2d42a481b50836) (w 0x11412281dd0092 0xbe0bd813900e6 0x151c1fd802d0ba1 0xb6039824300ae)) (q (w 0xee40d180a505e9 0xb420381ad0c9e 0x142c2bf80590862 0x19242828503096a) (w 0x4e401f817f005e 0x1cc020804b0066 0xe2c02b833f0486 0x9bc004402d8a1a))) (q (q (w 0x143408d804307be 0x5c10982e88013 0x14091861103b2 0xc1400082c706c6) (w 0x66c24980d2805f 0xbc02b800301e2 0xe1828063068a 0x72c13780a70c31)) (q (w 0x8dc088803903b6 0x88c114819b04fe 0xc2f7856903b2 0x18c1a2802f0a1a) (w 0xb52001c11b060a 0x11412280b900fe 0x14d425e85270a16 0xee41fb402f8272)))) (q (q (q (w 0x91403f82bd0b96 0xbc19c8139008a 0x54c00082c700ae 0xbe08d83070982) (w 0x46c017802d0c31 0x35c28f402d8006 0xbe02b80390076 0xbc2bf84270b81)) (q (w 0x15c15e864100ae 0x130402b81530272 0xc7c000801f041e 0x45406481990b02) (w 0x8400f820f071a 0xc000802d058e 0x794289402f8236 0xb2c0ec823b0742))) (q (q (w 0x147c04d855104a6 0xc641e9803902f2 0xaf426081390afe 0x143403980570002) (w 0xbc08d81530c32 0x5a001c003005a 0xb618280050246 0xce2017c4db002d)) (q (w 0x5408b81db0102 0x1f4002802d00ca 0xb61828057003a 0x15c24f81830021) (w 0x54c016850d00e6 0x130430c80030236 0xb616b82268023 0xaf4320832101dd))))) (q (q (q (q (w 0x15c24f81830ada 0x44260861902a6 0xc2001c6610006 0x91a008c057009a) (w 0x147c1068047083a 0x4041a9826b0692 0x11425b851b0026 0x394117403180ae)) (q (w 0xd242dc851f041a 0xf74080835304d6 0xc41d38535097a 0x15c1838339008a) (w 0xe340088311004e 0xc0a98001058e 0x86c13c80be8063 0xe6c053828f062a))) (q (q (w 0xa1420e84230876 0x16402281df0132 0x1cc15e86410672 0xd6c12180310a1a) (w 0x1864001801100ae 0x3dc10a84b88023 0x4041a982e30692 0x137a009c0010026)) (q (w 0xb8c1a480f7042a 0xe9c1ee810106a6 0xe3401380230026 0x62a009c001058e) (w 0x4c00140278282 0xd4c013851e8063 0x6640c986570296 0x20c039805102f2)))) (q (q (q (w 0x402b80310a1a 0x186400181530022 0x8cc19c40118236 0x33c0b683ff0832) (w 0x3c0a4832d033e 0x45c16681cb041a 0x5405e81db052e 0x74002812300ca)) (q (w 0x16182811f00ae 0xce415380450011 0xc02b8307093e 0x1434039850d0022) (w 0x18640088003000a 0x17ac0508006800b 0xc1408f8005018a 0xcda002c00300ae))) (q (q (w 0x14a003c36b01be 0x2dc0128317086e 0x7a40ed80bd0056 0xcfc16281d9053a) (w 0x2612180010576 0x6c1d28157025d 0xc5c21d840f0806 0x76c05e802b016e)) (q (w 0xb140ec829d03d2 0xaec0c1833f00ae 0x3e29a82430002 0xaec1328145000d) (w 0x147c000809900ca 0x15c15e818301d6 0x12dc28d8008800f 0x9342f4800f074e)))))))) (q (q (q (q (w 0x1940378071000e 0x3ac02280990a3e 0xc1c15e86410672 0x127c0c1800101b2) (w 0x1e419c400780ae 0x1cc183849f0c82 0x54c30c80070a1a 0x44002800300ae)) (q (w 0xe40ed80c6800f 0x17ac2a8813b041e 0x19428f80dd06a2 0x15c0c1803501d6) (w 0x1864320849f0002 0x54c004c057057a 0x1c00880050006 0x10c401685268007))) (q (q (w 0x60c02c855d009e 0x1864121805700e6 0xc1c15e849f0c82 0xc286815300ae) (w 0x198408d8011000a 0x5e418f85808007 0x1140dd866504aa 0x419c8029007a)) (q (w 0x1602b84c10272 0x7c1158037002d 0x1412786590aca 0x416780210046) (w 0x2b428f4005801a 0x14286807307a6 0x415e84c10272 0x62002c00d00ae)))) (q (q (q (w 0x147a003c00d0026 0x143403980ad0a82 0x15c15e8005000e 0x54c30c8001001a) (w 0x11433240058006 0xaf424f83390306 0xb0401e80ed0982 0x4aa003c00100ae)) (q (w 0xaf424f8339008a 0x3402b80070a1a 0x18640a980050006 0x15fc0c18538800f) (w 0x22422d400f8a96 0x4623380af072a 0x4401d8137001d 0x9d403a829a801f))) (q (q (w 0x4b401740118002 0x4160801104ba 0xaf40c186648023 0x4428f803b093e) (w 0x2400680570982 0x140a98007001a 0x2b400740078006 0x1c28680730152)) (w 0x34002800100ae 0x46c30c81530006 0x50c08483570cc2 0x412d800b0003))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2576215 : (runProg 5 (evenMask 217) (s2576215,get4 s2576215 0) p2576215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h80 h95 h109 h114 h123 h125 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576215 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u98 Z1827 98),Z3578,(R u1 Z12 1)⟩,⟨Z564,(R u98 Z2151 98),Z3931,Z564⟩,⟨Z1058,Z2488,Z4105,Z1058⟩,⟨Z1400,Z2990,Z1400,Z1400⟩⟩,⟨⟨(R u65 Z126 65),(R u98 Z1936 98),Z3719,(R u65 Z126 65)⟩,⟨(R u80 Z812 80),Z2223,(R Z3971 u109 109),(R u80 Z812 80)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2652,(R Z4129 u109 109),(R (R Z1153 u31 31) u55 55)⟩,⟨(R Z1498 u125 125),(R (R Z3122 u123 123) u128 128),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨Z317,Z2013,Z3826,Z317⟩,⟨(R u18 (R Z900 u2 2) 18),Z2256,Z4019,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1224,Z2732,(R Z4166 u126 126),Z1224⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3325,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨(R u65 Z447 65),Z2051,Z3901,(R u65 Z447 65)⟩,⟨Z963,Z2333,Z4067,Z963⟩,⟨(R u82 Z1316 82),(R (R Z2883 u55 55) u64 64),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z1777,Z3488,Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u98 Z1838 98),Z3616,(R u65 Z26 65)⟩,⟨Z622,(R u98 Z2160 98),Z3938,Z622⟩,⟨Z1070,(R u34 (R u18 Z2551 18) 34),Z4112,Z1070⟩,⟨Z1406,(R (R Z3017 u114 114) u126 126),Z1406,Z1406⟩⟩,⟨⟨(R u65 Z130 65),(R u98 Z1943 98),Z3758,(R u65 Z130 65)⟩,⟨(R u80 Z816 80),Z2230,Z3979,(R u80 Z816 80)⟩,⟨(R u95 Z1157 95),Z2678,Z4135,(R u95 Z1157 95)⟩,⟨(R u127 (R u95 Z1583 95) 127),(R u63 (R u61 Z3128 61) 63),(R u127 (R u95 Z1583 95) 127),(R u127 (R u95 Z1583 95) 127)⟩⟩,⟨⟨Z333,Z2021,Z3832,Z333⟩,⟨(R u82 Z907 82),Z2261,Z4035,(R u82 Z907 82)⟩,⟨Z1235,(R (R Z2750 u119 119) u125 125),Z1235,Z1235⟩,⟨(R u98 (R u65 Z1695 65) 98),Z3335,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨Z518,Z2055,Z3909,Z518⟩,⟨(R u18 Z981 18),Z2368,Z4071,(R u18 Z981 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2909 u119 119) u128 128),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,⟨Z1781,Z3517,Z1781,Z1781⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1882,Z3620,(R u65 Z30 65)⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R Z2196 u47 47) u59 59),Z3955,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1103 82),(R (R Z2615 u55 55) u59 59),Z4118,(R u82 Z1103 82)⟩,⟨Z1432,(R (R Z3093 u59 59) u64 64),Z1432,Z1432⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1983 u47 47) u55 55),Z3764,(R u65 Z231 65)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2240,Z3987,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1182,Z2682,Z4141,Z1182⟩,⟨(R u127 (R u95 Z1594 95) 127),(R u61 Z3182 61),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩⟩,⟨⟨Z347,Z2040,Z3861,Z347⟩,⟨Z922,Z2269,Z4041,Z922⟩,⟨Z1280,Z2782,Z1280,Z1280⟩,⟨(R u98 Z1732 98),Z3439,(R u98 Z1732 98),(R u98 Z1732 98)⟩⟩,⟨⟨Z529,Z2093,(R Z3917 u126 126),Z529⟩,⟨(R u82 Z998 82),(R (R Z2379 u109 109) u126 126),(R Z4078 u126 126),(R u82 Z998 82)⟩,⟨Z1369,Z2946,Z1369,Z1369⟩,⟨Z1792,Z3540,Z1792,Z1792⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1903 u109 109),Z3684,(R u1 Z89 1)⟩,⟨(R u80 Z804 80),(R (R Z2217 u111 111) u123 123),Z3964,(R u80 Z804 80)⟩,⟨(R u82 Z1120 82),(R (R Z2641 u119 119) u123 123),(R Z4124 u109 109),(R u82 Z1120 82)⟩,⟨Z1440,(R (R Z3118 u123 123) u128 128),Z1440,Z1440⟩⟩,⟨⟨Z300,(R (R Z2008 u111 111) u119 119),Z3787,Z300⟩,⟨(R u82 (R u65 Z859 65) 82),Z2252,(R Z3998 u109 109),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1191,(R Z2696 u114 114),Z4156,Z1191⟩,⟨(R (R (R Z1630 u16 16) u31 31) u64 64),(R u61 Z3187 61),(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R (R Z1630 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R u1 Z423 1),Z2044,Z3881,(R u1 Z423 1)⟩,⟨Z950,(R u61 Z2295 61),(R Z4049 u126 126),Z950⟩,⟨(R u18 Z1297 18),(R (R Z2805 u114 114) u126 126),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3463,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R u98 (R Z1745 u66 66) 98) u114 114)⟩⟩,⟨⟨Z551,(R u34 Z2119 34),Z3925,Z551⟩,⟨(R u82 Z1011 82),(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z4101 u126 126),(R u82 Z1011 82)⟩,⟨Z1394,(R (R Z2960 u123 123) u125 125),Z1394,Z1394⟩,⟨(R u34 Z1802 34),Z3560,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1828 98),Z3579,(R (R u1 Z18 1) u2 2)⟩,⟨(R Z588 u16 16),(R u98 Z2152 98),Z3932,(R Z588 u16 16)⟩,⟨Z1064,Z2513,Z4106,Z1064⟩,⟨Z1401,Z2994,Z1401,Z1401⟩⟩,⟨⟨(R u65 Z127 65),(R u98 Z1937 98),Z3724,(R u65 Z127 65)⟩,⟨(R u80 Z813 80),Z2224,Z3972,(R u80 Z813 80)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2664,(R Z4130 u109 109),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1513,(R u63 (R u61 Z3125 61) 63),Z1513,Z1513⟩⟩,⟨⟨Z318,Z2016,Z3829,Z318⟩,⟨(R u82 Z902 82),Z2257,(R Z4024 u109 109),(R u82 Z902 82)⟩,⟨Z1226,Z2736,(R Z4167 u126 126),Z1226⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3327,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u65 Z452 65),Z2052,Z3903,(R u65 Z452 65)⟩,⟨Z964,Z2341,Z4068,Z964⟩,⟨(R u82 Z1323 82),(R (R Z2884 u55 55) u64 64),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨Z1778,Z3491,Z1778,Z1778⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1839 98),Z3617,(R u65 Z27 65)⟩,⟨Z643,Z2170,(R Z3939 u126 126),Z643⟩,⟨(R u18 Z1077 18),(R u34 (R u18 Z2557 18) 34),(R Z4113 u126 126),(R u18 Z1077 18)⟩,⟨Z1413,Z3071,Z1413,Z1413⟩⟩,⟨⟨Z194,(R u98 Z1948 98),Z3760,Z194⟩,⟨(R u80 Z818 80),Z2233,(R Z3980 u126 126),(R u80 Z818 80)⟩,⟨(R u95 Z1166 95),Z2679,Z4137,(R u95 Z1166 95)⟩,⟨(R u127 (R u95 Z1586 95) 127),(R u63 (R u61 Z3136 61) 63),(R u127 (R u95 Z1586 95) 127),(R u127 (R u95 Z1586 95) 127)⟩⟩,⟨⟨Z341,Z2025,Z3848,Z341⟩,⟨(R u82 Z910 82),Z2265,Z4038,(R u82 Z910 82)⟩,⟨Z1260,(R Z2751 u125 125),Z1260,Z1260⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3337,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z519,Z2056,Z3912,Z519⟩,⟨(R u18 Z982 18),Z2370,Z4073,(R u18 Z982 18)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2910 u119 119) u128 128),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,⟨Z1789,Z3521,Z1789,Z1789⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1888,Z3639,(R u65 Z31 65)⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z2198,Z3957,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1107 82),(R (R Z2616 u55 55) u59 59),Z4120,(R u82 Z1107 82)⟩,⟨Z1436,(R (R Z3094 u59 59) u64 64),Z1436,Z1436⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1984 u47 47) u55 55),Z3765,(R u65 Z232 65)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2241,Z3992,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1184,Z2690,Z4145,Z1184⟩,⟨(R u127 (R u95 Z1595 95) 127),(R u61 Z3183 61),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩⟩,⟨⟨Z402,Z2041,Z3864,Z402⟩,⟨Z924,(R u61 Z2282 61),Z4042,Z924⟩,⟨Z1282,Z2783,Z1282,Z1282⟩,⟨(R u98 Z1735 98),Z3445,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z531,Z2100,Z3919,Z531⟩,⟨(R u82 Z1000 82),(R (R Z2380 u109 109) u126 126),(R Z4083 u109 109),(R u82 Z1000 82)⟩,⟨(R u95 Z1372 95),Z2948,(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨Z1794,Z3542,Z1794,Z1794⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u34 Z1906 34),Z3686,(R u1 Z102 1)⟩,⟨(R u80 Z806 80),(R (R Z2219 u111 111) u123 123),Z3966,(R u80 Z806 80)⟩,⟨(R u82 Z1121 82),(R (R Z2642 u119 119) u123 123),(R Z4125 u109 109),(R u82 Z1121 82)⟩,⟨Z1441,(R (R Z3119 u123 123) u128 128),Z1441,Z1441⟩⟩,⟨⟨Z308,(R (R Z2009 u111 111) u119 119),Z3792,Z308⟩,⟨(R u82 (R u65 Z862 65) 82),Z2253,Z4009,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1192,(R Z2697 u114 114),(R Z4157 u126 126),Z1192⟩,⟨(R (R (R Z1631 u16 16) u31 31) u64 64),Z3317,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R (R Z1631 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R u1 Z424 1),Z2045,Z3896,(R u1 Z424 1)⟩,⟨Z952,(R Z2298 u47 47),Z4052,Z952⟩,⟨(R u18 Z1299 18),Z2859,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z1746,Z3464,Z1746,Z1746⟩⟩,⟨⟨Z559,(R u34 Z2134 34),Z3928,Z559⟩,⟨Z1021,(R u80 Z2474 80),(R Z4102 u126 126),Z1021⟩,⟨Z1395,(R (R Z2961 u123 123) u125 125),Z1395,Z1395⟩,⟨(R u34 Z1811 34),Z3572,(R u34 Z1811 34),(R u34 Z1811 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1836 98),Z3613,(R u65 Z24 65)⟩,⟨(R Z590 u16 16),(R u98 Z2154 98),Z3934,(R Z590 u16 16)⟩,⟨Z1065,Z2525,Z4108,Z1065⟩,⟨Z1402,Z2995,Z1402,Z1402⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1938 98),Z3735,(R u65 Z128 65)⟩,⟨(R u80 Z814 80),Z2228,Z3975,(R u80 Z814 80)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2671,(R Z4131 u109 109),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1515,(R u63 (R u61 Z3126 61) 63),Z1515,Z1515⟩⟩,⟨⟨Z320,Z2019,Z3830,Z320⟩,⟨(R u82 Z903 82),Z2258,Z4030,(R u82 Z903 82)⟩,⟨Z1227,(R (R Z2747 u119 119) u125 125),Z1227,Z1227⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3328,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨Z512,Z2053,Z3906,Z512⟩,⟨Z969,Z2343,(R Z4069 u109 109),Z969⟩,⟨Z1341,Z2897,Z1341,Z1341⟩,⟨Z1779,Z3493,Z1779,Z1779⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1852,Z3618,(R u65 Z28 65)⟩,⟨Z722,(R (R Z2193 u47 47) u59 59),Z3949,Z722⟩,⟨(R u18 Z1081 18),(R u34 (R u18 Z2561 18) 34),(R Z4114 u109 109),(R u18 Z1081 18)⟩,⟨Z1424,Z3091,Z1424,Z1424⟩⟩,⟨⟨(R u1 Z205 1),Z1959,Z3762,(R u1 Z205 1)⟩,⟨(R u80 Z821 80),Z2235,Z3983,(R u80 Z821 80)⟩,⟨Z1167,Z2680,Z4139,Z1167⟩,⟨(R u127 (R u95 Z1589 95) 127),(R u63 (R u61 Z3138 61) 63),(R u127 (R u95 Z1589 95) 127),(R u127 (R u95 Z1589 95) 127)⟩⟩,⟨⟨Z342,Z2031,Z3854,Z342⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2266,Z4039,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1265,(R (R Z2752 u119 119) u125 125),Z1265,Z1265⟩,⟨(R u98 Z1730 98),Z3339,(R u98 Z1730 98),(R u98 Z1730 98)⟩⟩,⟨⟨Z522,Z2057,Z3914,Z522⟩,⟨(R u18 Z985 18),(R (R Z2376 u109 109) u126 126),Z4075,(R u18 Z985 18)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2912,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨Z1790,Z3536,Z1790,Z1790⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1894,Z3641,(R u65 Z32 65)⟩,⟨(R u95 (R u80 Z756 80) 95),Z2200,Z3959,(R u95 (R u80 Z756 80) 95)⟩,⟨(R u82 Z1109 82),(R (R Z2619 u55 55) u59 59),Z4122,(R u82 Z1109 82)⟩,⟨Z1437,(R (R Z3096 u59 59) u64 64),Z1437,Z1437⟩⟩,⟨⟨(R u65 Z233 65),Z1985,Z3774,(R u65 Z233 65)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2242,Z3993,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1187,Z2691,(R Z4151 u126 126),Z1187⟩,⟨(R u127 (R u95 Z1599 95) 127),(R u61 Z3184 61),(R u127 (R u95 Z1599 95) 127),(R u127 (R u95 Z1599 95) 127)⟩⟩,⟨⟨(R u1 Z411 1),Z2042,Z3866,(R u1 Z411 1)⟩,⟨Z935,(R u61 Z2284 61),Z4046,Z935⟩,⟨(R u18 Z1290 18),Z2789,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨(R u98 Z1736 98),Z3460,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z542,Z2106,Z3920,Z542⟩,⟨(R u82 Z1007 82),(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z4084 u109 109),(R u82 Z1007 82)⟩,⟨(R u95 Z1379 95),Z2958,(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨Z1795,Z3543,Z1795,Z1795⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u34 Z1922 34),Z3688,(R u65 Z117 65)⟩,⟨(R u80 Z807 80),(R (R Z2221 u111 111) u123 123),Z3969,(R u80 Z807 80)⟩,⟨Z1129,(R (R Z2646 u119 119) u123 123),(R Z4127 u109 109),Z1129⟩,⟨(R u95 Z1484 95),(R (R Z3120 u123 123) u128 128),(R u95 Z1484 95),(R u95 Z1484 95)⟩⟩,⟨⟨Z310,(R (R Z2010 u111 111) u119 119),Z3799,Z310⟩,⟨(R u82 (R u65 Z864 65) 82),Z2254,(R Z4015 u126 126),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1202,(R Z2699 u114 114),(R Z4161 u126 126),Z1202⟩,⟨(R u95 (R u80 Z1640 80) 95),Z3321,(R u95 (R u80 Z1640 80) 95),(R u95 (R u80 Z1640 80) 95)⟩⟩,⟨⟨(R u1 Z426 1),Z2046,Z3897,(R u1 Z426 1)⟩,⟨Z953,Z2329,(R Z4055 u109 109),Z953⟩,⟨(R u18 Z1305 18),(R (R Z2880 u55 55) u64 64),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z1751,Z3465,Z1751,Z1751⟩⟩,⟨⟨Z561,(R u98 Z2145 98),Z3929,Z561⟩,⟨Z1023,(R u80 Z2476 80),Z4103,Z1023⟩,⟨Z1397,(R (R Z2964 u123 123) u125 125),Z1397,Z1397⟩,⟨(R u34 Z1813 34),Z3575,(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1837 98),Z3614,(R u65 Z25 65)⟩,⟨(R u80 Z597 80),(R u98 Z2157 98),Z3936,(R u80 Z597 80)⟩,⟨Z1069,(R Z2537 u114 114),Z4110,Z1069⟩,⟨Z1404,Z3001,Z1404,Z1404⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1942 98),Z3756,(R u65 Z129 65)⟩,⟨(R u80 Z815 80),Z2229,Z3977,(R u80 Z815 80)⟩,⟨Z1156,Z2673,(R (R Z4132 u109 109) u126 126),Z1156⟩,⟨Z1516,(R u63 (R u61 Z3127 61) 63),Z1516,Z1516⟩⟩,⟨⟨Z330,Z2020,Z3831,Z330⟩,⟨(R u82 Z906 82),Z2259,(R Z4033 u126 126),(R u82 Z906 82)⟩,⟨Z1229,(R (R Z2748 u119 119) u125 125),Z1229,Z1229⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3333,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨Z513,Z2054,(R Z3908 u109 109),Z513⟩,⟨(R u18 Z972 18),Z2345,Z4070,(R u18 Z972 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R Z2906 u119 119) u128 128),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩,⟨Z1780,Z3496,Z1780,Z1780⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1881,Z3619,(R u65 Z29 65)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z2195 u47 47) u59 59),(R Z3951 u109 109),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u18 Z1087 18),Z2594,Z4115,(R u18 Z1087 18)⟩,⟨Z1429,(R (R Z3092 u59 59) u64 64),Z1429,Z1429⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1982 u47 47) u55 55),Z3763,(R u1 Z211 1)⟩,⟨(R u80 Z823 80),Z2236,Z3986,(R u80 Z823 80)⟩,⟨(R u95 Z1172 95),Z2681,(R Z4140 u126 126),(R u95 Z1172 95)⟩,⟨(R u127 (R u95 Z1592 95) 127),(R u63 (R u61 Z3140 61) 63),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩⟩,⟨⟨Z344,Z2039,Z3860,Z344⟩,⟨Z917,Z2268,(R Z4040 u109 109),Z917⟩,⟨Z1268,Z2753,Z1268,Z1268⟩,⟨(R u98 Z1731 98),Z3434,(R u98 Z1731 98),(R u98 Z1731 98)⟩⟩,⟨⟨Z524,Z2064,Z3916,Z524⟩,⟨(R u82 Z997 82),(R (R Z2378 u109 109) u126 126),Z4077,(R u82 Z997 82)⟩,⟨(R u95 Z1368 95),(R u61 Z2919 61),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z1791,Z3539,Z1791,Z1791⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1900 u109 109),Z3680,(R (R u65 Z34 65) u66 66)⟩,⟨(R u95 (R u80 Z758 80) 95),Z2211,(R Z3960 u126 126),(R u95 (R u80 Z758 80) 95)⟩,⟨(R u82 Z1115 82),(R (R Z2620 u55 55) u59 59),(R Z4123 u126 126),(R u82 Z1115 82)⟩,⟨Z1439,Z3111,Z1439,Z1439⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z2005 u111 111) u119 119),Z3784,(R u65 Z239 65)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2250,(R Z3997 u109 109),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1190,Z2692,Z4154,Z1190⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),(R u61 Z3186 61),(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩⟩,⟨⟨(R u1 Z417 1),Z2043,Z3875,(R u1 Z417 1)⟩,⟨Z936,(R u61 Z2286 61),Z4048,Z936⟩,⟨(R u18 Z1293 18),Z2795,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨(R u98 Z1739 98),Z3462,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z547,(R Z2112 u109 109),Z3923,Z547⟩,⟨(R u82 Z1009 82),(R (R (R Z2459 u16 16) u47 47) u64 64),Z4094,(R u82 Z1009 82)⟩,⟨Z1381,(R (R Z2959 u123 123) u125 125),Z1381,Z1381⟩,⟨Z1796,Z3559,Z1796,Z1796⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1932 98),Z3716,(R u65 Z125 65)⟩,⟨(R u80 Z810 80),(R (R Z2222 u111 111) u123 123),Z3970,(R u80 Z810 80)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2647,(R Z4128 u109 109),(R (R Z1151 u31 31) u55 55)⟩,⟨(R u95 Z1485 95),(R Z3121 u123 123),(R u95 Z1485 95),(R u95 Z1485 95)⟩⟩,⟨⟨Z314,Z2011,Z3800,Z314⟩,⟨(R u82 (R u65 Z866 65) 82),Z2255,(R Z4016 u126 126),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1223,Z2700,(R Z4164 u126 126),Z1223⟩,⟨(R u80 Z1649 80),Z3324,(R u80 Z1649 80),(R u80 Z1649 80)⟩⟩,⟨⟨(R u65 Z446 65),Z2047,Z3900,(R u65 Z446 65)⟩,⟨Z962,Z2332,(R Z4064 u126 126),Z962⟩,⟨(R u18 Z1308 18),(R (R Z2881 u55 55) u64 64),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z1763,Z3467,Z1763,Z1763⟩⟩,⟨⟨Z563,(R u98 Z2148 98),(R Z3930 u109 109),Z563⟩,⟨Z1048,(R (R Z2482 u111 111) u128 128),(R Z4104 u109 109),Z1048⟩,⟨Z1399,Z2965,Z1399,Z1399⟩,⟨(R u98 Z1826 98),Z3577,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2576215 ok2576215)
