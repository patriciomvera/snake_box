import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2577891 : Store4 := (node (node (node (node (node (lf 90119) (lf 11476983951) (lf 16711950553) (lf 3309933)) (node (lf 10035244958226898321416) (lf 100617260679318) (lf 128108608643239) (lf 123155772080156)) (node (lf 50029859659787) (lf 1581233) (lf 112434676557187076642734132) (lf 136351925076026)) (node (lf 1368227) (lf 8707854109071898132620) (lf 3490077) (lf 16912449648))) (node (node (lf 10134560903) (lf 11879653521) (lf 53332555817045) (lf 3539321)) (node (lf 12013723795) (lf 136901614182553) (lf 1925227) (lf 123155906297886)) (node (lf 120409073901723) (lf 1876181) (lf 16712114361) (lf 15033983072)) (node (lf 15503532199) (lf 15101206729) (lf 3211569) (lf 15503532199))) (node (node (lf 2885804043) (lf 133602945163411) (lf 121510733389981) (lf 126453501706256)) (node (lf 30238650327047) (lf 102816283967642) (lf 139104127639725) (lf 15436374118)) (node (lf 157232243359758) (lf 14564270279) (lf 139104664395965) (lf 128657491050586)) (node (lf 15637815465) (lf 7852433491) (lf 3408193) (lf 15637815465))) (node (node (lf 17043571204107) (lf 16443187381) (lf 8634112179769926238370) (lf 15369175064)) (node (lf 12282224791) (lf 103916399599773) (lf 63228563054643) (lf 15369420854)) (node (lf 15100797073) (lf 129207314768011) (lf 3449251) (lf 1876080)) (node (lf 7315234859) (lf 14497235142) (lf 3211609) (lf 7315234859)))) (node (node (node (lf 1204359) (lf 11812520078) (lf 16711884953) (lf 3359091)) (node (lf 11879456905) (lf 35737953558553) (lf 127558852821158) (lf 128653330300956)) (node (lf 87421711769739) (lf 811075) (lf 139104664576213) (lf 119859653066816)) (node (lf 10773348927599370633250) (lf 13960298694) (lf 3440927) (lf 10773348927599370633250))) (node (node (lf 11208417415) (lf 32439284441139) (lf 68725718605909) (lf 3391869)) (node (lf 14161436819) (lf 33539064487963) (lf 7181459531) (lf 10604118046)) (node (lf 8043492070650799079562) (lf 15503794375) (lf 136904835801273) (lf 15704342595)) (node (lf 15503515783) (lf 1728595) (lf 3408183) (lf 15503515783))) (node (node (lf 10403045515) (lf 8929061900174174208146) (lf 9298167940976408625308) (lf 136349106503696)) (node (lf 10268893331) (lf 35738222026781) (lf 925799) (lf 1335408)) (node (lf 10671579279) (lf 15638143177) (lf 2072769) (lf 138553095848026)) (node (lf 12550774955) (lf 7852433429) (lf 3547567) (lf 12550774955))) (node (node (lf 9731956871) (lf 1396146674501828646) (lf 860261) (lf 133051108442136)) (node (lf 48932092846101) (lf 1581121) (lf 134706483716307) (lf 133053121708086)) (node (lf 15100780697) (lf 6241755211) (lf 3211529) (lf 16644874360)) (node (lf 4094009357) (lf 14094483606) (lf 3539291) (lf 4094009357)))) (node (node (node (lf 1335435) (lf 62126769446957) (lf 1558296054712647706) (lf 3539315)) (node (lf 1543675923) (lf 66524816023605) (lf 1908841) (lf 138548935098396)) (node (lf 120407060603027) (lf 1859779) (lf 9298276040562678857908) (lf 128655746220096)) (node (lf 1417385) (lf 13557612686) (lf 3178789) (lf 1417385))) (node (node (lf 22541666230281) (lf 102816619602099) (lf 68725987057741) (lf 85771570872336)) (node (lf 10182981059645284720658) (lf 1414162721943142426) (lf 129758144512202) (lf 12214255651)) (node (lf 51131384569877) (lf 15503777927) (lf 1711436585663037500) (lf 16241279043)) (node (lf 3825606697) (lf 16309199059) (lf 3359035) (lf 3825606697))) (node (node (lf 13624369291) (lf 3825639445) (lf 193520556802128) (lf 10939990040)) (node (lf 100615582834823) (lf 68723839311901) (lf 7584194641) (lf 16644333688)) (node (lf 10671595673) (lf 14698520779) (lf 138555109933248) (lf 15033303136)) (node (lf 12550758539) (lf 14295916693) (lf 3260741) (lf 12550758539))) (node (node (lf 1187983) (lf 101717107957927) (lf 1908965) (lf 10469269532)) (node (lf 7969822186296669536392) (lf 175926222979120) (lf 134156727894226) (lf 12482797626)) (node (lf 15100747921) (lf 7315496973) (lf 3178773) (lf 136354877866086)) (node (lf 15906218155) (lf 66526963769417) (lf 3408225) (lf 15906218155)))) (node (node (node (lf 873787397950750854) (lf 11216124826914660876304) (lf 120960977617050) (lf 3375481)) (node (lf 3422773267) (lf 136901614297269) (lf 136904835915977) (lf 105563719991326)) (node (lf 102815008776339) (lf 1745091) (lf 1693419988130136120) (lf 138551351017536)) (node (lf 1368103) (lf 62128917192721) (lf 3309861) (lf 1368103))) (node (node (lf 1006739467) (lf 133603213615283) (lf 123709890977997) (lf 105562780467216)) (node (lf 17044108140563) (lf 846779546229620890) (lf 1941613) (lf 1597603)) (node (lf 121508719730843) (lf 7047094345) (lf 16980549853) (lf 16912449603)) (node (lf 11342766217) (lf 14698569875) (lf 3522875) (lf 11342766217))) (node (node (lf 24740957921293) (lf 12416622771) (lf 1843409) (lf 10201096216)) (node (lf 10671546515) (lf 106115557187741) (lf 7583965233) (lf 13087719478)) (node (lf 10671562897) (lf 120410282221707) (lf 3260675) (lf 15435874405)) (node (lf 8633913990596238000266) (lf 14564352199) (lf 3342667) (lf 8633913990596238000266))) (node (node (lf 10671480967) (lf 828762948696850582) (lf 57731273482279) (lf 105563585773596)) (node (lf 50031738724379) (lf 1581245) (lf 2007157) (lf 126456320278586)) (node (lf 1008911880117485712) (lf 14832771277) (lf 3424537) (lf 136355146301546)) (node (lf 15906218125) (lf 15101272277) (lf 3539297) (lf 15906218125))))) (node (node (node (node (lf 155659) (lf 96768433111182) (lf 15101272217) (lf 3244399)) (node (lf 10035389090457605750796) (lf 1515577) (lf 128108608413863) (lf 10469810204)) (node (lf 50031738740763) (lf 1597507) (lf 139104933028083) (lf 138550948364346)) (node (lf 1400995) (lf 14027415695) (lf 3522845) (lf 136355683172466))) (node (node (lf 10134610055) (lf 12953460881) (lf 53332555817037) (lf 3187075)) (node (lf 14161207443) (lf 7084382990303170461848) (lf 7315742795) (lf 15369224222)) (node (lf 120409073868947) (lf 1026937276964864194) (lf 16712016089) (lf 1876163)) (node (lf 127005875314855) (lf 14027399313) (lf 3162419) (lf 127005875314855))) (node (node (lf 5033287691) (lf 133603213598867) (lf 139103053766813) (lf 128652524994576)) (node (lf 10256632912558071889926) (lf 1548349) (lf 1135037413930598572) (lf 15704342563)) (node (lf 157232243326990) (lf 15638012103) (lf 1139544861982818492) (lf 14630649946)) (node (lf 15637881001) (lf 6241853525) (lf 3440961) (lf 15637881001))) (node (node (lf 1215980696489771014) (lf 16443220149) (lf 8929260084949279064226) (lf 126454038577176)) (node (lf 12282159239) (lf 139100906021037) (lf 1666395641519816786) (lf 126456051843126)) (node (lf 15101075615) (lf 8634058123378647646346) (lf 3514795) (lf 16241279077)) (node (lf 4094042157) (lf 118761350283414) (lf 3359067) (lf 4094042157)))) (node (node (node (lf 1335431) (lf 11409866894) (lf 9150593986187708924056) (lf 3391859)) (node (lf 114910844559497) (lf 66524816023607) (lf 1044962122311188646) (lf 10469900316)) (node (lf 102815008792731) (lf 1630403) (lf 139104664576181) (lf 123158187999296)) (node (lf 1384611) (lf 114362766901390) (lf 3473695) (lf 1384611))) (node (node (lf 13355901063) (lf 63225878470707) (lf 68725718605901) (lf 3416479)) (node (lf 1220629) (lf 1414163272303001642) (lf 130307900334283) (lf 133051511095326)) (node (lf 8043618171440365453450) (lf 15503794375) (lf 1121530463204868280) (lf 15705071722)) (node (lf 127005875298439) (lf 63228026200147) (lf 3424567) (lf 127005875298439))) (node (node (lf 11476787339) (lf 3825639475) (lf 1843297) (lf 138548129792016)) (node (lf 87421443301511) (lf 68723839311931) (lf 876647) (lf 16241279011)) (node (lf 10671546511) (lf 8560262142083443769480) (lf 2040033) (lf 15369764960)) (node (lf 11611234443) (lf 14564368595) (lf 3178821) (lf 11611234443))) (node (node (lf 9731956871) (lf 1396146674501828630) (lf 893029) (lf 136349643374616)) (node (lf 10330573028832560988180) (lf 35738222010417) (lf 134706483716275) (lf 136351656640566)) (node (lf 12953297041) (lf 5167996941) (lf 3244303) (lf 128658296356966)) (node (lf 7315365933) (lf 1777753) (lf 3244381) (lf 7315365933)))) (node (node (node (lf 1597579) (lf 35737416572945) (lf 1558296054712582170) (lf 3309941)) (node (lf 1812111379) (lf 66524816023593) (lf 66528037642343) (lf 10940039198)) (node (lf 102814874558603) (lf 11953940565911115726914) (lf 2039929) (lf 12885819456)) (node (lf 1482921) (lf 1712209) (lf 3195173) (lf 1482921))) (node (node (lf 9740205152083120300038) (lf 100617462112403) (lf 68725987057693) (lf 86871082516496)) (node (lf 10182981059645553156114) (lf 103916399648923) (lf 129758144512170) (lf 12215148598)) (node (lf 10478164998020038606868) (lf 15503777927) (lf 1711436585662906428) (lf 16241942642)) (node (lf 3288670217) (lf 14295916691) (lf 3391803) (lf 3288670217))) (node (node (lf 13624500363) (lf 7852204085) (lf 193520556769360) (lf 100065759117336)) (node (lf 10268893319) (lf 95509714816837451367415836) (lf 7584194609) (lf 102266795671606)) (node (lf 10671595665) (lf 15772262603) (lf 3162371) (lf 133055940280416)) (node (lf 15772115115) (lf 14832836821) (lf 3293509) (lf 15772115115))) (node (node (lf 10671480971) (lf 101717107957911) (lf 1941733) (lf 10940022812)) (node (lf 1269787) (lf 12953559225) (lf 134156727894194) (lf 13087752250)) (node (lf 15101075609) (lf 14027432139) (lf 3277077) (lf 138553901154406)) (node (lf 12685025453) (lf 53332287234073) (lf 3440993) (lf 12685025453)))) (node (node (node (lf 1105927) (lf 12953460909) (lf 120960977551514) (lf 3424633)) (node (lf 12013707411) (lf 106115288719529) (lf 136904835915945) (lf 10603749406)) (node (lf 120407194820755) (lf 1679561) (lf 1693419987324829752) (lf 14630469699)) (node (lf 56628540153895) (lf 12396716465226405969936) (lf 3326245) (lf 56628540153895))) (node (node (lf 2885787659) (lf 133602810945683) (lf 139103053766869) (lf 9664225296)) (node (lf 30238247673875) (lf 103366643826858) (lf 68727060930667) (lf 14631067738)) (node (lf 8117414155484147122316) (lf 5436416009) (lf 16980549821) (lf 123159932829786)) (node (lf 15637749927) (lf 16309182611) (lf 3326269) (lf 15637749927))) (node (node (lf 42333143965709) (lf 12685058227) (lf 1859683) (lf 13087473688)) (node (lf 12282159251) (lf 139101174472891) (lf 62129722499121) (lf 119858981978166)) (node (lf 12953313433) (lf 15772377291) (lf 3293443) (lf 15436914790)) (node (lf 3288703019) (lf 14564352151) (lf 3244369) (lf 3288703019))) (node (node (lf 1171591) (lf 101167352135846) (lf 7047274535) (lf 10469531676)) (node (lf 32437673615379) (lf 12953526449) (lf 68727597867123) (lf 128655343566906)) (node (lf 352291) (lf 15906513101) (lf 3522841) (lf 138554169589866)) (node (lf 11879669927) (lf 16711885013) (lf 3162467) (lf 11879669927))))) (node (node (node (node (lf 9518817198302440800262) (lf 11812552870) (lf 16711885001) (lf 3285391)) (node (lf 10035389090457605750792) (lf 35737953558581) (lf 127008828350631) (lf 15369207836)) (node (lf 50031738707979) (lf 614467) (lf 136905641320661) (lf 12885450816)) (node (lf 1466531) (lf 14027382927) (lf 3359007) (lf 138554706460786))) (node (node (lf 11208351879) (lf 864788446778294416) (lf 68725987057755) (lf 3219847)) (node (lf 12013756563) (lf 9150449853405299277976) (lf 7315742763) (lf 126454441230366)) (node (lf 120409073868939) (lf 1630279) (lf 16712016057) (lf 15435874371)) (node (lf 12282290311) (lf 15101206673) (lf 3309875) (lf 12282290311))) (node (node (lf 5033517067) (lf 6863008549520194945170) (lf 139103053717661) (lf 9664593936)) (node (lf 87421443301523) (lf 35738222026805) (lf 1135037413527748780) (lf 15704809578)) (node (lf 1288046537603203086) (lf 14564335817) (lf 2072825) (lf 133055537627226)) (node (lf 1400875) (lf 7852466261) (lf 3506497) (lf 1400875))) (node (node (lf 9731956875) (lf 9002857885867424759956) (lf 8929278099347788546210) (lf 128653061865496)) (node (lf 6715326495144419672198) (lf 139100906021021) (lf 1666395641519816754) (lf 128655075131446)) (node (lf 10537345169) (lf 1679437) (lf 3547567) (lf 16242221170)) (node (lf 3288702989) (lf 14497235094) (lf 3391835) (lf 3288702989)))) (node (node (node (lf 1597575) (lf 1450033) (lf 1794139) (lf 3424627)) (node (lf 14027202705) (lf 66524279136281) (lf 127558852591782) (lf 133051376877596)) (node (lf 120407194837147) (lf 1663171) (lf 134706483601589) (lf 15369502784)) (node (lf 1417379) (lf 13960298638) (lf 3490079) (lf 1417379))) (node (node (lf 13356032135) (lf 92487031301390908245950482) (lf 68725718605853) (lf 3539325)) (node (lf 15944596496403) (lf 1414163272303001626) (lf 130307900334251) (lf 136350046027806)) (node (lf 8043618172539877081226) (lf 1892551) (lf 2072701) (lf 917571)) (node (lf 8486322021408760414342) (lf 12470512450370236071954) (lf 3506487) (lf 8486322021408760414342))) (node (node (lf 13624270987) (lf 7852171315) (lf 1585320401323098192) (lf 85772107743256)) (node (lf 100615985504407) (lf 68723570860061) (lf 201218144944230) (lf 16241680498)) (node (lf 87421577519247) (lf 1663051) (lf 2040001) (lf 126458870415456)) (node (lf 15772000427) (lf 14832804051) (lf 3195205) (lf 15772000427))) (node (node (lf 10671497359) (lf 1396146674501730326) (lf 958565) (lf 138548666662936)) (node (lf 10330573028832560988168) (lf 175926223011896) (lf 134706483585203) (lf 138550679928886)) (node (lf 15100780689) (lf 5436448781) (lf 3457297) (lf 15435956326)) (node (lf 11879686315) (lf 66526963769429) (lf 3318163) (lf 11879686315)))) (node (node (node (lf 1335443) (lf 62126769446953) (lf 1558295504352788506) (lf 3342709)) (node (lf 5570207763) (lf 66524816023577) (lf 66527500755017) (lf 100066161770526)) (node (lf 120407060603019) (lf 1646787) (lf 1693419988130267224) (lf 133053792796736)) (node (lf 1482925) (lf 53331750395921) (lf 3227941) (lf 1482925))) (node (node (lf 9740205152083657170950) (lf 133602945179827) (lf 105180088500219139439820828) (lf 100065222246416)) (node (lf 954862087250813074) (lf 103916399583387) (lf 129758144315562) (lf 12886237248)) (node (lf 10478164998020038606860) (lf 1646665) (lf 1711436585126035516) (lf 16643981379)) (node (lf 11879653543) (lf 120410819158163) (lf 3440955) (lf 11879653543))) (node (node (lf 7453250302387237781643) (lf 4094074901) (lf 15101272273) (lf 102264782405656)) (node (lf 12282175639) (lf 106115557187765) (lf 7584161873) (lf 105565330604086)) (node (lf 12953313437) (lf 13758980235) (lf 3187075) (lf 136354475212896)) (node (lf 15771984011) (lf 16443449557) (lf 3342661) (lf 15771984011))) (node (node (lf 10671480971) (lf 101717107859607) (lf 2007269) (lf 100066027552796)) (node (lf 32437673631771) (lf 12953559217) (lf 134156727763122) (lf 119859250413626)) (node (lf 1008893188419813520) (lf 14832738507) (lf 3293461) (lf 15704391786)) (node (lf 15906250925) (lf 66526963769369) (lf 3490145) (lf 15906250925)))) (node (node (node (lf 1006706695) (lf 11879686289) (lf 120410617757850) (lf 3449251)) (node (lf 14161191059) (lf 136901614297257) (lf 1049465172316979368) (lf 13087522846)) (node (lf 102815008776331) (lf 1745097) (lf 13872496542763149099064) (lf 14631329882)) (node (lf 12282306727) (lf 15101206733) (lf 3244331) (lf 12282306727))) (node (node (lf 5033271307) (lf 102816619585683) (lf 121510733455517) (lf 119856431841296)) (node (lf 30238650343447) (lf 103366643826842) (lf 110016382146554406048989228) (lf 15033720928)) (node (lf 1302559) (lf 7047159881) (lf 16980484317) (lf 15369715802)) (node (lf 12416589993) (lf 133605361344659) (lf 3350935) (lf 12416589993))) (node (node (lf 112709673787531) (lf 16443154611) (lf 106993846205060452603936802) (lf 119856968712216)) (node (lf 100615985488007) (lf 103916399665309) (lf 1990771) (lf 123157516910646)) (node (lf 15100797081) (lf 14698504331) (lf 3326211) (lf 15704342629)) (node (lf 4094009387) (lf 14564253847) (lf 3162451) (lf 4094009387))) (node (node (lf 1302671) (lf 101167352135830) (lf 13208337187768711561254) (lf 13087506460)) (node (lf 50029859659795) (lf 12953526449) (lf 66528306159669) (lf 12483166266)) (node (lf 417827) (lf 15906611405) (lf 3375389) (lf 16241279088)) (node (lf 11879669903) (lf 14564368537) (lf 3359079) (lf 11879669903))))) (node (node (node (node (lf 1138823) (lf 11812552846) (lf 14564270233) (lf 3482023)) (node (lf 114910844559501) (lf 35737953558569) (lf 127558852821190) (lf 126454307012636)) (node (lf 87421711769747) (lf 680003) (lf 136905641320629) (lf 13087801408)) (node (lf 1859747) (lf 13624729743) (lf 3408159) (lf 138555109113976))) (node (node (lf 13355835527) (lf 1466419) (lf 53332555816989) (lf 3375485)) (node (lf 14161240211) (lf 1531963) (lf 59930564976683) (lf 128653464518686)) (node (lf 6862900449933387776138) (lf 1646791) (lf 16711884985) (lf 15436636262)) (node (lf 15503646887) (lf 1008921229187940496) (lf 3359031) (lf 15503646887))) (node (node (lf 13624254603) (lf 8929043885775664726162) (lf 139103053652125) (lf 133050571571216)) (node (lf 100615582834835) (lf 35738222026797) (lf 925803) (lf 917539)) (node (lf 10671579287) (lf 15638077641) (lf 2072801) (lf 136354072559706)) (node (lf 10994736873683535806474) (lf 5973385237) (lf 3522881) (lf 10994736873683535806474))) (node (node (lf 9731956875) (lf 1499191) (lf 827491) (lf 10201464856)) (node (lf 1253401) (lf 9298023808193998979228) (lf 1666395090623021106) (lf 12214730806)) (node (lf 12953297049) (lf 5436448843) (lf 3383707) (lf 16643981413)) (node (lf 7315267629) (lf 14497136790) (lf 3490139) (lf 7315267629)))) (node (node (node (lf 1204363) (lf 35737416605713) (lf 1558296054712647754) (lf 3506547)) (node (lf 1204243) (lf 35737953542169) (lf 127008761233574) (lf 136349911810076)) (node (lf 102814874558611) (lf 1728707) (lf 9150688575524852891828) (lf 126456722931776)) (node (lf 1482915) (lf 13960265870) (lf 3522847) (lf 1482915))) (node (node (lf 7305658333200028598407) (lf 92487031319405306755432466) (lf 68725987057749) (lf 3383707)) (node (lf 29139004497941) (lf 1414163272302936090) (lf 129207851638955) (lf 138549069316126)) (node (lf 1286173) (lf 1630343) (lf 1711436585663037532) (lf 1597552)) (node (lf 1384489) (lf 14698586323) (lf 3522871) (lf 1384489))) (node (node (lf 11476885643) (lf 4094107701) (lf 193520556802136) (lf 86871619387416)) (node (lf 10671562903) (lf 68723839311925) (lf 7584194665) (lf 16643981347)) (node (lf 87421510402190) (lf 12175328511995280900106) (lf 1843393) (lf 128657893703776)) (node (lf 129205167038635) (lf 16443416787) (lf 3227973) (lf 129205167038635))) (node (node (lf 10671497359) (lf 1396146124410372118) (lf 1876195) (lf 86871887822876)) (node (lf 10330573028832560971784) (lf 175926223011888) (lf 133605898215603) (lf 105565599039546)) (node (lf 15101075613) (lf 7315628109) (lf 3522833) (lf 133056342933606)) (node (lf 12684992683) (lf 53332287332377) (lf 3375457) (lf 12684992683)))) (node (node (node (lf 1597587) (lf 62126769446929) (lf 120960977617098) (lf 3252619)) (node (lf 3422740499) (lf 106115288719541) (lf 66527500754985) (lf 102265185058846)) (node (lf 120409073885339) (lf 1679555) (lf 1693419988130267192) (lf 136352327729216)) (node (lf 1026919682631073954) (lf 53331750363153) (lf 3260709) (lf 1026919682631073954))) (node (node (lf 1138699) (lf 102816485367955) (lf 123709890978005) (lf 102264245534736)) (node (lf 1237015) (lf 102816351084699) (lf 129207784521898) (lf 1335363)) (node (lf 103914386186381) (lf 5973352521) (lf 16980549869) (lf 16644595832)) (node (lf 12416524455) (lf 16309248211) (lf 3506491) (lf 12416524455))) (node (node (lf 15944059559947) (lf 7852236853) (lf 1843417) (lf 105563317338136)) (node (lf 100615985488019) (lf 106115557187757) (lf 7584161841) (lf 12214362166)) (node (lf 15100797085) (lf 129207314784459) (lf 3227907) (lf 138553498501216)) (node (lf 129205167022219) (lf 16443482325) (lf 3162443) (lf 129205167022219))) (node (node (lf 1171595) (lf 100617327796375) (lf 1892455) (lf 102265050841116)) (node (lf 50029859676187) (lf 12953559217) (lf 133605831098546) (lf 123157785346106)) (node (lf 1008911880251736208) (lf 15906480331) (lf 3277079) (lf 133056611369066)) (node (lf 15906349229) (lf 12691900403601361141784) (lf 3514795) (lf 15906349229)))) (node (node (node (lf 1543626759) (lf 12953460905) (lf 1810525) (lf 3506553)) (node (lf 10403111059) (lf 136901614297241) (lf 1117020815994978472) (lf 119857371365406)) (node (lf 120407194820747) (lf 1745101) (lf 16712114393) (lf 15033172035)) (node (lf 11342766215) (lf 14027432081) (lf 3326251) (lf 11342766215))) (node (node (lf 1812062219) (lf 133603213631667) (lf 139103053766861) (lf 123154966773776)) (node (lf 30238650327059) (lf 103366643761306) (lf 139104127639757) (lf 15435874339)) (node (lf 157232243359766) (lf 14027399367) (lf 16980484285) (lf 126458467762266)) (node (lf 11879653513) (lf 8929206032956583854226) (lf 3375425) (lf 11879653513))) (node (node (lf 1171471) (lf 12685090997) (lf 133606435250403) (lf 123155503644696)) (node (lf 10671546503) (lf 139100906021045) (lf 64329148424243) (lf 12214640694)) (node (lf 12953313425) (lf 15772246155) (lf 3350935) (lf 917605)) (node (lf 3020251149) (lf 14161600663) (lf 3342675) (lf 3020251149))) (node (node (lf 1187857) (lf 101167352037526) (lf 128108608643271) (lf 119857237147676)) (node (lf 32437673615371) (lf 1581241) (lf 112434676543674628493180980) (lf 133053390143546)) (node (lf 811043) (lf 15906480269) (lf 3391773) (lf 16643981424)) (node (lf 11879637135) (lf 15101272265) (lf 3244397) (lf 11879637135))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e2626480710c81 0xd4c3c5c3450645 0xe323c6c391071e 0x623c7c391067e) (w 0xf841f383bb01a6 0xd7c1a98323064e 0x17f631785fc8f23 0x16fc3c9c62f0b09)) (q (w 0x623cbc13f0f2b 0xcbc064879983aa 0x12c427483e5096a 0x1424193832306a6) (w 0x1e6e1f5853708ea 0x1e763a684930ea9 0x16fa3cfc3f50cc5 0x1e5417747a18c5e))) (q (q (w 0xfd433347a3827e 0x4fa3d2c77f0ea2 0x1ab438087a78206 0x27c15e47a98e8e) (w 0x1eb61cf838c8f57 0x15942e347af80e2 0x1dc43cf874c8b8f 0xbc42b185c48f3f)) (q (w 0x13243cf47b18b1a 0x1e6c3dac7a50f67 0x1e6e2a38545065a 0x4fc3d480f30579) (w 0xbc42df85670b0a 0x19ac3248289042e 0x186a3dbc6eb0d5a 0x1eee2e187b98c3a)))) (q (q (q (w 0x1e94014848f0f65 0x12c41af87910032 0xf841f383bb09d2 0x151423a83eb0f36) (w 0x1e6e28485370a8e 0xe8c31f821705e1 0x1bda3d9c023071e 0xaf409f87bd8206)) (q (w 0x6406c809f0d42 0xd4c39d83230f66 0x1ece05b835f06b6 0x13a41f083450815) (w 0x151c2a284b10712 0x121a3dfc5090a6e 0x12443ce87c188be 0x1e762a387510a8a))) (q (q (w 0xf9c01183bb0031 0xd1c1a4838f07c2 0x1f16264874c8f87 0x1f0c2a38751090e) (w 0x11d428483530646 0xfa23e3c7bf06be 0x1f1c27484eb0f66 0x159c2b085850b86)) (q (w 0x1efc28e86190c36 0x13e423a865f052a 0x1d443cd85090a76 0x1e742a285470eaa) (w 0xd4c02584b48f3b 0x32406983230032 0xf841f484070f1a 0x1f1e20383228f67))))) (q (q (q (q (w 0x13a425883530f22 0x142429b84750f66 0x50c3c986188f23 0x1ec3c647b38a32) (w 0x18742f947c988ea 0x1f3622987cb8c36 0x1b9c14587cf8a32 0x132435247d18efe)) (q (w 0x1f562f984528fa7 0x193c24982950a39 0x124c28a451d8d4a 0x1cfc08186f88faf) (w 0x3cc15e87d70fb3 0x17bc2b38585027e 0x158430d851d08a6 0xe8c3e887b70faa))) (q (q (w 0x38c06f834b0726 0x1f241f380b70042 0x13e41dd84ed0032 0x1e743cd853b0a8a) (w 0xc8c3e1848706b6 0xd7c23a850906a6 0x62010c7910f7e 0x13dc3c680a10046)) (q (w 0x11d401083e107d2 0x1e443df835f0a12 0xd2e3c985ee8043 0x1e76229851d8286) (w 0x1dfc373828b0a31 0x16142b386190992 0x132435447b78286 0x18bc30c47b78f6e)))) (q (q (q (w 0x1a9414a87b28f87 0x36c3db87710cc6 0x17c011801901b2 0xf841f4878d016e) (w 0xd7c010845f09d2 0x13e423a87910f7e 0x863cd85090a8a 0x1e363ea87b90fad)) (q (w 0x114a3c8c62f0bdd 0x13243bf47b38696 0x16c631785b08f6f 0x1f2615787bf8bde) (w 0x1f463b683990c81 0x1f5635483990c65 0x6242e985ed0b31 0xb143ebc3130b33))) (q (q (w 0xbb41cb8421041e 0x6bc229844f05e2 0x7343d781970c8a 0x186c2b085c30be6) (w 0x1b9c37e828b0a32 0x1cb43af877f0e86 0x13e423a84c90d8e 0x114a0d7c35306ca)) (q (w 0x15842f987af0fa2 0x1b8c14585190c36 0x151427c81af0ee2 0x105c29b84b5065a) (w 0xc9c19183530a72 0xd4c25a81d308ea 0x14dc23a83270646 0x186e0e68196835f)))))) (q (q (q (q (q (w 0x1f6e140827d036e 0x1e623eec7b3027d 0xcbc0d787db01b6 0xc8c1a98537096a) (w 0x1d420d7c475064e 0x13ac0d787998f8a 0xc8c1a984b109d2 0x1e6c010832d064e)) (q (w 0x142429b854708ea 0x61c25940218a16 0x6ec30d41af8306 0x13ae194848f090e) (w 0x105a30dc7c30b4d 0x6bc010479b86b6 0xc4425840218a6e 0x8629b8021061a))) (q (q (w 0x127a0d7c28304f9 0xe241a387c38376 0x1514196848f090e 0x1f6e264876a8f8b) (w 0x843ba84750f8a 0x1f7e1db84168f8b 0x623f0c023071d 0x1e2a3f1c023009a)) (q (w 0x1f9e1c787e586e6 0xf841f480a10fc6 0x1fa419687da8fd3 0x1b14284847509ee) (w 0x1f1401087750e56 0xc8c1aa80188fd3 0x1daa3f5c327065e 0x123c1f583990f1a)))) (q (q (q (w 0x1ac01283e70c86 0xdcc00c838f0046 0x1e3639586c506aa 0xe3c1a384870fb5) (w 0x1e341b18323009a 0x1fa41db83bb0fd6 0x142427c84750f8a 0x1de43ba872b0d8a)) (q (w 0x842a3874f0a8a 0x106418d83628f1b 0x1f8c064809f0816 0xf843f2838f009a) (w 0x1e7435347c587d2 0xe4c1a2840b019e 0x1f141c8838900be 0xf841f483eb016e))) (q (q (w 0x1e3423084e9065a 0x84362872b0e9e 0x14e42a3854508ea 0x69c24640218a12) (w 0xe7c1d183228a73 0x1dfc26487708747 0x163e2b2858e8f1b 0x1cfa3cec1d30415)) (q (w 0xaea3e2c7430992 0x109c34547db847e 0xb2434547e38e86 0x1fae0e986968fd3) (w 0x1fb637c84c90df9 0x114a3f7c0b704f9 0x132438747f18732 0x843fac7130fe7))))) (q (q (q (q (w 0x1ad428584eb0a92 0x12c41a983230966 0x8438387110a6e 0x13ae23a85090a92) (w 0x1c4c275845f0fe5 0x862a480210e22 0x13ae26384cb0ed9 0xe4229bc1030281)) (q (w 0x6a424647e78fce 0x61412180188fe7 0x1fe61d2838e8fef 0x8b42c886230b45) (w 0x3840a7422d8312 0x1fee14582688b47 0xf9a3fec2610a21 0x50a3ffc33f068a))) (q (q (w 0x9641224801817a 0x20162d885be9007 0x201e16582ed0556 0x1a22404c5890285) (w 0x1222405c67f06b6 0x140c27a480d834e 0xbbc3ca81428a07 0x18a431585f0901f)) (q (w 0x189a409c4511023 0x17dc2fa45678ace 0x114440ac5c50beb 0x15862b085aa902f) (w 0x11422b3c5670b09 0x18ac2e045858696 0x206e17788198c52 0x17bc40ec62f0bc5)))) (q (q (q (w 0x20862b185b6903f 0x161c2d9c62b0b65 0x208641085e69047 0x1aee38e86bb0031) (w 0xbba412c81d0c4d 0x1ad400c4827902e 0x1c8400c46b58e0e 0x18142cb46bd8d7a)) (q (w 0x165e05881890ae6 0x1f1a414c32d0711 0xedc1f047c787fa 0x20b640a82ee9057) (w 0x49a417c39d0645 0x105a418c013002e 0x169a419c30d061e 0x1eec28c48358c5e))) (q (q (w 0x20e641a85be906f 0x89c156483b84da 0x15862b08588907b 0x1ace36c86b30031) (w 0xc8a41fc1a70501 0x18ac3144841887e 0x158e2b1858c8c53 0xc4a2c6c07d040d)) (q (w 0x157c2cd48438b96 0x9442cc455f8312 0x1dc10545998626 0x82a422c1d10b37) (w 0x11d427948478092 0x212e02782ba9093 0x812426c3b907c9 0x1cc0a7484f83a6))))))) (q (q (q (q (q (q (w 0xfa2429c11d10a3 0x12d242ac30b061e 0x1f40a7485783a6 0x216e2d985a890b3) (w 0x179242ec45f0965 0x117c27b485f8c56 0x16ac30e880890c3 0x1c9c264872e8b57)) (q (w 0x1aa426386a69013 0x21960d3820a90c7 0x219e16582c90d21 0x21a637c82c90d0d) (w 0x21ae34682c90dfd 0x21b61858311091d 0xafa437c7b10285 0x13c2438c1d1108e))) (q (q (w 0x81a439c46f08ea 0x21de03b887583a2 0x21e61fe83b307c9 0x21ee26584c90ee9) (w 0x1be435280f50d0d 0x31c11e827c90fb 0xd141b983a690ff 0x1192440c38f0722)) (q (w 0x220e0098051096a 0x1a043ab842d0e75 0x7bc0fb84b4910b 0x11cc1bd84c4910f) (w 0xc7418f83a69113 0x2236198838e9117 0x1822306c61d0c19 0xcbc01746098c5e)))) (q (q (q (w 0x223e40c82ec8c5f 0xe3a448c32f0721 0x97c15e48938726 0x2014156489584b2) (w 0x188c2a9489785da 0x62400285911133 0x22761fa85189137 0x12305c62b0c15)) (q (w 0xe3a2a9c5550aa6 0x216c13745558056 0x186c28d489f8556 0x7b40ec461b84da) (w 0x1122450c20b0412 0x60c1054449879a 0x19aa450c8a10302 0xaba451c2890516))) (q (q (w 0x229e17688a5900a 0x22722b2c5650b71 0x2dc0a745b9851a 0x118a454c26d113b) (w 0x189a231c18708de 0x14425b48ab8b62 0xd6c1c848ad809e 0x12c02684b6915f)) (q (w 0x22ce3e5851a9163 0x22d60cc81c50415 0x18ba45bc1d3040d 0x1a620dfc1b5037e) (w 0x8ac27348b98516 0x210621d88409177 0x3241f148bd882e 0x81a1f1c0170f8e))))) (q (q (q (q (w 0x81a45fc1ef03e6 0x8ac15648c1836a 0xc34187841c9187 0x172c31185dc918b) (w 0x175e31185d68bbb 0xe3a463c4bb0a69 0xa3438b48c988b2 0xc9c1fc83229197)) (q (w 0xf9a466c3e907ca 0x23461ff88cf864e 0x1072469c2610549 0xcb41c848d5876e) (w 0x236621c832291af 0xfa246dc439082d 0xc8a46ec029005a 0x1f41c648df87a6))) (q (q (w 0x238e1ba841891c3 0xc8a472c1950449 0xfa2473c3f907fe 0x64415248e9865e) (w 0x23ae21b88d8854b 0x20ba476c1d50415 0x1f41c8482f8742 0x196c328801891df)) (q (w 0x23c631385348ca3 0xc4c00288990b95 0x150413185108b97 0x62e0c580188a83) (w 0xb0244cc23f0501 0x11bc23048f3847e 0x20b6416844e88c3 0x13c247ac3b707c9)))) (q (q (q (w 0xd6c1c448f787ae 0xfa41a083e491f3 0x23f6106820691f7 0x23fe09f834b089d) (w 0x13da471c8e30839 0x12142314901847e 0x241631585869207 0x1232483c8230281)) (q (w 0x13c2484c347067e 0x208c157490b88be 0x243e20083e4921b 0xbb22d5c5ab04d5) (w 0x13b4287491185a2 0x20dc176450f84ba 0x179648285e4906f 0x241608184130f4e))) (q (q (w 0x244e12e82630575 0x4fa3d9c7b30281 0x1f3428d491581ea 0xfa2249c49307ea) (w 0x109420947cd865a 0x246601084f4922f 0xb9a460c8c10415 0xe3248dc54f0a8e)) (q (w 0x113a48ec0510092 0x176248fc411103e 0x141a7855d0b7a 0x248e25f84b09243) (w 0x8fc279492586a6 0x24a61af84b6924f 0x9aa495c22704d5 0x24b609f85618ac2)))))) (q (q (q (q (q (w 0xc4a497c1d711e5 0x1e442d345d58baa 0x1e4640c85348b4f 0x1142408c8110a5d) (w 0x17242d747bf8f7e 0xf8401583e48b5f 0xe3401383889263 0x24d601183909267)) (q (w 0xf8249bc2cd0559 0xd2c0a04939865a 0x24ee1cc84508697 0x14d240fc81f08a1) (w 0x17b430948139026 0x24f618984ff0ba6 0x122249fc1bd04fd 0x173c18949418346))) (q (q (w 0x250e198848e8b9f 0x1f0e24387c3091d 0x104a4a2c2630579 0xd5c46d494781e6) (w 0x12760dd849c91b7 0x104a4a4c0b70285 0x354205494b8206 0xc4a4a6c3e107d2)) (q (w 0x97428845d38ba6 0xbb24a7c4f109ee 0x17741894951852a 0x179e2fb85e68bbb) (w 0x178a4a9c1250839 0x1eec17645e38f42 0x255616c82bc8f43 0x14ca4abc3530645)))) (q (q (q (w 0xc4423149599156 0x240e185890288c7 0x922230c18708c1 0x61c2324249830a) (w 0x91e0c2824688cb 0x7621dfc30f077d 0x6040d641d98306 0x9160c28244835b)) (q (w 0x14423fec4750ff9 0xc341b1451188ea 0x1f9618687e486c7 0x131224fc471093d) (w 0x11cc26144c588e6 0x200e0c288028987 0x1502287c4750a1d 0x5ec0e3454187ae))) (q (q (w 0x13fe23684fe838f 0x14021a7c305069d 0x5f4117450188da 0x12f623584bc845f) (w 0x11721d6c3070759 0x32443c417f82fe 0x21e603988ec88bb 0x2482116c17d0459)) (q (w 0x61c4414921860a 0x233642a88cc9107 0x122adc55b0009 0x155c002455d8aba) (w 0x162ac80048aaf 0x6222acc5910311 0x16540c445918b26 0x164e2e683128313))))) (q (q (q (q (w 0x1332189c5d10625 0x18ac2bf44cd8c06 0x15e630e85788aff 0x16022b6c6070ad9) (w 0x17242b745818bee 0x15ee2e4857a8adf 0x17ea2c1c5c90b05 0x18942c845958c46)) (q (w 0x164e31285928b23 0x6222abc6170aad 0x185c2e741898c2e 0x1630280048b93) (w 0x15d2189c6050625 0x17b42ad45758bda 0x17362f685d28ab7 0x16ea2cfc5bd0b3d))) (q (q (w 0x16f42ae45bb8b7a 0x6060c080188abb 0x620c7c18f0031 0x60c00c4187830e) (w 0x6160c280188307 0x620c6c18d0031 0x1a4c00c45bd8d6e 0x174636080188b9f)) (q (w 0x622e9c6cd0031 0x19cc00c45ed8d92 0x17ee36880188bef 0x65a00cc6c50031) (w 0x440cb400b8016 0x5600a81968023 0x5fa0cbc6b9032d 0x11820bfc4670612)))) (q (q (q (w 0x11bc23244618622 0x119e1e7850e88cb 0x61a287c4750a81 0xc0c2de41878622) (w 0x65e39181968a83 0x17422dec69d0b9d 0x1ccc2e945cf8e4e 0x174e39785ec8ba3)) (q (w 0x17ea2f6c67d0bed 0x1cac00c45f78e6e 0x17ee02788828033 0x200a301c0f9126d) (w 0x2c0c2460584e6 0xb2417646078022 0x125424b87d68c2f 0x188e2e382ee8c3b))) (q (q (w 0x23da2adc55b0b49 0xf3c27b45a5879a 0x1341b1462589e6 0x1052315c38f0712) (w 0x209420946738bca 0xb3421680f90a6a 0x14d42b381408d27 0xbc43dd851a8acf)) (q (w 0x1ae61d484f48d6f 0x188a360c05f0281 0x35c13e4623841a 0x89c0d746c58482) (w 0x1b262678516835f 0x10422f2c5e50821 0x1b36299860309be 0x14ca368c22b1259)))))))) (q (q (q (q (q (q (q (w 0x13ec21682d11036 0x7c60f884c48e47 0x6023ddc4b1096e 0x89c3f74803804a) (w 0x12f42e686008fdf 0x18061ad841a8b9b 0xf923ddc35b0f75 0x3e4366481b8752)) (q (w 0x10b420846cd885a 0x9c1f4482581ee 0x17762ee83ac9107 0xc8a47bc0cf07c9) (w 0xefa222c445088e 0x111e1f383e10146 0x121a25ec5ff0979 0x117c4a745ff88ca))) (q (q (w 0x256e22f84b0926f 0x257628483b109e1 0x20561768815089d 0x257e24783430911) (w 0x20b24b0c2db057d 0x98c28849638592 0x2596219844e84c7 0x91a4b3c33307cd)) (q (w 0xb0415f896984b6 0x25b62c2813e92d7 0x25be285823909e5 0x9f24b8c113057d) (w 0x73c2624973814a 0x111a4bac4b70962 0x20924bbc31d0656 0x9ea412c58710be)))) (q (q (q (w 0xa0c1764979847e 0x110421e832292f7 0x12dc1be81f0887b 0x16740e341f18962) (w 0x37c4b3459d8312 0x25fe06f83e692fb 0x260621982cd1025 0xa0413f82590491)) (q (w 0x26161e587e49307 0x261e20283fb0645 0x259a4c4c499090d 0xde43c5498b81c6) (w 0xb2c176478b87a6 0x263e0888418931b 0x248a4c8c2cb05dd 0x294123492386ae))) (q (q (w 0xa024c9c2bb057e 0x118c2584995847a 0x14a4240827e932f 0x103e40f840e8903) (w 0x13da294c88f0a65 0x2f409f4999877a 0x26761bc83229337 0x13d24cfc23f0579)) (q (w 0xbb24d0c5070472 0xb3436649a3859e 0x269619684868d9b 0x16824d3c3cb0f35) (w 0xf9a10cc2190b22 0xe422d0c32f0fc2 0xd3420747e180ce 0x210c2eb834e881f))))) (q (q (q (q (w 0x26ae21e841a9353 0x13ec28a84cf0a5d 0xc741938446935b 0x26c6025838c935f) (w 0x269a4d9c35f096e 0x1ee44d649a787a6 0x11342f885f30c52 0x146c26b82f0935b)) (q (w 0x113c2688810936b 0x14ca408c4fb135a 0x1f2c22749ad89f6 0x84410a855e8f97) (w 0x26e63e585b8936f 0xe324ddc24b0459 0xdd446f49bd869a 0x26fe02f838c86eb))) (q (q (w 0xf924e0c35f0719 0x10724e1c3bb01b6 0x1eb24e2c3bd0246 0xd4c1c447ad86a6) (w 0x27261dd83e4938f 0xb024e5c3270c55 0x1ff413e49cd8486 0x27462688534939f)) (q (w 0x250a4e9c3310721 0xef44c749d58356 0x275e198848c931f 0x24e21dfc3cb077d) (w 0x276619683e70146 0x1f324edc1b50919 0x1f0a4eec0a7013e 0x26224efc4870692)))) (q (q (q (w 0xdec19143298652 0x20de27d88369313 0x278619383bb07c1 0xf824f1c7f70579) (w 0x16aa4f2c3b7064e 0x70424f45ab817a 0x3e420849e78692 0x27ae22f87c293d3)) (q (w 0x27b601480a30301 0x11424f7c0df029d 0xd6c4e949f193a2 0xf9a4f9c4c90dc6) (w 0x27cc37249f5865e 0x1b8a4fbc4c713e7 0xe3c19889f98992 0x83410449fb8dce))) (q (q (w 0x27fe046817893fb 0x280616182bf0da5 0x1b9a501c0750d65 0xd7c502c6e5098e) (w 0x28260ea84b4940f 0x282e37184c90dcd 0x281c1c88a0d865a 0xafa501c6b31406)) (q (w 0x2542cb4a0783a2 0x79407483c704a2 0x4d409984110362 0x160c40e82ed05de) (w 0xb242fc85ef0b8e 0x165e1c9891c81d3 0x207420883a911ed 0xf1c2cc48f787d6)))))) (q (q (q (q (q (w 0x4cc0d881e506da 0xbb417781e5826a 0x3e447b85bf0afa 0xcdc36f86b10dae) (w 0x15f608386b2878f 0x12e425d84b50dc9 0xbbc4c88a008b33 0x109420d86da91ef)) (q (w 0x13d43744a01883e 0xa543754a0f89f2 0x1c8c50785289423 0xb02391c653052a) (w 0x15143764a0f83a6 0xb241774a138dd6 0x109440b8990942b 0x19d408686da902f))) (q (q (w 0x286622f84b6942f 0x286e1c8839f06c5 0x151c3764a1d871e 0x287e213842d0dba) (w 0x81a510c2cd0a69 0x288e2b282af038a 0x1b4c164820d01e6 0x57c36a81530cea)) (q (w 0x284a512c63500fa 0x114c22883f50866 0x136c21985349427 0x1b742a286e70dda) (w 0x19d436982c902c2 0x18d40af86d502a6 0x27ea26dca250c5a 0x5643298a130726)))) (q (q (q (w 0x58436e811b1406 0x18d403e81530cea 0x18b60908a250bf2 0xcbc1f383cb0fcd) (w 0x22dc50e49fb91d2 0xb44fe4a1d841a 0x4ac003807d143a 0x18b40a980070012)) (q (w 0xfd43754a1d8c6a 0x17e4509844f09b6 0x28745018119144a 0x1b7431686db143e) (w 0x19d40ac865302c2 0xf9226dc63502a6 0x287c4b1862d87d6 0x46405386db0da6))) (q (q (w 0x1b540b086dd0236 0x51c0a9867502be 0x27ea26dc4db0c6a 0x280c509c6e10db2) (w 0x136e03e814709b6 0x28762fc820d1445 0x2896164844f12c6 0x28941e380e908a1)) (q (w 0x1b6c3698a1f0592 0x46c08c867502f2 0x1f436f86b1020e 0x112c26d807f01e6) (w 0x1f450943c785d2 0xf1c5018a13828e 0x28962fa87f0878f 0x285e2198425142d))))) (q (q (q (q (w 0x19d44c084bb13e5 0x48408686b30da6 0x1bb403e811b023e 0x1b5437383990a92) (w 0x1b8a25dc4db078e 0xd3403e84c911ae 0x3cc25d86db0826 0xe6422885ef103a)) (q (w 0x1bb450b84db0dce 0xf1e1e386d50a92 0x46c08f89f70d65 0x15f225dc6e700fa) (w 0x1e444c8457d8212 0x14436985990f23 0x1b9c10b811d009e 0x12ec36d8a1f09b6))) (q (q (w 0x1bb42a786d505a2 0x16661e386dd0a8e 0x294053815d0e45 0x287c16885990d66) (w 0x152c375857d0cea 0x1b9c10b85470dda 0x1b742a786d509b6 0x284c25d86db078e)) (q (w 0x12ee0148208878f 0x136e03e83c713dd 0xf1c0a780d91405 0x1b6a1e3c4db00fa) (w 0xa5440a44db86b6 0xe4c499457d87ea 0xa444d1459988a2 0xbb412985328523)))) (q (q (q (w 0x22944c84253859e 0x136c50042cf8596 0x18a44e844db884a 0x23dc15f85c10586) (w 0x104c08186d303a6 0x1c8e1e386950bce 0x264447b81d30da5 0xafa391c7230b8a)) (q (w 0x74c47b481583a6 0x205c2fc86d30b8e 0x1b9c391c72308a2 0xd6c36d834d09b6) (w 0x154c00d87f689b7 0x13ec0f385590dd2 0xbb429985350362 0x1b6415f82c10586))) (q (q (w 0x94c36f86b10dae 0x17e42e385f10c52 0x3cc1af84db03a6 0x40c36980fd0202) (w 0x17bc40e834d122e 0xf1c34a835b0db6 0x1b5416c881481fb 0x40c33a86d301fa)) (q (w 0x1a5448b80f301ee 0xd6c36d834d078e 0x81a07ec5ef103a 0x83410b863500e2) (w 0x74c15f82c305de 0x1b5437385f90b8e 0x3f437689470a92 0x17bc40e894b0da6))))))) (q (q (q (q (q (q (w 0x1a541a6835b0db6 0x1c445b40fd878e 0x1c8c10682170c6a 0x1b54376891701e6) (w 0x1bac2a685450dce 0x20744a586d301fa 0xd341e386950bde 0x82a07ec35b0db6)) (q (w 0x6a424784db895e 0xb1414782ec8d63 0x1c8e1a987ae851f 0xafc3d7c25b0581) (w 0x1b9426586e291ef 0x138e27d84e2928f 0x1ec359898f0bfd 0xd6c37284cb0dc6))) (q (q (w 0x19d43f38389009a 0x1b6421284330db6 0xd041a4831d0dc2 0xb4a2ffc41f068a) (w 0x14dc041824f03d2 0x15bc2dd82f105de 0x17e42ea85c70b1e 0x85c2108423084e)) (q (w 0x18d436d87f10732 0x1b5402f807106b6 0x15243f383890d2a 0x1b9c26386e5078e) (w 0x1b8436c85ff0dda 0xc741f586df0dae 0x7a61a28341066a 0xe64127c0fd0899)))) (q (q (q (w 0x1b9c1c480710c6a 0x7a41a283eb071e 0x1b720f4ca050682 0x247a0f4c1e907fe) (w 0x3cc15742d3884e 0xf541e584f0866b 0x15be4e38322889b 0x16ee3f8842501f9)) (q (w 0x17fe37086d911cd 0x3cc25782e5057d 0x50433a89df0da6 0x163c50f85450a6e) (w 0x16ec2fc80fd0dda 0x1b8c2ff86dd0fe2 0x1a541f586e10992 0x23e436d8389078e))) (q (q (w 0x1b9c1c7805f140a 0x3f4038863481fb 0x82207ec31f071e 0x3f42b745bb80d2) (w 0x7a437086d9140a 0x11322b7c45501fb 0x17c3f345ff88be 0x215c2c786d30a6e)) (q (w 0x1b9c31a87f10bf2 0xc8c3f2837b073e 0x7a41f586e10db2 0xe7e1e3869501fa) (w 0x1f961c88071074d 0x93e1f58425049d 0x81c2fc82c30c45 0x12ac25784530a86))))) (q (q (q (q (w 0x15142a489df0daa 0x1324371824f0dda 0xf543f283830dce 0x15bc36e839f063e) (w 0x1e2c1c981e907d6 0x7a636c86e101fa 0x124053807b0d65 0xd6c3cd841b0fce)) (q (w 0x1b8407e878b134e 0x7a436d40fd8db2 0xe4207eca0501fa 0xdec25a41e980ee) (w 0x23040d6820a849f 0x113a1cfc1d50707 0xb410544ab884a 0x188e26e89028adf))) (q (q (w 0x14c207eca0d01f9 0xf4c46c44a5894a 0x106c05384168dc7 0x23660d084888fcb) (w 0xe3a4c7c2cb106d 0xdcc1b149a380fa 0x27de11c82ba93e7 0x2662500c2430579)) (q (w 0x280e36c86b30fee 0x283611c850709e5 0xaea509c1a10409 0x1aca50bc2bf014a) (w 0xe3a50fc09f123a 0xf9a513c32f00d6 0x186a514c3e113da 0x121c24784910332)))) (q (q (q (w 0x28ae45282ee8c37 0x7cc516c25b05cd 0x20ee41d82f0945f 0x612518c0df0d79) (w 0xf344ce4a338142 0xcfc1e6c41d0836 0x13c412e8244867f 0x27cc1c7499d89ee)) (q (w 0xf9a51ac8ef13e7 0x23bc4c2c38f130a 0x220251bc32f11d2 0xedc27b4a39865a) (w 0x13c412e84f69477 0x91427b4a3d876e 0x25aa122c3b7147a 0x69c13f4a3d83a2))) (q (q (w 0x60c0c0820a947f 0xc2c18688ee9483 0x1f406f8a369487 0xcb40298382946f) (w 0x20ea522c38f071a 0x125c44d483b8512 0x23a41e583e6948f 0x3643284a49865e)) (q (w 0x2936196848e9497 0xcfe1c8833f0719 0x12da527c32b0645 0x12e425a4a5186b6) (w 0xde41d34a53869a 0x295e115826894ab 0x11bc23889a50eb5 0x235c4c287cc94b3)))))) (q (q (q (q (q (w 0xf643f34985865a 0xcb424643cb8796 0x94013848e87b3 0xcae19583e694b7) (w 0xf9252ec3990ef9 0x272a52fc3b307a6 0x53a3ffc31b0ffe 0x26f24e5c11b0146)) (q (w 0x37451949bd8726 0x1122530c27f04f6 0x12d420d841d06fa 0x298e05184f486fb) (w 0x16602b80591135 0xdde2598377096d 0x1bf435480f50d15 0xd141a3852a94cb))) (q (q (w 0x191c111871494cf 0x4400585d08447 0x86c0054a698eca 0x86c3034a6b843e) (w 0x6041024a6d843e 0x65c008800b0306 0x814024880294df 0x47415f4803840e)) (q (w 0x29ce50b880294e3 0xafa537c01514dd 0x29d60e48a7394e6 0x1a8c00580110b79) (w 0x1ad253bc6a3002a 0x1c340058011002a 0x13cc31287fc94f3 0x31408c814e94f7)))) (q (q (q (w 0x1f2e3e5851894fb 0x122253fc45f091d 0x97c15d4a8188be 0x6f40db82049507) (w 0x2a1e1718992950b 0x2a2610581cd1141 0x734545c4c10965 0x72445f82be951b)) (q (w 0x2a0e12c8a82951f 0x80e0de81b70405 0x2a4621284270d21 0x2a4e34783f50c99) (w 0x19da249c3990925 0x53a54ac6f7084e 0x2a6606f8a9780f2 0xc8a54dc1a50501))) (q (q (w 0x10cc3a44a9d8766 0xae2548ca910cfe 0x87c00a82d5046e 0x12da15cc1fd0436) (w 0x13e435c4a9f83a6 0x221654888848d73 0x2a861f2893101c9 0x296c551c1a90411)) (q (w 0x12ee01184ba954b 0x45420d4aa79466 0x12c0ec4aa986c2 0x6dc0c88a850412) (w 0xd2424f41d9837a 0x2ab6212869e9557 0x1aa426487cd0d49 0xd241a087c0955f))))) (q (q (q (q (w 0x236624d88d89563 0x2ace1af81d5096d 0x13cc05481a90b79 0x2ade2838ab589e2) (w 0x253c0d483bb0b79 0x2adc55a850d0a16 0xcb422f848f0d46 0x73453b450d83aa)) (q (w 0x117c24781bb0a1a 0x16f2286c32d0f82 0xcb424781a906be 0x2ad622f850d096e) (w 0xc7618e850513d5 0xc744a784990645 0x8ec2788a770982 0x6ec351869d0152))) (q (q (w 0x12cc19687c1091e 0x2ad422f850d06ee 0x29dc2608510863b 0x65428584c48a0b) (w 0x189419184990a0a 0x12cc1bb831d09e6 0x1f0424781bb0a1a 0x1a8c34e845f065a)) (q (w 0x12661ad838c863b 0xe961d280710719 0x193a282c347093d 0x2a4124450d87ea) (w 0x60212ec25d09da 0x13da276c11b023e 0x12c10246a388c2 0x9ec05082488f83)))) (q (q (q (w 0x1dc52249eb84fe 0x1f063e08208948b 0x82255ac31d0d55 0x21d255bc1c10376) (w 0x8dc15e4ab980e6 0x11840d08a6e9577 0x7445194abd88de 0x221255fc2bd057e)) (q (w 0x1762560c41f0832 0x13e4132459f8b3e 0xab429980ab044e 0x15fc2d986290266) (w 0xb2441340ab859a 0xffe1ff86e29587 0x27b2232c31108c9 0x11c424e46e3861e))) (q (q (w 0xdd61868374893b 0x2a6a303c0150c0d 0x11bc2fd49ed81c6 0x27ee00689fa8bf7) (w 0x17724a7c873129d 0xc144d445dd860e 0x29160038a449353 0xf2a1e6c8c50799)) (q (w 0x11a430e43cb861e 0x181e0cb86068c3b 0x28f254dc405135d 0x1f451a4a3d801e) (w 0x3a607c80e8946b 0x18e2ab856b00c5 0x260a2abc0231105 0x24093456b834a))))))))) (q (q (q (q (q (q (q (q (w 0xd6c19f4127800e 0xa6c14b8a6e9107 0x4c00b86b4958b 0x2b26011827e958f) (w 0x90453c81cb0319 0x200a563cac7046a 0x257c24f4acb809e 0x6940c0449f8912)) (q (w 0x374520495f94c2 0x1dc2de4a6181ae 0x1ec2aa4acd80f6 0x2b3e519827a8aab) (w 0x13124d6c2cd1359 0x2902568c4b306ee 0x29ac0088ad3802a 0x2b5610d821f032e))) (q (q (w 0x2c00880150bed 0x35c4b94ad78ed2 0x1f44af8a6110b2 0x58c3a949739486) (w 0x2b6e04f812895b3 0x29be16b82d514dd 0x29ea56ec0d504f9 0x11bc5624a7b847e)) (q (w 0x4400a8186958b 0x181a56fc46f0016 0x540c04ae18462 0x2b960cb801115c7) (w 0x2b9e3c084fb0ef9 0x2ba6346842d0e89 0x9961e883cf04c9 0x285c15f80510251)))) (q (q (q (w 0xf4603d89d2879f 0x25d24e9c1d314e5 0xc5e188830d062e 0x25d644484850715) (w 0x4cc05680af00b1 0xedc2784059826a 0x2be1db8930815b 0xafa575c36112a5)) (q (w 0x2bb61608ae105c2 0x9f2577c09f0581 0x2bc611f89790052 0x237a579c0490b79) (w 0xf941f488550682 0x2b260128ac891bf 0x2bd61608049117d 0xaea57bc1a50415))) (q (q (w 0x7cc3e04af595ea 0x2bee11e82ba95f3 0x12ca579c02315e5 0x9f257ecad103ea) (w 0x69c13d4aff81b6 0x104435c85329603 0x2c0e10f8a128d73 0x1aa43e988630fd6)) (q (w 0xb5c16a8a77054e 0x29de0e98b028fd7 0x2b7a582c22b04d5 0xaf2583ca83150a) (w 0x25144934b0985be 0x292e06f8a4a928b 0x198400880150ca1 0x285a585c6610016))))) (q (q (q (q (w 0x2c0c14b0d8392 0x8cc13d4b0f802a 0x40c07a867e9623 0x2c5626586f89627) (w 0x81258bc2db0575 0x1af258cc199038a 0x2c6e00880150016 0x2c7607c81030cdd)) (q (w 0x29a258dc74b1635 0x237c20c4a69802a 0x20aa58fc3b711c6 0x6121a1c3430692) (w 0x2bc27a80a106ba 0xd0c191837507ae 0x238c4628b1f11aa 0x266a1a1c3b70832))) (q (q (w 0x28cc1f2434981ea 0x73e0e78a8a9643 0x249e53d8521124d 0xbb23fec3d50ff9) (w 0x298c13e4a7b8512 0x28cc5314a8b8482 0xdfe1bf84c494c7 0x2c8e3a784c70ea1)) (q (w 0x9c615d82710409 0xc441878319129d 0x2c9e11f84f4964b 0x2ca605480a107c9) (w 0x3ba152c1950549 0x67c10440b38166 0x2cae033838c81df 0x10be218842f0ba9)))) (q (q (q (w 0x6ae0d580d104fd 0x250a596c4dd13d5 0x43c55d49438352 0x122455b849e9577) (w 0x2bd60e88af4965f 0x28fc13d80271465 0x7040e18ab70f82 0x20340d3848f093e)) (q (w 0x2cc605b813e956f 0x14c2599c09f141d 0x1b2631487b90d92 0xac22cdc1d50b35) (w 0x1ac4464b35838a 0x28fc2cd8ace966f 0x14c20d5c1ab034e 0x754103488f911e))) (q (q (w 0x19443a4acf9162 0x2cee21284509673 0x75459ec077040d 0x2d061ad87e4967f) (w 0x6a45a1c07b1141 0x2d1e0d28208968b 0x2b245a34b4980f6 0x2d2e1ae86e2968f)) (q (w 0x29ca499c35b1265 0x12f25a6c2f90602 0xd4c25a44bd8312 0x2d460798858969f) (w 0x129e29a84a70825 0x1ae6314885f0d71 0x8240e28199113d 0x208c0a2489f840e)))))) (q (q (q (q (q (w 0xe6459d4145855e 0x2d4e06085529677 0x24400f83370b95 0x14cc1b680390792) (w 0x50409f844f08a2 0x17d431381350266 0x16dc2d885810ac6 0xb3407a8433055a)) (q (w 0x40c212896c8073 0xdb620f893a8123 0x266c3c985bf14f5 0x172e21389e88793) (w 0x2cd21e0c3c10a01 0x16c4461450181e6 0x29541c64a7b8b7e 0x2fc5a94a558f1e))) (q (q (w 0x2d4e2128532966b 0xf0627283c109cd 0x157c2ca861502fe 0x40c35c417f8ab2) (w 0x157e081883d084a 0xfde2c985e107ed 0x16560f681f50969 0x2a9a2f0c0b70f4d)) (q (w 0x69c51f827b0f82 0x1e9c3f782ac907b 0xbbc2df87930b62 0x70c4a047ef8206) (w 0x146c1e284fe9283 0x9044cc43c58a2e 0x26660ce89ea89ff 0x1a42553c04d0b29)))) (q (q (q (w 0x1daa5aac68d09f6 0x2d662758b5790f6 0x19d25adc28b05d9 0x156c1174b5d8516) (w 0x173c2658018845f 0x25c60e889708ab7 0x82a5afc05f101d 0x131c3454b6180f6)) (q (w 0xb9a5b2c68916c7 0x2d9e15e82c103de 0x1a1c5b4c4c90d15 0x2db6265877896d7) (w 0xd25b7c07b0411 0xd604080830676 0x822040c7950281 0x20e106805f0332))) (q (q (w 0x2660be8099045d 0x1d0a0bec07b1545 0x84c178422f898e 0xc743e9433b850e) (w 0x230218ec8630d52 0x13642284aa380ee 0xafc51682c096e3 0x6643ce4a2d83a6)) (q (w 0x1c44263871296e7 0x2dde263874e96eb 0x1d024ebc1a913ad 0x3dc47f422f845e) (w 0x2de624d848c91ff 0x72410ec21d040d 0x1994263866696f7 0x228c508865296fb))))) (q (q (q (q (w 0x228c46586569423 0x8840ce82089197 0x67449f820896ff 0x65c0088b0e9703) (w 0x2d3e25f8b4e961f 0x2e0e00a80110251 0x255e258830d12ad 0x2c6e17182df1635)) (q (w 0x23fa5c2c28b0efd 0x21cc3b248ff884e 0x13e420f87ca90e7 0x29a63b28a688f97) (w 0x1dc25c3c18104f5 0x2ab43574b8996da 0x1a2c1688780955b 0x2e3602481289717))) (q (q (w 0x2e3e34580f70e85 0x2e0e5878b830581 0x14525c8c1a313d5 0x2e0a234c46d08d2) (w 0x24096446d8c0e 0x6145c3412d800e 0x2e0e11c82bc8a2b 0x2e1e00980170b9d)) (q (w 0x17b25aecb5d0d1d 0x2e4e008800b002a 0x4400580150ba5 0x1d7c39687d6972b) (w 0x10943a047d78d8e 0x12fc4ab4b978ef6 0x7b458749578646 0x2e6607a814083db)))) (q (q (q (w 0x54008800b0d75 0x2e563b08b949737 0x1c0239ec73d1735 0x1a2a5cdc65507ea) (w 0x12d25cec7810866 0x277c1f34b9f9112 0xcb452c84ef1743 0x14725d1c4770f9a)) (q (w 0xc7c205451d80be 0x36c0718186974b 0x2ea62638778974f 0x2e861968a591741) (w 0xe3a3f0c35f0fc1 0x2d2c4144bab8a0a 0x1f0c282893912ee 0xcb452c89a513be))) (q (q (w 0x2e82282c49f08ee 0x64c5c8497788ee 0x2e4623884869697 0x2b8a5d0c32d07cd) (w 0x2b8e00881970016 0xf941f483410815 0x1f9e18687e68817 0x1bd25d6c32d11ae)) (q (w 0xe43454a95952a 0x1bf439686c70ebe 0x1f9c1c84baf8f02 0xe601c86868fcf) (w 0x1dcc35f87250eb2 0x70424446f98df2 0x12da5d9c1a31763 0x1a145c94bb58306))))))) (q (q (q (q (q (q (w 0x18c41cc868a9727 0x7e60fc837e976f 0x2bca1bfc07d1599 0x33c525414d829a) (w 0xd0e23883429497 0x1eaa16ec2dd1575 0x8c44a244718142 0x25160048a628f57)) (q (w 0x12f22e6c46b0b99 0x23144d544bd88d6 0x53604f814c9357 0x18c24a2c0171289) (w 0xb4a531c63d084e 0xb5453442d381f2 0x7dc5684abb85ae 0x1a1c07c873e959b))) (q (q (w 0x213e0ce884e95e7 0x127a5dcc23d0309 0xc5c5394bbb834e 0x21b441e431783a6) (w 0x132c3b94bbd834e 0x132c3b74bbf8ef6 0x1f942e84bc18eee 0x2f161cc86429787)) (q (w 0x1d0258acb150df5 0x25325e3c73f0996 0x1dca4a6c30b0632 0x2f2e3c08bc98992) (w 0x20424ccc1931331 0x6ec2824bcd884a 0x6ee4d28a4d12ee 0x141616680f50559)))) (q (q (q (w 0x26b240dc3eb1035 0xa6c4cc4977885a 0x1f4e3e986a88537 0x26b658e8b130d3d) (w 0x2d625e7c23d15fd 0x152417c8301062e 0x2f4e0e48b0e97a3 0x253618a830f1299)) (q (w 0x20f411e823114d9 0x9c25eac1a704f6 0xbf41798ac50392 0x21b455b846f17aa) (w 0x2702138cbd1034e 0x12ca179c35f173e 0x5409d81cd03f2 0x5d4205832114be))) (q (q (w 0x1be42648bae802b 0x2abc00a816702eb 0x2a404d80a50466 0x2b3c4b985151466) (w 0x153c2a4894d16b2 0x9c414d8301168e 0x1f4a00ac22708c6 0x540b5815f02ea)) (q (w 0x561388549044e 0x2bfc28a8acf16b1 0xc045a3854f129a 0x2d6200ac01508c6) (w 0x9040c28175967e 0x542a48b25168e 0x5d428a41f98602 0xc045a381f915fe))))) (q (q (q (q (w 0x562a48015164a 0x520fcc24115fd 0x562a7879905f2 0x69c43683011079) (w 0x60c5684015802a 0x13d41ea840a84e3 0xeec4e1824101b6 0x5617f80148537)) (q (w 0x12d41c681f51111 0x7541af8077040e 0x174c26485ce85fb 0x54225855085ff) (w 0xd6c0f887e48643 0xa0405489828817 0x20f65218a408df3 0x60a4a6c06d02f1))) (q (q (w 0x297e15f82bd047a 0x2abe08e81130cdd 0x2b1608c810b0bd9 0x2bfe08d81070fc5) (w 0x118c494c92916b1 0x12fc04383a6967f 0x81c1c6878f00aa 0x7541af84b500ee)) (q (w 0xc84043c44b16b2 0x2e7e1d884f4968f 0x2b7c191850b046a 0x2a8c3ad84bf08c6) (w 0x1e3c25a84b70b2a 0x4c5ac84c91006 0x13c0248051001e 0x2652285c321168e)))) (q (q (q (w 0x8f41604b4781b6 0x1ee44da4baf83a6 0x26d62fc85f30b8e 0x114c26c84d50d6d) (w 0x24943e346b7936a 0x9f433184631652 0x1adc141829503f2 0x1c3c4048b5901b6)) (q (w 0x255a387c4c90eb6 0x11741dc8463135e 0x1ed406a83e51386 0xbfc3ad870f07d6) (w 0x545ac88090992 0x142e28583210896 0x174c387c0d710b1 0x1d6e2858321010e))) (q (q (w 0x23043dac5950449 0x5645ac880312af 0x1f8c164857d0cce 0x42408f86fd0d16) (w 0x144024804f023a 0x26d63898013001e 0x8342fc807d1445 0x1a2c4b1844f0592)) (q (w 0x41c57f862d0dfa 0x174c04f80a70232 0x1d6c0798713136a 0x18723adc50b002a) (w 0x594322461d858e 0x174c5d78b5892c7 0xb242be49b58a16 0x291a511c68b0fc6)))))) (q (q (q (q (q (w 0x104c28d801f0086 0x20743dc85370f4e 0x17cc16382c50b1e 0x113c2be85f90bde) (w 0x11f2523c2950206 0xc94158841509c2 0xe341c781c5069a 0x8340418393040e)) (q (w 0x17f42fa82f108a6 0x187c2e38565103a 0x17c28d86210c32 0x13f42bd80b2864b) (w 0xe6c22987cf0bf2 0x15cc2ae80610066 0xc4c2ea85db0ad2 0x125c24a85c90b26))) (q (q (w 0x14dc3d3801f064a 0x108421182950206 0xa3c30e4033948e 0x1ee42df851b12a2) (w 0x108401985890f26 0x288c0978a470846 0x199c14a829b0efa 0x1b1c00a87130896)) (q (w 0x1d0c047875f0e5a 0x270c4d740338dfa 0x117400b87c70646 0x9041dd89188167) (w 0xcc059892508c6 0x1d6c354876d0ec2 0xc845ac84eb0a16 0x113c532834a8067)))) (q (q (q (w 0xcfc20f844300be 0x1d84019835b0836 0x26d45ac85d3002e 0x142c3ad86a9010e) (w 0xee4059429b8642 0x354231862d124a 0xa6c1f587a51386 0x112c04385d316b2)) (q (w 0x21e28587610642 0x4411a83b11231 0x12fc26084630646 0x12d425b8aa30f1e) (w 0x13c0098b5909d6 0x1d8419080510092 0x25ea059c0870a16 0x171c50b8bcf0586))) (q (q (w 0x113c5ac85f903a6 0xcc08781230fc6 0x174c04f80a70c5a 0x5438980870166) (w 0x17c1a540338a16 0x22f420f878f089e 0xcc5ac835b0f36 0x5c04f80a70c5a)) (q (w 0x1d8419080b30ba6 0x3cc285875b0d52 0x1cc2d14033810e 0xce019878c810f) (w 0x612059c0531361 0x74c16084b7061a 0x2bf4567429b975e 0x281c52f431383aa))))) (q (q (q (q (w 0xc964198bb48643 0xd2e05280a709ed 0xab21cdc0db163d 0x17142db82ed035e) (w 0x11760d28b42835f 0x82410581bd17a5 0x125603e883c88fb 0x2e7a270c1d10581)) (q (w 0xec446644fd8a12 0x2332284c39d105e 0x142e4688017153a 0x15ce187830b07c1) (w 0x27022c9cb9113bd 0x61c52645db80ea 0x17f619689d91452 0x2d2a1d7c3af105d))) (q (q (w 0x3cc461461d9282 0xc341a888e68c3f 0x20a41af85fc8eb7 0xf3c25b47cf8b42) (w 0x250606c89c8907b 0x127a138c18d04e1 0x9c20c5c1810316 0x15cc5274271830e)) (q (w 0xcbc4bf482b9056 0x46408e85d292a3 0x25fe03a85d292f7 0xc8a4d7c1d10705) (w 0x26724d8c7610e5e 0x2676188830f002e 0x12c204ec09d0169 0x232c36a40b586f6)))) (q (q (q (w 0x9c01183e6936b 0x272608184109383 0x181230dc28d0c35 0x85c32046058142) (w 0x277e14f8adc93b3 0x161c2afc5b30abd 0xf1630a83c4940f 0x1c4a30ac16701c9)) (q (w 0x131c37e47e98fd2 0x12ec4b34a238df6 0x278e4b889e2948f 0x61a2ddc1a90b75) (w 0x6845bc4a4f821e 0x43c0c182ba94bf 0x25c64b889e30fee 0x2a624f1c113149d))) (q (q (w 0x7440c14a4f8216 0x8341618a7294cb 0x7545d34a9d85da 0x2a7654e82f0959f) (w 0x1f6a56ec94d029d 0x180a57fc99f009e 0x60a455c9771156 0x25de14089ed01b6)) (q (w 0xa041418227112d 0x82a44bc1a7147e 0x8f413b81850046 0x2bde0118af69687) (w 0x6b2418c8311189 0x20844f448c5804a 0x20f60e9883c9697 0x17f25bcc3511051)))))))) (q (q (q (q (q (q (q (w 0x10943a24b919382 0xfbc1f985d4973f 0x14dc3ca898c975f 0x3d40408a14976b) (w 0x2856033838e8103 0x1df25e7c0e313e9 0x6f44cc4bd1842e 0x2f56046838c97a7)) (q (w 0x4fa5ebc3b90f99 0x24e05c80eb0126 0x2f6606580c50ba1 0x2b2a5edc1030e89) (w 0x2b6438a4acb801e 0xd141a088f895b3 0x2f760d2879c8683 0x2f7e5b080770309))) (q (q (w 0xe42577c23d15dd 0x2a9c1054be193e6 0x74413b8ae1040a 0x2f8e07186b4954f) (w 0x9f40d2823d0301 0x23040084be584fe 0x123a5f3c1d1151e 0x2341d34be9834e)) (q (w 0x2fb6517820697d7 0x2e008800b15a5 0xaba008c22b0df9 0x26d20f0c1eb03c2) (w 0x132c3a741eb9422 0x74c54e49b58e9a 0x2b4e10b82ee953b 0x71e1a7859f038d)))) (q (q (q (w 0x10540ee804506d2 0x179c15882ad1392 0x139c308860f0aca 0x10b435c40458206) (w 0x8760e6821c83bb 0x10721b4c0f71335 0xb6415f459f86b6 0x2684053818e97df)) (q (w 0xb5c10d8a7297e3 0x1e4c0a04bf38392 0x6845d88a1297eb 0x81c46282049763) (w 0x2fde0548246918b 0x2d825fcc4270825 0x1bc1c74bfb8352 0x3be03d80ee80df))) (q (q (w 0x2ff629a84a30825 0x28ca459c8b312c9 0x2ffe3ce8a0f0052 0x226a5fcc0f917f1) (w 0x6cc00e81e304aa 0x3b4178809301d6 0x2cfc2e940938286 0x6940d38a170fb6)) (q (w 0x78e0e98b588367 0x2e520d9c1a70366 0x6740d982df05c6 0x2e5412f827c8367) (w 0x9560ce876115c2 0x22fa600c4b316b1 0x16fc3c9814100be 0x1aa413e82831222))))) (q (q (q (q (w 0x69407982b312f6 0xb5c38981b30f02 0x6ce12a82e10d16 0x6cc47984631801) (w 0x69c12a81f703de 0x69439783208367 0x24a42e942558366 0x118c0d28255014a)) (q (w 0xb5e0d987db034e 0x24a608781130ba5 0x72415d81c905ad 0x78c57d42d78366) (w 0xb5c570884b0ba6 0x6cc0ce81a70ec2 0x2cfa0d9c1a504aa 0x7440d98899147e))) (q (q (w 0x2a140f98b9483c7 0x6cc12ac25f040a 0xc820f1c1e303a2 0x1c397820b0092) (w 0x78e0d981d103c6 0x28fc5ac807b0f39 0x78c11e85d30366 0x1d8403d847c85af)) (q (w 0x78c11e85d30462 0x6cc14081b305ae 0x24e04982ec8367 0x3742e9897b09c1) (w 0xb0206bc1b301ae 0x74410181e38092 0x80c4bb8a848407 0x9cc13a872f172a)))) (q (q (q (w 0x19411242038366 0x74416bc7c10416 0x1cbc4bb820a8643 0x13860d9827304ea) (w 0x13840118b470ba5 0x64c0d982750642 0xbb2101c203052e 0x95415d42978f2e)) (q (w 0x9d413982030392 0x1242e942038366 0x9560d9820b15ee 0x83416a87a30e25) (w 0x1cbc45f88030016 0x3cc35482c30ec2 0x6740d285d30092 0x2dc06b82c104aa))) (q (q (w 0x1aa212ac1b315de 0x29b40398713101e 0x8145a1805f041a 0x95411882770416) (w 0x2dc3b0872f0586 0x2d0a118c1b315de 0xafc13b820b0092 0x6cc39782310576)) (q (w 0x119455b8b588463 0x956397823103a6 0x69c37184611201 0x9d60e881d312f2) (w 0x8c40d9820304aa 0x9d457785d28463 0x95610181b315e2 0x9d606d80e30ba5)))))) (q (q (q (q (q (w 0x123c13d83311465 0x1cbc2328b59034e 0x9560d982550406 0x74c5778af70ba5) (w 0x35a12ac2550366 0x1cc10581b304ee 0x2a8a06bc25503a2 0x2b82190c25503a2)) (q (w 0x9543b0832115f2 0x954438820304f6 0x9540e881e28407 0x78e10181b304ee) (w 0x78e0f1887504a9 0xb0417780f30f2d 0x2dc16181e3041a 0x9dc354825503a2))) (q (q (w 0x35c38982030366 0x9dc12a81d10576 0x8c42a682030366 0x1c0414586ee81af) (w 0x19fc4a586768367 0x40c37e41e38cde 0x153400a42038e86 0x18a425282aa802b)) (q (w 0x20941b442318b66 0xaae411850484ab 0xc8658288391319 0x26aa1a2c345074d) (w 0x1296346874506ae 0x138605b805f1309 0x1d123cbc4c70eed 0x2dc4c247a39106)))) (q (q (q (w 0x5ac32348258eca 0x1dbc264877c9073 0x21c61ad878e9097 0x74c10381b50f39) (w 0x22665fd85d090eb 0x16aa536c0a51719 0x75c53845ab8512 0x11d4239854283af)) (q (w 0x106c224841c88e7 0x11dc54f855a8893 0x2e1a538c30d030e 0x61413b8a7110da) (w 0x20645a94a71847a 0x123c5ac481985de 0x9dc11f879d08ca 0x29c401582731592))) (q (q (w 0x93e1b9824e84e7 0x11561c784551101 0x29c63898b8b05dd 0x9ce13982771089) (w 0x293446b835f08c9 0x21160e984b284ef 0x2b860db8895161d 0x2bbe565808d1239)) (q (w 0x2bc6185830d0721 0xdce1c88373071d 0x2d4a155c2ab1229 0xab426fc9c909be) (w 0x161c2d9885f0c52 0x272621285370206 0xfa2139c27304fd 0x2be619683bb01b6))))) (q (q (q (q (w 0x2bee059891d0581 0x25145458ae10501 0x267c47981ef047e 0x27b2545cb27014e) (w 0x109c4b64b27847e 0x77438c85470e16 0x1c2433c813f0b0e 0x211c1604b3f8d32)) (q (w 0xbba423c1d1047e 0x2d0e024804f11fa 0x109c2284b478b7e 0x17d435785470d42) (w 0x2d4e2e085c503ba 0x2d4c177820d1595 0x1e4c09f8aaf0d3e 0xb0c009823f168e))) (q (q (w 0x474079839315fe 0x4740928b3f024a 0x2bfc16180f30226 0x2dc11f8afb0726) (w 0x11841ef8900955f 0x11d45724afb8722 0x68c24284f30f56 0x12c029839115f6)) (q (w 0x2abc479892f03de 0x68e57f823f108e 0x2b8423acadf1091 0x6dc11f88f303de) (w 0x14ec49341ef84be 0x2b7a3d5c23f09e6 0x6dc12f87ab15ea 0x2bfc0d1828104fa)))) (q (q (q (w 0x22fc56f41a3847e 0x2a2c14081b704c2 0x8fc13e846f030e 0x19bc0ee86ae84bf) (w 0x17043c981410d3e 0x7742c348478b7e 0x19e438487190282 0x17c42382ed0d32)) (q (w 0x3cc091811904be 0xb0c0f7853b05c2 0x2a2c1308adf0506 0x6dc23781a3030e) (w 0x2c3411f828104fa 0x61c545826115be 0x9f40db81a308de 0x6020f7c23f0502))) (q (q (w 0x1eac187899f0696 0xa0413e81ef1202 0x24020f7c1a3047e 0x11c40c18187061e) (w 0x1b8c4bc425f8fb6 0x97c5d389010f56 0x5459381a303de 0x7be0ca8a868347)) (q (w 0x9ea12fcad30c8d 0x3740a7427384e6 0x11d623a8b0e8e33 0x2b123d5c00f1289) (w 0x4c56547db823a 0x21262b98a28908f 0x2a2b9c5730f9d 0x5ec2ce400b832e))))))) (q (q (q (q (q (q (w 0x65e0098aee82f7 0xca2cec11d17cd 0x1cc2ce45138a26 0x32e0658a968b3b) (w 0x1f3e17182df15bd 0x5f40e0807b1755 0x1a523f9c3310fe6 0x26241c648b99172)) (q (w 0x157c2e0478f8f1e 0x14da480c2cb1322 0x1612493c2cb140e 0x1c022c2c537084a) (w 0x25c2497c655052a 0x205c34c494585ca 0x25e634f86970d5e 0x23122bec4270af9))) (q (q (w 0x90c27b4989839a 0x6d449f499f8776 0x22e645c86ac927f 0x1c4a0d9c1b30da5) (w 0x199a503c6e7170a 0xf542884a2982ce 0x2a1e145898c87ab 0x18ca545c2cb0791)) (q (w 0x25e434c86a9042e 0x25e602f88008c67 0x219c33b82d10e05 0x219e5ef820a85a3) (w 0x219a3c8c2cb0f21 0x69c0638a3303aa 0x2a7a54bca3f1602 0x1f242284aaf86a6)))) (q (q (q (w 0x255e03e89568f93 0x255c0e6893f0449 0x60a4abc015011a 0x16341048847005a) (w 0xcbc17f4ac580fa 0x3844ab4acb814e 0x13c2ed835f0706 0x2d645628acb000e)) (q (w 0x13e053807d1012 0x51c0a9845507cd 0x22bc477835f0256 0x1f45ac80a7009e) (w 0x176e5748784828f 0x28cc04f818709ed 0x24c41b083e50832 0xb5a4abc7df076e))) (q (q (w 0xc0bd42d783aa 0xa543564003845a 0xcdc0f2422d8c9e 0xeec57c86a283cb) (w 0x208446143378482 0x208611588aa8d47 0xaea455c4c913b1 0x19da4ecc2bf14da)) (q (w 0x2c4c37a80f7163a 0x17962f2813e94db 0x12aa562c4c90d0d 0x1342fe4acb87d6) (w 0x2b4e2d08829071e 0xa5433a80150cf1 0x7942274ae1851a 0x17bc17782ed08a2))))) (q (q (q (q (w 0x161c3c9857f0b7e 0x2b8432641e58592 0xc4418684b695c3 0x2ba654e8ae583a6) (w 0x185a577c45f0695 0xff41f248a5914a 0x11345904afb8762 0xc661d883190c4a)) (q (w 0xc8a57fc5f506d9 0x1bba4d3c9a70682 0x9b4589c05f16e6 0x163c2d788010f4e) (w 0x114c26a851a963b 0x2c742fc862109ab 0x195c38b86d503d6 0x2f438b83f50e26))) (q (q (w 0x2c4a310c6570daa 0x16bc400826d160a 0x18e2589c0bd0b1e 0x1c4c3f8849900e2) (w 0x2c4c2fc84530726 0x1c5c1fa86210e12 0x188632b81eb0daa 0x155a31cc959055d)) (q (w 0x1fdc5074557876e 0x2c4e16a8b8292b3 0x7a216ac2d513ed 0x2c7619689f786be) (w 0x148c2c94b218bfa 0x2ac41914b27890e 0x131c3884ab18bfe 0x2d1e0818414967f)))) (q (q (q (w 0x2d625a9c07b17b9 0x68c5a9846513aa 0x2dce292827296a7 0x2e0e35587dd0ea5) (w 0x1e9a5c2c2950d6d 0x15aa3cac98d0f2a 0x22c1c7456b8012 0x38c1978881005e)) (q (w 0x1ec0d28209179e 0x1c22e4b878a96 0x28261af8a0888bb 0x2e36051809f0b3d) (w 0x26be0038077135d 0x2eae038832d071d 0x270a5eec4c90d0e 0x29d20fcc1f90a4e))) (q (q (w 0xbc416182d1041a 0x69c34349c385da 0x1a2c1398a758992 0x1a2c53a827a97bf) (w 0x28cc53a827e84f7 0x24345867d04f6 0x211c28a427b801e 0x16fc177820d034a)) (q (w 0x9fc11382ad0b62 0x19e4168867d04fa 0x15145ef86770a9a 0x19ba5f3c0f304f6) (w 0x16fc3c9813f01c2 0x19e416885ed1686 0x9ec2a28bdf0a9a 0x2d0e5f380b701e6)))))) (q (q (q (q (q (w 0x2f9c5a180dd024d 0x29d434540dd97be 0x2f9e26386889687 0x17b45a1868b10f2) (w 0x2b2438c4b4384f6 0x19fa38cc0dd1686 0x131c40b868906fa 0x1a043188bb7042e)) (q (w 0x1514348868b0a96 0x12c033854d0cf2 0x23f43f7437d809a 0x15402e84490cfe) (w 0x19bc1be854505a2 0x152c2a686790e32 0x1565ef867701ba 0x15434581d517cd))) (q (q (w 0x14c53a820a80ab 0x3741be868b00aa 0x106a02acbdf0cee 0x19fc2e2836115fe) (w 0x131c3f789910d12 0x1a2c02a8631042e 0x19dc2a282d10d22 0x1a0433c80dd17be)) (q (w 0x1c64337854b0a9a 0x1765c385ec80ab 0x106a02ac27b00aa 0x114433f841f1016) (w 0x17d42a58681102e 0x151434889910b8a 0xa9c093854d0cf2 0x78a06ec4a1027a)))) (q (q (q (w 0xe3424c834d110a 0x3741c98bb700d6 0x4f4153854b0d02 0x1a444c885bf103a) (w 0x2f9c2a686790a8a 0x202c3f2406b8d16 0x27c420680dd883e 0x17d42e086290596)) (q (w 0x19e426389910b8a 0x1a0434586910a9a 0x1a320f1c5450a96 0x19fc53689011186) (w 0x16c403585ed03c6 0x152c34089910b7e 0xb2c15380550cea 0x153433c85450d22))) (q (q (w 0x134c478406b827a 0x2dc20f1c8c30b62 0x78c346855f0be2 0x1a0433f888514da) (w 0x15433a868b0a96 0x151434882cb054e 0x78e09e854d0cf2 0x1934064840911e9)) (q (w 0xb2c02a86750792 0x153433c85450d22 0x131c405427b83c6 0x9ec079841d06c3) (w 0x78c206868b077a 0xb2c038889e84f7 0x153433c85450d22 0x15433a868d0456))))) (q (q (q (q (w 0x1934204884c86fb 0x9ec1be80b7017a 0x18c410680550cea 0x153433c868b042e) (w 0x16ec56241e383c6 0x85c31881e30bda 0x19e4345806b041a 0x3cc454406b8a9a)) (q (w 0x20d42d882af03c7 0x193414482ed0b7e 0x81c0cc81c502b2 0x85c318806d0412) (w 0x15433a868b041a 0x19e42a286910596 0x9ee035866f0a9a 0x6640e281e3059d))) (q (q (w 0x15433a8209040e 0x1a444c885bf106a 0x78e2a686790a8a 0xa240f1808d17b9) (w 0x1a2c03681590c9a 0x15433a854d0cf2 0x24ec06e867e80ab 0x15431884c71676)) (q (w 0x17d4345854b0d02 0x151434889910b8a 0x28da02ac54d0cf2 0x9ec02a85ed0d0a) (w 0x2b7202ac06b0cde 0x153400487db01b2 0x1f453e406b8a96 0x1ae02a867700d6)))) (q (q (q (w 0x1b62a6854b02ed 0x2a3c06eca2d17cd 0x1514345854d00e2 0x1ac02a867700da) (w 0x13243e6868680d7 0x1ac04f80a70d16 0xe4c5138bb680d7 0x1a240e98bfa80db)) (q (w 0x17b434581e3898e 0x2b1402a867700d6 0x78c34340558d16 0x78e345806b8992) (w 0x9ee02a835f16c9 0xc4c0f484850b35 0x1a2c2a284c90d0e 0x2d8c344827b00aa))) (q (q (w 0x2a441db8ac080ab 0x19dc59c863084f7 0xbc44c6820d042e 0x19e42a286910d16) (w 0xdf602a82830a9a 0x11441c98b2b176d 0x1a041be85c50bea 0x253423e440d8a96)) (q (w 0x1a145c982a1036e 0x112602a854d0a96 0x2a0c23ec1d317cd 0x3ba2ddc0550d16) (w 0x1542a682a3037a 0x17142fa859881df 0x3bc1508b931386 0x1a042a2867d170e)))))))))) (q (q (q (q (q (w 0x16ec02a82830cf2 0x1a22077c54d0a96 0xb0c4438629118e 0x19f44e18b0d0b82) (w 0x19e42a286910d16 0x17b42a680550506 0x285a150c40d01de 0x17b415082e708fa)) (q (w 0x15342a285bb01de 0x27c2077c40d0d16 0x17042e286290bea 0x1a2c2a5868105da) (w 0xb4402a82830d22 0x1514077854d0cf2 0x230c3ef868c81df 0x15742bb8baf0186))) (q (q (w 0x114c00f8097000a 0x17d40a0813f055a 0x16fc2e287930b62 0x19bc168867706fa) (w 0xdc08f81250b2e 0x19e433d86710d06 0x3cc34884310a9a 0x1a042a28a910836)) (q (w 0x16077841f0a96 0x149409389d7028d 0x1f942f6841b082e 0x154077841f1522) (w 0x152c34080050a8a 0x1f9400285ed00d6 0x1a04077841f1522 0x162a2868b0a96)))) (q (q (q (w 0x19fc442881f122d 0x1a040f185ed0246 0xd342a286910a96 0x1a2a061c00500a2) (w 0x30c1c98bb717ba 0x2fd2061c54b0d02 0x270c54785bf00be 0x1514345867d01ba)) (q (w 0x30c141854d0cf2 0xd82061c66f00aa 0x1a042df881d122e 0x1514348868b0a96) (w 0x112206ec005069a 0x151433e80dd1386 0x154141854d0cf2 0x1ac3ed40dd8186))) (q (q (w 0x1a2c06180dd112a 0x2a3c17340c380aa 0x13444a8053057e 0x15400280c301e6) (w 0x17206ec5450a9a 0x22542a28b67047a 0x153402a80c301e6 0x9ec228405d81ba)) (q (w 0x2ca42f6824700da 0x152c34085c50bea 0x22542a28b670a4e 0x153402a80c301e6) (w 0x2f9a02ec05d01ba 0xbb410682c313a6 0x1a2c33e805d05e2 0x154141854d0cf2))))) (w 0xbb 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2312457168329756901889176383086632),(2,136902754926620),(5,1026919682631073934),(8,837732760126152755),(10,1581239),(12,1053922586415644778),(16,139104664576106),(25,1117019163707097185),(26,5517469059042582719095983793340422),(28,313085700048734962697023739630431429214239),(34,284758249185828961997027688479),(39,1035943926127911067),(42,136901546967068),(44,3166841946425577600608726120151796729356886022),(46,136901748293660),(49,19948530483311984024567814),(53,842258901285871644),(55,114362498146449),(64,2398342468350616248334),(65,3288653839),(67,100615985512587),(72,37782510941179011878084630),(73,29233222134314316329596799643072931737703702249482),(76,282270278373146871828672757766),(78,954879131560116373),(85,8458230325794783856397525666996250),(86,134156727894235),(87,133605361385607),(89,13960044683),(90,1058470171273437386),(101,87421510426759),(107,12550856816),(116,7159938205905548295122350609023005),(126,14564114486),(150,981886983952621703),(162,18136064199188363872485390),(163,1035943925255495835),(166,85222285762590),(186,15436480651),(189,32040223802813787805122570),(190,15503589511),(191,4125806661722910743014263376384913609589063714),(192,873790146729820294),(193,873792345753075846),(194,873796743799586950),(195,124804368777350),(196,14647165183078376472610),(197,74961924229789240857280646),(198,873793445264703622),(199,873797843311214726),(203,10403061899),(209,16308986039),(213,8671010152822389268633),(214,1035927981128999046),(215,129361814882671981649944602),(217,9150449853955188408377),(221,136355684081890),(223,797230052844617863),(227,3911052058432744284170),(231,1139539913509134509),(235,1058449279075737739),(236,128655344214185),(238,1032515441575152628214060523546),(240,1414190210337841178),(242,47688082829932397457944366957449158682),(244,13557612683),(245,1116998272919207993),(246,1026919682966642856),(247,9335142475223409205418),(248,1135036313882042570),(252,136905506611347),(257,981886980864598043),(268,277328793864097631546246447120),(270,129204227285134),(273,1089968424253653008),(278,9150296712868308394014),(279,15705260122),(280,126035128903319903525101618),(290,8966135553747634798738),(292,1089973376486105234),(295,129206643695786),(297,14020966716625669070901),(298,37782289539703984942719001),(302,134704335896755),(303,96722994441883035487445052),(305,1135043461982617789),(306,7859263338288086687922),(312,9298217465724473000070),(313,102816686727334),(314,100615448510576),(315,1089998114557902987),(327,1441187618846318617),(328,1441220608355999797),(331,2398346976348290105366),(333,71032730672954526699438214),(338,1116998273120706712),(341,4611951758295274070038),(348,68915893003516762278486159),(359,4611978784841981575194),(360,1135009371148263485),(361,3579078226249758760989),(362,1094480824873951402),(363,8670834500341220032651),(366,102816485187731),(377,9298217453631455740043),(382,16913358987),(383,126453636219014),(393,138554237534347),(395,1135036311331627184),(396,1094498968560287878),(398,16308748318),(400,37783174906860530037088278),(402,581900130890490747562029564038),(404,136904701657289),(405,127008090169494),(410,1414215499172503594),(411,133606367748243),(413,1441187618577784849),(415,8412701696993644462222),(416,129207314882761),(417,133606300934298),(418,1008925627570028688),(420,10551803352778528759833),(421,133605830647955),(423,1486246156249423882),(433,1053962173263995018),(436,10551947467966604615705),(438,1585388572453380113),(441,13758939278),(442,1026942225639629000),(443,129207784546474),(447,9799065630),(449,1035927981263011974),(461,8966144560946687983763),(463,8671005642622873198726),(465,1026937277300359313),(466,15101149329),(470,1522279351851835410),(471,8412728727938398822594),(479,1089990971155439762),(480,921139219441970303187357696050),(482,1010272715659251607974130942004),(483,12215115830),(484,2398346975798534291481),(485,125358889918606),(486,8412701700842472407194),(487,65893947393870761792094364),(488,15503802503),(490,1135043461982658740),(492,15571148966),(497,8412661165696778182803),(507,297135835857880420980431011864),(511,8412728729038447386818),(517,1135036313882026131),(519,7489814993673575350352),(535,123315045737123898500644930),(542,8412710713539151020189),(546,9335079443521531822237),(547,1089990971088339142),(550,133605831155925),(554,119310300348558),(558,128655344197767),(560,15705358563),(561,16242229475),(562,16242262243),(563,136355885244595),(564,206716307021912),(566,564566551271195428713596698780),(568,103366643605651),(569,139103590645948),(570,8965928365623847772328),(576,75264229494205337832972438),(585,36574175471427282584936465),(586,87420973432966),(588,129207314808974),(590,128108541313191),(591,1117019716348870822),(594,4908925024818504155233116794601500),(595,7708172341677700124820318760296474),(597,1585335794821455960),(605,11812397191),(606,277331515939561726010775109666),(609,138554371817644),(610,138554371571884),(614,217710819360870),(618,113652014096600717775798328),(621,1058470720626278542),(623,517286689366230118061172669833153459150879),(624,127008894017551),(625,13651153631026661310546),(629,1884267),(630,8080547694432385982598),(638,139104530112690),(639,1094498968963309715),(640,1414224301640867890),(641,1139547611231568050),(642,11585118260681968443421),(644,8966144564246968025238),(645,1026944423790035091),(646,5829855740962542395422),(647,136355885326525),(648,1135043461982617780),(649,1035928528602734689),(650,7158165463545855164550),(654,194073399123990),(660,4612208486566060326968),(667,1288079525166702606),(668,127558852591799),(672,80273610948675),(681,14351864145614343323654),(682,13959880839),(683,133605360787591),(684,14315123789751604543522),(685,1053968766440915078),(686,15089733908562725388294),(687,1032515439619671655611281924127),(688,1292563883072307222),(689,3514655),(690,3547451),(691,37782916774041236120223758),(693,1089973376687194247),(694,3481873),(695,109412816633991),(697,129208120180944),(698,3318037),(700,3449113),(701,3547417),(702,36573585121556136433262617),(703,3416349),(704,3514653),(705,3547421),(706,37782510941179011878084622),(710,11812552863),(711,3547423),(712,14499591230488700059682),(713,1117019716349272262),(714,129206173704365),(717,15771943051),(718,1026923531458568331),(719,129207314825370),(720,14497218695),(721,100615985512590),(722,133605831188693),(723,2892087),(725,2398324455051618361358),(727,3547447),(728,3383611),(729,3416379),(732,13872496542762679066649),(734,711649014735487006),(739,3547457),(740,14647165200672710262850),(741,12765583798204147130397),(742,277331515939597768003812868140),(743,1035908187906162790),(744,1089951383434608754),(745,80273610948720),(746,15052993570294320398402),(747,3187019),(749,9298249004116675018845),(750,34458075586179676921987090),(752,1288112512663248927),(753,2842945),(754,3394610782210705539094),(755,3514715),(758,702641815480746012),(762,3514721),(763,1116972981198831736),(765,1090000867430719627),(766,1040450274198634630),(767,1094503917571219669),(768,129207382007962),(769,11585118278274758623261),(770,102266997989527),(771,1026919683100868776),(772,3383667),(773,3416435),(774,3449203),(778,58337386122903750878314630),(779,1441187618846343197),(781,571996609764109550677863374870),(782,8929264587446643253417),(783,11585253399457786454071),(784,5030619471559233034823523358998559),(785,124807925784691),(786,133605831123122),(788,3416445),(789,1053962173532438726),(790,14094090329),(791,747680011046158471),(793,5111707020012651614580096153288734),(796,37783211921946417352228890),(808,684627416971264024),(825,1292583126337929242),(841,4612172457219889520669),(849,12802558334100885135386),(856,8671010157771130781831),(857,819735405792378934),(858,864771402066083904),(859,4464621025927824416824),(860,1032515441575152628765896966170),(861,981864992377716826),(862,1008886590141939808),(864,157239759593498),(866,1094475876803010707),(868,1042471548207216034318083653688),(870,940939013525403965817992208413),(872,34758794281953104282992662),(881,116009685147786),(892,8929174493463661822102),(903,100615985512595),(913,15772262545),(926,981883686357368922),(941,1026944424797216971),(964,126453434687504),(965,1026942225639678146),(966,16644882552),(967,8744783628215158063246),(968,4612172457769041354800),(969,3383583),(970,37782289463144991978414102),(971,133056611369073),(972,15436873824),(973,129207382008018),(974,129205166981262),(975,9150621011629736509529),(976,207262304403512),(977,599234011818615493126381256794),(978,1117015863091658841),(979,1288079525166702614),(980,86447346669393529881427990),(981,134156727279763),(982,129206374768782),(983,851283146058317978),(984,157784281120816),(985,3579064711049407315982),(986,8670879547333214011536),(987,16643981415),(988,3449209),(989,1135036313882026188),(990,8264979067335235330075),(991,173179591688272),(992,11812520075),(993,9150625517433353994438),(994,15436824666),(995,1026940025743884441),(996,29319845686885279542362138),(997,9039899958162292932664),(998,15503868054),(999,1139535512979595432),(1000,1035907085978312785),(1001,15436333086),(1002,711647912471961630),(1003,33853022344527157685223464),(1004,8486484160886587252763),(1006,3579064711049407315990),(1007,133605428519114),(1008,129205905006731),(1009,981870488190722141),(1010,120960977551507),(1011,1026940026280788110),(1012,864776897878794299),(1013,869298644481982494),(1014,15436562490),(1015,455617246170867498827846647839),(1016,1585329197751664657),(1017,16644890759),(1018,15436611648),(1019,8965991420966902775942),(1020,123708346867854),(1021,11437526296992653131814),(1022,1135043461982658745),(1023,128657491828886),(1024,1288059732078305294),(1025,873795096142897298),(1026,2629947),(1027,4611978784842518511658),(1028,1884355),(1029,914316493377454108),(1030,127558852821175),(1031,2398346971950243561486),(1032,37783396492999085485949016),(1033,4612172460519632535612),(1034,129205234262170),(1035,37782510941179012280967216),(1036,37783211944481458322112560),(1037,10067058771),(1038,3383643),(1040,37783396492986988307603485),(1041,2580767),(1042,1089998112947060759),(1043,3579082725450198777904),(1044,15503851722),(1045,73450766964291902237212876),(1046,3579082729848245289008),(1047,1026944424327389378),(1048,986395533261389980),(1049,14765744323),(1050,3383607),(1051,37783396492985339442855992),(1052,1089977223232765968),(1053,2398324453952576495638),(1054,71032730812568866141749404),(1055,127005875388566),(1056,9335079443522806939842),(1057,14315123807345938333762),(1058,129758144512187),(1059,11812429963),(1060,118760544723082),(1061,16242229362),(1063,1058448729051627689),(1064,87421510402187),(1065,102815008735371),(1066,1597590),(1067,129758144315579),(1068,10671571094),(1069,2580791),(1070,1094504467595583658),(1071,3416411),(1072,1094503917571162290),(1073,15704768542),(1074,127005875323022),(1075,873796745410429074),(1076,8486340029205837258813),(1077,8929061886975671803965),(1078,15503745190),(1079,2398328957551734079502),(1080,129207314751630),(1081,15369650290),(1082,129205167005838),(1083,12550799499),(1084,129203757637771),(1085,1917031),(1086,8486340030308973068315),(1087,842274297670213779),(1088,1008925626831339662),(1089,8670996655768073355406),(1090,1135030266030686301),(1092,138554371612844),(1093,123159598211216),(1094,127007552815239),(1095,4612208495362153349176),(1096,13557153927),(1097,13288718417),(1099,69822218266651494795665434),(1100,8929264556657632952434),(1101,2028404384168011861222355525255174),(1102,87421510336535),(1104,1053944578527314058),(1105,1116976274834137143),(1106,19647258443769736394416154),(1107,2398346977999235399706),(1109,1035907086716248113),(1110,129207784136843),(1111,129207314727054),(1112,129207784038539),(1113,37783396443450692887576605),(1114,9529810983),(1115,129205167063182),(1116,9150449851754554531870),(1117,13651108582383788974135),(1118,76472970792326687528386754),(1119,12684992654),(1120,11409891470),(1121,11585073225236054728730),(1122,1035927981665894568),(1124,15101116558),(1125,1116998270905163831),(1126,1026944424193130646),(1127,14497161366),(1128,15101141142),(1129,9150688548034176155800),(1130,133605361270938),(1131,15503802510),(1132,136904701657257),(1133,1058469622188753101),(1134,14094229639),(1135,1026942225169875094),(1136,13960298655),(1137,120410617782426),(1138,864790646137094288),(1139,1026944424662892738),(1140,14094090375),(1141,8412728729038447247554),(1142,129203757498507),(1143,13557612703),(1145,1094477526070542490),(1146,133605361385622),(1147,102816485294234),(1148,129207314809030),(1149,14094508182),(1151,3579078226246335963158),(1153,133056142303399),(1154,3394610777814538117142),(1155,173175161962510),(1156,127007620407462),(1157,1099011915513651410),(1158,1292566082363932698),(1159,136904298872982),(1160,1441220604597829661),(1161,134702725243050),(1162,1288061931101593622),(1163,12765709902292852490266),(1164,1139544310481829994),(1165,1013413832088191132),(1166,13959913611),(1167,3579082731499056414746),(1168,32039338462675541940060166),(1169,1139539913509396685),(1170,139103993348301),(1171,601676641603635984366515249166),(1172,842259452384034928),(1173,1396214294534086678),(1174,2066283061724846440470),(1175,9150422813657874776121),(1176,14497235079),(1177,129207314808967),(1178,111063963197575),(1179,623996742166823858302160109778),(1180,15503917266),(1181,1585329197751697425),(1182,2515308503280075497729613917339700),(1183,100617193595030),(1184,133605159592083),(1185,15503999111),(1186,9335146982671662686342),(1187,128658296979510),(1188,157240296464398),(1189,12765561280205473407007),(1191,9298276039463033012434),(1192,14496817287),(1193,986403780672577675),(1194,869297544366366874),(1195,8966176086696251818178),(1196,73450914385104508235628678),(1197,1094504467595583690),(1198,139104530219221),(1199,7158165463546727645322),(1200,1139516821147566234),(1201,86321931354128),(1202,1585335794821431325),(1203,127008089751687),(1204,1089975025887764626),(1205,8929066404872709161106),(1206,3579082725447916797974),(1207,1139544311555645621),(1208,8965991421517195616390),(1209,101167351980170),(1210,623993417178062015559204397198),(1211,7158160957199126675594),(1212,1288108112200589337),(1213,842260551895662704),(1214,127008089825415),(1215,716152614698401904),(1216,4612172460518827057181),(1217,8929061901822569136274),(1218,127008895058062),(1219,1121521666105114818),(1220,8671005642625155178664),(1221,127008090022023),(1222,1441220604597854264),(1223,37783396492985339442847800),(1224,1441220604597854256),(1225,8929070911221921120426),(1226,842273746773524627),(1227,1090000867968205002),(1228,1089973376754573481),(1229,1288059732078313497),(1230,133603750527158),(1231,133605830910099),(1232,1121529911972421813),(1233,13960265887),(1234,15571149026),(1235,8670996655769617268930),(1236,32040223946946570214768650),(1237,8412701696994047139994),(1238,981871590654828571),(1239,126456388042891),(1240,116561924391024),(1241,129207784571019),(1242,128658297323616),(1243,123616834470152191827386402),(1244,36574286124867380446683161),(1245,282280554205729115229634494482),(1246,9530122315),(1247,13960298511),(1248,14496686215),(1250,1094495119531794579),(1251,129206576586950),(1252,309519770017737200168606097422),(1253,986404327542382734),(1254,1094477525197996179),(1255,76171477324280667164786838),(1256,14020088508101262188604),(1257,1058452577677959344),(1258,127008761110663),(1259,15571148935),(1260,65893393987035604224016527),(1261,1044962120431968425),(1262,15503417491),(1263,136901480038553),(1264,133605159936147),(1265,1022419930287661190),(1266,133605361385673),(1267,136355079987377),(1268,12765561280206010277917),(1269,8929061902373466046630),(1270,12282380423),(1271,87421510336647),(1272,114860939934229745460019260),(1273,8634058122828555862154),(1274,14496743559),(1275,15772205195),(1276,126456051933238),(1277,125354393059463),(1278,11141234737),(1279,8265082702908995371160),(1280,1094478076094660755),(1281,601707171482019217629267410998),(1282,15704965174),(1283,1116998272918880313),(1284,15839617163),(1285,15436529718),(1286,1121529913046163637),(1287,129205167079578),(1288,1116992773347090489),(1289,127005405561001),(1290,114362498031755),(1291,103366643761299),(1292,1094503917571096746),(1293,70730204169233127588348042),(1294,13024040860175338709018),(1295,7674665275017640591414),(1296,14020088505352482938909),(1297,15704997946),(1298,1932106369059192849),(1299,13959831687),(1300,106113409089560),(1301,2398346977998698528794),(1303,9298023808193931911324),(1304,8264857500385557954656),(1305,873796744135131270),(1306,1053962172860981386),(1307,15302123655),(1308,1040454673788698766),(1309,133605831172274),(1310,1089973926375932043),(1311,127005942538390),(1312,873778601589293190),(1313,1597599),(1314,13960134795),(1315,127008089964679),(1316,14295416967),(1317,87421308977176),(1318,15503999142),(1319,102815008792711),(1320,129207784661162),(1321,129204025663563),(1322,1008927826123030670),(1323,11437499272096421175334),(1324,1876070),(1325,127008760782983),(1326,1089933788496666641),(1327,136904701427881),(1328,7158160946752423837834),(1329,8043483056850581823504),(1330,873801143523885190),(1331,1121530461661241528),(1332,1089970077414260850),(1333,1026926829993599111),(1334,8043618172539943247899),(1335,8412584596256037666984),(1336,11807051219843796566064),(1337,873801694353686698),(1339,1058472918978617513),(1340,864790096045736000),(1341,11843327642267988451354),(1342,842260551761551502),(1343,1094503917571063974),(1344,1094503917638443174),(1346,12416532649),(1347,11806479223652350386231),(1348,837764649587949706),(1349,37781330205429360616488985),(1350,139103993348269),(1351,102815948292238),(1352,1135026963334570077),(1353,9150287705671201398812),(1354,8265123232005697019962),(1355,71032915171921012888641670),(1356,10671571079),(1357,136905439789257),(1358,11806974659751722885176),(1359,129207784521915),(1360,7969939295830436675730),(1361,11409891467),(1362,127008761053319),(1363,581900734135753303782293954699),(1364,1058466873409249419),(1365,136355079987368),(1366,9298140884736309698590),(1367,129207784546491),(1368,73450914551760238665105602),(1369,15772434571),(1370,1058472916629209118),(1371,1117019716349083831),(1372,102816149659787),(1373,8929093430319905046642),(1374,8634098642579342327975),(1375,7158183480143924879494),(1376,9298167934925336166493),(1377,29319845686888028321480733),(1378,126454307102748),(1379,601696894284350885131875041344),(1380,101167351849095),(1381,1585386374235431003),(1382,9298226495469085237418),(1383,1058470719284142231),(1384,1135036313881641130),(1385,1040450275138650306),(1386,1026926829993599118),(1387,1116991675178483832),(1388,1089958528649265216),(1389,8043492070650799120522),(1391,124806650757288),(1392,702645112874147868),(1393,1026919682631073959),(1394,15772180667),(1395,1135040155125457008),(1396,1441281085924712504),(1397,1058466323049701515),(1398,68915671624569631903293594),(1399,1094503917570711699),(1400,1597582),(1401,8486484144393913065499),(1402,102816283992203),(1403,100616723685511),(1404,133606166421651),(1405,133604958216342),(1406,1135036313881682090),(1408,127005942538418),(1409,127006546411689),(1410,11437499272096421175318),(1411,1022419932166848682),(1412,1139513522210095258),(1413,810742502202212376),(1415,1026919682631098536),(1416,828762948898177171),(1417,1094480824873951386),(1418,128658297012282),(1419,1139516821147631786),(1420,11811512359),(1421,9335061411529963667552),(1422,15772475531),(1423,1094500068474699926),(1424,1058472920522178694),(1425,15705309280),(1426,138555110088899),(1427,127008761389254),(1428,14496981139),(1430,6863017558368784269427),(1431,1117019716348854414),(1432,157240296464410),(1433,1058448728715878547),(1434,117570471175457090184601610),(1435,127007552839815),(1437,12987070839973862924305),(1438,11812552843),(1439,128655746277440),(1440,129207382007955),(1442,1053969318881083527),(1443,12765556771658043711519),(1444,12282364039),(1445,11621863147636018077725),(1446,106665581437098),(1447,139103993176234),(1448,10671538203),(1449,12550856839),(1450,9298248970029465772060),(1451,15705358442),(1452,1917158),(1453,1441218405574606903),(1454,9150404801458388541468),(1455,5276061572045281157142),(1456,11409866887),(1458,15704752156),(1460,10469826588),(1461,15436316700),(1462,136355146301543),(1463,11812520071),(1465,1121524412870746278),(1466,15705047104),(1467,128657893761120),(1468,127008291553485),(1469,102815948218510),(1470,15704719384),(1471,100616656527502),(1472,100616656568462),(1473,599230684689707058318578761750),(1474,4464621025927824416793),(1475,16711606407),(1476,136355147202680),(1477,1134992875521056829),(1478,129207314342035),(1479,981870488190181403),(1480,1040450274198675594),(1482,98967590600816),(1483,9298212975316300472413),(1484,1288061931101593614),(1485,9150422813660022513722),(1486,1134992875521319005),(1487,8929205985121317691485),(1488,15503917206),(1489,1117026313754271894),(1490,9150593986187239162008),(1491,124806851911818),(1492,136355146301553),(1493,15503851665),(1494,1040456872812511374),(1496,127008761004201),(1497,1040455771018895529),(1498,37782289463144991978414094),(1500,7158178974346951868550),(1501,1117019716348993704),(1502,127005942538416),(1503,138554170458236),(1504,133056612319346),(1505,73148129640476875603099762),(1506,8633724806971932811345),(1507,128658297274458),(1508,138553901154417),(1509,16913318012),(1510,37783396492999085485940824),(1511,14497013895),(1512,1089933786348920849),(1513,1089973376687415465),(1514,111062553862286),(1515,127008291078291),(1516,8928940288138948984946),(1517,8929205979070312210459),(1520,1053962172860842122),(1521,7084373966059203543104),(1522,7158178974896976216202),(1523,128653330358300),(1524,127008761233591),(1525,1008921229187940529),(1526,76169411036724689747804302),(1527,869297543829495962),(1528,616567588965839938867956891782),(1529,106665581437101),(1531,1089987120515678387),(1532,12765583798203610259485),(1533,15503540359),(1534,940939006552453628518105317402),(1535,71031550081317866168238218)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577891,get4 s2577891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131c405842513e1 0x17042e286290bea 0x1a2c2a5868105da 0x1402a82830d22) (w 0x15142a6867905a2 0x64c472400580ba 0x166c2428ab280ab 0x131c26486890d0e)) (q (w 0x2f9a02ec0770722 0x176345805d06be 0x13c434584c70041 0xc64288406d8776) (w 0x8ec278800500da 0x17400483bb09ee 0x30e0d48b2e80db 0x17b403d8b690d0e))) (q (q (w 0x1b6002805d00da 0x127a061ca5b0185 0x2f9a06ec4890386 0x1b6562806d08be) (w 0x3be20f87e51109 0x17b2093c0d10bd9 0x1b4345419381a6 0x64e064819280db)) (q (w 0x13243448b210d0d 0x1a2c0f1c67d098e 0x2a4c0c983e7065e 0x64e1f5800500ba) (w 0x91e4e0868513f5 0x2d74190806b0ced 0x91c05b80e30cea 0x1b4346868b000a)))) (q (q (q (w 0x1a2c0f186910cf2 0x170c16186c883c7 0x74c54e8a170b82 0x153c2a381e2848f) (w 0x64e1f581930d02 0x53c14082b70415 0x20da0f1c079034a 0x1a042a3869105a2)) (q (w 0x1a3c036868d0d6e 0x17b213dc193000a 0x131c0358689048e 0x1a042a3869116aa) (w 0x1b402e867d0d6e 0x9ec0c980050d1e 0x2f92035c6790d16 0x17433e887f024e))) (q (q (w 0x346068856a824f 0x17b40638a3f16d5 0x2b845ae812701a2 0x14347806b0506) (w 0x1ae33c806d00ba 0x1fcc1ad80ef0bd9 0x131c4088689110a 0x153c340868b00ba)) (q (w 0x64c002868f16d6 0x1b434685490d22 0x2b34259400580d6 0x134c26c881280bb) (w 0x16740e887ae80d7 0x147c485406d957e 0x190c10b871081a3 0x49e1b9832281df))))) (q (q (q (q (w 0x2eb20c9c0bd0f4d 0x49a123ca5900fa 0xec4093c32d14b2 0x2841f4427b9272) (w 0xa8627884f508fe 0xa0449f825903d9 0x4aa1b0c1fb12be 0xdf622f8aef115a)) (q (w 0x1df2206c4c70efd 0x2bf418b4417898e 0xe2a02ec1d300ba 0x17ec47688891206) (w 0x2fec0c3804900a2 0x29dc55d8a17057e 0x118c0e9873317e6 0x4642e8431780ba))) (q (q (w 0x1e403985d08717 0x112619885d08863 0x2f44cd828d0ac1 0xd6c4998bc288fb) (w 0x12ce0698ba088ff 0x74c53e88991095 0x544435807d03ae 0x13c6161815b0e2a)) (q (w 0xb0c0a981d710d5 0x1446014879c83af 0x75c11284c11411 0x81c46085490e2a) (w 0x2c820ebc1d500e6 0x212c48181a91102 0x55c0a98225151a 0x81c174873310d6)))) (q (q (q (w 0x212a260c8c10416 0x205408c85d10352 0x75c161820b0982 0xa541fa86b683af) (w 0x55c3a985450f06 0x5240eb44c190d6 0xb0c26081d3102a 0x52627886690efa)) (q (w 0x5260a485490e29 0x95c00e82a90131 0x4fc076826b007e 0x2f414688010b72) (w 0x1c5200ec3f50e62 0x743748015170a 0x163c2bd85af0f72 0xfd422985f90be6))) (q (q (w 0x1be431686b6803b 0x2a5c06389950506 0x1c543f9859b0ba2 0x1e0c3998015034e) (w 0x1df4264876f0a8a 0xfac2598b208133 0xa2c35b40ed8e66 0x1ba407685490e2a)) (q (w 0x1e0c00e86690132 0x1df4264876f0a8a 0xe645d58646803b 0x1dbc00e80998726) (w 0x1d4a00ec77d0992 0x524355801d0a8e 0x75e20b87768293 0x17445198119141d)))))) (q (q (q (q (q (w 0x1e4288426b8e66 0x1b2135c1d704d6 0x47400387330eca 0x2e7c3c2426b84d6) (w 0x17c106880e8553 0x5443a884f0e2a 0x283c4b582c3154e 0x3c05b8765102a)) (q (w 0x240c0f4441783a2 0x22b402880490f3a 0x75c13586ab082e 0xa4011879c84d7) (w 0x17445198b32882f 0x1ccc13581d7082e 0x14144118b9884d7 0x130641289148967))) (q (q (w 0x71415785b70ac6 0x212c07a82cd040e 0x1aac34686ff0f0a 0x16fc3c984c089e3) (w 0x130610682cd05de 0x12643a98265105d 0x107c2ed84330f36 0xaac2c382270156)) (q (w 0x131c3bb8825122a 0x2b5417d82f50efa 0x13c442584c10e2a 0x3d43c287330eca) (w 0x99637f868d0d56 0xd6c03d80771785 0x131c20f85db0eee 0xbd43be8a690156)))) (q (q (q (w 0x1c5410f821b05f6 0x1a34166820d05de 0xe841e640ab8f0a 0x11fc1ad8753014e) (w 0x107c2ed84330f36 0xaae34687850eca 0x5ec04280310cd1 0xec26884d302e6)) (q (w 0x4d429a875303be 0x131c3bb82ab1276 0x1df434687850ec6 0x1c403b86470ba2) (w 0x162c2b686290afe 0x2ac10280250bde 0xabc0e287930b7e 0xb3407a85870b66))) (q (q (w 0x5437482291732 0x1e14346805f0966 0x2f4432340318d56 0xc438a82ef00e2) (w 0x17c5cc87930b7e 0x1a3416686ab04ca 0x2b62018c7850dfe 0x17bc042c2ef08a2)) (q (w 0x13442f4881d0b8e 0x176c07c86930826 0xe341a684990e8a 0x1ddc106807d059a) (w 0x2ae3c2868d098e 0x1d9407980f90f45 0x16c0e341738e66 0xabc20981df0076))))) (q (q (q (q (w 0x15fc2d9885f026a 0x17042f8808480b7 0x82c5fd84ec810b 0xabc3a281c51106) (w 0x1d9404285b300b6 0x1f43bb81730e66 0x272c08f8448838f 0x176c3cd8883115e)) (q (w 0x23432381c7083e 0x1dbc3bb80ab0726 0x1d9410684c9098e 0x1e1434682cd0e66) (w 0x5cc3bb40ab80fa 0x85c16781c7898e 0x58c0b087150c8e 0x274404241df80fa))) (q (q (w 0x1ac2d885b30c4e 0x1d4c21981c7055e 0x2ac10381c503be 0x1a34166807d0efa) (w 0xc601887850dfe 0x22bc1ad8331132d 0x1742042c07b025a 0xc2055c111022a)) (q (w 0x504355412d82de 0x4b20e3c05f00fa 0x226a096c52d054e 0x83c00f80610172) (w 0x191c0a0813f051e 0x5a40b686ab0cd2 0x1cc4365803102ae 0xbb40d882a70ec6)))) (q (q (q (w 0x16dc2d885630b7e 0x1c5416782cb055e 0x21205cc52d025a 0x11fc2e8810d1112) (w 0xd6c55487e50836 0x14b420f84250e8a 0x71c412813e810b 0x4b40aa86aa825b)) (q (w 0x77e22885f90b1e 0x10cc3e44229810a 0x1dbc114868d059a 0xe6426387770992) (w 0xa9c10d82230efa 0x8a617480b90ea6 0x16c42fa862713e1 0x20e2132c2af0b6e))) (q (q (w 0xb3434681df0732 0x77e05c875304ca 0x2ac26386010eed 0x10cc212868d0e8a) (w 0x2e43a981df083e 0x212c3be822902fa 0x1a340e680848157 0x1ac26384330eee)) (q (w 0x158c0e382070efa 0xb2c10682af0b6e 0x1d4c0558715059e 0x28aa055c2a70172) (w 0x1c5405587850292 0x2e6106877d0f2e 0x3b61fa80ed0cd1 0x2e405585490f09))))))) (q (q (q (q (q (q (w 0x71e14f827c8173 0x29a20efca5d0445 0x74c5078a1304b6 0x8a612c883e8447) (w 0x9961c8805317c1 0xfd4147c5450f05 0x69c4ca42ab8cd2 0xc5c16d89d2859f)) (q (w 0x1ec1c842f58e66 0x12da17dc35b065e 0xbba18bc8ef1206 0x17bc22881df10d6) (w 0x109c2f4881d0b8e 0xd341ad874517f2 0x83403e820b062e 0x4be0eb812f054e))) (q (q (w 0x77e4c885e3122d 0x1df43c18a110d6d 0x212c15588650a8a 0x77e03e81df0f0a) (w 0x1d140ef81550e29 0x82c18b834d06b6 0x5440eb820d00fa 0x2e40e2812f0d1a)) (q (w 0x21645fd838a8173 0x74c3be84c90ede 0x2f820efc26b10a6 0x216409081190892) (w 0x214c0ef8bc100fa 0x36442c41df84d6 0x1bfc05c80f3062f 0x4bc346438b83be)))) (q (q (q (w 0x75c5ec815103aa 0x3cc1c58431029e 0x4be0ef86ff0172 0x66443c8a990ba1) (w 0x1a340aa87151076 0x19a407081730dd2 0x10c40a780b7025e 0x2e407981d70716)) (q (w 0x2e610681df0dfe 0x75425d80d90ba1 0x1742097c0b90b1a 0x754083884b02fa) (w 0x4bc42c41df8b1a 0x77e05c81df025f 0xa342fa87b909a9 0xabc3c185b70b6a))) (q (q (w 0xaac0a485450dd2 0x212c3c281a70efa 0x77c34681730156 0x71433481d30dfe) (w 0x2e403e82090b1a 0x9ac42c417383ae 0xaae0168be083bf 0x10c42e881d30412)) (q (w 0x77c09081191006 0x77e05c87331572 0x52438a82171455 0x714018815b0efa) (w 0x77c37f81510b1a 0x5cc05c81590c8e 0x75c09780f303ae 0x1ccc5238b208173))))) (q (q (q (q (w 0x7bc2a8412f83ae 0x274c0e9822317e6 0x5260eb844b0e66 0x1bfc07a81030949) (w 0x1f1c20384090292 0x1d940a088010cd2 0x75c05c86ab0e66 0x4b20a4c12f0dd2)) (q (w 0x1ccc3b2888317b6 0x52402f88b70dfe 0x5260eb80b90d56 0xabc00ec01d0f09) (w 0x1d1408181738156 0x22dc0e286ff1106 0x1ccc3b2805f040e 0x16cc0eb80b90d56))) (q (q (w 0x2ac00e41df8b0e 0x81c41281c5028a 0x1e1200ec0b90d56 0x1fc459d80ed051e) (w 0x40c00e80710c8e 0x763be80b90d56 0x1c420d836d0c8d 0x1ccc3b2888306b6)) (q (w 0x1c412f87148157 0x274c45b82f50586 0x2ac3a2801d0dfe 0x16fc0eb87330efa) (w 0x5240ef87930bde 0x51637c87cc803b 0x191c10b886f016e 0x17c0e9877d00e2)))) (q (q (q (w 0x1c5410482050506 0x7400a81a7177a 0x212c0eb80b90d56 0x1e6c2a282a8803b) (w 0x24ec076841f0f06 0x5cc37f41498fe2 0x1c410388b7038a 0x29c3be81490c8e)) (q (w 0x1e4c2f785870b66 0x211c0be85d1025a 0x1aac425801d01e6 0x2e0a00ec1d70172) (w 0x112c3b287b309c2 0x13243b780b90d56 0x13243b780990efa 0xe4c2b940998efa))) (q (q (w 0x13243b7809907d6 0x1654042412d8efa 0x1a34055835b022e 0x109421985ef0e8a) (w 0x1aac09f896d0f26 0x15143c2801d0172 0x1dbc04c80ed0f06 0x216096877d0992)) (q (w 0xfac04280b71741 0x1df4264876f0132 0x2661ad8594810b 0x205437f81030e8a) (w 0x7405c86ab03e6 0x279a055c08501e6 0xcb40ff848d0a46 0x13243b789851742)))))) (q (q (q (q (q (w 0x1df405b801d0eca 0x21d45af871481db 0xb0c12d8a69043e 0x1aac0e988150582) (w 0x3cc00e820d0172 0x3b607680ab010a 0x110422184c50969 0xd6c441841b03fa)) (q (w 0x3d4081868d0e8a 0x1d9405580ed0dfe 0x7405c86ab0e66 0x760eb808501e6) (w 0x271a042c1c113b5 0x2c8447380ab873a 0x15404281ed17f6 0x1d4c3998765065a))) (q (q (w 0x1d4c0b6816f003a 0x1df43cb8031003a 0x10044f3848c8063 0xcb44c28ba103fe) (w 0x1d4c3b2803104d6 0x743a98547003a 0x20bc4e34031825e 0xfe42638777065a)) (q (w 0x1d943be803111ce 0x7600e87530e66 0x212a018c1f3160d 0xc415d401d803a) (w 0xc60d382051602 0x69c383823d10cd 0x1ad2042c01503a6 0xc404f8af7115a)))) (q (q (q (w 0x74c042883f141e 0x543da4085802a 0x2c0454281a7040a 0x1ad4432804d00ca) (w 0x19641f80db002a 0x1c1c03281d512ed 0x1964f68015034e 0x81455281c3158d)) (q (w 0x2e60d38015177a 0x7b453c81f510b9 0x117c11a80b90382 0x69c00a870d1502) (w 0xb5c51940b980ca 0x8cc12c89831592 0x69c38687070c0e 0x5404280b900ca))) (q (q (w 0x4b605487cc81db 0x6544f582490c0a 0x1940d3886501da 0x3b604280b917a6) (w 0x7b41198be31305 0x1c345e980ed03aa 0x19404281a7002a 0x18140a240ed8172)) (q (w 0x19405c80ed177a 0x545ba81a7010a 0x13d429088d280cb 0x2e603287f4810b) (w 0x3b626e84650375 0x20a433184c90ccd 0x239c4178b7d06a6 0x4be1fc86610cb6))))) (q (q (q (q (w 0x2c020a2c32d15a5 0x2c843314149844e 0x196c26384c90cca 0x199c097800702db) (w 0x5cc525885882e7 0x19444be804e832b 0x292c1f383e5014e 0x13e0ca812f02e6)) (q (w 0x116c32e822b0089 0x250c17d83a90ca6 0x199433189311316 0x4bc26384c902da) (w 0x74027864f0cce 0x117c4a1404f8caa 0x13240b686650cc6 0x4bc333804f098e))) (q (q (w 0x270420b89fa809f 0x1984263816d0cca 0x13e333812f009e 0x1ba0b6ca7f0039) (w 0x1be1d18323064e 0x720b9ca3b0039 0x298c22741958abe 0x2f402741c18fe2)) (q (w 0x70e1d4890e809f 0x720ebc4f70039 0x10343bc41df8a06 0x88e02881e883df) (w 0x9264ee832d0bee 0x9663db89dd0ee1 0x9263c68bfb0491 0x17c03e81430d59)))) (q (q (q (w 0x203c1618a168287 0xae438b820d00be 0x17dc3b48259040a 0x1f43568aa300f6) (w 0x4b4160425b9182 0x96412d80b70f1a 0x2a8c460807b0bee 0x1f1c5578b6c825b)) (q (w 0x1da405e866b01e2 0x50a04dc09b0e6e 0x26c13785ad0ac6 0x1cdc16082271466) (w 0x66403e86ad150a 0x68423187710372 0x1ec2fb8259139a 0x6743758aa31182))) (q (q (w 0x1f34462409b825a 0x28cc0548ad703e6 0x285c16088f7047a 0x1cdc004800f04b2) (w 0x1ec0c640a98136 0x2b5c0f988bf167a 0x26c39b88f7057e 0x7204dc2490152)) (q (w 0x14ec13140a9939a 0xd2c27986251402 0x18a45fe40f18486 0x954345412d90be) (w 0x1e0433387430dce 0xb2c15641438d52 0x216c15841b98206 0x95628686ac8493)))))))) (q (q (q (q (q (q (q (w 0x7212cc3b70039 0x8e400e4235846a 0x8ee11d801c8473 0x7212dc5070039) (w 0x13d400e425f89e6 0xa3e22f801c84d7 0x1192154c7f70039 0x13bc00e42b989ba)) (q (w 0xbd6274801c85af 0x72010c0210039 0xef400e436d8762 0xe861dd801c8717) (w 0x7211fc23f0039 0x90400e42438486 0xec646a801c8483 0x721dbc4dd08c5))) (q (q (w 0x246400e43bb929e 0x101e49b801c877b 0x72206c4dd088d 0x1b1400e441b92ba) (w 0x11062d2801c8863 0x72223c6250039 0x271400e444992b6 0x1136226801c88bf)) (q (w 0x72231c9e10039 0x137454d446593ca 0x12362ff801c88ff 0x260a122c2450039) (w 0x283400e44a589ba 0x12d626e8a3c8967 0x7225dca030039 0x2bc00e44c19402)))) (q (q (q (w 0x2b6056801c815f 0x72262c4dd15cd 0x268400e44d3964a 0xd0e1a1801c89ab) (w 0x72270cb1f0039 0x1eac00e44e992de 0x13be35c801c89db 0x72278ca190039)) (q (w 0x13744c9431d863a 0x6ee26e81ba89e7 0x266227acba30039 0x13fc00e44f789ba) (w 0x13f627e801c89ff 0x72281c4dd0df1 0xe6c00e45058a12 0x141e26e861c8737))) (q (q (w 0x721a5c34b0039 0x1f7c00e450992e2 0x144626e89688a1b 0x72293c82b0039) (w 0x250400e455f933a 0x15ce479801c8ac3 0x722bbc4dd17a5 0x68c00e459597e2)) (q (w 0x7760ee801c8347 0x25aa23ac4750039 0x13741df459789ba 0x9de26e8276877f) (w 0x722cccaf90039 0x255c00e45a5928a 0xcde19b801c8b73 0x722ddc99f0039))))) (q (q (q (q (w 0x2c4c00e45c5924e 0xb5616a801c8ba3 0x722edcaef0039 0x2ac400e42a18542) (w 0xdf61be801c8bc7 0x722b5c4dd0ad5 0x256400e427b84f6 0xc6618c801c8bd3)) (q (w 0x722f6c8f50039 0x13745fb45f795f6 0x7e60fc801c89bb 0x72068c0d10039) (w 0x21400e45578aae 0x17ee430801c810b 0x1bf200ec0f10039 0x261c2fe40f18fd2))) (q (q (w 0x17fe00780170012 0x28da300c07d1309 0x37c0f146058e96 0x894044862e83c7) (w 0x82c10481c9037e 0x268a044c07901be 0xadc12f41bf811a 0x6fc45b880308c2)) (q (w 0x102428f83bf02f2 0x6a4016884911ba 0x24003854b0112 0x2a640908a4f001a) (w 0x13a423a408980f2 0x200c23081c9056e 0x14ec12f41bf916e 0x2a7215bc2bb0f9e)))) (q (q (q (w 0x1d1c5e385c70516 0x113c48f85f90e12 0x224079800d0c0a 0xfac0d481e3078e) (w 0x48446e83a908ae 0x1c01688491532 0x181c0fa854283c7 0xacc11c846708e6)) (q (w 0x22140df81fb056e 0x115c1df81e3083e 0xb40cf884911ba 0x3400480070352) (w 0x1e454c8121149e 0xcbc51a40898112 0x2243ce819f800e 0x1e603c8a990242))) (q (q (w 0x22654c8121033d 0x1e404481d31699 0x2c5c02e4079801a 0x46408e8185030e) (w 0x17a2044cae503a6 0x2b7c2ce8a77076e 0x23dc5728bf308de 0x258402e81d30112)) (q (w 0x22603c81d30112 0x67e2608a65057d 0x152403c84d305f2 0x6ec0448b58837f) (w 0x153404481bf0572 0x1e408e84948113 0x22604481bf8232 0x6fc18b80790929)))))) (q (q (q (q (q (w 0x964439806c83c7 0x12d4429801300f2 0x7d60df81e3010e 0x22455c88c10449) (w 0x6fc15f82e102a6 0x2fb40f181d100e6 0xafc16080730112 0x7ee0df81e303a2)) (q (w 0x29e439e857d1615 0x230403687691636 0xb8c2a2891b000a 0x7d416181fb0b4a) (w 0x1e425a82bf11ee 0x1cc0e880130112 0x214c06781bf010e 0x129c157406d83c6))) (q (q (w 0x1e607c842d059a 0xe7a043cb4b0c05 0x2142039c00700e6 0x287422740898212) (w 0x14c2c641bf905a 0x78e03e88d7092a 0x2fe20fac31b1749 0xa3c02e41fb869a)) (q (w 0xb8e53d8616856f 0xe7e14587a10a2d 0x184c1a784a90781 0x2c42b885750bae) (w 0x2541d5828b0512 0x185c1b5803d04a2 0x4d409989e90826 0x16042f3860d0b7e)))) (q (q (q (w 0xab42db85b50b62 0xf611580f90592 0x28c204ac0d30d79 0x149c4fc40b181b2) (w 0x10fc37389a70dc2 0x4ce36c86e10876 0x5cc1a580a109c1 0x151c1dd4245848a)) (q (w 0x94622682590802 0x149c3598aeb128d 0x1b644718987015e 0x9140b9824304b2) (w 0x2dc47442438dc2 0x4843c98695027e 0x2bc1f5844f0bde 0x90c07981250976))) (q (q (w 0x1b8412282590776 0x2cc2164c441083e 0x10fc2fc88df0b1e 0x94436e82c9089e) (w 0x12ec34a80af07d6 0x91412c81250242 0x251a128c41f0dc2 0x2374015848b0266)) (q (w 0xeec37084e10686 0x2afc12c84410486 0x1b6427082430a1e 0x11043708245015a) (w 0x2b40798250815b 0x4ce07e80ae815b 0x2b420c81250976 0x2b612c86e1048a))))) (q (q (q (q (w 0x1acc04f80fd0bd9 0x143420c80510266 0x25b434a413384b2 0x1acc50f811f0726) (w 0x1b742cf8b8d01e6 0x119449c88eb08c2 0x2b412c86e10db2 0x2dc0578133083e)) (q (w 0x1a2a056c0fd0bda 0x172a099c6fd05a6 0x1a2c37380f10d46 0x1ac3a742438dfa) (w 0x144a128c4c70ef6 0x38c2b542c988ba 0x1d842648a5885a7 0x21940ea886286d7))) (q (q (w 0x2f3c2de87d306fe 0x21ba1bfc0a307b6 0x14541028283041a 0xeee37181830d6a) (w 0xc3c05b805f03d2 0xf6c5e780150146 0x19ca1e0c39106fe 0x242413d443f8206)) (q (w 0x1e9a13bc47704ee 0x21945ac443f887e 0xc3c520835f00a6 0x28c1ed8bcf0782) (w 0x17c02683ba8883 0x28c18780b70882 0xf6c5e7837f002a 0x10fc37b404d8782)))) (q (q (q (w 0xf7c026437f8e76 0x1fb421f87c4809b 0x103a1ddc31d082e 0xac2aa83910726) (w 0x103e21283c18046 0x2c84051807705fd 0x110618783db01a6 0xe44226c35f05fd)) (q (w 0xc3c0698b210882 0x11061ef83db0146 0x5b41c8834d0775 0x110407280290046) (w 0x13405183a9016e 0x29b44b643bb87be 0x2ab41e0444186fe 0x16821e0c6a10d3e))) (q (q (w 0x28c02680e51116 0xf6c1ef83bb081a 0x514226838888cf 0x34c206830f1116) (w 0xf7c1dd80a308ce 0x17f417f438987b6 0xf6c051830f01a6 0x132421f8742889b)) (q (w 0x119e20b80b70fda 0x1cfc3b9840f0e99 0x8c1c8834d08ce 0x113407283c107be) (w 0xf061d480a3009a 0x29321bfc41706fd 0xe4437183c109b6 0x13422680e50046))))))) (q (q (q (q (q (q (w 0x1cfa1e0c3df0146 0x1d0c1c884c90d62 0x1adc3108698881f 0x105c2a481eb0f52) (w 0x24c3894467816e 0x1dfc0808549051a 0x1d7c39686c70cce 0x105423386a90dce)) (q (w 0x171c2c7857b103a 0x2dc22985f90bde 0x1324358879e8203 0xd3408087a50722) (w 0x406011840f0722 0x1514080837f0d41 0xe4c1c8834d0782 0x11340728a270046))) (q (q (w 0x28c02683a9016e 0x1f841c483df0776 0x12da080c3df0712 0x8c4fb8183030e) (w 0xc3c08088af06b6 0x2d62080c3df0146 0xae41bfc6e3149a 0xf7c0f4810104b2)) (q (w 0xe241ae837e8713 0xdfe12c81010572 0x1b8c5c88909024d 0xf7c1ed8ad308ee) (w 0x4044314389861e 0x2c5421f8bc68777 0x8ba1e0c1e9069a 0x12d42208a95087e)))) (q (q (q (w 0xe441a6805102ca 0x18ac1c9888b00ce 0x2dc424802901ca 0x28c1dd804d0752) (w 0xf7c206831f0202 0xf02033c37f07b6 0xf7c1dd83a9016e 0xae40338a4d06fe)) (q (w 0x24d42ad43c18202 0x28c1e08363081f 0xf6c1ef840d063e 0xae40338a4d06fe) (w 0x28c20743c18202 0xd8c15c8067149a 0xf6c1ef840d063e 0xf044d7810106fe))) (q (q (w 0x13415c8067149a 0x15400540678202 0x2a3c13b8bef036a 0x2b4c03b826510ee) (w 0x5941b5811316b2 0xf7c080837f07b6 0x13400380e5061e 0xe8c50a41b58146)) (q (w 0xafa18fc36b061e 0x1dc1c8805305f2 0x6d418f822302ee 0x6d61ef806706da) (w 0xd34117843f1445 0x2dc0da83a903d2 0xf7c1dd810106fe 0x156c0118be0836b))))) (q (q (q (q (w 0xe241bf810107be 0x28c0da806706da 0x8c5c8855a80cf 0x4061ed80a3061e) (w 0x4045f083af071d 0xdac03383df061e 0x6d62a382708203 0x28c03381010046)) (q (w 0x19c1ef88c9061e 0x152c0dd83828203 0x14c417836d0572 0x27dc03b81e9071e) (w 0xf7c0338101000e 0x1361b5830f009a 0x1341ef814b071d 0x384026406788b2))) (q (q (w 0x2c41af8b228203 0x1252058c067009a 0x7a602680df0146 0x26941a38beb03c5) (w 0x9b42d384508447 0x299c09d88cb083e 0xf1c151809d117e 0x230402a822502f2)) (q (w 0xdb41c9807503c6 0xbd41b6827b00de 0x9dc0cc82230572 0x2dc5ac8477028a) (w 0x40403380a3061e 0x7a403a83db01be 0x11c029836b009a 0x7a41af805106aa)))) (q (q (q (w 0x17f45ac40478162 0x1341ed80df061e 0x14c180858c80cf 0x11e026804700ce) (w 0x37c023835f0929 0x134067804d0146 0xf7c0a58390808f 0x1f9a023c04d008e)) (q (w 0x1361b583dd07fa 0x19e00a80070c29 0x2a82037c26304d5 0xc8a03ac36b130e) (w 0xdac3e3409d86d6 0x2c61b588cc8147 0xf8a080c36b1081 0xdac417413b86d6))) (q (q (w 0x52e1b588e6828b 0x1f9a0f4c36b0f85 0xdac203422386d6 0x9de1b5898684c7) (w 0x10f213dc36b0f15 0xdac4fd42a386d6 0xbe61b58a3685eb 0x2612187c36b0889)) (q (w 0xdac1e6431f86d6 0xcfe1b5833e8647 0x22f21a3c36b0c0d 0xdac535435586d6) (w 0xdfe1b583ca86c7 0x2bb21bac36b06e9 0xdac537438986d6 0xeee1b584e0875f)))))) (q (q (q (q (q (w 0x2c3a1e0c36b08d9 0xdac5d643cb86d6 0xf761b589aa879b 0x142a1efc36b0a09) (w 0xdac1cd43e386d6 0x101e1b5875a8737 0x23aa206c36b0a4d 0xdac005440f86d6)) (q (w 0x7b61b581ec8017 0x2b8a1d1c36b0745 0xdac3c7443d86d6 0x11061b58882887f) (w 0xd82222c36b0bc5 0xdac4d3436186d6 0x119e1b585fe889b 0x912236c36b0c01))) (q (q (w 0xdac1ff424586d6 0x26b4166805a86d7 0x138a1ffc42d00f2 0x2e82237c3070612) (w 0x78a239c939008e 0x11ca0f1c46d01b2 0xc2445d447584ee 0xc145a3448b860e)) (q (w 0x2d4434d44a7860e 0x12da253c4a7082a 0x12a61ad83230a02 0x129e1838305094d) (w 0x1192200c40108e5 0x9641ad83550682 0x12d603d82f486ab 0x151402e44bb882e)))) (q (q (q (w 0x1cb426487248983 0x2ec421e849e89b7 0x74c2a284e9039e 0x17ea0e7c28f056e) (w 0x2acc42c80471466 0x1f3215bc28f1286 0x2acc2a085fb0142 0x131c394828f1286)) (q (w 0x15041d084db0e5a 0x136c14789431566 0x127e39684c70e52 0x283a245c60f0916) (w 0x73c273822713ba 0xc1c184860f09b6 0x1bc439684c70e52 0x1f3c4ba44e18916))) (q (q (w 0x2acc1af8aa30f3a 0x150403b8af51412 0x139c11382bb09c2 0x1bc40e981cf17f6) (w 0x183c26387290916 0x136c39683070612 0x1054092871a8917 0x13865fd80f30a82)) (q (w 0xc1c18281d3141e 0x13a6263872889c7 0x179c26d872d09c6 0x138440a44e38916) (w 0x1444263872903a6 0x99c183830509c6 0x122c2f384db0e5a 0x138e58e84da89c3))))) (q (q (q (q (w 0x11425380df0d35 0x1ec19888af0e36 0x129e39483070612 0x1ca425384e30a81) (w 0x1384378822b098e 0x122c2f384db0e5a 0x1bc40c9869a894f 0x2ffc06c86590e36)) (q (w 0xc0c18f804d115e 0x11cc007848b0ac6 0x64e26d89dd065a 0x1c7c055c0ab0295) (w 0x64c038863b0fe2 0x122c2fa872d0606 0x136c23983eb065a 0x17c400869a8327))) (q (q (w 0xfec1b98659048e 0xae42c984670812 0x129c239832d0326 0x122c2b184db08ee) (w 0x2acc4a18540848f 0x136c123828f0326 0x1cb20c9c72d09d2 0xa3c55b42478992)) (q (w 0xb41df83e688cf 0x41c252854111ba 0x127c086810b0212 0x4260c986d701c2) (w 0x1b5c084807d0b45 0x38423641098326 0x2ca085c1930dae 0x298406687c113fe)))) (q (q (q (w 0x1f441f81a710ca 0x1b5c00a81090606 0x33612387250326 0x21c424c84a90de1) (w 0x3cc20a871b0242 0x1ca4070807d10b2 0x42c39283b70996 0x184430785650bce)) (q (w 0xc14066822709ce 0x64c36b83070612 0x9ec41440cd893e 0x131c396410988e6) (w 0x146c1418a3e8217 0xfac4fb8491174e 0x2934196847307b2 0x2e9c2404247834e))) (q (q (w 0xf6412389f70e6a 0x1864526832d08e6 0xc2411384e70c12 0x136c0d3849f060e) (w 0x42c39481930dae 0x83402f886e84f7 0x15040ea87c110ca 0x2dc14189ed01b6)) (q (w 0x1a6c13d883f1602 0x69c00a8705019a 0x1ca426d81930dae 0xfe411140cd8216) (w 0x1c92085c32d08e6 0x132430c8729048e 0x1ce42378609098e 0x152c2a3872d0e6a))))))))) (q (q (q (q (q (q (q (q (w 0x33424f81930dae 0x2c9c1898848819b 0xcb4147816d0a8e 0x9ee3d881408327) (w 0x24ca181c0d70df9 0x2d63dd835b016a 0x6b2090c12113dd 0x2a0d6c79d10ea)) (q (w 0x74c43a8a8f11ee 0x12b420d809c860b 0xe840c14307897e 0x11be1d088fa8613) (w 0x2622245c35b0761 0x243409f41918322 0x127e3ea86328923 0x1e02252c1030921))) (q (q (w 0x108449e44a7898e 0x2f5a254c0cd0846 0x236c0a544ad81b6 0xcaa265c2590b72) (w 0xcae42a809d088a 0x21541f289670611 0x296c24683cc8613 0x1122246c28f12ce)) (q (w 0x106c19584bf06a6 0xc64131441b851e 0x98e147800f0742 0x1114195836d07c9) (w 0xdec4d9431990aa 0x98c0c180530892 0xc641bb848d10aa 0x22c418f4053851e)))) (q (q (q (w 0xe840684263851e 0x14c13181830612 0xc641bb848d10aa 0x1e02029c41b051e) (w 0xe435240d18a8a 0x1d343b987590d7e 0x2c445964039819a 0xa4199816c84c7)) (q (w 0x2e3c1e44029891a 0xb0c16d82e50e26 0xc264f988d682db 0xa419980070046) (w 0xa403d831e8053 0xc6619685928053 0xcae23984090375 0x1e043548b8b0acd))) (q (q (w 0x94c1b884bc8667 0x2e2c3638333026a 0x6c42c386290afe 0x29c434587811222) (w 0x1aa40a087930b7e 0x4942e9425385d2 0x79c12941258246 0x1e4c2df8a710666)) (q (w 0x79e35482e90282 0x2f5a129c5490f01 0x2641034333813e 0x16fc3c98b9900be) (w 0x6dc21e8617039a 0x9f4140828304c2 0x118413580150e26 0x29c052809f09fe))))) (q (q (q (q (w 0x1a2c09186fd0d52 0x50204cc1110236 0x10fc3a8805f03ca 0x10ec258841f0a8e) (w 0x2d64205835b0f36 0x543898099076e 0x3cc3af86c7002e 0x1bf408d86a9014e)) (q (w 0x334088868b0246 0xac402f89068133 0x12dc25881c5087e 0x102c1ad879b0876) (w 0x29c079801716b2 0x1bf4115811b0d52 0xedc04c86e70246 0x1e6c1bc84988133))) (q (q (w 0x5cc2f68461089a 0x29c052809f002e 0x27c237840e814b 0x2645ac80a70f36) (w 0xfac2f6436d802e 0x1d443c985ef089e 0x2e6402f80a486ef 0x1e6c20f836d06ee)) (q (w 0x29c04f809916b2 0x48c37e811b0d52 0x26619981110d16 0xdac3bf89b90ea1) (w 0xcce20f83eb080a 0x13e41eb809d08c6 0x324050866704d6 0x106447180170776)))) (q (q (q (w 0x21621b6c38b0132 0xdb43734377818a 0xdb404c839a86db 0x69c29280dc86db) (w 0x4ea1cdca3f101a 0x11443a8413b864e 0x2d621ebc393028a 0x2f4190439b8736)) (q (w 0xcac5ac44058512 0x9dc0dd441b8572 0x5c0048b590bfa 0x167c1b682b9001e) (w 0x2661dc809911c6 0x6ba1b6c15d0ea1 0x1f8c316844f0bea 0x5407887130dfa))) (q (q (w 0x29c07980c506da 0x41c04c800912f6 0x1f8c1b640c586ee 0xdb61bb81070132) (w 0xe5401e882107ed 0x114412183ab072e 0x1b1c1f580e90ac2 0x26437e87430ebe)) (q (w 0x33438986e70d16 0x3a603e81be807b 0x3a401e81590c89 0x39c0ad871301e2) (w 0x244bd86fd01e6 0x41c0ae875106da 0x28d201ec0c506ee 0x31604c800f065a)))))) (q (q (q (q (q (w 0x314074c5db056d 0x7742e040c5802e 0x3c407c86170f02 0x35c18182410a8e) (w 0x1c4c34580990e86 0x3c407c88a482b3 0xe0c0d681c50dfa 0x1c4c3bf829502b2)) (q (w 0x55c0b1854b0d16 0x199c04c87430012 0x3145ac807d007a 0x3c414488a682b3) (w 0x1e020aec6fd0e26 0xac41668227077a 0x17c41d4856500b6 0x1e9422781330bf2))) (q (q (w 0x5740af854d0c8a 0x6b40e286fd01f2 0x13ac33386e70706 0x1a2c3a88b5900fa) (w 0x1484053826a8267 0x10c4120870f0066 0x1f8c099415d8012 0xc5a099c7510e86)) (q (w 0x1d440ae8133020e 0x26400480c502b2 0x151c3c040c5807a 0xc7c1a98b588267) (w 0xe7403e8159871a 0x9da0aec0d907c6 0xcc1f281790e46 0xc7c053810716b2)))) (q (q (q (w 0x5743a8807d029e 0x36401e80170012 0x3e4171415d802a 0x1c4c34580f10512) (w 0x58e37e816302ae 0x185c345810710b1 0x574373828901b2 0x230a0dfc03d0cce)) (q (w 0x2164079810701e2 0x1c4c0df85bf0b62 0x1b9c06282a701b2 0x2b2c1f241bf82ba) (w 0x180c1d485b70bea 0x1f8c2a48781010e 0x1d440df81550d16 0x1d0c153822b02c6))) (q (q (w 0x31401e86670132 0x1bf40ae86e701b2 0xef43fe403d80da 0xcdc13584a103f2) (w 0xe842b084310482 0xe8420183e4818b 0x984135415d8192 0x6dc15283a1172a)) (q (w 0x5405b827d0502 0x80c54541638482 0xe740ac41b78dfa 0x14dc02f83e3037f) (w 0xf435480990e86 0x3c13a81af0ac6 0x1aa410180150e26 0xb2c37e8099007a))))) (q (q (q (q (w 0x35c00a87130dfa 0x11cc5ac41338266 0x6dc0878b29141e 0x2642a384570f02) (w 0x5a40b787130cce 0xf435481330dce 0x1bf410186d08267 0x128c42b877482d3)) (q (w 0x1dfa0eec34d0972 0x77429784c50a96 0x10b436684130dfa 0x1a2c3a185470f02) (w 0x161c314885f0b66 0x2640998b8f027e 0x1dfa0eec03d0d52 0x8ac41080870386))) (q (q (w 0x1745ac41c3885a 0x1d0c3c081c30dfa 0x1a2c2a383b7016e 0x100c2fe80990266) (w 0x77400b800f009e 0x70e004803d0d52 0x79a0eec2b90735 0x7742508353137e)) (q (w 0x1aa45c783e3073a 0x10b401e80150e26 0x1a2c04c87430f02 0x70c373800f04ea) (w 0x2d620e1c5470266 0x58c37341dd8632 0x39c14a83c9052e 0x70c04c86a9171e)))) (q (q (q (w 0x2e2c2a5877f007a 0x153c38981330a8e 0x39c0ae866681cf 0x9040e340e78386) (w 0x20fc01940c7818e 0x90400480db03f2 0x12a2099c0e70ea2 0x113c255824d0672)) (q (w 0x1ee42f785190a36 0x1f7449685890f26 0xab437e415d827e 0x12a411382a904ae) (w 0x114c27c833904d6 0x1ee42f785190a36 0x161c2c487930b66 0x1d7c00780170012))) (q (q (w 0x1d44212877f0742 0x58e04c874301ce 0x2dc229839302b1 0x49c3b641c780be) (w 0x9ac113826908f6 0x1ee428c851b09f2 0x71c2fc85f30b5e 0x23ec0b1814100be)) (q (w 0xf941fe80170146 0x2f433383a1016e 0x39c3a8877f02ba 0x1aa43af80990e86) (w 0x58e09986e7007a 0x13ac2ec8365069d 0x1f34333855d0146 0x2f4060804307ca))))))) (q (q (q (q (q (q (w 0x4fc0a08413016e 0x17e42f7858f103a 0x1b1c0478017089e 0x1d4401e86a90e86) (w 0x71e066809901ce 0x58c503828d1451 0x1d4404c81c70fc6 0x1dfc1d086e701ce)) (q (w 0x3241f241638266 0x58c1f587a5038f 0x104a0b1c3a101ce 0x161c2ee885f06ce) (w 0x109409f85e512da 0x199c3c083ef07e6 0x2dc05080c903be 0x1d7c04783eb07ca))) (q (q (w 0x1d4401e86a90e86 0x58c04c83a101ce 0x17bc25580d083bf 0x79e05e813f0f26) (w 0x79c3338409038d 0x1b9c1d0816303be 0x1aa404c87430266 0x4ce0738751007a)) (q (w 0x17220b1c0cd0ab9 0x33442141c7819a 0x79e06685d483bf 0x162121c0cd0aa5) (w 0x3342e64059819a 0x95e066842e849b 0x24a130c0cd1669 0x3340314093819a)))) (q (q (q (w 0x33606681e480c7 0x102411189790ccd 0x11cc196886307f6 0x35c0e786e700da) (w 0x34425585f90b1e 0x17a4079813283cb 0x12ec134c72f04e2 0x14b40f289af16b2)) (q (w 0x254a068c0d701a2 0x1d4447f874306b2 0xfac20180a307b6 0x1a2c23980b70e5e) (w 0x54007806701ca 0x25545c740678d52 0x27c04c813303cb 0x9d639785d30552))) (q (q (w 0x9d44d786a900ce 0x1b43548015027a 0x9d609283ba80cf 0x79213bc015135d) (w 0x174c154813301e6 0x12c18f41e58e5e 0x79413b8bef0097 0x67a152c06704ea)) (q (w 0x10240ee419f8e5e 0xb5c0cf82db0286 0xcb41f383e90752 0x9dc0e7813d002a) (w 0xa94033827503ca 0x50c02582c08287 0x19c13a81e504ee 0xf44bf814e8097))))) (q (q (q (q (w 0x12e033804b0d52 0x4a413b8049063d 0x3cc494897b0266 0x12e03382750096) (w 0x19e025825911d1 0x153c3a8896504a5 0x2dc09f87930bde 0x4a405783eb00ce)) (q (w 0x12c00480070d16 0x572033c13d01e6 0x15343bf87a5051a 0x54373875f0896) (w 0x199c05e81438cce 0x1d0c0b7875102ce 0x543738067022e 0x1b4354406781e6))) (q (q (w 0x88a033c067029f 0x17dc0cfc32f00f6 0x34c4fa804b01a6 0x274c5ac41dd8096) (w 0x50c5c7836305b2 0x1d0c2e8872f017a 0x53c00a86e70cce 0x12c01480670ea2)) (q (w 0x24aa0a1c54f03ba 0x13e42fc826b0b5e 0x1dfc1468333089e 0xdac03a86670ea2) (w 0x34c06f841f06ea 0x106447183eb016e 0x964057841d0776 0x12c00480670286)))) (q (q (q (w 0x12e39780150dce 0x24c400803f027d 0x17e42e3858f0af6 0x1b9c333844f1146) (w 0x38c069841f00ea 0xeec20c88e3016e 0x96439786c70ebe 0x4f405783eb0132)) (q (w 0x3ac098844e807f 0x16243c985790bde 0xa2405e83c91336 0x8fc071828080cf) (w 0x199c06988e880eb 0x3cc08b868b00ce 0x1d440258713007e 0x1d437380af07d6))) (q (q (w 0x1aa201fc25911ba 0xfe2ab803f0242 0x4942e9835d0839 0xfe04c8259007e) (w 0x10641b58465081d 0x19e12c803f0e5e 0xdac0a583510a19 0x1cbc0338125015e)) (q (w 0xbf4134403f807e 0x2912033c5470976 0x174c39780d7028a 0x39c01f8b590052) (w 0x26ba014c06707f2 0x19e19785d30346 0x11cc01483e701ce 0x11cc03340298052)))))) (q (q (q (q (q (w 0x19e1f383e50742 0xe8403ac0770ba5 0x2e3a049c31f0f9a 0x174c2a881330b4a) (w 0x24c03689af0d52 0xfac06881a30e5e 0x1d4401f874300ce 0x67a014c04b0052)) (q (w 0xa603380291492 0xac011841717c1 0x8e014803f000e 0x27c2dd85e908c1) (w 0xa439789af0ba6 0x392033c0230346 0x2be204851f09da 0x39c238816d0aa1))) (q (q (w 0x1aa4373866701ca 0x32403a804c81a3 0x11cc03680af01a2 0x12c0d1802300ce) (w 0x2e2011c029007e 0xefc3e64029802a 0x15dc112403f88e6 0xc040bb404b802a)) (q (w 0x4541c680130746 0xd7403b8847023e 0x19c0cb888a80cf 0x11641ae8077071a) (w 0x19e1ae8077071a 0xd740098077067e 0x1b7449d8634815f 0x2d0419240b98dce)))) (q (q (q (w 0x1f940578187015e 0x35e12c841881a3 0xeda073c24303bd 0x754559807710ca) (w 0x456253877a81d7 0x47e0d881db1375 0x15ac14082350015 0x2a090ca891702)) (q (w 0x496104827f037a 0x1ec3ce80070241 0x1ec4644121834a 0xbd2015c1210056) (w 0x54433340e381c6 0x98412186a90176 0x1bf407882c50ab2 0x2ee17486c70ebe))) (q (q (w 0x5a2090ca7b05dd 0xc7a098c289017a 0x5160b48143816e 0x3c20a5c04102f5) (w 0xba4098866702ca 0xdc1d985d2829f 0x18c39183e5013a 0x2fc204847f096a)) (q (w 0x50409f801f016e 0x53c46185b70ac6 0x80c37e86c70e5e 0x281c03f81310cce) (w 0x1db443d82e904ce 0x4c420d8666806f 0x191418f803680c7 0x4fc05b805f041e))))) (q (q (q (q (w 0x5042d885bf05da 0x48446185b70ac6 0x98201bc2030dfa 0x156410c807f80c2) (w 0xbb41438285006e 0x158c2df8141027e 0x230c09085b70b62 0x80c37e86c70ebe)) (q (w 0x9840308962806f 0x53e3638141027e 0x10401d80350c89 0x199c0bd81650002) (w 0x1d7c2c885690942 0x16cc2b682b10d8e 0x15640a785870b16 0x1b1c3af828705d6))) (q (q (w 0x4c433382030456 0xba407882c7058a 0x1cba000c6fd006e 0x80446b4035898e) (w 0xc341858187091e 0x20c201dc2ff0306 0x186a078c8330886 0x602098c2b9065a)) (q (w 0x21540578a4d17ae 0xae44a18131016e 0x4600886e68263 0x28fa0a7c47909c9) (w 0x22d415841658452 0x8ac23e41698ff6 0x230c4028b5a82db 0x1fec58c82b08307)))) (q (q (q (w 0x295a0cfc5ad0b6e 0x39a0d8c1c50492 0xd9c02183ab07e2 0x252c2e5844f08a2) (w 0x158c2f385f50282 0x40c3774043884e 0x32404a40e78e12 0xee4088859e812b)) (q (w 0x8ec12d826a8223 0x77e410800483bb 0x13618f804d08e5 0x7961c383850701) (w 0x82410581bd03d9 0x8661f58472837b 0xc9c111c04707c1 0xc9c04e422991a2))) (q (q (w 0xf9c1bf83e8846b 0x2cdc1988a1a8477 0xae4195423f800e 0x3240c3424396ae) (w 0x9143f987cd015e 0x1612124c01504b2 0x17c038877b178a 0x1a9c3ba804d0a92)) (q (w 0x9243a08b5702b6 0x1bec5ab82430a9a 0x32405780188493 0x90c12c87cd01a6) (w 0x2554344425396ae 0xea448f80f301ee 0x11cc1f587cd09ea 0x113c2fc858f1292)))))))) (q (q (q (q (q (q (w 0x15241f5805f172e 0x94c3a08473009a 0x15341218b570492 0x1de207bc15b0d4e) (w 0x1994121c3f50a9a 0x2004353424981ee 0x35c3e584ec84a7 0x4c400c89dd17ae)) (q (w 0x1dd4264876b0fe6 0x1de414680af0492 0x1b9407b86650a9a 0xe643ba4131802a) (w 0x94a124c16b0c86 0x54372805f00fa 0x2202129c0f70cca 0x2d64239832d02d6))) (q (q (w 0x114c2fc858f04a6 0x2d620b5c44b0492 0x1bec5fc834d11ae 0xda412986a700da) (w 0x17e42f7858f103a 0x5ac3448427089e 0x3dc33280150dca 0x199412181310e82)) (q (w 0x1ee423440f781ee 0x1e9c081858902ba 0x57614e84f68263 0x5ae00a821b0321) (w 0x2eea0c8c7bd0e75 0x1adc354421b8a0e 0xc3401d84b68487 0x2642e94017802e)))) (q (q (q (w 0x3600680168493 0x1a6435688b90485 0x90e0de8a3e802f 0x3200cc4c70031) (w 0x90a006c3110026 0x230a009c1a702ca 0x1c5c37587870596 0x90e05b889682cb)) (q (w 0x94e05b85030c59 0x1e540dc82830291 0x5263d385870b66 0x52212dc2cb0305) (w 0x52608182cb0486 0x1f7405180bd0cd5 0x9861f587550e6e 0x9a638b81490f0d))) (q (q (w 0x1e9c13ac05f0285 0x5942db85630a6e 0x60452641658206 0x1dc132886484ef) (w 0x166422e8be9030e 0x2b3c4324281865a 0x6ac49742858026 0x288c10c86b70506)) (q (w 0x1c0437e86f30dee 0x2ef402a8b2c854b 0xae42578864854f 0xb5e1d2821b00e2) (w 0x1bcc1418a97125d 0x170c3dc824685b7 0x18dc10b82db05e2 0xa94511802b05ae))))) (q (q (q (q (w 0x1eca123c7010dfa 0x1c414242a580be 0x1e4c2f0801285b7 0xbc413d85bf00be) (w 0x1c432442e38206 0xa0c171821713fa 0x1fcc2cd818704c6 0x131c3bc81a70436)) (q (w 0x90c25242e98efe 0x8140c481c5058a 0xb8c106820f0426 0x1fcc0c382630506) (w 0xae425084cd01d6 0x40c23b81a70436 0x3ae322875f0d8e 0x86c03882850571))) (q (q (w 0x86435b420f81d6 0x85c142c63f0487 0xa0c15342eb85c6 0xae416d81a705d6) (w 0x91c174820f0436 0x21bc12986b6841f 0x1dc35d82630506 0x12a129c05f00f6)) (q (w 0x94c4328209039a 0x69c3a1863d042e 0x8242578bd484a7 0x86c129807110ca) (w 0x1d1c39d822f034e 0xb5c075420f841e 0xa5454b866c81d7 0x192c10b82e30506)))) (q (q (q (w 0xae4015854704d2 0x69c10d82d710da 0x83c12380eb0292 0x2c04141851681d7) (w 0x13942988227099e 0x170c30486290f72 0x13ec4c885bf0b82 0x18f43a482170596)) (q (w 0x86c16b854708b6 0x83c07587470e86 0x84c0c440eb848e 0x1284322827b099a) (w 0xb1c162807100be 0x281c0c1814500c6 0x1b1c3af82030efe 0x3ac23b86e70dfa))) (q (q (w 0x6cc35b86f680c7 0x1e9a0a2c2190e02 0x18442c7853700fe 0x1fe115855902fe) (w 0xa1c496827504f5 0x48416382c500fe 0x8ac0818477042e 0xcb4449826080ff)) (q (w 0x192403887ad08e6 0x5943bc852d00fe 0x131c3b386cf0dd6 0x3ac03181450206) (w 0xa2c07e84728293 0x1e4c0a187a682ff 0xbc413d85bf00be 0x40c0bf8285042e)))))) (q (q (q (q (w 0x1345084143828a 0x3f405b86d082ff 0x1c40bf8473063e 0x51408181490286) (w 0x90a0a1c0eb00c6 0x1d0c39d86db0516 0x50e07581430e8e 0x1b3c3b384c700fd)) (q (w 0x24b203fc6eb0e02 0x5c40f58145809e 0x8ac296807f0c92 0x1c0437581650206) (w 0x11cc19680aa80ff 0x50c3798a230157 0x1b640558a048293 0x51203fc07f0516))) (q (q (w 0x11cc07e84030456 0x18c0a4810300fe 0x8ba031c14301d6 0x50c031871d0156) (w 0x1341f582a480c7 0xe4c4e3407f88e6 0xcb403fc07f0146 0x195c263871108e6)) (q (w 0x1c2c01486d502da 0xa637780e70e0e 0xa426380ab0e21 0x18c38b87130e0e) (w 0x18e18c84728053 0x39e0d3886d08cd 0x392075c0290502 0xc7c0268309001e)))) (q (w 0x1eca026c071047e 0xa3c03141438732 0x288c0a4c029028b 0x2dc03d809282cb) (w 0xfac02681311102 0x1dfc09e8473065a 0xa450386e70ea2 0x24e0b2814901d6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4766906054934564843083566110138399),(1,2312457168329756901889176383086632),(2,1277980),(5,98967590600846),(6,1925315),(8,837769593967476787),(9,127005875159182),(10,1581239),(11,74960485185573313409908766),(12,1053922586415644785),(14,1117016964952383602),(16,139104663519338),(17,12550291568),(20,74961924193759347010854943),(21,129207717257351),(24,8523418181985845526698),(25,1117019163707097185),(26,1597547),(27,539798076422293455962259251231),(28,623991301299312499258460430386),(29,94018043199622),(30,10671513712),(31,1040451370757537907),(33,39187862002565851698234421603996778570503388545030),(34,284758249185828961997027688479),(35,1728663),(37,6863013051470084964467),(38,70730683825111443166183569),(39,1013393482733314071),(41,129208119640178),(42,105565264421008),(44,386577386038263654373985481628865725079558),(45,8458027275819726496210583738859537),(46,138554237534395),(49,16644890850),(50,15503646784),(51,14698111115),(53,4612194978517769224241),(54,1532063),(55,76171477175660780352585842),(57,1058472368484376715),(58,80273946493040),(60,940939013525403961419945697309),(63,4766938250747823893843876017070106),(64,2398342468350616248334),(65,3288653839),(66,63475689912756135013843058),(67,37782326473739374294351901),(68,87421711728779),(72,37782510941179011878084630),(73,5030609577711653654454683415830559),(74,1008890439305085024),(76,14698045552),(77,136351992594552),(78,116561924391106),(81,119310703411353),(82,8486488647446805201010),(84,842266599142613106),(85,129208120254658),(86,120408737988662),(87,1794187),(88,123709152657558),(89,13960044683),(90,1135036313882026119),(92,12987516734273277886518),(93,30906822692825546287289583558893584390),(97,136354945843335),(98,100615985455218),(99,1121496922798055538),(101,87421510426759),(102,5821299173575732107058574642094106),(104,1058466873409618054),(107,120960977158258),(110,1117019716349010086),(113,12282085511),(115,1117021915707793522),(116,8671010152820711252082),(117,74961924193759347011411999),(118,136355147210867),(119,8633940996796946661425),(120,1139531115335729310),(123,128655813328993),(126,14564114486),(128,1139532216458084546),(132,127008425722050),(133,15503990926),(136,129207314391187),(138,16913350780),(143,282280554205729115229970063378),(144,34759015660898587941142554),(146,6752319073479763869838),(147,8523350635138998452326),(150,126035128862779262621941786),(151,123709621993496),(153,80821755969562),(157,945868085423972499),(161,34155733468797385222266894),(162,136355214319730),(163,1035943925255495835),(164,74962071826273025897480223),(165,32040223802813787805122575),(166,85222285762590),(167,111829918476949987696984103),(172,114362967834766),(174,1121498574078943347),(177,1841990940500246534),(178,74961924193759347010387999),(180,6369444181292312450041462837887002),(181,129208052883629),(182,36574249060222102396944409),(185,124259512238194),(186,15436480651),(189,32040223802813787805122570),(190,15503589511),(192,873790146729820294),(193,36574249087246450819522586),(194,873796743799586950),(195,124804368777350),(197,74961924229789240857280646),(198,873793445264703622),(199,873797843311214726),(200,8265123232001669980187),(201,129208120254578),(202,1032479775902164654429017956383),(203,10403061899),(207,1059729870828753391250112397338),(209,12550856818),(213,8671010152822389268633),(214,8671005645374336647302),(215,129361814882671981649944602),(216,423410252229882007121058643994),(218,8670983131222074540166),(219,539798076791228337436114542617),(220,94905288935630121780789279),(221,136354945843315),(222,101716906524814),(223,123708816670862),(224,106393515609144219029741656),(225,123704924070000),(227,1787984033285242952),(231,129208119943282),(235,124258908258418),(236,128655344214185),(238,1121511768084078706),(239,47152719195987748139262007),(240,1414190210337841178),(241,127005405470854),(242,8707854107422227554444),(243,1837523629186318408),(244,1117019716349132998),(246,98967926169768),(247,16644915320),(248,1135036313882042570),(250,1117015867454496920),(252,136901479784562),(253,12766061183063787266077),(257,981886980864598043),(268,1892441),(269,9150625516331157872755),(270,129204227285134),(273,14497136791),(276,15101264073),(278,9150296712868308394014),(279,15705260122),(280,126035128903319903525101618),(282,116561924382914),(284,102816485367922),(285,13288784014),(288,100617327632498),(289,8522940759737641738296),(290,1017933924792713330),(292,120405785362544),(294,33853944816845430664527916),(295,129206643695786),(296,76170960720816579189112881),(298,9150296712870456139806),(299,15053106169082507141192),(300,14698569842),(301,37783396492972694656442394),(302,134704335896755),(303,134155586650226),(305,6863017558367844589683),(306,1053962172861079694),(309,134154512908402),(312,9298217465724473000070),(313,102816686727334),(315,8523413682232025497734),(317,2398328957551734112270),(320,8634116677869243916402),(327,129208120270962),(328,1441220608355999797),(331,2398346976348290105366),(333,71032730672954526699438214),(336,9003060573691125588082),(337,995415927595483293),(340,7158178972145177116786),(341,8634058103033588433031),(347,8671010152820711309426),(348,15705333875),(356,8634112156677228666977),(359,1040434330541932691),(360,1135009371148263485),(361,102266863411315),(362,869297544567799922),(366,102816485187731),(377,9298217453631455740043),(378,10067492999),(380,1302663),(381,15772377223),(382,16913358987),(383,126453636219014),(386,129205166882958),(387,76473302905772110242996338),(391,1139532215182966941),(393,138554237534347),(398,10604134430),(399,15503376526),(400,37783174906860530037088278),(401,986403230916870298),(404,136904701657289),(405,127008760864883),(410,1414215499172503594),(413,1441187618577784849),(416,129207314882761),(417,128107802738802),(418,1008925627570028688),(419,98968060395688),(420,10551803352778528759833),(421,124255217016946),(426,1139539913039429746),(432,480376050129892520996306567306),(437,1013431426891849922),(441,13758939278),(446,71032915280008501645238386),(449,1035927981263011974),(452,6899906535768945041562),(453,120410684416114),(463,4464634540573453680695),(464,14161174642),(465,116562259886225),(466,15101149329),(470,1522279351851835410),(471,869298644482130088),(472,120410080493682),(475,15436898419),(480,65893357062023359596052636),(482,1010272715659251607974130942004),(483,12215115830),(485,98967590625448),(486,127008157368462),(487,65893947393870761792094364),(488,15503802503),(490,1135043461982658740),(491,12987462705924512022620),(492,15571148966),(494,986399382491603098),(495,1013424828143812722),(497,123708749562003),(511,4650222660586834785577435171100983146666237969),(512,16711999713),(514,37783174906860529969782809),(515,123709756743883),(517,1135036313882026131),(518,8523382169133691535474),(523,129205166858375),(543,1067469673476931726),(544,1058466321975689358),(547,124259109585010),(550,1058466323519602882),(554,119310300348558),(559,986399381619105906),(560,15705358563),(566,15503450262),(569,1892568),(570,136904701477058),(575,136903829037171),(576,75264229494205337832972438),(581,129207314366578),(584,2213875024314985824278),(585,36574175471427282584936465),(586,87420973432966),(588,129207314808974),(590,128108541313191),(591,623987673341388136545421893662),(597,1585335794821455960),(598,127008291348627),(601,1121520564580032626),(602,1228935),(605,15772115079),(608,136904970092731),(609,138554371817644),(613,8670983145520625107058),(617,138555109695602),(618,1121511768487010418),(622,950359589014364275),(623,517286689366230118061172669833153459150879),(629,1884267),(631,1032495794575179479632694444058),(632,1058472919582457970),(633,6936818044912748806259),(638,139102516559986),(639,1017933924591100018),(644,7158183480144126066802),(646,120960977551474),(649,1035928528602734689),(650,7158165463545855164550),(654,194073399123990),(660,4612208486566060326968),(667,1288079525166702606),(668,127558852591799),(682,13959880839),(687,107214867447922),(688,118757927313522),(689,3514655),(690,3547451),(693,837770146072289395),(695,109412816633991),(697,842273747041992818),(704,3514653),(705,3547421),(714,616552779366268206736076750962),(715,6899902032168378056819),(719,129207314825370),(721,100615985512590),(723,2892087),(725,2398324455051618361358),(727,3547447),(728,3383611),(729,3416379),(734,711649014735487006),(738,309519467786282299260091490318),(739,3547457),(743,1035908187906162790),(744,869297544567668850),(745,80273610948720),(749,1058472916428152946),(755,3514715),(756,71031550081317865295757426),(758,120411019985010),(762,3514721),(763,117108257243250),(769,11585118278274758623261),(772,3383667),(773,3416435),(783,11585253399457786454071),(785,124807925784691),(788,3416445),(790,14094090329),(796,37783211921946417352228890),(859,4464621025927824416824),(864,157239759593498),(870,940939013525403965817992208413),(913,15772262545),(964,126453434687504),(966,16644882552),(968,4612172457769041354800),(969,3383583),(970,37782289463144991978414102),(972,15436873824),(975,9150621011629736509529),(978,1117015863091658841),(979,1288079525166702614),(988,3449209),(989,1135036313882026188),(991,173179591688272),(994,15436824666),(998,15503868054),(1000,1035907085978312785),(1001,15436333086),(1003,33853022344527157685223464),(1004,8486484160886587252763),(1006,3579064711049407315990),(1009,981870488190722141),(1012,864776897878794299),(1013,869298644481982494),(1014,15436562490),(1015,455617246170867498827846647839),(1017,16644890759),(1018,15436611648),(1020,123708346867854),(1021,11437526296992653131814),(1023,128657491828886),(1025,873795096142897298),(1027,4611978784842518511658),(1028,1884355),(1030,127558852821175),(1032,37783396492999085485949016),(1034,129205234262170),(1035,37782510941179012280967216),(1036,37783211944481458322112560),(1037,10067058771),(1038,3383643),(1040,37783396492986988307603485),(1043,3579082725450198777904),(1044,15503851722),(1050,3383607),(1054,71032730812568866141749404),(1055,127005875388566),(1058,129758144512187),(1068,10671571094),(1071,3416411),(1073,15704768542),(1074,127005875323022),(1075,873796745410429074),(1076,8486340029205837258813),(1078,15503745190),(1080,129207314751630),(1083,12550799499),(1086,8486340030308973068315),(1088,1008925626831339662),(1092,138554371612844),(1094,127007552815239),(1095,4612208495362153349176),(1096,13557153927),(1097,13288718417),(1102,87421510336535),(1104,1053944578527314058),(1109,1035907086716248113),(1113,37783396443450692887576605),(1120,11409891470),(1121,11585073225236054728730),(1124,15101116558),(1127,14497161366),(1131,15503802510),(1132,136904701657257),(1136,13960298655),(1143,13557612703),(1147,102816485294234),(1148,129207314809030),(1154,3394610777814538117142),(1161,134702725243050),(1163,12765709902292852490266),(1165,1013413832088191132),(1166,13959913611),(1168,32039338462675541940060166),(1169,1139539913509396685),(1170,139103993348301),(1177,129207314808967),(1181,1585329197751697425),(1185,15503999111),(1187,128658296979510),(1192,14496817287),(1202,1585335794821431325),(1206,3579082725447916797974),(1209,101167351980170),(1216,4612172460518827057181),(1222,1441220604597854264),(1223,37783396492985339442847800),(1224,1441220604597854256),(1236,32040223946946570214768650),(1239,126456388042891),(1240,116561924391024),(1242,128658297323616),(1243,123616834470152191827386402),(1246,9530122315),(1252,309519770017737200168606097422),(1255,76171477324280667164786838),(1257,1058452577677959344),(1258,127008761110663),(1259,15571148935),(1260,65893393987035604224016527),(1262,15503417491),(1263,136901480038553),(1265,1022419930287661190),(1275,15772205195),(1282,15704965174),(1283,1116998272918880313),(1285,15436529718),(1287,129205167079578),(1291,103366643761299),(1296,14020088505352482938909),(1297,15704997946),(1298,1932106369059192849),(1303,9298023808193931911324),(1305,873796744135131270),(1308,1040454673788698766),(1312,873778601589293190),(1313,1597599),(1314,13960134795),(1318,15503999142),(1320,129207784661162),(1321,129204025663563),(1322,1008927826123030670),(1323,11437499272096421175334),(1325,127008760782983),(1327,136904701427881),(1328,7158160946752423837834),(1330,873801143523885190),(1337,873801694353686698),(1346,12416532649),(1347,11806479223652350386231),(1348,837764649587949706),(1351,102815948292238),(1352,1135026963334570077),(1356,10671571079),(1358,11806974659751722885176),(1359,129207784521915),(1365,136355079987368),(1366,9298140884736309698590),(1369,15772434571),(1370,1058472916629209118),(1374,8634098642579342327975),(1376,9298167934925336166493),(1377,29319845686888028321480733),(1384,1135036313881641130),(1389,8043492070650799120522),(1391,124806650757288),(1392,702645112874147868),(1396,1441281085924712504),(1400,1597582),(1401,8486484144393913065499),(1403,100616723685511),(1408,127005942538418),(1409,127006546411689),(1410,11437499272096421175318),(1412,1139513522210095258),(1418,128658297012282),(1424,1058472920522178694),(1425,15705309280),(1427,127008761389254),(1437,12987070839973862924305),(1439,128655746277440),(1442,1053969318881083527),(1444,12282364039),(1447,139103993176234),(1449,12550856839),(1452,1917158),(1453,1441218405574606903),(1456,11409866887),(1458,15704752156),(1461,15436316700),(1463,11812520071),(1465,1121524412870746278),(1466,15705047104),(1467,128657893761120),(1468,127008291553485),(1469,102815948218510),(1470,15704719384),(1471,100616656527502),(1475,16711606407),(1476,136355147202680),(1478,129207314342035),(1485,9150422813660022513722),(1486,1134992875521319005),(1491,124806851911818),(1492,136355146301553),(1497,1040455771018895529),(1498,37782289463144991978414094),(1500,7158178974346951868550),(1501,1117019716348993704),(1502,127005942538416),(1503,138554170458236),(1508,138553901154417),(1509,16913318012),(1510,37783396492999085485940824),(1525,1008921229187940529),(1529,106665581437101),(1532,12765583798203610259485),(1533,15503540359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x2dda098c28b1409 0x11cc1f581310d6e 0x52407580931752 0x1d603d80748127) (w 0x40c01481330216 0x3ba0bfc09302ca 0x17c13d84c7009a 0x4f4196810b0262)) (q (w 0x24c0bf8ba90206 0x24e075814902ca 0xa40498145045d 0x1c4c0a48b3e8053) (w 0x58c12b40298052 0xf4408480d08127 0x6ec188810881d7 0x342084c35b01df))) (q (q (w 0x4261ad810907a2 0xa2077c0ef01a1 0x176c2cf41098212 0x13c44a1803b0716) (w 0xd6c0578109051e 0xa8c06841098052 0x1d7436180928263 0x293425681808127)) (q (w 0x14520a4c9d5015e 0x3b20b2c1a704c6 0x2e9c3e6417f8212 0x52605782590292) (w 0x134a0c4c10903dd 0x4f40a481b381e2 0x15520a4c02902fe 0x27743ee81870726)))) (q (q (q (w 0x2dc23983eb01e6 0x113c2d3826c83d7 0x35c1ec841f0332 0x1f3405b81eb0686) (w 0x2b412c83eb0516 0x524057824508e6 0x2c8c014817f0312 0x4245ba40ad8212)) (q (w 0xdac20640ad815a 0x14320a4c4370872 0xa2c5d44189880e 0x5240c4420f940e) (w 0x5fc0d9814988e6 0xa60568029027a 0x158c056c20d033d 0x52a0bfc53704f6))) (q (q (w 0x16c43fd82b10336 0x38c289414b906a 0x62601487ec81c7 0x5fa0cfc2d30a25) (w 0x8ac0bfc1030516 0x20c0d882068427 0x52c2df82f1041a 0x1d7c3b6821300be)) (q (w 0x60c16382c50942 0x8ac3e281030516 0x20d42d881688107 0x114421181e68297) (w 0x17bc17884d9136e 0x5fc02f814b0b7e 0x1d6435f83ed07e2 0xb1404184c90d6e))))) (q (q (q (q (w 0x282c115828b0306 0x1e643e28103033e 0x20e01481890f1a 0x174a0b4c2d30065) (w 0x2bc04c80751122 0x21c45f5417f86b6 0x144c499807b1692 0x4020cfc3b71246)) (q (w 0xbfc06883b90276 0x132435b879f05f6 0x67c505828b02fe 0xedc491878d01e2) (w 0x20c3cc835b015e 0xa45ac8029027a 0x18a426f81b88107 0x16fc2e085b1103a))) (q (q (w 0xa4c0bd413b8596 0x1b7c02081db0522 0x96c31c813b0a52 0x40c21289c91032) (w 0x5a20bdc2cb09f6 0x5ec3e241698052 0x5a6014878d02d2 0x102c05a80af05fd)) (q (w 0xedc3f68bcb02d2 0x1e6425080830052 0x20c5df81698052 0x5a45c440838052) (w 0x8c4049417b8052 0x3fc07d833d0182 0x263c19085290b82 0xa2c543825b073e)))) (q (q (q (w 0x13ec16489470456 0x2c5404182cb02f6 0x5a44da802902d2 0x151c5e540838052) (w 0x1fba049c0830052 0x5c445540fb8596 0x13243e2866301f6 0xbf417f81c30816)) (q (w 0xa2c14a8a0b0056 0x1e3429683b70506 0x3d421a40fb96b2 0x71c0f085eb0206) (w 0x145c267833d049a 0x11ac1b785b10f72 0x223c1e185bf0b86 0x3ec4c7898d0a52))) (q (q (w 0x13ec3f682cb09d6 0x20c22580930f1a 0x20e01487f50052 0x92c10882150005) (w 0x16cc2df81b91322 0x1e9c24885870f26 0xe08182cb0f2a 0x26344c88097023d)) (q (w 0x16cc2df81b9055e 0x40c16585870f26 0x25e1a683a48127 0x13e4265841f0a65) (w 0x89c0b9826b08c2 0x9642d98629055a 0x104440d84aa81eb 0x161c3c9885f0bde)))))) (q (q (q (q (q (w 0x1ec07140fb884a 0x38e2a387990a26 0x3fe3f484c910d1 0x8ec27e8b4f0469) (w 0xabc02f8227038a 0x1e4c2d88141055a 0xbb414b85bf016e 0x26dc26b83c4823f)) (q (w 0x5a63ac86bf0eda 0xe3c1a983271361 0xcec3eb4171871a 0x1084211864507e2) (w 0xe4c1eb83a308a6 0x1324099807502e2 0x16fc2f782f102d2 0x20242c487930f72))) (q (q (w 0x2b20b4c28b16b2 0x16fc27e82f1044e 0xa2c3c9856302d2 0xc1c1878542815b) (w 0x12d411d8383064e 0x4fc0a080b700be 0xb1c07f8021015a 0x13ac08f82c3058a)) (q (w 0xa2c0818b591012 0x20c3c687991416 0x1f142a381890052 0x2f2c014878d01c6) (w 0xd545ac40218052 0x84014813d01e2 0x860148bcb0106 0x2b605188cf0139)))) (q (q (q (w 0x38e010852d0aa1 0x58c20a85df0759 0x10ac21480411242 0x17042d884ef055e) (w 0xa0c00f898d0b7e 0x6bc13e85370bce 0x1afc00180b70126 0x4cc12084c90eb2)) (q (w 0xac17e81b5011e 0x13ac165852d04ce 0xe5ac81031012 0x8a42fb81590139) (w 0x2dc027840307be 0xa2c5da879500be 0x1e3407180031416 0x20c01487c51012))) (q (q (w 0x61a001c0210312 0x6bc25b809f15ee 0x4fc2488563038a 0x2dc023859f01e6) (w 0x9aa00fc35b015e 0xe2c1208437139e 0xac00f827101a2 0x3d200fc35b015e)) (q (w 0x2a1c2e0848b01e6 0x1e34071801f1416 0xb2c001880916b2 0xa40c480210a5a) (w 0x26f448240038106 0x6d200fc4250122 0xe341a9835f07c6 0x1fd2010c2f507be))))) (q (q (q (q (w 0x14d2001c0030052 0x2a014c41314a6 0x17b2020c21d16fe 0x61c13b40838812) (w 0x11cc1fd8126811f 0xf32048caf108ee 0x107c1e9844f0a3a 0xfac05781eb01ae)) (q (w 0x9643e680b708e6 0x131c3f982488127 0xc44226409f815e 0x35e1ad824f096e) (w 0x277406b83d10075 0xd6c1a088f90646 0x11cc19680af01da 0xa3c0498b228077))) (q (q (w 0xec0d982450292 0x199a01dc13d002a 0x80c3bf816d00fe 0xae4188832d08e6) (w 0x2894307407f8376 0xea402284e70c7a 0xfac18f87cd00e2 0x34c047409388e6)) (q (w 0x1c41a240c98192 0x34e23988d71052 0x13943a484fb0e8d 0x16a42b1860b0f4e) (w 0xf640cc826f0b5a 0x34c2578b031556 0x24c05b80c903ea 0x128403f854913ee)))) (q (q (q (w 0xc4422d82b90456 0x11cc19681bb01fa 0x1fe225803b002a 0x1bf42a48bcd0e05) (w 0x1fc38086f50432 0x28cc0eb407f8076 0x4cc03a4093808e 0x13408184c71102)) (q (w 0x18c147822f01ee 0x4f400a8473065a 0x13603f844b0076 0x1fc02681451445) (w 0x542a786dc809b 0x197c04a87cc80ff 0x1d54022816d0752 0x116c055873b0322))) (q (q (w 0xcb40dd89f70622 0x1fc07684a10456 0x1bda022c03b009a 0x3b402286f30156) (w 0x64c5024045809a 0x25c321407f8dba 0xffc2168079120a 0x16cc117813d16ca)) (q (w 0x7a203cc62910be 0x25618883150616 0x4bc1a480790b0d 0x5bc2018b65009e) (w 0x18c1478b23022a 0x13403f854908e6 0xee02280150076 0xec51181930ded))))))) (q (q (q (q (q (q (w 0xee2a68045009a 0x2d62022c0f70e9d 0x15bc1c1404d8076 0x173a031c391009f) (w 0x2bc220807b0222 0x4f4393887d0fb2 0x1e6079804d0076 0x1f1404c80750881)) (q (w 0x40c03c84c91012 0x1e6026803b01e6 0xbec444843b01a1 0x50402f8499087e) (w 0x71415885b70ac6 0xedc11584b1096e 0x18b40a1407f86b6 0x2645c6805f0f12))) (q (q (w 0xbec1d88187014a 0xd6c057824504b2 0x282c404816b00fe 0x1e2203fc0150076) (w 0x2f400f896d0732 0xe40b384250cc6 0x8ac09e84c90ee6 0x5450587990a92)) (q (w 0x12dc0fd868a812f 0x217c15881c502ce 0x13a052c22b0b66 0xe4c158838f038a) (w 0x1f8c02184510b6e 0x50402f81670d16 0x30405285870be2 0x8ac1db87c5017e)))) (q (q (q (w 0x5b4333875f0d8e 0x54505854d0f1a 0x4fc05285868087 0x5b404b86670086) (w 0x1f143cc854d0f1a 0x1fc00a8a0b076e 0xec02680790f32 0x18449089168087)) (q (w 0x5042f78641103a 0x3ec25583650e46 0x1afc33187730146 0x4cc1f2862d0992) (w 0x2f425a82ff0742 0x128405b80bf0182 0x2cec3c4404f9012 0x1862648773003e))) (q (q (w 0x4cc3c08075003d 0x4fc3c985ef00c2 0x282c2a482fd009e 0x1fc3e28043002a) (w 0x13401d80790f32 0x10c01d87ec8087 0x28c11180ac8077 0xea021c09d064e)) (q (w 0xde4286403b8a9e 0x4b2026cb7906a2 0x3ba027c5f1059a 0x153418086a502fa) (w 0xec354835b0992 0x20440b3825480c3 0x2ab42a686ad03be 0x18434f85490d5e))))) (q (q (q (q (w 0xec34b86a10d52 0x238443883a680c3 0xdec470407580fa 0x1e61ad84b10f76) (w 0x204203ac35b00e9 0x1bf438187010866 0xf4452a80d080ff 0x1e41db835b00fa)) (q (w 0x18404bc15f0a92 0x1fe5cd807e8147 0x2961f584730f3d 0x15943e286cd0ee5) (w 0x18a42f7881d0bf2 0x28e423940ad8be2 0x1405281c1015a 0x1403f807d0992))) (q (q (w 0x1e044108742817f 0x1403f80bf0efe 0x2fe23f809080ff 0x2b422840c18fda) (w 0x2fc54887d10d0e 0x2b6264807d0182 0xdc402b83f31351 0x4d45fc89651442)) (q (w 0x16042f385f50c4e 0x180c1d585b70b62 0x1d0c166808701f2 0x199c322868b0f02) (w 0x2b437e875f0022 0x28c2a48a9100fe 0x57c0ad84a1002a 0x2fa008c06102aa)))) (q (q (q (w 0x20843aa879900fa 0x25c39d85490eae 0x55400886f70d02 0xec431401180c2) (w 0x2d142e940578022 0x2bc05f81ba80c3 0x131c03e803d00c2 0x4402282b909d6)) (q (w 0x2b84249401180ae 0x18c432686870d1e 0xa3426788b280af 0x1dcc3cf86631302) (w 0x227202bc4c900ae 0x16bc136805901e6 0x17e423d84970b06 0xb344b2801b1166))) (q (q (w 0x1e943b685d3051a 0x19143458781173a 0xf4363875f0cce 0x15a02cc07d0f1a) (w 0x1cc02c84c90fa2 0x9c202bc78d0fda 0xa3c18980c301d2 0x57c0aa80570abe)) (q (w 0xec00a831d02b6 0x15e2a685490022 0xa3c03c837d056d 0x1c840aa87990a92) (w 0x4401d80570d42 0x113a02ccb5900af 0x2d9408a80f9009e 0x1524548822f0f4a)))))) (q (q (q (q (q (w 0x288c04f815b02aa 0xec02c84c7063a 0x153402b80450022 0x1efa008c0571646) (w 0x53c28b40458726 0x13e11584fb14ae 0x1a5202bc1870315 0x4400a803b078e)) (q (w 0xc3e940118a9e 0xb45b7403b8022 0x23bc29e80d1011a 0xd6c03a88e10962) (w 0x1fd202cc3b7124a 0x3cc54c40758022 0x1e94229407f8306 0x82401681511126))) (q (q (w 0x16fc2f782f1041a 0x4140cd80ba810f 0x20d40a587fb160a 0x1fc07f82c7010e) (w 0x132401e82ff0036 0x1e64115828b0022 0x3fc0c1401b80fa 0x33c42c815101e6)) (q (w 0x6c3b686b70f3e 0x1fb43cc87c500e6 0xa2c01d82670022 0x1e3401d805900ea) (w 0x15844a884948037 0x16614586b707d6 0x1fe01e82f905fd 0x1d400d879900b2)))) (q (q (q (w 0x1e3401d826700e6 0x6c00885508037 0x1662fb80428037 0x1f4521810d0881) (w 0x18c0e28334810f 0x11404bc35b0882 0x151c00d40458932 0x2bcc216805a813f)) (q (w 0x16e3b986410d0e 0xbfc02780df0041 0x16c264803d0f02 0x1ee404b87c502c2) (w 0x170c41a85b10c12 0xb445ad85bf0b82 0x1cc145807d02ae 0x443f687f51012))) (q (q (w 0xec04f84a104ce 0x151400dc78d0036 0x3cc1ad83dc8043 0x6e446183270f8a) (w 0x2dc20485b107ce 0x263419086630b7e 0xe43b982cb080a 0x1fd411580210036)) (q (w 0x294201cc7d30022 0xb2c4038037038a 0x8401c84c90f02 0x1fd43f6822b076e) (w 0x4c201bc7d30022 0x1ac090403986b6 0x13243e287d9084a 0x13e00887f50596))))) (q (q (q (q (w 0xd6c05a81f101a1 0x40278bc880b7 0x1fd43e9803700b6 0xedc01080110f32) (w 0x134440b40018fda 0xb2c212806b0f22 0x216201bc4c90ee6 0x16fc05b85b10c3e)) (q (w 0x13e165898d0642 0x199c0a8812b0195 0xf417f804f0512 0x1e43e280370f02) (w 0x403987990fea 0x8413380110fda 0x600d854b076e 0x2dc05e80830cc5))) (q (q (w 0x444066868680f3 0x3cc0c3841f027e 0xd6c24582fb0a1a 0x1e43ac86bf015e) (w 0xbec17f40798992 0x2bc02d80790132 0x84000831d0036 0xe4c0ac805880f3)) (q (w 0x199c00f8451016e 0x6540db805f0be2 0x1f1401b84250b8a 0xc745e582cb00f2) (w 0x843f680750f32 0x16600082670abe 0x16602c854b0035 0x21c02284330009)))) (q (q (q (w 0xdc03f400580fa 0x2f2c16580050f8a 0x1cc3cc87ed0fea 0x99c2af80210022) (w 0x6c2a580590002 0x1600b86a08003 0xbe423680d91481 0xfac4fb800500fa)) (q (w 0x99c04a8473065a 0x1600880010212 0x1400080950155 0x5e2048472800b) (w 0x400684750009 0x8608d88588037 0x6c1ab800d01d5 0xc3406940378002))) (q (q (w 0x148c1ec404588ea 0x2fc414824f0402 0x1a8202cc35308e6 0x2039c011093e) (w 0xdc00d800500b2 0x2acc0498052800b 0x157c00dc28f1286 0x6000800504ce)) (q (w 0x445ba400596b2 0x3b400240378002 0x16ac5be40538002 0x24402f807d10c6) (w 0x16615c83290656 0x182029c54500a5 0xa030c0af0132 0x8ac002886300b2)))))))) (q (q (q (q (q (q (q (w 0x440008b751446 0x13c02c820e80f3 0x2dd4029811500f2 0x14511822b0022) (w 0x112027c2670002 0x11603e832d06e6 0x1d3a029c0011445 0x7bc263828b0486)) (q (w 0x1660028001006e 0x78c522808d08a9 0x125403e832d08e6 0x1aa401e82670fe6) (w 0x1402c80110006 0x408a8545007b 0x2f43ca822e80b3 0x199402686a70512))) (q (q (w 0x1cac00b8475008a 0x1e442688ac2809b 0x1e6165843300d6 0x14c02784c70099) (w 0x1640028037007a 0x5c01e404d8002 0x1840db4017800a 0x1401b80170cce)) (q (w 0x5e026800100b2 0x13400b80450d51 0x42a00bc005007a 0xc002886300fa) (w 0x600080170022 0x2002c0350e55 0x1e62000c0170a96 0x3842b580178066)))) (q (q (q (w 0xce000803b078e 0x49201ac0011415 0x6945a48a8900aa 0x440a98107092a) (w 0xc7201bc85900fa 0xce01980110006 0x6945a4836116c1 0xda003c0070012)) (q (w 0x1c00b40098112 0x3401983c701c2 0x41e340078002 0x1e0038b58802f) (w 0x90c14181ab0459 0x1ab434e86990d42 0xc00086950d52 0x4a019c0070022))) (q (q (w 0x1f400b801381c2 0x2812019c0070066 0x401982b90436 0xf1c55a4033800e) (w 0x1c019886301ce 0xce00080110006 0xcc03e8013002e 0x8cc1e54007800e)) (q (w 0x2dc103827d039a 0x263400f820d0506 0x272409d805f1322 0x1f1417f82cb084a) (w 0x1f4c3f687f51796 0x16c0ae8b870022 0x1c2a282fd076e 0x5c009c799006a))))) (q (q (q (q (w 0xa640208178803f 0x2417e8973053e 0x1f400f80e10a8a 0x2d6400380110026) (w 0x29840108a408027 0x7e521807d015e 0x151417e81f904e1 0xd40038b870026)) (q (w 0x974295402195e2 0x102413f83e5093a 0xce4ef829f01aa 0x9aa010c02116b1) (w 0x2e341c5827d0a42 0x2e1c00682710482 0x13fc00c40378a8a 0x2e1c124803708c2))) (q (q (w 0x2f2c2e287c48033 0x17c3f6879900ea 0x151403b801900e6 0x1c40038013006a) (w 0x8600b80198042 0x290c17e80c504e1 0x5e201bcb870a8a 0x243ff81970066)) (q (w 0x31407085a3092a 0x2e1c00f807d0022 0x4c00c8021006e 0x1e43764009800e) (w 0x21c401c81010cea 0x4e1ad80d10db2 0x171c22189910dd9 0x85c04085f90cea)))) (q (q (q (w 0x17c03886350172 0xf44068841f0026 0x281436e86e706b6 0x662a280068027) (w 0x1094035813b1321 0x1b6c00c86ed0596 0x1b9c36e86950026 0x400886d50da6)) (q (w 0xa640b240138012 0x219410481d503da 0x660d3886d02ba 0x23c1ec80db0901) (w 0x21b45c38b21149a 0x2e1c00c8077034e 0x7e00380090026 0x72c059808d0095))) (q (q (w 0x2194010c8a10412 0x14940b24033834e 0xae4244803300ee 0x2e1c0d3886d003e) (w 0x4e00380090026 0x640104017802e 0x5c5c381a710ca 0x1c004801300fa)) (q (w 0x11d418d80908027 0x1b6400d8a04802f 0x6600080090026 0x31c58081d90109) (w 0x7e00882410716 0x61c0c28093107d 0x21b45c380af003e 0x21b400d8281034e)))))) (q (q (q (q (q (w 0x4c0048019034e 0xec2a58007800e 0x51c0df80b08013 0x38442c800700fa) (w 0x2ac004c009006a 0x281400086d9000e 0x2ac00340018002 0x2400081a710da)) (q (w 0x4400188628027 0x2400384010026 0x228422c80b28007 0x4c001807d0416) (w 0x240038001034e 0xe1d081dc8003 0x117c54f807b030d 0x74c4d7835b00c6))) (q (q (w 0x8c00040078002 0xedc0d180068013 0x1e000835b153e 0x8dc000401196b2) (w 0x6611c80008027 0x200dc2df0001 0xaa4000401f83a6 0x8e09180008043)) (q (w 0x2019c1170001 0xacc0004035823a 0xe60898000806f 0x201dc1190001) (w 0x43c000403d85b2 0x11615d80008083 0x2025c2bf0001 0xb94000404d857a)))) (q (q (q (w 0x14e1608000809f 0x202cc1c90001 0x8f4000405b83a2 0x18e170800080c3) (w 0x2035c2b50001 0x244c000407390ee 0x1e6054800080eb 0x203eca170001)) (q (w 0x29cc000407f8966 0x20e54780008103 0x2042c3890001 0xebc0004087879e) (w 0x23626a80008113 0x2047c7eb0001 0xb7400040919612 0x2565bd80008127))) (q (q (w 0x204bc29b0001 0x278c000409f8a12 0x2a62b980008147 0x2055c3c10001) (w 0x20f400040ad89e6 0x2c640a8000815f 0x2059ca0f0001 0x211400040b58b2a)) (q (w 0x2ee4e980008173 0x205eca9d0001 0x68c00040bf97e6 0x30e13980008183) (w 0x2062c5970001 0x276400040c795d2 0x32e2e880008193 0x2066c2d50001))))) (q (q (q (q (w 0x26bc00040cf8bd2 0x17602e800081a3 0x2069cb730001 0x105c00040d596a6) (w 0x366167800081af 0x200ec01d0001 0x23dc00040318062 0x26e04d800081b7)) (q (w 0x206fca650001 0x1304000406d80da 0x38e0e7800081c3 0x2073cbb90001) (w 0xc1400040e9835a 0x625d800081d7 0x20c005c8c10015 0x30a076c0db0107))) (q (q (w 0x26d2077c29d033a 0x3c606a8b890a26 0xedc058853f0171 0x1745ac40f596b2) (w 0x3d61db80f501ef 0x2d6207bc3b701ed 0x1ec04140f9803e 0x1e406d8053030a)) (q (w 0x3d406880f90107 0x3a617a80e881eb 0x50409f805f016e 0xa2c06385bf0f26) (w 0x15243e98a0b0fea 0xedc04d80f300ba 0x2de07a80f916b2 0x1e4c2f7893b0f11)))) (q (q (q (w 0x4cc548808f0282 0x87c13880a30176 0x2b4456f805f00f6 0x3342a4816b0016) (w 0x13f2047c0f30022 0x29400080430042 0xa2c00486b70992 0x26c5a78a0b0fea)) (q (w 0x34407c80b7011e 0x3d4047855101ea 0x605b80f901a2 0x84433807b0555) (w 0x2d62004c04500fa 0x1514000c7990002 0x28a047c0f70087 0x3a2052cadb01ae))) (q (q (w 0x1f1407d80b78d82 0x29407987d31796 0x7c04180d101c2 0x23c06880430022) (w 0x79404e40018002 0x130c00583e70ffe 0x4dc031851f008e 0x97c0eb84470272)) (q (w 0x241a580370252 0x2d62008c07f0106 0x26a000c7990002 0x1e6400f80d50a26) (w 0xde00080f10002 0x10e01c8041031d 0x2d62041c0710129 0x30a047c3b701c2))))))) (q (q (q (q (q (q (w 0x16410083cb0532 0x23c01b409581de 0x2f2000c0010182 0x1b400040378516) (w 0xedc2a3805c8003 0x2047c00116b2 0x5d406740bb8a8e 0x3e40758205004a)) (q (w 0x7fc4334025811e 0x14c03c80eb004a 0x965ac808f01f2 0xde50580370fe9) (w 0x17405280f3016d 0x1c06880250176 0xf42168b6a811f 0x1f145e580370052))) (q (q (w 0x18a42df82c3003e 0x23c2c3879310be 0x26c003802501e6 0x2322014c0bb003e) (w 0x9c4433807b005a 0x4014807d008a 0x1f4c06880bb003e 0x1b4000854b16b2)) (q (w 0x67454282788053 0x13c00d8adb0156 0x7dc02e801f008a 0x2acc0738097008a) (w 0x1c06083b70172 0x7c01480010056 0xac24a400796b2 0x945ac803b006a)))) (q (q (q (w 0x600380290002 0x2cc003c2b90376 0xe841ea82a0804b 0xbdc55e847307b2) (w 0x13405985490196 0xe84135401d803a 0x13400e85510a76 0xfe4037401d8002)) (q (w 0x1342a384730742 0x943f980df003a 0x7602980590002 0x82012c01f000d) (w 0x16c00080250fe6 0x13743e64025803a 0x406280a101b6 0x602014c025003a))) (q (q (w 0x410281a900e6 0x9402581f300f2 0x684433402b8052 0x6403c802b068e) (w 0x40128029003a 0x2c0c17b8088803b 0x8242418264804b 0x277406f4029803e)) (q (w 0x400e87f30057 0x9c402780ac805b 0xd60208039031e 0x277419689f700ad) (w 0x188c1c840378002 0x1f4064808710ce 0xbca01dc0af008a 0x200c13881f30092))))) (q (q (q (q (w 0xda01ec00117f6 0xb400e800117f6 0x8c02b8000806f 0xdc003404f80ce) (w 0x10401c8056800f 0xd1c02240378002 0x2c0c06680bf004a 0x1fe42a840258002)) (q (w 0x11412f801b090a 0x82c005801900ea 0x5da00cc08300e2 0x9400c80370a8e) (w 0x4003802d17f6 0x2d6c5ba401b803a 0x5043c985bf140a 0x81c040805f0586))) (q (q (w 0x7407988630136 0xb4003802501c6 0x116448e40398002 0x7cc48d40418aa2) (w 0xe402a80410012 0x64027801b0aa2 0x9400e8bfb006e 0x400380e3005a)) (q (w 0x3745d98bbc800f 0x219a004c1a71776 0xae400f803100c2 0x40038009034e) (w 0x1d3a003c0070182 0x2dd42638251104e 0xe4c04e83b51582 0xa41c783730132)))) (q (q (q (w 0x244243848f0402 0xb0c049854b0a9a 0x23641e58013009a 0x4003832900b2) (w 0x37c196801f0572 0x7f400b40098002 0x2600080070012 0x7c15c89430001)) (q (w 0xae44a140098012 0x4004802b003e 0xfc19580e48013 0x5e00480c48027) (w 0x2cc26e8a330f99 0x3e00b800f0002 0x4239832d164d 0x2406d800f0572))) (q (q (w 0xb9c0418176801f 0x153401a80ad0a96 0x3c00480070a8a 0x6342a682e6802f) (w 0xcc0118067015a 0x277400940198a8a 0x5c15c80190027 0x3c0048001000e)) (q (w 0x8c033818e802f 0xec4ee803c8033 0x2400080070a8a 0x3c00b80190086) (w 0x6c15c80128037 0x3c00080170032 0x1540f980ac801f 0x9c52f854d044a)))))) (q (q (q (q (w 0x6a4105820500d2 0x20c038800a8027 0x24009800e802f 0x822004c001000e) (w 0x297a007c0710442 0xf2c0008007065a 0x1dc010401380b2 0x2400980ed00a6)) (q (w 0x297c0f98ade8033 0x6a40138a5b040a 0x4c02580ed0032 0x5da009c001000e) (w 0x152c4eb800f013e 0x126c0d0806b0a9a 0xf2c00080070012 0x42007c01300b2))) (q (q (w 0x11417380330146 0x151400580490042 0x45fd80070a9a 0x5dc031809e8017) (w 0x152c5fd80170016 0x2407180070a9a 0x2e00780130002 0x61c00380090006)) (q (w 0x2c03f80db00b6 0x152001c009000e 0x2234023802f0116 0x6a4198807b16de) (w 0x42a68003001f 0x24003800b011a 0x82c24283908007 0x2d406f80510092)))) (q (q (q (w 0x234053807f0002 0x2342a68003001e 0x400480070016 0x2c40428a2e8007) (w 0x2032004c0150166 0x81400482b901a6 0x254054854501de 0x69c0618299037a)) (q (w 0x260018001000e 0x16f401380d30a71 0x12413d814d01b2 0xa0c032800901e6) (w 0x254102820d00be 0x1c0618299037a 0x1b40008003034e 0x2001c00d0003))) (w 0x3000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h55 h59 h80 h87 h95 h103 h107 h120 h123 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u23 := (R u87 Z1129 87)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u43 := (R u107 Z2170 107)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u107 (R u103 Z2425 103) 107) 127)
  have u128 := (R u127 (R (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) u125 125) 127)
  have good : Claims4 f s2577891 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u87 Z1167 87),(R u107 Z2255 107),Z3816⟩,⟨(R Z374 u16 16),(R (R Z1393 u95 95) u123 123),Z2624,Z3952⟩,⟨Z633,(R u128 (R u80 Z1652 80) 128),Z2991,Z4063⟩,⟨(R u82 (R u65 Z859 65) 82),Z1955,Z3456,(R Z4164 u120 120)⟩⟩,⟨⟨(R u65 Z116 65),(R u87 Z1214 87),Z2330,Z3864⟩,⟨(R u65 Z446 65),Z1440,Z2700,Z3972⟩,⟨Z660,(R u98 Z1742 98),(R u128 Z3110 128),Z4086⟩,⟨(R u87 Z950 87),(R u103 Z2042 103),Z3546,(R u87 Z950 87)⟩⟩,⟨⟨(R u1 Z206 1),Z1277,Z2364,Z3912⟩,⟨Z529,(R (R Z1499 u95 95) u125 125),Z2788,Z4006⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1827 98),Z3222,Z4128⟩,⟨(R u82 Z1009 82),(R u34 Z2125 34),Z3615,(R u82 Z1009 82)⟩⟩,⟨⟨Z302,(R u82 Z1329 82),Z2537,Z3933⟩,⟨(R u107 Z557 107),Z1534,Z2932,Z4043⟩,⟨(R u80 Z812 80),Z1898,Z3333,(R Z4146 u120 120)⟩,⟨(R u18 Z1083 18),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3726,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R u87 Z1180 87) u95 95) u119 119),(R u107 Z2259 107),Z3833⟩,⟨(R u80 Z396 80),Z1400,(R (R Z2642 u119 119) u123 123),Z3956⟩,⟨Z646,(R u34 (R u1 Z1669 1) 34),Z2997,Z4069⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3463,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1236,Z2335,Z3874⟩,⟨(R u65 Z452 65),Z1453,(R u55 Z2712 55),(R Z3977 u120 120)⟩,⟨Z666,(R u103 Z1778 103),Z3117,Z4093⟩,⟨(R u87 Z962 87),Z2064,Z3574,(R u87 Z962 87)⟩⟩,⟨⟨(R u65 Z231 65),Z1286,Z2381,Z3916⟩,⟨(R u107 Z542 107),Z1503,(R u63 (R u55 Z2811 55) 63),(R Z4010 u120 120)⟩,⟨(R u80 Z752 80),(R u98 Z1839 98),(R u128 (R u127 Z3294 127) 128),Z4132⟩,⟨(R u87 Z1051 87),(R u34 Z2137 34),Z3620,(R u87 Z1051 87)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z1363 u31 31) u59 59),(R u34 (R u18 Z2557 18) 34),Z3937⟩,⟨Z581,Z1606,Z2946,Z4047⟩,⟨(R u80 Z816 80),(R u34 Z1910 34),Z3352,Z4150⟩,⟨(R u18 Z1093 18),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3741,(R u18 Z1093 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1197,(R (R Z2299 u47 47) u61 61),Z3841⟩,⟨(R u1 Z408 1),Z1407,Z2647,Z3960⟩,⟨Z651,(R u98 (R u65 Z1695 65) 98),Z3017,Z4074⟩,⟨(R u82 Z906 82),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3488,(R u82 Z906 82)⟩⟩,⟨⟨Z158,Z1262,Z2343,Z3896⟩,⟨(R Z483 u2 2),(R (R Z1473 u31 31) u61 61),(R (R Z2747 u119 119) u125 125),Z3983⟩,⟨Z690,(R u103 Z1791 103),(R (R Z3199 u61 61) u64 64),Z4097⟩,⟨(R u18 Z981 18),(R u107 Z2093 107),Z3589,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1302 18),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3921⟩,⟨Z546,Z1516,(R u55 Z2862 55),Z4014⟩,⟨(R u80 Z804 80),(R u103 Z1880 103),(R u128 (R Z3316 u120 120) 128),(R Z4137 u120 120)⟩,⟨(R u87 Z1063 87),(R u98 Z2152 98),Z3637,(R u87 Z1063 87)⟩⟩,⟨⟨(R u103 (R u87 Z336 87) 103),Z1369,(R u98 (R u82 Z2583 82) 98),Z3941⟩,⟨Z615,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2959 u123 123) u125 125),Z4051⟩,⟨(R u80 Z821 80),(R u34 Z1924 34),Z3412,Z4156⟩,⟨(R u82 Z1109 82),Z2240,Z3759,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1205 u23 23),(R (R Z2325 u111 111) u125 125),Z3858⟩,⟨(R u1 Z423 1),Z1424,Z2681,Z3966⟩,⟨Z656,(R u98 Z1732 98),(R (R Z3094 u59 59) u64 64),Z4078⟩,⟨Z917,Z2031,Z3495,Z917⟩⟩,⟨⟨(R u1 Z195 1),Z1268,Z2357,Z3903⟩,⟨Z513,(R Z1494 u95 95),Z2753,Z3992⟩,⟨Z707,(R u34 Z1811 34),(R u128 Z3215 128),Z4101⟩,⟨(R u82 Z999 82),(R u107 Z2103 107),Z3596,(R u82 Z999 82)⟩⟩,⟨⟨Z261,(R u82 Z1316 82),(R u128 (R u80 Z2481 80) 128),Z3926⟩,⟨(R u107 Z551 107),Z1529,(R u55 Z2869 55),Z4037⟩,⟨(R u80 Z808 80),Z1887,Z3323,Z4141⟩,⟨Z1074,(R u107 Z2198 107),Z3670,Z1074⟩⟩,⟨⟨(R u87 Z343 87),(R Z1388 u95 95),Z2598,Z3946⟩,⟨Z628,(R u128 (R u80 Z1648 80) 128),Z2965,Z4059⟩,⟨(R u80 Z829 80),(R u98 Z1942 98),Z3434,Z4160⟩,⟨(R u82 Z1121 82),(R u107 Z2250 107),Z3764,(R u82 Z1121 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R u87 Z1176 87) u95 95),(R u107 Z2256 107),Z3821⟩,⟨(R Z377 u16 16),Z1394,Z2630,Z3953⟩,⟨Z634,Z1659,Z2992,Z4064⟩,⟨(R u82 (R u65 Z862 65) 82),(R u103 Z1988 103),Z3458,Z4165⟩⟩,⟨⟨(R u65 Z125 65),(R u87 Z1216 87),Z2331,Z3866⟩,⟨(R u65 Z447 65),Z1441,(R u55 Z2703 55),Z3974⟩,⟨Z663,(R u98 (R Z1745 u66 66) 98),(R u128 Z3114 128),Z4090⟩,⟨Z952,(R u103 Z2044 103),Z3553,Z952⟩⟩,⟨⟨(R u1 Z207 1),Z1280,Z2365,Z3913⟩,⟨(R Z536 u43 43),Z1500,(R Z2801 u120 120),Z4007⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1828 98),(R Z3228 u125 125),(R Z4129 u120 120)⟩,⟨(R u82 Z1011 82),(R u34 Z2128 34),Z3616,(R u82 Z1011 82)⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R u82 Z1332 82),Z2538,Z3934⟩,⟨(R u107 Z558 107),Z1535,(R (R Z2933 u59 59) u61 61),Z4044⟩,⟨(R u80 Z813 80),Z1903,Z3337,Z4147⟩,⟨(R u18 Z1087 18),(R (R u107 Z2218 107) u111 111),Z3733,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R u87 Z1181 87) u95 95) u119 119),Z2275,Z3835⟩,⟨Z398,Z1401,(R Z2644 u123 123),(R Z3957 u120 120)⟩,⟨Z647,(R u98 (R u65 Z1689 65) 98),Z2998,Z4070⟩,⟨(R u82 Z901 82),(R (R u103 Z2007 103) u119 119),Z3464,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1248,Z2337,Z3875⟩,⟨Z459,(R (R Z1469 u31 31) u61 61),Z2732,Z3978⟩,⟨Z669,(R u107 Z1780 107),(R Z3121 u123 123),Z4094⟩,⟨Z963,Z2070,Z3575,Z963⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1290 18),Z2435,Z3917⟩,⟨Z543,Z1504,(R u63 (R u55 Z2817 55) 63),Z4011⟩,⟨(R u80 Z755 80),Z1850,(R u128 (R u127 Z3296 127) 128),Z4134⟩,⟨(R u87 Z1052 87),(R u98 Z2145 98),Z3632,(R u87 Z1052 87)⟩⟩,⟨⟨(R u103 Z333 103),(R (R Z1364 u31 31) u59 59),(R u34 (R u18 Z2560 18) 34),Z3938⟩,⟨(R Z588 u16 16),Z1617,Z2947,Z4048⟩,⟨(R u80 Z817 80),(R u34 Z1912 34),Z3385,Z4153⟩,⟨(R u18 Z1094 18),Z2223,Z3745,(R u18 Z1094 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1199,(R (R Z2300 u47 47) u61 61),Z3848⟩,⟨(R u1 Z411 1),Z1412,Z2652,Z3962⟩,⟨Z652,(R u34 (R Z1729 u2 2) 34),Z3071,(R Z4075 u120 120)⟩,⟨(R u82 Z907 82),Z2011,Z3489,(R u82 Z907 82)⟩⟩,⟨⟨(R Z164 u2 2),Z1264,Z2345,Z3897⟩,⟨(R Z484 u2 2),Z1479,(R (R Z2748 u119 119) u125 125),Z3984⟩,⟨(R Z694 u16 16),(R u107 Z1792 107),(R (R Z3200 u61 61) u64 64),Z4098⟩,⟨(R u18 Z982 18),(R u107 Z2094 107),Z3591,(R u18 Z982 18)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1303 18),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3923⟩,⟨(R u107 Z547 107),Z1525,(R u55 Z2863 55),Z4034⟩,⟨(R u80 Z805 80),(R u103 Z1881 103),Z3317,Z4138⟩,⟨(R u87 Z1064 87),(R u98 Z2154 98),Z3639,(R u87 Z1064 87)⟩⟩,⟨⟨(R u87 Z340 87),Z1370,(R u98 (R u82 Z2586 82) 98),Z3942⟩,⟨Z618,(R u128 Z1645 128),(R (R Z2960 u123 123) u125 125),Z4052⟩,⟨(R u80 Z822 80),(R u98 Z1932 98),Z3417,Z4157⟩,⟨(R u82 Z1113 82),Z2241,Z3760,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨Z88,(R u87 Z1210 87),(R (R Z2326 u111 111) u125 125),Z3860⟩,⟨(R u65 Z440 65),Z1425,Z2682,Z3967⟩,⟨Z657,(R u98 Z1735 98),(R (R Z3096 u59 59) u64 64),Z4083⟩,⟨Z926,(R Z2034 u39 39),Z3496,Z926⟩⟩,⟨⟨(R u1 Z200 1),Z1271,Z2361,Z3904⟩,⟨Z515,(R (R Z1495 u95 95) u125 125),Z2755,Z3998⟩,⟨Z722,(R u34 Z1812 34),(R u128 Z3216 128),Z4124⟩,⟨(R u82 Z1000 82),(R u107 Z2106 107),Z3604,(R u82 Z1000 82)⟩⟩,⟨⟨Z262,(R u82 Z1319 82),Z2488,Z3927⟩,⟨(R u107 Z554 107),Z1530,Z2875,Z4040⟩,⟨(R u80 Z809 80),(R u103 Z1892 103),Z3325,Z4142⟩,⟨(R u18 Z1077 18),(R u107 Z2200 107),Z3691,(R u18 Z1077 18)⟩⟩,⟨⟨(R u103 (R u87 Z345 87) 103),(R (R Z1389 u95 95) u123 123),(R u55 Z2601 55),Z3947⟩,⟨Z630,(R u80 Z1649 80),Z2966,Z4060⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1943 98),Z3439,Z4161⟩,⟨(R u87 Z1156 87),(R u107 Z2252 107),Z3765,(R u87 Z1156 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R u87 Z1177 87) u95 95) u119 119),(R u107 Z2257 107),Z3823⟩,⟨(R Z378 u16 16),Z1395,Z2636,Z3954⟩,⟨Z638,(R u34 (R u1 Z1666 1) 34),Z2994,Z4065⟩,⟨(R u82 (R u65 Z864 65) 82),(R u103 Z1991 103),Z3460,Z4166⟩⟩,⟨⟨(R u65 Z126 65),(R Z1234 u120 120),Z2332,Z3868⟩,⟨(R u65 Z449 65),Z1446,(R u55 Z2704 55),Z3975⟩,⟨Z664,Z1746,(R u128 Z3115 128),Z4091⟩,⟨(R u87 Z960 87),(R u103 Z2046 103),Z3560,(R u87 Z960 87)⟩⟩,⟨⟨(R u1 Z213 1),Z1282,Z2374,(R Z3914 u120 120)⟩,⟨Z539,Z1501,(R Z2805 u120 120),Z4008⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1836 98),(R u128 (R u127 Z3291 127) 128),Z4130⟩,⟨Z1023,(R u34 Z2131 34),Z3618,Z1023⟩⟩,⟨⟨(R u87 Z329 87),Z1337,Z2539,Z3935⟩,⟨Z559,Z1536,(R (R Z2934 u59 59) u61 61),Z4045⟩,⟨(R u80 Z814 80),Z1905,Z3339,Z4148⟩,⟨(R u18 Z1088 18),(R (R (R u107 Z2219 107) u111 111) u123 123),Z3735,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1182,Z2276,Z3837⟩,⟨(R u80 Z399 80),Z1404,(R (R Z2645 u119 119) u123 123),Z3958⟩,⟨Z648,(R u98 (R u65 Z1692 65) 98),Z3001,Z4072⟩,⟨(R u82 Z902 82),(R (R (R u103 Z2008 103) u111 111) u119 119),Z3465,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1259,Z2339,Z3879⟩,⟨Z460,(R (R Z1470 u31 31) u61 61),Z2733,Z3979⟩,⟨Z670,(R u107 (R u103 Z1789 103) 107),Z3177,(R Z4095 u120 120)⟩,⟨Z967,(R Z2088 u43 43),Z3578,Z967⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1297 18),(R (R Z2456 u47 47) u64 64),Z3918⟩,⟨Z544,Z1510,(R u55 (R (R Z2829 u23 23) u39 39) 55),Z4012⟩,⟨Z761,Z1852,(R u128 (R u127 Z3297 127) 128),Z4135⟩,⟨(R u87 Z1053 87),(R u98 Z2148 98),Z3633,(R u87 Z1053 87)⟩⟩,⟨⟨(R u87 Z334 87),(R (R Z1366 u31 31) u59 59),(R u34 (R u18 Z2561 18) 34),Z3939⟩,⟨(R Z590 u16 16),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2948,Z4049⟩,⟨(R u80 Z818 80),(R u34 Z1918 34),Z3395,(R Z4154 u120 120)⟩,⟨(R u82 Z1103 82),Z2235,Z3756,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1200,(R (R Z2302 u47 47) u61 61),Z3849⟩,⟨(R u1 Z415 1),Z1413,Z2655,Z3964⟩,⟨Z653,(R u98 Z1730 98),(R (R Z3092 u59 59) u64 64),Z4076⟩,⟨(R u82 Z910 82),Z2026,Z3491,(R u82 Z910 82)⟩⟩,⟨⟨(R Z165 u2 2),Z1265,Z2351,Z3901⟩,⟨(R Z509 u66 66),Z1481,(R (R Z2750 u119 119) u125 125),Z3988⟩,⟨(R Z695 u16 16),Z1799,(R (R Z3201 u61 61) u64 64),Z4099⟩,⟨(R u82 Z997 82),Z2097,Z3593,(R u82 Z997 82)⟩⟩,⟨⟨Z244,(R u18 Z1305 18),(R u80 Z2479 80),Z3924⟩,⟨(R u107 Z548 107),Z1527,(R u55 Z2865 55),Z4035⟩,⟨(R u80 Z806 80),(R u103 Z1882 103),Z3318,Z4139⟩,⟨(R u87 Z1065 87),(R u98 Z2157 98),Z3641,(R u87 Z1065 87)⟩⟩,⟨⟨(R u103 Z341 103),Z1375,(R u98 (R u82 Z2587 82) 98),Z3944⟩,⟨Z621,(R u80 Z1646 80),(R (R Z2961 u123 123) u125 125),Z4055⟩,⟨(R u80 Z825 80),(R u98 Z1936 98),Z3418,(R Z4158 u120 120)⟩,⟨(R u82 Z1115 82),Z2242,Z3762,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u87 Z1211 87),(R (R Z2328 u111 111) u125 125),Z3861⟩,⟨(R u65 Z441 65),Z1429,(R Z2696 u120 120),Z3968⟩,⟨Z658,(R u98 Z1736 98),(R Z3097 u64 64),Z4084⟩,⟨(R u87 Z948 87),(R u103 Z2039 103),Z3521,(R u87 Z948 87)⟩⟩,⟨⟨(R u1 Z201 1),Z1273,Z2362,Z3908⟩,⟨Z518,(R (R Z1496 u95 95) u125 125),Z2776,Z4000⟩,⟨Z724,(R u34 Z1813 34),(R u128 Z3217 128),Z4126⟩,⟨(R u82 Z1007 82),Z2109,Z3613,(R u82 Z1007 82)⟩⟩,⟨⟨Z277,(R u82 Z1323 82),Z2511,Z3930⟩,⟨Z555,Z1532,Z2912,Z4041⟩,⟨(R u80 Z810 80),(R u103 Z1893 103),Z3327,Z4143⟩,⟨(R u18 Z1081 18),(R u107 Z2205 107),Z3697,(R u18 Z1081 18)⟩⟩,⟨⟨(R u103 (R u87 Z346 87) 103),(R (R Z1390 u95 95) u123 123),(R Z2618 u59 59),Z3948⟩,⟨Z631,(R u128 Z1650 128),Z2969,(R Z4061 u120 120)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),Z3451,(R Z4162 u120 120)⟩,⟨(R u87 Z1158 87),(R u107 Z2253 107),Z3784,(R u87 Z1158 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R u87 Z1179 87) u95 95) u119 119),(R u107 Z2258 107),Z3830⟩,⟨Z395,Z1399,(R (R Z2641 u119 119) u123 123),Z3955⟩,⟨Z645,(R u34 (R u1 Z1668 1) 34),Z2995,Z4066⟩,⟨(R u82 (R u65 Z866 65) 82),(R u103 Z1997 103),Z3462,Z4167⟩⟩,⟨⟨(R u65 Z127 65),Z1235,Z2333,Z3873⟩,⟨(R u65 Z450 65),Z1447,Z2710,Z3976⟩,⟨Z665,(R u107 (R u103 Z1777 103) 107),(R u128 Z3116 128),Z4092⟩,⟨(R u87 Z961 87),(R Z2063 u120 120),Z3572,(R u87 Z961 87)⟩⟩,⟨⟨(R u65 Z227 65),Z1285,Z2375,Z3915⟩,⟨Z541,Z1502,(R u63 (R u55 Z2808 55) 63),(R Z4009 u120 120)⟩,⟨(R u80 Z751 80),(R u98 Z1837 98),(R u128 (R u127 Z3293 127) 128),Z4131⟩,⟨(R Z1046 u23 23),(R u34 Z2132 34),Z3619,(R Z1046 u23 23)⟩⟩,⟨⟨(R u103 Z330 103),Z1341,(R u34 (R u18 Z2551 18) 34),(R Z3936 u120 120)⟩,⟨Z565,Z1552,(R (R Z2938 u59 59) u61 61),(R Z4046 u120 120)⟩,⟨(R u80 Z815 80),(R u34 Z1906 34),Z3341,Z4149⟩,⟨(R u18 Z1089 18),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3739,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1196,(R (R Z2297 u47 47) u61 61),Z3840⟩,⟨Z406,Z1406,(R (R Z2646 u119 119) u123 123),Z3959⟩,⟨Z650,(R u98 (R u65 Z1694 65) 98),Z3015,Z4073⟩,⟨(R u82 Z903 82),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3467,(R u82 Z903 82)⟩⟩,⟨⟨Z139,Z1260,Z2341,Z3881⟩,⟨Z471,(R (R Z1471 u31 31) u61 61),Z2745,Z3980⟩,⟨Z671,(R u107 (R u103 Z1790 103) 107),(R (R Z3198 u61 61) u64 64),(R Z4096 u120 120)⟩,⟨Z970,(R u107 Z2091 107),Z3579,Z970⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1299 18),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3919⟩,⟨(R u107 Z545 107),Z1513,(R u55 Z2860 55),Z4013⟩,⟨(R (R Z776 u95 95) u111 111),(R Z1875 u39 39),(R u128 (R u127 Z3300 127) 128),Z4136⟩,⟨Z1058,(R u98 Z2151 98),Z3635,Z1058⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z1367 u31 31) u59 59),(R u98 (R u82 Z2577 82) 98),Z3940⟩,⟨(R Z591 u16 16),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2958,Z4050⟩,⟨(R u80 Z819 80),(R u34 Z1922 34),Z3399,Z4155⟩,⟨(R u82 Z1107 82),Z2236,Z3758,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1202,(R (R Z2323 u111 111) u125 125),Z3854⟩,⟨(R u1 Z420 1),Z1421,Z2656,Z3965⟩,⟨Z654,(R u98 Z1731 98),(R (R Z3093 u59 59) u64 64),Z4077⟩,⟨(R u82 (R Z916 u66 66) 82),Z2029,Z3493,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z194,Z1267,Z2356,Z3902⟩,⟨Z512,Z1490,(R (R Z2752 u119 119) u125 125),Z3991⟩,⟨Z705,(R u34 Z1810 34),(R u128 Z3214 128),Z4100⟩,⟨(R u82 Z998 82),(R u107 Z2102 107),Z3595,(R u82 Z998 82)⟩⟩,⟨⟨Z249,(R u18 Z1306 18),(R u128 (R u80 Z2480 80) 128),Z3925⟩,⟨Z550,Z1528,(R u55 Z2866 55),Z4036⟩,⟨(R u80 Z807 80),Z1886,Z3321,Z4140⟩,⟨Z1069,(R u98 Z2160 98),Z3661,Z1069⟩⟩,⟨⟨(R u103 (R u87 Z342 87) 103),Z1381,Z2594,Z3945⟩,⟨Z622,(R u128 Z1647 128),(R (R Z2964 u123 123) u125 125),Z4056⟩,⟨(R u80 Z827 80),(R u98 Z1937 98),Z3427,Z4159⟩,⟨(R u82 Z1120 82),(R Z2247 u43 43),Z3763,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u87 Z1213 87),Z2329,Z3863⟩,⟨(R u65 Z443 65),Z1430,(R Z2699 u120 120),Z3971⟩,⟨Z659,(R u98 Z1739 98),(R u128 Z3109 128),Z4085⟩,⟨(R u87 Z949 87),(R u103 Z2041 103),Z3525,(R u87 Z949 87)⟩⟩,⟨⟨(R u1 Z205 1),Z1274,Z2363,Z3909⟩,⟨Z524,(R (R Z1497 u95 95) u125 125),Z2787,Z4005⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1826 98),(R u128 Z3218 128),Z4127⟩,⟨(R u82 Z1008 82),Z2115,Z3614,(R u82 Z1008 82)⟩⟩,⟨⟨Z300,(R u82 Z1325 82),Z2525,Z3931⟩,⟨(R u107 Z556 107),Z1533,Z2922,Z4042⟩,⟨(R u80 Z811 80),(R u103 Z1894 103),Z3328,(R Z4145 u120 120)⟩,⟨(R u18 Z1082 18),(R u107 Z2211 107),Z3706,(R u18 Z1082 18)⟩⟩,⟨⟨Z353,(R (R Z1392 u95 95) u123 123),Z2623,Z3951⟩,⟨Z632,(R u128 (R u80 Z1651 80) 128),Z2990,Z4062⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1950 98),Z3452,(R Z4163 u120 120)⟩,⟨(R u87 Z1161 87),(R u107 Z2254 107),Z3813,(R u87 Z1161 87)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
