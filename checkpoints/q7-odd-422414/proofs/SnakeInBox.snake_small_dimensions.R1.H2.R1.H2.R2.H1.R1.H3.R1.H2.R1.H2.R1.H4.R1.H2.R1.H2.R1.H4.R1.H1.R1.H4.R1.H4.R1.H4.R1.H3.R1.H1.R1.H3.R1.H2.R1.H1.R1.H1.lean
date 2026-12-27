import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2521447 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11142112670088899641358) (lf 778271) (lf 136353267253326)) (node (lf 113810124955787) (lf 101717107974297) (lf 132506990739632) (lf 113810124955787)) (node (lf 118207768879239) (lf 15638143177) (lf 3309861) (lf 118207768879239)) (node (lf 1302681) (lf 679955) (lf 3539313) (lf 1302681))) (node (node (lf 13356032135) (lf 132503030849705) (lf 128108608413863) (lf 13356032135)) (node (lf 14027202705) (lf 1466523) (lf 13872528070710125199416) (lf 14027202705)) (node (lf 48929945346069) (lf 7315529805) (lf 3522871) (lf 48929945346069)) (node (lf 56628540203047) (lf 1761367) (lf 3441021) (lf 56628540203047))) (node (node (lf 11476787339) (lf 7852171315) (lf 132506789404873) (lf 11476787339)) (node (lf 12013756563) (lf 1745101) (lf 778303) (lf 12013756563)) (node (lf 2080595979) (lf 12322848423038629232654) (lf 3359063) (lf 2080595979)) (node (lf 12416524455) (lf 48934106505241) (lf 86871619387416) (lf 12416524455))) (node (node (lf 25840603766799) (lf 11437260579666835849238) (lf 1941613) (lf 25840603766799)) (node (lf 30238650343447) (lf 127008023044231) (lf 3547567) (lf 30238650343447)) (node (lf 34636696870935) (lf 114912858316945) (lf 3424615) (lf 34636696870935)) (node (lf 1417261) (lf 5570650139) (lf 136350046027806) (lf 1417261)))) (node (node (node (lf 9799024774) (lf 97318524477583) (lf 1810649) (lf 136354877866086)) (node (lf 113811198697607) (lf 136901614297241) (lf 203417436569650) (lf 113811198697607)) (node (lf 118209782145171) (lf 5302231115) (lf 3309867) (lf 118209782145171)) (node (lf 1286289) (lf 14228807826) (lf 3506547) (lf 1286289))) (node (node (lf 40133852274697) (lf 1080961228892078224) (lf 127558852591782) (lf 40133852274697)) (node (lf 1812127763) (lf 4094074909) (lf 136904835801273) (lf 1812127763)) (node (lf 10330573028832560988168) (lf 14832738507) (lf 3178821) (lf 10330573028832560988168)) (node (lf 100616656707719) (lf 12617996332616565440534) (lf 3441023) (lf 100616656707719))) (node (node (lf 13624500363) (lf 12685090997) (lf 136905372803273) (lf 13624500363)) (node (lf 86321931657363) (lf 56630687948871) (lf 8658034801) (lf 86321931657363)) (node (lf 10537361547) (lf 113813078204559) (lf 3490135) (lf 10537361547)) (node (lf 12416524425) (lf 14564384969) (lf 86871887822876) (lf 12416524425))) (node (node (lf 25840603750407) (lf 101717107859607) (lf 7584194637) (lf 25840603750407)) (node (lf 30238650327059) (lf 5436416071) (lf 3522833) (lf 30238650327059)) (node (lf 10551960982613777399830) (lf 16174948559) (lf 3342697) (lf 10551960982613777399830)) (node (lf 11879686315) (lf 1558297153620230170) (lf 117659958689846) (lf 11879686315)))) (node (node (node (lf 4764917767) (lf 96768768688270) (lf 843875) (lf 4764917767)) (node (lf 7600842263877932630150) (lf 1116994424628740248) (lf 991349) (lf 7600842263877932630150)) (node (lf 118209782145159) (lf 614411) (lf 3506479) (lf 118209782145159)) (node (lf 1417385) (lf 14564368595) (lf 3424633) (lf 1417385))) (node (node (lf 1138699) (lf 1378131176279400466) (lf 66528037642343) (lf 1138699)) (node (lf 5570256915) (lf 103915929829532) (lf 136904768684216) (lf 5570256915)) (node (lf 14564139161) (lf 15906611405) (lf 3211591) (lf 14564139161)) (node (lf 127005338427527) (lf 118211661586583) (lf 86871082516496) (lf 127005338427527))) (node (node (lf 95118293049483) (lf 16443220149) (lf 1117020816129196200) (lf 95118293049483)) (node (lf 810733705035423890) (lf 12027664488512367419398) (lf 3260675) (lf 810733705035423890)) (node (lf 1286173) (lf 114363102445710) (lf 3440987) (lf 1286173)) (node (lf 3154485291) (lf 136903762043033) (lf 126454307012636) (lf 3154485291))) (node (node (lf 96216999387275) (lf 101167352135830) (lf 1974385) (lf 96216999387275)) (node (lf 47832446984199) (lf 7047094345) (lf 3522845) (lf 47832446984199)) (node (lf 10671579287) (lf 132505178579089) (lf 3506539) (lf 10671579287)) (node (lf 11879686285) (lf 761933) (lf 1687630) (lf 11879686285)))) (node (node (node (lf 11208351879) (lf 62125695688721) (lf 1612345848116297798) (lf 11208351879)) (node (lf 10035389090457605750796) (lf 1548459) (lf 16645005524) (lf 10035389090457605750796)) (node (lf 7896026202252887867526) (lf 13826089098) (lf 3408183) (lf 7896026202252887867526)) (node (lf 1368103) (lf 14564368533) (lf 3219847) (lf 1368103))) (node (node (lf 2885902347) (lf 12282388627) (lf 66527500754985) (lf 2885902347)) (node (lf 14161191059) (lf 1432179319744348190) (lf 1711438234930348092) (lf 14161191059)) (node (lf 2080612379) (lf 1695823) (lf 3440975) (lf 2080612379)) (node (lf 1035927981128999046) (lf 118761685827734) (lf 117657408552976) (lf 1035927981128999046))) (node (node (lf 918828892453707914) (lf 31339772698647) (lf 199018853187658) (lf 918828892453707914)) (node (lf 1237015) (lf 127008023060679) (lf 3416479) (lf 1237015)) (node (lf 10478164980977407000588) (lf 44535523123217) (lf 3318163) (lf 10478164980977407000588)) (node (lf 96218878664843) (lf 16711884953) (lf 113260301500446) (lf 96218878664843))) (node (node (lf 96217938927759) (lf 66524279136309) (lf 13577380161131920359472) (lf 96217938927759)) (node (lf 87421443301511) (lf 15638012103) (lf 3473695) (lf 87421443301511)) (node (lf 10671595673) (lf 8855378520966094717072) (lf 3441009) (lf 10671595673)) (node (lf 26941189349391) (lf 14832738461) (lf 2031736) (lf 26941189349391))))) (node (node (node (node (lf 1138823) (lf 11142112669538808283150) (lf 6376054863) (lf 126458199326806)) (node (lf 113811198697611) (lf 136901614297269) (lf 132506990543024) (lf 113811198697611)) (node (lf 118209782161559) (lf 14564270217) (lf 3326245) (lf 118209782161559)) (node (lf 1302673) (lf 118211795902611) (lf 3359091) (lf 1302673))) (node (node (lf 7305658333200028598407) (lf 132503030849681) (lf 15571148998) (lf 7305658333200028598407)) (node (lf 7674638247921714299016) (lf 1400987) (lf 13872528070710125068344) (lf 7674638247921714299016)) (node (lf 48929945346057) (lf 7315628109) (lf 3162431) (lf 48929945346057)) (node (lf 56628003266567) (lf 12617996333166656897094) (lf 3359103) (lf 56628003266567))) (node (node (lf 13624270987) (lf 12416622771) (lf 132506789404841) (lf 13624270987)) (node (lf 14161240211) (lf 14228750536) (lf 210015311609918) (lf 14161240211)) (node (lf 10404098780955983101962) (lf 114912858300615) (lf 3408215) (lf 10404098780955983101962)) (node (lf 15637749927) (lf 66526426882073) (lf 100065759117336) (lf 15637749927))) (node (node (lf 43432789811215) (lf 11437260579116744491030) (lf 925805) (lf 43432789811215)) (node (lf 47830836387863) (lf 963883583378350214) (lf 3383707) (lf 47830836387863)) (node (lf 34636696870927) (lf 14027448521) (lf 3457383) (lf 34636696870927)) (node (lf 3288703019) (lf 1558297154291384394) (lf 1425454) (lf 3288703019)))) (node (node (node (lf 1105927) (lf 96218744414351) (lf 1810641) (lf 136355548954736)) (node (lf 113811198828687) (lf 136901614280857) (lf 203417436438578) (lf 113811198828687)) (node (lf 100615985488007) (lf 630859) (lf 3359023) (lf 100615985488007)) (node (lf 1253521) (lf 14363025554) (lf 3252619) (lf 1253521))) (node (node (lf 900812294115631238) (lf 1466419) (lf 127558852591782) (lf 900812294115631238)) (node (lf 3422740499) (lf 4094009373) (lf 136905574121688) (lf 3422740499)) (node (lf 12416393367) (lf 15906480331) (lf 3195205) (lf 12416393367)) (node (lf 127005875314855) (lf 119311441748167) (lf 3473791) (lf 127005875314855))) (node (node (lf 7453250302387237781643) (lf 12416622741) (lf 136905372803241) (lf 7453250302387237781643)) (node (lf 99516071190675) (lf 47834057990151) (lf 3162371) (lf 99516071190675)) (node (lf 10671579283) (lf 114363102478534) (lf 3539287) (lf 10671579283)) (node (lf 15637881001) (lf 16711885015) (lf 100066027552796) (lf 15637881001))) (node (node (lf 43432789794823) (lf 100617327796375) (lf 132507057627309) (lf 43432789794823)) (node (lf 47830836371475) (lf 5973286983) (lf 3490073) (lf 47830836371475)) (node (lf 10551960982613777399822) (lf 14027448465) (lf 3391851) (lf 10551960982613777399822)) (node (lf 12684992683) (lf 1810525) (lf 126456051843126) (lf 12684992683)))) (node (node (node (lf 4765048839) (lf 96768768655502) (lf 1892455) (lf 4765048839)) (node (lf 1187857) (lf 1116994424628641944) (lf 8121131093) (lf 1187857)) (node (lf 6715326495144419672198) (lf 113813212455051) (lf 3522863) (lf 6715326495144419672198)) (node (lf 1482921) (lf 14832804051) (lf 3449251) (lf 1482921))) (node (node (lf 1812062219) (lf 12282405043) (lf 62129454243913) (lf 1812062219)) (node (lf 5570453523) (lf 4228309039) (lf 7852630109) (lf 5570453523)) (node (lf 119309428007049) (lf 14832738445) (lf 3342663) (lf 119309428007049)) (node (lf 127005875298439) (lf 118761685926086) (lf 100065222246416) (lf 127005875298439))) (node (node (lf 112711552835723) (lf 16443154581) (lf 1117024664621220008) (lf 112711552835723)) (node (lf 954848893111279762) (lf 12027736550504451858438) (lf 3293443) (lf 954848893111279762)) (node (lf 33537051025429) (lf 113813011087502) (lf 3473755) (lf 33537051025429)) (node (lf 3154468875) (lf 16711885013) (lf 131951865233436) (lf 3154468875))) (node (node (lf 113809185431691) (lf 101167352037526) (lf 13577380161132188991568) (lf 113809185431691)) (node (lf 87421443301523) (lf 7047159881) (lf 3359007) (lf 87421443301523)) (node (lf 10671579279) (lf 16174948553) (lf 3285391) (lf 10671579279)) (node (lf 15906250925) (lf 6241755165) (lf 1753174) (lf 15906250925)))) (node (node (node (lf 13355835527) (lf 97318524526737) (lf 1612345848116297766) (lf 13355835527)) (node (lf 10035389090457605750792) (lf 1548443) (lf 16443408564) (lf 10035389090457605750792)) (node (lf 7896026205551489900678) (lf 5436448843) (lf 3424567) (lf 7896026205551489900678)) (node (lf 30239724216359) (lf 16443482325) (lf 3375485) (lf 30239724216359))) (node (node (lf 5033385995) (lf 100067639189650) (lf 13282160193960348811304) (lf 5033385995)) (node (lf 10403111059) (lf 178126521466952) (lf 1711438234393477180) (lf 10403111059)) (node (lf 1946378259) (lf 12322848423588720623686) (lf 3457359) (lf 1946378259)) (node (lf 1035927981531652230) (lf 118211594469526) (lf 131951059927056) (lf 1035927981531652230))) (node (node (lf 918828892453732493) (lf 11437260579666835947558) (lf 199018853187626) (lf 918828892453732493)) (node (lf 17044108140563) (lf 127008023109831) (lf 3449251) (lf 17044108140563)) (node (lf 8117414155484147122316) (lf 62127843434513) (lf 3514795) (lf 8117414155484147122316)) (node (lf 11611234443) (lf 136903761928345) (lf 117658348077086) (lf 11611234443))) (node (node (lf 113810124972175) (lf 31339772715033) (lf 132507057856689) (lf 113810124972175)) (node (lf 100615985504407) (lf 13490512009) (lf 3490079) (lf 100615985504407)) (node (lf 10671595665) (lf 1728595) (lf 3457393) (lf 10671595665)) (node (lf 25841409253391) (lf 121510263619740) (lf 117661569302606) (lf 25841409253391))))) (node (node (node (node (lf 1204359) (lf 97318524510375) (lf 6376054815) (lf 131955757547606)) (node (lf 96217938911367) (lf 101717107875993) (lf 132506722107568) (lf 96217938911367)) (node (lf 100615985488019) (lf 15638012041) (lf 3162411) (lf 100615985488019)) (node (lf 10537345169) (lf 14363033811) (lf 3391859) (lf 10537345169))) (node (node (lf 13745036271623) (lf 132503030833297) (lf 15571148966) (lf 13745036271623)) (node (lf 1204243) (lf 103366039781530) (lf 13872528070709319761976) (lf 1204243)) (node (lf 10330428896601853558792) (lf 7315496973) (lf 3350935) (lf 10330428896601853558792)) (node (lf 100617059377319) (lf 12617996333166656897046) (lf 3383707) (lf 100617059377319))) (node (node (lf 11476885643) (lf 12685058227) (lf 136904835915977) (lf 11476885643)) (node (lf 14161436819) (lf 1630279) (lf 1056889) (lf 14161436819)) (node (lf 10671595675) (lf 114912858300559) (lf 3424599) (lf 10671595675)) (node (lf 12416589993) (lf 14564384981) (lf 1245208) (lf 12416589993))) (node (node (lf 43433863553039) (lf 101717107957927) (lf 893005) (lf 43433863553039)) (node (lf 47830433718279) (lf 1035941177416278150) (lf 3375377) (lf 47830433718279)) (node (lf 34636696838159) (lf 132505178595529) (lf 3506535) (lf 34636696838159)) (node (lf 4094009387) (lf 1558297154291384346) (lf 1490998) (lf 4094009387)))) (node (node (node (lf 2617368583) (lf 792729753094504590) (lf 1777873) (lf 2617368583)) (node (lf 6420178585566483398790) (lf 136901614182553) (lf 203416228479026) (lf 6420178585566483398790)) (node (lf 118208171532423) (lf 647243) (lf 3440943) (lf 118208171532423)) (node (lf 86871888822416) (lf 6241820755) (lf 3375481) (lf 86871888822416))) (node (node (lf 900812294652502150) (lf 3691421747) (lf 15503769766) (lf 900812294652502150)) (node (lf 5570224147) (lf 12685058205) (lf 136905574121656) (lf 5570224147)) (node (lf 14563877015) (lf 14832771277) (lf 3227973) (lf 14563877015)) (node (lf 100617059360903) (lf 119311441748119) (lf 3506559) (lf 100617059360903))) (node (node (lf 95117487743115) (lf 16443187381) (lf 136904835670185) (lf 95117487743115)) (node (lf 99516339626131) (lf 56630151012359) (lf 3195139) (lf 99516339626131)) (node (lf 10671579275) (lf 936862535504150670) (lf 3359067) (lf 10671579275)) (node (lf 15637749897) (lf 14564384921) (lf 1277980) (lf 15637749897))) (node (node (lf 43433863667727) (lf 828762948696850582) (lf 16108069036) (lf 43433863667727)) (node (lf 30238650327047) (lf 7047028807) (lf 3522841) (lf 30238650327047)) (node (lf 10551960982613777367054) (lf 132505178595473) (lf 3441003) (lf 10551960982613777367054)) (node (lf 15906218155) (lf 761941) (lf 131953610063926) (lf 15906218155)))) (node (node (node (lf 13355786375) (lf 96218677297294) (lf 57731273482311) (lf 13355786375)) (node (lf 44531361898509) (lf 1116994424494424216) (lf 958517) (lf 44531361898509)) (node (lf 7895918115861830975622) (lf 13826097355) (lf 3277107) (lf 7895918115861830975622)) (node (lf 1482925) (lf 16443416787) (lf 3506553) (lf 1482925))) (node (node (lf 2885804043) (lf 100617462112403) (lf 62129454243881) (lf 2885804043)) (node (lf 10134659219) (lf 4228309023) (lf 1711438234930479196) (lf 10134659219)) (node (lf 7969822186296669536392) (lf 15906480269) (lf 3359055) (lf 7969822186296669536392)) (node (lf 819750800968704134) (lf 972895731106496662) (lf 1179664) (lf 819750800968704134))) (node (node (lf 774704907479523466) (lf 9002857885867424759956) (lf 7315677259) (lf 774704907479523466)) (node (lf 954862087250813074) (lf 118211393167559) (lf 3326211) (lf 954862087250813074)) (node (lf 51129237069837) (lf 1712209) (lf 3490139) (lf 51129237069837)) (node (lf 1342097980676988938) (lf 136903762026649) (lf 100066161770526) (lf 1342097980676988938))) (node (node (lf 87420906365063) (lf 100617260679318) (lf 13577380161132188991536) (lf 87420906365063)) (node (lf 100615582834835) (lf 14027399367) (lf 3408159) (lf 100615582834835)) (node (lf 10671546511) (lf 132505178546321) (lf 3375473) (lf 10671546511)) (node (lf 15906349229) (lf 761885) (lf 1884262) (lf 15906349229)))) (node (node (node (lf 11208417415) (lf 132503030849709) (lf 1612345848116068390) (lf 11208417415)) (node (lf 9731956873) (lf 12013887643) (lf 2039929) (lf 9731956873)) (node (lf 7896026205551422750854) (lf 6241755211) (lf 3473719) (lf 7896026205551422750854)) (node (lf 56628003282983) (lf 16443416725) (lf 3391869) (lf 56628003282983))) (node (node (lf 11476770955) (lf 1482805) (lf 13282196226605859799080) (lf 11476770955)) (node (lf 12013723795) (lf 1679561) (lf 1056863) (lf 12013723795)) (node (lf 1946378251) (lf 12322848423588720623630) (lf 3490127) (lf 1946378251)) (node (lf 7046832169) (lf 1777753) (lf 136349106503696) (lf 7046832169))) (node (node (lf 1171471) (lf 11437260579666835947542) (lf 199018852991018) (lf 1171471)) (node (lf 47830433718291) (lf 118211393151111) (lf 3482023) (lf 47830433718291)) (node (lf 1302559) (lf 14027448525) (lf 3359079) (lf 1302559)) (node (lf 11745452171) (lf 9150562459341049888920) (lf 126454441230366) (lf 11745452171))) (node (node (lf 113811198713999) (lf 66524279136297) (lf 132506789224625) (lf 113811198713999)) (node (lf 118208171548823) (lf 14564335817) (lf 3522847) (lf 118208171548823)) (node (lf 1302685) (lf 696403) (lf 3482023) (lf 1302685)) (node (lf 11142112670088899674150) (lf 778327) (lf 126457662455886) (lf 11142112670088899674150))))) (node (node (node (node (lf 1204363) (lf 97318524510351) (lf 6375989279) (lf 131956831289446)) (node (lf 113810124955783) (lf 136901614297257) (lf 203417436569682) (lf 113810124955783)) (node (lf 118208171532435) (lf 1663051) (lf 3244331) (lf 118208171532435)) (node (lf 1286297) (lf 117661972979858) (lf 3424627) (lf 1286297))) (node (node (lf 22541666230281) (lf 797232803100295312) (lf 127558852591782) (lf 22541666230281)) (node (lf 3422724115) (lf 1548349) (lf 136905641238745) (lf 3422724115)) (node (lf 10330573028832560988180) (lf 14027432139) (lf 3547567) (lf 10330573028832560988180)) (node (lf 127005338443943) (lf 12617996333166656798742) (lf 3408255) (lf 127005338443943))) (node (node (lf 13624369291) (lf 16443154611) (lf 136904835915945) (lf 13624369291)) (node (lf 7748434236364146507923) (lf 47834058006599) (lf 1056881) (lf 7748434236364146507923)) (node (lf 10537361555) (lf 114912858267791) (lf 3473751) (lf 10537361555)) (node (lf 15637815465) (lf 136903762043093) (lf 117657945423896) (lf 15637815465))) (node (node (lf 43432789794827) (lf 101717107957911) (lf 892973) (lf 43432789794827)) (node (lf 47832447000599) (lf 1035945575462789254) (lf 3490065) (lf 47832447000599)) (node (lf 10551960965571011592206) (lf 114912858284177) (lf 3309929) (lf 10551960965571011592206)) (node (lf 7315234859) (lf 1558297154291318810) (lf 113261912113206) (lf 7315234859)))) (node (node (node (lf 4764852231) (lf 96768768688294) (lf 14765719760) (lf 4764852231)) (node (lf 7600770206283894702214) (lf 833265998702641304) (lf 2007157) (lf 7600770206283894702214)) (node (lf 118209782210711) (lf 5302214667) (lf 3457327) (lf 118209782210711)) (node (lf 160532187676712) (lf 7852433491) (lf 3408249) (lf 160532187676712))) (node (node (lf 900812294652559497) (lf 3691405331) (lf 1908841) (lf 900812294652559497)) (node (lf 3422773267) (lf 12684992669) (lf 136905573990584) (lf 3422773267)) (node (lf 14563877013) (lf 15906513101) (lf 3342661) (lf 14563877013)) (node (lf 127005875364007) (lf 119311441649815) (lf 3539327) (lf 127005875364007))) (node (node (lf 112709673787531) (lf 12685058197) (lf 1080992019110232232) (lf 112709673787531)) (node (lf 99516339658901) (lf 56630687883271) (lf 3227907) (lf 99516339658901)) (node (lf 711654513434574986) (lf 114363102478478) (lf 3391835) (lf 711654513434574986)) (node (lf 1400875) (lf 136903762043081) (lf 117658213859356) (lf 1400875))) (node (node (lf 87420906365067) (lf 101167352135846) (lf 15906472108) (lf 87420906365067)) (node (lf 47832447049751) (lf 4899528713) (lf 3244315) (lf 47832447049751)) (node (lf 86441664369572064459407374) (lf 16174948557) (lf 3457387) (lf 86441664369572064459407374)) (node (lf 12685025453) (lf 6241820701) (lf 136351656640566) (lf 12685025453)))) (node (node (node (lf 10134610055) (lf 1450033) (lf 57731273252903) (lf 10134610055)) (node (lf 10035389073414974177288) (lf 1548467) (lf 136905641074869) (lf 10035389073414974177288)) (node (lf 7896026205551489900690) (lf 13691871370) (lf 3359031) (lf 7896026205551489900690)) (node (lf 12081004712) (lf 16443449557) (lf 3187075) (lf 12081004712))) (node (node (lf 5033287691) (lf 12148170899) (lf 66527500755017) (lf 5033287691)) (node (lf 12013707411) (lf 4228243487) (lf 1711438234930479164) (lf 12013707411)) (node (lf 1269787) (lf 8707854109071898132620) (lf 3408207) (lf 1269787)) (node (lf 1035923583082487942) (lf 118761685926038) (lf 113259361976336) (lf 1035923583082487942))) (node (node (lf 918828891648401546) (lf 1499191) (lf 7315677227) (lf 918828891648401546)) (node (lf 954862087519273109) (lf 127007486189767) (lf 3350935) (lf 954862087519273109)) (node (lf 51131384569883) (lf 44535523155985) (lf 3539291) (lf 51131384569883)) (node (lf 11745468587) (lf 16711885001) (lf 1294366) (lf 11745468587))) (node (node (lf 113809185431687) (lf 1515577) (lf 13577380161132188794928) (lf 113809185431687)) (node (lf 118207768879251) (lf 14564270279) (lf 3440927) (lf 118207768879251)) (node (lf 87421510402190) (lf 16174948497) (lf 3408241) (lf 87421510402190)) (node (lf 1433647) (lf 14832803997) (lf 1966192) (lf 1433647)))) (node (node (node (lf 13355901063) (lf 97318524493969) (lf 1612345298024710182) (lf 13355901063)) (node (lf 11879456911) (lf 1466539) (lf 13872528070710125199448) (lf 11879456911)) (node (lf 1253401) (lf 6241787981) (lf 3506487) (lf 1253401)) (node (lf 56628540153895) (lf 9003002018649834406036) (lf 3416479) (lf 56628540153895))) (node (node (lf 10403045515) (lf 4094074931) (lf 136905372803303) (lf 10403045515)) (node (lf 14161207443) (lf 1745097) (lf 1056831) (lf 14161207443)) (node (lf 2080595987) (lf 12322848423588720590862) (lf 3539279) (lf 2080595987)) (node (lf 11879653543) (lf 48934106603545) (lf 85772107743256) (lf 11879653543))) (node (node (lf 43431850270727) (lf 11437233557518980268054) (lf 199018181902378) (lf 43431850270727)) (node (lf 17044108140551) (lf 127007486173319) (lf 3514795) (lf 17044108140551)) (node (lf 17044242358287) (lf 132505178595533) (lf 3408231) (lf 17044242358287)) (node (lf 95669055742090) (lf 6376104019) (lf 131951999451166) (lf 95669055742090))) (node (node (lf 96217938911371) (lf 66524279136281) (lf 132506990739664) (lf 96217938911371)) (node (lf 100615582834823) (lf 15638077641) (lf 3178789) (lf 100615582834823)) (node (lf 10671562897) (lf 712787) (lf 3506545) (lf 10671562897)) (node (lf 11142049619144025096206) (lf 778319) (lf 131955220676686) (lf 11142049619144025096206))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18362da82190bc5 0xd3a307c2fd0585 0x1062308c35305ea 0x16942ae4613858a) (w 0x13ce2d284f28c2b 0x142a30bc5930b21 0x10c424f450b8b4a 0x138c2d184c28c33)) (q (w 0x18762d2858c8c37 0x163230fc5a50b45 0x186420c86218c2a 0x13742b146198862) (w 0x1632312c41f0c47 0x187428b461f8c3e 0x189e0e184528c3b 0x183a314c01706a1))) (q (q (w 0x18ae1a8860f864e 0xb7416183130011 0x16942ba462d85aa 0xb0a2d1c5a30c5f) (w 0x16521b0c36106ce 0x138427e436789be 0x139e2ad84e68b2b 0x130a285c50b0ae9)) (q (w 0x13842d745ad8b5a 0xd4a27ec4fd0986 0xad42eb4631858a 0x18ac1a946338bca) (w 0x18d61b583508c57 0x120231bc10f02ed 0x157231cc485065e 0x10fc240463b8c5e)))) (q (q (q (w 0x18fe1c8860e8c7b 0x10fc320c1af0849 0x17dc2f185e50bea 0x15f429d46438bf2) (w 0x14f62ad853c8a77 0x1532322c4db0a35 0x191e2cd854d8b4a 0x130a324c2db0695)) (q (w 0xd7416145a98b52 0x145a326c5f10c97 0x1874130464f8b4a 0xd9e1b384a28c3b) (w 0x13dc2a2c5930a89 0x1502329c3a70ca3 0x19562c685418b4a 0x130c287857d0b55))) (q (q (w 0x144a32bc2010a1f 0xd9c2a444e189c2 0x144e2a2853886cf 0x167232cc1af04e9) (w 0x137c27d465b8b3e 0x13ee1e884ae89bf 0xaea32ec08b0421 0x135c281465f8a52)) (q (w 0x20400444d7831e 0x53403f81768a07 0x140e28185f08cc3 0x22c331c2b30bc5) (w 0x22332c5f10bca 0x19a60a686678296 0x14d2335c08b02ed 0x167c2a7466d8b4a))))) (q (q (q (q (w 0xf94338c5430cdf 0x19d626285f88ce7 0x180a33bc53b09f1 0x4d2301c605087e) (w 0x10c046460581ee 0x5b233cc3510696 0x6bc21546538ca6 0x19f60d782148cf7)) (q (w 0xd441a782e70092 0xadc2f1467f8106 0x77410846818bae 0xeda342c0830d07) (w 0xbfc22846878706 0x5b2344c4830902 0x8e4138468b89fa 0x15ee26e857a8d1b))) (q (q (w 0xd42347c4910945 0x64c148469185be 0x142c23a42918526 0x142e2c985868527) (w 0x89a2c1c5a50b05 0x160c2ba4587838a 0x16142cf85188b4b 0x1a562c684a48d27)) (q (w 0x164425c84db0b41 0x43408380088d2f 0x1a6e32d858e8d33 0x13fc265c5970995) (w 0x74c34ec18f0002 0x124c251469f83a2 0x1a8624885e08927 0x1632351c59f0b09)))) (q (q (q (w 0x85c24145838b06 0x16142cf855e8d4b 0x1a9e246841f0b0b 0x15da354c2f505cd) (w 0x7c1a845778cb6 0x1ab6248848a8d57 0x1aa61a986a9069d 0x107a357c3650585)) (q (w 0x137428e46b18342 0x14d631785348d67 0x8422b7c57d0add 0x8420f5c1eb03de) (w 0x1acc2b1457d837e 0x15ae2cf856a8c5f 0x103a359c42f0831 0x118c25d46b586d2))) (q (q (w 0x1ade23f85f68977 0x17e235cc3fd0be5 0xe6406b46bb84fe 0x77a1ccc0c70496) (w 0x65412482a50416 0xeec0e082950186 0xf341e5810904e2 0xd24021840f0012)) (q (w 0xf1416146bd868a 0x1afe1dd83b705aa 0x5dc360c4010bad 0x1b1608786c08d87) (w 0x1b0c20086690bad 0x1af635c86c50d7a 0xeea363c3ff0be1 0x30406286c30692)))))) (q (q (q (q (q (w 0x140c02386c28d93 0x10042eb86c90012 0x1b1c19c86c50d7a 0xb541dc46bd8d72) (w 0xd0c1dc46c98792 0xb0c1c88393081e 0x1af2365c6c90d7e 0x1b1c36286cb0652)) (q (w 0xd442f846bd8d72 0xeec1c8860f07fe 0x6400e80210772 0xd4c307c6b90d7a) (w 0x1af636380210032 0xeda362c46308ed 0x164c2b046cd8812 0x118414982008b27))) (q (q (w 0x17dc19b860d0862 0x6fc0e1863900aa 0x10242f181b70322 0x204045807b02fa) (w 0x130425e817700ba 0xd7435e860f0332 0xeec16d85f50d7e 0xf2c2fc83ff0be2)) (q (w 0xa4e35c810f076e 0x18e60db81c104e1 0x17c4281808b0182 0xd74149834f021e) (w 0x183c1dd86bf05b6 0x43c1ff85f10d7a 0x1af433440c18d72 0x70432481b68527)))) (q (q (q (w 0xe0c062864d04e2 0xa4c0bb85030116 0x1ae408786c90182 0xffc2f886bd0c1e) (w 0x17c41b1864c8183 0x183e01f834e8527 0x1282060c0c10d81 0x123c13f84310c3a)) (q (w 0x344258839f0bf2 0x6e40c981c10386 0x41c16d85c50bea 0xecc0c0817d01b2) (w 0x66426084bd0d7e 0x1ae41e280c10bca 0x1936022857c8c3b 0xda42fb840b0c39))) (q (q (w 0xce414984010bae 0x841da461d86ba 0xa4c1e2861d003a 0xeea30ec3390d72) (w 0xd3a35ec01d0042 0x6ec36086cf8116 0x1ae430e86490182 0x64010834c8da3)) (q (w 0x1876363861d0da2 0x192436780870375 0x17c414985d7069e 0x30435c83ff0802) (w 0x17c404385028da3 0x6e432681768a07 0xb6c1d880090376 0x175c28183530042))))) (q (q (q (q (w 0xe0c1ff84010be2 0x187406086b90da2 0x175c34c86c28c3b 0x84402482a30802) (w 0x6e40df861d0d72 0x30435c82db0376 0x15f40dc464d8042 0x12ac2fc46d18376)) (q (w 0x1b1a369c48f0922 0xd24363464d8c9a 0x108a326c61d0c9a 0x175c04581b50386) (w 0x3041ff84010be2 0x22c36346d58c9a 0x1b540dd84010bae 0xf141da46d58182))) (q (q (w 0x17c41a882930706 0x193435c869907fe 0xed636080090daa 0xffc2f8836306a1) (w 0x8a236bc6d50c9a 0x84414786d9832a 0x70c22981b5095e 0xecc07e83950846)) (q (w 0x10042eb86d102ee 0xa4c1b4836b078a 0x30435c833906a2 0x11c02486d50c9a) (w 0x17c430e83b50dae 0x18fc1dc40c187fe 0x193430e86b90d7a 0x11d21dac0c1003a)))) (q (q (q (w 0x18760fe841b08ae 0x6432683b506a1 0x1142060c6c70182 0xed623f8483038e) (w 0xb0a31fc3bb0be5 0x1792326c3c50792 0x1b4613b827f04e6 0xc6236ac2dd0775)) (q (w 0x18b41a84319808e 0xc9c2f985d70296 0xc5c1fe84010582 0x120a18cc0470632) (w 0xf5c16146d786d2 0xc6618c86c28db7 0x124424385830945 0x10b42fa85838822))) (q (q (w 0x17e41dd86d106f6 0x6041de83cb0b8a 0x30425e8329081e 0xff42f983450692) (w 0x1b2c18c84010bae 0xa5218cc3fd0be6 0xc6436343458322 0xd2623086b68633)) (q (w 0x140c1c182930695 0xc641fe85f306a6 0x10042eb83ff0be2 0x1ade1fe85f30776) (w 0xd22361c3930585 0x128425a842f0862 0xd2625e858d0b36 0x12ac258824d0935))))))) (q (q (q (q (q (q (w 0x114424085f68d8f 0x1540c881f108c6 0x167425a8461066e 0x12f4251858f09b2) (w 0x19241fa84910bf2 0xff42f983ff0be2 0x175c04085f90b9a 0xc641ff85f10802)) (q (w 0x3042e285f90da2 0xef432683cb069e 0x103c0be81810306 0x17c420085d70d92) (w 0xc641fe85f307fe 0x86424185f680ab 0x104420f44d9842e 0x80428684db0ac2))) (q (q (w 0xe4c161833109b2 0xb142608409076e 0x19242fa86cf0bc6 0x16d402e86c90632) (w 0x10042eb805500f6 0xffc2f883fd0be6 0x31436644d98d6e 0x13640d085e504ea)) (q (w 0x1b3c2f180c10a06 0x19242fa84010bae 0xff42f983ff0be2 0x17c41a780550632) (w 0x128a02ac31907fe 0x136624883198786 0xb742b0c66902ed 0x1542f886b7068e)))) (q (q (q (w 0x15636083ff0d72 0x17e235bc4110be9 0x169423b46c1895e 0x12f43698463090e) (w 0x138c24883488d97 0x130413f82610a2e 0xd260d0805501b2 0x18be20e862f04c1)) (q (w 0x12ac257842f04ee 0x178c0d083490bf2 0x12431682150736 0x36406084c1069e) (w 0x3f42e2810f0bca 0x1a64083850307d6 0xb1420085d700aa 0xffc2f882db0bea))) (q (q (w 0x123c2554349881e 0x166c23a84b5085e 0x12c2316c4bd0aea 0x98420e8277085e) (w 0x18b427185170aba 0x158c30e455d8982 0x136c26e85750a1a 0x145c28d851d09c6)) (q (w 0x12f413f843104c2 0xd4226ec1a10982 0xffc28185f10692 0x15420085d7020e) (w 0x1934189834c8693 0x1a642f88349075e 0x175c08383ff0a06 0x113a1a4c0550802))))) (q (q (q (q (w 0x138e25584af0396 0x10b42fa84dd0bf2 0x12410a85e30c1a 0xd8c02a80d90182) (w 0xd4c1b485f706d6 0x140c34c83b3072a 0x171408785e5020e 0x15420085d701fa)) (q (w 0x17c41a48293078a 0x18ec20e450d87fe 0x1b2a28bc4bd08f2 0x1044231855d07be) (w 0x15406c8517085e 0x7140e384b087bf 0x84c10a81d90452 0x18340d083de8a2f))) (q (q (w 0x17dc06085170bc6 0x137610c84dc87bf 0xe7c2c8848f0941 0x102c0be80d109b6) (w 0x8a423c81930af2 0x84c10a81d9042e 0x9fc21884dd0bc6 0x30425e83df0bf2)) (q (w 0x175c281805501b2 0xa4c1aa85c50802 0xda42fb836b0b6a 0xb6c2fa83ff0be2) (w 0xf1428682c50762 0x3f42f283490526 0x175c0878699020e 0x1541ff84010be2)))) (q (q (q (w 0x3062b7845c80ab 0x192a02ac0550d71 0x22c1a940d186c6 0xd261b4834a8527) (w 0x9d21cfc1c1036d 0x132c29443df8c72 0xb0a25ec2bb0002 0xbdc17144cb86e6)) (q (w 0x12ac0e584ae89b7 0xcb419980a289bb 0x101407181688667 0x145e2cf84f48a1b) (w 0x1244261861f0945 0x147633785a68a37 0x12f2294c4c307c6 0xeda184c309061e))) (q (q (w 0xcc4237430f8796 0x158e23184588abb 0x5600a82fb0059 0x10fc24242fb8392) (w 0x145e28b854e8af3 0x132a2a7c3d30db5 0x4e41f344cb86de 0x7cc2ae4591861a)) (q (w 0xeea30ec48508fe 0x15f410a461f85b6 0x183e023860e8afb 0x1554243855b0b11) (w 0xe94328816c8c5b 0x6ac22184248c97 0x1ae62d384c28ca3 0x130c2ce859f0b4d)))))) (q (q (q (q (q (w 0xaea2cfc4b50b3b 0x156c2a4452f8a5e 0x169e0c081188a93 0x1482365c1810d01) (w 0x9742d785218a4e 0x62c046425d8986 0xecc00f83b68d9b 0xd3c00d834a8da3)) (q (w 0xeca36ec3690db7 0xb9a36fc6d105ca 0x138a370c34b0db6 0xf2c20746e38796) (w 0x1b9e07781688dcb 0x1ba6198832f081d 0x10622d1c5a30985 0x2fc13846eb8862))) (q (q (w 0x10940e084b08ddb 0x6ac21246ef888e 0xaea379c4470de3 0x15dc25a452d8a5a) (w 0x8417146f588e6 0x10b237bc423084a 0x189c21646f985be 0x10bc23946278846)) (q (w 0x1bf621f84aa8df7 0x1b7a37fc1c3089d 0x156c2aa47018796 0x1c0e02b815a8aab) (w 0x127a382c3c50dbd 0x14741f247078b1e 0xb2419d451d8986 0x1c2e16d83b28e13)))) (q (q (q (w 0x5aa386c43f08fd 0x132430c470f80c6 0x1b9e15a86e68c33 0x2269c4d30001) (w 0x133400044d589aa 0x133e2678000899b 0x63a000c4d10001 0x14040c744d189fe)) (q (w 0xae629182b8831f 0x130a15dc52b0575 0x16ac26144ff8b5e 0x13ae2ad84ea8987) (w 0x13b2274c52709d1 0x149c27844ed8a4e 0x14062cb850489e3 0x133215cc5970571))) (q (q (w 0x166415d44cd8b32 0x133e2c584ce8577 0x2282c58b0a59 0x156426940018ae6) (w 0x135629284d489a7 0x19fa291c4050dcd 0x57c1a045258006 0x151429d83e90752)) (q (w 0x1ae42d484c30cde 0x14ae18687088a4f 0x1212296c66f0a6d 0x11bc0f9819108a2) (w 0x9d22adc3b50ab3 0xc3429445738032 0x162e19884828a53 0x165e00280bf07bd))))) (q (q (q (q (w 0xe922ccc5a308ed 0xd022d1c4a30caa 0x4e429145ab8a26 0x19fe02183168b5f) (w 0x11ba373c3510696 0x1c2623f848503e6 0x1642323c64707cd 0x13f40b4459187ea)) (q (w 0x143609c850c89fb 0xeea2ccc4630b31 0x142c29c471185c2 0x14b41f14713890e) (w 0x157e32d855e8e2b 0x1c5e1f286710749 0x1c661bf83c301c6 0x15922d1c0e70b45))) (q (q (w 0xb2420c83e30aaa 0x1184241471b861a 0x1c7e23184b48e3b 0xf8c24384550969) (w 0x14ec1a047218cb6 0xc17383508e47 0x1c9e18b87258086 0x1ca623985350675)) (q (w 0x1cae12182490549 0x1cb608581050011 0x22397c0d90771 0x9fc2d147318032) (w 0x168e34b84a284ff 0xf9234bc43f0ded 0x165a399c13907ea 0xf8a39ac389018a)))) (q (q (q (w 0x6c1dd462d8c5a 0xb141bd83b28e6f 0x2fc1c4473987c6 0x108a39dc3b90766) (w 0xbd423f473d8882 0xc7419d473f85f2 0x444388431d863e 0x1c46248871e863f)) (q (w 0x1c7e21682f90849 0x1cea3a0c2c90745 0x1cea3a1c2bf05ea 0x1c2216cc2bf05b2) (w 0x6d2220c2bd0882 0x1d1621284230042 0xb0a3a3c3bd095d 0xf1c16147498892))) (q (q (w 0x1114211474b879e 0x108c17b86f6888b 0xf6c1ea82c28e9b 0x1d3e1cd86c687b7) (w 0x1b1a3a8c43f0dfa 0x12ba3a9c2bf0892 0xbfc36347558936 0x14040ea4757857e)) (q (w 0x142c24344d189a2 0x8e413a45018b52 0x1d6e128849a8eb3 0x1d7622382870961) (w 0x1d7e19383290dc9 0x1d8622781930935 0x1d023b1c355081d 0xfbc25e474186fe)))))))) (q (q (q (q (q (q (q (w 0x1d9e16d84228ecb 0x1da61a582f70dc1 0x12ba3b5c4110831 0x18a41dc476d892e) (w 0x10fc0db462985ba 0xb5439d476f8896 0x124425c42d5857e 0x1dc61bd83ba8973)) (q (w 0x106a15dc2bb0a61 0x5b20cfc439033e 0x640da443981de 0x11fe195847e8ee7) (w 0x1dd61af843f0c92 0x1212357c35f0d5d 0x19fc1a84777838a 0x156233fc2db0c92))) (q (q (w 0x11fc38445598656 0x15662ac83b488ff 0x8c2361c3290d85 0xbc420c42318a2a) (w 0x14560d986f885e3 0x1c2a3bcc3910711 0x1dee16d83b9017e 0x1df606180bb0c3d)) (q (w 0x1dfe21183010c4d 0x11122c4c5490b11 0x6fc0da444585ae 0x1e0e1bf83a48f03) (w 0x11e23c2c37f0745 0xdfc32547878862 0xdfc13f464b81c6 0x19c41d447898922)))) (q (q (q (w 0x1e361bf878b87c6 0x14ae18687150a55 0x153a3c7c43f0845 0xe5c24d479186ba) (w 0x1e5612884ac8f27 0x168e25f84910b45 0x223cbc29704dd 0xee23ccc01d017e)) (q (w 0xe44315479b85ba 0x1e7636a82dd0772 0x1e7e09f814109a5 0xfde1fc83f70585) (w 0x8243c043f9881e 0x88c10847818032 0x1e8e10e82108f43 0x1e962be81b90429))) (q (q (w 0x19ce3c2837f0ce5 0x1092329c0e30ca5 0x22c1a847a7834e 0x1eae19383168f53) (w 0x16ae16485ab0e81 0x19c61f486710745 0x107625286210839 0x83a310c1c30371)) (q (w 0x10040b547ad834e 0xba3d7c13902d7 0x12aa099c1330392 0x1d84271474f8e9e) (w 0x161424347618d8e 0x1ec6123823a8b0b 0x9dc243869304c1 0x1a4e25584b1091e))))) (q (q (q (q (w 0x1e661d987990771 0x8423d9c21d0d11 0x1de41dc47b588fa 0x1ee605e80088f6f) (w 0xa4c3d5c7ab06a1 0x1ef617b82e48f77 0x12823dfc3bb076e 0x6bc13947c18c2e)) (q (w 0xb6c02487a48f87 0x6d23e2c351069e 0x1f1e211842d0386 0xb7436a83910771) (w 0x1f2e16d842c8f93 0xeea3e6c2db0f8d 0x67434e47cf8f6e 0xc1c1a6419d8346))) (q (q (w 0xaee15d82d08fa3 0x18aa0fec4e103f9 0xd3a3e9c3910756 0xbe41dc47d58626) (w 0x6c3de47d78602 0x10b23dec3bb076e 0x4623ecc0190036 0x5da3edc003000e)) (q (w 0x42c3dc47dd8e5a 0x12da3efc27304de 0xbe41a8469b8d36 0x10923f0c3650e12) (w 0xd9417347e3887e 0x1f96194831686cb 0xb9a3f3c2f905cd 0xa8c10a42f785ee)))) (q (q (q (w 0x1fae20884888fd3 0x16c6032806d0b61 0x16c42ec80610b6d 0x16de1ad84788b63) (w 0x1a2a331c6630bc9 0x1b42eb47ed80da 0x134c28447ef8be2 0x14b419e450983aa)) (q (w 0x83c01f87308fe3 0x8ec15247318422 0x1fd61c983888fe7 0xc3436285350679) (w 0x191c25d47f786b6 0x191e26084bf061a 0x1a6e25f869b0941 0x1cc23fcc1d7032d))) (q (q (w 0x3fc13a47fb843a 0x10c43e040ff835a 0x6bc25a85f50b42 0xfc2e6821507ea) (w 0xa8407f80090292 0x3fe2318491097e 0x168626084bf0fed 0x2243e0c0830011)) (q (w 0x16d42d085f10fef 0x85410b821b00ba 0x3fc1528265041e 0x1fe414485f904ee) (w 0xa0414281970d02 0x99415240ff8c66 0x17dc10e87fb041e 0x65c34087f901fe)))))) (q (q (q (q (q (w 0x3fe3198281050a 0x107c1bf82c50c7d 0x13042a686150e66 0x17dc23087b28c2b) (w 0x18542cd8711096a 0x12441fa85f50822 0x9d42e68199035e 0x8e415280c3028e)) (q (w 0x17e425f80ff01ea 0x65c34087f90512 0x175c3198281050a 0x118c218869a81ff) (w 0x12442fa86890bee 0x7d42fc820f035e 0x65c07f82a703de 0xa0414482850ff2))) (q (q (w 0x3fe13b86810c66 0x11ba142c0850011 0x12062408485065e 0x5da07fc18101fd) (w 0xa1230ac0f30296 0x22c0db428580fe 0x534004463f8032 0x1a6e0d986688d13)) (q (w 0x1a6c33181b10cd1 0x1ece38f82e28d37 0x1fee2fa82c90be5 0x1ff60e281c1041d) (w 0x154a3ffc2c50859 0x2140bb48018c4a 0x7140e0820c9007 0x201e0d68214900b)))) (q (q (q (w 0xa5218fc31f0f79 0x6bc04848098796 0x187c31f480b8f7a 0xb943eb86c68c7f) (w 0x203614a88090772 0x1212407c7d708a1 0xc3419d48118996 0x2014395828e9027)) (q (w 0x5c400481dd0e57 0xa1407f810d021e 0x1af401087b6902b 0x241518215102f) (w 0xa1440a8177029a 0xe0c124880c902b 0x6bc105880b054a 0x1411c82750382))) (q (q (w 0xe641db480d800e 0x5dc03c85b48733 0x206640a814b020e 0xe6240dc10d1005) (w 0x2408380ff053e 0xa4240ec1dd1036 0x1374147481f81fe 0x3fc24d881f0796)) (q (w 0xd6c231872889bb 0x130425f85f7061a 0x1f5c16282e50dfa 0xf2c25583b9085e) (w 0x154a394c24d0cca 0x1c8e1f182c50e46 0x3fc26e87290521 0x9d404581071032))))) (q (q (q (q (w 0x31408381770416 0x206c004881d0706 0x6b413a44dd83ba 0x137615184dc8e53) (w 0x1372099c3030265 0x18dc39544dd82fa 0x1d62395c14d00fe 0xa4240dc0051016)) (q (w 0x24c1db881b0796 0x22c26e872b1032 0x2054083814b02ee 0x5f4158472b81fe) (w 0x1ff4406828e9037 0x1cac06282a50492 0x52c08381770116 0x206404984dd102a))) (q (q (w 0x12a43b344dd81fe 0xe0c161472b8ef6 0x20360c180908ef7 0x6dc0bb88158e56) (w 0xa5400280070296 0x108425548198382 0xe541c883b9103b 0x20241db481f8712)) (q (w 0x5dc00c81b7103e 0x6de0e082950536 0x53414dc8170011 0x3fc40c81b7054a) (w 0x13743318265021e 0x5340a5829a836f 0x43c0db8249054a 0x6de26e866304ca)))) (q (q (q (w 0xa6e03780750011 0x1ef440481cb0849 0x72c14a47bd876e 0xb941bc84250dfa) (w 0xe441c983b9081e 0xe2415f82c1072a 0x1ef600180810f7a 0x21c00d87b7063d)) (q (w 0x9d412187bd0012 0x43c0db87590536 0xa6e26e866301fe 0x9d414d82a10c6d) (w 0x6dc26e8663021e 0x10400d8008836f 0x2435e82748537 0xa6c31b814d053a))) (q (q (w 0x202a14dc10f0776 0x5dc0e0863f02f6 0x52c11c87590732 0x43c14d8005000e) (w 0x65440a829482f7 0x165c0bb81c103be 0x1c0a582390eb2 0x6dc0bd810f000a)) (q (w 0x5ee07f84dd0cc6 0x6414dc29f04e9 0x43c0bb80410012 0x5ec26e8663036e) (w 0x5da0bdc1b70546 0xd020dbc10d0036 0x1e2218fc4c10e2a 0xe661e184c1097e))))))) (q (q (q (q (q (q (w 0x1fca26ec4c10e2d 0x17aa2cbc2a5017a 0xbb423c463f8822 0x139c336857f067e) (w 0x12fc014809b09ca 0x84a272c35b0982 0x84a273c7d90362 0x65a2bfc017003a)) (q (w 0x1c5611086bd843a 0x12b425783010dfd 0xafc37f84b08e2f 0x1bfe38b849b072e) (w 0x144e1d185130675 0x110615f84cb0881 0xc342d6853d0679 0x132c207478987fe))) (q (q (w 0x202e18683e68f7b 0x10621bac3750585 0x1417245858b0a 0x114a40ac3890e76) (w 0x12a40e588198602 0x20862238424903f 0x208e1718005070d 0x1b9a13fc3c304fd)) (q (w 0x209637082e70652 0x189620886250985 0x209e2f783c30b85 0x114a414c0210f31) (w 0x9ac10a482b85fe 0xbfc3da844e905b 0xafc160837885ff 0xeda417c40f0f6b)))) (q (q (q (w 0x42400448318186 0x157e2af841a9067 0x1f1241ac041041d 0x20d410947c58106) (w 0x1e0c2c4848c906b 0x70c109458986fe 0x19a431b4837838e 0x1f9c17f83509073)) (q (w 0x1f8615e87e085ff 0x184615e83170c21 0x1a3241dc44b0901 0x1fc341468d820a) (w 0x104440083e88d07 0x1d6a260c4c1061a 0x30c3fa48018736 0x199633286328feb))) (q (q (w 0x12e2362c4c70d89 0x131c25d44b9898a 0x1e0e1fe87828977 0x1ca241ec2850cc5) (w 0x100439947298222 0x1c3e203870e8e67 0x1d0a2c8c3ff0b21 0xffc3a0474385fa)) (q (w 0x20fe1e782d88e83 0x1c6221cc4050871 0xc3e2471987fa 0x20ee0c8883a8f8b) (w 0x1bd228dc4c50a35 0xff433846f5898e 0x1e2e1fe878a8ce3 0x194a325c4010c95))))) (q (q (q (q (w 0x100c2894405880a 0x194e201871a8a27 0x46a293c4070a4d 0x18ca08bc117000a) (w 0xff43c2411b907a 0x1e161e782d48e37 0x1c4221cc2b50871 0xffc29444c98992)) (q (w 0x19ce1fe86728a53 0x14aa2d5c4030b55 0x22c3dd44038806 0x1c461fe878c8a57) (w 0x1cda17fc57d05fd 0x88c4084737802e 0x1c6c24883668f1b 0x1eee208841a86cf))) (q (q (w 0x20f601084210c41 0xa4e36783650525 0x10b2122c24504e1 0xb941dc4365868e) (w 0x210e00b82729083 0x116a422c17d0b99 0x1844173484788c6 0x16d2425c52b1093)) (q (w 0x213e1ad884d8306 0x114e212871f08a5 0xb041c98379081d 0x10fc2564379857e) (w 0x1f7c0d680088e3f 0x214e3dc826e90a3 0x9c242ac23504dd 0x9b242bc4ad048e)))) (q (q (q (w 0x10b2136c1ad0216 0x1bcc11447b38f66 0x216e082817690b3 0x117a42ec30d07d1) (w 0x5ec138485f861a 0x218e05d814e90c3 0x9c2432c07d0145 0x157c25b48678206)) (q (w 0x157e25f84630822 0x1c6609c83f50e31 0x126a434c233032d 0xd6c37a486b872a) (w 0x12242d284748deb 0x169625f84110862 0x9520f2c1e509a1 0x209c2f440d381a6))) (q (q (w 0x209e1cd876089a3 0x1282436c40d0ed1 0x37c26a486f8862 0x12ec2bb86c490e3) (w 0x21ce2bd86c48aef 0x21d615682330549 0xa9243bc4630bbd 0x7c1394879828e)) (q (w 0x6a4434827090f7 0xa0c137487d803a 0x2243fc19710d2 0x8e41374881807e) (w 0x1ff434048838012 0x22161ad86c48ffb 0x1e0a323c3f50c8d 0x1ca441948878786)))))) (q (q (q (q (q (w 0x20ce00c88428e53 0x21d2421c2330935 0x2ec13848898292 0x2202445c239054a) (w 0x10c42af4881802e 0x424138455f8922 0x223e0d7826e911b 0x22460208049069d)) (q (w 0x9c413981ab10d1 0x13142ce84b89127 0x22563c984b08b3b 0xe543684897895a) (w 0xd02368c7930936 0x1d1244cc5ad0a7a 0x3842e34745887e 0x68431745c781de))) (q (q (w 0x20a600188288c5f 0x171c2e180e30bd1 0x7f60fe84fe8b87 0x222e3c0ef04c1) (w 0x44a080c0f70202 0x1c001828b0506 0x226e036816c8bd3 0x175a44ec3970931)) (q (w 0x18342fb489f856e 0xd160ca83449143 0x228e263835b0b31 0x1be2452c0610bb5) (w 0x15bc22d46f98362 0xb4e29982d2914f 0x2082299c3d9095d 0x7b42404821834e)))) (q (q (q (w 0x6431048a98c7a 0x22ae068840e8c43 0x106c20f82ed0879 0x22be2318474915b) (w 0x103a458c5c30bb5 0xda424248b3877a 0x12142358748916b 0xdc41ba47498906)) (q (w 0x15fc3dc43718e92 0x6bc3e1826f106a 0x1c5c12386fe86eb 0x22de208848c8aff) (w 0x117a378c1cb0de1 0x22e620886b90ad6 0x1ab2456c5691159 0xabc0cb46ad86fe))) (q (q (w 0x1c7430548bb855a 0xd36162834c8e3b 0x18f245ec0830af9 0x1a2a45fc1f503de) (w 0x23062eb85e30fde 0x952461c0890429 0x111c21548c5825e 0x231e1cd8842888f)) (q (w 0x842464c0630d15 0x1712465c1d70436 0x39c2e046bb8d76 0x195a466c3a10b86) (w 0x1942da46578342 0x4e42e948cf8be2 0x23462ca87ae8ba7 0x12f2469c43f0961))))) (q (q (q (q (w 0x137c3d748d5827e 0xc002814e91af 0x236e42184ae91b3 0x50e26784ef0285) (w 0x1a9a267c6b30961 0x1b4a277c2c90822 0x6643ff46a7885e 0x50418883e88d67)) (q (w 0x237e0d087ba91bb 0x155a1f0c3e10919 0x1efa468c59111a2 0x238613983bb0042) (w 0x19fc324832b0905 0x13602680a28c93 0xb6c3bf82d90c4d 0x189e162877085b3))) (q (q (w 0x1a5233fc2db0771 0x110c24046958c36 0x7c1d784da8ee3 0x6ac0e3842489b7) (w 0x240d987de8eff 0x238e04081768367 0x2282430c10f10c1 0x95c46648a183ee)) (q (w 0x204e1ff8812919b 0x215a200c40111b9 0x92412248578506 0xde61c88378848b) (w 0x18ba32bc2b30cad 0x101c3f6462f8566 0x1fb61ff8898880f 0x171a440c0bb1101)))) (q (q (q (w 0xffc40545c7856a 0xbf617e875687ff 0x16221b3c4c506cd 0x131c2cc43fd87fa) (w 0xdc611283708b13 0x7fa15bc2b7080d 0x205c41c4407839e 0x1eda2ccc10f02e6)) (q (w 0x65a39bc7370036 0x7a40ef475783da 0x19bc35187208f6f 0x127c20a84868e43) (w 0x19cc2a886170a16 0xff220ac37f07ca 0x8e4004480b8822 0x600082309133))) (q (q (w 0x4e20d80130575 0x21440d6807f1071 0x21840bd823904e6 0x18ec20f4231821e) (w 0xd4c1aa82c50d8a 0xb1439742bb869e 0x14e02983368c77 0x20d219bc2391119)) (q (w 0xabc152472f834a 0xd361aa834c90c3 0x237611c810907bd 0x1d6231cc6390eb1) (w 0x21742f848e58212 0x239e03f863690bb 0x56a474c1050cd5 0xe4442048eb873a))))))))) (q (q (q (q (q (q (q (q (w 0x16a420c389057e 0x1c43d0405b86be 0x18e611c863891db 0x17d245bc37f116d) (w 0x21043df48ef8c4a 0x175c28186368f7f 0x1cbe110872e9083 0xd2c15e832b0769)) (q (w 0x69410746e78dce 0x31437648f18442 0x23ce3fd85f08ddb 0x1aa247ac6af0695) (w 0x176247bc047007e 0x104442f48f987fe 0xd4247ec5f111f7 0xeda47fc2c506da))) (q (q (w 0x1eac1a94901877a 0x9d4481c0210f57 0x241e1508274920b 0x84c10a81c50ff1) (w 0x141c486d49213 0x1439b46d58f92 0x1b243bd86be8e6f 0xb561e482d48d7f)) (q (w 0x1d8230cc4110c31 0x1b261db84e3072a 0x1323bdc15b0319 0x1360398197044a) (w 0x1f9c17382bd0e11 0x1e643e547c98dce 0x2334458490b85b6 0x209e41384e29163)))) (q (q (q (w 0x20ea466c43f0e99 0x20ee21f8425037e 0xa3c25847458e8a 0x1bf4377843f092e) (w 0x24360ee87a48ddf 0xeca487c31706a5 0x21c0bb491185ea 0x1aee35d85e49227)) (q (w 0x245600d80170771 0x19b42a687391025 0x1ee239cc055061a 0x143c1014917821a) (w 0x162a287c0550342 0xa24433458b865a 0x246626385f690cf 0x158a48dc0e10b95))) (q (q (w 0x246c2df491d861a 0x1c161c987048b7f 0x16d418680650681 0x1dc248dc0550be2) (w 0x51c00447718322 0xdec391491f8292 0x1c8e02a83b70772 0x24862a9856f1239)) (q (w 0x10b2223c1a7088d 0x22170c2e10362 0x6842f6492383ba 0xc2c25e46078c0e) (w 0x147602a851c8617 0x15418687f107c5 0x1b7c38288148fe3 0x1ca639482748e0b))))) (q (q (q (q (w 0x5b20b4c05502d1 0x1541d1416d80aa 0x59e02a81668747 0xf9a0b7c05502dd) (w 0x1541f243e780aa 0xf8e02a83e287cb 0xea21d3c055074d 0x1541d243a980aa)) (q (w 0xfa602a83e8874b 0xcfa19ec0550679 0x15419d433f80aa 0xd0602a83408677) (w 0x146a345c0550d15 0x15412e451b80aa 0x186e02a861a84bb 0x16a227fc05509fd))) (q (q (w 0x15435c45a980aa 0x16b602a85ac8d73 0x18b2261c0550985 0x15413f462d80aa) (w 0x13f602a84fc84ff 0x189218ec0550639 0x154280462580aa 0x167e02a859e8a03)) (q (w 0x228a2cec0550b39 0x1542c448a380aa 0x22e602a88b88b13 0x195a0fec05503f9) (w 0x154460465780aa 0x232602a88c89183 0x1a5220ac0550829 0x154390469580aa)))) (q (q (q (w 0x23be02a88ee8e43 0x226a42ec05510b9 0x10fc44a405580aa 0x5c40348958e3e) (w 0x226e46b85ac900f 0x1c9a46bc5550b59 0xda424186e10656 0x249610885e28e4f)) (q (w 0xe9a032c05d00ca 0x22c42ea43a78a92 0xd442d845c38b86 0xc3f248b180ba) (w 0xeca3f2c8250dc2 0x6e2493c3490d86 0x19bc1f249298032 0x1884108492b89ea))) (q (q (w 0x162c1fd4621841e 0x22942dc43fb8f7a 0x16e6031816c8b17 0x9e13d80270249) (w 0xcfa092c0170e6d 0x934435427b8c76 0xa3a31dc6fd11a6 0x1b3c39a48a5849a)) (q (w 0x43c1db86c30726 0x21660f488588e6b 0xdd40f488070f65 0x19f2496c1af0f86) (w 0x21660d7883510b2 0x9d41a286f110d1 0xd42497c1af0f86 0x8d4446493180e6)))))) (q (q (q (q (q (w 0x1a1e0848686846b 0xcfa3cdc1110f35 0x11ac029488d80da 0x11ae1a3874880a7) (w 0xcfa3a4c3af0961 0x1f5c22746778cee 0x21e611c88788faf 0xe361c680b10979)) (q (w 0x7ce38681f30af1 0x1ae2386c07f0f45 0x14842e349338cb6 0xc0e181802c926b) (w 0x171e27b86450b8d 0x71418386dd0451 0xa74162826d0ce2 0x230c109852b03ae))) (q (q (w 0x19ac09b8669035a 0x8c42f981830cc2 0x6042e241c58116 0x1b760c185d684db) (w 0x59442e852d0681 0x21720b0c33902c2 0x14ec337834102c6 0x5841d485470a86)) (q (w 0xc3436e81618672 0x4ec3b241638592 0xd6402f817d0b9a 0x217401981630b6a) (w 0x19bc4098341063a 0x1e2c2a385430a76 0x5842eb83390752 0xae2019c2c9061a)))) (q (q (q (w 0x154c32f853b1236 0x217433880e70782 0x5dc0c081370b8a 0x25a02fc5d701b2) (w 0x6041aa85c50246 0xe8c0aa83bd081e 0x13a4337854510ba 0xd0429f85370a72)) (q (w 0xfcc1f7805f00ba 0x175c04983eb0672 0x5842eb884502c2 0x213401982c9061a) (w 0xb2418681610bae 0x17c1df85c48247 0x58c2da83570302 0x154402e85450746))) (q (q (w 0x48c1f1831f0806 0xc340b085d70066 0xcea019c2c90672 0xc240ac831f012a) (w 0x15141d480dd0242 0x154c2a884f10a76 0xf041df83e50aae 0x2563b1833a80bf)) (q (w 0x1d0206ec57307bd 0xf942a8854500be 0x17c42fa88f306fe 0x17c33941218be6) (w 0xc14214405f86fe 0x198a017c75d005e 0xf0c2fc802f0fd2 0xa52091c11f077a))))) (q (q (q (q (w 0x4cc0e48233005e 0x39c2f281b304ea 0xb14011812309ba 0x47c090869b00be) (w 0x5c409b85f10016 0x14001814f02e6 0x24c2f9837f02a2 0x14001814f04da)) (q (w 0xc0a7884d02a2 0x1e0a011c151000a 0x1294017c58d0a82 0x9dc25f85f70862) (w 0x175c07f85c501c6 0x94053830a80bf 0x117c20084930052 0x19bc2c68129024e))) (q (q (w 0x150c2a084ed0ade 0x1e0c1fe854b0a8e 0x16d407184bf06fe 0x85410981cf0446) (w 0xa0c2fc841100be 0x1a042fa82770c66 0x24242eb80ff0b8a 0xa0c48440298d02)) (q (w 0x1a0401483c30bf2 0xa607f85c50c66 0x1e64047846b0fad 0xa940f581ef0d8e) (w 0x6bc1db80c30706 0xa0c3fc81970472 0x6940d68009066e 0x17c202fc6330d02)))) (q (q (q (w 0xb141bd81390982 0x1e641db85cd00fa 0x175c15282af03d6 0x8e40d785f50332) (w 0xcdc14187f9032e 0x1a040d281ad0012 0x24418805f0c66 0x17e3198681035a)) (q (w 0x10442fb84310b09 0xa9410284810922 0x203c162837b0186 0xa541248799076e) (w 0xef402f85f9068a 0x8e40d785f5034a 0x6b4004833701fe 0x17da049c6330d02))) (q (q (w 0x120424882c50c32 0xa941028799101e 0x17e41a282950492 0x3fc0d785f500be) (w 0x2411c8093066e 0x1a0431981a5035a 0x31c1bd8582814f 0x12fc141824b0bf2)) (q (w 0x47e13b86330472 0x17d40d280a71012 0x2419b80ff035e 0x24c3198681035a) (w 0xd141e5805e814f 0x6b4004833701fe 0x63202fc6810c66 0x17dc1db83c50f1a))))))) (q (q (q (q (q (q (w 0xeec162841d0862 0x17d40cc84bf101e 0x9dc0a38093035e 0x17e405380c301fe) (w 0x69402f81970506 0x1a040d68009066e 0x230c3e0405f8c66 0x29e2ca81668127)) (q (w 0x486162867b0ff5 0xdd2091c35b0b69 0x4863fd8121038e 0x175c090830d02c1) (w 0x18cc34085f306fe 0x243cb888a8243 0x1a040d288c3117a 0x22444141278c66))) (q (q (w 0x4a634081dd0c66 0x1eac320887b05cd 0x77409488370c22 0x69409085f1024e) (w 0x12f2090c6330d02 0xc9401280b1071e 0x26c246848908ee 0x1a8c2ba81670132)) (q (w 0x14dc336859509d2 0xcf2012c4bf0a7e 0x13940128099861a 0x16d42fa835b0822) (w 0x85c10f877f00ba 0x6942eb820f042a 0x17dc45e85f10062 0x18cc34081dd11e2)))) (q (q (q (w 0x44408180090b8a 0x9bc139822b01b2 0x1a040d28121066e 0x18c2da40258c66) (w 0x17dc2ca88ed02ce 0x175c2c886470aae 0x26e153868103ba 0xb340f383810a11)) (q (w 0x107c42f8459091a 0x1544311856f0a16 0x17d40cc85910aa6 0x52433e82150b9a) (w 0x18cc44f85d7007e 0xc3434081dd0062 0x173409c809a8163 0xa940f581971112))) (q (q (w 0x18cc2eb821504d6 0x26e06c868103ba 0x4e42c880a70aad 0x40e2d085f6814f) (w 0x49e10b8121843a 0xabc152826b041e 0x29c2e68889032e 0x26c02e80710b6a)) (q (w 0x9431985d70162 0x26e06c868103ba 0x22240a48861032d 0x16d403180a68163) (w 0x15bc48e85f711da 0x2c42e685910aa6 0x18cc2eb809b0456 0x36434081dd004a))))) (q (q (q (q (w 0x21a409085b48137 0x9bc10b805d00e2 0x17d40d783750cfa 0x94319809b0822) (w 0x164204dc68103ba 0x23842f941219242 0x17cc277837b06fe 0x8ac13987bf0332)) (q (w 0x26c3e185f504e2 0x1c00183390c66 0xdfc019409b8d02 0xcdc094c5f30067) (w 0x6b40d780090bea 0x4ce04d86330d02 0x53e19b81110011 0x7c019842d0be9))) (q (q (w 0x4cc0a785f310a6 0x9ca04dc09b0c66 0x26e319809b0266 0x230c0eb886904dd) (w 0x26c2f88025035a 0x2152099c6810c66 0x1a043fc8633040a 0x82c3d54159804a)) (q (w 0x120413787e702c3 0xdd40eb809b0be2 0x20b1c6330d02 0x10041d4848d059e) (w 0x1514285855506fe 0x118c22d856d0ae2 0x17d420881630bee 0x1fe411e815906ea)))) (q (q (q (w 0x175c15a8633039e 0x9400480a50be6 0x94437f41598d02 0x17dc2af85f90e2e) (w 0x58e2fa8199054e 0xfd42fc874709b9 0x9442e687190272 0x59631985d710ea)) (q (w 0x65c0f781f50dad 0x9bc0d7816302ca 0x17140ac888b06fe 0x243dc80bb01ea) (w 0x26c2f880250266 0x53c2f9868101b2 0x11c15241338c66 0x6642fb81630576))) (q (q (w 0x183a0a7c5f50822 0x19f4135814f06d2 0x1a1410b82150c66 0x4cc34081dd0106) (w 0x12a0acc09b0be2 0x17e202dc34f00b6 0x106c25c842f095a 0x154c2a686230b36)) (q (w 0x94402d830707ce 0x65c0ac82a5054e 0xfd40a788ed043a 0x2c42e684110272) (w 0x19f40cc826b0bea 0x1a140418217042a 0x1a042eb813303ba 0x26c2f880250c66)))))) (q (q (q (q (q (w 0x17e424885a48267 0x1e8c2fb857f08c6 0x94138822b10d2 0x18cc09987c30bea) (w 0x20c10a8685042e 0x26c34081dd0be2 0x9c40d68898804b 0x1a04099802504e6)) (q (w 0xa8c08f40258c66 0x1fe414185f90786 0x69401280ff0b8a 0x18cc34081af0bea) (w 0x21e438c85cc8137 0x175c24e82950492 0x9407f85c50c66 0x106c3538486823f))) (q (q (w 0x15441de86230a16 0xfd439984dd0aa6 0x4ce208837f0272 0x17320a7c2af10f1) (w 0xa0c0cb814f0266 0x38c04d811f0bf2 0x17c00485f50be6 0x6640d681af034a)) (q (w 0x18cc34085d704ea 0x17e01280ff0b8a 0x17c204dc6550631 0xa4044811f8066) (w 0x9413286810bea 0xa631982390012 0x2401487d91211 0x17c11982650472)))) (q (q (q (w 0xa63408633004a 0x17c11c87370011 0x242401485f30c66 0x9413282330d02) (w 0x4a2014c63300be 0x24bc02fc5f50f7e 0x17c400380030c66 0x3fc01486810106)) (q (w 0x6bc02f4129804a 0xa1c0cb8127106a 0x17c42da81290506 0x18cc02e808300e2) (w 0xa40038003004a 0xaec2f8405f8d02 0xa9402384110242 0x175c3d181eb0bee))) (q (q (w 0x85c0cc867d0bea 0x99405885cd0422 0x17c4028633042a 0x1a0401481dd004a) (w 0x183c1b485f68243 0x10442f987bf0576 0xa942fc80470e32 0x4840cb82490506)) (q (w 0xc07f85c50bae 0x66433e85f5000e 0x2c42e68211042e 0x2014319821504ca) (w 0xa40ee802500be 0x7bc0cb40298d02 0x173405385f080bf 0x1a042eb80b10106))))) (q (q (q (q (w 0xa4133805d01b2 0x17a053c0250c66 0x2405d82a50492 0x1ff410a820f014e) (w 0x99c1348681100e 0x17e01286330052 0x12441e1802f0631 0x1fe414185f9005f)) (q (w 0x3fc2e28277097e 0x9a439485f301b2 0x774319802504ce 0x26a053c0290d02) (w 0x12fc1bf83a50922 0xf0c01480d904ee 0x17e401280ff0b8a 0x1ca42f980a7050e))) (q (q (w 0x94014826704d2 0x1a0402f81dd0c66 0x17d4425811e804b 0xa633183a1004a) (w 0x10bc21f88af0bed 0x12fc1098425042e 0xc1c3c8834e80bf 0x12042fb846308ba)) (q (w 0x17c21082050956 0xea42a3857b0ade 0x73c1bf87ab058a 0x29e1fa88448137) (w 0x942b8855507c6 0x118c31e85f68163 0x814058845d08c2 0x26c2f887b3061a)))) (q (q (q (w 0x92412682a5039e 0xa4410828f032a 0xdfc14886630742 0x52c003800501b2) (w 0x4140ba80f3017a 0x60c114409b804a 0x17e4128871f0163 0x8440148399032e)) (q (w 0x1414c81eb0afa 0x198c2e285e5000e 0x118c37a4121804a 0x10bc2fb85f10b6a) (w 0x12c4469852b0306 0xe941d483bd058a 0x123c05387210a86 0x17e4410819704aa))) (q (q (w 0x75c1bf80290732 0x5d404d8121054a 0x3cc2f286630b8a 0x52c08280bd016a) (w 0x9425f8005000e 0x15ec02f402981b2 0xf8c2fa85f90aa6 0xc341bf80330732)) (q (w 0x7408d85e5014e 0x14ac2f880f90b8a 0x940148009003e 0x6043ed405f8cc6) (w 0x941d0805f0137 0x151c306887280bf 0xda41d485f710b2 0xd4c1a782c506aa)))))))) (q (q (q (q (q (q (q (w 0xa4085800901b2 0x17e41bf818302ea 0x17c07d85c50786 0x228408140f3804a) (w 0x9a42f188d3119e 0x3cc2f887b3035e 0x16d41de810b0742 0x17141e185f90306)) (q (w 0x3ce012805f01f6 0x3cc2fa86a9023d 0x5d402f810b0742 0x19bc1f140f3804a) (w 0x29c1bf830d0a86 0x3e601280d90f06 0x1b4a081c0f30be2 0x29c39084630df6))) (q (q (w 0xd5420683690bee 0x150c2bd8103069e 0x3cc3c1837f0a8e 0x940ba80d9097e) (w 0x8640de81e481e7 0x1b1422e84730552 0xda42fb84630976 0x15bc2cd835106aa)) (q (w 0x154c2a682c50af6 0x173405383e30e22 0x12fc0c1817d0b6a 0x42c004803101b2) (w 0x940ba802900be 0xc61bf80f3060e 0x1d6c1de83c30d81 0x9a413582a501f2)))) (q (q (q (w 0xcc16085f50f66 0xe8401885f1062a 0x12407d85c50cd2 0x17c085800901e6) (w 0xcf2014c029004a 0x233c1ad86c50a6a 0x17dc2f885b51142 0x39417784bc8063)) (q (w 0xf0c44380970a26 0x55409d83f307de 0x6042e685c5027a 0x15141f183e902fa) (w 0x14dc29c84e90cde 0xdfc012833d0a7e 0x4ec07284bc80bf 0xfa43c183ef027a))) (q (q (w 0x14e4337854507c6 0x1c1a04bc37f0a6e 0x29c248842f0e42 0x25c1a082c50846) (w 0x17342e285ab0bea 0x103c0be8181077a 0x17c1aa835706b2 0xc341bf8025097e)) (q (w 0x1714073888680bf 0x3960d7842c812f 0x92079c2c511e6 0x47c2fa40f98306) (w 0x1582081c33901f7 0x1fa40bb411f8362 0x40c08fc11f0243 0x17c02e88cf0bc6))))) (q (q (q (q (w 0x9419c80f90b6a 0xe642f2405f8052 0x6042e283c3038a 0x40e012837f0052) (w 0x163c13882770631 0x140c2e287210472 0x12fc0bb86cb014e 0x198c012837f0052)) (q (w 0x49e24885f10206 0x17d42e283c30829 0x19a428a8181014e 0x12fc2488127026e) (w 0x17c40818663004a 0xce4011405f80be 0x1e3c2fb40238742 0xc7c3f882c506b6))) (q (q (w 0x22c2f8830d014e 0xa4012811f00ba 0x19a448187e88207 0x40c07d866b0116) (w 0xa40c186610b6a 0x17c2fc802506fe 0xa8448285f0823f 0x5dc334814d0066)) (q (w 0x17d4094c0250052 0x140a099c11f0cc6 0x4cc06e82390066 0x198c01280290bea) (w 0xb8c3c74133823e 0xce418680310882 0x178c3ec81830742 0xda40f9413b804a)))) (q (q (q (w 0xe1406b80c6827b 0x138420382a481af 0x1b142bb8581054e 0x35c1e9840f06aa) (w 0x65c09e85f71142 0x9c40cc8283014e 0x140c11c87590de6 0x60c0be813b0be2)) (q (w 0x1743ec86690d96 0x4cc2f180290742 0x47c331805f0bf2 0x1a6c483405f804a) (w 0x198c099805f02ee 0x17e0148025023e 0x47e019813b0be9 0x17c4079830d063d))) (q (q (w 0x17c1f583a10cd6 0xa40bb805d06fe 0x1a940ff40f3804a 0x12d40cc845708c2) (w 0x13842cd80310c5a 0x153407c84910f66 0xd542fc87d90aae 0x1fc408f85f507c6)) (q (w 0x12fc19c8033061a 0xdfc02f83eb0742 0x22ba019c5e300ba 0x10bc3c785f71142) (w 0x1d3a07cc4bf0846 0x17e407c84090842 0x15442bd861709b2 0x178c02f84bf0aa6)))))) (q (q (q (q (q (w 0x1d3c210834a81f3 0x47e02f84090816 0xc1c08f81270bf1 0x3fc2e280f907c6) (w 0x8e43ac827104ee 0x140c043807b0c72 0x5dc07980330be2 0xdfc02f83eb004a)) (q (w 0x158401240338052 0x151404b407b8052 0xc341f185510302 0xdfc2f2805f07d6) (w 0xcc331866b0be2 0x9204bc029004a 0x40c2da40f39006 0x17e4079807b00f2))) (q (q (w 0x19ac1bf80fb012e 0xa401280330cc6 0x17c1f580228053 0xa40a285cd0cd2) (w 0x4a42f24023804a 0xd4416283a901ce 0x60434885c50bea 0x8c2f885030816)) (q (w 0xdfc1f285510a8a 0xa409b814b0cd2 0x8e012805f07d6 0x17cc334810d0f9d) (w 0xa6012814b0046 0x4340a5859904e5 0x8408681208067 0xcc33181730052)))) (q (q (q (w 0x8c2f9817b0cd2 0x10340294029804a 0xc439184090c9a 0x10c02e85e3061a) (w 0x43c3df80a71126 0xce411888330122 0x5740bd83371082 0x17cc01486370306)) (q (w 0x92018c0250046 0xce01185f30d32 0x185c2fc86bb0d1d 0x1c8c2a883bd0796) (w 0x199418680a707c6 0x60425f817700ba 0x9401185f30052 0x103a029c37b0062))) (q (q (w 0x6e41c9842308fa 0x8542be83890452 0x774152821103d6 0x5d401983ad0762) (w 0x60c029810d020e 0x9401185f30052 0x1872029c0310cc6 0xc3439c809506aa)) (q (w 0xecc2f882c50842 0x166c1de866d0e16 0x17e435d84b90b46 0x6e405382510e3e) (w 0x8542be82b10452 0xa94153821103d6 0x4340ba803303ba 0x60c0c0817d02f6))))) (q (q (q (q (w 0x9401185f30052 0xce02980310cc6 0x1aec29c86170d1d 0xf2c18683410bf2) (w 0x17433282c5077a 0x17e0bb83bb076e 0x60425f80530066 0x9401185f30052)) (q (w 0x12fc02f40338062 0x8c2f980290302 0x135a029c031004a 0xf9c2978153004e) (w 0xaac22a846505e6 0x12d41be84a10946 0x1c842c684890972 0x13ac2aa86a30cb6))) (q (q (w 0x97c28f85190c9e 0x1c7c2fc86bb0922 0x65411e80a70452 0x1ec411d81990372) (w 0x12fc10882150afa 0x16d40be85cd02f6 0x17940c085c50306 0x41c08680d90456)) (q (w 0xcc48b81dd02ea 0x198c01280230be6 0x9e02980238062 0x31408d802302ed) (w 0xa40188033004e 0xdfc28e4023804a 0x9e162888c804b 0xfa2014c37f07d1)))) (q (q (q (w 0x104432940318a2e 0x10940df82268067 0x1b3c21f813d0af2 0xc1c18685f110da) (w 0x1f7a029c1830796 0xc4c04384a90ede 0x1ea41a4835108fe 0x2334479405f86de)) (q (w 0xb1407385e500be 0x153c1de83a30f06 0x17cc1bf83d90b8a 0x17e33a89190796) (w 0x150c337805307c5 0x153c1b780a700be 0x24641e585f306fe 0x1dac2fa40538cea))) (q (q (w 0x11fc162842f087e 0x1742f8834f06a2 0x6242da864b0b72 0x1654311850d0b9a) (w 0x38c3c1854b0a8e 0xef425f80530bae 0xf642e283cb0be6 0x246433a854f06de)) (q (w 0x14c3a786b480a7 0x1f9202fc6751232 0x17c224875106d2 0x14c48c86b50cea) (w 0x10bc1bf803280bf 0x17c2f885f30c3a 0x103c3a885f507d6 0xce33a891900a6))))))) (q (q (q (q (q (q (w 0x17d203dc2010bc5 0x246416282c90f1e 0x17c2f885f30cea 0xdfc3898812812b) (w 0x17cc02984ab091e 0x104404a83550be2 0xcc1b986970bea 0x25e33a891900be)) (q (w 0x10642b2853d1025 0xd542f88097085e 0x1a5c2fa8411012a 0x246402f803306e6) (w 0x20a449140338cea 0x233c2f1821300ca 0x17c41bb85b500ba 0x12ac23e838306d2))) (q (q (w 0x19d401984cb072a 0x142202fc91900a6 0x2bc12082cd033a 0x106420d803903ce) (w 0x217c22c8487091a 0x15ac351859307d2 0x104429b85390cde 0x17c19e4065861a)) (q (w 0x17c41aa830d00ca 0x12ac217837b0bea 0xda43a98701072a 0x19d401989190996) (w 0x19dc2dc405f80a6 0x1bba032c4bf00c6 0xb1403285d7021e 0xedc1d980d90256)))) (q (q (q (w 0xcc02f863b11a6 0x132c1aa867500a6 0xda42f883770b6a 0x1f142f1405f9232) (w 0x41c2f2862f0012 0x1d3c21785f50e6a 0x1c1449382c50c52 0x36448c87530ea2)) (q (w 0x12bc13b8393076e 0xcc02f840f0736 0x22032c0530cea 0x103c3a887050c52) (w 0x19d402989190ea6 0x13404ac05f0066 0x1d3c22586870506 0x1d44382892705f6))) (q (q (w 0xedc0958065031a 0x103c1cd84af0726 0xcc3a9805f07f2 0x13648c867500a6) (w 0x178c02c822310c9 0xa3c31781950bd2 0x1940c6804d0bca 0x364095827705f6)) (q (w 0xe4c1cd83b7095e 0x10bc2fa83f90582 0x249c162874f0896 0xcc3a987510e0a) (w 0x17c20789190cea 0x22c0c6404d80a6 0x27c0ca828b0b0e 0x60410e808c80b3))))) (q (q (q (q (w 0x27c02c828f032e 0x22c302818c80b3 0x126c1298195044e 0x632032c09f095e) (w 0x19402c82890e6a 0xd3c04f802b012a 0x1341fd82c30ebe 0x1d44382862907f2)) (q (w 0x17c207874f0896 0x19d402980330ea6 0x4ac3aa40599232 0x63411383b7032a) (w 0x1c04080830712 0x1d7c1a7809f00b2 0x112c02682c307f6 0xfe43a8874f0e0a))) (q (q (w 0xcc3a9805f081e 0xce48c867500a6 0x65a026c3130095 0x178a029c28d0516) (w 0xca42074059841e 0xc42d7405f862e 0x15541ff40318272 0x171407385e480cb)) (q (w 0x25640a8384811b 0xea204bc37f07c9 0xc487409f86fe 0x3ce28585a881cf) (w 0xbd421140f98912 0x15ec26140fb8dee 0xf0c07183a481ff 0x46e2a483a88207)))) (q (q (q (w 0x5aa08fc933096d 0x49e03685ad09be 0xfb41f4840111a9 0xb2c163866f07e2) (w 0xc3429386b90a52 0xdb4241412986fe 0x30606084c28267 0x12c209dc2490f29)) (q (w 0x130a0a7c4ab114a 0x131c08f41538ade 0x24a4107411f88c6 0x31411d41558422) (w 0x5760c585c282b3 0x230a0b1c0330c35 0xd1c21341658362 0xd3a0b3c213090a))) (q (q (w 0x16b20b8c47f0f02 0x1e041a841738a7a 0x30618680c082f7 0xfa20d9c37f10b9) (w 0x179c0e2c37f061a 0x7160e285d88393 0x16b20f2c6eb0be9 0x7fe16481f5874e)) (q (w 0x86637283cb0e09 0x19f2118c4110a01 0xf0c202423d8fb2 0x9b6011868a84bf) (w 0xa2e019802309f9 0x9b2146c0230b39 0xef4267426d8066 0x10442d481ff0b26)))))) (q (q (w 0x8c35c41ff8592 0x117a155c0330553 0x8843d6415382a6 0x27604e8134856b) (w 0x45215cc06d0681 0x20d215dc3cb0a66 0x99c1198897038e 0xc0446d42c784d6)) (q (w 0x8cc44b844f057e 0x23c435e820e8597 0x20bc42142cf8466 0x24b41e584af118e) (w 0xb3c11981970596 0xb1c13581dd04ce 0x163c0710106 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1992482575180009390086),(9,59485062437019035034756677438475403335),(10,109412682498185),(17,63),(18,576511335677280282),(19,12323321301549594304543),(20,190221350682650),(23,4722911466257071153174),(24,3210102804680527831069),(25,129),(38,62569475095823889286135947),(41,136901614207129),(42,10551893428620440625174),(44,96768433111086),(45,40047192331988312521137636160897663115),(47,118761216106634),(50,235851418820634),(61,11142617080943813640206),(70,100065759387671),(73,7637740269920173834383),(74,8486475167988299972808),(75,190221686333466),(76,183623811194894),(77,963870386486960267),(78,65288783350142316842197135),(79,188022327394326),(83,1302621),(88,1080961228892078239),(96,576520131233431594),(104,14228791503),(105,4949432886693967323635782427803794),(107,4340960596166344098156036932944019),(110,8486326530506415587471),(114,127006882062511),(115,932357286340444295),(121,24898437182),(124,576524530555011122),(125,1044962121505972430),(127,24764219454),(128,118207768879242),(129,12618117929806504124441),(139,963870386419859607),(141,1932092074401251350),(143,63779258220604),(144,788221204926480526),(145,79172421165135),(146,14429577351),(147,4722722301328222314522),(148,576508586361339935),(153,1085497266461343889),(157,136904768463029),(158,1121528813870244013),(161,1106930760056754487302),(167,9187523502580377649304),(169,576514633339748394),(170,8486322025807343861928),(172,116010692018355),(174,963870386419802135),(176,7637843855460718141578),(177,3383358),(178,1040445325121503367),(179,72846340961476934196650150),(180,1288063580369010710),(181,1288063580369010702),(182,1288063580368977934),(183,10551816850382935736334),(184,72846340857894143169798311),(185,22482518078),(189,7674777888649905578151),(199,222104838832168),(206,31131758528153741401669642),(207,13208413748962376736809),(217,190229336743962),(219,968383331963191431),(226,12766074727397505351706),(228,12766074740591645081626),(242,13208904651218371756102),(245,103915594293390),(249,1121528813870252205),(250,4722762847470307754006),(254,4722645732437975711782),(255,616549754874652051307122638870),(268,9187514494833112236232),(280,576524530890719294),(282,968375087236817043),(286,1040432130981970055),(290,103916131229846),(302,4722645736836559159318),(303,36573216092097418853818382),(310,2080555022),(317,100953275899579284265820174),(319,38690090862199362336251929),(322,96217938935951),(325,2080587798),(326,8120926268),(328,136351858475160),(329,596756620066319953411897024646),(333,100616790917270),(340,3408000),(341,416),(346,1085494515534741673),(347,576504186167091222),(348,12322780866295170981919),(349,616567892045831546472355741830),(355,75262384585582194522710155),(357,75264487744095128357593256),(359,8892154900677848809638),(361,15053002578592818323462),(362,14430101705),(364,1117024664487125199),(368,127008022847623),(376,13208332681419164295238),(379,1035947225669755014),(382,16711819465),(383,576949579437753854169768378502),(385,977373488317800582),(391,136903627784342),(409,8154384215269987958920),(411,118209849516179),(415,1504246261309030414),(416,1504245711217672206),(418,136351858401432),(422,932356183070220359),(432,116562259992721),(434,1040446426780582031),(435,544983939262496824),(440,1121528812594897041),(444,1080981022718935184),(454,28110587807869520008265734),(463,1035929630799093894),(468,1540278906820018198),(474,9150670557827942711496),(493,136903761952921),(495,8486326530506415587462),(496,1666385743230418971),(497,190221686292554),(500,190221015138330),(507,14832697501),(508,118761216082077),(511,190221686267930),(512,190221014786059),(540,1288077325875011598),(544,16175128777),(546,136904701501641),(547,1121523314097250473),(553,1117024664486740134),(575,132506722107595),(576,132506721845420),(605,208914793332796),(606,3099395317538511470598),(609,28455206974),(612,208915330375772),(613,16174973137),(614,216055242899462),(616,9150548930945954291766),(617,222652312666118),(618,224851335921670),(619,224853617901608),(621,119310837670039),(623,3514655),(624,3547439),(625,9187577558973267247304),(627,127005405601927),(633,3383583),(637,1121530462063755417),(638,576494839244472342),(639,28992077886),(640,576524530555174974),(641,87420973473870),(642,218258695880776),(644,1697298636805591089158),(645,3449203),(647,38689426536200734379425806),(650,127007486042247),(653,66526359568440),(656,3547447),(657,1288077325875011610),(658,64685206127272410331078795),(660,576511335341875262),(661,932353986262196362),(666,3023183),(669,3481935),(670,3514703),(674,3449175),(676,3514711),(679,16711885004),(682,3514715),(684,9150670554527931392200),(685,9150670554527931400392),(686,15906611372),(689,199019188731978),(693,3416427),(695,3481963),(700,1121528813870252208),(701,3481969),(702,96218677321870),(703,9187559539074112315559),(707,833263249520951440),(708,62127776186416),(709,7895918111459421577231),(713,3449191),(714,3547423),(715,6936795525814429106327),(718,66526628003900),(719,576524531226345534),(723,7896026206101178564742),(724,28186771518),(726,28723642430),(727,1288077325875011613),(728,927828394320977935),(731,111225898279992691517685777),(732,10551893428619366809617),(735,6715317487937110900759),(737,963870386419859479),(739,10588822942266880737311),(745,1080949679992332315),(769,9187528005075795230806),(771,8855473083357954695207),(774,95667176218673),(775,114363102093451),(776,113812943519882),(777,1612398074985767010),(778,87421443268750),(779,3449209),(781,27717009470),(782,132506722214096),(783,1040449725517127830),(784,8597218666330316988586),(785,3481959),(786,576517381850382374),(787,118207566995527),(789,977397681265098894),(792,113813010628679),(794,113812742217870),(795,968374535870169230),(796,8486326528305781694598),(798,1121528814205984944),(799,126456051818550),(800,127558852468911),(801,540493534781161518),(802,3449143),(804,8892371093253386789040),(808,132506654793897),(811,4722830383871055749134),(812,1040432131183337622),(813,3416445),(814,932341891634380959),(816,96217938968715),(819,87421577412742),(820,10671579270),(821,932341340804694166),(822,3383631),(823,3416411),(828,62871780463815627174445190),(830,1040432130981970062),(831,1040450275608486038),(833,96768768598155),(834,113811266068619),(835,972895731307700371),(836,87421577478278),(837,576494839244439566),(838,101167351980179),(841,5050894460773104542368099266248726),(842,4722911475605067776056),(843,9187564043225508987080),(846,1918659564040838266886),(847,1918673076490464280582),(848,136350046003230),(849,3416435),(853,936862532081139847),(854,203417772023858),(855,132505379938511),(856,13208332681418425950255),(857,15502729255),(858,132505916866767),(859,1884259),(860,27918336062),(861,136351656902713),(863,968387733029568659),(865,121510196502728),(866,202317723467824),(867,136904768684244),(868,75264487744112722691293334),(870,6420178590514285723782),(872,134704604283015),(874,118211392749703),(876,1080963428250878096),(877,114363102478471),(879,8486475169637500305608),(880,8486466158589753508040),(881,9187577558973267239112),(882,136903963369680),(883,9150670554527931424966),(884,15906570445),(886,116010826260627),(887,75264524642104469603401880),(888,127006009647273),(889,136904701305001),(891,1044962121505947848),(892,127007485976711),(894,1121530463808970968),(896,9187514494833246453960),(897,4462635249165255837419295248351370),(900,132506722107596),(901,1040450275608510671),(902,8892118868581959327883),(903,10551893428619366842385),(906,132503232192687),(909,188022394642502),(910,9150521906047507890285),(911,1121530463808970936),(912,1878071421143056466),(913,65289927034732197483986958),(914,69521130771167260804972683),(915,8892366589103936438448),(916,7932924208295196278922),(917,9187518998432672325779),(918,100615985488010),(919,1085468127255666827),(920,792729753094414482),(921,190221014786077),(925,118761685942470),(926,132506654941382),(927,132506990485703),(929,14430118089),(930,1121528813870039214),(932,9187523502031762817175),(933,136903762043084),(934,1044962121707339982),(935,136904768725208),(937,136905372664009),(939,130304208887976),(940,100616455241875),(941,16443408573),(944,9187559539076260069576),(947,127558852731087),(948,8486479672687237652682),(949,196819561537606),(950,1121515068766748853),(952,132506654736553),(953,819750800968704143),(954,9187564043225576104141),(955,1085495067505270953),(956,14564352146),(957,544750442628953973734476218508),(958,1040449725315375251),(961,188022394642454),(962,136903627759817),(963,111225898316026437949849648),(964,576504738070642702),(967,136905372786886),(969,16443449524),(971,103916198355110),(972,972895730300936330),(973,972895730905047175),(974,968387729405624455),(975,222653185220614),(976,1085463728873414798),(977,1085463729074946190),(978,8486322025257252274310),(979,127558852403369),(980,936862535235526815),(981,113812742193290),(982,1040428282691272873),(983,1288063580369035278),(984,134702389682322),(985,1040449175492542598),(986,1080981022584717456),(987,97318457401482),(989,196819561537574),(990,132505916866772),(991,8486470661086043586694),(993,1040432681274695830),(995,1040440377788973190),(996,74962293182696112835387526),(997,127008023109798),(998,8523364149785366216838),(999,118210788769938),(1000,936862535235256395),(1001,977399330801049742),(1002,936862535705018507),(1004,15503319175),(1005,963870386017198219),(1006,824246153319137418),(1008,132505044328590),(1009,136905372786854),(1011,1049465171377447046),(1012,96218408771726),(1013,203417436610610),(1014,4722722307926835838990),(1015,113260301246479),(1017,6936795525814429106322),(1018,14832787611),(1019,113811198722191),(1020,98967791952040),(1021,126458199138375),(1023,15503507527),(1024,16443482301),(1029,463919145969664022),(1030,7600842272124269838470),(1032,132506722140336),(1033,183623811194950),(1035,968365739173101703),(1036,1117024664621359272),(1037,103915929829535),(1038,9187577554024525258919),(1039,131957033476281),(1040,136904701239465),(1041,7896161342680993431751),(1042,69521389052606440527167622),(1043,9187559539076595646664),(1045,1117024664621293736),(1046,6752314571529672384654),(1049,101167351849095),(1051,128104850071694),(1052,968374535870070918),(1053,136905372786857),(1054,128106460790951),(1055,136904701567177),(1057,134704402981043),(1059,199019188731946),(1060,69521130766659259036942470),(1061,569517103240364572985693126790),(1063,87418758373455),(1064,6789226074074862731402),(1067,1121523862846480534),(1069,824246153319178382),(1071,199018181943338),(1073,711654513434615946),(1075,1121514516997619865),(1076,100617327837352),(1077,16443400372),(1079,113643749955257346237980728),(1080,15089576277628300705802),(1083,131951999426590),(1086,828762948294205575),(1087,1121496924073296038),(1088,10403111055),(1090,1657386790581305361),(1093,846777897297723539),(1095,1040432681274720431),(1096,114363102224523),(1097,1040432681274671254),(1098,1121528813870055604),(1099,136904768422068),(1100,100617327558790),(1101,576494839244496910),(1102,16645005529),(1103,10603716655),(1104,131951059410991),(1105,508950192763306001),(1107,233653469462570),(1108,9187564043776405405867),(1109,120960776306895),(1110,1010267275345448851108805279782),(1111,1657395039200673840),(1112,7674737334260475486223),(1113,14765654105),(1114,132506722099376),(1115,203416564064306),(1116,576517382118817834),(1117,12684951709),(1118,932341341543014539),(1119,1121528813870096557),(1120,7600842271573506768918),(1121,932341341542989959),(1122,73752481730198266766049433),(1123,134705006960819),(1124,4722722301327148498961),(1125,96218878451854),(1126,9187564043225710379214),(1127,113259361722383),(1128,355818457503342606),(1129,1121528813870317752),(1131,23287824446),(1132,86871888846983),(1134,8486470648443270488198),(1135,1612345848115945519),(1137,932332544376094859),(1138,118209782268051),(1139,7932924206644854997131),(1140,7637776301465502171283),(1141,74054823978158554413744268),(1143,1035898287737520166),(1144,1085468127255675049),(1145,126458200178759),(1146,1085484072322023622),(1147,8486466158036507517062),(1148,12766074727397840896026),(1149,199018517487658),(1150,199025429897258),(1151,1085481319381712967),(1152,118211594076249),(1153,932336941617201287),(1156,833264898855452814),(1157,1040450275608486026),(1158,8486322025255373201542),(1160,972895731106586825),(1161,932332544376094855),(1162,118761685377159),(1166,199019188731983),(1167,10537361542),(1169,96218744242310),(1170,96768432914478),(1173,157786093273114),(1176,936862535235281035),(1178,15975272211790069809183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521447,get4 s2521447 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521447 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85207cc41101f1 0x7fc2ee42e3853e 0xadc01180330bb6 0x22dc2fd41ff8066) (w 0x16a428587ab0bfa 0x8c019842d03fe 0x177c43b847483ff 0xb26164809e85df)) (q (w 0x8ac17181ff0bc5 0x444419826b01b2 0x22640858267003e 0xb8e3c185f283ff) (w 0xb3a17ac36906a1 0xf6c08a42cf83ba 0x4e42e842fb8e96 0xaac27e86a30fd6))) (q (q (w 0x12bc24780230066 0x22542eb80d90456 0xaea180c2670466 0x8e418082bb8f26) (w 0x8cc13381ff0006 0x17402685b08603 0xbec16083710d16 0xcc00180d9095e)) (q (w 0x23ac421404d8046 0xc04028804d118e 0x76c2f182a10f2e 0x175c44b844b032e) (w 0x99c16782330472 0xb8a026c26b03fe 0xcc01185a90a8a 0x43c06c83bd00a3)))) (q (q (q (w 0xdfc24541db809a 0xb3c3f58602859f 0x123c01185a90a16 0x225c01981db095e) (w 0x99c23882330456 0x852026c04d021e 0x1420edc08103ba 0x16b2028c0d9021e)) (q (w 0xd42180c0330046 0x11e42fb43058102 0x10bc3f3830506aa 0x15d40c184b11142) (w 0x99c01980230c36 0x43c02681ff0006 0x76c2f18051077a 0x27a028c26b03fe))) (q (q (w 0x17cc182c3010a92 0x10b4162810f01b2 0x17d2028c26b00a2 0x1a8c15443099016) (w 0x8ac019848f059e 0x12bc1de83088553 0x8ac06c82670552 0x43c02880030f66)) (q (w 0x43c2f9826b03fe 0x7fc0ee882c80a3 0xe22154c1ff058e 0xf2c25742c7872a) (w 0xc2615485e2859f 0x13e42bd84750bed 0xc2c02a85f08617 0xc2c23185f68617))))) (q (q (q (q (w 0x9a185c89f01b2 0x9e37283b306aa 0x14ec013818b0229 0x227c06c805509f2) (w 0x10bc18585f11142 0xaec257886b112e 0x13418485d70006 0x14415d84af118e)) (q (w 0x8e411981ff0006 0x12ba013c03304ce 0xbba02ac779058e 0xc2630d868b0aea) (w 0x36402e80731142 0x225c217803303fe 0x8c2f1823304ce 0x134154802700a2))) (q (q (w 0xccc17d88268617 0xaee00182ba85f7 0xbec15d836b081d 0x22bc2dd42bb8006) (w 0x228418482ef00c2 0x73430d85750576 0x8e416581c7089a 0x10bc01981ff01b2)) (q (w 0x178c1198267112e 0xaa401380510046 0x162a0e6c30b009a 0xc041848549013e) (w 0x62c45080230066 0x1f2c2168115058a 0x9ac06c8239039a 0x9c02681ff0006)))) (q (q (q (w 0x8cc1338897085e 0x9e02882a90bc6 0x136143844b112d 0x13413988930afd) (w 0x9c1198197050e 0x146071868a809b 0x456019846308e5 0x132a0e6c35b067d)) (q (w 0x1c7c4698579072e 0x11433e88f683ff 0xaa61d782f684cf 0xaee1a9832706a1) (w 0x9ca165c47f069d 0x22dc2f94273804e 0x3e42fa42ef8bea 0x9cc13740f98066))) (q (q (w 0xbde225848484e7 0x6a417dc28704e5 0xc2649886788353 0x1c32185c00511b9) (w 0x1431c41d983b2 0xc6639286e0862b 0xba18ec02311dd 0x3141db402f898a)) (q (w 0xfe01f8266863f 0x212a133c0030611 0x8c07c43098116 0xc9601188c081f3) (w 0xc72154c01f0551 0xacc287431d8066 0xc7e05e831e8567 0xc9201fc003007d)))))) (q (q (q (q (q (w 0x6fc3b843258066 0x71c3d641b5836a 0x1c04741bf8f4e 0x21bc2f04327800a) (w 0x1b42ff43338bba 0x3dc063433b8bbe 0x24e049821481ef 0x5605181850029)) (q (w 0xcf61da83c9081d 0xbda19fc12d0cd5 0x219c0c642f78442 0x9fe1bf827e8693) (w 0x17dc2fa87870bf1 0x24ac0b4434b8066 0xd5e1ec88d282d3 0x6ce01988d70365))) (q (q (w 0x137c2f3870f0b65 0xd6627e85ad01de 0xdbe3d784390b95 0x2212009c0130831) (w 0xdc62fb85b51142 0xc6e18d832108b1 0xc8631e832f0af1 0x19ac2f8830d1171)) (q (w 0x8c01982b30bc6 0x15a421e43738bea 0x29c24884bb06eb 0xa9411682a709ae) (w 0xdec062848d090e 0x6f417682c50776 0x68420888df0c4a 0x174159865703c6)))) (q (q (q (w 0x1a8c30d859b02ee 0x178c2d485930d72 0x17d42f280230066 0x2447187be83c7) (w 0x78e0bb812503c6 0x16b4162853d0681 0x140c18687cf06ef 0x1740118033000e)) (q (w 0x20340bb438f82ee 0xe3c1ccc7cd072f 0x78e0bb812503c6 0x14f41f186270681) (w 0x1ae42d680a70cde 0x1740118033061a 0x19ac1c7c5f102ee 0xddc21641e383c6))) (q (q (w 0x82c2f8830d06e6 0x17401180330cd6 0xe642fa4373839e 0x1041b985e30566) (w 0x179409281e3039e 0x78e0bb805d0066 0x242c098872b0689 0xe7c0ef839706e7)) (q (w 0x2419b88e50416 0x5dc0f181250082 0xf7c1b9880c824b 0xe3a1b9c007021e) (w 0x9240cb837311d2 0xcdc11c81c1054a 0x70631b8019021e 0x1c8c3bc83770775))))) (q (q (q (q (w 0x8c019830d014e 0xdce281810f00ba 0xdca0e0c6370382 0x43c31b81c10eb2) (w 0x1fb2092c10f024a 0xc3401180330ff6 0xe416684bc8383 0xba41c0837d10be)) (q (w 0x10441ff83410636 0x14ec18680990a52 0x16b42aa84c30ade 0xdac1b488a08637) (w 0xdde21888de86e7 0x18d21c7c8c90bad 0xbba03bc00900ee 0x1ae435182750456))) (q (q (w 0x1dc16f8021003e 0x1de00480330046 0x184a16fc1890b99 0x42c4894397885e) (w 0x3fe07f84788733 0x51401283f50b99 0x175c1ccc399026e 0x17cc019802300c2)) (q (w 0xcc01183988737 0x2bc075816e8733 0xe642eb84010002 0xdfc28082410736) (w 0x14542fa841105de 0x1ae426f85550d46 0x95c01185e30602 0x16d4004800b0066)))) (q (q (q (w 0xea203bc5f300ee 0x152400080ab0c62 0x22e42d683070622 0x95c01185150bea) (w 0x90400585f30066 0x6b446181cf0112 0x145407982ee8017 0x2e01980230016)) (q (w 0x8c28a82310be9 0x17cc1bf800b0066 0xcca005c00900ee 0x1400540778d42) (w 0xca436d40af8006 0xf2c3cd40eb865a 0x5c35540f3815e 0x8c635786e682df))) (q (q (w 0x90600180831219 0xc4c02788910095 0x1b62025c0730c1e 0x72c229404f8326) (w 0x11f40bd41cb884a 0x5ee16d87670f96 0x1f343b9801d0f39 0xaec161401d8f96)) (q (w 0x112c3bb84b08577 0xc4648886de85df 0xa6a15dc2db0575 0xa6e21687b3003e) (w 0x16da196c4db029d 0x1a8439043338a6a 0xb6c0b0439986fe 0x2b41f441618f96))))))) (q (q (q (q (q (q (w 0x16b42aa813f09fa 0x69c1108166827f 0xb143d541678886 0xe7e10284808737) (w 0x1eaa1d0c28904e1 0x22a21d1c3530092 0x6bc3ac43a5887e 0x84c41e8350874f)) (q (w 0xd1c21143af890a 0x20621dfc579087e 0x22d407d43c18796 0x49207dc43f0af2) (w 0xf0c1b341258cd2 0xa042f985f90b8a 0x7743fc87290506 0x1a2c2eb436784ee))) (q (q (w 0x223c3788366878b 0x39416281af053e 0xe3c2f843678bc6 0x8c019808300fe) (w 0x88c2da80d90cfa 0xd9c10781bf08a6 0x175a1c7c5e3035e 0x4142f985c504be)) (q (w 0xe3c004810901ea 0x39416280230bf2 0xd9c33e805d047a 0x4141e240f58bc6) (w 0x36402e80230066 0xcce19981cc84bf 0x20c03885f10b6a 0x1274321825f0012)))) (q (q (q (w 0x104c019825701ea 0x3941628641085e 0x85c33e805d047a 0x178c0d78367041e) (w 0x175c02885f280e3 0xccc2f8808b0f96 0x72c2da82890b8a 0x65c38a821b0bee)) (q (w 0x1c43e186590486 0x83c0df805d042e 0x10bc16283670cfa 0x8c019864101ca) (w 0x14a2028c5e3035e 0x17cc2f8837f014e 0x47a038c0330046 0x85c45a40e58922))) (q (q (w 0x47e0b9881281eb 0x16e20b9c4111239 0x179a0e5c06304f6 0x1092031c5b300c6) (w 0x3842e2420f8332 0x8f616287d08437 0x8c212fc369069d 0x8c622882bf05f2)) (q (w 0xb8a13dc0ef0be5 0x20aa171c3bd0796 0xcce211835108fa 0x14021b3c0330f11) (w 0x15bc22c85290966 0xcc18680230986 0x1414178811e871f 0x7542848507059a))))) (q (q (q (q (w 0x16a42c9830d02a6 0xd6c38e411f8066 0xcc1b380c106aa 0xbc6019868a83ab) (w 0x952072c0e50bed 0x49a1e2c131113a 0xcc07f41278066 0xdfc248850081ff)) (q (w 0x11a42cf43c98066 0x17da1edc03307e2 0xcc25241e583ca 0xf9e019849e87cb) (w 0x12d21f7c0330941 0xcc25b43f18066 0xfee019847887e7 0x13fa12ec03304b9))) (q (q (w 0xcc2d443fd8066 0x100601985ac87ff 0x1892201c0330985 0xcc28044058066) (w 0x7f601981fc880f 0xada204c0330cad 0xcc34a42b78066 0xace01982b28817)) (q (w 0x4a2012c0330049 0xcc44d41298066 0x54e0198152881b 0x7d2060c0330181) (w 0xcc1ac41f58066 0x9fe019827e86b3 0x1da18dc0330635 0xcc1cc40778066)))) (q (q (q (w 0xce019813e8733 0xffa03dc60d00f5 0x205c090413f8c8a 0xe22090c10d000a) (w 0x214090437986f2 0x105647e85f48243 0x8c1fa80650801 0x52c090868880cb)) (q (w 0x107e0908008883b 0x78a213c49107dd 0x107c20e810704ae 0x78c09285e483c7) (w 0x1541d941e38242 0x9840a78277107a 0x4fe0cc813f0796 0x29c09f859d0bf1))) (q (q (w 0x3f406c80070bca 0x239c011857d0cc2 0x1fc0ee8215083a 0x9742f240a783c6) (w 0x60c027871f0d76 0x1e9433080fd01b2 0x1fc34180230242 0x1fcc12187b10456)) (q (w 0xa9c152800711ce 0x10740f181dd014e 0x3f60d7829a814f 0x4862018411114d) (w 0x30209fc0230bfa 0x73c23080c18046 0x4fe23081cf027e 0x3f204ac0950dbd)))))) (q (q (q (q (q (w 0x56a07ec1af0e52 0x8141d241e3819a 0xe7c212429b8fc6 0x540be85b0873f) (w 0x10761e6840e874b 0x126420e829101a5 0x18040ea85bc81a7 0x1aec20783bd0816)) (q (w 0x56c0678015074a 0x8c3ab85e301a6 0x1ecc217844308f6 0x1d140da87c7084a) (w 0x1c001813f039e 0xa64020803d008a 0xb042ae81dd053e 0x7b4236846f065e))) (q (q (w 0x10940cc81fc802b 0x178c051821708f6 0x73c41c8023031a 0xc0c0ee8041007a) (w 0x19442ae832f081e 0xc236813f002a 0xf72069c1ed08de 0x11b409f80d30d2e)) (q (w 0xcbc20782c1057a 0x34e0f6855d08de 0xa041ab812f0789 0xa7c14c840f01a6) (w 0x1d5c237832f0aba 0x11b409f80150ca2 0x5f445840d383da 0x120405182030842)))) (q (q (q (w 0x7f41fe821709c2 0x9bc2f180230332 0x56c067824b005a 0x54328875701a6) (w 0x11bc23682bd065e 0xa6414f81dd0aba 0xc022803d0082 0x5609f81ed039e)) (q (w 0xf605181770319 0x17e43d9890107c9 0x2e405a803d0416 0xa4401686bb04aa) (w 0xa640f184e7053e 0xf14207402d8546 0xffc30b802d0196 0xb0424c832f057a))) (q (q (w 0x10bc14f80fd0536 0x1d5c23d84e70012 0x4fc0ef839f0886 0x1574237833508da) (w 0x8c0f680150532 0x17443d785dc802b 0x100c2ca86230ed6 0x1d5c0f1802d87fa)) (q (w 0xcd42ae802305ee 0xa8c004805d058a 0x10bc36d808b0532 0x77c1a782070902) (w 0xcac47a835f1122 0x540f6846f0582 0x1aec1de840a807b 0x2e405a80c9076e))))) (q (q (q (q (w 0xf42fc802d02b6 0x157401182e70e52 0x23d41628335057a 0x24105805d0582) (w 0xa7c14c82a30db6 0x81c240842f0116 0x22440ef832b069e 0x7b400a846f06be)) (q (w 0x36432c836e805b 0xf63d7816d0b9e 0xfc2020c8b30e35 0x1042e7849107ea) (w 0x13d427b865b0a8a 0x22cc1f3403d807a 0x176c1fa83990b1e 0x78c01e86a10b92))) (q (q (w 0xa6c3b885f90eae 0x1204217802d02c2 0xa8c14c829f0116 0xb1402e82070012) (w 0x23d41a786db03be 0xd7c19583351122 0x11842ae846f0582 0x11b400a802303da)) (q (w 0x10c43dd401583da 0x17d446f85e4805b 0x10042a48782807b 0x1162a283fe8083) (w 0x102051c05d05e1 0x72a020c5c30046 0x252064c4f30cda 0x1cfc39e40958e86)))) (q (q (q (w 0x6440eb8154819f 0x17c446781c081a7 0x105c21585f481fb 0x14f4217807b039a) (w 0xff420080ff09c2 0x178c23888a10046 0x174097c5b506b6 0x1d414280190036)) (q (w 0x49403840198a06 0x83c03d401b8672 0xff407f84e1085e 0x178c23888a10046) (w 0x2403785b506b6 0x17428182850032 0x1d420485f480eb 0x1bc450801b0bca))) (q (q (w 0x140c2f180190012 0x6602e8471050a 0x14f402e884f0131 0x73200dc0230802) (w 0x20dc0cb406f858a 0x2661c8838480eb 0x3fe04281b10429 0x234c37e824d032d)) (q (w 0x17da09fc221043a 0x17e200dc5f10036 0x10940e380b1087e 0x7d2058c08b0426) (w 0x5860d3814f077a 0x58208dc11b0801 0x52c30a817701b2 0x108416280230116)))))))) (q (q (q (q (q (q (q (w 0xcfc09584b082c3 0x24330814d0fb6 0x1be421085f902c2 0x28402740b18162) (w 0x1eac3d4868308fa 0x22c058842300ea 0x1cb41d3892280eb 0x6bc057867d03b6)) (q (w 0xb0424c40a18116 0xb14022809e8163 0x1c06c80230a56 0x17cc045814b02ee) (w 0xd0c2108708808b 0x8a402d83330626 0x15f43ed817f02f2 0x76c3418661029a))) (q (q (w 0x11437c80091246 0x17cc0458075093a 0x199c0bb40458142 0x21402287b280b7) (w 0xa9411b828480eb 0x82c03f80850cce 0x94438f801a8143 0xfd42ce401b8492)) (q (w 0x5e62fc81618b9a 0xa9c45d80230036 0x1d40d381970142 0x1854004401b808a) (w 0xab40bc40758d76 0x28640d8023054e 0x17ba072c0e50bf1 0x185c32283ef04c2)))) (q (q (q (w 0xafc37b842f07fe 0xa4412a848f0932 0x2430a8237016a 0x8c02d807501b2) (w 0x198202dc1b10332 0x27a02dc05b0136 0x17cc1ff85450ffe 0x4dc0d940758046)) (q (w 0x36403a409b82ee 0x16c01185f30136 0x65c41b87a680b7 0x6c02280a100b6) (w 0x1a5c46687528037 0x178c022807080b7 0x1c61fa8096808b 0x1b5203ac4630241))) (q (q (w 0x2fc1c540978222 0x8c05183528137 0xbc2050c5d701b2 0x175c01185b500c2) (w 0x1ad411440a381b2 0xa9439d81eb0726 0x84410a826b117a 0x1e6c0048049008e)) (q (w 0x28c2f180bf075a 0x10c00440478142 0xeb43cd80bf008e 0x1e6c00440438142) (w 0x18d2023c0bf075a 0xe2c023804300e6 0xec404d4043817e 0xdcc1a540438086))))) (q (q (q (q (w 0x58c2ba836906aa 0x7c07340478046 0xb04021811d002e 0x1fda024c0bf070e) (w 0x1241d887ab017e 0x5c36681128143 0x10c05f80a10f56 0x11a00bc0490762)) (q (w 0x99c00185e30f9a 0x12402180170762 0x11c0958054808f 0x10c00b80030226) (w 0xb641204047817e 0xda41ca812b09f6 0x11c041835101a2 0xec400b80030226))) (q (q (w 0x5e05f80430092 0x10e05f838b014e 0x138c0b185750695 0x2fc01181190f9a) (w 0x5c086809a808f 0xd8c1aa8181008e 0xe441b9839506d2 0x10c2f1801701a2)) (q (w 0x11e05f85a68087 0x5c1d8817506a1 0x5bc02340498086 0x10e02180170092) (w 0x2fc021810f0715 0x21f41394017802e 0x19fa021c1950506 0x1d2c023c70b002e)))) (q (q (q (w 0x11a04dc7750093 0x6a40cb40a18796 0xeac41140438086 0x19c0a0816a8147) (w 0x2fe06d887080cf 0x8a206dc1b30be5 0x62c35d40e783de 0x106417583e6823b)) (q (w 0x29c2f1416f886e 0x5e6141819682eb 0xb620bfc02307f9 0x58a0d4c04707a2) (w 0xf341db41638046 0x6ce0118200835f 0x5b20e3c0230405 0x8c0b5416d8046))) (q (q (w 0x72e011826082d7 0x98a0e6c02304b5 0x8c28d41d58046 0x7b6011825c83b7) (w 0x100a0fac02307fd 0x8c34941fd8046 0x80e01183668403 0x101a107c0230809)) (q (w 0x8c45142118046 0x976011858884b7 0x92130c0230815 0x8c09440258046) (w 0x98e011840c8253 0x23420a9c02302a5 0x8c1ac42678046 0x5a6011816884df)))))) (q (q (q (q (q (w 0xca140c0230635 0x8c1ed40338046 0x49e011812685cf 0xf2208fc023023d) (w 0x8c03d42eb8046 0x586011816080f7 0x1d2064c0230191 0x8c08d40758046)) (q (w 0x48601181208237 0x19a072c02301c9 0x8c06d40678046 0x5fc29081ca8047) (w 0x36e2f685e30c0e 0x6a0dac1b50375 0x1de430f401b814e 0xa0c3a440a7808e))) (q (q (w 0x13840bf41bb90ae 0x11640f3850885e3 0x7f2181c30d10be 0x1e72189c7bb0c46) (w 0x26406341118222 0xcae23180c08637 0xcbe190874b0df9 0xcce190874b11a5)) (q (w 0x936199824d065d 0x2fe06f80bf05a5 0x37e03582cd0681 0xb4e0bf852103a9) (w 0x752199c4cd0a61 0x8342f1433f8332 0xd0603e85e2841b 0x178a1a1c49107cd)))) (q (q (q (w 0xd1c1d943538446 0x34007820e86af 0xe401d8152801b 0xd6607781d48077) (w 0x178a1b1c4410ded 0x75c2f14367843a 0xdbe22385e283af 0x178a1b9c7a30bc5)) (q (w 0x4e40b442f785ee 0x34e10e80d282d3 0x17dc2da806f025d 0x6cc0cc83010a7a) (w 0x5fc27085e31142 0x10441bf838e80df 0x148c0e4412f8bb6 0x8762e384388393))) (q (q (w 0x17321c3c44907ed 0xe462e2838b830e 0x62e0c580e30b89 0x9b21ccc0ed02d9) (w 0x48c2f8439f81b2 0x85610a85e28247 0x97a1d2c4df02d5 0xe9e1b487e10ab2)) (q (w 0x792099c2230265 0x1ac1cc41e58d6e 0x88e141823480d7 0x7fa11ac0150905) (w 0x21ac1db42898512 0xc86190832f0e96 0xaea197c3cf0ea5 0xeba15dc047078e))))) (q (q (q (q (w 0xb4203ec36d00fa 0x3bc07680e90666 0x8bc116869e85a3 0x191413681d500d2) (w 0x6942f1406983ea 0x6b60d685e2834b 0x178a044c0890bc5 0x2142f141b18362)) (q (w 0x2460fb8090810b 0x178a109c2130bc5 0x7dc0ef42218442 0x89e0fb822683bf) (w 0x178a0eec1dd0bc5 0x1e42f1407f80fe 0x82e10585e280f3 0x178a104c2090bc5))) (q (q (w 0x22c2f140838106 0x81e10385e28117 0x178a0d3c1a70bc5 0x8142f1421f843e) (w 0xcce34285e2840b 0x161a1ccc5250bc5 0x7ac2f143ad83ee 0xebe3d285e283d7)) (q (w 0x178a1d8c1f707bd 0x7dc3e343c58a56 0xf260fb87cc878f 0x178a1e7c7ad0bc5) (w 0x1c542f143db8fd2 0xf9639885e287bf 0x178a1f3c66b0bc5 0x1e842f143f190a2)))) (q (q (q (w 0xa1614285e287fb 0x178a149c2930bc5 0xbfc2f143098612 0xffe46185e285ff) (w 0x178a192c1f70649 0x7dc18544019196 0x100e47885e28617 0x178a18ac1f70629)) (q (w 0x19842f144058e5e 0x102e0fb8744880f 0x178a206c8210bc5 0x1ca42f142e185c2) (w 0x106631085e2882f 0x178a06ec1f701b9 0x19742f141d983b2 0x5560aa85e2883b))) (q (q (w 0x178a20fc1f70f6d 0x5942f142b5856a 0xfe01f85e282cb 0x6d2049c0930bc5) (w 0x6fc2f141b583ee 0x760fb801c837f 0x178a0b3c1670bc5 0x7dc03d42418482)) (q (w 0x10a649185e280f7 0x178a09fc13f0bc5 0x34c2f1442b8df2 0xa6e14d85e281a7) (w 0x178a07fc0ff0bc5 0x7dc06d401b8036 0x1be0fb806e81b7 0x178a0fbc9090bc5))))))) (q (q (q (q (q (q (w 0x4cc2f1407d80fa 0x10de0c385c08267 0x53a03ec35300f9 0x17c21c3c18d070e) (w 0x10f62fa85f702e6 0x3e216bc2d70585 0x552221c5f90922 0xc820aac2f7046a)) (q (w 0xf2c12686ef0256 0x10fc07d81ff1022 0x10fc0b885788257 0xf2c09f812a82e3) (w 0x1adc2b1412b80b6 0xaea0ffc5f7027f 0x1d82024c049057a 0x9361e587850d0e))) (q (q (w 0xb0a15dc8490f55 0xaf6197874b0eda 0xb5a11ec3550479 0x12e1b083510096) (w 0xb0e043810d0f39 0x1bb216bc10f0c3d 0x17c216bc2d70e56 0x10140cb42c98592)) (q (w 0x60c04841d983b2 0x182c03a86088123 0x2b431f848c86c3 0x442055c0e90156) (w 0x9ca056c0af0112 0x17aa088c287034a 0x3bc2f2428780ea 0x1064240440584da)))) (q (q (q (w 0xe04181441981a6 0x1adc033806b071e 0x15bc0bf85950be2 0xbfc09d406b83fa) (w 0x21a40ee803f054a 0xd0420081970576 0x249209dc0f30222 0xd4c1a08133002a)) (q (w 0xaf41af87d48267 0x4441b981970506 0x82c43f42bd8106 0xd421a0c11103ae) (w 0xd4e20882cb072e 0xd7e0eb80430851 0xc3420880df0605 0x7c1ed83e681bf))) (q (q (w 0x9041e282bb0042 0x2140bb40218116 0x7c15d43038216 0x22c12083e7078a) (w 0x7042f8438f82ea 0x9c20388988383 0x7741a087dc804f 0xf1634683f0872f)) (q (w 0x8540cc88f30639 0x17721f8c17500fe 0x1b0c1a7444780ea 0xe0c3e980d11156) (w 0xe8c16281e481a3 0x73c1b081fd0c46 0x98c1c5821a83cb 0xa1c0f2805d02da))))) (q (q (q (q (w 0x73c2fb830109be 0x7960e785f7088e 0xd862f985c3013d 0xda41d382070469) (w 0x10520f2c1e5046b 0x7f42b78415839e 0x98c2df41e583ca 0x112618084df02da)) (q (w 0x112e2ee88fb0bb1 0x110a1ffc90307fd 0xa9c221c2a50456 0x11460f2844d81ca) (w 0x1da41e686bb03b5 0x187423f86b5077a 0x179222ac3690462 0x1154035c5d700d6))) (q (q (w 0x17e422884190442 0x21dc060445183ca 0x10e42f240c18bb2 0x115e18084df0be6) (w 0x177a143c2870bd9 0xb741a84447888e 0x30c16340898112 0x9041ff83ae85bb)) (q (w 0xbac1f6801286a3 0x10c426482e702de 0x177435085df0822 0x166c26f862302d6) (w 0x58c18081fd0b1a 0xd4402e85f90672 0x106411084548027 0x114409b85f90026)))) (q (q (q (w 0x15bc21e401383ca 0x2362173c01303fa 0x88410d81b9030e 0xff410a892500c6) (w 0x4dc145816b00ba 0x80a0dcc30109be 0xd4097833d06aa 0xe0423081e7023e)) (q (w 0x11641f5832306fa 0x112c47c841107d2 0x6e42ee85d9061a 0x7f42aa856f05ce) (w 0x4dc0f280130602 0x148c2f2401388a2 0x47e2f98137006b 0x17cc137815d0515))) (q (q (w 0x6e61cd83a882bb 0x4be2ee812f0bb1 0x174031833f0419 0x18e0bf852104da) (w 0x6e20f2c5e50436 0xdfc22b80ef00ba 0xc042a48447050e 0x6320dcc5f30482)) (q (w 0x10a407b836b0e06 0x1b4416083950dca 0x1d844138497073a 0x6e41e587850dc6) (w 0x73c0eb829f0532 0x1b220dcc0130482 0x9b41e5878501b2 0xd4402e85d708ae)))))) (q (q (q (q (q (w 0x1b8a0dcc0130372 0x1d0c1888095072a 0xbe439d40958796 0x86437282bf0e9e) (w 0x10f204ac3cb012a 0x6e615581b90ad6 0x5762f9815d0389 0xb74372835706a1)) (q (w 0x1e1437188270546 0x47c2eb41e78796 0x47e18084df03ce 0x4dc08f809502b9) (w 0x4c155866f0372 0x32c06880f6812b 0x81c0cb8429053e 0xa94124813481ef))) (q (q (w 0xe2418f81970172 0x1741cf83b70726 0xc3a07bc0f706a2 0x55407b87f510c6) (w 0x2241c383f90056 0xf2c3c286e50bae 0xbdc03e824101a6 0xae04a801306d2)) (q (w 0x209437080eb062d 0x1f61b487530d6a 0x1f41de83d90081 0x17cc04a80130482) (w 0x82009c06b0056 0x4dc011402182ea 0x1061c780128057 0x5dc06c82c90be9)))) (q (q (q (w 0x10418085490be6 0x4c142801302ea 0x15bc20a83ae80d7 0x1740e0408983fa) (w 0x1ac0028089012b 0x10600981750082 0x10401580210025 0x1732009c01302ea)) (q (w 0x392010c5f100ca 0x3340634041854e 0x694105829501a2 0x105c19b810905aa) (w 0x2b421481dd030e 0x3643ac406b8026 0xaec02e820b02da 0xa7c214844700d6))) (q (q (w 0xc0426f81cf03ba 0x1042218013015a 0x31c125819680d7 0x105c19b80d1034a) (w 0xa2c15d861101b2 0x111c131813900ba 0x75c0ee829f0852 0x1ac2e680ad039e)) (q (w 0x104152406b8026 0x1ae035844c8083 0x10a41a0824d0575 0x22600980ad03ba) (w 0xecc134834703ed 0x1b942588497061e 0x209c2278761058e 0xf2c12687850dc6))))) (q (q (q (q (w 0xe840c640d18222 0xaec02e816d01b2 0x175c18084df015a 0x4ec04482a51176) (w 0x4c035811101a2 0x34c073833281a7 0x4ec0448111054a 0x34e009806b01a2)) (q (w 0x8e404982650afd 0x4c035808901a6 0x824154827480d7 0x21a430e83a70d6a) (w 0x100c118848506ce 0xda400986e7046a 0x65c11182ba8113 0x75c0ee84290682))) (q (q (w 0x34e0098111015a 0xaf41fc88990691 0xda405683cb0f0a 0x34e00980d30266) (w 0x11fc10484a904e5 0x1f41eb87690e4e 0x4c1b480ad0576 0x20c3f0839880fb)) (q (w 0xda404480d300fa 0x22035c01300d6 0xcc06f4089835a 0x17d42f8830d00ce) (w 0x15bc180853d09be 0x1ac019c5d703fa 0x95424b84ca80cf 0x9c410280b50906)))) (q (q (q (w 0xa7c14c828304e6 0x75c1af8197002a 0x19a035c0130222 0x22041ed40df8546) (w 0xd541a540e784ea 0xf9410b80090c1e 0xaea075c013015a 0x5ac1de805d076e)) (q (w 0x222c13b807703b6 0x3ac00380bb0186 0x19c09b80e5054e 0x15d418084df0bee) (w 0x4c05681630b1a 0x15bc21e80df0bf2 0xe9c019407783fa 0xc0426f816b00ba))) (q (q (w 0x1dc03381370bae 0x1740b585d68067 0x2b4068803f0576 0x137c0198067026e) (w 0x15bc21e80130602 0x96c2da403f83fa 0x34c307807c80ef 0xfc019806706d2)) (q (w 0x15413487ce80fb 0xcbc38082e50186 0x9c41b9817880ab 0xa2c0b580d900ba) (w 0x39c0d68055025e 0x44409b830109be 0xfc035807d0542 0xce00980670066))))))))) (q (q (q (q (q (q (q (q (w 0x10a40bb820b0eb1 0x4c18181dd0e5a 0x156020803f8066 0x101c03f826b0429) (w 0xc0c01f80551132 0x9d202ac0330026 0x52c044829d0e5a 0x4c0198055029a)) (q (w 0x5d4056830880cf 0x21410a406b829a 0x52c04480670cd2 0xcc0098055029a) (w 0xa9c0be816080ab 0xfc2fc8033054a 0x8cc0ec8898807f 0xcc0098303007e))) (q (q (w 0x1ac015403f80aa 0xcc01f81750057 0x13c0cb403f8026 0x10f4045841d03d6) (w 0x4441cb8183054a 0x4c01f81fd0ade 0x9c00940558066 0x11fa013c03f0066)) (q (w 0x22c149836905fe 0x2541b9406782ea 0x5d41e282830562 0x154033817d054a) (w 0xcc1818397004e 0x19c1f8803f0026 0xc0c1cb802700aa 0xac0198013007e)))) (q (q (q (w 0x4e009803302ea 0x175c013c5af0bc9 0x1acc0e5402b8b9a 0x61c2e186bb06c2) (w 0x1524290802b0bca 0x17cc180817f09be 0x17c2015c01305b2 0x73c019c5f70656)) (q (w 0xa7c01fc0410056 0x1562a483008083 0x17cc2eb80ef05a5 0x114c0cc85e505b2) (w 0xfc1158013037e 0x4740e640678082 0x3640d7406b8bca 0x175c031837903ca))) (q (q (w 0x8ac11d806b009e 0x114c0cc817f0a42 0xf3435d404f8026 0x2f41db85e5039a) (w 0x1484115804f018a 0x4c229819902fe 0x75407785d6809f 0x66402785f30bca)) (q (w 0xfc115801308a6 0x19c0bf85210082 0x85410f8326809f 0x64c0d383cf0476) (w 0xfc0098067009e 0x1dc2f8403f8082 0x82c1d140418bee 0xe8a027c2db0f96))))) (q (q (q (q (w 0xd92031c2130842 0x120424180630416 0x4c4462406783ae 0xca424c87bd07ba) (w 0x11f41a783170582 0x19c1038205084a 0x5414c80cf009e 0x75c0b3819703ba)) (q (w 0x10a411b8013007e 0x4c0b381970856 0x1dc2033c1d7007e 0x4a42f3406b8442) (w 0x954058805680ef 0x61c1fb829103c6 0x65c0ee80cd0312 0x33c14c81d700d6))) (q (q (w 0xb84214803f002a 0x4e401040158026 0x5402bc5d70b9a 0x4a42f8401580ce) (w 0x1f62f9806b8bae 0x5614f8067002a 0x4c0bd83690c91 0xa9c45d816080cf)) (q (w 0x21600982b50bf2 0x17341bf83f502d1 0x175c044c5e501de 0xfc04282a4812b) (w 0x86c0f64085802a 0x175c0c385e50d76 0x19c02b80850456 0x1aec10e4067807e)))) (q (q (q (w 0x1740cc81870bca 0x65c1ef837300b2 0x2b62f98013056a 0x75428c86a30d59) (w 0x24c0cc85e501de 0x17cc11580ad046e 0x9fc21b40938bf2 0x17cc04985d50d42)) (q (w 0x1ac2f980950bf2 0xfc04280670be6 0xfd40124015802a 0xfe1518014804b) (w 0x17cc170891f0041 0x5409b80130392 0xac180855509be 0xb8448f85c880cf))) (q (q (w 0x17640e285f300ca 0xac180855500ce 0xae00a81370026 0x1962eb80890be5) (w 0x5941f2891f0efa 0x19e00a803f0026 0x19c0bd891f00c9 0xfc015801502ca)) (q (w 0xb84011402b8026 0x840a381490012 0x5409b80130056 0x45a00ac01300a2) (w 0x94c04c80c7025a 0x8e11b84ad0962 0x92c08b831b029d 0x8dc031802300a6)))))) (q (q (q (q (q (w 0x13c0eb840d032e 0xe12011c013002a 0x8dc12a80c7092e 0xfe13685d68057) (w 0x170c02980cb0055 0x8c02e803f01b2 0x10340cb8299009e 0x8e00a81d70026)) (q (w 0xeec25380b904a9 0x108c03e82370772 0xa640eb840d032e 0x31a015c013002a) (w 0x12c4129874d0756 0x8dc0158421095a 0x4c00a840d032e 0x1cec03e402b83ae))) (q (q (w 0x125c0118423094e 0x75c009840d032e 0x136c258403f802a 0x2d412a803f0842) (w 0x65c14c82370056 0x540eb8013081a 0x24d403b402b8046 0xee201fc0c102fe)) (q (w 0x1b1a027c423103e 0xe0c02784210146 0x1e62027c83f018e 0xcb2031c423103e) (w 0x17cc02780630842 0x9dc029824b007e 0x7740e781990056 0x4c2068197046e)))) (q (q (q (w 0xae011801503ae 0x6240e784490181 0x12bc129809d007f 0x540eb840d032e) (w 0xfa027c05d0026 0x1740ee804f0202 0x13c029803e809f 0x1ecc02e808f0782)) (q (w 0x8c01584250426 0x54206842903ba 0x1c6a011c1d70026 0xae2f983bd00aa) (w 0xef41aa805f069d 0x15242ba871b07f6 0x7742fb830102c6 0xb14212842f042e))) (q (q (w 0x1242f98205085a 0x4c0118207002a 0xc12011c1cf0066 0xb14060807701de) (w 0x10ac170842d0be6 0x8c0e780130362 0x6a408940238546 0x20c0044033814e)) (q (w 0x6fc3f9819703d6 0x207201fc0130046 0xb0424b86350a9e 0x20c10a82290096) (w 0xfc0ca80090666 0x8c0098015037e 0x165c0ac861e807f 0xdbc0cb82af054a))))) (q (q (q (q (w 0x664169404b85b6 0x170c0ad81f100b2 0x2dc0c385e507ee 0x65c45d82a50456) (w 0x5402581bf088a 0x12e01f80230026 0x13e00980a10029 0x192029c4050bad)) (q (w 0x14a025c04b009e 0xac162862b00ba 0x264063811707aa 0x944257804f0be6) (w 0x8dc152824f0492 0x8c00a803f0096 0xfe45d87f28057 0x1da025c30f0029))) (q (q (w 0x3c40a1404f86b2 0x3040e281d50072 0x1554290804f0baa 0x1ecc0cc830102fe) (w 0x8ac0ac804b0be6 0x65c15782a50b2e 0x5440df803f014a 0xe601580230026)) (q (w 0xe601c802b00ad 0x170a01fc2cf0029 0x1ecc0cc81d507b2 0x17940bf8521007e) (w 0x8ac1238243095e 0x4c00a82ad054a 0x15c01580230072 0xe648f802b8056)))) (q (q (q (w 0x1722019c77d0065 0xc0426f8035004a 0x4c01c80330be6 0x15a012c02b026e) (w 0x960158025123e 0x940d887d90429 0xf92011c0130046 0x1a5c19085970176)) (q (w 0xd9c1b982fd077e 0x20ec0cb81f3117e 0x5c2012c0130536 0x10fc212812b06d2) (w 0x14400980150046 0x75c00d40158026 0x165a011c0150026 0xae04583e703d6))) (q (q (w 0x60435d81cd0bc9 0x39415382a50456 0x7d432284530332 0x8c0ba80450322) (w 0x22011c013002a 0x53400981d701fe 0x6c019c0150296 0x6e00a80130046)) (q (w 0x103a011c0790801 0x1ed41e984af1002 0x12bc06c82e2806b 0xa3c01a875b01ae) (w 0x7ac03f80090302 0x5f41808549052e 0x8c00d80ff0056 0x6540c881d70066))))))) (q (q (q (q (q (q (w 0x4c00a8175008a 0x179404681d48037 0x6c152822b0302 0x1ecc0fa81990c8a) (w 0xcc01580ff0be6 0x5d4022819503ae 0x58200dc013002a 0x982011c2a7055e)) (q (w 0x1bdc0e6842f09a2 0x1aec01182a50456 0x5fc29084410302 0x6642fc81950056) (w 0x1140eb836700b2 0x654019802502ea 0x540ba8013008a 0x4e00980510036))) (q (q (w 0x17d42fc83770bc9 0x1a40b982d0802b 0x83c219843503a6 0x17d401e81a100ea) (w 0x15ac2f281fd0c46 0x4c2fb85d70556 0x8b413c81cc8037 0x134c0cf818e8047)) (q (w 0x3b40e981d10822 0x188c13682b30156 0x684011850b03fa 0x22b2012c1f50c8a) (w 0x3b40de81d309aa 0x9b420482b30156 0x68420d81f50a16 0x159a015c1fd0c46)))) (q (q (q (w 0xfbc179843b0f3e 0x16340cd825903b6 0xce076849102c6 0x1a7c13e81bd07dd) (w 0xcc01181b3038e 0x16d447f831c8067 0x9402e80610fde 0x4c2fa85f90342)) (q (w 0x119c01b869c804b 0xacc0908153001a 0x102407a85d8801b 0x3434f800f059a) (w 0x1224011842f045e 0x68446f819f0d62 0x177435085e10822 0x19140fe8623004a))) (q (q (w 0x3600981f50a16 0xa341f983230719 0x60598001047e 0x40d18011041d) (w 0x137c136816b0076 0x142c244859b0602 0x7f4311816f03ea 0xaa000c1630b1a)) (q (w 0x13541ba400f8822 0x6cc00882ed037a 0xd4a008c20f0626 0x1743f785b506da) (w 0x11c4007802380c2 0x12742eb81fd0c46 0x4c2fa801b001a 0x12416c400d8bca))))) (q (q (q (q (w 0x6e03685f0801f 0x4c00787d90791 0xb1418682b8801f 0x14f42e283d10772) (w 0x10e42f980130602 0x364070830109be 0x4c3f785f104da 0x55c0c285cc804b)) (q (w 0x17141b880e50992 0x166c2ba85f90bee 0x5ac13680e102c6 0x17c4009830109be) (w 0x9600980250036 0x14842fc84910065 0x5fc27081630b1a 0x11c420980ed01d2))) (q (q (w 0x9b4009816b0816 0x9400d830109be 0x6e2eb8013001a 0x96007827b04d9) (w 0x1842da802705bd 0x17cc009830109be 0x3400d8025001e 0xdfc01882de801f)) (q (w 0x70c00e40258b6a 0x9200ec7cb0ece 0x174030825f060e 0x17cc077800f04da) (w 0x4c006801b003a 0x1ba006c5e50bae 0x1732007c2b70316 0x4c036818904ce)))) (q (q (q (w 0x15d41ad80c88037 0xf2c00d83710b6a 0x3c2f9401b8026 0x17c4009806d0036) (w 0x13240ab82de801f 0x1bc0b1859b01ca 0x17c43f785f9024e 0x174a007c00f0026)) (q (w 0x6e03781270312 0x17fa000c0010421 0x4c007833b0036 0xe94288400f8bae) (w 0x16c415281b3026e 0xc8410b822503d2 0x225c45f826904ca 0x16c0cc81bb032e))) (q (q (w 0x10fc3f186f30f1e 0x6e009800f001a 0x8cc0cb819905f5 0x2a401d83b10022) (w 0xadc09384e101b2 0x12742fa86b702fe 0x3e2012c06d0086 0x67413a84950456)) (q (w 0xec05480110332 0xadc09384e101b2 0x1adc01281e102fe 0x11c4036849d0bea) (w 0x3400d85f10026 0xba405f400f801e 0x61c29e82b90b8a 0x49c18682030282)))))) (q (q (q (q (q (w 0x1ac02b83250602 0x17c4009806d0826 0x124435b80008037 0x95c3f785f50bf2) (w 0x3c00d8013001a 0x98c1c540018bae 0x17cc13680e30b8a 0xb7a00dc0a1001f)) (q (w 0xc042aa837f0e66 0x17cc00980610b6a 0x6c012c05d0092 0xec411583e08037) (w 0x137c136816b01b2 0x9e0fa850b0602 0x7e418e834d0d89 0x1d4013805d03f6))) (q (q (w 0x7fc2fa86b7060e 0x3cc00985f70036 0xaac2b581630aea 0x85c14485c48037) (w 0x17cc13681b301c6 0x1f8c04d80250332 0x960bf84e10026 0x3e40f084950339)) (q (w 0xec4008822b009a 0x5ac06c80a90282 0xc0426f849d04da 0x8c2fa817f09c2) (w 0x6c23880250bea 0x7d42c980f30026 0xa2008c00d0002 0xb14183811b02be)))) (q (q (q (w 0xdfc1b58635069e 0xc042aa85f30b6a 0xb64007806100ba 0x3e00880010026) (w 0x4fc42381fb004d 0x17d42fb86b7005a 0x15ac0fa85930bf2 0x4400780130556)) (q (w 0x25c057400f801a 0x3e0068001001e 0x10bc00dc3430bf1 0x16340238767077a) (w 0x40c1c8402382c6 0x17e42f9837f0e66 0x8c18085550a92 0x1dea011c0010022))) (q (q (w 0x8cc14b807301aa 0xf3409b83b10012 0xcd4374816b0552 0xed402e82c10662) (w 0xe9c16a855b0dce 0x4c185809706d2 0x8c18084df001e 0x9600680010022)) (q (w 0x9405783690f91 0x4006800f0046 0x17da000c5d70022 0x7c3d5400d8032) (w 0xc2a007c913010e 0x43c471800905ae 0x52008c0f30026 0x10bc10040158792))))) (q (q (q (q (w 0x17d435b803d0342 0x6d43d940198bca 0x4340db87ce803f 0x9141524023800a) (w 0x89c0f782a4804b 0x2013c483083e 0x60c00040298046 0xb604881768057)) (q (w 0x1714046802f0bf1 0x1ed4372402f8d76 0xc61e5874f0d8e 0x15d42fb81230229) (w 0xc6018842f02c6 0xdec2c980d90031 0xb9436f81f50772 0xc40da87e30ea6))) (q (q (w 0xc601580130796 0x17e2019c3710be1 0x10942fa4035884e 0xd41fa842f0502) (w 0x6d42f885cd119e 0x58c2ba858d0066 0x4c01580310d76 0x32018c00102fa)) (q (w 0x5dc02e81c1003e 0x4c00080310232 0x1c083802c8063 0x3f400f8032805b) (w 0xb40b185750056 0x7e00980010062 0x3f2015c8a10081 0x4c016c02b00b6)))) (q (q (q (w 0xae0c1802a8063 0x6c217836301f9 0x17142f985f90786 0xac00dc1630b1a) (w 0x7c09281830062 0xc7200fc0130002 0xb142f285f50342 0x4c00e83cb0766)) (q (w 0x36a00bc01f002e 0x5c35d83a7002a 0x164c471808101b2 0x4c00e81f50012) (w 0x2200bc001003e 0x7c00b811911c6 0xbbc01340178002 0x3141ae86e90ec2))) (q (q (w 0xc3c3c286bf0706 0x1022013c0070796 0x17d421785f701ea 0x1aec01a85e5002a) (w 0x7d42c68593004e 0x740bb805d02c6 0x7c0c18013020e 0x6200ac0170002)) (q (w 0xb8c08d82c5078e 0x1524009808d06fe 0x17cc0fa85930602 0x542f9802f002a) (w 0xd141d68648802b 0xc5419b835d05b2 0x4447180090d7e 0x40c18013021e)))))))) (q (q (q (q (w 0x46c11e83e28023 0xfd412e80d90aaa 0x17dc471830106fe 0x2c2f9800d0b9a) (w 0x10fc18c40179142 0x2c28187e10596 0x1944113400b8672 0x2a00cc0fb027a)) (q (w 0x2e0c1801706d2 0x642fb82f100f5 0x1d6402e80dd0332 0x2c11c885b020a) (w 0x40be81830026 0x5c16282f48017 0x20406c817d013e 0xc042a4800911c6))) (q (q (w 0x60c00a80110be6 0x260098001003e 0xd1414a81df0049 0x1d6413880dd0356) (w 0x1c11c885b020a 0x54008800b0012 0x1e0008013003e 0x1a004c3cb1229)) (q (w 0x3c016400b8052 0x1c0c180030026 0x17cc017800b0002 0x2401640038016) (w 0x42c0bb89130306 0x8c00d800c8013 0x42c48981770012 0x1c00281830006)))) (q (q (w 0x40c080010026 0x1603885cc8007 0xc0a281370041 0x142f940078002) (w 0x19a418085550586 0x40018145026e 0xe 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h29 h32 h55 h59 h80 h96 h112 h117 h125
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u93 := (R (R (R Z4050 u29 29) u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u53 := (R (R (R Z4074 u32 32) u96 96) u117 117)
  have u126 := (R u127 (R u125 (R u93 Z3154 93) 125) 127)
  have u121 := (R u127 (R u125 (R u93 Z3163 93) 125) 127)
  have u109 := (R u127 (R u125 (R u93 Z3166 93) 125) 127)
  have u45 := (R (R (R Z4069 u32 32) u96 96) u109 109)
  have u57 := (R (R (R Z4076 u32 32) u96 96) u121 121)
  have u62 := (R (R (R Z4078 u32 32) u96 96) u126 126)
  have u113 := (R (R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117) u121 121)
  have good : Claims4 f s2521447 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R Z1154 u55 55),(R u63 (R u45 Z2398 45) 63),Z4112⟩,⟨Z341,Z1423,(R (R Z2907 u119 119) u128 128),Z341⟩,⟨Z547,(R u98 Z1839 98),Z3495,Z547⟩,⟨(R u112 (R u80 Z810 80) 112),(R u57 (R u45 Z2083 45) 57),Z3832,(R u112 (R u80 Z810 80) 112)⟩⟩,⟨⟨(R u65 Z130 65),Z1215,Z2630,(R u65 Z130 65)⟩,⟨(R u80 Z399 80),(R u125 (R u93 Z1492 93) 125),(R Z3093 u59 59),(R u80 Z399 80)⟩,⟨Z569,(R u34 Z1917 34),Z3579,Z569⟩,⟨Z935,Z2170,Z3876,Z935⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1297 18),Z2679,(R u65 Z232 65)⟩,⟨(R u65 Z449 65),(R u98 Z1739 98),(R u63 Z3246 63),(R u65 Z449 65)⟩,⟨(R u45 Z633 45),(R Z1984 u55 55),Z3716,(R u45 Z633 45)⟩,⟨(R u82 Z998 82),Z2232,Z3919,(R u82 Z998 82)⟩⟩,⟨⟨Z308,(R Z1366 u59 59),Z2753,Z308⟩,⟨Z518,Z1792,Z3339,Z518⟩,⟨Z736,Z2041,Z3787,Z736⟩,⟨Z1076,(R u45 Z2294 45),Z3979,Z1076⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1161,(R u112 (R u80 Z2474 80) 112),Z4156⟩,⟨Z345,Z1430,(R (R (R u57 Z2934 57) u59 59) u61 61),Z345⟩,⟨Z554,(R u45 Z1854 45),Z3524,Z554⟩,⟨(R u112 (R u80 Z818 80) 112),(R (R (R Z2115 u97 97) u109 109) u121 121),Z3840,(R u112 (R u80 Z818 80) 112)⟩⟩,⟨⟨Z159,(R Z1234 u96 96),(R (R Z2644 u113 113) u123 123),Z159⟩,⟨(R u1 Z417 1),(R u62 Z1519 62),Z3117,(R u1 Z417 1)⟩,⟨(R Z590 u16 16),(R u98 Z1936 98),Z3632,(R Z590 u16 16)⟩,⟨Z951,(R Z2196 u59 59),Z3883,Z951⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1325 82),Z2690,(R u65 Z239 65)⟩,⟨Z486,Z1763,(R u63 Z3269 63),Z486⟩,⟨(R u93 Z652 93),Z1997,Z3722,(R u93 Z652 93)⟩,⟨(R u82 Z1010 82),(R u112 Z2254 112),Z3940,(R u82 Z1010 82)⟩⟩,⟨⟨Z317,Z1375,(R u62 Z2767 62),Z317⟩,⟨Z524,(R u34 Z1800 34),Z3399,Z524⟩,⟨(R Z747 u16 16),(R u112 Z2045 112),Z3800,(R Z747 u16 16)⟩,⟨(R u82 Z1103 82),(R (R u45 Z2302 45) u61 61),Z4039,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1179 u95 95) u119 119),(R u57 (R u53 Z2499 53) 57),(R u1 Z103 1)⟩,⟨Z349,(R Z1443 u96 96),(R u62 (R u57 Z2966 57) 62),Z349⟩,⟨Z558,(R u53 (R u45 Z1872 45) 53),Z3542,Z558⟩,⟨(R u82 Z906 82),(R u98 Z2145 98),Z3860,(R u82 Z906 82)⟩⟩,⟨⟨Z194,(R (R Z1256 u17 17) u29 29),Z2652,Z194⟩,⟨(R u1 Z424 1),(R (R Z1552 u96 96) u126 126),(R (R Z3122 u123 123) u128 128),(R u1 Z424 1)⟩,⟨(R u80 Z610 80),(R u98 Z1948 98),Z3644,(R u80 Z610 80)⟩,⟨Z962,Z2211,Z3897,Z962⟩⟩,⟨⟨Z281,(R u82 Z1332 82),(R Z2697 u114 114),Z281⟩,⟨(R Z506 u66 66),(R Z1768 u33 33),Z3323,(R Z506 u66 66)⟩,⟨Z671,(R (R Z2009 u111 111) u119 119),Z3737,Z671⟩,⟨(R u53 Z1027 53),Z2259,Z3955,(R u53 Z1027 53)⟩⟩,⟨⟨Z329,(R (R Z1390 u95 95) u123 123),Z2859,Z329⟩,⟨Z532,(R u34 Z1811 34),Z3458,Z532⟩,⟨(R u80 Z751 80),Z2053,Z3808,(R u80 Z751 80)⟩,⟨(R u82 Z1114 82),(R u62 (R u45 Z2337 45) 62),(R (R Z4067 u32 32) u96 96),(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1192,(R (R Z2615 u55 55) u59 59),(R u65 Z126 65)⟩,⟨(R Z377 u16 16),(R u125 (R u93 Z1482 93) 125),(R (R (R Z3012 u114 114) u121 121) u126 126),(R Z377 u16 16)⟩,⟨Z562,(R (R (R Z1904 u97 97) u109 109) u117 117),Z3574,Z562⟩,⟨Z917,(R u98 Z2158 98),Z3868,Z917⟩⟩,⟨⟨(R u1 Z211 1),(R u93 Z1273 93),Z2656,(R u1 Z211 1)⟩,⟨(R u65 Z441 65),(R (R Z1574 u29 29) u32 32),(R u62 (R Z3200 u61 61) 62),(R u65 Z441 65)⟩,⟨(R u45 Z622 45),Z1958,Z3683,(R u45 Z622 45)⟩,⟨(R Z967 u81 81),(R (R Z2221 u111 111) u123 123),Z3907,(R Z967 u81 81)⟩⟩,⟨⟨(R Z298 u66 66),Z1349,(R (R (R u53 Z2721 53) u55 55) u61 61),(R Z298 u66 66)⟩,⟨Z512,Z1780,Z3331,Z512⟩,⟨(R Z693 u16 16),Z2018,Z3756,(R Z693 u16 16)⟩,⟨Z1052,(R u112 Z2268 112),Z3969,Z1052⟩⟩,⟨⟨Z334,Z1398,(R Z2884 u55 55),Z334⟩,⟨Z543,(R u98 Z1828 98),Z3464,Z543⟩,⟨(R u80 Z804 80),Z2060,Z3828,(R u80 Z804 80)⟩,⟨Z1132,(R u112 Z2370 112),(R (R Z4077 u32 32) u96 96),Z1132⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1155 u55 55),(R u63 Z2399 63),Z4118⟩,⟨Z342,Z1424,(R (R Z2909 u119 119) u128 128),Z342⟩,⟨Z548,(R u98 Z1840 98),Z3496,Z548⟩,⟨(R u112 (R u80 Z812 80) 112),Z2094,Z3833,(R u112 (R u80 Z812 80) 112)⟩⟩,⟨⟨Z139,Z1218,(R (R (R Z2641 u113 113) u119 119) u123 123),Z139⟩,⟨Z402,(R u125 (R u93 Z1493 93) 125),(R Z3094 u59 59),Z402⟩,⟨Z574,(R u34 Z1922 34),Z3606,Z574⟩,⟨Z936,(R Z2191 u59 59),Z3880,Z936⟩⟩,⟨⟨(R u65 Z233 65),(R u82 Z1316 82),Z2680,(R u65 Z233 65)⟩,⟨(R u65 Z450 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R u65 Z450 65)⟩,⟨(R Z639 u29 29),Z1985,Z3718,(R Z639 u29 29)⟩,⟨(R u82 Z1000 82),Z2233,Z3923,(R u82 Z1000 82)⟩⟩,⟨⟨Z309,(R Z1367 u59 59),(R u62 (R u53 Z2755 53) 62),Z309⟩,⟨Z519,(R Z1794 u97 97),Z3341,Z519⟩,⟨Z738,(R u112 Z2042 112),Z3789,Z738⟩,⟨(R u18 Z1077 18),(R (R u45 Z2297 45) u61 61),(R (R Z4019 u32 32) u96 96),(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨Z88,Z1167,(R u112 (R u80 Z2476 80) 112),Z4163⟩,⟨Z346,Z1436,(R (R (R u57 Z2935 57) u59 59) u61 61),Z346⟩,⟨Z555,(R u53 (R u45 Z1860 45) 53),Z3536,Z555⟩,⟨(R u112 (R u80 Z821 80) 112),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3854,(R u112 (R u80 Z821 80) 112)⟩⟩,⟨⟨(R Z190 u66 66),Z1235,(R (R Z2645 u119 119) u123 123),(R Z190 u66 66)⟩,⟨(R u1 Z420 1),(R u62 Z1520 62),(R (R Z3118 u123 123) u128 128),(R u1 Z420 1)⟩,⟨(R u80 Z597 80),(R u98 Z1937 98),Z3633,(R u80 Z597 80)⟩,⟨Z952,Z2198,Z3884,Z952⟩⟩,⟨⟨Z244,(R u82 Z1328 82),Z2691,Z244⟩,⟨Z488,Z1764,Z3317,Z488⟩,⟨(R u93 Z656 93),(R (R Z2005 u111 111) u119 119),Z3724,(R u93 Z656 93)⟩,⟨(R u82 Z1011 82),(R u112 Z2255 112),Z3944,(R u82 Z1011 82)⟩⟩,⟨⟨Z318,Z1381,Z2795,Z318⟩,⟨Z525,(R u34 Z1801 34),Z3437,Z525⟩,⟨(R Z748 u16 16),(R u112 Z2046 112),Z3803,(R Z748 u16 16)⟩,⟨(R u82 Z1107 82),Z2329,Z4044,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1180 u95 95) u119 119),Z2594,(R u1 Z104 1)⟩,⟨Z353,(R Z1445 u96 96),(R u57 Z2968 57),Z353⟩,⟨Z559,Z1882,Z3543,Z559⟩,⟨(R u82 Z907 82),(R u98 Z2148 98),Z3861,(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u93 Z1262 93),Z2653,(R u1 Z205 1)⟩,⟨(R u1 Z426 1),(R u63 Z1571 63),(R u62 Z3194 62),(R u1 Z426 1)⟩,⟨Z611,(R u98 Z1949 98),Z3651,Z611⟩,⟨Z963,(R (R Z2217 u111 111) u123 123),Z3901,Z963⟩⟩,⟨⟨Z283,(R u82 Z1334 82),(R Z2699 u114 114),Z283⟩,⟨(R Z507 u66 66),(R Z1770 u33 33),Z3325,(R Z507 u66 66)⟩,⟨Z677,(R (R Z2010 u111 111) u119 119),Z3738,Z677⟩,⟨(R u53 Z1039 53),(R u112 Z2261 112),Z3957,(R u53 Z1039 53)⟩⟩,⟨⟨Z330,(R (R Z1392 u95 95) u123 123),(R Z2880 u55 55),Z330⟩,⟨Z539,(R u34 Z1813 34),Z3460,Z539⟩,⟨(R u80 Z752 80),(R u112 Z2054 112),Z3823,(R u80 Z752 80)⟩,⟨(R u82 Z1115 82),(R u45 Z2338 45),(R (R Z4068 u32 32) u96 96),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1211,(R (R Z2616 u55 55) u59 59),(R u65 Z127 65)⟩,⟨(R Z378 u16 16),(R u125 (R u93 Z1483 93) 125),(R (R (R Z3016 u114 114) u121 121) u126 126),(R Z378 u16 16)⟩,⟨Z563,(R u34 Z1906 34),Z3575,Z563⟩,⟨Z922,(R u98 Z2160 98),Z3873,Z922⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1285 u81 81) u121 121),(R Z2670 u50 50),(R u1 Z212 1)⟩,⟨(R u65 Z443 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u62 (R Z3201 u61 61) 62),(R u65 Z443 65)⟩,⟨(R u45 Z625 45),(R Z1979 u55 55),Z3684,(R u45 Z625 45)⟩,⟨(R Z969 u81 81),(R (R Z2222 u111 111) u123 123),Z3914,(R Z969 u81 81)⟩⟩,⟨⟨(R Z299 u66 66),(R Z1363 u59 59),(R (R (R u53 Z2722 53) u55 55) u61 61),(R Z299 u66 66)⟩,⟨Z513,Z1789,Z3333,Z513⟩,⟨Z722,Z2021,Z3763,Z722⟩,⟨(R u93 Z1057 93),Z2269,Z3970,(R u93 Z1057 93)⟩⟩,⟨⟨Z335,Z1402,Z2898,Z335⟩,⟨Z544,(R u98 Z1829 98),Z3465,Z544⟩,⟨(R u80 Z805 80),Z2064,Z3829,(R u80 Z805 80)⟩,⟨Z1141,(R (R Z2380 u109 109) u126 126),Z4103,Z1141⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1156,(R u63 Z2401 63),Z4120⟩,⟨Z343,Z1428,(R (R Z2910 u119 119) u128 128),Z343⟩,⟨Z550,(R u98 Z1841 98),Z3517,Z550⟩,⟨(R u80 Z814 80),(R (R (R Z2111 u97 97) u109 109) u121 121),Z3835,(R u80 Z814 80)⟩⟩,⟨⟨Z146,Z1224,(R (R (R Z2642 u113 113) u119 119) u123 123),Z146⟩,⟨Z406,(R (R u93 Z1494 93) u95 95),(R Z3096 u59 59),Z406⟩,⟨(R Z586 u16 16),(R u34 Z1924 34),Z3613,(R Z586 u16 16)⟩,⟨Z948,(R Z2193 u59 59),Z3881,Z948⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1319 82),Z2681,(R u65 Z237 65)⟩,⟨(R u65 Z452 65),Z1746,(R u63 (R u62 Z3265 62) 63),(R u65 Z452 65)⟩,⟨(R u93 Z647 93),Z1988,Z3719,(R u93 Z647 93)⟩,⟨(R u82 Z1007 82),(R u112 Z2250 112),(R (R Z3925 u32 32) u96 96),(R u82 Z1007 82)⟩⟩,⟨⟨Z310,Z1369,(R u62 (R u53 Z2761 53) 62),Z310⟩,⟨Z521,(R Z1795 u97 97),Z3392,Z521⟩,⟨Z741,Z2043,Z3791,Z741⟩,⟨(R u18 Z1081 18),(R (R u45 Z2299 45) u61 61),(R (R Z4035 u32 32) u96 96),(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1176 u95 95),(R u112 (R u80 Z2479 80) 112),(R u1 Z100 1)⟩,⟨Z347,Z1440,(R (R (R u57 Z2938 57) u59 59) u61 61),Z347⟩,⟨Z556,(R u53 (R u45 Z1866 45) 53),Z3539,Z556⟩,⟨(R (R u80 Z824 80) u96 96),(R u34 Z2122 34),Z3858,(R (R u80 Z824 80) u96 96)⟩⟩,⟨⟨(R Z191 u66 66),(R u57 Z1239 57),(R (R (R Z2646 u113 113) u119 119) u123 123),(R Z191 u66 66)⟩,⟨(R u1 Z421 1),(R u93 Z1532 93),(R (R Z3119 u123 123) u128 128),(R u1 Z421 1)⟩,⟨(R u80 Z598 80),(R u98 Z1942 98),Z3635,(R u80 Z598 80)⟩,⟨Z960,Z2200,Z3885,Z960⟩⟩,⟨⟨Z276,(R u82 Z1329 82),Z2693,Z276⟩,⟨Z491,Z1765,Z3319,Z491⟩,⟨(R u93 Z658 93),(R Z2006 u111 111),Z3733,(R u93 Z658 93)⟩,⟨(R u82 Z1012 82),(R u112 Z2256 112),(R (R Z3946 u32 32) u96 96),(R u82 Z1012 82)⟩⟩,⟨⟨Z320,(R Z1388 u95 95),(R (R (R Z2801 u114 114) u117 117) u126 126),Z320⟩,⟨Z529,(R u34 Z1802 34),Z3439,Z529⟩,⟨(R Z749 u16 16),Z2047,Z3805,(R Z749 u16 16)⟩,⟨(R u82 Z1109 82),(R u62 (R u45 Z2335 45) 62),Z4046,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z1181 u95 95) u119 119),Z2597,(R u65 Z118 65)⟩,⟨Z357,(R Z1446 u96 96),(R u62 (R u57 Z2972 57) 62),Z357⟩,⟨Z560,(R (R (R Z1899 u97 97) u109 109) u117 117),Z3559,Z560⟩,⟨(R u82 Z910 82),(R u98 Z2151 98),Z3863,(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1264,Z2654,(R u1 Z206 1)⟩,⟨(R u65 Z434 65),(R u63 Z1572 63),(R u62 (R Z3198 u61 61) 62),(R u65 Z434 65)⟩,⟨Z615,(R u98 Z1950 98),Z3680,Z615⟩,⟨(R Z964 u81 81),(R Z2218 u111 111),(R (R Z3903 u32 32) u96 96),(R Z964 u81 81)⟩⟩,⟨⟨(R Z294 u66 66),Z1337,(R u53 Z2706 53),(R Z294 u66 66)⟩,⟨(R Z509 u66 66),Z1777,Z3327,(R Z509 u66 66)⟩,⟨Z680,Z2011,Z3739,Z680⟩,⟨(R (R Z1044 u17 17) u29 29),Z2265,Z3964,(R (R Z1044 u17 17) u29 29)⟩⟩,⟨⟨Z331,(R (R Z1393 u95 95) u123 123),(R Z2881 u55 55),Z331⟩,⟨Z541,(R u98 Z1826 98),Z3462,Z541⟩,⟨(R u80 Z755 80),Z2056,Z3826,(R u80 Z755 80)⟩,⟨(R u82 Z1120 82),(R u62 (R u45 Z2339 45) 62),(R (R Z4073 u32 32) u96 96),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1212,(R (R Z2619 u55 55) u59 59),(R u65 Z128 65)⟩,⟨(R u80 Z384 80),(R u93 Z1490 93),Z3071,(R u80 Z384 80)⟩,⟨Z564,(R u34 Z1910 34),Z3577,Z564⟩,⟨Z924,(R u98 Z2163 98),Z3874,Z924⟩⟩,⟨⟨(R u65 Z226 65),Z1288,(R Z2673 u50 50),(R u65 Z226 65)⟩,⟨(R u65 Z446 65),(R u98 Z1735 98),(R u63 Z3235 63),(R u65 Z446 65)⟩,⟨(R u45 Z627 45),(R Z1982 u55 55),Z3686,(R u45 Z627 45)⟩,⟨(R u18 Z983 18),Z2223,Z3916,(R u18 Z983 18)⟩⟩,⟨⟨Z300,(R Z1364 u59 59),(R (R (R u53 Z2724 53) u55 55) u61 61),Z300⟩,⟨Z516,Z1790,Z3335,Z516⟩,⟨Z724,(R u112 Z2039 112),Z3784,Z724⟩,⟨(R u93 Z1063 93),Z2273,Z3975,(R u93 Z1063 93)⟩⟩,⟨⟨Z336,Z1403,Z2904,Z336⟩,⟨Z545,(R u98 Z1836 98),Z3467,Z545⟩,⟨(R u112 (R u80 Z807 80) 112),(R u57 (R u45 Z2070 45) 57),Z3830,(R u112 (R u80 Z807 80) 112)⟩,⟨(R Z1151 u55 55),(R u63 (R u45 Z2394 45) 63),Z4108,(R Z1151 u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1158,(R u63 Z2402 63),Z4154⟩,⟨Z344,Z1429,(R (R (R u57 Z2933 57) u59 59) u61 61),Z344⟩,⟨Z551,Z1852,Z3521,Z551⟩,⟨(R u112 (R u80 Z816 80) 112),(R (R Z2112 u97 97) u109 109),Z3837,(R u112 (R u80 Z816 80) 112)⟩⟩,⟨⟨Z158,(R Z1229 u96 96),(R (R Z2643 u113 113) u119 119),Z158⟩,⟨(R u1 Z414 1),Z1500,Z3111,(R u1 Z414 1)⟩,⟨(R Z588 u16 16),(R u98 Z1932 98),Z3620,(R Z588 u16 16)⟩,⟨Z950,(R Z2195 u59 59),Z3882,Z950⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1323 82),Z2682,(R u65 Z238 65)⟩,⟨Z455,Z1751,(R u63 (R u62 Z3266 62) 63),Z455⟩,⟨(R u93 Z650 93),Z1991,Z3721,(R u93 Z650 93)⟩,⟨(R u82 Z1009 82),Z2252,Z3929,(R u82 Z1009 82)⟩⟩,⟨⟨Z315,Z1370,(R u62 (R u53 Z2762 53) 62),Z315⟩,⟨Z522,(R Z1796 u97 97),Z3397,Z522⟩,⟨(R Z746 u16 16),Z2044,Z3799,(R Z746 u16 16)⟩,⟨(R u18 Z1083 18),(R (R u45 Z2300 45) u61 61),Z4038,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1177 u95 95) u119 119),(R (R u112 (R Z2482 u111 111) 112) u128 128),(R u1 Z101 1)⟩,⟨Z348,(R Z1441 u96 96),Z2965,Z348⟩,⟨Z557,(R u45 Z1867 45),Z3540,Z557⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2125 34),Z3859,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R Z193 u66 66),(R u57 Z1251 57),Z2647,(R Z193 u66 66)⟩,⟨(R u1 Z423 1),(R u93 Z1534 93),(R (R Z3120 u123 123) u128 128),(R u1 Z423 1)⟩,⟨(R u80 Z604 80),(R u98 Z1943 98),Z3641,(R u80 Z604 80)⟩,⟨Z961,Z2205,Z3886,Z961⟩⟩,⟨⟨Z277,(R u82 Z1331 82),(R Z2696 u114 114),Z277⟩,⟨Z497,Z1766,Z3321,Z497⟩,⟨(R Z666 u109 109),(R (R Z2008 u111 111) u119 119),Z3735,(R Z666 u109 109)⟩,⟨Z1023,Z2257,Z3950,Z1023⟩⟩,⟨⟨Z328,(R (R Z1389 u95 95) u123 123),(R (R (R Z2804 u114 114) u117 117) u126 126),Z328⟩,⟨Z531,(R u34 Z1803 34),Z3445,Z531⟩,⟨Z750,(R u112 Z2051 112),Z3806,Z750⟩,⟨(R u82 Z1113 82),(R u45 Z2336 45),Z4048,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1182,Z2604,(R u65 Z125 65)⟩,⟨(R Z375 u16 16),(R u125 (R u93 Z1480 93) 125),Z3007,(R Z375 u16 16)⟩,⟨Z561,(R (R (R Z1903 u97 97) u109 109) u117 117),Z3572,Z561⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2157 98),Z3866,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u1 Z207 1),(R u93 Z1267 93),Z2655,(R u1 Z207 1)⟩,⟨(R u65 Z440 65),(R u63 Z1573 63),(R u62 (R Z3199 u61 61) 62),(R u65 Z440 65)⟩,⟨Z618,Z1955,Z3682,Z618⟩,⟨(R Z966 u81 81),(R (R Z2219 u111 111) u123 123),Z3906,(R Z966 u81 81)⟩⟩,⟨⟨(R Z296 u66 66),Z1341,(R u53 Z2707 53),(R Z296 u66 66)⟩,⟨(R Z511 u66 66),Z1778,Z3328,(R Z511 u66 66)⟩,⟨Z681,Z2015,Z3741,Z681⟩,⟨(R u93 Z1051 93),(R u112 Z2266 112),(R (R Z3966 u32 32) u96 96),(R u93 Z1051 93)⟩⟩,⟨⟨Z333,Z1394,(R Z2883 u55 55),Z333⟩,⟨Z542,(R u98 Z1827 98),Z3463,Z542⟩,⟨(R (R Z776 u95 95) u111 111),(R u112 Z2057 112),Z3827,(R (R Z776 u95 95) u111 111)⟩,⟨Z1129,(R u112 Z2368 112),(R (R Z4075 u32 32) u96 96),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1214,(R (R Z2620 u55 55) u59 59),(R u65 Z129 65)⟩,⟨(R u80 Z387 80),(R u125 (R u93 Z1491 93) 125),(R Z3092 u59 59),(R u80 Z387 80)⟩,⟨Z565,(R u34 Z1916 34),Z3578,Z565⟩,⟨Z926,Z2166,Z3875,Z926⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1293 18),Z2678,(R u65 Z231 65)⟩,⟨(R u65 Z447 65),(R u98 Z1736 98),(R u63 Z3236 63),(R u65 Z447 65)⟩,⟨(R u45 Z631 45),(R Z1983 u55 55),Z3688,(R u45 Z631 45)⟩,⟨(R u82 Z997 82),Z2227,Z3918,(R u82 Z997 82)⟩⟩,⟨⟨Z307,(R Z1365 u59 59),(R (R (R u53 Z2726 53) u55 55) u61 61),Z307⟩,⟨Z517,Z1791,Z3337,Z517⟩,⟨Z735,Z2040,Z3786,Z735⟩,⟨(R (R Z1072 u81 81) u117 117),(R u45 Z2277 45),Z3977,(R (R Z1072 u81 81) u117 117)⟩⟩,⟨⟨Z340,Z1404,(R (R Z2906 u119 119) u128 128),Z340⟩,⟨Z546,(R u98 Z1837 98),Z3488,Z546⟩,⟨(R u80 Z808 80),(R u57 (R u45 Z2076 45) 57),Z3831,(R u80 Z808 80)⟩,⟨(R Z1152 u55 55),(R u63 (R u45 Z2396 45) 63),Z4110,(R Z1152 u55 55)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
