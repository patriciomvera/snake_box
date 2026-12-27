import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s2574723 : Store4 := (node (node (node (node (node (lf 90119) (lf 105564995944616) (lf 139103322218701) (lf 138548666662936)) (node (lf 10035389090457605750792) (lf 33539064504349) (lf 2007157) (lf 15033172014)) (node (lf 102815008776331) (lf 5436416071) (lf 3211559) (lf 15033172046)) (node (lf 1026919682631073954) (lf 7852466261) (lf 3359083) (lf 1026919682631073954))) (node (node (lf 2617368583) (lf 3825639475) (lf 15101305049) (lf 10940039198)) (node (lf 15944596496403) (lf 103916399599773) (lf 1999080) (lf 15369420854)) (node (lf 8117414155484147122316) (lf 58829979607051) (lf 3473723) (lf 14630559834)) (node (lf 15637749927) (lf 5839151127) (lf 3342709) (lf 15637749927))) (node (node (lf 5033287691) (lf 3691405335) (lf 1908903) (lf 138549069316126)) (node (lf 100615985488019) (lf 175926223011896) (lf 3162371) (lf 133053390143546)) (node (lf 15100797081) (lf 14832738445) (lf 3162443) (lf 16912449637)) (node (lf 3288702989) (lf 1794139) (lf 86871082516496) (lf 3288702989))) (node (node (lf 25840603766799) (lf 1414163272303001626) (lf 68727060930637) (lf 868387)) (node (lf 32437539397643) (lf 630857) (lf 3375389) (lf 1597526)) (node (lf 1008911880251736216) (lf 62127843418129) (lf 3244381) (lf 1008911880251736216)) (node (lf 1360113478899384334) (lf 68725718605853) (lf 10939990040) (lf 1360113478899384334)))) (node (node (node (lf 1138823) (lf 1466419) (lf 139103053652125) (lf 102265050841116)) (node (lf 1543675923) (lf 35738221977629) (lf 16443662549) (lf 917550)) (node (lf 120409073868939) (lf 7047094345) (lf 3326251) (lf 917582)) (node (lf 10846928731713944436742) (lf 14564368595) (lf 3539307) (lf 10846928731713944436742))) (node (node (lf 10134610055) (lf 3825639445) (lf 13060808269526108487714) (lf 105563719991326)) (node (lf 17044108140563) (lf 139101174472885) (lf 2072701) (lf 138550679928886)) (node (lf 157232243359766) (lf 120410282221707) (lf 3350935) (lf 138553095848026)) (node (lf 58827831877675) (lf 53332287348821) (lf 3449251) (lf 58827831877675))) (node (node (lf 11476770955) (lf 12282380454) (lf 1621353596925313064) (lf 12482723875)) (node (lf 1253401) (lf 1597507) (lf 3350935) (lf 12885540928)) (node (lf 10537345169) (lf 1504246261309063182) (lf 3359055) (lf 16912449642)) (node (lf 11879686315) (lf 1558295504352788506) (lf 105562780467216) (lf 11879686315))) (node (node (lf 43432789794827) (lf 103916399648923) (lf 1657386792527921232) (lf 16241279011)) (node (lf 32437673615371) (lf 1679555) (lf 3408159) (lf 1597541)) (node (lf 417827) (lf 101553310987325458780586000) (lf 3473761) (lf 417827)) (node (lf 62125695688749) (lf 105180088500219139439820828) (lf 105563317338136) (lf 62125695688749)))) (node (node (node (lf 1204363) (lf 133602945179827) (lf 9298167940976408625308) (lf 10469687324)) (node (lf 5570256915) (lf 68723839311901) (lf 16980549813) (lf 105565330604086)) (node (lf 51129237069837) (lf 14564335817) (lf 3506479) (lf 15033172054)) (node (lf 3288670247) (lf 16443449557) (lf 3375473) (lf 3288670247))) (node (node (lf 1122313) (lf 12148170901) (lf 893029) (lf 10603905054)) (node (lf 47832447000599) (lf 139100905971869) (lf 1711436585126035516) (lf 12482887738)) (node (lf 10671579287) (lf 5436448781) (lf 3506497) (lf 133055940280416)) (node (lf 90067113590792198824411146) (lf 53332287332377) (lf 3391869) (lf 90067113590792198824411146))) (node (node (lf 13624500363) (lf 100617260679318) (lf 1630362445917470794) (lf 1597603)) (node (lf 14563877015) (lf 811075) (lf 3547567) (lf 15369502784)) (node (lf 15100780689) (lf 53331750412365) (lf 3539279) (lf 15100780689)) (node (lf 12685025453) (lf 120960977551514) (lf 119856431841296) (lf 12685025453))) (node (node (lf 43433863536647) (lf 103366643826842) (lf 1990771) (lf 12214255662)) (node (lf 120407194837147) (lf 1745101) (lf 3522847) (lf 917571)) (node (lf 1466531) (lf 1728595) (lf 3162467) (lf 1466531)) (node (lf 35737416622097) (lf 123709890977949) (lf 10201251864) (lf 35737416622097)))) (node (node (node (lf 1597587) (lf 133602945163411) (lf 193520556802136) (lf 10469900316)) (node (lf 14161207443) (lf 106115557187741) (lf 712759) (lf 12214517814)) (node (lf 10478164998020038606860) (lf 1663051) (lf 3522871) (lf 917590)) (node (lf 7046832169) (lf 5973401683) (lf 3506545) (lf 7046832169))) (node (node (lf 1138699) (lf 3825655859) (lf 1941733) (lf 15369224222)) (node (lf 47832447049751) (lf 9298010295745849426076) (lf 139104597409980) (lf 12483076154)) (node (lf 12953313437) (lf 15906480331) (lf 3195205) (lf 917605)) (node (lf 1417261) (lf 15101272265) (lf 3539325) (lf 1417261))) (node (node (lf 95118293049483) (lf 35737953443865) (lf 1941613) (lf 1335382)) (node (lf 17044376608779) (lf 1859779) (lf 3457297) (lf 138551351017536)) (node (lf 15101075609) (lf 62128917192783) (lf 3391835) (lf 15101075609)) (node (lf 8707709976289488486540) (lf 68725987057755) (lf 133050571571216) (lf 8707709976289488486540))) (node (node (lf 87420906365063) (lf 35738222026805) (lf 134156727894226) (lf 1597486)) (node (lf 120407060603019) (lf 47834058006599) (lf 3260709) (lf 16912449603)) (node (lf 1417385) (lf 981901281160872082) (lf 3178857) (lf 1417385)) (node (lf 62126769446953) (lf 121510733389981) (lf 15369175064) (lf 62126769446953))))) (node (node (node (node (lf 155655) (lf 97318323159184) (lf 123709890863261) (lf 86871887822876)) (node (lf 10035389090457605734408) (lf 68723570860085) (lf 68727329415253) (lf 827438)) (node (lf 120407194820747) (lf 5973286983) (lf 3309863) (lf 827470)) (node (lf 1368103) (lf 5973385237) (lf 3391851) (lf 1368103))) (node (node (lf 4764852231) (lf 4094074931) (lf 15101305041) (lf 10603577374)) (node (lf 46731190542357) (lf 139100906021037) (lf 1999064) (lf 12214681654)) (node (lf 1302559) (lf 99739700883462732043010058) (lf 3506491) (lf 14630600794)) (node (lf 15637815465) (lf 5839052823) (lf 3211639) (lf 15637815465))) (node (node (lf 2885902347) (lf 3691307031) (lf 1859751) (lf 376867)) (node (lf 100615985488007) (lf 175926223011888) (lf 3187075) (lf 138550948364346)) (node (lf 12953313425) (lf 44535523139655) (lf 3195211) (lf 16913309820)) (node (lf 7315267629) (lf 1558296054712647754) (lf 9664053264) (lf 7315267629))) (node (node (lf 43432789811215) (lf 1414163272302936090) (lf 110016824868412175078228012) (lf 1335402)) (node (lf 50031738724379) (lf 696393) (lf 3391773) (lf 14630469699)) (node (lf 1008911880117485712) (lf 62128917192777) (lf 3318163) (lf 1008911880117485712)) (node (lf 1360112928808026126) (lf 68725987057749) (lf 10200924184) (lf 1360112928808026126)))) (node (node (node (lf 1204359) (lf 92487031301390908245950482) (lf 8265136760400524181660) (lf 105563585773596)) (node (lf 1812127763) (lf 68723839311925) (lf 16443662517) (lf 16241279022)) (node (lf 6862900449933387776138) (lf 7047159881) (lf 3359023) (lf 16241279054)) (node (lf 100616656707719) (lf 14832804051) (lf 3244397) (lf 100616656707719))) (node (node (lf 11208351879) (lf 7852204085) (lf 1089996469384528034) (lf 10603749406)) (node (lf 17044108140551) (lf 106115557073053) (lf 1711436585663037532) (lf 105565599039546)) (node (lf 157232243359758) (lf 112163810721930) (lf 3375425) (lf 15033213024)) (node (lf 32438747488267) (lf 48934106603545) (lf 3187075) (lf 32438747488267))) (node (node (lf 11476787339) (lf 12282380438) (lf 1908937) (lf 12483584058)) (node (lf 10330573028832560988180) (lf 581699) (lf 3416479) (lf 12885606464)) (node (lf 12953297049) (lf 1504246261309030414) (lf 3408207) (lf 16241279088)) (node (lf 12684992683) (lf 120410684874907) (lf 9664225296) (lf 12684992683))) (node (node (lf 43433863536651) (lf 103916399583387) (lf 1657386792527921200) (lf 16241680498)) (node (lf 50029859659787) (lf 1679561) (lf 3440927) (lf 1876163)) (node (lf 811043) (lf 123709085556881) (lf 3490145) (lf 811043)) (node (lf 35737416622121) (lf 123709890978005) (lf 10201096216) (lf 35737416622121)))) (node (node (node (lf 1335435) (lf 133603213615283) (lf 1843297) (lf 119857237147676)) (node (lf 5570453523) (lf 95509714830349899516968988) (lf 9298262528114529304756) (lf 12214362166)) (node (lf 51131384569869) (lf 15638077641) (lf 3522863) (lf 827478)) (node (lf 3825541159) (lf 14564368533) (lf 3408241) (lf 3825541159))) (node (node (lf 13745036271623) (lf 16443154611) (lf 958565) (lf 119857371365406)) (node (lf 47830836371475) (lf 139100905906333) (lf 139104664527069) (lf 12482953274)) (node (lf 87421510402190) (lf 7315628109) (lf 3522881) (lf 138553498501216)) (node (lf 90068884532266470469812234) (lf 53332287234073) (lf 3416479) (lf 90068884532266470469812234))) (node (node (lf 1155085) (lf 35737953558569) (lf 1630362445917470762) (lf 639011)) (node (lf 14563877013) (lf 1630403) (lf 3383707) (lf 12885770304)) (node (lf 15101075613) (lf 62127843434573) (lf 3293521) (lf 15101075613)) (node (lf 15906250925) (lf 120410617757850) (lf 123154966773776) (lf 15906250925))) (node (node (lf 43433863667727) (lf 103366643761306) (lf 7852679219) (lf 12482723886)) (node (lf 102814874558611) (lf 1876181) (lf 3178789) (lf 1597552)) (node (lf 1859747) (lf 50033618231379) (lf 3195235) (lf 1859747)) (node (lf 62126769446959) (lf 139103053766869) (lf 119856968712216) (lf 62126769446959)))) (node (node (node (lf 873787397950750854) (lf 133603213598867) (lf 193520556802128) (lf 133051376877596)) (node (lf 12013756563) (lf 139101174472891) (lf 205616325509174) (lf 119858981978166)) (node (lf 12684861595) (lf 58829174317131) (lf 3211577) (lf 16241279062)) (node (lf 7046897705) (lf 5973401671) (lf 3539313) (lf 7046897705))) (node (node (lf 1006739467) (lf 3825655847) (lf 2007269) (lf 10604068894)) (node (lf 100615582834835) (lf 9298023808193998979228) (lf 139104597278908) (lf 15369453626)) (node (lf 15100797085) (lf 14832771277) (lf 3227973) (lf 1876080)) (node (lf 4094009387) (lf 15101272217) (lf 3383707) (lf 4094009387))) (node (node (lf 112711552966797) (lf 11511025036863824265240) (lf 68727060930667) (lf 14630469667)) (node (lf 32437673631771) (lf 598083) (lf 3490065) (lf 639043)) (node (lf 15101075601) (lf 53331750412305) (lf 3473755) (lf 15101075601)) (node (lf 1360113478899417126) (lf 53332555816989) (lf 138548129792016) (lf 1360113478899417126))) (node (node (lf 79174434898054) (lf 35738222026797) (lf 134156727894194) (lf 639022)) (node (lf 120409073885339) (lf 47834057990151) (lf 3309861) (lf 16913031292)) (node (lf 1482921) (lf 1089987672217763986) (lf 3211625) (lf 1482921)) (node (lf 62126769446929) (lf 139103053766813) (lf 10201415704) (lf 62126769446929))))) (node (node (node (node (lf 548871) (lf 105564995944592) (lf 139103322218653) (lf 10469359644)) (node (lf 7674638247921714299016) (lf 68723570860077) (lf 13724904574675183108148) (lf 1876014)) (node (lf 120409073901723) (lf 4899528713) (lf 3162411) (lf 1876046)) (node (lf 30239724216359) (lf 7852499029) (lf 3457387) (lf 30239724216359))) (node (node (lf 2617434119) (lf 7852171315) (lf 123709823844560) (lf 100066161770526)) (node (lf 954862087250813074) (lf 139100906021021) (lf 16376463576) (lf 12214730806)) (node (lf 17044242358287) (lf 99740291179273090748661770) (lf 3522875) (lf 14630649946)) (node (lf 1400875) (lf 12617969311018801217558) (lf 3252619) (lf 1400875))) (node (node (lf 5033385995) (lf 11437233557518980268054) (lf 127558517047462) (lf 1335342)) (node (lf 711652314142883974) (lf 175926222979120) (lf 3293443) (lf 12885450816)) (node (lf 15100797073) (lf 44535523139599) (lf 3244363) (lf 917610)) (node (lf 7315365933) (lf 1558296054712647706) (lf 100065222246416) (lf 7315365933))) (node (node (lf 43433863553039) (lf 1414162721943142426) (lf 139104127393965) (lf 917539)) (node (lf 32437673615379) (lf 11953940565911115726914) (lf 3490077) (lf 15033172035)) (node (lf 319523) (lf 62127843385361) (lf 3375457) (lf 319523)) (node (lf 1450033) (lf 68725987057741) (lf 100065759117336) (lf 1450033)))) (node (node (node (lf 1335431) (lf 102816619602099) (lf 9298167940976811344028) (lf 10469531676)) (node (lf 3422740499) (lf 35738221912093) (lf 139104664576181) (lf 16912449582)) (node (lf 8043492070650799079562) (lf 7047028745) (lf 3408175) (lf 16912449614)) (node (lf 12282306727) (lf 16443416787) (lf 3342701) (lf 12282306727))) (node (node (lf 11208417415) (lf 7852236853) (lf 827491) (lf 13087522846)) (node (lf 30238650343447) (lf 139101174472877) (lf 1711436585663037500) (lf 12482797626)) (node (lf 157232243326990) (lf 1679437) (lf 3408193) (lf 15033253984)) (node (lf 58827831894059) (lf 53332287348809) (lf 3219847) (lf 58827831894059))) (node (node (lf 11476885643) (lf 100617260679318) (lf 1908905) (lf 12886237248)) (node (lf 10330573028832560988168) (lf 614467) (lf 3482023) (lf 119859653066816)) (node (lf 15100780697) (lf 1504245711217672206) (lf 3457359) (lf 16912449648)) (node (lf 11611234445) (lf 120960977617098) (lf 9664315408) (lf 11611234445))) (node (node (lf 25840603750407) (lf 102816351084699) (lf 1657386792527724592) (lf 16912449571)) (node (lf 50031738740763) (lf 1745097) (lf 3473695) (lf 868419)) (node (lf 1368227) (lf 123709085524113) (lf 3514795) (lf 1368227)) (node (lf 26941189333009) (lf 123709890977997) (lf 13087473688) (lf 26941189333009)))) (node (node (node (lf 1597579) (lf 102816619585683) (lf 53332555800657) (lf 123155772080156)) (node (lf 10403111059) (lf 106115557187765) (lf 942167) (lf 13087719478)) (node (lf 10478020865789331144716) (lf 15638143177) (lf 3162419) (lf 1876054)) (node (lf 7046766631) (lf 16443482325) (lf 3457393) (lf 7046766631))) (node (node (lf 40133852274697) (lf 16443220149) (lf 1876195) (lf 123155906297886)) (node (lf 30238650327047) (lf 9298023808194401697948) (lf 139104664395965) (lf 119859250413626)) (node (lf 10671595673) (lf 14027432139) (lf 3547567) (lf 868453)) (node (lf 102815948431499) (lf 15101272277) (lf 3473789) (lf 102815948431499))) (node (node (lf 9887797121270329483274) (lf 35737953558553) (lf 1630362445917274154) (lf 1335374)) (node (lf 1269787) (lf 1663171) (lf 3293453) (lf 12885819456)) (node (lf 12953264273) (lf 53331750412361) (lf 3424599) (lf 12953264273)) (node (lf 12684992653) (lf 1810525) (lf 9664544784) (lf 12684992653))) (node (node (lf 81605370651179753903570950) (lf 102816283967642) (lf 134706483716275) (lf 12885426222)) (node (lf 120407060603027) (lf 1026937276964864194) (lf 3195173) (lf 16241279043)) (node (lf 368681) (lf 133605361361107) (lf 3309923) (lf 368681)) (node (lf 62125695688721) (lf 121510733455517) (lf 123155503644696) (lf 62125695688721)))) (node (node (node (lf 1105927) (lf 6863008549520194945170) (lf 193520556769360) (lf 138548935098396)) (node (lf 14161240211) (lf 103916399665309) (lf 16443580633) (lf 123157516910646)) (node (lf 14832345243) (lf 58829979639883) (lf 3359035) (lf 16912449622)) (node (lf 7046766601) (lf 5973401623) (lf 3277173) (lf 7046766601))) (node (node (lf 1812062219) (lf 3825655831) (lf 1908963) (lf 10604118046)) (node (lf 100615985504407) (lf 1581121) (lf 139104060407996) (lf 12483117114)) (node (lf 10671562897) (lf 15906513101) (lf 3293509) (lf 16241279077)) (node (lf 7315234859) (lf 14564270233) (lf 83572547584016) (lf 7315234859))) (node (node (lf 1171471) (lf 1531963) (lf 62129722712141) (lf 15033720928)) (node (lf 50029859676187) (lf 630851) (lf 3522833) (lf 1597518)) (node (lf 864778000343957648) (lf 62127843434513) (lf 3490139) (lf 864778000343957648)) (node (lf 11142049619144025096206) (lf 68725718605909) (lf 85772107743256) (lf 11142049619144025096206))) (node (node (lf 1187857) (lf 35738222026781) (lf 134156727763122) (lf 704558)) (node (lf 102815008776339) (lf 109964519030918) (lf 3326245) (lf 704590)) (node (lf 1482925) (lf 1744981) (lf 3309929) (lf 1482925)) (node (lf 106114751766673) (lf 139103322218709) (lf 10201464856) (lf 106114751766673))))) (node (node (node (node (lf 9518817198302440800262) (lf 105564995911824) (lf 139103053717661) (lf 100066027552796)) (node (lf 1204243) (lf 68723570860061) (lf 16980549875) (lf 868398)) (node (lf 120409073868947) (lf 5973352521) (lf 3244331) (lf 868430)) (node (lf 30239724199943) (lf 7852433429) (lf 3506539) (lf 30239724199943))) (node (node (lf 10134560903) (lf 4094107701) (lf 1859683) (lf 102265185058846)) (node (lf 1237015) (lf 106115557138589) (lf 1900760) (lf 133053121708086)) (node (lf 1288046537603203086) (lf 99740291233316286277107722) (lf 3277117) (lf 133055537627226)) (node (lf 58827026571307) (lf 1777753) (lf 3342711) (lf 58827026571307))) (node (node (lf 10403029131) (lf 100617327796375) (lf 1908841) (lf 12214255651)) (node (lf 819738705199775878) (lf 12953551024) (lf 3326211) (lf 13087801408)) (node (lf 15101075615) (lf 1504246261309063238) (lf 3342667) (lf 16241279082)) (node (lf 7315234829) (lf 1558296054712582170) (lf 102264245534736) (lf 7315234829))) (node (node (lf 25840603750411) (lf 103916399648939) (lf 130307430383788) (lf 1335408)) (node (lf 50029859659795) (lf 1646787) (lf 3359007) (lf 15033983072)) (node (lf 352291) (lf 62128917192721) (lf 3408225) (lf 352291)) (node (lf 35737416622125) (lf 68725987057693) (lf 102264782405656) (lf 35737416622125)))) (node (node (node (lf 1597575) (lf 100617462112403) (lf 9298167940976811278492) (lf 10469621788)) (node (lf 3422773267) (lf 68723839311917) (lf 16980549845) (lf 102266795671606)) (node (lf 1286173) (lf 14564270279) (lf 3457327) (lf 14630469718)) (node (lf 12282290311) (lf 14832836821) (lf 3285391) (lf 12282290311))) (node (node (lf 13355901063) (lf 12685058227) (lf 860261) (lf 10603839518)) (node (lf 47830836387863) (lf 139101174472861) (lf 1711436585662906428) (lf 13087752250)) (node (lf 1288046537603203086) (lf 6241787981) (lf 3473729) (lf 15033303136)) (node (lf 58827831861259) (lf 53332287348761) (lf 3375485) (lf 58827831861259))) (node (node (lf 13624369291) (lf 12282282134) (lf 59930564976683) (lf 1335363)) (node (lf 10268893333) (lf 680003) (lf 3514795) (lf 123158187999296)) (node (lf 12953297041) (lf 1712209) (lf 3490127) (lf 138554706460786)) (node (lf 15906218155) (lf 120960977617050) (lf 9664380944) (lf 15906218155))) (node (node (lf 43432789794823) (lf 103366643826858) (lf 1657386792259289136) (lf 16912769148)) (node (lf 102815008792731) (lf 1876169) (lf 3490079) (lf 1597546)) (node (lf 1400995) (lf 114912656949392) (lf 3539297) (lf 1400995)) (node (lf 62125695688745) (lf 139103322218715) (lf 10201186328) (lf 62125695688745)))) (node (node (node (lf 1335443) (lf 133603213631667) (lf 1585320401323098192) (lf 10469851164)) (node (lf 12013723795) (lf 106115557187757) (lf 942135) (lf 12214452278)) (node (lf 10478164998020038606868) (lf 8560262142083443769480) (lf 3326259) (lf 868438)) (node (lf 3825606697) (lf 16443416725) (lf 3482023) (lf 3825606697))) (node (node (lf 900812294652502150) (lf 1499191) (lf 1908965) (lf 10604027934)) (node (lf 47830836371463) (lf 9298023808194401632412) (lf 139104597410012) (lf 123157785346106)) (node (lf 10671595665) (lf 14832738507) (lf 3178821) (lf 1876074)) (node (lf 94569476931722) (lf 14564368537) (lf 3506557) (lf 94569476931722))) (node (node (lf 9887797121271134789642) (lf 35737953542169) (lf 1630361895557480490) (lf 704547)) (node (lf 17044376608787) (lf 1728707) (lf 3293455) (lf 133053792796736)) (node (lf 15100747921) (lf 62127843434569) (lf 3359067) (lf 15100747921)) (node (lf 15906349229) (lf 53332555817037) (lf 9664593936) (lf 15906349229))) (node (node (lf 87420906365067) (lf 1548349) (lf 134706483585203) (lf 548910)) (node (lf 102814874558603) (lf 1630279) (lf 3227941) (lf 16241942642)) (node (lf 10773348927599370633250) (lf 133605361344659) (lf 3342691) (lf 10773348927599370633250)) (node (lf 62126769446957) (lf 139103053766861) (lf 10201374744) (lf 62126769446957)))) (node (node (node (lf 1543626759) (lf 8929061900174174208146) (lf 1585320401323098192) (lf 10603487262)) (node (lf 14161436819) (lf 139100906021045) (lf 16376463576) (lf 12214640694)) (node (lf 14832607389) (lf 58829174300683) (lf 3391803) (lf 123159932829786)) (node (lf 11879653543) (lf 5839151175) (lf 3309941) (lf 11879653543))) (node (node (lf 2885804043) (lf 3691405351) (lf 15638225063) (lf 133051511095326)) (node (lf 100615582834823) (lf 1441187618913452080) (lf 1139544861982818492) (lf 12483166266)) (node (lf 12953313433) (lf 15906611405) (lf 3342661) (lf 16242221170)) (node (lf 4094042157) (lf 1008925627771322520) (lf 85771570872336) (lf 4094042157))) (node (node (lf 43431850270727) (lf 1414163272303001642) (lf 68726792478765) (lf 1335397)) (node (lf 32437539397651) (lf 696387) (lf 3424537) (lf 704579)) (node (lf 1008893188419813520) (lf 62128917192781) (lf 3539291) (lf 1008893188419813520)) (node (lf 1360113478899417102) (lf 68725718605901) (lf 86871619387416) (lf 1360113478899417102))) (node (node (lf 10035389090457605750796) (lf 68723839311931) (lf 133605831098546) (lf 14630469678)) (node (lf 120407194820755) (lf 1646665) (lf 3162407) (lf 14630469710)) (node (lf 1876141) (lf 6241853525) (lf 3342697) (lf 1876141)) (node (lf 106114751733905) (lf 123709890928797) (lf 133051108442136) (lf 106114751733905))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d462e981f50d01 0x19d2231c43108c5 0x17223a9c1f503f6 0x1d563a985c303e6) (w 0x139a3abc359068d 0x1d6e29587598b76 0xb0a3aec5bb0a55 0x3b4094475f8eb6)) (q (w 0x1d8e04a82708ec3 0x14c2299c4d10a65 0x1d9627782c5099e 0x142a3b3c0ed0d6d) (w 0x1d642b247698b76 0x10743b6c12d0ed7 0x1dc63b5841c8edf 0x13ea28ec5bb0a39))) (q (q (w 0x1dce0bb853d0ac6 0x1dc4094477585ca 0x142e3ae850a8eef 0x13c23bcc5bb0b21) (w 0x15b426d44f189a2 0x1dee10b824a89b7 0xb123bec7690b21 0xf6c30c477f83e6)) (q (w 0x165c27647818e4a 0x9f430c47838a1e 0x1e1e1b3841c8f0b 0x77a3c4c0ed0255) (w 0x188c313878b835a 0x13cc2d585148f1b 0xafa28ac1770416 0x1e0c095478f84fe)))) (q (q (q (w 0x1e4e056812c8f23 0x97c3cac51d0a55 0x53436747978582 0xfbc36c47998296) (w 0x7823cdc6cd0d9e 0x13b43cec4cd0a1e 0x169429d479f825a 0xfa61f482e50ac2)) (q (w 0x4b22b0c48708f9 0x159a3adc2c30eb6 0x1e8620d85b10b66 0x1e8e37086590035) (w 0x14c43d2c56d0ad5 0x15323d4c41b0f4f 0x15b42a7454d8b2e 0x106a3d5c5110a9f))) (q (q (w 0x16cc29647ad8ed6 0x14c416147af8b62 0x155a3d8c56b099e 0x1ed62b287b38b76) (w 0x147a3dbc4cf0a45 0x1eee27487b98b66 0x16ba3dbc7b70ab9 0x1bec00d47bd8f66)) (q (w 0x193400d47bf8cde 0x1b9c00d464d8d8e 0x192c00d465d8cba 0xff417a464b8d5e) (w 0x125431843fd8802 0x143a3e1c63f0f83 0x1e74297450f899a 0x5400c810a8f3b))))) (q (q (q (q (w 0xb5416b83cc8f8b 0x1f2610482608f8f 0x1f2e21c843b096d 0x139a2aac5a90aa9) (w 0x13442cd44e78ef2 0x126434847cd88de 0x126431847cf8d96 0x134428947d18c4a)) (q (w 0x1f5624c86a88fa7 0x16c23ebc3f705e9 0x133c27747d98b66 0x6860d08180899f) (w 0x5dc28d85ad09e9 0x1c5432c818089df 0x1f6e29b82e48cb3 0x1f7621c843b0971))) (q (q (w 0x19be3a1866f0301 0x13260bb84c909f9 0x8a617282290ee5 0xeec27ec4870945) (w 0xb1c0e4826e8e87 0x122c0d04773852e 0x5b425184a70876 0x1f7e3b485648343)) (q (w 0x15241a547e183c2 0x1b5a269c56509a6 0x1cc23f1c6cb092a 0x1a723f2c711092a) (w 0x121c23d47e78932 0x1fae3ce82c28fd3 0x15943f6c5bb0a91 0x1fc62d985588fdf)))) (q (q (q (w 0x13b23f9c487093d 0x4b41a587f58a9a 0x1fe611782488fef 0x1fee13f827d0c39) (w 0x1ff630d827d0d81 0x1ffe30282910d19 0x96a3b2c7650259 0x19e400d44ef89de)) (q (w 0x195400d46458c8a 0x83413746558dba 0x10ec2504801852a 0x13342ca4803886e) (w 0x1ccc1f0871e900b 0x16ec2c048078c2a 0xa1c0d682628b77 0x202e07d815e9013))) (q (q (w 0x114c23587790b01 0x20362dd85ae8b03 0x1302407c52b0581 0x1c27988118b56) (w 0x142c161481382ee 0x1304003481583be 0x1f642c944c18986 0x205e24084ac8987)) (q (w 0x147c40cc5b30a19 0x20763ca82629037 0xf3a15cc2b9058d 0x1344292481f820a) (w 0x149628e85ae89a3 0x14ba2a4c7790a91 0x1f5a266c595099a 0x165c2c2477987e6)))))) (q (q (q (q (q (w 0x1f5e0d684548b0b 0xdea410c5b30b05 0x147c1314823871a 0x77a265c4cb04ee) (w 0x20642c1451f8efa 0xb5416b83d28b07 0x14dc2d585408efb 0x175a2a0c2e50646)) (q (w 0x7cc40cc68903e2 0x20663aa8818904b 0x11b2413c45b0961 0xfb417a482988b6) (w 0x20b6143860a9057 0x1aaa417c3b905e9 0xfac4154831835a 0x81c0bc820487d7))) (q (q (w 0x81e3e68512840b 0x144e2f685e10035 0xb9400388110a6d 0x28401a80330bc3) (w 0x28e06580cd0146 0x9d2065c21704a1 0xa5c13940cd842e 0x1c3c07186108f9b)) (q (w 0xbf618782fc9023 0x103a187c7b10831 0x1662206c40d05e2 0xe5423c440f8ada) (w 0x20ce1f784ba8f63 0x20d633880610b89 0x20de094876b0831 0x20e61e98337079d)))) (q (q (q (w 0x11fa41dc0af0251 0x83c125483d842e 0x20fe2d984e8841f 0x98a420c7bb0255) (w 0x36c41d88438f76 0x211e0eb84b6908b 0xf3c1e6804f0655 0x212614882c0809f)) (q (w 0x1142425c10504e1 0xe7420c484d88b6 0x156641f8558909f 0xf1a417c3b5105d) (w 0x9ba41fc31d01ba 0x4aa428c233046a 0x36c09448538ee2 0x215e1ec83c690ab))) (q (q (w 0xf1442cc7b50831 0x103e207856a90b7 0x128a2b5c21708f5 0x1fbc1a3485d8712) (w 0x1fd4096485f883a 0x159c20c48618692 0x18122d8c5b10b66 0x103c2344863854a)) (q (w 0x14fc17248658832 0x219e1f086048a7f 0x1462434c76b0251 0xa1c13045198a6a) (w 0x21b61d384a690d7 0x4aa437c3590835 0xe9c20c476b8ed6 0x21ce1ac846c90e3))))) (q (q (q (q (w 0x10723d0c7a10961 0x16562ca85970ad2 0x56c33a487588d2 0x16ac29b48778b86) (w 0x92a29bc2e50ae2 0x113425348798132 0x122c108847a90f7 0x14ee29d82e490fb)) (q (w 0x12aa42cc8590785 0x12da43fc4690986 0x3b41324881890e 0x51c3ff86749107) (w 0x4ec30248858276 0xd740a885c2910f 0x122c108847c9113 0x14f629e82e48423))) (q (q (w 0x19ca445c4cd0585 0x218e07680dd10c6 0x1572269c4d30839 0x4241e9455d8ada) (w 0xb043ae8556911b 0x1d761fe84b68aaf 0x922447c0630255 0x87a448c24b005a)) (q (w 0xb5c1bc421f82e2 0x124e21d849286f3 0x6da215c1730855 0xb5c1bd41b782de) (w 0x8760b8821c86f7 0xcaa21cc43908cd 0xaf440c42d585aa 0x119e16b88228657)))) (q (q (q (w 0xc9a169c2d305f9 0xb3419242fd859a 0xc8e1668322864b 0x11220d9c1670365) (w 0x10cc2424327885e 0x82e0b4820a8893 0x6220d8c1670361 0x5ac214418982ca)) (q (w 0x10a60b4851482d7 0x1a242c4c5000d 0x13cc0bb4007898e 0x131e27a8176898b) (w 0x5da279c4f702ed 0x13ec0bb44f589f2 0xb9629c82e482ef 0x126a27bc5a30935))) (q (q (w 0x16cc271449b8b4e 0x137e2d484de89c7 0x139226cc59709b1 0x14d426e44e58ada) (w 0x13e62d5857089bb 0x141227dc5ab09fd 0x16b42b944ff8b56 0x14562d685428a0b)) (q (w 0xb92263c5ad098d 0x169427942e58b5a 0x14d62d2853a89e7 0x135227ac58f09e9) (w 0x158c26b44d58ac6 0x14e62b1855289af 0x14f2242c5630909 0x14a4284453b8ac6))))))) (q (q (q (q (q (q (w 0x145e29485168a13 0x6a003c529000d 0x5cc00d416d82da 0x5be0b7801a82e7) (w 0x6a0b8c1710035 0x197c00d45298c9e 0x150e310801a8a7b 0x6a2a9c66b0035)) (q (w 0x198c00d45638cce 0x3600681808037 0x602009c0130301 0x19440c04017802e) (w 0x10b4168816a8303 0x10ae21a842a82d7 0x14a20b9c2d902e5 0x1ba429e45298592))) (q (q (w 0x60637581808a7b 0x154a2a1c62d0a85 0x1bcc2b145538dee 0x6e377801a8ac7) (w 0x21aa2b6c09f06f1 0x340b8457181c6 0x1340db45738026 0x9c40e581b68b1f)) (q (w 0x2742d1c2750b2f 0x133423645a58022 0x1d5413f85a78586 0x60c12745a98cea) (w 0x16b619483d08b57 0x170c2d9c0630cf5 0x4b442a860502a2 0xe2c3d84621815e)))) (q (q (q (w 0x11ec1c6847e8c9f 0x197e3fa812a8ca3 0x15641e44663869a 0x12ec0eb84388ccf) (w 0x1ba6406884c8cd7 0x4b405b80b3000d 0x1ec614784c88dd7 0x5ca40cc7ff0585)) (q (w 0x222a411c0c30182 0x1224251486b84fe 0x222e33c868505ea 0x222a449c3e1107d) (w 0x222e3428679105e 0x22561ae880508d9 0x12c42e187550b6a 0x12a40a38885028a))) (q (q (w 0x219e09d88670b6b 0x12c4031829110ed 0x1ecc27885af0256 0x188c06e883f0abe) (w 0x18141ea845b0b6a 0x1d4a2dac6890806 0x224c236860502a6 0x152c3f687f10b22)) (q (w 0x219c31180630692 0xdac2e1868908b6 0xc742da8425069e 0x16d633d86871116) (w 0x15da433c09906f1 0x2a443bc16b000e 0x4a4426806f00d2 0x156c27885850256))))) (q (q (q (q (w 0xf8406e883f0abe 0x18c4304885863a 0x181444481510b86 0x178c33e80af110a) (w 0x11c432186770776 0x2186343831d0d12 0x169a025c04b036d 0x1d54148888586ba)) (q (w 0x51c0a286750b86 0x1a1c344845b1113 0x224e2da88610c46 0x221a44bc4c30959) (w 0x16d443086231126 0x218613f875e8b6b 0x11e22dac5b50cf5 0x98a443c01706f2))) (q (q (w 0x3432248419082 0x11f2449c013002e 0x1134443489986e2 0x121c15484a1087a) (w 0x4540508428910f 0xc840d8805504c2 0x18140b5845108a6 0x54427c84ff09aa)) (q (w 0x7dc12b84c502ee 0x12640cb87550ea6 0x208429582c30582 0x13a43ac84e30f72) (w 0x1a0c05788630252 0x15633a82770c86 0x2014236835d0cf5 0x170c3aa82c30a5e)))) (q (q (q (w 0x19d402a8623028a 0x10941dd85e3110e 0xcf423282770d12 0x121c44084bb08b2) (w 0xbc423886850cfa 0x100434383c1065a 0x15644585b50d1a 0x18c1ae865f0691)) (q (w 0x456060824a8143 0x63c32241b18432 0x85c08483218492 0x197e14d84bc8b6b) (w 0x181413f80fb0ce5 0x188a3a9c8490582 0x9dc40b486381e2 0x79422382c70942))) (q (q (w 0xd7422d846d08d2 0x1f64402867b0d12 0x16cc09684e909da 0x56431185e3015e) (w 0x1a1c0ad85c3028e 0x20ec43187fe8b67 0x206240bc0d50586 0x13c440b85e3029a)) (q (w 0x116c236859b0a66 0xcd41e886890656 0xfb4343834f06d6 0xe143ba432b8d1a) (w 0x98c25884ad0352 0x19ec33982f904fe 0x190c33b86830b6a 0x1d4c12b825901aa)))))) (q (q (q (q (q (w 0x1f642aa852b074a 0x13a427587590f72 0x6a606a80af1076 0x4ec30288890cf5) (w 0xdc41bb81a8866b 0x11e20d4c3cd07a2 0x1ffc21384ad0902 0x20843ec8151109a)) (q (w 0x20ec05084e90b86 0x1a3422d883901aa 0x85c2cb80cc8b6b 0x13e41c287da8b2f) (w 0xbe413f84b1095a 0x155442683a502d6 0x13a427588210fb2 0xcb433b86830c42))) (q (q (w 0x19ca2e1c0af08b6 0xdc41e585c30b2e 0xc64194867b0b6a 0x19c419a86230352) (w 0x11c4344845b0932 0xe9c346832d0d0e 0xeec2f183ed084a 0x16cc33a832b084a)) (q (w 0x4a0d4c68d07da 0x51c250810b089a 0x42e08d82a90536 0xc04228834306d1) (w 0x14e427c846902d6 0x12840bb84c5088e 0xb0c12b825903ee 0x201429583a50582)))) (q (q (q (w 0x1d6403e88210aaa 0x57427484eb09da 0xc0609180af1076 0x1914195c18f049d) (w 0xc0431181030262 0x42c33a84990ce2 0x3541d383bb0bc6 0x9dc08d837106ee)) (q (w 0x1a241e683d1084a 0xce419e84650976 0x6a4440848708b2 0x15433f83ed0cfa) (w 0x104c32186830d0a 0x222c196868708e2 0x42e3d784ae80ab 0x46e34584950cf9))) (q (q (w 0xd1a0d4c5590789 0x12ea180c4690a92 0xa9425d4335871a 0x12dc22c8468867b) (w 0xda629d857c8687 0x12da1b8c45b08d1 0x13e624783cb8cd6 0x14e618c80d507a1)) (q (w 0x165e06e83e10789 0xbd22d9c6851125 0x21da2dac4070812 0x114401e80230122) (w 0xd1c1a483c70786 0x15943f687b30b76 0x1062011c31d082e 0x170e2c380918f4a))))) (q (q (q (q (w 0xd2c1a3804105f9 0x178e1ac841c8083 0x12ba310c4c90afd 0xa6c13945b18b62) (w 0x19ae1f384188c47 0xdea33ac7ad0251 0x92a3a9c3d1013a 0x27c2d247758136)) (q (w 0x27416a83d08b4b 0x276027837b0022 0xd223ffc2170491 0x6a409448178fea) (w 0xfe41fa82f48353 0xfe624084a087eb 0x11b21b4c369064d 0x16a240cc3490a92))) (q (q (w 0x1e822d4c139026e 0x105a3d0c3e7050e 0xbd2431c3e30752 0xf3243bc3bd076e) (w 0x9fc16047538ea6 0x222613f82c2910f 0xd0e223849d0685 0x124a445c4910941)) (q (w 0x21ac2374893846a 0xac415985b290d7 0x227623284bc9137 0x128a44fc02f05a5) (w 0x116c43248a18916 0x9fc2ab48a386b2 0xd6422d80228aaf 0x1a1c1d3868907b2)))) (q (q (q (w 0x46c33b864308e2 0x1812011c6810d1a 0xf541ed84bb1136 0x1d5c1cf83c29137) (w 0x105c2b287ed0f66 0x1a2444d88a586b2 0x121c33e84a1089a 0x1a0408d83a70046)) (q (w 0xc02011c687063a 0xd6422d88a50736 0xf6418e84470d12 0x1a1c346867d094e) (w 0x1a0408d802309fa 0x112417183268047 0x13d4263859d0af6 0x12c40cc822d037e))) (q (q (w 0x20143ec846d0956 0x228c20b85690ace 0xe9c238835908b6 0x46c32186830d12) (w 0x66634086870d1a 0x22041ac845910c9 0x111c18a87790d12 0x12841d386850cf2)) (q (w 0x19fc3408199090e 0x5aa0ccc11b0046 0xc0442682f90a6e 0x111c43a42e388b6) (w 0x116c3408359074e 0x2fc19543018d0e 0x3d41df86450657 0x13c1e782eb01f2)))))))) (q (q (q (q (q (q (q (w 0x19c425084890cf2 0xf9c302867d0932 0x8c33f819907aa 0x105e18086810236) (w 0xef433985a90189 0xca402882f5019a 0x63c32280f907a2 0x128423b824b0492)) (q (w 0x19e420b838906ee 0x19f424c86710d0a 0x6641ea83e70c0a 0xd6408d80230cfe) (w 0xc04343845b0d02 0xd0a180c68d0d12 0xe9c34483590b2a 0xf5418084870942))) (q (q (w 0x66608d86810332 0x111c43f84810945 0xc06344845b06b2 0xb8c18c83d50799) (w 0x19dc341830107ca 0x16442dd811b08e2 0x11a42cc87a510c6 0x1a241ac844708b6)) (q (w 0xd0e1d7841c85c7 0x92a190c0f90641 0xc8409080a5019e 0x120423b84ad04ee) (w 0xf9c302805b0946 0x228418085b307aa 0xddc2c987d9089a 0x1a14225837505ea)))) (q (q (q (w 0x111c22d84690cf2 0x46c171868906b2 0x33e10b827080b7 0x1264338805b094d) (w 0x13f4343868d0cfa 0x46c011867f0332 0x15b423d40238d02 0x112c02a405b88f2)) (q (w 0xb1a0ccc11b0046 0x15441a542e3852e 0xee40cc84a68603 0x8e08d802300aa) (w 0x9c202ac4f905e9 0x103c2364199846a 0x7dc0fc84c88643 0x886110842883ef))) (q (q (w 0x105e29d859f0891 0x12c4255822d0702 0xc8e1918450845b 0x12820d7c1af08ad) (w 0x103c2374381889a 0x12ae1b387870913 0x4b227cc7b704c5 0x8c33d4537815e)) (q (w 0x15b610482488047 0xdea2c9c3b907f9 0x74c25c459f813e 0x16ce1c884928b53) (w 0xc843c346058942 0xf9c2d8432186ce 0x190e244841c8b63 0x11ba322c0e30789))))) (q (q (q (q (w 0x2640b64671888e 0xe0c1144099805a 0x45c0cb81c10662 0xe6c20e41c18232) (w 0x15442b782298696 0xa441f3830e8707 0x19e60a185c48ce7 0x5ba33dc35d08d9)) (q (w 0x1ea4444467f809a 0x1254353468187b2 0x1a1626688288d07 0x1a1e07280e9000d) (w 0xa2c160822b095d 0x9fc40e88888457 0x39c07584848d13 0x100c1ff82f48d1b))) (q (q (w 0x9e412b82c087ff 0xe441c484788807 0x1ede1c483788723 0x1a42431c22f0975) (w 0xe3c415486582a6 0xe261c488669057 0x11ea433c7ef0691 0x9ba109c2130916)) (q (w 0x77a43ac2730136 0x374095487f83ea 0x202429288269137 0x1de41e74525850e) (w 0x22960c181e09147 0x1f4c0ef48a78fa6 0x81e10381e09153 0x147e41481ad0a3d)))) (q (q (q (w 0x5c240ec81d0585 0x6ec40948ab812e 0x7ec34288889027 0x22b640d82628d0b) (w 0x115240dc81b04bd 0x103c20f45838b06 0xcfc205441f9052 0x1492457c4bb0972)) (q (w 0x7d42e348b187ce 0x120444b846a9167 0x225e25384a3088e 0x1862285c50b03b5) (w 0x12d444948b5850e 0x224e13b8814896b 0x22de06180c10f45 0x22341bd838b07a1))) (q (q (w 0x2400880c6911b 0x22de45b8132818f 0x76c12f81830ad9 0x22aa2b6c7d309a2) (w 0x22ae12782490186 0x22e617a83751145 0xbb41f983351145 0x1cc2e043358efa)) (q (w 0x1842e643f380ca 0x11ba1f9c3f30c5e 0x219c20e48a386ba 0x36c307486786b2) (w 0x186245dc6b10c5e 0x22f635f863d01b6 0x22fe34d84990e1d 0xd223eac7d50e39)))))) (q (q (q (q (q (w 0x1cc31448c186b2 0x342a948c38d92 0x192a462c73f0026 0x231e35d8013001a) (w 0x231a464c10504e9 0x40413948c7802e 0x3400985429197 0x15241a448cd8c72)) (q (w 0x18e400b88cc8a93 0x4c00b864c919b 0x1c22368c6d1001a 0x1872467c35b06ce) (w 0x5aa468c3d907b6 0xc741a348d38aee 0xf4c41c82d491ab 0x20e6082827285ab))) (q (q (w 0x234430983e70e51 0x235e24384b891a3 0x226246cc33f0871 0x234440348998902) (w 0x234622d863a900f 0x236625c88d90975 0xdae1b5836d05e9 0x18fa1b6c29b058d)) (q (w 0xa7c25c48db892a 0xc7431948dd8922 0x238618e83c691bf 0x12ea471c0fb079d) (w 0xf413148e58562 0x6b43b4851d03be 0x239e0d68452807b 0x12f2474c44b094d)))) (q (q (q (w 0x112c17a48eb87aa 0xad40be82b691db 0x16d415984be856b 0x12fe0a38710856f) (w 0x8cc23b809f043d 0x23be40288a288ef 0x1bf2478c31d0e91 0x17ea479c5ef075e)) (q (w 0x1cc247ac72d075e 0x87a47bc5ff075e 0x87e1278249012e 0xa9e15582a71199) (w 0xbcc21b83bf093d 0x201a155c2ef0876 0x622177c3d5079e 0x15ec27d82e5000a))) (q (q (w 0x10bc0ca83270af2 0x1a941ac8696800b 0x10ee0398696886f 0x15e617582f1077d) (w 0x262215c2d90855 0xe5425a409985ae 0x15ce00b8572896b 0x105a2bdc7c7009d)) (q (w 0xbcc19a44178866 0xade0bf82b685e7 0x15ca04ec7c70139 0x73c21c43358302) (w 0x1aee35d88c68ae7 0x83a048c3e70121 0x1e8438e420f8182 0x92a463c6110e22))))) (q (q (q (q (w 0x1f64413422f845e 0x116c22948f98ace 0x83e107801688a7 0x5445c87790b59) (w 0x17e02f80809173 0x11ea310c621064d 0x8d4250447b8886 0x174c1ae870091f7)) (q (w 0x1284119824a91fb 0x1dd6060877491ff 0x432480c00f0f45 0xc7440b4903812a) (w 0x163c1384127824e 0xa540be88010b1f 0x205e0c687fe9003 0x5ca482c14f0c05))) (q (q (w 0x10d40068013002e 0x24261068334920f 0x124a485c01702d9 0xd74385438d871a) (w 0x142429f490d8bb2 0x36406b80068a13 0x36647c886e81af 0x20a247cc0fb07a1)) (q (w 0x20a2261c8270986 0xa84484490f900a 0x2422488c27504e6 0x9ba489c1fd03fe) (w 0xb41254915842e 0x92a48bc2170ffe 0xb6016818b1212 0x128a0c5c35d1051)))) (q (q (q (w 0x129a48cc48f071e 0x312188c3130622 0x83424943138776 0x2541254493842e) (w 0x24760fa85c09237 0x92c127818d1211 0xf1444c84ae923f 0x248630284a69133)) (q (w 0x1816226860510f5 0x1e942268871094d 0xf9c31d88270b6e 0x180c13b86350c7a) (w 0x233414d86410532 0x9c214cc297052a 0x6642b54923853e 0x15ae22d85fa8333))) (q (q (w 0x17e400980170a25 0x4b2289c5f9001a 0x169423e49258746 0x211e42384ba924f) (w 0x5c009800d0035 0x340b747378e6e 0x3432a4929802e 0x1c1638280170026)) (q (w 0x1e2a495c0db0c25 0xfe22c1c1ad0b06 0x121c25043f9888e 0x24ae076892a925b) (w 0x1c2a497c4970d31 0x2b42f8493180ca 0x6b435140ad8172 0x3b430149338d1e))))))) (q (q (q (q (q (q (w 0x2bc359493581c6 0x1a6249bc5e70c4e 0x2b605685e5015e 0x24e60ef87830f11) (w 0x231249dc7df03bd 0x1eac1a448c5802e 0xc6422a47ab83be 0x24fe24a8716927b)) (q (w 0x18449c49418e8e 0x251624a86fc9287 0x1843c449478e16 0x250e0d689429293) (w 0x1db643780730ed9 0xb0a4a5c0730699 0x954160494d83e6 0x25460ca8326929f))) (q (q (w 0x1e7a4a9c0730e01 0x1cc096495580e6 0x112428b85a092af 0x12ea105c2250416) (w 0x1c74387861107f6 0x125c24c871a8a2f 0x20943aa86d4892f 0x1d5622d88e68b43)) (q (w 0x4aa27cc4f9078d 0xf8c29d482580c2 0x1ec614587b092b3 0x6ca4adc1430b9d) (w 0xf8c29f403f807e 0xfc0f0495d87ca 0xf944ac403f83b6 0x206e40d81da92b3)))) (q (q (q (w 0x6224afc19b0c41 0x25860ed81df0042 0xd8c234830b0839 0xf8c1ac854088d3) (w 0x20a423483d907ca 0x1f6440287a5104e 0xb0c296852f0a62 0x13ec4b0454188b6)) (q (w 0x29c0944963898a 0x259e484824892cb 0x25a620d80d50ed5 0x18c24b5c3d90835) (w 0x3b4318496d8286 0x18c4039812a92df 0x98c29c845692e3 0x130229cc51d0b76))) (q (q (w 0xeec25140e981d2 0x25d606d861092e7 0x228a408c13b1021 0x5142e7497783f6) (w 0x11fc328837892f3 0x194609d861086f3 0x22663ec87f11131 0x130a4bdc14f0b9d)) (q (w 0x1eec097497d86ce 0x25aa4bfc263025f 0xc1c2f0496b86ce 0xec1c38089003e) (w 0x106420d84af0662 0x46408b812b0252 0x139426787a50b5e 0xf9c13085230a3a))))) (q (q (q (q (w 0x19d200fc28701b6 0x23aa01dc0ed07b2 0x1e94236841b08b2 0x2262978531100a) (w 0x20fa198c4870975 0xf4438744e58ab2 0x191241fc0d501da 0x14c0ec48eb87b6)) (q (w 0x260e06d82609303 0x9824c2c44d1259 0x19624c3c2c10472 0x8fc12f4989855a) (w 0x7cc38c498b83b6 0x1da428e898a931b 0x8e411d881a9317 0x9fc4c5852b0f1e))) (q (q (w 0x1acc38b81ad131a 0x1b2c38e867d0d32 0x206e0f889788f1f 0x17c24c7c06112f5) (w 0x1e4e26787930296 0x4b24c8c1ad0e2d 0x1ee4267825f0482 0x1c624c9c50d0a22)) (q (w 0x15dc2c2816b0eaa 0x25fc12f86870a42 0x78c0c38243047e 0x1c7432b86df1326) (w 0x1cc37e457788e2 0x1acc33e87170aee 0x7d44bd45778d32 0x1d563c985108d0f)))) (q (q (q (w 0x992072c0e501d1 0x61426280e5025e 0x3a60c38243047e 0x1b7c074875503c5) (w 0x1a6433e86570e26 0xa1c3088283050a 0x15dc1438611131e 0x1e3c359871d0cfa)) (q (w 0x125c33e86b31322 0x130a074c6310d32 0x1c5c38c88cf03ea 0x173c308828707ce) (w 0x19f435981430272 0x1c74388878f01d2 0x3a63c780e9028e 0xafa097c98d03b5))) (q (q (w 0x6b44c6898b0a56 0x4ba11cc2390e2e 0x6b412f85210a1e 0x4be34c82390e2e) (w 0x8ec38b81ad0f2d 0x1a64359812f0472 0x239a11cc6cb0cfa 0x109c1d387170b86)) (q (w 0xfec225805b093e 0x11641ea84070b6a 0x1c5424388d70662 0x9dc24b87110dc2) (w 0x1b2c11c827d0c22 0x3a433e86990d66 0x49409986308473 0xa0e02e80d5014e)))))) (q (q (q (q (q (w 0xe04142c2a91311 0x127c3d28870880f 0xbd4473844b0b0e 0xf5419f838b08b2) (w 0x109c20384bb11ae 0x1b8438a87e908fa 0x235a1c5c717090e 0x109c20388e708b2)) (q (w 0x193c02a4407890e 0x12ea176c2ed05e2 0xaa4225847d8ef2 0x27c02d821d125a) (w 0x1614203847905da 0x1c54104825f0a42 0x1c5c0d684870dc2 0xe2c33e86b301d2))) (q (q (w 0x19f407487110472 0xbb634c84970d66 0x19e03680670909 0x7bc2e7817712da) (w 0x78c0ed81e903ea 0x1c6432b87130dbe 0x5f404f821c80db 0x101c21c87e908f2)) (q (w 0x235c1988717067e 0x9dc33e86b3090e 0x7a611c80e905da 0x50c31881550159) (w 0xa0c0ef81f50b9e 0x11ac184832683df 0xa0e0df81c508da 0x101e24b82090715)))) (q (q (q (w 0x874113808700d9 0x5f428c838b048a 0x235c198833f0872 0x1c44203826503de) (w 0x1f4c38b81ad09a2 0x1a6424b81e90b12 0xbb413b80e90e32 0x1b6359867d0472)) (q (w 0xa4c07080df0909 0x21e0bb84f50a4e 0x145c07681390c61 0x61404382810c22) (w 0x101c132806d030e 0x6b421c84d10372 0x7a438b833f0b12 0x125c24388d70662))) (q (q (w 0x1acc32b87130dbe 0x3a4254867d0d32 0x9dc11c82bd0e22 0x25e4318406d85da) (w 0x37e0568630810f 0x20ba070c5911145 0x220441f84a30672 0x1c5406d8611080a)) (q (w 0x18420c2c4870dc2 0x9dc13e8331080a 0x1a6411f812e830f 0x1d0c2f8412f830e) (w 0x1b2c34c825503d3 0x14ac4a781e883df 0x61c09782610a3a 0x18c43658699030a))))) (q (q (q (q (w 0x19f434c86b3092e 0x262a097c06d01d2 0x1a6415f852b1322 0x3a4359818703de) (w 0x1b2c036812f1036 0x9f4328412f8cfa 0x1a640978496830b 0xcc42268284825f)) (q (w 0x13f4496882f0802 0x1b407486e10e2a 0x10ac222406d825e 0x1a64036849681d3) (w 0x4be3c181de80db 0x1f241ec80ed1131 0xfe425641e981da 0xf42a0845483df))) (q (q (w 0x14ac2dd81ad08b6 0xf613f81f30586 0x97a049c0930415 0x23c110421d835a) (w 0x1c5a110c26304be 0x1b7c33e8719007a 0x1c7438886b30e26 0xc542da42398d96)) (q (w 0x8fe27e892d0662 0x2362122c3a710f5 0x11a44af42818922 0x14ac2c882c508d6) (w 0xa4e28887690f4a 0xafe0ed8183043d 0xef425342938526 0xdfc2f042ed8896)))) (q (q (q (w 0x1074047830b08ba 0x98c237846d10de 0x147440287a504be 0x14bc298806b00e2) (w 0xd6416188150a56 0x9dc38c86fd03e6 0x6b432b87130dbe 0x1c4438b86b30cfa)) (q (w 0x1244149437f8d96 0x7cc25e84bb08b2 0x222c3e982be8527 0x16d4437844b0ade) (w 0x184411f829307aa 0xb0c13d827d04f2 0x1bf40f983590112 0x19f40d6837f0e32))) (q (q (w 0x195c38a87130e2e 0x1c4403686b30dc2 0x1e22044c2390d96 0xf8444c423980e6) (w 0xafe40882628527 0x123c22c893d0ea5 0xdfe1f78833097a 0x87a1c5c31d0fad)) (q (w 0x1944bc43bd8922 0x1a22203c27f102a 0x1bf44c8840712de 0x1c3c38c867d03e6) (w 0x1b2c359871d0112 0x60c053824e880f 0x11cc105445d825a 0x36c42a8261011a))))))))) (q (q (q (q (q (q (q (q (w 0xfa42e781450c62 0xe14197830906ba 0x209c256882908d6 0x1d6428e87d9100a) (w 0x2224295852d0a5e 0x1b411b87130dbe 0x1bf41e0827f0826 0x224203871708b6)) (q (w 0x1c6438e86b30d96 0x82e0f9867c811b 0x23638c86cb011a 0x18c2197c35d12f1) (w 0x14ac039851d057e 0x24e215fc2c3102a 0xafc0c2863100e6 0x19f438b81ad0dfa))) (q (q (w 0x1c3c04486cb0d66 0xafe4c6867c830b 0x21a0c2c1850d96 0xdfa043c07300ca) (w 0x143413b81871042 0x1bf4043878b102a 0x1acc33e8717035a 0x61404680890d96)) (q (w 0x1e2a043c6cb057e 0x77a044c1ad115a 0x2442046c1f100ca 0xe6c1a5418581ee) (w 0x9d40e582ba830f 0x1e0c0f142bf84e2 0xe84434437f825a 0x6a2203c85b0832)))) (q (q (q (w 0x6a62038399073a 0x1fb4203c9250695 0x15bc2b2849189e2 0xe741cd87f6893f) (w 0x48224fc49f083a 0x1d6a261c2730092 0x1264341451780c2 0x1486148860e8a33)) (q (w 0x1d3a293c4950c35 0x7c428b4541892a 0x17341ac85d68a2f 0x12543a54577919e) (w 0xb8c0e487cc8b0b 0x20da2f0c9090b6b 0xe54249464f81ba 0x194624c86a4872b))) (q (q (w 0xefa341c4990bc9 0x128c250838f062a 0x10ee21d8624871f 0x2c605680b10bbd) (w 0x24a2344c0af12ad 0x16a3a1c1810026 0x7cc1874755890e 0x1e3e06e81a88f07)) (q (w 0x193a3c9c4cd08d5 0x163c137464f87b6 0x1e5e39f88c48b1f 0x1f5e0f880651029) (w 0x9223fbc1f310e5 0x34009816d82da 0x1b2403285c89023 0x1fdc207886e9037))))) (q (q (q (q (w 0xd64244886e906f 0x78241fc1f30913 0x21a629587690486 0x21c630c82910e99) (w 0x93a272c4e51135 0x3b40d44873914e 0x226624c868e8353 0x229e37f80e30c1d)) (q (w 0xde2456c18d043d 0x233e48b88c582e6 0x1e3e393878f0c35 0x2e004800b0219) (w 0x248e00989091245 0x195608481070ca9 0x5b2408c3351021 0xf640d4416d82e2))) (q (q (w 0xc96022832482e3 0x24a611d823d12a9 0x1d643dc852b130d 0xb34331493989d2) (w 0x2ec2a1493d8596 0x1c1c22d8708929f 0x19c62c8867092bf 0xace15982b10d75)) (q (w 0x12f2293c5270c21 0x5c2b146bb87f6 0x12824b6c013001a 0x6b4441496f8916) (w 0x25e620584bc9107 0x4aa4bdc1c90e85 0x1464497497f81b6 0x146424b86a68a33)))) (q (q (q (w 0x185c039897e8a33 0x24be35e87070c76 0x261e15682a9120d 0x1eb61ed87ad1135) (w 0xde244dc91d0c79 0x1e2c383491d866a 0x6b43a249898d62 0x19428f498b8d7e)) (q (w 0x263638085d311fa 0x20460c080171021 0x263e0bd817d0405 0x264635880730c4d) (w 0x189c320851f0c79 0x22ce45986be9327 0x184437e83e70ed9 0x265605387190e3a))) (q (q (w 0x36c2df49978c62 0x266645e81f50b8e 0x9224bac9750d65 0x344253499b831a) (w 0x26760d1819f049e 0xdb23c7c4950f1d 0x29c42a499d933a 0x17c424a85fe933f)) (q (w 0x5c483891c9343 0x240e481824a923b 0x1dc239dc73b12d9 0x214a4b6c68906b2) (w 0x179c039835901b6 0x268e2ee85fd0bde 0x7824d2c14f0aed 0x11763e984f108ba)))))) (q (q (q (q (q (w 0x4b24d3c1370b91 0x26a6057814f07e6 0x22ee2f788bb1075 0x26ae30783e70e19) (w 0x18624d6c0610259 0x25b44d7c74d07ce 0x268e20c89a31356 0x26c630083af0e39)) (q (w 0x224612588910189 0x4ac41d80610b79 0x173c41286309077 0x68c3ff8920904b) (w 0x26ac20c49b3833e 0x209c49749b591e6 0x5ec4d9492f8c7a 0x26de3fc821e9367))) (q (q (w 0x26e6386895f0961 0x77c0f181910311 0x4ac2ac88e09377 0x26d64d289b48ab3) (w 0x107431e89a51345 0x32420e89b506b2 0x18bc4d488ba9347 0x1e3431d49a58192)) (q (w 0x53c4d4c3f30f1b 0x180c15382c703ca 0x13c43e989a50d12 0xf9c4d182a78ade) (w 0x26d640183349347 0x24ba4d2c6891349 0x189c153810f050e 0x1f642b784f1134a)))) (q (q (q (w 0xa9e4d184190ace 0x24be3a6896d0e19 0x1dba153c2a70c82 0xae24d1c3f30aee) (w 0x5ec4d181ff029e 0x12a415380af02f2 0xcd43f44179875e 0x211c15489870573)) (q (w 0x1d2a4d2c4870662 0x25b61d7870b12da 0x25b4243838f1349 0x125406484131006) (w 0x24ba153c3af054e 0x26144b6492f875e 0xa9c49789bd892a 0x5ec456417982f2))) (q (q (w 0x110c43e8016854f 0x85c3ff87731122 0x3244b680179006 0x181243ec179092a) (w 0x21f40bd8817137a 0x261c1c8417982f2 0xe3c18a8331077e 0xc56243892d09fa)) (q (w 0x7f40e986bb02bd 0xa40654391858e 0x9c4179859e8053 0x3ee07d83fb11c6) (w 0xbce124844308fd 0x116c28f8687118d 0x1c6403983590e2e 0x104c38e86b30dfa))))) (q (q (q (q (w 0x7d428f447f82f2 0x1a1e03083670b3f 0x1aee36180ed0e51 0x5a43ec1f5083d) (w 0x11fc00bc2171336 0x36c29248918192 0x23fc49048ad87ce 0x219e0398866918f)) (q (w 0x24be36181ad0e91 0x1dbe03983590edd 0x20024b6c7190dfa 0x244c1714801841a) (w 0x110449049879212 0x261c124899b9002 0x268e40180a71346 0x268c4dec99b049d))) (q (q (w 0x9224d1c89108fe 0x18124c3c803130e 0x22444d189bf82f6 0x1c6447785ce9347) (w 0xb8c27681e511e6 0x9241f98909025a 0x111c401899b130e 0x26f405383a7094e)) (q (w 0x268c23f88910192 0x9164d1824502f2 0x4c0c0800d1215 0x24b4226831488ff) (w 0x1c3c18e8866862b 0x224638c87170dfa 0x12143e985031375 0x219c20e831f0ade)))) (q (q (q (w 0x2ac0d6807306b2 0x1acc38b86fd0152 0x195c36f871912da 0xe42054c179046e) (w 0x16a446c40ab855a 0x121620983148723 0xef22d4c2450192 0xe9c25384a30882)) (q (w 0x2a62d482450152 0x224405380ab123d 0xa6c3ee841312da 0x244408e865e8157) (w 0x24240af81c903a6 0x129c2208249130e 0xa6c3ee82c710f6 0x2ae20980ab074e))) (q (q (w 0x92c127819f1211 0xef614d87dd06da 0x2a40bc80c90155 0x24429140a9848a) (w 0x1e84482889a8123 0x18ec31e845b1052 0x18f41ac86410c4e 0x15a440280a90c5e)) (q (w 0xfcc4c9863a82f3 0x18bc31e83591136 0x18f40bc886e848b 0x9120bcc0a90c5e) (w 0x5e41f38603029e 0x1f0a0bcc0a90c82 0x104c0648179062a 0x25433f41798152))))))) (q (q (q (q (q (q (w 0xa64138826f0496 0x1f0c3168217122e 0x2a42098179048b 0x22b40a785dc8153) (w 0x17ec2fe86870b7a 0x2a40bcc5e70c02 0xa1c03080888a47 0x1d1445e86190bae)) (q (w 0x1e1a2d4c74d0d7e 0x175406d80610ed6 0x16fa33fc6bd0c2e 0x116c19085c7115a) (w 0x18449d87868ed7 0x1dac36185db035a 0x7940aa85a90cfe 0x202233fc14b058e))) (q (q (w 0x52c45e86190122 0x2463a686bf0e8a 0x15bc12584f1133d 0xf9c00f84190412) (w 0x198439a814b0c2e 0x198635e87490dda 0x26642e388b10b7d 0x22239ac76b03ea)) (q (w 0x176c06d806103ea 0x55439a86c30c3a 0x9dc04886610296 0x1112048c5230cfe) (w 0x9242508475113e 0x63443d844d049e 0x1cc1ac849e8a47 0x1e1c0fa87e08cc3)))) (q (q (q (w 0x44062467f80c2 0x1dae0e982028e6b 0x79427484cb058d 0x3b40d689431292) (w 0x1c5c2e7870f0d66 0x1c0c329801e8997 0x1c3430786b10db6 0x1ee4404401f8412)) (q (w 0x8d4163465389d2 0x127c00f47e1931e 0x11041f985770492 0xe9c0bc814b094e) (w 0x1aca00fc0a90122 0x1c5c2e7871d0d0e 0x5e40aa801f0e32 0x52c2ef401f8152))) (q (q (w 0x25f2048c01f0152 0xf9c2e0863d1136 0x180c143863b02aa 0x177c04886410c4e) (w 0x8fa00fc01f0152 0x52c05485ed0bf2 0x129a048c01f055e 0xe9c3b481798ce2)) (q (w 0x87c0c1867f03c2 0x263c048836700c2 0xb1c0a781e50b7a 0xabc0a585fd0bbe) (w 0x7a048c0a9003e 0x2a44d042af890a 0x1de44d242af855e 0xedc23c805b05ae))))) (q (q (q (q (w 0x121c226844b087a 0x200c02dc92d09fa 0x12aa1dbc01f055e 0xf6c393448583ea) (w 0x132a255c78f092a 0x12ae29384ab02aa 0x12543a586610e15 0x12f40aa876a8997)) (q (w 0xa141768779058e 0x132c15384ab0dc2 0x24415783b71006 0x16c46d4091803e) (w 0x7c31c82af0c62 0x1dcc289401f8122 0x268410b85231002 0x262048c0a9003e))) (q (q (w 0x1dcc40082f30026 0x63410b824b1006 0x79424440998ffe 0x247c46382e3088e) (w 0x1c644ca86fd07ce 0x52c29384cb0e3a 0x24404c8803003e 0x1e440ef4091803e)) (q (w 0x197c08e86228297 0xdb4101876b0392 0x1254055411d82be 0x2a42ff801f0122) (w 0x104c08e819f0ffe 0x2ae00f809106da 0x197c31183d512d1 0x1dac2bb83f30392)))) (q (q (q (w 0x7c048836d0406 0x4744ce80aa823b 0x144a055c091003e 0x5540fe81ff1002) (w 0x7c054836d0156 0x91400f40918122 0x4e400fc0910826 0x11bc1fc85b08123)) (q (w 0x175430b828703ea 0x2a635e87490e8a 0x16fc30c80650b3d 0x2ae2bb83e71356) (w 0x6b42b688291169 0x117c0f68428823b 0x10cc112808f0bae 0x87413188270962))) (q (q (w 0x7941638277095e 0x8dc0d680ab023a 0x2ae268857708e2 0x182435f83e710f9) (w 0x2ae2bb80ab0b8e 0x1c343a6806510fd 0x2a405585db125e 0x159c3e988050fb2)) (q (w 0x15dc20e856f0ad2 0x17f41d787188157 0xb1c0f2846f023b 0x20143ec84af04ee) (w 0xbbc20d85690ace 0x92412784770262 0x26c443684470882 0x128c240801f0826)))))) (q (q (q (q (q (w 0x2442bb80ab074e 0x17541b380a88157 0x23d438b40a98e8a 0x179c1d786b282bf) (w 0x7f622d87a083db 0x7fe2ee83af0c21 0x80e49087e10941 0x9162df84850c31)) (q (w 0x87441384730e95 0x20143ec80a9095e 0x15bc2b4856709a2 0x2a61f382870832) (w 0xa162ed84850e99 0x2a42e384850d7d 0x173a054c245050a 0x106c1b385bd075e))) (q (q (w 0xa1c25785b70f4a 0x26c408e81ff07ce 0xe9c251848103da 0x24410184470152) (w 0x63c45540918156 0x50c04840a982da 0x24600f813f003e 0x2c2055c9310bb1)) (q (w 0xa9415940b1846e 0x91600a890083ff 0x66204bc0970ec5 0x10bc3104199841a) (w 0x86e10d8926850b 0xa0a157c9991135 0xa9407d417582ea 0x91600c824481f7)))) (q (q (q (w 0xa0e4df899b12cd 0xa0a159c5850e31 0x26409f82ab0b6a 0xa0e209801f0122) (w 0xbbe06180c102dd 0x26414181311379 0x2a2048c01f0122 0xf4c4bc42838026)) (q (w 0xbac45580510ae6 0x119c24783bf05ce 0x67c0d184a1094e 0x9c42da8743042a) (w 0x4e414d87dd0c46 0x2a20cfc36d027e 0x12f448c840b05d2 0x40407e83bd03a6))) (q (q (w 0x263c0cf8131020a 0x24414d841306da 0x67e00f81430272 0x171a173c1cf0e85) (w 0xa0a174c6bf0642 0x7720c0c181041e 0x1ac40328349089e 0x15bc2b287d30fda)) (q (w 0x171c174878706ce 0x2aa0eec6bd0d7e 0x76c0f081ad127e 0x15dc20e856f0fa6) (w 0x129c24783be841f 0x50c10781dc8507 0xb1c0f2821f0306 0x67c1538181055a))))) (q (q (q (q (w 0x776048801f1006 0x83e2ec84950b9d 0x1da42c8846f06ce 0x111c0af81ad03b6) (w 0x7740f6811d10da 0x60415682c703ca 0x200c209821f0306 0x67c153813f0286)) (q (w 0xb1a0afc01f0122 0x57c0c0c2a9131e 0x57e048801f0286 0xc520cfc2f7062d) (w 0x57c00f8413027e 0x7240db401f8122 0xbf428a85008123 0x72622d872c82bf))) (q (q (w 0x50c39787511319 0x1ccc04c86b70e5a 0x4b43a8812e83bb 0x6b42fa80af0e5e) (w 0x18404c86b70e5a 0x194c09541ed8ba6 0x7b43cc861501b6 0x1cb415e85d300c2)) (q (w 0x7b639980990d6e 0x1854153c2871089 0x7b40aa814f0bea 0x6b439981dd0c6a) (w 0x26604c86b70e5a 0x1cc404c805b0629 0x200c00f8711092a 0xef400480c480b7)))) (q (q (q (w 0x9c42da81b7042a 0x11aa04cc29b0c46 0x116c0fa812d09ce 0x1d1c3a580af00c2) (w 0x12542ff874f0bb2 0x11ac22e859a829f 0x1c64030845b03ea 0x53c38e85cf0e2e)) (q (w 0x5640ad8203088e 0x53e02d81470f86 0x1d4c02783390cbd 0x314007800b07de) (w 0x7841bd8183049e 0x13b40d2850f10ea 0xfcc247812b0296 0x2640f2839101aa))) (q (q (w 0x2e0ac829b06da 0x2bc03081f50f3d 0x12542ff85d90e96 0x7d40d6814a809f) (w 0x1c64359897500c2 0x60c02785cf0e2e 0x53c0c0800b043e 0x5640ad81530f86)) (q (w 0x11aa005c05b028e 0x15b42cd85b903de 0x6b431e889b08b6 0x180c31382870c76) (w 0x13e0ac80170c82 0x1840fa82870111 0x2622044c6b312ea 0x2014287882906ba)))))))) (q (q (q (q (q (q (q (w 0x171c030812d09da 0x5c49b86bd0d86 0x133c29b85dc8133 0x1e2c0a5851101b6) (w 0xa9c2de414f835a 0x6b40a780610b7e 0x1ee43e4824883bb 0x21543cf84e90306)) (q (w 0x2bc06d828700c2 0x7742fd86170baa 0x1d24030814e83bb 0x16a404c81dd0bb6) (w 0x7d42ea4099802e 0x1ee413181ad1316 0xb1c41d827709d2 0x2640f282af1166))) (q (q (w 0x22438c4099802e 0x1c7430885cf0e2e 0x54c02780170132 0x5640a3800b02b6) (w 0x10f415c401780b6 0x108425d82ad0a46 0x24b427e84870302 0x16c0ad800b002e)) (q (w 0xa543cb400b9006 0x26cc4084017852e 0x13e0e88803052a 0x16e0bd81a31241) (w 0x1492044c35d0a3d 0x2c011409981c6 0x49e06e81268017 0x2220a7c4591301)))) (q (q (q (w 0xa1c4c1408983ea 0x18cc1f080988303 0x18f4313863b0c06 0x140400181888133) (w 0xe0b484c70852 0xc216843111cd 0x78c0df82230322 0x6b43c5888304c6)) (q (w 0x13b43dc88210a1e 0x18ba0b4c0ed09d2 0x1ed447041919176 0x24ac31941bf90de) (w 0x1943c541dd926a 0x1cc0b4823883db 0x80e1ac88d483df 0x87e13982a31245))) (q (q (w 0x87e10f81b51245 0x9d413881a51125 0x9c410a816e8447 0x2f44a742a784e6) (w 0xab628582c28553 0x482157c1490bf9 0x4444642e9872e 0x20e415382f380a2)) (q (w 0xbcc13943158efa 0x21e2153c77d054e 0x8cc431409f813e 0xbce104821c8467) (w 0xc5e00881091119 0x1d4a1c8c3290799 0x16b21dbc2f10672 0x4241e843bd8206))))) (q (q (q (q (w 0x7cc3ce43298652 0xe442bd43f98efe 0x102e0f9846a8723 0x1a12058c0b101bd) (w 0x19404440df86ba 0xbc41ba857a8113 0x31e06381328853 0x28a216c291104d)) (q (w 0x202434740a389be 0x1a3a22fc6a30c0e 0x20a2239c5c50d0a 0xa1c27c44778a92) (w 0x107a255c31d01c6 0x1d6411c441f86b2 0x221a265c0230a56 0x238226fc2610f2a))) (q (q (w 0x7a2273c8270f7a 0x142e27481e98f72 0x8a289c8d10c79 0x724397451f80e6) (w 0x1bfc1ac87248393 0x149618e884c8a47 0x13e2293c27d0fad 0x203a29bc0e304fa)) (q (w 0x1e1436a454984fa 0x1486290870c8adb 0x5ba2b9c7af1299 0x2454067804d01e6) (w 0x161640688268af7 0x209a0e4c1c90e65 0xfcc0ef45738ae6 0x182c27286d28b3f)))) (q (q (q (w 0x18c0fd876489cb 0x16b646f863a8b53 0xae2272c4e50d99 0x13448a42b9920e) (w 0x2c431245b1819e 0x38c27c40b1815a 0x16de24c869689f3 0x4b22f6c7c50ef9)) (q (w 0x71414245f580c6 0x1856237846d0bf3 0x12ba310c44f0e8d 0x13c42fa46538522) (w 0x1d9443482c48cbf 0x18c0fd875a8cc3 0xec41d9853e8ce3 0xece09b85d88763))) (q (q (w 0x19fe18e81ad0f55 0x1a2a342c1f50045 0xb1c00b89b7114a 0x8a00bc4970d4e) (w 0xc141a54687929a 0x13642a686150102 0x13b41138259100a 0x2bc34485a90a2e)) (q (w 0x1642182c1f300e6 0x111c4bb859b0922 0xc142ff83bb094e 0x1d2c33485d9121a) (w 0xc1631f870b00e6 0x21d40c4801d0189 0x258c27d81a5049e 0xa343fe850f098a)))))) (q (q (q (q (q (w 0x60c0c982770512 0x25543ad876509da 0x17fc30d80af0d12 0x1cf4182815702a2) (w 0x1cc24b86a70cd2 0x1d2c0f9863f0e16 0xdcc17e401d8e36 0x11ac1d5844f074a)) (q (w 0xd5c1a983270a7e 0x417d834b069a 0x151c2bf84fb0312 0x77c0dd84c9098a) (w 0x1554402850f0a9a 0x13ac2768193044e 0x1a244aa875b0eca 0xa260f98073015e))) (q (q (w 0x7140c9822709dd 0x11ac0f082c3058a 0x1d64402850f0a56 0x17d2146c1f309da) (w 0x7401142fb814e 0x1da422380e0803b 0x263c3f080170942 0x5ec3a5807d0d0a)) (q (w 0x5c0ad85d8802f 0x7436b868b00e6 0x13a00bc63f0e16 0xbec127404f8536) (w 0x81c2cd818309e2 0x12f203ec0731146 0x1d1c0938727076e 0x1cc0a9861b0842)))) (q (q (q (w 0x2bc39f882f1242 0x1f422384a70e36 0x176448686f70d0a 0x1c2c345801702b6) (w 0x1b5c0ac85ff0e96 0x18fc24b86a7003a 0x38414d89b681c3 0x1c6c05789550306)) (q (w 0x1a1403e84471242 0x5c0ad85d9121a 0x1b5c0ac85ff0d16 0x1d2c24b86a7003a) (w 0x51400bc70b0c7e 0x1a2c0558206803b 0x1a9c0fd824f0306 0x1f648685d9092e))) (q (q (w 0x1f4070c1470dad 0x129c223801d024f 0x49a103c0170e96 0x49e00b874b088e) (w 0x11943f582770979 0x16cc3cb80ab07fa 0x12840c1818d0d16 0x1cfc41783b9049e)) (q (w 0x1d2c0fd812711fe 0x1a9c00b81470dae 0x81c2ec86f7092e 0x1a2c05581e0824f) (w 0x18841a442078306 0xbee38580ab03be 0x49e00b8145024d 0x1fb440282fb08d9))))) (q (q (q (q (w 0x2434295852f0ed2 0x186a17dc5d903f6 0x111217ec2910276 0xb4e226887b05a6) (w 0x1ff4111821f048e 0x1d3c215813b0262 0x2ac17d894d05fa 0x30c06085530e7e)) (q (w 0x742ec874b03f6 0x5c24b86a7024e 0x5e00b80e10046 0x1a9c00f81f30dad) (w 0x7600b8731092e 0xda2055c19b0bf1 0x20420d8333033a 0x13642b2846d08de))) (q (q (w 0x4b42768759100a 0x18401140e186ce 0x1cf42ec868501c2 0x1d2c00b87310dea) (w 0x49e28f870a81c3 0x14113835f0c29 0x1e7c146877f032a 0x14ac343868b003a)) (q (w 0x4b42768759100a 0x1b5c3a586690e7a 0x125c00b873102aa 0xeb431f80e1024e) (w 0xe7439883a9075e 0x9ca070c01711ee 0x6764a6813184ee 0x8a111c0e10e35)))) (q (q (q (w 0x125c35386d7003e 0x2302146c0170e62 0x4bc09642fd8fea 0x1d2a193c061060b) (w 0x1cd2199c68b003a 0x4bc4ab43698012 0x18fc38581270666 0x1a2c24b86a7017a)) (q (w 0x258a093c1a5014e 0x4be1138259038a 0x201416282c30fee 0x15bc2b485330fa6) (w 0x1d2c00e8359083a 0x17fc38d88f70e16 0x19a439e81a5024e 0xa3400b8731092e))) (q (q (w 0x4bc16141278d16 0x4be29987d3058a 0x1074199c3590e15 0x140a1d2c0170e62) (w 0x844b0807509ae 0x76c0ef83210fee 0xb1412c87d3025e 0x232c3fe40218a66)) (q (w 0x20a03ac277051a 0xa14170803500ae 0x43c1d9848506ce 0x6ec0bb84d500ea) (w 0xb0c11382590042 0x14cc26e8805058a 0x741d2856f0ad2 0xa3439886690e7a))))))) (q (q (q (q (q (q (w 0xe42ff81270d16 0x23dc06080c30aa6 0x18fc05e80170e36 0x863a584970d4e) (w 0x48c070876f0e15 0x1cc434580a70042 0x8638d874b002e 0x10c01281931025)) (q (w 0x4ac0f081df0116 0x89c27887d3025a 0x6b44448462804b 0x1b042c582e1006b) (w 0x247c279828512c6 0xb0c113819b038a 0x15bc29987d3058a 0x1cfc3c384850642))) (q (q (w 0x125c35386690e7a 0x8414680170e62 0x15e345874b003a 0xc340ec80530105) (w 0x9dc4b18615034a 0xb1416182270336 0x14cc3e984dd100a 0xc842b7856908b2)) (q (w 0x6e41b38787090a 0x1da42c8861480a7 0x1f4103830b0336 0x125c3538669049e) (w 0xb0c16282270042 0x1cc42ec836705f6 0x1a2c3a5801d002e 0x14c02b4075851a)))) (q (q (q (w 0x1cf42ec820500ea 0x5c39884970cd2 0x1d2c00e828d057a 0xa0c25c40538d16) (w 0x97401f845b0e9e 0x1164345801d002e 0x32401a86c10b56 0x13fc2c6851b04b6)) (q (w 0x132426382ff05c2 0x7144b18615098a 0x11b4113819b04ee 0x1f4c40282c50586) (w 0x111c2b785690a66 0x19a439e8643083a 0x5c39884970d4e 0x1d2c00e8021051a))) (q (q (w 0x66c142401d8d16 0x1cc4199801c8043 0x23da00ec74b002e 0x5c111871b027a) (w 0xb0a00bc01d00a6 0x7629982c5004a 0xe4c11880d30149 0x9cc13880490242)) (q (w 0x2532012c0f70022 0xf6c3c140358522 0x14e00e859a807f 0x9d202bc10507a1) (w 0xb4a03ac215012a 0x55c2ed407d831a 0x22e10482648107 0x154204ac3ef0139))))) (q (q (q (q (w 0x199c3c4409d8cbe 0xd3c1a440c981da 0x13b41ea854d084a 0x38618e812b0ab2) (w 0x11b2093c101043d 0xa8c44e412f83f6 0x6ee1d081288337 0x1bda0e2c5410e39)) (q (w 0x11da103c6e1092a 0x227c2534209863a 0x1a8a118c24f0447 0x76a12dc7170932) (w 0x14cc3e982c50476 0x1c7415188d68477 0x1982132c45908b6 0x802138c0731252))) (q (q (w 0x1bf2100c17b02fa 0x31a138c69904e2 0x19ea063c1b70096 0x96c06385cf04ca) (w 0x1bf40a281410e32 0x1b434c849704e6 0x1164440871c818f 0x21bc3fb882907aa)) (q (w 0x1c6412d86fd06b2 0xa0e3888699092e 0x8ec2b7859b018e 0x1b434c8273034a) (w 0xa0a063c2710c62 0x14c43d2852f100a 0x1c6211dc2770586 0x164c3f94283865e)))) (q (q (q (w 0x1164223871d1102 0xa0c236846f1052 0x8ec37e871904b6 0x9dc161852f100a) (w 0x1a6424b87150dc2 0x128a11dc2710c62 0xcc42438401105e 0x15ca141c7150dc2)) (q (w 0x1f54142c29107c2 0x125c38c825b0506 0x22fc07786110d32 0x1b411d80c7020a) (w 0x1bf2141c2710c62 0xf6c38c825b037e 0x184445f82830e22 0x31c06a80ef020a))) (q (q (w 0x1b413886310476 0x1c7446e8658818f 0x3be22c845b04ca 0x1112063c0c70045) (w 0x11441a6842705ee 0x13b40c188210a9a 0x2c44ab895509d2 0x219c0dfc7110776)) (q (w 0x116c43d83a70246 0x1cc49687d50e32 0x1a6424b80230dfa 0x184405184ea8477) (w 0x56c47c89570b9e 0xee441585f10162 0x1b8432b87130776 0xe9c09187150dbe)))))) (q (q (q (q (w 0x11b2051c06d0dfa 0x1c44132c3590b2a 0xc7c18d870f0146 0x24a411d8319063a) (w 0x1f5438c845b0dfa 0x8c43d892d074e 0x1a6424b80c70d96 0x8ee07782648147)) (q (w 0x173c276835d121d 0x26940ad89570faa 0xeec1dc882b0162 0x1b8438c823b0e22) (w 0x48c06386cb0e2a 0x1a6424b86fd074e 0x6fa132c02300da 0x1bf4039831d0476))) (q (q (w 0x99445f871901de 0x48c0368023074e 0x129c34c84970146 0x12fc1f3841e8147) (w 0x21ec49683a70faa 0x1bf409c86110e32 0x31c36580a30c62 0x1c3a0dfc699092e)) (q (w 0xd240d2831d1072 0x1f4c3f6823b83be 0xd74236859b0b22 0xa5c0a185cf00ca) (w 0x1bf40df865901de 0x8c05186310e32 0x1b434c849712de 0x8ea051c0c70d96)))) (q (q (w 0x8ee01181bf80ca 0x99614a82970cb1 0x8ee132823b12b5 0x173c412835d037d) (w 0x6fc0a18970837f 0xd1411d8630837f 0x6940ef845500e6 0x3bc0df80d504e6)) (q (w 0x16ec37e82650046 0x16443e984f10fda 0x1c64077846b0b36 0x125c0518447089a) (w 0x31c365806d0d32 0xa38e2e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,282280554095039643588122443815),(2,3874194599633979097127),(3,15089733908562725388294),(5,1581239),(6,1026919682631073927),(9,1026919682631073931),(11,1982578),(13,80273610948714),(14,8782530966338704686193726175043598),(15,106115153797167),(16,3874140545991747928098),(17,46),(18,8117544776917985763467),(20,8965959893569615552647),(22,8412557571358731853959),(26,11806479219254303776797),(29,37782510941179011878084630),(30,2535581007247792759327058047754287),(31,279803768687325370805190516765),(32,827043686533867342118183862342),(37,11544125583),(39,869298644482187441),(41,7484456751704997779061102092738574),(42,9335079442972044492994),(43,990912328102273183),(45,138554706895017),(47,82209907568657337390530567),(51,122406174417886809864421391),(54,12483739734),(58,842273747041968275),(62,124257096245382),(65,1135030811424161808),(67,12886425686),(68,37783101309046414865981457),(69,1414228693244788762),(70,11142189240628413808657),(72,11879669898),(73,4317051569790614159411),(74,9335142496116613480652),(75,103366643605651),(76,65893320069447221395185694),(78,1508749307958968337),(79,14161469587),(80,4169319985712931749905),(81,12214517808),(84,873798943695323274),(85,32947102725046836117536802),(86,100065758928919),(88,100066162573335),(100,3357676757270472679438),(101,1094477526070509718),(102,1094477526070542490),(103,1094478076094898330),(107,123615100178952994481725446),(108,37783101309056312685486140),(111,37783101309046415268732945),(112,557138303620693416452764680206),(114,117570471193471488694116358),(116,133056477839526),(125,1139543761330069661),(133,1445724207648047164),(138,100617260621971),(141,1982510),(142,83570400698457),(147,76472970648196653763518603),(151,13577312604387119996945),(152,102815746965565),(165,1771099123350428139534),(167,6936768500368373817357),(175,10884056434532260864010),(180,5821333838919109726230351664373774),(181,23757471843),(182,873798942822842502),(183,873792345753075846),(184,4612122917624860860447),(185,124804368777350),(186,1657522582549143597),(187,14905419600110310195234),(188,1855601801316401200),(192,11585118260681968443421),(194,68915671624569631903293579),(195,12322825909438941618190),(196,1324087979945549830),(197,111225787599529898527817745),(200,86445059002895919177457742),(204,8966135536155247419546),(205,1139531665762640045),(206,96720965417150507980955695),(207,8560262142083443261511),(208,133605159698599),(212,3579082731498989117471),(215,13355924648406880313355),(216,133602944999571),(217,10994736881380184383498),(219,11544125578),(221,1288077327754059802),(224,25942769225122153660684405521167855167062856146970),(226,16913416316),(228,138553498378336),(238,981871590654828571),(244,1032515439619671655611281924127),(246,91277847339953085911261201),(247,282282671080404632232341659679),(251,123616834470152191827386402),(254,37783101309056311880015901),(255,1139514620849135674),(256,12886384817),(257,100949475383920686996774982),(258,12886352016),(259,1982659),(260,309519165923762285324668370958),(261,62128178864177),(263,16241524752),(264,133604757135541),(265,133605830910133),(269,134156727574675),(270,11585037196439035723823),(271,76472970648196653763477643),(272,52174511276858908223245567086349860904),(273,15570886807),(276,106397794988025603334725646),(277,14020966716625669070901),(278,63140865383266934065693321275441217602),(279,103916131229846),(280,127556704985254),(281,139102986346675),(284,10551947481162623344671),(287,9335147001363830374557),(290,1597526),(301,1491050),(306,869298644482064470),(320,139100838863020),(322,37783101309053012338401309),(324,153824246962976746927433380705441966972953),(329,1032515441575152628214060523546),(332,8265010643666361106462),(339,73148092607368896418365574),(340,6752197464743073595422),(341,15369765016),(342,2398346971951317467174),(343,86321394483224),(345,1982576),(346,1135012671898730652),(347,76473561164692741804105885),(348,9335147001362890719400),(351,76169411027718040785748122),(361,124256156696710),(362,120410617364618),(369,106115422879917),(370,14499591248083033849922),(371,1067478468093370536),(372,74054823978158554413744268),(374,1646745),(375,7158160953350030549130),(377,11585361481450796834863),(382,10588940058398791647246),(384,1945599024791339022),(386,1771099123350428106766),(391,3579082729848245289008),(392,1712329),(393,8302012201159990853766),(394,599229174639565999459586490502),(395,1089991519904424075),(401,7343049349592778218679346689310730),(402,12175328513094859710491),(403,1771099123350428106769),(404,990912328303599755),(405,12282175623),(408,139104530170044),(410,1026919683100868776),(414,1139544860908806301),(417,1585320400987488281),(436,86871620378763),(437,8412728724089973784721),(438,139101174456496),(440,13577366650333239771216),(444,1094498968896159890),(445,133055135768722),(447,1734183115005848895502),(448,1999017),(449,15938423776683032698894),(452,119861331779735),(453,109411771653779054783848495),(454,1135041812513841332),(455,134155452784792),(456,120960977617035),(458,9298262516566905512115),(472,123314123386405014953541657),(478,990912328303370379),(485,139104597278924),(500,2028478672963555933725056765018140),(501,8412728729038447247554),(505,86871082655759),(506,8412710713539151020189),(508,4169256925423617753102),(510,9335079445721964413122),(511,8412728729037172129949),(513,1441187618846318617),(515,100955857867288851299688462),(517,13577312604388730609711),(518,1135030266232520860),(519,3023201),(523,35365286459720864111280180),(532,133605428519125),(533,1982691),(534,114852565058373786924490781),(539,100062068351030),(540,15906472108),(541,819741997224288271),(548,1675403390463148084),(553,13356005721448725102634),(558,15975704552955713937422),(559,777482566437148365988521435162),(563,134706416476306),(564,13578388967448719925321),(569,3772978839979452278384916831936566),(573,134156727500967),(574,76473561128674390548431036),(575,1026919682631073959),(580,4169432588352093806640),(585,9298262511619103187123),(589,224308023181366),(591,3579060207453001211918),(597,309517351981630540618521722909),(602,134706416558269),(608,14351864145614343323654),(609,66497856896835771717288075),(610,14315123789751604543522),(611,14499591230488700059682),(612,15089887040847405711394),(613,1445705513467076639),(614,3023169),(615,3514655),(616,3547451),(617,3579064711052628901902),(620,3481873),(621,3514641),(623,37781330209935160945033242),(625,3416349),(626,539799891323565827654506766350),(627,309519165923766794971609792538),(632,3547423),(633,14647165183078376472610),(634,14794739135668052885538),(635,215511930159158),(636,27808651491857247890653213),(638,16980533464),(642,3219811),(644,11031603362225638146114),(645,710651029405472784137509625887),(647,3481903),(649,86869808095262),(650,3219787),(651,2398346971400487747601),(652,1982646),(654,3383611),(655,5301854223),(656,1134992873239355453),(657,119853277724753),(658,109412398870107956041179215),(659,23878683279856727799078929),(660,80273610948675),(665,3547457),(666,14647165200672710262850),(667,27808651491859996669722653),(668,1022604971449958754996294475818),(669,14942313105852063088706),(670,80273610948709),(671,15052993570294320398402),(673,711649014735487006),(676,1855518784564428829),(678,3481935),(679,3514703),(681,1089951383434608754),(683,1562817794536857656),(684,32342160285471891861487630),(686,3514715),(688,139104530088114),(689,80273610948720),(693,684615870421245976),(694,864776897878794299),(696,11585118278274758623261),(697,37783101309053562094321711),(699,9664471121),(700,123159866613912),(701,73449401725068868234485894),(704,34156139382775536758947882),(705,32644945066125572801159182),(706,13392899209596144156732),(711,103366643826860),(714,202866405605456),(715,12765709898993713274909),(719,11142545068429752524842),(720,105562780344367),(721,102816283836554),(722,14161502355),(723,4169450593402942357552),(726,981871585487577118),(728,1094478076094898315),(729,1135041812513890484),(730,106115422855322),(731,12214526030),(733,3383659),(737,199567870754904),(752,68915893003520062491263130),(753,1585329197751664719),(758,986395533261389980),(762,1288072926217814033),(770,138554706919593),(785,1139516821147566234),(802,12765561280206010277917),(805,837749804301860922),(806,864771402066083904),(807,3579078226246335963158),(808,12214730839),(809,14020088509750529499165),(810,986391133134307406),(814,1008886590141939808),(817,2914918868503522131982),(821,1585335794821431325),(823,1135006073687965820),(824,34155069282443883503075345),(825,4612122915974116933661),(826,3579082725447916797974),(828,869294794311385104),(831,264946674421302480245042307086),(832,37782510941179012280967216),(833,100065759387672),(835,175929444278332),(836,10551929466763308425241),(838,122407096840658888262115334),(861,9298140900131283918875),(872,864790096045736000),(884,14056981996249688064074),(885,1012721393541574235948121702410),(898,98967590600782),(923,98967590600810),(925,98967590600816),(929,1026919682631098536),(938,1139544311555899604),(939,12322934001327489499206),(940,3383583),(941,2398346971950243561486),(942,76473561164708137047490754),(943,157784281153584),(944,1288079525166702614),(947,8264979067335235330075),(948,3383599),(950,34155733486838173420216342),(951,34155733468823774910734358),(952,157786428866640),(954,100615985520787),(955,3579064711049407315990),(956,9335079443522806939842),(957,133603213631638),(959,1441214007528063023),(960,981870488190722141),(964,1288079525166702606),(965,11142315338119512449038),(966,11142671176915900153870),(969,1445717610041507888),(973,8154325639884241059904),(975,1771099121151404851214),(977,80273610948694),(978,3514721),(979,2892097),(980,176478126571600),(981,24181431311148993462222862),(982,3579078221848289452046),(984,123617277192009961460531234),(985,3383643),(987,119861331779730),(988,3416379),(989,2580767),(991,1134987379708313724),(992,10604142622),(993,16241639454),(995,14765744323),(997,16980418780),(998,869297544030929050),(999,12886392896),(1000,12215107614),(1001,3547439),(1002,16912924796),(1003,2914878330610391531537),(1004,3416445),(1005,14315123807345938333762),(1007,2892079),(1009,16241918016),(1010,16242180192),(1011,123157516910679),(1012,139104530219186),(1013,2398346971951317434382),(1014,3383631),(1015,2892111),(1016,3416411),(1017,139104530268376),(1019,111225344855148633803726895),(1020,103916131229862),(1021,1134992872366907451),(1023,133603213631654),(1025,229),(1026,3481969),(1027,1135030266030686301),(1029,67707926414583520707149968),(1034,2398346971951317467150),(1035,133603213631657),(1036,34156139261164601313984526),(1037,864770297587687439),(1038,2398346977998698528794),(1039,990912328639144095),(1040,3416427),(1041,1022417731398590602),(1043,14020088508102268911676),(1044,13577366650333239574576),(1046,7084252354570109820987),(1047,1026944424662892738),(1048,7084387452663326171179),(1049,1139544861244612796),(1050,819734300642762767),(1051,34156139337732942140547119),(1052,986391685037899935),(1054,1094498968359362743),(1055,34155991763780352464134191),(1056,2213875024314985824270),(1057,1292566082363932698),(1058,26296350451642499535708185),(1059,139104597278893),(1060,1441220604597829661),(1061,986391685037965471),(1062,13356005721448725102666),(1063,1585320401323089943),(1064,134702725243050),(1065,3579064711049407315982),(1067,12765709902292852490266),(1068,3579082731499056414794),(1069,3579082731499056414746),(1070,16376307923),(1071,3579064711052628934726),(1072,1292601816894627888),(1074,1013409982253105206),(1077,37783101295536166142435376),(1078,1900633),(1079,1585329197751697487),(1080,1134992875521056829),(1081,15975704609030874193934),(1083,1026940025743884441),(1085,1769641),(1088,139104530301148),(1090,34156139256653304165695505),(1091,1441220604597854264),(1092,1441220604597854256),(1093,16980443317),(1095,1288072926217846801),(1098,15680241428789941633041),(1099,7969556451925602828336),(1100,102266795909178),(1101,711647909250457630),(1103,14564253847),(1104,16309223605),(1105,13577312602188029493265),(1106,1360178899908419598),(1107,981870485908709403),(1108,1950085030084952078),(1111,76473561110659443088392348),(1115,6752224487990373728342),(1116,76473524235186243129000075),(1118,837756402579406875),(1119,14631223386),(1120,12322934001327489499150),(1121,864777994169081871),(1122,8966099502407942750342),(1124,986391134678106271),(1126,810742502202261534),(1127,73450287164278607306702986),(1129,27381350499),(1131,139104530301116),(1132,139104597016748),(1137,990912328639144093),(1138,1139544860908757149),(1140,1769673),(1141,12765583798204147130397),(1142,1049464071731642562),(1144,1134975281925840971),(1146,1008889886528970839),(1148,990912328102273181),(1149,15570804917),(1150,1008885488952279121),(1153,65893209479055873278173322),(1155,124806650757288),(1156,8412557571359201657000),(1160,68915671624569631903293594),(1161,68915893003520062491336849),(1162,1094478076094898346),(1163,133603213631623),(1165,100617260589203),(1166,8966144560396730990760),(1168,138554707345588),(1170,1288077326948753422),(1173,981870484633411611),(1174,16980533480),(1175,1135009369000632363),(1177,837769589873303595),(1178,711654509138894875),(1180,10588723865274370416666),(1182,355821206282387470),(1184,1982570),(1186,942158),(1187,1982542),(1189,12322780866295170981919),(1190,1441214007528095791),(1192,197919140020263),(1193,1008859096243494927),(1195,1288072927291629590),(1196,122408351372412926619615298),(1198,123315045737123898500644930),(1199,8389501006),(1202,157240296464410),(1205,12987070839973862924305),(1209,16376406169),(1211,13577312602188029632529),(1213,1026919682966642856),(1215,1288061931101593614),(1218,16980533417),(1220,11142671132935435182094),(1221,102262097961003),(1224,837756396002205711),(1227,76168156509493491732758575),(1235,864778550166159376),(1236,91280762281347831826866206),(1238,1288055334031769617),(1239,1134992875521319005),(1240,1134990677303369817),(1242,98968060395688),(1244,1711506403040542780)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574723,get4 s2574723 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574723 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6438880b10edd 0x56c0aa886d0286 0x1bf436585cf058e 0x8c38c81f303ea) (w 0x113405181e500da 0x1b2c13282c6818f 0x31c011871903e6 0x1b603680a303ca)) (q (w 0x21ba051c87709f9 0xd9c20d40c787b2 0x6fe1ed83c681df 0x1b211dc17d0501) (w 0x12640364265892a 0xea41d6853e84e3 0x6fe07181be8503 0x1cea141c3b911d1))) (q (q (w 0x1c62146c29f0546 0xf8430b4295892a 0x26432042998e92 0x76e0f981da8133) (w 0x253215ec4cd0fed 0x169416a42c78a56 0x6da170c011020e 0xbde139809105c6)) (q (w 0x223a15ec2bd1299 0x31217dc1fb0ebe 0x12543d1430d92e6 0x85410b85530637) (w 0xcbe41788e88643 0xaca199c5a10b3d 0xe962cd834d88d6 0x202a1d5c44d0669)))) (q (q (q (w 0xa6c1b682f71226 0xede1ca838e8767 0x1f0a1e3c495002d 0xdea20fc7590252) (w 0x5821bdc38d10ba 0xdec47180c3003e 0xedc10b8215041a 0x58222ac321017e)) (q (w 0x200c22a83b301f6 0xc8406180bf042e 0x5860f9882881f7 0x8c10b80fb0fc9) (w 0xece24a86ca81f7 0x1c5c2a6831d1181 0x255c1e384ed0e32 0x11563e1894700e6))) (q (q (w 0x1c3c39282890d99 0x196c2f986330dfe 0x8dc22a87210dc6 0xc8406180fb017e) (w 0x85c3f28217014e 0x18144da40fb8046 0x83410b82e306da 0x8c00f87e485c7)) (q (w 0x10e200fc0fb042e 0x12f41e6833903a6 0x176c050870c81f7 0x257c1d244398e9a) (w 0x10e4159820f0142 0xc643e1812909e2 0x112c06a83eb079a 0x16c223800d0b6a))))) (q (q (q (q (w 0x30c053892106f6 0xc8410a820d001e 0x200c48981e5042e 0x3ea02dc01f05c6) (w 0x16c41983ef08ce 0x13c10b801f042a 0x43417b405b85c6 0xb8c027815300b6)) (q (w 0x7c19080c3042a 0x16e22d8940809f 0xf1c33e89570df9 0x11aa050c59b09e2) (w 0xf1c105405b80b6 0x16e050805b0fc6 0x6da050c2170565 0x71207dc085039a))) (q (q (w 0x13c05380a100b6 0x83410b8921088e 0x85c19080c30f86 0xff40cd8054809f) (w 0x3a4226844b001a 0x10040cd400d801e 0x85c006804e80ab 0x200c0178247041a)) (q (w 0x312006c321003e 0xba4249401f90ee 0x474397402f872a 0x16e1488572809f) (w 0x1c5c365871d0c22 0x46c050c3c70e32 0x4042f0410d900e 0x34004807d001a)))) (q (q (q (w 0x43208dc2170856 0x49c19a81b5030a 0x46c215800905a6 0x85c1068247001a) (w 0x3a2086c0bd0556 0x85c1e3411d8462 0xd24032867c8337 0x25dc1ae85910fda)) (q (w 0x1bf438785cf063a 0x66c38b87190d96 0x200c08d811d088e 0x91c10b810d028a) (w 0x207c1f583b6821b 0x49c490837b0896 0x83410a880305a6 0x2f400a8009048e))) (q (q (w 0x3408682170856 0x7c2048024821b 0x2407b821f10f6 0x3a2012c803002a) (w 0xfdc45780e9893a 0x3a425d411b85e2 0x2400f889f0236 0x21ec19a40e9802a)) (q (w 0x23b4401820d08ca 0x129c251848f002a 0x434401802501d2 0x85c10a8247001a) (w 0x1564392411b897a 0x1c7a08ec63d0e8a 0x122431a872d0ab2 0x122431a411d823a)))))) (q (q (q (q (q (w 0x47608e80730c7a 0x79408e8217128d 0x11c43d833503b2 0x111c13980d50212) (w 0x128c25983d5094e 0x46c123880301d2 0x8541068023004a 0x11e10b800d021a)) (q (w 0x9b408dc87b043d 0x85c01280e9008e 0x200c0068247042a 0x4241534025821a) (w 0x25ec48840478012 0x85c49088030346 0x3a600680f7041a 0x3a41d581b503b1))) (q (q (w 0xd0419f8047081a 0x8541ca84a3003e 0x200c00680150012 0x941068921021a) (w 0xe4c0524047842e 0xbc09084a301a6 0x1812017c20d042a 0x29610b8025041a)) (q (w 0x34e3f283c7132d 0x34c07b8059005d 0x85c02380a5066a 0x200c086800d041a) (w 0xc32012c0250046 0x21c4161402f8b66 0x14ac23580478daa 0x1662768759100a)))) (q (q (q (w 0x1c343648521112d 0x16602c89570e12 0x2964ab895f0e19 0x183c38680350d91) (w 0x1b1428440d38e12 0x118401a83570366 0x6f4218846f08b6 0x6cc306850881d3)) (q (w 0x10c422d846101d2 0x3a62378357037a 0x228c07480830189 0x34c0398305008e) (w 0x13b43ac88050a56 0x29c12e8059014a 0x1b6201cc0390012 0x312023c74d03e6))) (q (q (w 0x111c01c85a102ae 0xe6004802f1242 0x9402cc1590189 0x8540068009021a) (w 0x7cc28988968107 0x18a430186410522 0xdf401180390c7a 0x9401784a30926)) (q (w 0x8340068009021a 0x20e0418217042a 0x20c1cb80f70985 0xbc2518493072a) (w 0x241068215042e 0x20e012810d001a 0x85c173842b00f9 0x20c25e88030012))))) (q (q (q (q (w 0xd3203ec20d001a 0x1684223841f0b22 0xeec0ab8159094e 0x9cc06a80c5014e) (w 0x85c25e845900fa 0x4340068009042a 0x1f604180250046 0x20c03e828307f9)) (q (w 0x200c0068015004a 0x61418b840c804b 0xc3419b844d043e 0x12d425184a1003e) (w 0x1f640180150012 0x21ec251821f0719 0x2419483cf003e 0x28200fc803002a))) (q (q (w 0x200c43d8335052e 0x99c03e801f100e 0x434011802504d2 0x85c10a820d001a) (w 0x9a4401800d0236 0x20fc3144083804a 0x28631e862f0c6a 0x1cbc30c864f0e49)) (q (w 0x1d6c1878952814b 0x139436440d383e6 0x28405280d31186 0x20c1d38277014e) (w 0x99c03e801f100e 0x434011802504d2 0x24842238215001a 0xeaa050c20d042e)))) (q (q (q (w 0x200c49080a10f9a 0x834012826904ce 0xb1c36740a1842e 0x34e4ab876f0eb2) (w 0x183c380864f0dfd 0x18ca052c0a501a6 0x18d43148603007e 0x28414d80a50c7a)) (q (w 0x9dc0538083074e 0x9a4133807d003e 0x340868023004a 0x7e10b8215041a) (w 0x7c15286051221 0x99c1348803041a 0x42a00fc217004a 0x1904319894d07c2))) (q (q (w 0xe431e86290c06 0x2401784a30902 0xe422689108073 0x9dc1be89211006) (w 0x128c1c683cf0926 0x7c1068009005e 0x434011826700fa 0x9a410b8215001a)) (q (w 0x4340048059004a 0xbe00f8215001a 0xbc10f831310f5 0x200c0128269003e) (w 0x4340068009042a 0x15dc47e872e801b 0x96006824e803f 0x1d6406e81bb0b2d))))))) (q (q (q (q (q (q (w 0x12c4289802f8f66 0xf84295852d0fb2 0x85c02689028073 0x182401fc0cf122a) (w 0x7cc4a6888904ee 0xa4401c404d8c32 0xe6295802f0c52 0x199202cc6870c79)) (q (w 0x11242ce84f50d0e 0x12c40e383870866 0x46408b86530456 0x37401784e10b5e) (w 0x65c1f0849500b2 0x16642482910586 0x12c4369845b0da9 0xfc355407d87c2))) (q (q (w 0x16bc03e8277050e 0x1643488629005e 0xf1c24c810f0072 0x7bc364402f8782) (w 0x5a409540398046 0x126401c403f81da 0x1b4201cc6d3092a 0x15ea02cc58f053a)) (q (w 0x205c02c82a1122e 0x18a401c86ab042e 0x126430586910d8e 0x233a01cc02f078e) (w 0xa8406785b101e6 0x1661e382170782 0x14ac125875912c9 0xafc06a8023009a)))) (q (q (q (w 0x12a41e080590c06 0x85c0be8039005e 0x26b4011404d878e 0x1a944b5856f09e2) (w 0x116c2a2832480b3 0x8b429a83c3078a 0xd7c1b183a90732 0x16e420d841910de)) (q (w 0x1a4c24a855f0ade 0x1f61ec84990d3e 0x5dc12c81490bc9 0x1dfc4a68067044e) (w 0x4a409680e70046 0x1a9403e853309e2 0x18940dc80590b8a 0x181c34f86470d26))) (q (q (w 0x13434e8039005e 0x7ac00e40598932 0x130411584c50046 0x11409285330fb2) (w 0x216442d856f0ace 0xe7405b83a1109e 0x1a741ec80590166 0x1a4c31281b90072)) (q (w 0x1264026869f0c8e 0x1661ae834a808b 0x1894033c14d0159 0x147c34b40838932) (w 0x11ac18480208143 0x6cc22d8161014b 0x140428381890002 0xa2c0c984c709e6))))) (q (q (q (q (w 0x1dfc4a683050f3e 0x14ac276880503e6 0x8c000c12d0eb2 0x11435280830142) (w 0x189432386070d3e 0xbc24c81b9009a 0x19c00040458072 0x1f4229869d034e)) (q (w 0x1a940f9801d0b12 0x1a4c31284270d46 0x13624c869f0c8e 0x1d6a033c3bb10f5) (w 0x19c0588001051e 0x7cc00e807d0d3a 0x1a7c32386930c4a 0x84c48e86a50932))) (q (q (w 0xf1c1e08023009a 0x282000c4990d42 0x189430380010932 0x27c1bc40018932) (w 0x1862026c217107a 0xab43a181f3053a 0x69413b8183031a 0x163c01180cd0ffe)) (q (w 0x1292033c3c7042e 0x214411782110712 0x1ffc0c6843f123a 0x85c2c7806704d6) (w 0xf1c0268435078e 0xbc1e080450002 0xeec25340018072 0x11406386b6808b)))) (q (q (q (w 0xa2400e85e70ade 0x192431386b11322 0x8c0f986b90d5a 0x11aa022c4990d7e) (w 0x189c0f9899100a6 0x14e35c86ad0c92 0x8c029845b0d79 0x435f8045088e)) (q (w 0x9412440018072 0xa60158028804b 0xae03a81cb012d 0x5bc0b982d71079) (w 0x11648a80970073 0x4403a802b036d 0x245c32a402b8ef6 0x4a427482930dfe))) (q (q (w 0x9dc307870d0c5e 0x85c15082bf01aa 0x29c005817d0546 0x41406188c480a7) (w 0xa8415f80530202 0x85c005817d0546 0x11ec3fc40538056 0x205c3824067846a)) (q (w 0x85c3bd806700a6 0x16c448b804480a7 0xaa2029c77b00a6 0x121c23c4067817e) (w 0x1f61f683bc80eb 0x12aa022c5b10089 0x40418a408387c2 0x93c1118444812f)))))) (q (q (q (q (q (w 0x4aa04fc44d031a 0x28603081f10ebe 0x2b6151829f120d 0x12ea059c2fd0259) (w 0x160c31340ad815a 0x33e05785f2818f 0x129a069c0650bad 0x8cc19a40e98882)) (q (w 0x9fc285878881e7 0x1ca40f786c281ef 0x42e38686410e92 0x17242ed86810ba1) (w 0x1fbc437410d8b8e 0x1d2418e80c8821f 0x1c3432087290d86 0x45e47887288193))) (q (q (w 0xcc444081d70669 0x16840a541198fd2 0x75c440411b87e6 0x15dc086411d8662) (w 0x254c31a410d8ba6 0x18f403987088243 0x182414886c2824b 0x123447241498ff6)) (q (w 0x40c07f864c8297 0x21c005806c82d3 0x5be0f98022810f 0x5ce36a83590d91) (w 0x25720c2c3590d7d 0x64e20c841d06aa 0x12c411581c30989 0x66e16182c1032e)))) (q (q (q (w 0x180a0d1c3070381 0xffc3198641005e 0x2c14183eb07fa 0x18b431c86310fa2) (w 0x111c018819e805f 0x15344bb808100b2 0x7ec1ae880509b2 0x37449a86088063)) (q (w 0x21a040c92b0d6a 0x9f436440dd892a 0x6b4383419f8c1e 0x4be1ae812e834f) (w 0x1c5c417851f01c1 0x1f0c1e386e10e1e 0xc441b741b3928e 0x20ba0dac425028a))) (q (q (w 0x5fc0d981b5040e 0x73c13980d500aa 0x123c04a82a3097a 0x11b204ac84700aa) (w 0xc7440c41b383e6 0xff402a832e836b 0x156103809502fe 0x16c401589170071)) (q (w 0xe61518055122a 0x1b542e485a10315 0x7540e6891480ab 0x106c0d18418812b) (w 0x14ac2b282c30582 0x9f4274875909c6 0x171424c85ce82ff 0x139c2eb418b8016))))) (q (q (q (q (w 0x172414883e101c6 0x44403f418b8316 0xd9c26d87a501de 0x98c28e854881df) (w 0x1e9c343411184fa 0x13f4417838e8347 0xf220dbc4870146 0x18400e41bb81da)) (q (w 0x24407d406183e2 0x3ce3e580f28123 0x18ea07dc2771299 0x16c40a440c7818e) (w 0x1e9c2f141bd84ee 0x8dc13841c18efe 0x71e13f8938838b 0x1d84120823d09bd))) (q (q (w 0x19320e6c27f038e 0x14f4294801b007a 0x16fa00dc7bf0ac6 0x17a0c5c5d10316) (w 0x7d419340338066 0x73e1f783d080bf 0x75640d85a10f15 0x14620ebc1e9002d)) (q (w 0x74c46b41d98016 0x74e0ec829b06da 0x74c14d848711b1 0x10f449641d383b2) (w 0x18920ecc0170fd2 0x158400b41e5828e 0x34e069870883d3 0x5a103c48b002d)))) (q (q (q (w 0x121c00b420b88ea 0x83e1ba8016841b 0x5a109c377002d 0x86400b4217842e) (w 0x6860d080168433 0x5a10fc83d002d 0x32c00b42239102 0x84610880168197)) (q (w 0x5a0d8c1b1002d 0x1fa400b422d9142 0x8c645c8016845f 0x5a119c917002d) (w 0x1ffc00b4241922a 0x96646b8016848f 0x5a133c92d002d 0x86c00b41998332))) (q (q (w 0x9a619880168437 0x5a135c4fd002d 0xde400b423f847e 0x9ce23d801684db) (w 0x5a04bc471012d 0x16c400b42838852 0x3360668016850f 0x5a144c755002d)) (q (w 0x1fcc00b407580ea 0x28e05180168517 0x5a029c053002d 0x11400b42938ef6) (w 0xae0158016808b 0x5a014c029002d 0xae400b411d823a 0x52e0a58016852f)))))))) (q (q (q (q (q (q (q (w 0x5a08cc119002d 0x3dc00b4095812a 0x6f60de801681ef 0x5a0dbc1b7002d) (w 0x261400b404d809a 0xa6e2b686be802f 0x85610a80dd0431 0x1b4c36480830c15)) (q (w 0x296052846c8107 0x1a5a14ec465056d 0x80e35186a50406 0xa9634483af0ee1) (w 0x53413b80b10ce1 0xf42153c40504d2 0xd241f882a98632 0x35407687ed0d36))) (q (q (w 0x9fc44482fb0a56 0x7ec1ae813b0c4a 0x7ec15386a883f7 0x1714132813b0c4a) (w 0x54441a886502a2 0x1a9434b813b0c4a 0x2c404e41fb8d1e 0x27647c83190692)) (q (w 0x9940fd820d0679 0xa9c00086a8854f 0x7ec12e809d0d36 0xd74312883502a6) (w 0x5442e286a50d2e 0x2760a6813b00da 0xffc21084230061 0x2c42fa809d09da)))) (q (q (q (w 0x1a443528697106a 0x5442e28153029a 0x4ec31286950d42 0x25340f987928063) (w 0x54e0058264813b 0xa9e0a4882d0db1 0x1aaa155c3d510dd 0x1b620a4c2a70292)) (q (w 0x1b4c36a86ab03fa 0xbd20fec60b0d9e 0x200c1fe42a79006 0xade40187788567) (w 0x4a15cc803105d 0x200c3ae40139006 0xb4e40183f4858f 0xdaa171c80310ed))) (q (q (w 0x200c48442e79006 0x8c6401823085d3 0x8fa016c8030059 0x200c1f5423f9006) (w 0xbd6401847c85e3 0x28a093c803024d 0x200c23f40a39006 0xa5e401829685ef)) (q (w 0x6da08cc8030231 0x2c13841b79006 0xcfc37381b685f7 0xb0217ec26904b2) (w 0xbec31243078f62 0xb4012430d8016 0xc4624c86de805b 0x1ab4311819d0d89))))) (q (q (q (q (w 0x35422b81a5035a 0x14ac426812b0df2 0x14443b48821099e 0x67616882cd0a1a) (w 0x29c121824f0d25 0x4c43ad43138306 0x4c631186c50626 0x4c406a893d0db5)) (q (w 0x6943c586ad03c2 0x12098c19d03be 0x1644096846b0486 0x21342c485bb09e2) (w 0x78409886f908b6 0xb7416882cd033a 0x6ea098c2df05b6 0x4c20cec2cf059a))) (q (q (w 0x172a098c62b00e6 0x43c3ab41bb828a 0xb2c1ea83ef0dca 0x4ec306410f859a) (w 0x161442640e381c6 0xfc437c81bd0de2 0xb4416683d507de 0xc44349800b0d8a)) (q (w 0x9f440e41bd8dda 0x3e4356860d035a 0x2c36280d50212 0x3e637683110d26) (w 0x172c2a880651151 0x1b6c1a782e7068e 0x7cc16682cb084a 0x2c36282c90de2)))) (q (q (q (w 0x1ab40d683110d26 0x3e41e88051019a 0xe4410786f103e6 0x1a4c00586c5037a) (w 0x3e637686770622 0x14cc13588890df1 0xb340d684570b12 0x1a4c00586c505a2)) (q (w 0x4c20dec6770622 0x85c098c5a3020a 0x7cc0de86ad00a6 0xc44349800b0d8a) (w 0x1bc407c86ed0cee 0x1bc4374842c81f3 0xfbc1f886f90c1a 0x1b1416882cd07aa))) (q (q (w 0x1bb418886930016 0x85c1948130837b 0x1b140f986ed00a6 0x19dc18886930016) (w 0x116c11186f88263 0x76c002858108b2 0x6b422b85890fa6 0xb340f981310d5a)) (q (w 0xb7c16d82dd05a2 0xc44349800b0d8a 0xae437886ed0cee 0x3e616481bd01f2) (w 0x15341a3835d0375 0x116408782228263 0xb4442684510df2 0x1b943ab854b1042)))))) (q (q (q (q (q (w 0x1bb416582cd01f2 0x217a07cc6f10db6 0xb2c3728359075e 0x43e2f586f1059a) (w 0x3e40268443048d 0x19da0ddc3110d26 0x6742ad854d1296 0x6ec35680f90dc6)) (q (w 0x67616682cb0db6 0x183436f8135021d 0x1d5c2a587f111d6 0xb3c16682cb0dca) (w 0x3e437181bb0d5a 0x67431586f10db6 0x3e407186e2821f 0x67431581bb0d5a))) (q (q (w 0x4c42ad40e3821e 0x18ac08780e30792 0xb3c16682cb033a 0x1bc436d80f90dc6) (w 0x38c24a86de81c7 0x1a4075812a81c7 0x20c11186d880d3 0x9dc12c40eb835a)) (q (w 0xc7407583d509f2 0x6b404186d90c16 0x18a40a281d48107 0x15740df86cf0472) (w 0x16242c387d309e2 0xc7404184590716 0x1e409940838c16 0x3ae421812880f3)))) (q (q (q (w 0x6341c0820b0491 0x1544114409f813e 0x43e09b861881f3 0x262c088823d01d5) (w 0x186435f863d01aa 0x3fc36a81070536 0x26c48d40eb81ea 0x26e01180eb0d4a)) (q (w 0x1a94075c4990e31 0xb5204dc09b0016 0xa5404d80110426 0xb040cb82208137) (w 0x3d629984d10586 0x41e397804f0831 0x4461ec87a9110d 0x1a9438c84950361))) (q (q (w 0x262c3eb40eb81d6 0x8bc21f82668263 0x1e0718006832f 0x14d20cec0e30dd5) (w 0x38c29d41bb81c6 0x6fe07187da837b 0xb920eac0e30a7d 0x38c260420b81c6)) (q (w 0x8be07184168453 0x1a32121c0e307d1 0x38c06b427d81c6 0xb26071895881af) (w 0xf2165c0e312b9 0x38c072403d81c6 0x76071801c81cb 0xa02166c0e30761))))) (q (q (q (q (w 0x38c0c9428181c6 0x5fe071817e8327 0x202030c0e300c1 0x25c14340818246) (w 0x38e091811a812f 0x18ec2ea80a10da5 0x1f5423986a48237 0x1b424c87cf04b6)) (q (w 0x45c35d8662850f 0x14ac02382c2822f 0x92c05381290eb2 0x5f415082bf01aa) (w 0x8c00586d9042e 0x8d4139417d84ee 0x85c123818d0cde 0x114125417d82fa))) (q (q (w 0x5f411ac2170466 0x8c02382ac82fb 0x9dc0808275034a 0x8cc11a81830f7e) (w 0x5f432081b1048e 0x11e00586d9042e 0x179a0bec0a70eb5 0x6c635886270d12)) (q (w 0x31e2d68513018d 0x9820d7c31f035d 0x1b4a021c25f0086 0x1254122425f9062) (w 0x1f1c1fd85ec848b 0x89c185802084c3 0x159416182c50bc6 0x70c25840218a56)))) (q (q (q (w 0x8ac3d881770eb6 0x13a43ec87590a56 0xd7433f41c3825a 0xa86005825a84e7) (w 0x64a161c27b0585 0x14ac2b284030992 0x1d6c3ac81e703d6 0x9fc05780730d12)) (q (w 0x3241cf8116859f 0x1ce416740c98246 0x2bc3b786bf0cca 0xb3e00d8022822f) (w 0x158a168c7670e3d 0x5940f1409b8136 0x226404341e382ce 0x13c42b280f885b7))) (q (q (w 0xd6c2fa80630eb2 0x134a031c4990b8a 0x18c16ec39d0746 0x18e24c8697106a) (w 0x21a16fc1e701e9 0x8423740b98172 0xa0424d402186b2 0x9ec13c802103ee)) (q (w 0xf5c402852b0d0e 0x19d43bb84ed0eb2 0xd6407682370ec2 0x10bc218846a83ef) (w 0xd441f2841a84f3 0x64e166819284f7 0x95e13d82570992 0x14ac16185910041))))))) (q (q (q (q (q (q (w 0xa040de81c28043 0x6f61ce83a9082a 0x199205ac0b50259 0x14da0b2c16503b6) (w 0xce41e541c387b6 0x4ae0bf812a8503 0x5fe3e981e30039 0x1cbc13f84cb0d0d)) (q (w 0x1adc380871f0e66 0x7e60fc82c48587 0x1ac20b8c171010d 0x5c14b4185830a) (w 0x1e04162c11d0296 0xb3604381a907aa 0x474307814b052d 0x52e0d483d507b6))) (q (q (w 0x6141668359010e 0x6a610683810a46 0x1c0438f81ef0e59 0x9a20f7c2370d6e) (w 0x15bc0ff841b07aa 0x7cc3d6817f0c12 0x1ae435a86bf1322 0xb3439241ff8246)) (q (w 0x21c2a68186859b 0x8e403984ed10a6 0xa5a0c3c0ed0046 0x61c0a542b18562) (w 0x255a0a5c20d0702 0x84039875905ba 0x21c0a5865b0dfe 0x6a40ff82cd03e6)))) (q (q (q (w 0x8341c0802303de 0x61e24c80868297 0x61c34e41a9886e 0xe8c3f6820283df) (w 0x10743bb84990aca 0x3b4043826b074e 0x7bc0d488bf05b6 0x49407b414b8296)) (q (w 0x3de091874d0046 0x9fc34381d70a59 0x61407b83590e1a 0x149435e41a98a46) (w 0x14142b2816b0b76 0xf6400084f70836 0x48c36186b10d7e 0x5bc34041d7846e))) (q (q (w 0x21c28f82dc82df 0x1c343a0866d03ee 0x3de0eb80f702de 0xc0c18583710081) (w 0x4a2020c5150416 0xe7403781bf01ca 0x10427b80f9075a 0x107420d827b07c6)) (q (w 0x1d643f688050f4a 0x14ac29785310a66 0x1ca4392827f0d0e 0x1ad432d87210dfe) (w 0x8dc16181a901ee 0x215a020c0dd0296 0x1d841a2823d0aae 0xd643a681c70f12))))) (q (q (q (q (w 0x2e43b040e581da 0x39438680ed038e 0x39621b8523030a 0x66a076c25303f1) (w 0x8a42be817702ea 0x39e073822b04fa 0x19d2037c06f0169 0x3b403780e70172)) (q (w 0x13c440287d900d2 0x15bc2b485670a66 0x1afc34783d90836 0x1ae432486c30d62) (w 0x1be0b886a880d3 0x1f54088823d0075 0x52c072806900de 0xee02080dd117e))) (q (q (w 0xb4439981cd0d39 0x10401d86b70e3e 0x166a01dc0dd0296 0x760f98161003a) (w 0x15bc4c881f302fd 0x9ac1d385e30046 0x10635886b90246 0x1b0c01189910039)) (q (w 0x61406e86bd0082 0x48c35c86490d7e 0x1060958618803b 0x5240d14069917a) (w 0x1be1ea82d310de 0x11bc3a0817f0b35 0x2d603981f310d6 0x48c1ea82d300d1)))) (q (q (q (w 0x102034c7390cca 0x199409188bd135e 0x34412640418e72 0x4741df80f3032e) (w 0x8341c082b70506 0x112c13340b984d6 0x1bc03440b98172 0x6f408b82ae80d3)) (q (w 0x3d42b780f906aa 0x20542eb81eb03ce 0x262c020827f0fae 0x1cc33287390e9a) (w 0xe0a020c32d0046 0x7cc05a842f02fe 0xa9c020806f86b2 0x8c03980690506))) (q (q (w 0x37405c8087046e 0x1062020c03b003a 0x15bc07c827b037a 0x20540f581e701ea) (w 0x1ce43a6898b04fe 0x1db2034c0730cca 0x1cc034835905ba 0x6743dd822080d3)) (q (w 0x162429581af0582 0x79c0b580f50a72 0xb2440a857503d6 0x1d344c582cb04fe) (w 0x1cc33287390e8a 0x1cc037806907aa 0x2e402082ff0046 0x7406e8087046e)))))) (q (q (q (q (q (w 0x98416740418076 0x3e00780150032 0xf541fd819f061d 0x222c223809c802b) (w 0x88c382827708b2 0x7cc00a811d04d2 0x9ac1c083a70046 0x10c1914015841a)) (q (w 0x15d42a2822502d6 0xf8c16481bb045e 0x26e4256846907ca 0x16ec3ec88050f4a) (w 0x14b429785310a3a 0x9fc4af86870a56 0x1c0c38480150e1a 0x37400780410e0e))) (q (q (w 0xec1e08123003a 0x9dc22582f4801f 0x7cc0d6881504ce 0x1cb410680230242) (w 0x8940c040198dce 0xd5c1a9822f0486 0x584011401d870a 0x201441384ad003a)) (q (w 0x14b4297851d0fb2 0x72413f86870a56 0x1cb439780190e66 0x1cac35b83c10246) (w 0xec00780dd0e02 0x127c21d8022801f 0x1a5c21b80870033 0x3c04384990246)))) (q (q (q (w 0x1ee406d845e803b 0x48c21d897f09d2 0x17a01dc68f0c0e 0x171435289330162) (w 0x1aa4135815b0776 0x21c24c81fb0076 0x374091800b0046 0x6400584368077)) (q (w 0x61c34e8697010e 0x66091800b0076 0x1c8a003c00711a5 0xee3a486170ae2) (w 0x106011889b1351 0x10e0c3800b0d45 0x1fc437811304c5 0x1ee426d87a501de))) (q (q (w 0x7d43c5850d0a22 0x8c49980650d4a 0x10c34781390c0e 0x50c2e2869706b6) (w 0x61c34e80190c4a 0x7140f240438016 0x6600580190086 0x592021c1370291)) (q (w 0xa3c052405f82ce 0xaac111406988b6 0xaf429884590f4a 0x116441b406f929a) (w 0x9dc134825907aa 0x113c1a4406f80de 0x234097806506ba 0x2d60fa81ec814b))))) (q (q (q (q (w 0x18d431e806f0c5d 0x269c0fe40b98c52 0x2942ed40db8112 0x1e2406740e58e92) (w 0x25fc2ee40cf825a 0x3b600c825e81cf 0x15ba077c0f50add 0x89c03440f385be)) (q (w 0x3d63db826a80d3 0x3de10c821303d1 0xac200dc01b0cb9 0x28c1768381053a) (w 0x192a051c20d047e 0x1200dc0190036 0xf7c1ee82ad0612 0x209c0b081ad013a))) (q (q (w 0x1874309861708b6 0xdcc049409d83e6 0xec14c8645095e 0x7434e403b8e46) (w 0x71400c86910c4a 0x230c24f8086803b 0x3c36486cf02e6 0x3e011801d0032)) (q (w 0x18ec01e80b90c81 0x18dc314863d0c6a 0x374011800f0c4e 0x69c358400f8032) (w 0x740cf881c803b 0x24e00c86b1114e 0x19fa05cc8730601 0x20c09b85a11036)))) (q (q (q (w 0xf4162870c8107 0x1ac438187070126 0x1dc09940f983e6 0x446326816900ef) (w 0x1e412880d50115 0x2d42e48111031e 0x178c2b787d309a2 0x1b4c07b826b074e)) (q (w 0x22c06d86d88117 0x37400786d301da 0x1a4436486ab0046 0x22e00c8173038a) (w 0x6436480830d55 0x8c06e86d30107 0x36e007801902e6 0x9ac2bc81b70795))) (q (q (w 0x172409b81fd041a 0xd0c2b787d3016a 0x22c36980bd0bd2 0x1a440b980db0d9a) (w 0x6435586c70d92 0x8c06e800f038a 0xf4351408b810e 0x1a7c34b806f0d52)) (q (w 0x22c06e81c50d1e 0x28c1c740b58046 0x83400a809301f2 0x1b74383803d0e1a) (w 0x37400c86b10e06 0x56011808b03e6 0x5241a181350bcd 0x116c2cc82bd0f4a))))))))) (q (q (q (q (q (q (q (q (w 0x6436186bd02c2 0x82051c06f06b2 0x15443f687d300be 0x15ac300402183e6) (w 0x6c0a4832b057a 0x4cc07f810301e2 0xebc1cd80b900ba 0x1bc1ac81f30032)) (q (w 0x22c05a8015001e 0x6e06e8023010e 0x60c444892f03b5 0x15bc12785330fa6) (w 0x7cc00d80db8bc6 0x5400780a300de 0x8c043808b016a 0x17dc01e401b81ba))) (q (q (w 0xf61d789b111ea 0x2534444804301c9 0x15a429987d3100a 0x2f401e85e30ade) (w 0x8403781f30032 0x2d400a800f0146 0x37401180870116 0x19409e810c8043)) (q (w 0x641cd803d0172 0x28c037835903e6 0x22c05a8015001e 0x6c06e8023010e) (w 0x28c01080db0042 0x7cc05a801500de 0x3c01180870116 0x40c03b401581ba)))) (q (q (q (w 0x34c43983828037 0x1c2400c801f0b42 0x8c04381c50d4a 0x6c0544021802a) (w 0x5435280eb0de6 0x6e010800f038a 0x262c18e81c3021d 0x8400d87250e8a)) (q (w 0x1c2435f80190daa 0x6e011800f002a 0x1cec08381b901dd 0x112c1e5888b07aa) (w 0x9ac11883810af2 0x6436a8739041a 0x8c4c580bd0d7e 0x30c2b1810301ba))) (q (q (w 0x3ac0e286a50036 0x19aa010c015001e 0x843a6867301e6 0x1b5439c856d0c32) (w 0x2f402786bf0032 0x1a94007801b1316 0x8c00a80dd038a 0xd0c3ef808c8043)) (q (w 0xf6384801f0bae 0x84392831d0385 0x262c01e81370c32 0x6c05e85fd0e8a) (w 0x1afc3848023010e 0x6400a86a50daa 0x922007c00f038a 0x14ac0c1851d05e6))))) (q (q (q (q (w 0x6b40f9894d055a 0x9fc17e8732802b 0x8c396801504ee 0x1a7435b86cf0e5e) (w 0x71400c80dd001e 0x6e06f818a801f 0x862e380a50d79 0x1ad435e808101c1)) (q (w 0x1c8a01ec6271322 0x6b43ac863b0472 0x7cc4a6881d0a56 0x3b4422860a8087) (w 0x6435586290bd2 0x1a2403980e6809f 0x20a41a7842480ef 0x1dc31d802f0c82))) (q (q (w 0x1d6440281910362 0x7cc4a6852b0a5e 0x641358149009e 0x3c01180dd010e) (w 0x9dc1348148805f 0x23c003408b8032 0x6b410e881d0a72 0x1e3431d806b00e2)) (q (w 0x6440d8805f00ee 0x14ac3ac87690a3a 0x22c02781f3129a 0x55c01783b905e2) (w 0x3c011808702a2 0x1e6c154400781ba 0x38c04487ab01aa 0x172407686d306ba)))) (q (q (q (w 0x104c35586290d92 0x642d083c1001e 0x101c4c4404f87e6 0x1d643b487ed0082) (w 0x642d0808702f2 0x106011800707e6 0xfc417882ed02b9 0x64020834f084a)) (q (w 0xc9a020c007001e 0x742f785cd015e 0x166c28780a4803b 0x1af40bf84ed0aa2) (w 0xfcc35c81b10b8e 0x154402c405f803a 0x1a242fb85bd02fe 0x9a40724059924a))) (q (q (w 0x14ac343888904ee 0x1d64402850f0a9a 0x7402f805909da 0xbe4055405987e6) (w 0x11bc40a877f0806 0x14ac2c8834b0366 0x1da41ae81ad0a9e 0x1e342e0863b0a22)) (q (w 0x189c30f862f0bbe 0xee41dd82f100b2 0x16841f9804f0082 0x3740438019000e) (w 0x1b4a003c00f0046 0x18a446186cd007e 0xfe0e280190d56 0x640a482b30115)))))) (q (q (q (q (q (w 0x6c40ee80428083 0x1044a6852b0eb2 0x55c01783b90126 0xfc0f9808702a2) (w 0x8c06e800f000e 0x6c040811a805f 0x24c04c8149007a 0xbc01f81f30032)) (q (w 0x3740e2826b0216 0x6e0038023001e 0x7cc02f8861019d 0x31c317403d87e6) (w 0x42c00d814d007a 0x7cc04381c504d6 0x3740078007007e 0x6e011802f07e6))) (q (q (w 0x18cc2e082730c75 0x10e1f986270c5e 0x16401e82b30191 0xee41dd8043003a) (w 0x7cc01783f30036 0x3740438007007e 0x22f2003c00f0046 0x1f5c42085d702a2)) (q (w 0x9ac4c5874d04fe 0x6436a800f01ba 0x49431e87090d7e 0x87200dc0070046) (w 0x7ac0a880030536 0xdfc199840303ce 0x1ee4287852b060a 0x13b43ac898b0e8a)))) (q (q (q (w 0x1254057868909d2 0x3c1dd80870bfa 0x6436a8739038a 0x49431e87090d7e) (w 0xe00d80070046 0xa1a003c00f028a 0x6434b85c506ba 0x1b6200dc007038a)) (q (w 0x1b242e486d30112 0x1ac200ec0190d56 0x6940a740218042 0x1943eb812f00fe) (w 0x1754383873706ba 0x201426c8021002a 0x14ac29787690fda 0x21ec116801d129a))) (q (q (w 0x9ac0a482b50036 0x8c10285a10276 0x6406e8003001e 0x24cc3eb401b800e) (w 0x6434886970b8a 0x1040118007038a 0xc09d801b0772 0x2a2017c00f01ba)) (q (w 0x57c0c4403d81ee 0x1fac1a481ab032a 0x1943eb89770066 0x175438385fb06ba) (w 0x201426c8021002a 0x14ac29787690fda 0xbc01e801d129a 0xae4020832d00fa))))) (q (q (q (q (w 0x168400d83b90776 0x641e0813b0046 0x374001800f038a 0x24cc293401d800e) (w 0xc434b85c50c0e 0x71400c86910d1e 0x1b4c1ae8082805f 0x6436485c90d9a)) (q (w 0xe043fc82968067 0xacc08e82690886 0x5201ec289041a 0x1ac4383870d04fe) (w 0x5401d809c807f 0x1f64402802101ca 0x1da428e87ed0f66 0x2534295852d0a5e))) (q (q (w 0xf401f813b0292 0xed41dc80870066 0x74011802f0036 0x71400c80dd000e) (w 0x4c200dc003001e 0x1b54007813b0536 0x175c00187090032 0xe011801b000e)) (q (w 0x5403a827f0df5 0x8c04386ef092a 0x1a5436386af0de6 0x6400182d905ae) (w 0x9ec0c94003838a 0x3e07a8074800f 0xa00ac14500f5 0xa7c001401984ba)))) (q (q (q (w 0x7608480028037 0xa010c1050005 0x3f4001402f8202 0xee13780028067) (w 0xa01ec2750005 0xa8c001403f842e 0x10e10f80028083 0xa027c0cb0005)) (q (w 0xba400140599072 0x1ae120800280bf 0xa038c2470005 0x86c00140758332) (w 0x1ee15f800280ef 0xa03ec5a30005 0x334001407f91f2 0x15e02b80028103))) (q (q (w 0xa041c1270005 0xb8400140878b1e 0x600c80008113 0xa00cc0530005) (w 0x340014025804a 0x14e1498002801b 0xa022c0450005 0xa4001408b9096)) (q (w 0xe601c80028053 0xa046c0ad0005 0x134001408f812a 0x24e0e98002809b) (w 0xa04ac8c90005 0x8cc0014097812e 0xb601680028133 0xa04ec28d0005))))))) (q (q (q (q (q (q (w 0x11c001402b8056 0xe11a8002808f 0x1fe18c83d500fd 0x28e3ea8001117d) (w 0x12643e880630d39 0x1b200fc01f00da 0x63401240638146 0x29600583b28147)) (q (w 0xe9c055c0e90049 0x5fc2b740ad8bc6 0x12543888713015a 0xfe2057c1f300e6) (w 0x1a60f987eb00d2 0x251400580af0765 0x2be14a802304ca 0x7cc039817d04a1))) (q (q (w 0x6c368870505ee 0xe402f808704ee 0x294132405f8016 0x120c3d884ac810f) (w 0x25440ca80050afe 0x1a4205835706a6 0x1c7432b845b02c2 0x166c2dc82790e2e)) (q (w 0x21c0f9849508ba 0x28c02f823700e6 0x25140118265015e 0x27411d873a800b) (w 0x1414a40698072 0x1f4c4528024800b 0x21e0f980ad0ade 0x8ea002c0050f81)))) (q (q (q (w 0xe4466801b8036 0x9dc0d2803a813b 0x29c006875b060a 0x7ac12b8306801b) (w 0x14ac2b2800703ce 0xf4c028803c800f 0x1dd4054403b85aa 0x1c44043805d116e)) (q (w 0x20c37e87190d96 0x1b400280230146 0x173c0328086807b 0x1bf438c86cb0e22) (w 0xf624a803c80bb 0x1c3a02dc3e700b5 0x169c1ec8277012e 0x7cc38b845b106e))) (q (q (w 0x1bf438c87a306b2 0x12541d987110e3a 0x21c10a8114810f 0x30c03c805c810f) (w 0xf40028023010e 0x1201ec49504ca 0xf401780330152 0x16201ec00504ca)) (q (w 0x25340ef8277034a 0xf202cc5330fa6 0x54099403d82a6 0x140518082802b) (w 0x166c02c870e80bb 0x1941ae812f0412 0x1c5c38e85cf08b6 0xecc24a86fd0e32))))) (q (q (q (q (w 0x8c00280798b42 0x99418d814500ba 0x5202ec005007a 0x99402e80110182) (w 0x1e2008c03d000a 0x9940a2802d0072 0x8c002803d0022 0xf40a380048023)) (q (w 0xbc05440118022 0x99400280110066 0x255c0538052800b 0x4600280190046) (w 0x1b242f481730549 0x23408c40158d9e 0x83400b838f0067 0x1a7421b849e802f))) (q (q (w 0x1b424c843b0d2e 0x1a9201cc7d10046 0xae4200826901f6 0xf6002802304d6) (w 0xf43ea80350d49 0x4b430387590a56 0x1f3c24c843b0062 0xe4011806d0162)) (q (w 0x5436540358fa2 0x60c03840158046 0x1401181f303c2 0xf601f81d88073) (w 0x14a02ec005006a 0x1cbc39c8007001a 0x78c02e80470bfa 0x143c3ac80150072)))) (q (q (q (w 0x64039801109da 0x1e0118035000a 0x18f43fb840f0bc5 0x18d431883af0a26) (w 0x11c00385df0c52 0xd400c802300ba 0x143c01c4007800a 0x8c008807309da)) (q (w 0x14a006c0050032 0xa0c1734015818a 0x12c404283d50073 0x176002827703a2) (w 0x1ac04884230071 0x13c047802700ba 0x24014818f005a 0x20143668055002a))) (q (q (w 0x13a427680010fb2 0xac36580190022 0x28c02f804708b6 0xd401180070c52) (w 0x4636986d5000a 0xfc029836900f9 0x26404d4015800a 0x11c0008725003a)) (q (w 0x1438c80a300d2 0x4400a8007001a 0x2642a1400d806a 0x11c0008633003a) (w 0x1401580a3013a 0x18c401a8015000e 0x6d43664007801a 0x172440d805706ba)))))) (q (q (q (q (q (w 0x51422c83390b42 0xee415c82b3058e 0x1b4c364820d04d6 0x3601180050daa) (w 0xfc04a82ef00a5 0x6c00b4011800a 0xf5402b4015800a 0x4413b805101b2)) (q (w 0x1401f80950116 0xf642e18524802f 0x5c02686cd084e 0x1b543698015008e) (w 0x1f3c3648007000a 0x17a436786cb075e 0x23ec21e8074802f 0xfc010808b00f6))) (q (q (w 0x1342218070804f 0x3409d80270053 0x1c3e78017000a 0x1a8c41486a8801b) (w 0x7042b48255100a 0xd640f983af0686 0x19443f385b70d06 0x8c006806d002a)) (q (w 0x73c14084b6802b 0x5e002820d07de 0x5c2cd81610d51 0x84352805906ba) (w 0x171403281f10d46 0x9c40118697028a 0x5e0038015001a 0x116413b88850b89)))) (q (q (q (w 0xacc1638269028a 0x14106826b0772 0x9e01186a503e6 0x1a6c01382850d51) (w 0x1a8c01886070d4a 0x8c00682710d2e 0x560038015002e 0x5e002809f0105)) (q (w 0x5ec10080370109 0x104415d82eb0676 0x83c08f8163002e 0x12c024803b00ae) (w 0x22c00481cb00a2 0x1c0108011012a 0x260028015007e 0x4600a800500a5))) (q (q (w 0x81c10887b70949 0x28c0388013087e 0xbc04081cb009a 0x30c06080451046) (w 0x54003804d0022 0x52004c009000a 0x1fe2008c005007a 0x168415d82ad0306)) (q (w 0x6940e582770276 0xfc04a808b028a 0x440148023000a 0x540068007000a) (w 0x16540b040078012 0x3604980068013 0x1a008c2fb000d 0xa940364013861a))))) (q (q (q (q (w 0x225200ac02306b2 0x255c2e284ed03ea 0x5434e80b102b6 0x1aa435186a508b6) (w 0x4c00886970bca 0x1c011800d0016 0x11b40fa8678801b 0x1a94150845b086e)) (q (w 0x2c34e86a90046 0xf9c20c8569100a 0x24c03686a9075e 0x71430385e50d3a) (w 0x1c005800d0272 0x1e003800d028e 0xb8c1c083f70065 0x1400d826b041a))) (q (q (w 0x1fc059400d800e 0x181c34b80730eda 0x22008c02300b6 0x1aa4008839d086e) (w 0x8c35186a5001a 0x9c434e869100da 0x1403786968013 0x1a4403180230d4a)) (q (w 0x1f4400482710d3a 0x46002803c8013 0x5b40d2801d0101 0x29c05f818306fe) (w 0xfc003824b004a 0x1400c802300e6 0x110c13640138112 0x1c12580250176)))) (q (q (q (w 0x240028013007e 0x72c06881a08027 0x18ca00ac007000a 0x54040801d0002) (w 0x19c0018631008e 0x1c12580250022 0x240098005007e 0x141dd826a8003)) (q (w 0x752001c001000e 0x12b41b28361070a 0x116c0b0842d01ae 0x145c05086a5016e) (w 0x184148859b0b72 0x1a8c2e286070d52 0x1264323869f0062 0x8c0ab806d0f9e))) (q (q (w 0x1f4400080070006 0x1c1dd80aa8007 0xa2a000c0030002 0x96421e833f05c6) (w 0xa5c08e8041001e 0x83400d838100ee 0xe0028007001a 0x96c3ea805b0c0d)) (q (w 0x1c3f381350932 0x1f3c328802300da 0x504000800300da 0x14a001c001000e) (w 0x140008003017a 0x5540034001800e 0x2c00f40038002 0x1c09f80030002)))))))) (q (w 0x1c00081590002 0x2001c2d90003 0x914021400585ae 0xc00081c50d2a) (w 0xa 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h59 h80 h92 h95 h107 h115 h119 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u51 := (R u115 Z2594 115)
  have u55 := (R u119 Z2806 119)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u115 Z2837 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2843 115) 119) 127)
  have u103 := (R u127 (R u119 (R u115 Z2849 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2850 115) 119) 127)
  have good : Claims4 f s2574723 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z1230 u87 87) u120 120),Z2369,Z3939⟩,⟨(R Z378 u16 16),Z1506,Z2965,(R Z4025 u87 87)⟩,⟨Z658,(R u34 Z1800 34),Z3500,(R Z4105 u103 103)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z2131 34),Z3801,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u1 Z100 1),(R u18 Z1290 18),(R u80 Z2474 80),Z3962⟩,⟨Z460,Z1534,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z4043⟩,⟨Z722,Z1872,Z3594,Z4125⟩,⟨(R u82 Z1000 82),(R u59 Z2186 59),Z3849,(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u59 Z1357 59),(R u119 (R u115 Z2627 115) 119),Z3980⟩,⟨Z550,(R (R (R Z1629 u16 16) u31 31) u64 64),Z3317,Z4062⟩,⟨(R u80 Z810 80),(R u98 Z1949 98),Z3661,Z4151⟩,⟨(R u18 Z1088 18),Z2276,Z3897,(R u18 Z1088 18)⟩⟩,⟨⟨Z308,(R (R Z1470 u31 31) u61 61),Z2767,(R Z4007 u117 117)⟩,⟨Z626,(R u34 Z1719 34),Z3451,(R Z4082 u107 107)⟩,⟨(R u80 Z826 80),Z2027,Z3745,(R u80 Z826 80)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2339,Z3921,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1235,Z2375,Z3945⟩,⟨(R u1 Z408 1),Z1512,(R u124 Z2994 124),(R (R Z4030 u87 87) u120 120)⟩,⟨Z664,(R u34 Z1811 34),Z3525,(R (R Z4110 u103 103) u120 120)⟩,⟨(R Z941 u51 51),(R u98 Z2145 98),Z3809,(R Z941 u51 51)⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1302 18),(R Z2512 u51 51),Z3966⟩,⟨Z513,Z1539,Z3177,Z4049⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1887,Z3613,Z4132⟩,⟨Z1032,Z2224,Z3861,Z1032⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R Z2671 u51 51) u60 60),Z3985⟩,⟨Z565,Z1659,Z3328,(R Z4067 u103 103)⟩,⟨(R u80 Z814 80),(R (R Z1982 u47 47) u55 55),Z3680,(R Z4161 u117 117)⟩,⟨(R u82 Z1103 82),(R (R Z2302 u47 47) u61 61),Z3903,(R u82 Z1103 82)⟩⟩,⟨⟨Z315,Z1479,(R (R Z2880 u55 55) u64 64),Z4011⟩,⟨Z632,(R u98 Z1731 98),Z3462,Z4089⟩,⟨(R u18 (R u1 Z838 1) 18),Z2033,Z3761,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1186,Z2351,Z3925,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1265,Z2381,(R Z3950 u107 107)⟩,⟨(R u1 Z424 1),Z1516,(R u124 Z3004 124),Z4035⟩,⟨Z680,(R u98 Z1836 98),Z3542,(R Z4115 u107 107)⟩,⟨(R u18 Z971 18),(R u98 Z2157 98),Z3826,(R u18 Z971 18)⟩⟩,⟨⟨Z141,(R u82 Z1322 82),(R u34 (R u18 Z2560 18) 34),(R Z3970 u107 107)⟩,⟨Z522,Z1545,(R (R Z3201 u61 61) u64 64),(R Z4053 u103 103)⟩,⟨(R u80 Z751 80),(R u34 Z1918 34),Z3618,Z4138⟩,⟨Z1044,Z2236,Z3874,Z1044⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1393 u95 95) u123 123),(R (R Z2721 u55 55) u61 61),Z3992⟩,⟨(R u80 Z598 80),(R u34 (R u1 Z1669 1) 34),Z3339,Z4072⟩,⟨(R u80 Z818 80),Z2013,Z3688,(R u80 Z818 80)⟩,⟨(R u82 Z1113 82),(R (R Z2326 u111 111) u125 125),Z3908,(R u82 Z1113 82)⟩⟩,⟨⟨Z319,(R (R Z1496 u95 95) u125 125),Z2912,(R Z4017 u87 87)⟩,⟨Z648,(R u98 Z1739 98),Z3467,(R Z4095 u120 120)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2064,Z3765,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1190,Z2359,(R Z3929 u107 107),Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1277,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3957 u120 120)⟩,⟨(R u65 Z447 65),Z1529,(R u63 (R u59 Z3037 59) 63),(R Z4039 u107 107)⟩,⟨(R Z695 u16 16),Z1852,Z3579,(R (R Z4120 u107 107) u120 120)⟩,⟨(R u18 Z983 18),(R u59 Z2173 59),Z3831,(R u18 Z983 18)⟩⟩,⟨⟨Z194,(R u59 Z1345 59),(R u98 (R u82 Z2586 82) 98),Z3974⟩,⟨Z531,Z1551,(R (R Z3225 u125 125) u128 128),Z4057⟩,⟨(R u80 Z806 80),(R u98 Z1937 98),Z3633,(R Z4145 u120 120)⟩,⟨Z1076,(R u124 Z2266 124),Z3879,Z1076⟩⟩,⟨⟨Z281,Z1411,Z2753,(R Z3996 u107 107)⟩,⟨Z620,(R u98 (R u65 Z1695 65) 98),Z3395,Z4078⟩,⟨(R u80 Z822 80),Z2019,Z3735,(R u80 Z822 80)⟩,⟨Z1126,Z2332,Z3915,Z1126⟩⟩,⟨⟨Z331,Z1501,(R (R Z2959 u123 123) u125 125),(R Z4021 u87 87)⟩,⟨Z653,Z1751,Z3493,Z4101⟩,⟨(R u82 Z906 82),(R Z2112 u107 107),Z3793,(R u82 Z906 82)⟩,⟨Z1200,Z2364,Z3933,Z1200⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1231 u87 87) u120 120),Z2370,Z3940⟩,⟨(R Z379 u16 16),Z1507,Z2971,(R Z4026 u87 87)⟩,⟨Z659,(R u34 Z1801 34),Z3505,(R Z4106 u103 103)⟩,⟨Z917,(R u34 Z2132 34),Z3803,Z917⟩⟩,⟨⟨(R u1 Z101 1),(R u18 Z1293 18),(R u80 Z2476 80),(R Z3963 u87 87)⟩,⟨Z472,Z1535,(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),(R Z4045 u117 117)⟩,⟨Z724,Z1874,Z3595,(R Z4128 u117 117)⟩,⟨(R u82 Z1009 82),(R u59 Z2190 59),Z3852,(R u82 Z1009 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u59 Z1361 59),(R u119 (R u115 Z2633 115) 119),(R Z3981 u87 87)⟩,⟨Z555,(R (R (R Z1630 u16 16) u31 31) u64 64),Z3318,Z4064⟩,⟨(R u80 Z811 80),Z1959,Z3663,Z4152⟩,⟨(R u18 Z1089 18),(R (R Z2297 u47 47) u61 61),(R Z3900 u87 87),(R u18 Z1089 18)⟩⟩,⟨⟨Z309,(R (R Z1471 u31 31) u61 61),Z2778,(R Z4008 u117 117)⟩,⟨Z628,(R u34 Z1720 34),Z3452,Z4083⟩,⟨(R u80 Z829 80),Z2028,Z3756,(R u80 Z829 80)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2341,(R Z3922 u87 87),(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1259,Z2377,Z3946⟩,⟨(R u1 Z417 1),Z1513,(R u124 Z2995 124),(R Z4031 u87 87)⟩,⟨Z665,(R u34 Z1813 34),Z3536,(R Z4111 u103 103)⟩,⟨Z951,(R u98 Z2148 98),Z3813,Z951⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1303 18),(R Z2539 u117 117),Z3967⟩,⟨Z517,Z1540,(R (R Z3198 u61 61) u64 64),Z4050⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R (R Z1901 u103 103) u117 117),Z3614,Z4133⟩,⟨Z1037,Z2227,Z3866,Z1037⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1390 u92 92) u95 95) u123 123),(R u124 (R u115 Z2681 115) 124),Z3986⟩,⟨(R Z588 u16 16),(R u34 (R u1 Z1663 1) 34),Z3331,(R Z4068 u107 107)⟩,⟨(R u80 Z815 80),(R (R Z1983 u47 47) u55 55),Z3682,(R Z4162 u120 120)⟩,⟨(R u82 Z1107 82),Z2320,Z3904,(R u82 Z1107 82)⟩⟩,⟨⟨Z316,Z1481,(R (R Z2881 u55 55) u64 64),Z4012⟩,⟨Z633,(R u98 Z1735 98),Z3463,Z4090⟩,⟨(R u18 (R u1 Z840 1) 18),Z2052,Z3762,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1187,Z2356,Z3926,Z1187⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1268,Z2435,Z3951⟩,⟨(R u1 Z426 1),Z1526,Z3016,Z4036⟩,⟨Z691,(R u98 Z1837 98),Z3543,(R Z4116 u107 107)⟩,⟨(R u18 Z972 18),(R u98 Z2158 98),Z3827,(R u18 Z972 18)⟩⟩,⟨⟨Z146,(R u82 Z1323 82),(R u34 (R u18 Z2561 18) 34),Z3971⟩,⟨Z525,Z1546,Z3220,(R Z4054 u107 107)⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 Z1922 34),Z3619,Z4140⟩,⟨Z1048,Z2241,Z3875,Z1048⟩⟩,⟨⟨Z247,Z1399,(R (R Z2722 u55 55) u61 61),(R Z3993 u103 103)⟩,⟨(R u80 Z604 80),(R u98 (R u65 Z1689 65) 98),Z3341,(R Z4074 u117 117)⟩,⟨(R u80 Z819 80),Z2014,Z3694,(R u80 Z819 80)⟩,⟨(R u82 Z1115 82),(R (R Z2328 u111 111) u125 125),Z3909,(R u82 Z1115 82)⟩⟩,⟨⟨Z320,(R (R Z1497 u95 95) u125 125),(R u59 Z2916 59),(R Z4018 u87 87)⟩,⟨Z650,(R u98 Z1742 98),Z3488,(R Z4096 u120 120)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2065,Z3767,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1191,Z2361,Z3930,Z1191⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1280,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3958⟩,⟨(R u65 Z449 65),Z1530,(R (R u59 (R Z3042 u51 51) 59) u60 60),Z4040⟩,⟨(R u80 Z700 80),Z1855,Z3582,(R Z4121 u107 107)⟩,⟨(R u18 Z985 18),(R u59 Z2178 59),Z3832,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z195 1),(R u59 Z1350 59),(R u98 (R u82 Z2587 82) 98),(R Z3976 u117 117)⟩,⟨Z541,Z1552,(R (R Z3226 u125 125) u128 128),Z4058⟩,⟨(R u80 Z807 80),(R u98 Z1942 98),Z3635,(R Z4146 u120 120)⟩,⟨(R u18 Z1081 18),(R u124 Z2268 124),Z3881,(R u18 Z1081 18)⟩⟩,⟨⟨Z293,(R Z1418 u60 60),Z2755,Z3997⟩,⟨Z621,(R u34 Z1714 34),Z3397,(R Z4079 u103 103)⟩,⟨(R u80 Z823 80),Z2020,Z3738,(R u80 Z823 80)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2333,Z3917,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z1502,(R (R Z2960 u123 123) u125 125),(R (R Z4022 u87 87) u103 103)⟩,⟨Z654,Z1764,Z3495,Z4102⟩,⟨(R u82 Z907 82),(R Z2114 u107 107),Z3794,(R u82 Z907 82)⟩,⟨Z1202,Z2365,(R Z3935 u117 117),Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z1232 u87 87) u120 120),Z2371,(R Z3943 u87 87)⟩,⟨Z402,Z1509,(R Z2989 u60 60),(R Z4027 u87 87)⟩,⟨Z660,(R u34 Z1803 34),Z3517,(R Z4107 u103 103)⟩,⟨Z922,(R u34 Z2134 34),Z3806,Z922⟩⟩,⟨⟨(R u1 Z102 1),(R u18 Z1297 18),(R (R Z2482 u111 111) u128 128),Z3964⟩,⟨(R Z509 u66 66),Z1536,(R u124 (R (R Z3121 u92 92) u123 123) 124),(R Z4046 u120 120)⟩,⟨Z735,Z1875,Z3596,(R Z4129 u120 120)⟩,⟨Z1023,(R Z2192 u47 47),Z3854,Z1023⟩⟩,⟨⟨(R u1 Z212 1),(R Z1362 u31 31),(R (R u115 Z2644 115) u123 123),(R Z3982 u87 87)⟩,⟨(R Z560 u107 107),(R (R (R Z1631 u16 16) u31 31) u64 64),Z3325,Z4065⟩,⟨(R u80 Z812 80),Z1962,Z3665,(R (R Z4158 u117 117) u120 120)⟩,⟨(R u18 Z1094 18),(R (R Z2299 u47 47) u61 61),Z3901,(R u18 Z1094 18)⟩⟩,⟨⟨Z310,(R (R Z1473 u31 31) u61 61),Z2799,(R Z4009 u120 120)⟩,⟨Z630,(R u34 (R Z1729 u2 2) 34),Z3456,Z4085⟩,⟨(R u18 (R u1 Z833 1) 18),Z2030,Z3758,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1182,Z2343,Z3923,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1262,Z2378,Z3947⟩,⟨(R u1 Z420 1),Z1514,Z2998,(R Z4033 u87 87)⟩,⟨Z666,(R u34 Z1815 34),Z3538,(R Z4113 u103 103)⟩,⟨(R u115 Z952 115),(R u98 Z2151 98),Z3817,(R u115 Z952 115)⟩⟩,⟨⟨(R u65 Z128 65),(R u18 Z1306 18),(R u34 (R u18 Z2551 18) 34),Z3968⟩,⟨Z518,Z1541,(R (R Z3199 u61 61) u64 64),Z4051⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z1905,Z3615,(R Z4136 u117 117)⟩,⟨Z1038,Z2228,Z3868,Z1038⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1391 u92 92) u123 123),(R u124 (R u115 Z2682 115) 124),Z3988⟩,⟨(R Z590 u16 16),(R u34 (R u1 Z1666 1) 34),Z3335,Z4069⟩,⟨(R u80 Z816 80),(R (R Z1984 u47 47) u55 55),Z3684,(R Z4164 u120 120)⟩,⟨(R u82 Z1108 82),(R (R Z2323 u111 111) u125 125),(R Z3906 u103 103),(R u82 Z1108 82)⟩⟩,⟨⟨Z317,Z1490,(R (R Z2883 u55 55) u64 64),Z4015⟩,⟨Z634,(R u98 Z1736 98),Z3464,(R Z4093 u117 117)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2055,Z3763,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1188,Z2357,Z3927,Z1188⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1273,Z2446,Z3952⟩,⟨(R u65 Z443 65),Z1527,(R u63 (R u59 Z3030 59) 63),Z4037⟩,⟨(R Z692 u16 16),(R u98 Z1839 98),Z3553,(R Z4117 u107 107)⟩,⟨(R u18 Z974 18),(R u98 Z2160 98),Z3829,(R u18 Z974 18)⟩⟩,⟨⟨Z159,(R u82 Z1332 82),(R u98 (R u82 Z2577 82) 98),Z3972⟩,⟨Z529,Z1549,Z3222,Z4055⟩,⟨(R u80 Z804 80),(R u98 Z1932 98),Z3620,(R Z4143 u117 117)⟩,⟨Z1057,(R u124 Z2261 124),Z3877,Z1057⟩⟩,⟨⟨(R Z270 u2 2),Z1400,(R (R Z2724 u55 55) u61 61),(R Z3994 u103 103)⟩,⟨Z618,(R u98 (R u65 Z1692 65) 98),Z3378,(R Z4075 u120 120)⟩,⟨(R u80 Z820 80),Z2016,Z3719,(R u80 Z820 80)⟩,⟨(R u82 Z1119 82),Z2329,(R Z3913 u117 117),(R u82 Z1119 82)⟩⟩,⟨⟨Z322,(R (R Z1499 u95 95) u125 125),Z2947,(R Z4019 u87 87)⟩,⟨Z651,(R u98 (R Z1745 u66 66) 98),Z3489,Z4097⟩,⟨(R u18 Z890 18),Z2096,Z3773,(R u18 Z890 18)⟩,⟨Z1192,Z2362,Z3931,Z1192⟩⟩⟩,⟨⟨⟨Z88,Z1282,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3960⟩,⟨(R u65 Z450 65),Z1532,(R u124 Z3111 124),Z4041⟩,⟨(R u80 Z701 80),Z1866,Z3589,(R Z4123 u107 107)⟩,⟨(R u18 Z986 18),(R u59 Z2180 59),Z3847,(R u18 Z986 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u59 Z1351 59),(R u119 (R u115 Z2621 115) 119),(R Z3977 u120 120)⟩,⟨Z544,Z1606,(R (R Z3227 u125 125) u128 128),(R Z4060 u117 117)⟩,⟨(R u80 Z808 80),(R u98 Z1943 98),Z3639,Z4147⟩,⟨(R u18 Z1083 18),(R u124 Z2269 124),Z3895,(R u18 Z1083 18)⟩⟩,⟨⟨Z300,Z1447,Z2756,Z4000⟩,⟨Z622,(R u34 Z1715 34),Z3399,(R Z4080 u103 103)⟩,⟨(R u80 Z824 80),Z2021,Z3739,(R u80 Z824 80)⟩,⟨(R Z1152 u55 55),Z2335,Z3918,(R Z1152 u55 55)⟩⟩,⟨⟨Z353,Z1503,(R (R Z2961 u123 123) u125 125),(R (R Z4023 u87 87) u107 107)⟩,⟨Z656,(R (R Z1794 u103 103) u107 107),Z3496,(R (R Z4103 u103 103) u107 107)⟩,⟨(R u82 Z910 82),Z2117,Z3799,(R u82 Z910 82)⟩,⟨Z1222,Z2367,(R Z3936 u120 120),Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1233 u87 87) u120 120),Z2374,Z3944⟩,⟨Z406,Z1510,(R u124 Z2992 124),(R (R Z4029 u87 87) u117 117)⟩,⟨Z663,(R u34 Z1810 34),Z3521,(R (R Z4109 u103 103) u117 117)⟩,⟨Z934,(R u34 Z2137 34),Z3808,Z934⟩⟩,⟨⟨(R u65 Z116 65),(R u18 Z1299 18),Z2488,Z3965⟩,⟨Z512,Z1538,(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z4047⟩,⟨(R (R Z746 u16 16) u47 47),Z1877,Z3602,Z4130⟩,⟨Z1027,Z2223,Z3857,Z1027⟩⟩,⟨⟨(R u65 Z225 65),Z1381,Z2647,Z3983⟩,⟨(R Z562 u107 107),(R (R (R Z1654 u92 92) u95 95) u128 128),Z3327,Z4066⟩,⟨(R u80 Z813 80),(R (R Z1979 u47 47) u55 55),Z3670,(R Z4159 u117 117)⟩,⟨(R u18 Z1095 18),(R (R Z2300 u47 47) u61 61),Z3902,(R u18 Z1095 18)⟩⟩,⟨⟨Z314,Z1478,(R (R Z2802 u117 117) u120 120),(R Z4010 u120 120)⟩,⟨Z631,(R u98 Z1730 98),Z3460,Z4086⟩,⟨(R u18 (R u1 Z836 1) 18),Z2031,Z3759,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1184,Z2345,Z3924,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1264,Z2379,(R Z3949 u103 103)⟩,⟨(R u1 Z423 1),Z1515,(R u124 Z3003 124),Z4034⟩,⟨Z671,(R u98 Z1827 98),Z3540,(R Z4114 u107 107)⟩,⟨(R u115 Z963 115),(R u98 Z2154 98),Z3823,(R u115 Z963 115)⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1319 82),(R u34 (R u18 Z2557 18) 34),(R Z3969 u103 103)⟩,⟨Z519,Z1542,(R (R Z3200 u61 61) u64 64),Z4052⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1916 34),Z3617,(R Z4137 u120 120)⟩,⟨Z1043,Z2230,Z3873,Z1043⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z1392 u92 92) u95 95) u123 123),Z2710,Z3991⟩,⟨(R u80 Z592 80),(R u34 (R u1 Z1668 1) 34),Z3337,Z4070⟩,⟨(R u80 Z817 80),Z2011,Z3686,Z4166⟩,⟨(R u82 Z1109 82),(R (R Z2325 u111 111) u125 125),(R Z3907 u107 107),(R u82 Z1109 82)⟩⟩,⟨⟨Z318,(R (R Z1495 u95 95) u125 125),(R (R Z2884 u55 55) u64 64),Z4016⟩,⟨Z647,(R u98 Z1737 98),Z3465,(R Z4094 u117 117)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2060 u103 103) u120 120),Z3764,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1189,Z2358,(R Z3928 u103 103),Z1189⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1274,(R (R Z2456 u47 47) u64 64),(R Z3956 u117 117)⟩,⟨(R u65 Z446 65),Z1528,(R u63 (R u59 Z3031 59) 63),(R Z4038 u103 103)⟩,⟨(R Z694 u16 16),Z1850,Z3561,(R (R Z4119 u107 107) u117 117)⟩,⟨(R u18 Z981 18),(R u98 Z2163 98),Z3830,(R u18 Z981 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1341,(R u98 (R u82 Z2583 82) 98),Z3973⟩,⟨Z530,Z1550,(R (R Z3224 u125 125) u128 128),Z4056⟩,⟨(R u80 Z805 80),(R u98 Z1936 98),Z3632,(R Z4144 u117 117)⟩,⟨(R (R Z1072 u87 87) u117 117),(R u124 Z2265 124),Z3878,(R (R Z1072 u87 87) u117 117)⟩⟩,⟨⟨(R Z272 u2 2),Z1406,(R (R Z2726 u55 55) u61 61),(R Z3995 u107 107)⟩,⟨Z619,(R u98 (R u65 Z1694 65) 98),Z3388,Z4076⟩,⟨(R u80 Z821 80),Z2017,Z3733,(R u80 Z821 80)⟩,⟨(R u82 Z1120 82),Z2331,(R Z3914 u120 120),(R u82 Z1120 82)⟩⟩,⟨⟨Z328,Z1500,Z2948,(R Z4020 u87 87)⟩,⟨Z652,Z1746,Z3491,Z4098⟩,⟨(R u18 (R Z900 u2 2) 18),Z2109,Z3774,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1197,Z2363,Z3932,Z1197⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1286,(R (R Z2461 u16 16) u64 64),Z3961⟩,⟨(R u65 Z452 65),Z1533,(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4042⟩,⟨(R u80 Z713 80),Z1868,Z3591,Z4124⟩,⟨(R u82 Z997 82),(R u59 Z2184 59),Z3848,(R u82 Z997 82)⟩⟩,⟨⟨(R u1 Z206 1),(R u59 Z1356 59),(R u115 Z2624 115),Z3978⟩,⟨Z546,(R (R Z1628 u31 31) u64 64),(R Z3229 u128 128),(R Z4061 u120 120)⟩,⟨(R u80 Z809 80),(R u98 Z1948 98),Z3641,Z4148⟩,⟨(R u18 Z1087 18),(R Z2271 u107 107),Z3896,(R u18 Z1087 18)⟩⟩,⟨⟨Z307,(R (R Z1469 u31 31) u61 61),Z2762,Z4003⟩,⟨Z624,(R u34 Z1716 34),Z3434,(R Z4081 u107 107)⟩,⟨(R u80 Z825 80),Z2025,Z3741,(R u80 Z825 80)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2337,Z3919,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R Z377 u16 16),Z1504,(R (R Z2964 u123 123) u125 125),(R Z4024 u87 87)⟩,⟨Z657,Z1799,Z3498,(R Z4104 u103 103)⟩,⟨(R u82 Z912 82),(R u34 Z2128 34),Z3800,(R u82 Z912 82)⟩,⟨Z1225,Z2368,Z3937,Z1225⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
