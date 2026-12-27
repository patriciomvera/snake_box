import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 13825253454) (lf 155655) (lf 155655)) (lf 1384489) (lf 14027432077) (lf 3293443)) (node (lf 25840603750407) (lf 1450033) (lf 1089990970819895442) (lf 3293509)) (node (lf 118208171532435) (lf 1515577) (lf 1585320401323032608) (lf 117657408552976)) (node (lf 87971601793166) (lf 106115489988768) (lf 1657386792259289136) (lf 14362632278))) (node (node (node (lf 9597689991) (lf 123159932829786) (lf 9597689991) (lf 9597689991)) (lf 58827026571307) (lf 114363102445710) (lf 3277083)) (node (lf 113810124955783) (lf 97318524493969) (lf 14430036119) (lf 3473755)) (node (lf 50031738724379) (lf 1414163272302936090) (lf 2007269) (lf 13825064984)) (node (lf 53328528777241) (lf 43435608825863) (lf 16443662515) (lf 16912769148))) (node (node (node (lf 2885902347) (lf 1876070) (lf 2885902347) (lf 2885902347)) (lf 3288703019) (lf 132505178595533) (lf 3309863)) (node (lf 7674638256168252833928) (lf 63225878437907) (lf 14698569883) (lf 3506539)) (node (lf 102814874558603) (lf 68723839311925) (lf 1925227) (lf 117658213859356)) (node (lf 123708011454621) (lf 13490512009) (lf 942167) (lf 117660227125306))) (node (node (node (lf 112709673787531) (lf 133057014022256) (lf 112709673787531) (lf 112709673787531)) (lf 8707709976289488486540) (lf 8855378520966094717072) (lf 3391803)) (node (lf 14161207443) (lf 4094074901) (lf 123709890978005) (lf 3219847)) (node (lf 121508719763613) (lf 139100905971869) (lf 110016824881924623227781164) (lf 123155906297886)) (node (lf 1417385) (lf 129207314800843) (lf 1794235) (lf 15369502784)))) (node (node (node (node (lf 1138823) (lf 131955220676686) (lf 1138823) (lf 1138823)) (lf 3825606697) (lf 8707854109071898132620) (lf 3482023)) (node (lf 96216999387275) (lf 62125695688745) (lf 14832804051) (lf 3342667)) (node (lf 14429708439) (lf 12953526453) (lf 15101304993) (lf 15369109520)) (node (lf 18144022470681) (lf 680003) (lf 132506990739632) (lf 15033720928))) (node (node (node (lf 11208351879) (lf 128657491050586) (lf 11208351879) (lf 11208351879)) (lf 58827026554891) (lf 53331750412361) (lf 3408159)) (node (lf 7600770206283894702214) (lf 132503030849681) (lf 15101255881) (lf 3375457)) (node (lf 50029859659787) (lf 12550824107) (lf 6913024071) (lf 1875992)) (node (lf 35736342700049) (lf 118211393167559) (lf 1099011914909499570) (lf 117659421818926))) (node (node (node (lf 11476770955) (lf 16108003440) (lf 11476770955) (lf 11476770955)) (lf 4094042157) (lf 114912858284177) (lf 3440943)) (node (lf 1812127763) (lf 16308936883) (lf 53332555817037) (lf 3285391)) (node (lf 102815008776331) (lf 106115557187765) (lf 1630362445917470794) (lf 128653330300956)) (node (lf 1008911880453079184) (lf 1908937) (lf 2007225) (lf 15369453626))) (node (node (lf 112710479126669) (lf 1360113478899417102) (lf 50033483997203) (lf 3277117)) (node (lf 15944596496403) (lf 16443154611) (lf 121510733389981) (lf 3473789)) (node (lf 8117414157133615939724) (lf 9298023808194401632412) (lf 139104396091597) (lf 128653464518686)) (node (lf 1876141) (lf 1053955576194228362) (lf 1711436585663037532) (lf 133053792796736)))) (node (node (node (node (lf 1335435) (lf 123159664394326) (lf 1335435) (lf 1335435)) (lf 15637749927) (lf 1504246261309030414) (lf 3178761)) (node (lf 113809185431687) (lf 62126769446957) (lf 16443482325) (lf 3490127)) (node (lf 10330428900450345598996) (lf 1515689) (lf 133056209641634) (lf 133050571571216)) (node (lf 18144022437905) (lf 1876169) (lf 1990771) (lf 1335398))) (node (node (node (lf 13356032135) (lf 15033213024) (lf 13356032135) (lf 13356032135)) (lf 102815948431499) (lf 62127843434513) (lf 3522847)) (node (lf 114909770817679) (lf 106114751733905) (lf 1843401) (lf 3514795)) (node (lf 85231410240267290920763402) (lf 1548349) (lf 1908841) (lf 16241279000)) (node (lf 88521357631633) (lf 117661167575174) (lf 16980549875) (lf 11677777966))) (node (node (node (lf 13624270987) (lf 16913309820) (lf 13624270987) (lf 13624270987)) (lf 11611234445) (lf 132506252353741) (lf 3211569)) (node (lf 5570256915) (lf 8929061900174174208146) (lf 68725718605901) (lf 3482023)) (node (lf 8043618172539877081226) (lf 103916399665309) (lf 15906726059) (lf 10603487262)) (node (lf 417827) (lf 58829979639883) (lf 2072811) (lf 133053390143546))) (node (node (lf 1171471) (lf 97318524510351) (lf 133605092925651) (lf 3440961)) (node (lf 116560313360530) (lf 9002857885867424759956) (lf 139103053652125) (lf 9663873040)) (node (lf 1288047087694594070) (lf 1441187618913452080) (lf 9298240007368016167084) (lf 11678277678)) (node (lf 56628003282983) (lf 6241755211) (lf 16980549821) (lf 15033172035)))) (node (node (node (node (lf 2617368583) (lf 128657222615126) (lf 2617368583) (lf 2617368583)) (lf 12416524425) (lf 113813078204559) (lf 3375385)) (node (lf 96217938911371) (lf 106114751783085) (lf 5839052823) (lf 3342675)) (node (lf 17044376608779) (lf 33539064422427) (lf 958565) (lf 1335320)) (node (lf 53328528793617) (lf 125358554317000) (lf 64329148424243) (lf 16107462768))) (node (node (node (lf 109962438246537) (lf 131956428636256) (lf 109962438246537) (lf 109962438246537)) (lf 8633913991695816810658) (lf 53331750363153) (lf 3309861)) (node (lf 7674566190327676371080) (lf 7084346957107568115856) (lf 1558296054712647706) (lf 3211625)) (node (lf 102815008792731) (lf 68723839311931) (lf 16175145161) (lf 95667980976156)) (node (lf 123705863954577) (lf 7047094345) (lf 16980549813) (lf 138550143057966))) (node (node (node (lf 7453250302387237781643) (lf 16912449638) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906250925) (lf 123709085524113) (lf 3309875)) (node (lf 12013707411) (lf 3557187605) (lf 68725987057741) (lf 3252619)) (node (lf 85837127663781805736280076) (lf 139101174472885) (lf 68727060930667) (lf 105563719991326)) (node (lf 1859747) (lf 120410416455883) (lf 1990875) (lf 117660629778496))) (node (node (lf 43432789811215) (lf 96768768688294) (lf 120410953375891) (lf 3547567)) (node (lf 47830836387863) (lf 12349489302) (lf 9298154428528259072156) (lf 95667175669776)) (node (lf 88521357615255) (lf 11806208974138999439392) (lf 1974385) (lf 12886237248)) (node (lf 11745435815) (lf 15906480331) (lf 3187075) (lf 16912449603))))) (node (node (node (node (node (lf 548871) (lf 15369617486) (lf 548871) (lf 548871)) (lf 3288670247) (lf 15906611405) (lf 3326211)) (node (lf 43432789794823) (lf 35737416622125) (lf 1744981) (lf 3342661)) (node (lf 14429642899) (lf 35737953542169) (lf 193520556703776) (lf 119856431841296)) (node (lf 87971601760398) (lf 106115221553312) (lf 132507057856689) (lf 14630469667))) (node (node (node (lf 11208302727) (lf 14630559834) (lf 11208302727) (lf 11208302727)) (lf 58827831877675) (lf 113813011087502) (lf 3391773)) (node (lf 113811198697607) (lf 132503030849705) (lf 118211594469526) (lf 3490139)) (node (lf 32437673615379) (lf 1414162721943142426) (lf 7047274595) (lf 14362001432)) (node (lf 35736342732817) (lf 56630687948871) (lf 134706483585203) (lf 102266258800686))) (node (node (node (lf 5033385995) (lf 15704342629) (lf 5033385995) (lf 5033385995)) (lf 4094009387) (lf 114912858316945) (lf 3326247)) (node (lf 1204243) (lf 11289920812058490978322) (lf 990912328639266970) (lf 3539307)) (node (lf 120407060603019) (lf 68723839311917) (lf 59930565173291) (lf 119857237147676)) (node (lf 123708011454609) (lf 1712329) (lf 843863) (lf 119859250413626))) (node (node (node (lf 95118293049483) (lf 138554572243056) (lf 95118293049483) (lf 95118293049483)) (lf 1433647) (lf 8855446076609772716176) (lf 3473723)) (node (lf 12013756563) (lf 12416622771) (lf 123709890977997) (lf 3375485)) (node (lf 6936696433977169445004) (lf 139100905906333) (lf 139104396091627) (lf 10604027934)) (node (lf 1482921) (lf 120410416439435) (lf 1135040162709586106) (lf 12885737536)))) (node (node (node (node (lf 1204359) (lf 133054732320846) (lf 1204359) (lf 1204359)) (lf 11879653543) (lf 1695823) (lf 3514795)) (node (lf 113809185431691) (lf 35737416622097) (lf 1810645) (lf 3359055)) (node (lf 14429642887) (lf 1515701) (lf 15101206689) (lf 9664512016)) (node (lf 18144022470673) (lf 11953940565911115726914) (lf 132506990543024) (lf 1335397))) (node (node (node (lf 13355835527) (lf 131956025983066) (lf 13355835527) (lf 13355835527)) (lf 102816082665643) (lf 44535523123217) (lf 3440927)) (node (lf 7600842263877932630150) (lf 106114751766673) (lf 1843415) (lf 3408225)) (node (lf 50031738740763) (lf 12550824091) (lf 6913024039) (lf 835608)) (node (lf 53328528744465) (lf 113812943986823) (lf 2007157) (lf 119858445107246))) (node (node (node (lf 13624254603) (lf 16241279077) (lf 13624254603) (lf 13624254603)) (lf 7315365933) (lf 132506252353743) (lf 3457327)) (node (lf 3422740499) (lf 12550824083) (lf 68725987057755) (lf 3375473)) (node (lf 120407194820747) (lf 106115557187757) (lf 1630362445917470762) (lf 131951865233436)) (node (lf 1008911880453062800) (lf 1646729) (lf 1908921) (lf 12483084346))) (node (node (lf 112711552868493) (lf 1360113478899384334) (lf 50033618214931) (lf 3350935)) (node (lf 46730922074131) (lf 12685090997) (lf 123709890928797) (lf 3506557)) (node (lf 8117414155484147122316) (lf 9298010295745849426076) (lf 139104396091565) (lf 131951999451166)) (node (lf 1876149) (lf 1053962173263995018) (lf 1711436585663037500) (lf 138551351017536)))) (node (node (node (node (lf 1335443) (lf 14362124374) (lf 1335443) (lf 1335443)) (lf 12416589993) (lf 1504245711217672206) (lf 3211529)) (node (lf 96217938927759) (lf 62126769446953) (lf 14832803989) (lf 3539279)) (node (lf 10330428900450345582600) (lf 12953526453) (lf 827491) (lf 138548129792016)) (node (lf 35736342749209) (lf 1745101) (lf 7852679267) (lf 15704342563))) (node (node (node (lf 7305658333200028598407) (lf 15369764960) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 102816082649227) (lf 62128917192781) (lf 3178789)) (node (lf 114910844559497) (lf 132504104607913) (lf 123159665344712) (lf 3539297)) (node (lf 85232590957988797898440714) (lf 35738222026805) (lf 62129454243913) (lf 16912449560)) (node (lf 106113677910173) (lf 1646665) (lf 16443662549) (lf 128654538260526))) (node (node (node (lf 11476885643) (lf 15704342630) (lf 11476885643) (lf 11476885643)) (lf 15906218155) (lf 123709085556881) (lf 3162419)) (node (lf 5570453523) (lf 1482805) (lf 68725718605853) (lf 3506545)) (node (lf 1286173) (lf 103916399599773) (lf 130307900137643) (lf 10940039198)) (node (lf 1368227) (lf 99739700883462732043010058) (lf 2072795) (lf 138550948364346))) (node (node (lf 43431850270731) (lf 97318524477583) (lf 118211795902611) (lf 3473729)) (node (lf 1237015) (lf 12416606359) (lf 9298167940976811344076) (lf 85771570872336)) (node (lf 1288047087694594062) (lf 1441187618913452064) (lf 8855504637150434525356) (lf 12482723875)) (node (lf 56628003266567) (lf 6241787981) (lf 139104664527037) (lf 835651)))) (node (node (node (node (lf 2617434119) (lf 131955757547606) (lf 2617434119) (lf 2617434119)) (lf 15637881001) (lf 114363102478534) (lf 3424537)) (node (lf 113810124955787) (lf 97318524526737) (lf 1540278906820018198) (lf 3424599)) (node (lf 32437673631771) (lf 11584825526706189451290) (lf 1876195) (lf 11677319192)) (node (lf 53330676293663) (lf 1630279) (lf 7718330451) (lf 16241279011))) (node (node (node (lf 1138699) (lf 133055940280416) (lf 1138699) (lf 1138699)) (lf 8633859947400709554314) (lf 62127843385361) (lf 3326245)) (node (lf 7674638247921714299016) (lf 8855234388183685070992) (lf 1558296054712582170) (lf 3359083)) (node (lf 120407194837147) (lf 68723570860085) (lf 16175145129) (lf 102265050841116)) (node (lf 123708011454623) (lf 14027399367) (lf 16443416757) (lf 105565599039546))) (node (node (node (lf 1155085) (lf 131957099724906) (lf 1155085) (lf 1155085)) (lf 12684992653) (lf 132505178546321) (lf 3326259)) (node (lf 14161191059) (lf 7852171315) (lf 53332555702301) (lf 3342711)) (node (lf 121506840682651) (lf 106115557073053) (lf 62129722712141) (lf 113260301500446)) (node (lf 434217) (lf 129206509478091) (lf 1990843) (lf 119859653066816))) (node (node (lf 43433863553039) (lf 96768768688270) (lf 133605092909203) (lf 3178821)) (node (lf 47830836371475) (lf 101167016493206) (lf 1843297) (lf 102264245534736)) (node (lf 88521357615247) (lf 106115557105825) (lf 1657386792527921232) (lf 1335363)) (node (lf 11342766215) (lf 13758980237) (lf 3195139) (lf 117661569302606))))) (node (node (node (node (node (lf 155659) (lf 13825261646) (lf 155659) (lf 155659)) (lf 3825541159) (lf 14832738445) (lf 3350935)) (node (lf 43433863667727) (lf 35737416622121) (lf 7852433491) (lf 3211591)) (node (lf 10671546503) (lf 35737953443865) (lf 1585320401323032608) (lf 123154966773776)) (node (lf 87421510402190) (lf 581699) (lf 132506789224625) (lf 14631067738))) (node (node (node (lf 13355786375) (lf 15369715802) (lf 13355786375) (lf 13355786375)) (lf 32438747488267) (lf 1712209) (lf 3522845)) (node (lf 113811198828687) (lf 106114751783057) (lf 15101255893) (lf 3539291)) (node (lf 50029859659795) (lf 103916399648939) (lf 7047274567) (lf 14630469656)) (node (lf 53328528777233) (lf 56630151012359) (lf 16309313715) (lf 105564793733166))) (node (node (node (lf 9597722763) (lf 15705350250) (lf 9597722763) (lf 9597722763)) (lf 3020251149) (lf 123709085573321) (lf 3359023)) (node (lf 1812111379) (lf 12550840499) (lf 1810525) (lf 3244397)) (node (lf 102815008776339) (lf 68723839311901) (lf 59930564976683) (lf 123155772080156)) (node (lf 1008894837821505680) (lf 15638077641) (lf 205616325640278) (lf 123157785346106))) (node (node (node (lf 112710479093899) (lf 138554706460786) (lf 112710479093899) (lf 112710479093899)) (lf 26941189349391) (lf 1728595) (lf 3506491)) (node (lf 14161240211) (lf 12685058227) (lf 123709890977949) (lf 3391869)) (node (lf 8117288054694580748428) (lf 9298023808194401697964) (lf 132507057873101) (lf 15369224222)) (node (lf 1876137) (lf 129206509461643) (lf 2072701) (lf 128655746220096)))) (node (node (node (node (lf 1335431) (lf 138552290541646) (lf 1335431) (lf 1335431)) (lf 12416524455) (lf 1504246261309063238) (lf 3547567)) (node (lf 87420906365063) (lf 62126769446959) (lf 2007253) (lf 3408207)) (node (lf 963857191810515078) (lf 12953526441) (lf 123709823778976) (lf 128652524994576)) (node (lf 35736342749213) (lf 1679561) (lf 132506722107568) (lf 1876131))) (node (node (node (lf 11208417415) (lf 133055537627226) (lf 11208417415) (lf 11208417415)) (lf 96218878664843) (lf 62128917192783) (lf 3473695)) (node (lf 1187857) (lf 132504104607917) (lf 1761481) (lf 3473761)) (node (lf 50031738707987) (lf 12550758555) (lf 6912794663) (lf 15704342552)) (node (lf 53330676293657) (lf 118211393151111) (lf 68727329415221) (lf 123156980039726))) (node (node (node (lf 10403045515) (lf 16242221170) (lf 10403045515) (lf 10403045515)) (lf 11879686315) (lf 123709085573265) (lf 3506479)) (node (lf 5570224147) (lf 16308986035) (lf 53332555816989) (lf 3408241)) (node (lf 120409073901723) (lf 106115557187741) (lf 1630362445917274154) (lf 133051376877596)) (node (lf 319523) (lf 15638012041) (lf 16376463544) (lf 128655343566906))) (node (node (lf 112711552966797) (lf 1360112928808026126) (lf 102158438002440724053245970) (lf 3375425)) (node (lf 46732801155093) (lf 12685058197) (lf 123709890863261) (lf 3539325)) (node (lf 8117414157133615890572) (lf 1581121) (lf 132507057627309) (lf 133051511095326)) (node (lf 1026919682631073954) (lf 1053962173398212746) (lf 1711436585662906428) (lf 14362001475)))) (node (node (node (node (lf 89070240874630) (lf 15369683030) (lf 89070240874630) (lf 89070240874630)) (lf 11879653513) (lf 114912858300559) (lf 3293449)) (node (lf 113810124972175) (lf 62126769446929) (lf 1761367) (lf 3162451)) (node (lf 1269787) (lf 12953526441) (lf 860261) (lf 10469212184)) (node (lf 53328528793625) (lf 1876173) (lf 7852679251) (lf 15704809578))) (node (node (node (lf 9740205152083120300038) (lf 15033221216) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 129205167055019) (lf 53331750395921) (lf 3195173)) (node (lf 114910844690577) (lf 132503030800529) (lf 1794139) (lf 3359079)) (node (lf 87421711769747) (lf 35738222026797) (lf 62129454243881) (lf 86871887822876)) (node (lf 123705863954589) (lf 7047028807) (lf 16443662517) (lf 131953073193006))) (node (node (node (lf 13624369291) (lf 16107044966) (lf 13624369291) (lf 13624369291)) (lf 12685025453) (lf 132505178579089) (lf 3195187)) (node (lf 10134659219) (lf 3825639475) (lf 68725987057749) (lf 3539313)) (node (lf 51131384569883) (lf 139100906021037) (lf 1062978719843958954) (lf 95668115193886)) (node (lf 1400995) (lf 99740291179273090748661770) (lf 2072763) (lf 12885450816))) (node (node (lf 43431850270727) (lf 96218744414351) (lf 133604958691475) (lf 3506497)) (node (lf 17044108140563) (lf 12013854871) (lf 9298167940976811344028) (lf 86871082516496)) (node (lf 1288047087694561294) (lf 1441187618913386528) (lf 9298226494919463764140) (lf 12483584058)) (node (lf 10846892702916925472774) (lf 14027432139) (lf 1139544861982818492) (lf 16107044931)))) (node (node (node (node (lf 4764917767) (lf 133055269191766) (lf 4764917767) (lf 4764917767)) (lf 15637749897) (lf 936862535504150670) (lf 3522841)) (node (lf 113811198697611) (lf 132503030849709) (lf 14430134471) (lf 3359067)) (node (lf 50029859676187) (lf 1414163272303001642) (lf 1908965) (lf 12482723864)) (node (lf 18143888220177) (lf 47834058006599) (lf 7718330419) (lf 16241680498))) (node (node (node (lf 1812062219) (lf 138553498501216) (lf 1812062219) (lf 1812062219)) (lf 8633913990596238000266) (lf 62128917192721) (lf 3162407)) (node (lf 7674638256168252850316) (lf 8855301943827363070096) (lf 1558295504352788506) (lf 3391851)) (node (lf 102814874558611) (lf 68723570860077) (lf 15638012073) (lf 105563585773596)) (node (lf 106113677893777) (lf 1646791) (lf 9298262528114529304756) (lf 12482797626))) (node (node (node (lf 86321394720907) (lf 133056611369066) (lf 86321394720907) (lf 86321394720907)) (lf 15906349229) (lf 132506252353681) (lf 3211577)) (node (lf 10403111059) (lf 4094107701) (lf 68725987057693) (lf 3449251)) (node (lf 121506840682645) (lf 139101174472877) (lf 62129722712109) (lf 117658348077086)) (node (lf 10773348927599370633250) (lf 113813212455051) (lf 1925339) (lf 123158187999296))) (node (node (lf 25840603750411) (lf 96768768655502) (lf 981902380739747986) (lf 3195205)) (node (lf 10256777027746147745798) (lf 12349390998) (lf 193520556802128) (lf 105562780467216)) (node (lf 88521357582479) (lf 106115490054320) (lf 1657386792527921200) (lf 13825761358)) (node (lf 11745419399) (lf 14832771277) (lf 3227907) (lf 119860592590926))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128656685744206) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 7046766631) (lf 15906480269) (lf 3416479)) (node (lf 87420906365067) (lf 26941189333009) (lf 1745107) (lf 3162443)) (node (lf 118208171532423) (lf 1405154423310975000) (lf 15101305041) (lf 9664503824)) (node (lf 1318945) (lf 614467) (lf 132506990739664) (lf 15033172003))) (node (node (node (lf 10134610055) (lf 14630568026) (lf 10134610055) (lf 10134610055)) (lf 58827831894059) (lf 53331750412365) (lf 3359007)) (node (lf 6420178585566483398790) (lf 132504104607919) (lf 1761493) (lf 3318163)) (node (lf 32437673615371) (lf 12685107379) (lf 7047274535) (lf 15033171992)) (node (lf 53330676293661) (lf 98530627489893313900199942) (lf 16309182643) (lf 113261375242286))) (node (node (node (lf 10403029131) (lf 16107044965) (lf 10403029131) (lf 10403029131)) (lf 7315234859) (lf 132505178595529) (lf 3408175)) (node (lf 3422724115) (lf 12148170899) (lf 53332555817045) (lf 3342701)) (node (lf 120407194820755) (lf 95509714816837451367415836) (lf 58830516477995) (lf 10469818396)) (node (lf 1008911880453079196) (lf 14027399305) (lf 2007273) (lf 12483076154))) (node (node (lf 95118293082253) (lf 1360113478899417126) (lf 50033618231379) (lf 3522875)) (node (lf 14161436819) (lf 12148170901) (lf 121510733455517) (lf 3416479)) (node (lf 8117414157133615939732) (lf 9298023808194401697948) (lf 132507057873069) (lf 10604036126)) (node (lf 1482925) (lf 981897982156300426) (lf 68726792364093) (lf 131954281152576)))) (node (node (node (node (lf 1204363) (lf 119861129461846) (lf 1204363) (lf 1204363)) (lf 11342766217) (lf 1504246261309063182) (lf 3383707)) (node (lf 96216999387271) (lf 62125695688721) (lf 1745045) (lf 3457359)) (node (lf 10330320810210796666888) (lf 1581241) (lf 128658163130530) (lf 131951059927056)) (node (lf 53328528793629) (lf 1745097) (lf 1085497268139327664) (lf 835619))) (node (node (node (lf 13355901063) (lf 138553095848026) (lf 13355901063) (lf 13355901063)) (lf 129204361732267) (lf 53331750412305) (lf 3490079)) (node (lf 88520417992845) (lf 132503030833297) (lf 1843413) (lf 3490145)) (node (lf 50031738707979) (lf 846779546229620890) (lf 13208337187768711561254) (lf 16107044888)) (node (lf 53330676293649) (lf 113263121064070) (lf 13724904574675183108148) (lf 15369355310))) (node (node (node (lf 11476787339) (lf 16912449637) (lf 11476787339) (lf 11476787339)) (lf 12684992683) (lf 132505178595473) (lf 3522863)) (node (lf 3422773267) (lf 16308920467) (lf 68725718605909) (lf 3457393)) (node (lf 8043618171440365453450) (lf 139101174472891) (lf 1630361895557480490) (lf 138548935098396)) (node (lf 352291) (lf 1663051) (lf 2072819) (lf 131953878499386))) (node (node (lf 918828891648401546) (lf 97318524510375) (lf 120410953392339) (lf 3408193)) (node (lf 99516339626131) (lf 16443220149) (lf 139103053717661) (lf 3383707)) (node (lf 1302559) (lf 35738221944865) (lf 139104127393965) (lf 138549069316126)) (node (lf 1368103) (lf 1679437) (lf 1711436585126035516) (lf 14630469699)))) (node (node (node (node (lf 1105927) (lf 14362132566) (lf 1105927) (lf 1105927)) (lf 15637815465) (lf 114912858267791) (lf 3277079)) (node (lf 113811198713999) (lf 91882494582086001678942224) (lf 5839151127) (lf 3277139)) (node (lf 17044376608787) (lf 1531963) (lf 893029) (lf 10603446296)) (node (lf 35736342749201) (lf 1876181) (lf 7852679219) (lf 16107044899))) (node (node (node (lf 109962438189190) (lf 128657893703776) (lf 109962438189190) (lf 109962438189190)) (lf 129204361715851) (lf 62128917192777) (lf 3260709)) (node (lf 6493974569610265067656) (lf 132504104607889) (lf 1558296054712647754) (lf 3178857)) (node (lf 87421711769739) (lf 35738222026781) (lf 13282128667113555558440) (lf 10940022812)) (node (lf 106113677910161) (lf 4899528713) (lf 16980549845) (lf 133052584837166))) (node (node (node (lf 13624500363) (lf 16241279078) (lf 13624500363) (lf 13624500363)) (lf 11879686285) (lf 132506252353737) (lf 3277107)) (node (lf 10403094675) (lf 4094074931) (lf 53332555767837) (lf 3342709)) (node (lf 85837127663781805736280084) (lf 106115557138589) (lf 1941613) (lf 102265185058846)) (node (lf 1466531) (lf 99740291233316286277107722) (lf 1990891) (lf 113262583201856))) (node (node (lf 25840603766799) (lf 792729753094504590) (lf 133605361377491) (lf 3522881)) (node (lf 17044108140551) (lf 12349489318) (lf 9298167940976811278492) (lf 10939924496)) (node (lf 1288046537603203086) (lf 1441187618644951072) (lf 9298240007367613317292) (lf 12885426211)) (node (lf 10847144904496058220550) (lf 14832738507) (lf 3162371) (lf 16241279043)))) (node (node (node (node (lf 4765048839) (lf 138552827412566) (lf 4765048839) (lf 4765048839)) (lf 1400875) (lf 114363102478478) (lf 3244315)) (node (lf 96217938911367) (lf 106114751783081) (lf 14430134423) (lf 3391835)) (node (lf 50029725442067) (lf 1414163272303001626) (lf 1941733) (lf 12885426200)) (node (lf 35736342732825) (lf 56630151028807) (lf 7718199347) (lf 16912449571))) (node (node (node (lf 2885804043) (lf 835685) (lf 2885804043) (lf 2885804043)) (lf 1417261) (lf 123709085573325) (lf 3211559)) (node (lf 7674638256168252850312) (lf 1466419) (lf 14832853203) (lf 3457387)) (node (lf 120407060603027) (lf 68723570860061) (lf 1080992018976014504) (lf 113260167282716)) (node (lf 123705863938193) (lf 15638012103) (lf 942183) (lf 113262180548666))) (node (node (node (lf 95117487743115) (lf 138554169589866) (lf 95117487743115) (lf 95117487743115)) (lf 15906218125) (lf 8265082710607389065360) (lf 3359035)) (node (lf 12013723795) (lf 7852204085) (lf 68725718556701) (lf 3187075)) (node (lf 103914654638221) (lf 139101174472861) (lf 68726792478765) (lf 119857371365406)) (node (lf 1482915) (lf 120410282221707) (lf 1925307) (lf 12885729344))) (node (node (lf 43432789794827) (lf 96218677297294) (lf 1089988771796639890) (lf 3227973)) (node (lf 10671546515) (lf 11946737814) (lf 193520556802080) (lf 113259361976336)) (node (lf 87971601793174) (lf 106115490054304) (lf 1657386792527724592) (lf 14362001443)) (node (lf 783718705347707014) (lf 15906513101) (lf 3260675) (lf 123159127523406))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x219e382828f0f59 0x21a614782950f49 0x21a437c828d0df9 0x21ae1e1839890d3) (w 0x21b621183bb083d 0x189a35ac6ef0d69 0x21be33686278dde 0xdd2438c6ef0cd9)) (q (w 0x4ac0b8487390de 0x21de221841e90eb 0x183433b4879812e 0x19d243dc3770cef) (w 0x21f631783770c16 0x191243fc12b0f89 0x66c28148818dde 0x209c09587ca9107))) (q (q (w 0x221e31386a8910b 0x1bbc32f488982ea 0x215421e870a8cbf 0x1dac21e86f49117) (w 0x223e10682f8911b 0xbe2322c8710c89 0xfd443548918602 0x1bbc36548938842)) (q (w 0x110c2248398912b 0x18c630686308893 0x1b2a11ac23504fd 0xa341bb48979102) (w 0x20ac266874a9133 0x192c368862c9137 0x227e07982f8913b 0x140a450c5c30f95)))) (q (q (q (w 0x5ca451c43d0356 0x229e0cd88a58256 0x9a2449c8930845 0x65c38248a9844e) (w 0x6e40c148ab8336 0x18cc36f8652915b 0x612329c1dd0586 0xf7420d48af8212)) (q (w 0x16341ff85889163 0x22d601180369167 0x19b245bc89d02e5 0x192c13548b98cbe) (w 0x22f631688bb8c12 0x21bc0ba48bf82ea 0x1b9c35548c186ea 0x2940c048c38dca))) (q (q (w 0x231e3c08014918b 0x19d4464c6b10d5d 0xdd4466c5011197 0x1a3e368868e919f) (w 0x1a42468c2b30705 0x1044348c64d0d62 0x221c28048d384d6 0x1b94373866e91ab)) (q (w 0x2366377869c91af 0x182c33248db8d52 0x237e373866091bb 0x237435148e18c52) (w 0x1e163c2801491bb 0x52471c8d90dc5 0x1de400a48e58f42 0x1e263c480148ef3))))) (q (q (q (q (w 0xdaa3bac7750029 0x239e1bf838304aa 0x192a474c8cb06e9 0x22ec339464b8c12) (w 0x23ae21f83989177 0x1e361cc878d0029 0x1a6a476c2bf063d 0x1834327469b8dba)) (q (w 0x23be116827a8c9f 0x18ba372c6e70dc9 0x26c0c0460b8c16 0x9ea478c1490c5f) (w 0x1e040f648f3814a 0x19ec1c54781902a 0x21443d081ec91eb 0x774302863a8f43))) (q (q (w 0x18ee04c81808c0b 0x214613588810d51 0xbfa47bc09b0ef1 0x61247cc1d303ae) (w 0x23f60a488fb8132 0x61247bc8f70fad 0xa9c1be48ff814a 0x141646185049203)) (q (w 0x1a2a45dc8bb06e9 0x241635489038dde 0x1b9c34f49078822 0x242e347862c9213) (w 0xab41c0490d8822 0x106c02880a6921f 0xec421040a78842 0xce419b874e9223)))) (q (q (q (w 0x1f2c19b87469227 0x1d3419b87d0922b 0x246643e8174922f 0x5248dc7710029) (w 0x1df400a48f991f2 0x2476119827a8efb 0xd8c0b5491f813a 0x74c0ff492189e2)) (q (w 0xba42d082d09247 0x7e414f827c924b 0x170c2df881c924f 0x1d9c08d87469253) (w 0x14842e6492b8f96 0xf242c6492d8a3a 0xfd4231492f8786 0x24c621084230786))) (q (q (w 0x2082499c6090d9d 0x24d63a2883d09a6 0x15de28f83ff0aed 0x24de1c7839308c5) (w 0xc82377c6ef0d75 0xdda49cc33f044e 0xfd41f5493b8516 0x15f444a86ba927b)) (q (w 0x21c435d493f8a96 0x41c08080149283 0x251628f85749287 0x17da4a3c1ad0e45) (w 0x77400386330dbe 0x252e11082291293 0x9b24a6c2810b15 0x19141ba494f844e)))))) (q (q (q (q (q (w 0x17dc003495184d2 0xeec1d845f78bf2 0x17e635d854c8777 0x17e235dc6e50d99) (w 0xbc21045f98c1e 0x1b362d585ea8c1f 0xeee21183bb083d 0x191a4a9c24d0479)) (q (w 0xc824aac6610dce 0xdac1be48b99172 0x78c4acc2b312af 0x111c1cc495b83c2) (w 0x1836306866692bb 0x1442333c5570bdd 0x1b8a288c1d90a36 0x2840c1495f8cbe))) (q (q (w 0x258e1f0842292c3 0x19ca345c8950d15 0x1afa304c6cf0c12 0x95413d46bf8da2) (w 0x82c13d46cf849e 0x2256113854c8da3 0xc8235ec6e70d79 0x181e30383310cc2)) (q (w 0x9a2330c60d0639 0x1b7c34a4897912e 0x1b7c34346958cf6 0xe2c1e9867b0d0f) (w 0x1ed4145870e87a7 0x2596131828d0cf7 0x17ba33dc8690cf5 0x12941cc49678ab2)))) (q (q (q (w 0xeba4b4c4a30752 0x25b6251896b877a 0x12a44b484870731 0x25c62ac857e92df) (w 0xe62447c88f1245 0xcfc39e44e389c6 0xb401884a292e7 0x25de245839892eb)) (q (w 0x23da4bcc3a90835 0x9ea47bc7d70142 0x79c15e497b80a6 0x1294254839892fb) (w 0x26061d684a292ff 0xe624c1c44b0b15 0x155c4a649858962 0x26262608184930f))) (q (q (w 0xe624c5c2270f75 0x1384271498d8912 0x138e27481ca89c3 0x108a222c44511d5) (w 0x223c17f48eb814a 0x3fc0bf80e3131f 0x1c6638c80149323 0x264e1c182eb0701)) (q (w 0x2f415880370171 0x115c1cc4995810e 0x265e043818088af 0xbda4ccc2cd05fd) (w 0x7fe0f1830903fe 0x266e1c1825506fd 0x1d024cec3c30a19 0x6024cfc80f0242))))) (q (q (q (q (w 0x143a4d0c0870372 0x23a427f450f8a36 0x13d41c984f691d3 0x13de21e850289eb) (w 0x128a4d1c6b10da5 0xa9413d49a5877a 0x26a644384fe934f 0x3e40b849ab82e2)) (q (w 0x26be16382f8935b 0x5ca4d8c6e70c51 0x238419049b391c2 0x26de08d89ad136b) (w 0x15d24dcc34506e5 0xacc2c445758806 0x103c48284fc9377 0x15642a449bd885a))) (q (q (w 0x941e08036937f 0x1a7e4d8869e8783 0x26c609584bb10ea 0x115a4c2c4af1309) (w 0x47425d445788a2 0x9642ba49c187a2 0xe624e1c58d0b0e 0x271649785890ada)) (q (w 0x5cc4e3c8870a05 0x272e03c842f1393 0x1c524e6c11b02e1 0xda4e7c6f10316) (w 0x8606080bd0042 0x9fa4e8c4cb0975 0xa405346d18da2 0x13420f49d38842)))) (q (q (q (w 0x236c27f49d580aa 0x1aba4ecc4b913af 0x10dc2bd46af9346 0x65438d49a38a66) (w 0x140c482840c93b7 0x277e4e3817093bb 0x1ce24f0c42d0af5 0x6540d08755026e)) (q (w 0x278e10589228e73 0x1d524f2c5c30f51 0x1a0c1c549db93b6 0x279e04d81848d07) (w 0xdcc4f4c8d70bdd 0x14024f5c339035a 0x170c3d849ed884a 0x27c6443817093df))) (q (q (w 0x27ce35986771371 0x27d620f802b0835 0xc7a4f9c9f309fd 0x27bc3d449f7867e) (w 0x15ec35784fc93df 0x27ee159837c93f3 0x27f620d89f50761 0x27fe018802f05f9)) (q (w 0x2792500c42d0afd 0x248a4f2c7b10956 0x280e17b82f9005a 0xbf2502c8db0a01) (w 0xc3417b4a078426 0x282e07082f89413 0x108233fc67f0715 0xf3c4fe4a0d8052))))))) (q (q (q (q (q (q (w 0x250c4ed4a0f884a 0x172417c47718ee2 0x276e09583229287 0x1114508c3db13f9) (w 0x84429f4a138732 0x285e09584ba942b 0x1402340c6810715 0x66403c840f120a)) (q (w 0x1a541c54a19885e 0x241e48385028d2b 0x1a72351c6b10d45 0x1e40b9469d90e2) (w 0x1e448681728d63 0x22d610788b490e3 0xb42287c1d90a1d 0x14842de42d183ae))) (q (q (w 0x8e60ea82388b7b 0x8ea11ec1d50479 0x147c2b9423b83aa 0x14fe28e853e8ae7) (w 0x24922b8c51f0ae1 0xdb433d490d83ae 0x24960ea89528cf7 0xf521ebc38707ad)) (q (w 0x145429b43d5870e 0x16be28c85ae8a6f 0x7d2161c1d10585 0x145c2b041f5839a) (w 0x11b61c4846c8ac3 0xe9a0fbc1cd03ed 0x1b44904385870a 0x194e0e88652874f)))) (q (q (q (w 0x252a0ffc1df03fd 0x18040034921839e 0x180e30180068c03 0x1a2fdc5fb000d) (w 0x17fc00345fd8bfa 0x17fe31981dc800f 0x772319c63503b9 0x18e40ee46358c6e)) (q (w 0xe2e33e838a83bb 0x188a2e2c6db0b89 0x1b7430d46238dce 0x187633c861c8c37) (w 0x18f2312c6790c49 0x1b8432a46378dbe 0x17ee37085fa8c73 0xe2a319c6e10c65))) (q (q (w 0x1b642fe438b8dc2 0x18f636c867e8bfb 0x18d2003c6c9000d 0x1a9c30a46358d92) (w 0x180635386008c2b 0x190a32ac6a70d01 0x19ac32d46438cd6 0x180e33586028cb7)) (q (w 0x520e9c1d30029 0x76400a41df83be 0x7560ea801483b3 0x520ebc1d70029) (w 0x1e2c00a466b8ef6 0x19f63a980148cf3 0x5233fc7910029 0x1e6400a46818f3a))))) (q (q (q (q (w 0x1b2639b80148d4f 0x5236cc7950029 0x340f640158dee 0x4600881ec801b) (w 0x26da009c01303d9 0x6644e541ed8312 0x1a36484868c8db7 0x17aa36ec12113ed)) (q (w 0x8c49146df92be 0x1b9e01482fe8dc3 0x1bde008800d03ad 0x263a39bc4030b15) (w 0x15323a9c00b01c2 0x18242bf477b8632 0x7bc17e478b86ea 0x1e561ec89fc8f23))) (q (q (w 0x104c3ccc90b02e5 0x1c408a81808f3b 0xfaa4a9c4bb1297 0x26de210841b00a2) (w 0x161c2c682591289 0x27de34f84bc9397 0x12ea50dc3430c09 0x134c09085ef11c6)) (q (w 0x1140b24a1d867e 0xe0250fc1370302 0x134c4e04a2186b6 0x2896070847c9447) (w 0x5a406a82ed01e1 0x1432513c17f02ca 0x28a62768453037e 0xc82515c2090ca5)))) (q (q (q (w 0x180c34c49b39366 0x3448d4a2d88da 0x103a517c0110026 0x28c603c87998f32) (w 0x1e62519c00b029d 0x64451ac0790862 0xb3c07f82f8946f 0x224615f88909473)) (q (w 0x128c081810b1235 0x28f610582f69477 0xa0451fc3310701 0x1d41d284109483) (w 0x290e33b837280eb 0x29163db85bf0f61 0xde2523c1090ea9 0x24421bcc6ed0cee))) (q (q (w 0xfac488c0510012 0x5c443783729493 0x15ec345840c9497 0x293601481d28d17) (w 0x60a44fc2bf113d 0x95415d4a4f811a 0x17aa528c38306fe 0x15642bd4a538dca)) (q (w 0x29562cb85ea8af7 0x295e08e84d30971 0xe023a9c0e70ea5 0x35c0784a598502) (w 0x128a06bc16d02d2 0x91c2b04a5b8056 0x1ebc51745498a92 0x1a5634a846c945f)))))) (q (q (q (q (q (w 0xe6252ec8c909f9 0x1b1a277c4ef09e2 0x6b41b944f18c0a 0x297e23284b88d8f) (w 0x29862c583c50b11 0x6f4531c2b70705 0x299e46184fe94cb 0x232c27f4a698bda)) (q (w 0xce452186b294d7 0x29b646a81709487 0x1432537c0e305f1 0x242452b4a7188ae) (w 0xb3417b4a738c52 0x29de30286d694eb 0x139e27484e70731 0x1be2274c5ab0b99))) (q (q (w 0x1dc438d80870356 0x1ea43aa817f0302 0xc3c1be4a79830e 0x140446185ee94f7) (w 0xb4253ec4dd067e 0x29fe17f82fd05c6 0xe62540c5390731 0x21aa541c4ad094e)) (q (w 0xdca435c48b07fa 0xce41ba4a858672 0x16e418585cc950f 0x2a2e16582fe9513) (w 0x26fa546c24d0571 0xce44744a8f8dde 0x2a4e46d84ba9523 0x162a54ac5d71489)))) (q (q (q (w 0xabc37c4a97884a 0x2a66212842f0b16 0x27e6216855913f1 0xe6c0958a470945) (w 0x240c46c840d0976 0x15b454c84fd0d52 0x1e8c2d482c9145e 0x127c17c4a478bb6)) (q (w 0x143c523ca470b4e 0xf4452287af1506 0x1ed429d85c70b96 0x1ecc265853113f2) (w 0x2a3c3544a9993de 0x10b44fc84fd0a46 0x2a3e0d68a9093f3 0xc3c51785b5148d))) (q (q (w 0x2a3c3d282ad0566 0x176c45987a30502 0x1c6c3d78a83148a 0x1ec44fc87b50996) (w 0x163a3d8c3d10996 0x143c3d849f9855e 0x1ee44f78a990f66 0x140a3d8c7ad152a)) (q (w 0x173c5224a2f9196 0x14023d8c7b1148f 0x17645224a8f8d5e 0x1ec63d88a998f56) (w 0x140a54dc8c90d81 0x23242814a9d835a 0x2a86078816a953f 0xdf22bdc42d0af5))))) (q (q (q (q (w 0xb345014aa38696 0x1ec64f287b0954b 0x2a9e04a81b10301 0x14fa554c3cf0835) (w 0x15941cc4aab842e 0x2543b88182955b 0x1d5453c86f90e72 0x1be60c381950356)) (q (w 0x1ce620d83bd13f9 0x1c6c37cc4950df1 0xa5c31986508ee3 0x19463b887a6852f) (w 0x1a1e47a868707a9 0xbc23b8c53b1245 0x1abc2bf40ef81de 0x2abe027841e94f3))) (q (q (w 0x2ac614882930c09 0x1942559c2d50ca5 0xa042be46518f62 0x2ad62e6837d0a62) (w 0x1e8c19c87a5061e 0x24cc19885590bb6 0x17a42d585ef0d5a 0x1ecc2ac86ab0dca)) (q (w 0x1ece0de837e8f4b 0xdfa3d2c7a50f71 0x19444f74ab7861e 0x1eb454a87a509fe) (w 0x29142e787b5148a 0x1e961fb89768ca3 0x16ba3dac63110e9 0x223c4cc497794ee)))) (q (q (q (w 0xf6c43b488f859a 0x26661fc858690ef 0x1d52458c8b11475 0x107c038809b114a) (w 0x250c2d4475587ba 0xeb4250891b059e 0x22c63d78a831162 0x119424e8aa9096d)) (q (w 0x1eac28787551162 0x1ebc54185d90bae 0x18c446c85db0f46 0x1be427f86b30d52) (w 0x1ebc541871b0882 0x1eb44f787b10f4e 0x106a328c651148a 0x11044ae46f987b6))) (q (q (w 0x111c29c89ca8e37 0x111c4bc47558732 0x1e9e1c68a108f47 0x272a3d5c9991395) (w 0x17642eb89b7077e 0x26323d7c447071a 0x11043aa47b187ee 0x128c20c84c29163)) (q (w 0x1ee42658a988833 0x1202328c7ad0ca2 0x291c32847ad890e 0x1ee635785808ca3) (w 0x108248dc43d09ee 0x28a44c243ab8756 0x19464f286509287 0xc824aec0ff02fd)))))))) (q (q (q (q (q (q (q (w 0xafc17b497991ba 0x266621f8984931b 0x17344f2c48d0b79 0x10f453c84f693df) (w 0x13740d28a689423 0x29163dc85029477 0x1ba523c0950305 0x48425c4a6987f6)) (q (w 0xb407081d294ef 0x2a56083818494f3 0x23a2548c4cb1521 0x13744f94a998996) (w 0x2aa619b837493e7 0x2ae626588cd150d 0x9ea55dc33f0bdd 0x2afe1908abd843e))) (q (q (w 0x26041d684871125 0x27a64f48a869583 0x180a561c60912e1 0xdca562c123024e) (w 0xb7c2f64ac78682 0x17fa564c34106e6 0x2a1a565c283050a 0x1802566c3391172)) (q (w 0xe62567c1250252 0xdca568c4ed09d6 0x772569c3330606 0x276256ac283050a) (w 0xaa413d4ad7899a 0x6bc1458ab895b3 0x4ac54984fc95b7 0x2b7614e827a9527)))) (q (q (q (w 0x11f256fc09d0845 0x34c329447d890e 0x9f4492827e95c3 0x2b8e154827c924b) (w 0x602572c5510b15 0xf3c2094ae7836a 0x28962438a2495d3 0x2bae27f88db096d)) (q (w 0x1432576c905081d 0xaac5104aef889a 0x2bc61ab837e9443 0x30410e83cd0041) (w 0x3060db83828043 0x1ba579c2550b15 0x2bd60b2816704b6 0x24e257bc28f04d1))) (q (q (w 0x4740b94af98242 0xe610c803895f7 0xcfc49c895f12cd 0xeb4048841c9273) (w 0xeb4048842092bf 0x10f4282896695fb 0x16c2ab84088a0b 0x25c4113889680b7)) (q (w 0x2bfe1fa845e912f 0x75a580c8b906e9 0x24f42104b0381be 0x2492475c8eb127b) (w 0x25b2582c27f00a6 0x90c4a44b0788f2 0xa545618a869613 0xfa61f484c29617))))) (q (q (q (q (w 0x2c360ea81d304fd 0xdd2587c5d7106d 0x2602588c3370346 0x255418e4b13890e) (w 0x2c56080817e92ab 0xbe258bc14b0301 0x248c0f1820d05a2 0x1eb4251420d94fe)) (q (w 0x7cc0f889489633 0x2a3e54789709293 0x173258dc4dd1271 0xa3c37d4b1d85d2) (w 0x2c861fe8462963f 0x107a322c64504cd 0xcfc3a54b2387ba 0x128c015896a964b))) (q (q (w 0x8340148a7e92d7 0x25564aa826c964f 0x231a594c28b150d 0x614595c10501fe) (w 0xc740f7898c965b 0x2636327860d04ce 0xbf417b81051605 0x272c1df8420965f)) (q (w 0x82c4ab49cb888e 0x248c0f18b3183c2 0x2cce17c82f7020a 0x2ab259ac7a50a19) (w 0x26642864aad925e 0x2ce61fb83ea966f 0x421dfc3bf0761 0x15642f5426184c2)))) (q (q (q (w 0xef61de83b09677 0x55a59ec1370301 0x161a074c11f01d2 0x170c3f1411f8a72) (w 0x1bd25a0c7d9167f 0x1bfa5a1c07b010a 0x2d0e5a1875b00ee 0x16025a2c3a30821)) (q (w 0x2bb42814b478862 0x1bf25a4c42d15db 0x2d2e3ee87590332 0x1f3c3b5811b0e95) (w 0x2d3e26e84fe969b 0x103a5a8c5c310a9 0x170c4084b53885a 0x2d465a8881a96ab))) (q (q (w 0x2d5e38882a50fd1 0x2134008800d0d01 0xa7c14c800c96b3 0xa7c14c86f696b7) (w 0x2d7e127823c96bb 0x1f24008800d0ee9 0x2d8e04f818296c3 0x340ea81d304f1)) (q (w 0x1345264b658022 0x2d82526c27b04f2 0x4c5b24b618026 0x34008867c96cb) (w 0x2d9e3b280130eca 0x68c269837912cd 0x4c3bc4379868a 0x2da63f0800d0022)))))) (q (q (q (q (q (w 0x25125b5c09f0ef1 0x2db62c4858d07fe 0x2dbe04c809f03bd 0xbfa5b5c09916d5) (w 0x8bc4924b7181c6 0x10f44044b7384fe 0x13343a74b75885e 0x130c2f14b778996)) (q (w 0xcc256803896f3 0x1f14266873a8073 0x2df6481840e96f7 0x2c52206c3d10819) (w 0x11ec4b64b7f826a 0x2c560a28b149703 0x27c04980990029 0x2e163d689749707))) (q (q (w 0x2e1e083809f0309 0xbfa5c4c10911f1 0xc540064b8b83fa 0x23447c4b8d8626) (w 0x5aa5c7c109010e 0x2ac0c24b9189ce 0x1d0c26e882e8157 0x176c58c4b7796ee)) (q (w 0x7dc31b86b69633 0xcb6196827e9727 0x13e61c6838f09f1 0x267249acb771269) (w 0xc541c144f989f2 0x2e560d4871696ef 0x116622984590731 0x2e5e013802d04f9)))) (q (q (q (w 0x2e66151829d16cd 0x2e6e2aa85d70a21 0x2e762e683c91429 0xe4c22f4b9f93ca) (w 0x22c048867c9743 0x2e9621685009747 0x2e9e13e804f0479 0x1d9a1a7c34f06f9)) (q (w 0x16fc3b64ba98b7e 0x2eb60d687169757 0x2eaa5d7cba90ed9 0x170c3ae4bb18b9e) (w 0x2ec65d887669767 0x1d7a5dac44f0389 0xf4425d4bb787a2 0x2eee22d83989773))) (q (q (w 0x2c0a43dc28110f5 0xbdc17e809d0146 0x112c5da4bbd84fa 0xb0a5dfc58b176b) (w 0x190432c81f703b6 0xc8400c80cf0c02 0x197c1338269063a 0x89c1b8866d1102)) (q (w 0x9a401e832083b7 0x19b401ec8810cbe 0x76e113837103b6 0x152a01ec2270079) (w 0x132c3af4659844e 0x1cd40d087169783 0x2f1602a81509787 0x107a1f0c3e1083d))))) (q (q (q (q (w 0xda25e3c44d012e 0x2a8a1b3c36703ce 0xfdc4db4369861e 0x17d21fbc9fd0762) (w 0xbda4dbc4ef06c6 0x74c5974bc9861e 0x2f3614f8b769797 0x168c5e7c0e705a1)) (q (w 0x161413d4bd185d2 0x11821e2c3c50a7e 0x217a5e9c38f0726 0x40c33e4bd587a2) (w 0xa641ae837c97af 0x2f6e027827897b3 0xbf417b80df05a1 0xd6c1ab8b6697bb))) (q (q (w 0x2f6e5ed827c97bf 0x2d9e15982ad16cd 0x2db42e6848d1559 0x2f7419382f6955b) (w 0x5240a288f897c3 0x10825f1c109115e 0x272a1dfc3bf078a 0xfac43649cb871a)) (q (w 0x14ec5b64be5871a 0x4400986d897cf 0xc541898845171a 0x3fc16582f8971b) (w 0x2fae04c891c97d3 0xe461c883970965 0x18dc1c5800303ed 0x81c29b86b70d72)))) (q (q (q (w 0x6bc3b040038a2a 0x140a1c5c8ab0dea 0x69c4674397885a 0x127c5124515866e) (w 0x1ae60258a688d6f 0x28522bac51f0ae9 0x42459548ab8a3a 0xe2e1c58b4a919f)) (q (w 0x1bda50ac0951745 0x111c08f46f78026 0x28961178adc888f 0x2cb2534c10b1715) (w 0xe2434a4b2b915e 0x1a1e1c386868d2b 0x26da596c92d1739 0x7845f349b783d2))) (q (q (w 0x265600489949697 0x1e524e2c1e91389 0x7344a44795871a 0x2c662f08b189293) (w 0x23aa4cac1b71329 0xa541bc48eb814a 0xefe36883be86f3 0x2d822b9c2530ae5)) (q (w 0x9c52d4b618f92 0x2e2e0fe8a7e94b7 0x9da5cec8a10f81 0xb40c14b5f96be) (w 0x28ce0048a329747 0x13745f3c8c909fd 0xc241ac837c97db 0x1c4a5f8cb6517df))))))) (q (q (q (q (q (q (w 0x8f25f9c80d085e 0x154e2a9805704a6 0x28725fac30906f9 0x3fc4d74bf787a2) (w 0x2fe607182d0935f 0x248a5fdc46512d9 0x16225fec2d10016 0xbe25ffc51d0a3e)) (q (w 0x9c17e4c0185ca 0x301605881c49807 0x1aac603c6e512cd 0x302e09a895c9813) (w 0x61417c82e917f1 0x30365f283b097f3 0x15c1dd48eb91d6 0x304659682fc981f))) (q (q (w 0x2932609c1a10e79 0x70c37a4c1580a6 0x29bc4ae4c178ec2 0x26459e4c1981fe) (w 0x2bc60d98af09837 0x74a5e5c1051795 0x2c3260ecb2f03fa 0x173260fc0ff020a)) (q (w 0x10c43ff4c2185de 0x24c4564c238e0a 0x28c04e867c915b 0x309e0d58716984b) (w 0x30a62e682e905f1 0xb242da8b2d05ed 0x30b60098b0c9857 0xa6414f8b5b0022)))) (q (q (q (w 0x44009867e985f 0x30c614f829916b6 0x29ba5b8cb710309 0xf941dd4a6f81fe) (w 0x29bc47f4c338012 0x30d60528c1d183e 0x12f261bc5591421 0xf442a74c3987a2)) (q (w 0x30ee26587ea8a9f 0x2ea1e6c3cd006d 0xd245b24c3d812e 0xab41b44c3f8696) (w 0x310e276897e9883 0x2a96552820b14e9 0x762622c4d30e8d 0x146c00680110026))) (q (q (w 0x146e16286f683b3 0x44623c01303a5 0x2a8e14c8aa29893 0x19a261fc1f9187d) (w 0xa7c1be4c4b8c6a 0xc42104315862a 0x30266048ba4989b 0x25c2627c0f70c05)) (q (w 0xcba35dc9670d76 0x146a628c351058a 0xcba629c2ab0562 0xb417c413d827a) (w 0xbe262ac2cd14ea 0x315e01681fb0a36 0x43262cc6af12e1 0x12840864c5b8956))))) (q (q (q (q (w 0x2f5e5348bd698bb 0x16f2601c0291805 0x31422dec2cd058a 0x37417c4c518282) (w 0x1bd262fc2cb065e 0x40c17c4c61851e 0x319629d89ee98c7 0x2eba633c10b05f9)) (q (w 0x41438c4c69859a 0x4c38c4c6b81fe 0x1ca400687290022 0x126624c817498db) (w 0x4c008800d0db1 0x14945a34c6f908a 0x4ac31688711266 0x21c603c8431114a))) (q (q (w 0x31c6009800d03a9 0x4c008800d0ef9 0x16fc33f477d9006 0xbda63ac68118e7) (w 0x16fc4134c77858e 0x4c3b88c7698f3 0x2cbc0e24c7b8016 0x31fe08d874298fb)) (q (w 0x22f4640c173114a 0x320e2df87ca917b 0x2ec45a188bd0fa2 0x31f40f7802d030a) (w 0xadc14089f51806 0x31ec0a78c75030e 0x1e942c285d30b9e 0x24b42e6853909de)))) (q (q (q (w 0x142432889fb055a 0x17541be837f0bea 0x4240e247a59202 0x24007820d0966) (w 0x14e428484ef0f4a 0x17d4245892d0b9a 0xadc1bf85d50b9e 0x17323d2c90106fa)) (q (w 0x160e1be87a50b06 0x343d2c1d305ed 0x22f637b80130022 0x27ec2c185210b72) (w 0x13a2290c37d055a 0x24b445e44e98a62 0x14841ac835d0b07 0x27ee08d8748917b))) (q (q (w 0x14ec2e685f31375 0x1732290c8bd0a42 0xf4441045f38b62 0x14b420848bd8ffe) (w 0x31ee2df88529377 0x4ac63f4c7d90ba 0x1486187852098ff 0x215a642c3d11361)) (q (w 0x202a643c5c10b86 0x343c44c8980f6 0x1bc2645c0110026 0x1cd2646c1a50342) (w 0x1cea647c1210256 0x3e43e04c91823a 0x1c12649c71d0eae 0x229264ac191032a)))))) (q (q (q (q (q (w 0x5264bc269113a 0x20cc6454c998022 0x4c006867e9917 0xdfa64dc8410022) (w 0x4c5ac4c9d86b2 0x9a4348840e96b3 0x1c3403b87688d23 0x1dc64b4c9f844e)) (q (w 0x328e227858c9943 0x2c22652c0850825 0xfe1358267007e 0xdd2653c1b70701) (w 0x64c3934ca9851a 0x170c08588109957 0x149c1038536995b 0x32be04288be8a6f))) (q (q (w 0x32c614580771231 0xb0c2d7865b0dad 0x114130465b85b6 0xf444294261809e) (w 0x32ce208840f0746 0x21a64b288690fcd 0x259639581930ecd 0x2fa65f58be91839)) (q (w 0xe025f5cbdb165d 0x25e425d4cb58556 0x4ac03b817292f3 0x32e61138ca0996f) (w 0x1fec452807110d9 0x19941e783d10c16 0x5fa65dc32112f2 0x135432a4cbd919e)))) (q (q (q (w 0x286e1a08a1a997f 0x330626c84d50d05 0x2f7265fc4d9197d 0x640fb4cc38b22) (w 0x140a00cc26704d2 0x10b41e94cc5886e 0x331426584d909aa 0x24cc464896712e2)) (q (w 0x19bc33986750dca 0x18dc00c43d386ea 0x1c44a840198bfe 0x331e4a38810998b) (w 0x9ea664c0930301 0x22448e4ccb846e 0x33362658500923b 0x19ba667c09d04f5))) (q (q (w 0x7f413e4a5394a6 0x4dc4cb4cd18146 0x33561f1841e99a7 0x49c2fb4cd78116) (w 0x14fc228858a99b3 0x336e2e689850962 0xdd266ec11b0e81 0x1e024c3c5ef130e)) (q (w 0x203a66fc2a3053a 0x2b9c4cf4ce18bba 0x6a43914ae7822a 0x1c8a672c70119c7) (w 0xa0413d4ce7833e 0x17bc2a284ba99d3 0x269e10f89a699d7 0x2af2676c35b0f01))))) (q (q (q (q (w 0x2af60b9832100e2 0x33b2677c6310c1a 0x23840bb4ced86ae 0x33c60c8872282ef) (w 0x2bc2666c43d1999 0x2f9c3324cf38626 0xcfc08d84dd063e 0x4ac2658a6c99eb)) (q (w 0x1d040c4872299ef 0xb94171890099f3 0x1c040d5872285c7 0x189c32f8abc99f7) (w 0x33f634f89c0957b 0x29c253bc4cd14ed 0x2c8420f4a71895e 0x27b42c54b2190da))) (q (q (w 0x19942668be693db 0x340631886b099ff 0xe62681c35d0f01 0x34162c5892f0806) (w 0x100c20280210b1d 0x6e422e850d130a 0xa34145881b0e02 0x3362010c8150502)) (q (w 0x260c40d44038246 0xdfa4c1c5570ab2 0x132c2f64cd98626 0x13b627689849a0f) (w 0xd646814d098a1a 0x20403e86009a07 0x6e422e850c9a17 0x34162458d049a1b)))) (q (q (q (w 0x9a2687c44b0b19 0x33ac190489d913a 0x2364689c6e51a23 0x3456336866f0cbe) (w 0x285c2808cbb141d 0x1a9435986ed19d6 0x3454543828119de 0x206440784cb0256)) (q (w 0x207c19c85d70bb2 0x283e408819b0f82 0x345465dc5d71031 0x285a675c12b0996) (w 0x20643528d1787a2 0x1f0409585d719de 0x33ac54382811a33 0x1f0440f83390996))) (q (q (w 0x283c3fd88110336 0x346e2ec880e941f 0xc443c04a0f941e 0x283c3ae4d1d8616) (w 0x1b8c46c8a16941f 0x155c4fe85ef079e 0x113c651858b0a72 0x2a1c59482810e02)) (q (w 0x66c19c84cb19d6 0x283c3d48d1b1022 0x33ae3e0881f0eba 0x156401e83d30a99) (w 0xdd433686ef044e 0x32ec01ec339051a 0x1fb4675881b07a7 0x66c3e0881f1026))))))))) (q (q (q (q (q (q (q (q (w 0x283c3d488110eba 0x1214069865a99d7 0x1b9418f84b90bda 0x229431488df1212) (w 0x2a0268fc4cb0256 0x2a062c5858d0ada 0x2a045ddc4551775 0x21468f8d1a9a43)) (q (w 0x283c3d48ceb0ff6 0xce42c8875d0336 0x283e3e08811103e 0x23244f6c55713d9) (w 0x1c8c14e867513d6 0x20441808d1d06e6 0x27ae3e0881f0672 0x33ae3e082811521))) (q (q (w 0x346e17a86b70b51 0x16d468d82c905f1 0x2d2c13d822d0f02 0x307404c8ceb17d6) (w 0x175c28789eb1472 0x283c2ec880f0996 0xc724f5c81f1022 0x27b42f74ceb844e)) (q (w 0x19bc33a86e51192 0x1e041648a0293db 0x162c2c685670a76 0x17b456489769a3b) (w 0xe6435584830dca 0x109422a845b0a02 0x1bb415f86608907 0x20642f78a03044e)))) (q (q (q (w 0x163468e85570a76 0xdcc24183010b16 0xa14141870113da 0x1ea454882810516) (w 0x176440784cb13d6 0x20443bf88151026 0x16443e0881f0672 0xc740678ab28907)) (q (w 0x251c24149eb8642 0x259c65d44839022 0x1e024f6c66f0dca 0x2e0c0fc827b045a) (w 0x30ac51c8beb183a 0x2a1c1808281052a 0x1f0419c89ed06e6 0x203c26584831036))) (q (q (w 0x207c4088a0f0bb2 0x27b41e987a893db 0x20443e088130fda 0x251c241881b103e) (w 0x16fc40b43d39022 0x1f641e98483903a 0x2cb41748b9e87a7 0x21d444f831e928f)) (q (w 0xdd433686270cbe 0xf24555489f8256 0xf2429f49ed8be6 0x120a555ca89141f) (w 0xf4e1e98b838b9e 0x1a42278c4f10ac1 0xbac17b456187a2 0x26843804c2b85ca))))) (q (q (q (q (w 0x5fc4a888cf0516 0x1d7457381b500e2 0x1764407899f0256 0x1f643e0833907a6) (w 0x175c2414d1d822a 0x348e04288a49a3f 0x1fec22681bf1a11 0x5cc65b80850e02)) (q (w 0x206a0dfc8150256 0xc2c2f58cdf0ab2 0xa04065889f0cb6 0x1b942678875063e) (w 0x3454313865f157a 0x4ac19c866d0cde 0xfe44fe4cdf8f82 0x336c4c284b11332))) (q (q (w 0x2ef42f581f90b56 0x2b824c1c8151306 0xc7c1118ae185aa 0x3345164bbd8642) (w 0x229443a807f0106 0x133c5de86650c16 0x1fec1e88d19097a 0x33bc37186a51306)) (q (w 0xa041808209157a 0x4ac66f8a8706e6 0xf4c3bf88130fda 0x1f643e0881f0672) (w 0x1dfe2c88d1f1032 0x2b9c0da80991979 0x204e3e08115133e 0x206c380829512e1)))) (q (q (q (w 0x10944c2845108a6 0x134c3a081b51a12 0x20543398d151266 0x16d468d49838672) (w 0x8b40298781030a 0x30740fc809904f6 0xc042878a3917d6 0x260c54383730502)) (q (w 0x178c3bf875d1026 0x1f0440f833907a6 0x203c68f88190fb2 0x162c26986668eff) (w 0x1c040df845d0e82 0xa2c30586e31036 0x199432f8281051a 0xce40958321159a))) (q (q (w 0x2b3468e85e2837f 0x89c0df875d0042 0x1f04407877f0f52 0x206440f83d30fb2) (w 0x176424140219a3e 0x2252010cb830042 0x7e45ee41bf87a2 0x199e291857c8907)) (q (w 0x1dfe28684531309 0x115e27584571a11 0x61c40a877f19c9 0x1ea667187d88eff) (w 0xf4a409c4591a11 0x1dfe01087d90efe 0x1c043a084eb1025 0x1dfc39181a9033e)))))) (q (q (q (q (q (w 0x1f640c383d3102a 0x26a465b40218042 0x2ab42c443d38996 0x33b465a878089d7) (w 0x1dfe0108309061a 0xdfc1c182b119d9 0x280a3bfc0210efe 0x32d2409c30f054e)) (q (w 0xc2418687811a06 0xac468148958042 0x8444a837f0706 0x260e4448502912b) (w 0x4ca516c22b0a35 0x1942556c5fd0c3e 0x125c4f84abd84fa 0x104224bc9d909fe))) (q (q (w 0x1aa431889030932 0x312c1a349f18d66 0x2e0e21e886295cf 0x9fa5dec0771181) (w 0xa2c5de4beb8146 0x1bfc216870e977b 0x10bc3854b7596ea 0x4744d54c4b900a)) (q (w 0x32f60408ace9357 0x1ff22dec4910b79 0x13fc28184cb085e 0x122c1e484b299b7) (w 0x1ec2b04cdf8b9a 0x14ec15a858c8ac3 0xa6c13d4ce3889e 0x5d2677c22b19cb)))) (q (q (q (w 0x345607c8d03810a 0x9f268cc5c110ad 0x31c268dc2a103f2 0x18242be4c718022) (w 0xabc15a86f69a3b 0x26ae26689aa9a3f 0x25425acc84d16b1 0x2802692c28b00f6)) (q (w 0x1ec37e4a01851a 0x1abc5d24d278fae 0x1ee45d24a019402 0x132c38147b9885a) (w 0x2f043b74d298e26 0x1d2c08e882a9783 0x2e9446588989a57 0x33f667e8afa9197))) (q (q (w 0x135e26d84d70d05 0x125a26dc63115f5 0x10bc56d4d2d8256 0x1c0c6948d2c9a5f) (w 0x1ff4090873e9a63 0x7bc18082fc9a67 0xc8269ac26b06ee 0x19941ba826584ca)) (q (w 0x146c5014d378cea 0x340098c989a73 0x2400581509933 0x34f61458cb89a77) (w 0x34b23d2c1d70f49 0xb7c2f54d3f8996 0x17f430f813085bf 0x201c2ac88088263))))) (q (q (q (q (w 0x24a468c88168bfb 0x3400986a68c3f 0x83c37049298022 0x217c2658828841f) (w 0xd9412d81648dc3 0x35062e7861e9a33 0x276a6a1c5b50b99 0x133439e49db844e)) (q (w 0x270626689c09a8b 0x31c26a3c25d0b11 0x46c0b94d49849a 0x63c26d86a49a97) (w 0x235457d44db9382 0x89c38649c1899a 0x31843b54d4d8df6 0x1efc454880698c3))) (q (q (w 0x1f3c113885a9a9f 0x1acc11386609aa3 0x78c0f382ba8cc3 0x1efc04287568577) (w 0x255611389549aa7 0x273258fcb1f0f9d 0x46c3794d55831e 0x2d365a6828f0df6)) (q (w 0x32d266eccdd0f81 0x324424b4d578696 0x6641e944979a5a 0x1cbc0d687e687a7) (w 0x66c0ca871e9ab3 0x2eb60cd8bac9ab7 0x1c4445180771111 0x1e126aec5c110c2)))) (q (q (q (w 0x357e0098011001a 0x35863ae85c30ecd 0x2f0c0ca818f0e29 0x24a642489289787) (w 0x358e40285bf1015 0x1f8a6afc8251abd 0x359e3f48d658b7e 0x267e3e0899f063d)) (q (w 0x1bca384c7091931 0x323664687150356 0x32660ba80770df5 0x35a639f84dd1019) (w 0x4ac65b89ad0de1 0x35b603b81749ad7 0x12546b58c931931 0x13fc2658bf29933))) (q (q (w 0x170c4134d6b8a06 0x3e46b64d6f901e 0x26b403b86f09ae3 0x35d61728a029ae7) (w 0x35de15881bd16ed 0x27ba6bcc1bd0705 0x78c105821714ea 0xd40874a75861a)) (q (w 0x309e0cc8c269af7 0x309c37a81950de1 0x234618688d09afb 0x207c6bfc5c310b1) (w 0xdac1728b329b03 0x36166158bdc9b07 0x361e40685fd0bdd 0x36260b9869f1771))))))) (q (q (q (q (q (q (w 0x58c0b4849301e1 0x362e2ec861e8927 0xab45ba4d8d892a 0x24b437b4d8f8556) (w 0x266e0de899a9b23 0x299435986311931 0x35bc265849709fe 0x357a24bc30f092a)) (q (w 0x35ba6c9c35b06ae 0x364c55b4d958996 0x35546988743037a 0x5d403b87cb1a5a) (w 0x365427f86b30c62 0x36342e180f9092a 0x34c62e18859032a 0x35565a18b751305))) (q (q (w 0x255e1588d7712ad 0x364e15985dd1695 0x214c61bc28f186d 0x170c0ca88550e16) (w 0x7840f189570bba 0x34c42f28d93061a 0x30dc4154d938bca 0x17942658d290dc2)) (q (w 0x326403b87029b2b 0x13fc359863102ea 0x6546ae85d71b2a 0x364c24b895701f2) (w 0x34c40f181e1061a 0x1eca24bc1950bca 0x35046bf47b386be 0x187a24bc495092e)))) (q (q (q (w 0x125424b89578bb6 0xdf41ad8740892f 0x207c3e082ad19ea 0xc44b64c998f02) (w 0x225a698c2fd0946 0x6f43bf4d5d851e 0xdf415881c48eff 0x7840f1836b06fe)) (q (w 0x24245dc8cba9aff 0x4ac2658d230c52 0x203c40f87c10ff6 0x1734256853e9977) (w 0x132c4d84d93861e 0x26c66af87a116c2 0x35ac5f98cdb0e05 0x336e31386a90a06))) (q (q (w 0x351e1568d4706f9 0xdf41ad8d210389 0x364c15684a70706 0x280c16485a11b22) (w 0x13ec131830f125a 0x65424b85d91976 0x365e5e885cc9ad7 0xbe417e8d310422)) (q (w 0x366e1598b4a9b33 0x366407985d71aaa 0xc3427d8d7f1aee 0xac46bc8d7e9b33) (w 0x32ec6cc8d6a9af3 0x32ee2ec8497032a 0x21d26b5c6a909fd 0x35fe26581951352))))) (q (q (q (q (w 0x266c4648ccd0e01 0x32643a086651036 0xb2437b8cf513b6 0x35fc07982f9057e) (w 0x20543e085d71032 0x32660ca880f103e 0x13fc6948d951705 0x276c3864b838a06)) (q (w 0x5d403b87030df6 0x2e0c35986310c1a 0x1f4c095882e9b2b 0xd6c12e8bbe9b33) (w 0x364c1568a7b0706 0x280c16486f70b42 0x280a6cec263125a 0xfe42c54d9f84c6))) (q (q (w 0x32ec6ce8c989b43 0x2a3a64cc4970bb2 0x35fc3e04d9d851e 0x28826bfc80f103e) (w 0xf2c01b4a21837a 0x368e02f80ba8797 0x222264cc30f1931 0x2d2c4988b8300e2)) (q (w 0x13ec504820b0942 0x3652444c0f30bae 0x175c44482bf1b36 0x6540798d7f01e6) (w 0x35e465d85d9092e 0x222627d8c99061a 0x366c5c1c5a11659 0x222417c82fd0bae)))) (q (q (q (w 0xbe2444cc99061a 0x222264cc2cd061e 0xc3c6cf48898bb6 0x1c041e98ce09977) (w 0x1f0467a8741037a 0x336c0ba4ce1903e 0xadc2c280a71686 0x42c25085dd1b26)) (q (w 0x1734079826319c2 0x10bc6a64cdb861e 0x1aa46a782690a06 0x5d431686270c96) (w 0xadc2c280a71686 0x187c08584a11b26 0x2adc2e6828119b6 0xb4417282e914f6))) (q (q (w 0xc3c65d82bf01be 0x222424b819504c6 0x50c26140a781e6 0xc3c61489ee892f) (w 0x202c21787109977 0x336c2df8c4a99b7 0x9ac32688c90a06 0xadc2c289d31686)) (q (w 0xb441728a7b0502 0x98c3b8800b0062 0xbf465d894703de 0x274e187892d05f2) (w 0x312e3e9822710bd 0x22240ca80a713a5 0x2c9c626820c814f 0x8444f749d394fe)))))) (q (q (q (q (q (w 0xc3444481e317ba 0x310469c40a7814e 0x98c626c30f125a 0x283c4f74cbb814e) (w 0xc3c50182c519c3 0x29c4448cbb04c6 0xc340f18c649977 0x35362df88549a73)) (q (w 0x10bc5be4d4f90c2 0x222469c4b7d8d52 0x16fc42c4d7f9976 0x2e7c5f0837c9b2b) (w 0xc340f281e314ea 0x22240538cbb1afe 0x22260428954814f 0x311e008800d188d))) (q (q (w 0x29a54bca9713bd 0x26ac39f4cbb8a42 0x226e44d842d0ffa 0x2146a9812b0ff9) (w 0x29a4d5c17502e2 0x2f445964d7f8b9e 0x36962d88b2c9b3f 0x82c1be4da785fa)) (q (w 0x140a6d4c2f71406 0x189c35484ff1136 0x1ece6aa89ab0f66 0x226e07384a70901) (w 0x1ecc07982f91a62 0x65430f830f0ba6 0x1ece6bf8cbb014e 0x280c6c985b905a1)))) (q (q (q (w 0x82c2f88a7a9aab 0x78c5ee8b2d1b27 0x33aa6aac1031aaa 0x20b43a68cff99fe) (w 0x33fc4134dab8fa2 0x36ac2df87cb0e8e 0x29ec198835f18fa 0x260449185d30416)) (q (w 0xbf415f8b2d17a2 0x174430f8d5505f2 0x1f0a67fc263032a 0xc3c67f4b7b96f6) (w 0x32ec0538d7f0f66 0x1992053c0a70baa 0x33ac39a87b397da 0x2d9c53d833117be))) (q (q (w 0x98c50182bf0592 0x2fb62eb8769061e 0x6f455b8d7717bd 0x2f0c61386f517bf) (w 0x175c6cd8bec984f 0x1d5c3b38bab0ede 0x284437a4bed814e 0x13fa65dc76b18c2)) (q (w 0xafc26e833f0cc2 0x35e45ef8a030e6a 0x13ec13185591976 0x1dac18787570ede) (w 0x2eaa5efc0a717da 0x1d9c5ef87690bae 0x2eae0538c27014e 0x2ec25efcc8f063d))))) (q (q (q (q (w 0x31325d5cbab014e 0x176c5d74bb19a72 0x2f0a053c0a71756 0x1bc46bc8c6d06ae) (w 0xdfc1c1825509f6 0x4743e14bab830e 0x181c1be4bc38e76 0x32e465b82810c52)) (q (w 0x181e09582270332 0x2fb615d82ef14f5 0x175c613c5bf0e61 0x240c4dd826a9977) (w 0x26ee36a86cb0c9e 0x1caa67fc28f168e 0x2f7265dc0a71976 0x2ada6aac92d173e))) (q (q (w 0x266c0de8c6d06ae 0x280c15f8cf50e2a 0x1c743998bab1af2 0x248a4cdc0ad09f6) (w 0x2ff45ee4bab8062 0x17643924bfd9406 0x1cb438e86f10c0e 0x98c4cd80a71976)) (q (w 0x29c3958c27014e 0x266e21e89708c0f 0xc3c05386070e2d 0x16fc39546078b9e) (w 0x181e05386070e62 0x1d0a48dc28f1235 0x309a636c9cd10ea 0x181c053872b0bb6)))) (q (q (q (w 0x181e45b8268814f 0xd6c1598d911405 0x6cc578837f0706 0x170c40c48b784c6) (w 0x1ec4aa4c2790a6 0x267c67588a092ab 0x129c458499f984e 0x18344cf81091a62)) (q (w 0x24d421285010d66 0x9742ec85a70b16 0x36441568a7b0662 0xafc64684fb125a) (w 0x175c45b8b330592 0x2562458c0a704c6 0xb24458895983c2 0x29c13188b71666))) (q (q (w 0x22de04d87a49163 0x107a4cfc3e30f49 0x34c245bc99f116e 0x187c084889b13a6) (w 0x24341be85cd0b0a 0x2ff450189af05ca 0x22c405382631a72 0xacc5fe489b8bba)) (q (w 0x267e0d98af10706 0x22de4e98105116d 0x4246988b271311 0x16142f188b70c3e) (w 0xdf417489af0b9a 0x2ccc4ad8bfd05ca 0x22c40538263133e 0x13a451d489b9136)))))))) (q (q (q (q (q (q (q (w 0x1d2419f828f0b02 0x1f3442f885b0e1a 0x1d2c03d8d5c89d3 0x2dd426e8d690de6) (w 0x26344b88b249163 0xa1c32948b7844e 0xb6c067870f0abe 0xc844b385ef0a32)) (q (w 0xdf419885ed19d6 0x89c45888b70502 0x33e3068b750b22 0x1cec3e784dd1b39) (w 0x33e5ba80cf0df6 0x2034431807b15ed 0x13a406787131896 0x1aac32789330dca))) (q (q (w 0x2dd428186b30d5a 0x1bcc21e874a819f 0xb6e4b3882a850f 0x1732274c1370c5d) (w 0x85c1058a090b42 0x29c0d9838314a2 0x1d02317c2631136 0x1c02458c7470b86)) (q (w 0x309c5a885c30a0a 0x222c14384dd067e 0x14162ac8a7c850f 0xa1c6138b511162) (w 0x1f3461b87ce850f 0x32346c082870df6 0x26045988922850f 0x42417e8b2d17a2)))) (q (q (q (w 0x323444d80cf050e 0x98c3178b330592 0x2f72067c5d7014e 0x2bc41c18a510416) (w 0x226c05382630366 0xb941be4287819e 0xa1c6aa8b330576 0x29c131889b019e)) (q (w 0x4dc60187a4819f 0x28e45e5817f0306 0x18be0438b16850f 0x1e9244dc105149d) (w 0x6dc605889b19a6 0x360a45bc0a7019e 0x6dc55b83830556 0x2e3c08481829313))) (q (q (w 0x22dc1318988933f 0xda067c0cf014e 0xf1e05b80bd078e 0x243a067c30f019d) (w 0x170446748b786b6 0x26266448710921f 0x1eba10ec21d0799 0x29461243cd8b9e)) (q (w 0x21a613188688f5f 0x30c23bfc77f0041 0x6c466949af9082 0x28ee1858c289413) (w 0x204a57bc10917ad 0x148469c48138a76 0x2c961758c00962f 0x32c2598c1971779))))) (q (q (q (q (w 0x2d346304b33832e 0x13c628b84f0969b 0x2a025dec18f19e9 0x7a46904a8183d2) (w 0x2f5e18789ee9797 0x251a5cfc92d173d 0x2ffc2754947925a 0x30065ff8d0489d7)) (q (w 0x27ca5e5c2af1795 0x63c4e049f3834e 0x2706217840e831f 0x2ec21c7c38f1741) (w 0x2e8613180cf0bb6 0x2f8a5d8c957019d 0x2e160bd814d170a 0xbe417e82c5173d))) (q (q (w 0xb2c4c74c258212 0x29c1878c249853 0x2e865d88ba1019e 0x2e82612c7ad14b5) (w 0x33c5d881091932 0x94c63840cf814e 0x2b5e0908ad69743 0xd661ac82bb17e9)) (q (w 0x2dda5d8cd41019d 0xc2464e4c318562 0xbe45e78d30986f 0x2cb46c98bfc979f) (w 0x42418782fd0baa 0x36940db852106b2 0x98c187852105fa 0x29c5d88109019e)))) (q (q (q (w 0x306460188f8819f 0x4240bf8183009a 0x2ec4067830f1913 0x156441b40a7814e) (w 0x2ec607c89cc819f 0x204464cc5c31069 0x1c32658c0a7193b 0x32ee1138d51051e)) (q (w 0x2582669ca090f11 0x4843a74cf5820a 0x34860c886f29a0b 0x1d3a4e7c9cf0e2d) (w 0x1d2a69cc76f0312 0x2d626a0c76b0312 0x27326aec34b0692 0x6246904d698312))) (q (q (w 0x74c5e44d21939e 0x364400680110026 0xc3c496834914ea 0x85c5eb4a7584aa) (w 0x204c2e64d7983c6 0x204e18782e505de 0x2d126bfc3a3104d 0x10c444b4b458862)) (q (w 0x1d1c0908826912f 0x364e16581d69b07 0x1d9a619c09d1865 0x1f2c39587471762) (w 0x132c27f4d9b902e 0x28fe1528a3e9b3b 0x1cca6a0cd410e5d 0x22413b4d399a72)))))) (q (q (q (q (q (w 0xe0c0e187129b57 0x107a6d6c281051e 0x120a138cb9b04e2 0xa641be448383c6) (w 0xa3c44b4daf86b6 0x24e42ec8934912f 0x1f143b088370236 0x46c18f4db18e8a)) (q (w 0x1dc3034db3867e 0x20f46d888389b6b 0x78c18689589b63 0x1bec03b8afa92b3) (w 0x7da57dc7c30e76 0x18cc329863f0002 0x145c32c400183a2 0xb5c10180010a26))) (q (q (w 0x276c190826d0492 0x1af432582271152 0x4ac314862d11be 0x74618684828003) (w 0x1bd2101ca3d1405 0x34844e78735033a 0xb5e5d382788493 0x13345d288db1771)) (q (w 0x2bec3ab45138242 0x2140008d228a2f 0x18fe1ae8cb48003 0x229232cc2cb18c5) (w 0x2f6a443cccd110e 0xb3c63148db83f2 0x28f60448cca939f 0x2bee6ad8bad0eb1)))) (q (q (q (w 0x2ea5d3c1ab0df9 0x1c720afc0bf02be 0x257238ec7bb035a 0x40c4c74cb58362) (w 0x9642bb4ccb8596 0x27413d8b9b083e 0x341a1f2c23707ca 0x29fa2bbc4cb14ce)) (q (w 0x1a9a690c2ff01ce 0x24c0e54d5b9412 0x191632283749b6f 0x23e25d3cba70e3d) (w 0x1c526dcc147119e 0x12143434dbb826e 0x1f6a6dec4bb0972 0x66c3ad4d459a8a))) (q (q (w 0x183455f4dbf8fae 0x149429388d2957f 0x263a67fccff11a7 0xb7c1b94dc1857e) (w 0x370e04c88ae85bf 0x10326e2c0ff11fd 0x15c557468d8d1a 0x371e0448ad8955f)) (q (w 0x36de0bf8db70309 0x59a6e4c7ad12d9 0xa8c46d4dcb8392 0xa8c0fc827891b7) (w 0x282e0738a0a9b9b 0x106a6e7c7530419 0x21ec3594dd18e36 0x15402683ba90f7))))) (q (q (q (q (w 0x12540a58db880ab 0x105620a83e69b73 0x374e0d781ad0de1 0xc7a66bc44f19ad) (w 0x19d433283731122 0x37560da814e9123 0x26126ebc2bf19d5 0x22e45884dd987b2)) (q (w 0x28c49248b9844e 0x12044c04b1183fa 0x30926edc00b1626 0x2945864c258016) (w 0x30bc47780109bbb 0x1114238896891df 0xabc6d1443f887e 0x147428f858692d3))) (q (q (w 0x377e2ba858a9b47 0xc82583c103160d 0x36cc3df4de18c1a 0xfa26f1c75b0e7e) (w 0x17e21f4c00f01ba 0x150c13345f9843e 0x37962188b0a8a87 0x1bc26f3c07b112d)) (q (w 0x41c5274de98346 0x67c0d486f2949f 0x37a66f487149bd7 0x37b638781a90e5d) (w 0x19ba35dc2950d75 0xd144b34c07980e 0x1cec3e687cf0fa6 0x122424885a89bdf)))) (q (q (q (w 0x12461f584228913 0x25c26f8c2950df5 0x18241b84df39482 0x36e06d80f08c13) (w 0x25e26fac0a10309 0x37ac6f44df78672 0x20bc62585609bd3 0x158642f8713101a)) (q (w 0x20ba346c68d1771 0x37ae42f880d1772 0x1f3a682cd05105d 0x1bec3e9873b06f2) (w 0xaf21bcc7c30f9a 0xb6c4144df984ae 0xf44113869085b7 0x1a5c10486349bf7))) (q (q (w 0x2a1c56482410a32 0xdcc2f6848508da 0x20a469188069bfb 0x2b3433682270c4e) (w 0x15645fb4dff86ea 0x1f943eb87eb17ef 0x38063f3873d0fb6 0x1da439a8bf70ed5)) (q (w 0x261a701c75f0eb6 0x19b431486e51226 0x63437949878c4e 0x2fdc3924e05832e) (w 0x6246a0872d0e42 0x4ac25c4bf79c06 0x1a7e43a869f1a83 0x240c46c89530825))))))) (q (q (q (q (q (q (w 0x22dc15b8dde92a7 0x357c1138c969bbf 0xacc1408b6718de 0x1c9c64a876096cf) (w 0x36fc3ff4c959afa 0x20dc0cd87e49afb 0x1a36095868c9b7f 0x1bdc1fe84890f19)) (q (w 0x340ec801114c2 0x2db410d8ddf0026 0x6f45ff89930aea 0x173c15b8a2114ca) (w 0x308c58541d98bae 0x86e3ee88390e0a 0x1c1419c8c230d75 0x12263ee8839106e))) (q (q (w 0x15d616a80cb0ca5 0x21d418f82090522 0x18c43068a8706e6 0xce46c386ed0cee) (w 0x20243fe87d70256 0x259a35dc75b1002 0x1d8419c8a1711c6 0x20e44108837117a)) (q (w 0x1a8c448478d8fba 0x1da26efc0f31327 0x1c444b4dbf9b7e 0x18ec59e87050ca2) (w 0x20dc3c481371412 0x356c5ba48979072 0x269c3284d5b885a 0x2294691854d00e2)))) (q (q (q (w 0x28d431886bf0e0a 0x285c09586a50d42 0x20dc45e87610ab2 0x1c824d3c8391042) (w 0x29044b34a35832a 0x1b2c371857f1483 0x28fc3284e078ab2 0x381c0df89671846)) (q (w 0x1a8446c86bf0dc6 0x22f43b08559142e 0x28fe41c8821106e 0x1cbe3b581950e5d) (w 0x38263b481950e59 0x2ee2705c4ab0ffd 0x240c46c840f1296 0x23645dc494b87a2))) (q (q (w 0x10ac0d887049c1b 0x1c1d0840d12a6 0x121423686950d2e 0x12dc2f6812f025a) (w 0x240c46c86e51772 0xa04543866d0cde 0xfbc1fe83391802 0x20c43f887870fba)) (q (w 0x12ac27a84f3107a 0x1644262849507a2 0x4b62e78e0b0916 0x4b609684ab1041) (w 0x4b42eb84ab106d 0x194415486fc825b 0x1cf43ac8af90d62 0x4be6478281150e))))) (q (q (q (q (w 0x4bc3a78aa90fd5 0x1a9433b86310c1a 0x4be1408c8f1772 0x1ac432882a90e05) (w 0x31fc19c89871bfe 0xa043af882f0fb6 0x1944154870c8743 0xce44c38dff0d62)) (q (w 0x4bc3b4885f0fca 0x2b4414083a1191e 0x141c2548da31802 0x19dc543412f898a) (w 0x285c60086a50502 0x1f7445e876107fa 0x13cc41e8821106e 0x122c262812d025e))) (q (q (w 0x4b62e785d71c16 0x19dc54283011911 0x6c419c89670dda 0x20dc10d87dd1072) (w 0x131425584f5107a 0x4be09685cf0bae 0x12ac10dc78d1079 0x173c262812d025e)) (q (w 0x67c39f412d8bae 0x1f5c2548ad10e42 0x3222097c7ff1006 0xff44e183a18b96) (w 0x173c25584f31066 0x4b40c3848b0bae 0x38043f08ad08d2f 0x45466486508f1b)))) (q (q (q (w 0x23643778bb9037e 0xce42ac89670dc6 0x20dc3ee88390912 0x1a5c255883d1042) (w 0x61c2eb85cf098a 0x25e2244c12d025e 0x1d0a34bc3d1191e 0x244c34b875f031a)) (q (w 0x1c7c0c487588d2f 0x89c34b41898e7a 0x1da40c687488d2f 0xaa432881890d2e) (w 0x368c6008ad10492 0x1a5e26285070952 0x25e415482270ca1 0xff419c812b1802))) (q (q (w 0x1f7445e87610716 0x13cc41e8821106e 0x4bc24584c50d2e 0x1a5e0c98714825f) (w 0x1d2669c8bf71c06 0x2b443b281930e51 0x86c254878d0e92 0x13140968489025e)) (q (w 0x25e2096c5d70b9e 0xf44097c121067e 0x12262e58af08437 0x270c60082b31916) (w 0x20cc0d988b707fa 0x173c25584f509e6 0x1d26096848b0bae 0x194419882a5194d)))))) (q (q (q (q (q (w 0x381c0df89671846 0x1a8446c86bf0dc6 0x225a0dfc5590ffe 0x4540bf8101020e) (w 0x20e40d981bf1772 0x20f441087ff106e 0x13143a484ab09ea 0x6fe09685d70b9e)) (q (w 0x4ac3828d010d49 0x22f43b081d9142e 0x13d441087ff106e 0x175c2e784c50956) (w 0x1ffa3a4c1bf025a 0x1d24255883d134e 0x4b42eb85cf098a 0xadc1244749837e))) (q (q (w 0x12a46d18c0115a2 0x76464a478d8a0e 0x1e362e7878d09ea 0x12ac41e8a3f0ffd) (w 0x6fc3a481870f1a 0x175c2e784c5025a 0x6fe0d68720825b 0x20343fe87d71522)) (q (w 0x34c23a4c2810b9e 0x12dc23285cb0212 0x2a1c3ed87e507a2 0x1acc354867711b2) (w 0xe544e184c509fe 0x122c27d84f307fa 0x1f940d6872c9007 0x200c0c383a0912f)))) (q (q (q (w 0x13cc1fe83951386 0x1cca1d0c48b09f6 0xc642a684f1060a 0x236437783771bd6) (w 0x1aa419a83330cee 0x217c27f88e90d66 0x6b439944f18f3e 0x20bc3f583d109e2)) (q (w 0xa043a483a110be 0x175c26285791802 0x13ec27983fd07de 0xe862e7812d0916) (w 0x1bac46481bf09fd 0x20343eb83391b0e 0x1f9c2168a8e837f 0x157c4bb47499522))) (q (q (w 0x8243cb8847090a 0x2a144b38d070bde 0x1dea242c3391592 0x12143f389670ab2) (w 0x2ee41e884b70e92 0x1bbc46c86b30cee 0x13fc35586e50d52 0x1f6c19c82da890b)) (q (w 0x24c0d880bc8abf 0xa5414086510e1a 0x1f9442d8a91051a 0x1aac372855f090a) (w 0x252c354474989fe 0x61c6ac842d09fa 0x1bae52e86ea8ef7 0x200e415855f085a))))) (q (q (q (q (w 0x1d24401877b112d 0x252c0ad88ae8e93 0x26f427e80710d52 0x20bc43183d1085a) (w 0xe840df874910be 0x13d42eb8591098a 0x13ec279840507fa 0x56e2e7812d0916)) (q (w 0x1ff43eb8d7d1521 0x1d620dfc4fb101a 0x2a1c3ed87e51a2e 0x1acc354867711b2) (w 0x6fc2eb8afb09fe 0x13c21d0c5cf0502 0x1fac3b783d10336 0x6fc1d0885f105e))) (q (q (w 0x13142bc8c010502 0x13cc1fe83ef0bae 0x173c096848b09f6 0x35f435d41bf82b6) (w 0x3346fe43a1901a 0x21d46a083390642 0x1da43c987e50256 0x183446c86e5090a)) (q (w 0x1aa435586770c62 0x259a242c4ff0d66 0x66c3b5842d0dd6 0x10b454944f18672) (w 0x13c43f387590d77 0x200c2428dbf07a2 0xf4435d448589f6 0x217c41788630ede)))) (q (q (q (w 0x6fc1d0848509e3 0x1644262849502b6 0x4b427d85d70b9e 0x10bc03d869082b7) (w 0x441e88227002a 0x357c637800d0026 0xa9c32884890efa 0x300445b82170502)) (q (w 0xe542eb81d91386 0x6cc24584f307fa 0x6fe2e784fb09ea 0x2a3c6c783130ef9) (w 0xdfc1c082130502 0x1aac3728d870662 0x201c404880d09fe 0x33cc6bb877c8743))) (q (q (w 0x1c840d586ff1442 0x12160d984c50742 0x60404681011ab5 0x252c08a8b7502fe) (w 0x2a3a348c8d91772 0xb6c216833114b2 0x1aee0d986911056 0x15da375c35b156d)) (q (w 0xdfc2e683310b56 0x15dc3758b8c8aef 0x216c0d987b90a62 0xe041ad8b8c8aef) (w 0x20a42bb82810706 0x1aa435586e50d76 0x24a21c0c1b309fe 0x2dd45108cf31aee)))))))))) (q (q (q (q (q (w 0x37cc16d4577885a 0xb6e0d986911056 0x1c345108d7718dd 0xb6c679872d0356) (w 0x1ab449986a90702 0x15dc27e86ab0dca 0x217c348882e85b7 0x15dc27e86a905b6)) (q (w 0x13140d981bf090a 0x4b427d84f50bae 0xbc20dfc15b0b9e 0x171c1bf815d0592) (w 0x2d0c5b383570b96 0x300415682a70ca2 0x175c3c681d91386 0x13cc1fe839509ea))) (q (q (w 0x122c2e7812d09f6 0x29ea0aec1bf02b6 0x24cc2bf81d98502 0x5840de86ad16ea) (w 0x13d426283a109fe 0x202440685fd09f6 0x1daa16dc75b146a 0x25c2178c82b1a2e)) (q (w 0x5840de8b7503b2 0x37ca0b0c6ad1266 0xbc44b38161085a 0x1ab449986a911b2) (w 0x131427f86ab0dca 0xa940de80bc82c3 0x1944038870d03b3 0x4ac69188a50d62)))) (q (q (q (w 0x18c40b087691052 0x58626284ff0d66 0x24cc3728a4112e1 0x10b427e86ad0d56) (w 0x58470481870e5e 0x57416d84f1098a 0xff4202815b037e 0x4b427d84f509e6)) (q (w 0x122c2eb85cf098a 0x1d40398130825b 0x2c0a039c42f1382 0x6c4504817f020e) (w 0x1f2c2d480730df6 0x45406885c70a1e 0x119448188d90976 0x131427f8aeb0d52))) (q (q (w 0x5bc1e887bd0ee6 0x54c3e684ab0f8a 0x21ac2eb85cf1386 0x37c2039c5db0f92) (w 0x1a442168a8f0362 0x13fc03986a90f9e 0x12ac27a87c50e3a 0x175c3e687c3098a)) (q (w 0x4b43e987bb0f7e 0x1942039c5db0b9e 0x26ac4d88075853a 0x34c42d480f30592) (w 0xddc18085c70a1e 0x1acc23286770c62 0x1f140cd84ff15d6 0x300410b82810956))))) (q (q (q (q (w 0x1f2443584c51386 0x175c3e687c307a2 0x1d5c2e787bb0f7e 0x3462ed8073025a) (w 0x1cec6f788e31445 0x9ea098c7d30f9a 0x1c435482810bf2 0x26f45d28a8f0ca2)) (q (w 0x1f140cd842d1402 0x1f3c2ac81311886 0x1eec039875701a2 0x173c3e987c9098a) (w 0x175c3e687c307a2 0x1ce2ed812d0f7e 0x2d84255848909e9 0x270c6008217055a))) (q (q (w 0x1f2443585d70b9e 0x252c70340d18bb6 0x13d43e281b3085a 0x131406887cf0956) (w 0x1f342e787d30f86 0x13fa068c5d70bb6 0x12ac3e289c1120a 0x300415b86fb00f2)) (q (w 0x1f2443584c50f1a 0x175c3e687c307a2 0x1efc03980d10eae 0x1bea098c12d0bb6) (w 0x354c03c865103b2 0x1f1420289bd00e2 0x1f3c25584f509e6 0x1cc06887570262)))) (q (w 0x1efc3e6886b07a2 0x122c09687c90f86 0x176c2eb85cf098a 0x346113821a80e7) (w 0x4b611383391a49 0x10bc03d8b7d0a01 0x1c9c0d487048263 0x15b9ba6)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2312459644815663563120083462258719),(1,3874275668825586860071),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(12,50180425894263872336332128754988285986),(16,117660630597718),(28,532374065546827429634485895303),(30,20771479611373918284407259527203119136),(31,3367548648892260790728930442054176270729756678),(42,963884130113773702),(45,8117504253868194504717),(57,1094496220117393614),(58,132503030833198),(83,12952805423),(85,510083890325488161882828259462),(96,869295894964723857),(103,8634085101539662078048),(104,309517351981630540618521763869),(107,66498742345067554189582476),(109,116562393989269),(116,703177750965524787600633831443),(119,73751411801025943633633427),(143,132506990543049),(150,309517351501898090115840081937),(151,37782326473734976247775261),(152,29319845682389375690997777),(158,6936818042713054355603),(173,123154966519841),(175,62871116281940435107168392),(187,1418650926796947470),(196,864778000343236641),(199,3579078221848289452046),(232,1089977225179422889),(233,91819019944070),(234,94018043199622),(235,98416089710726),(237,155186539809360769894013406616960666820642),(238,14905419600110310195234),(239,99515601338502),(246,26296350451642499535708185),(250,1324083581899038726),(251,1324114368224616454),(255,869294245831622790),(257,101167016583342),(262,8929061896873693036678),(263,11678310537),(269,309517351981630540618521722909),(270,15637487750),(282,1058448728514674830),(284,1053944579064430763),(285,1053937981860438154),(286,1053944578930204810),(292,86871888756769),(304,584376614251204040031361687691),(306,94902890714776554564698127),(312,71335294263840300300902575),(323,8965946370125880074378),(331,2271877479334687806636249575604240),(349,1080963428250927248),(353,1378164161628233746),(360,1089973376486105234),(363,8633913992795529773222),(367,940931148534630622182609690656),(369,1085473625216540847),(376,7018307999974621793804271076630587),(394,106115489980585),(406,842269348727054478),(423,1139516821147680944),(428,9335133471322622247056),(435,1135012671898730652),(436,106115422879917),(444,41875550224951558102990071812973871160),(450,12027664488512367419398),(453,1008911880251637793),(455,1008923428546789520),(456,15369765078),(459,1585329197751590944),(467,9334975834338937225364),(469,936862535436583047),(477,963884133267914886),(478,14362927238),(479,70427825131357038657519750),(480,13356040329),(482,8597124086889448800398),(483,53198934889708114599313542),(485,11275411590),(486,133606837706953),(489,37782510941167466200686609),(490,12175328513094859710474),(491,12175328519691929477130),(496,1058466322915647630),(498,9298240006266692165771),(500,579422437386256546727319494803),(507,579422739580835977735416905862),(513,117570471193471488694116358),(518,12322906976431257542726),(522,8043721780623295242378),(524,544759813907237043329574289551),(543,73450656270314461604733078),(546,1026944424327389391),(547,132506990534857),(548,1026937277300465809),(555,8892357587952934846621),(556,1026944424327389329),(566,12470512451469814947858),(574,119861130453138),(577,1089973376754507945),(584,70730204160229230425260170),(585,56826155070416369027793036),(587,8117553796212875042955),(588,10551929462364255281166),(619,123314123386407213708361757),(621,32342344752912628957028366),(624,1026944424931451080),(625,67708000345700844627566736),(627,1026942225773822109),(628,932333094467510411),(629,9298244508215508598956),(630,125359426871453),(631,1139536064882999453),(635,1585329197751205905),(636,9298172442926029996188),(642,309519165923789306921090285597),(647,1917155),(648,1982691),(649,279806791223248854758038175773),(650,29319845686888028321480733),(651,5801308944722386652897029327806496),(653,1026923531391565992),(656,16980517057),(667,197919140020263),(671,131957033337000),(673,91277921253052160548397094),(676,7383693401798483610300883088785451),(679,13355924648408021327914),(681,130305752514731),(687,7707909931336695836263705259753531),(688,41875428490876228158322461255531888687),(696,1135039063399415980),(697,1080994218401956011),(698,34458075464564892649193495),(701,111225787599529900205940815),(705,101167150760104),(727,1675403390463148084),(734,1135041811104358579),(738,224308023312470),(761,139104530268344),(763,14351864145614343323654),(765,14499438098204019736582),(766,8855491110951476633678),(767,14315123789751604543522),(768,14942159955973048975366),(769,15089733908562725388294),(770,15089887040847405711394),(771,14508844018487257410519054),(772,1661864000654606384),(773,3514655),(774,3547451),(775,936862532081139847),(778,3318025),(781,3449113),(782,3547417),(783,1982678),(785,3416349),(786,3547421),(787,3383583),(791,986376289995858059),(792,3547423),(793,14499591230488700059682),(794,14794739135668052885538),(795,3186983),(796,3219763),(797,788217906391629963),(798,14647165200672710262850),(799,1139516820207960209),(801,3350823),(802,19647258394225192691089440),(805,3481903),(807,3547439),(808,1425454),(809,34458075442046894512341010),(810,14942313105852063088706),(812,118210050850963),(813,526983834202693650),(815,3383611),(816,13023883234188380749871),(819,13577312604388663779376),(821,80273610948675),(827,3547457),(828,80273610948709),(829,1080959577744744497),(830,711649014735487006),(831,80273610948710),(832,1089951383434608754),(833,15052993570294320398402),(835,262473514573395310948597170186),(837,34156139369251542462447686),(838,264946977058590268120166260767),(839,3481935),(842,282280555275775397087943393298),(843,702597278212546588),(845,3449175),(846,2842945),(847,27808651527885493341773846),(849,3514715),(851,1080944184179867760),(855,3023201),(856,10551893412126692425745),(858,3383655),(859,14631461015),(860,111611974123661),(862,3416427),(863,3481963),(867,11806353092076122865689),(868,702641815480746012),(870,1711502556964683836),(871,103915594293390),(872,96218677321870),(876,1053922586415644778),(877,436892596644823057),(878,11585118278274758623261),(879,1418702609883955260),(880,9298212975316300472413),(882,3416445),(883,97866602373255),(887,3383659),(891,1026919683100868776),(892,1058460275534569670),(900,810742502202146832),(908,80273610948632),(909,1085492868750647503),(923,1085489020191482032),(924,117661704511690),(937,14161395859),(938,76171219020332837369405644),(952,1085495614979235974),(954,837749804301860922),(956,864771402066083904),(958,927840490828922958),(959,963872585375948886),(960,963869287847886934),(962,981864992377716826),(964,1008886590141939808),(965,34156139261156903793066016),(968,12349259815),(970,986405980098650317),(972,24181431311140196295327758),(974,23879015370781403396653070),(976,1135006073687965820),(977,1085485721589465289),(978,101164868780166),(979,1058463574136578253),(980,963875879145185297),(981,9298244509318241714379),(982,133055538421906),(983,932341339932188702),(984,1026942225236975816),(985,1418702608608264221),(986,15975290227836303171606),(1033,1085473625753428145),(1064,1589797059895279630),(1075,8264925050529462878257),(1076,1080969473349263407),(1077,15302631633),(1078,113813011112078),(1079,2629919),(1080,2292167328366708793777896890294289),(1081,1292568831210160160),(1082,10551947470165694996502),(1083,1058459725644046478),(1084,932357836364963985),(1085,1589867979603378208),(1086,1292568830941724704),(1087,8264979067335235330075),(1088,3383599),(1089,1585320400517603359),(1090,981886980193509403),(1091,2535581004225145997741678519263246),(1092,264943046905883796468719206431),(1093,1080943082252017745),(1094,8855148803293056737310),(1095,1094477525466398854),(1096,129360597014754399646646298),(1097,1026937277166174350),(1098,9335016373882610393174),(1100,11806425149669892284448),(1101,87971601719431),(1102,1292559484488859662),(1103,455589439917763151975300726815),(1104,12482961466),(1105,1585329197751148561),(1106,10551947470165694996494),(1107,86441775180659589822799886),(1108,11142315338119512449038),(1109,131957033336999),(1110,1013406134097330321),(1111,118208171557006),(1112,14362574876),(1113,132506722082992),(1114,13423141001),(1116,2170378777931900061016850704842769),(1117,19647258394225192422604814),(1118,8265123242997524987979),(1119,14508844000472858901004302),(1120,19647258394216945615552526),(1121,3121505),(1122,932341340871843994),(1123,963850593868234838),(1124,3514721),(1125,279803768724178326555694850080),(1126,1445708812874547232),(1127,87421308977238),(1128,132504104542368),(1129,31738103154494604124217358),(1130,1292586425543950368),(1131,3121473),(1132,3383643),(1133,132502896582795),(1134,2842939),(1135,3416379),(1136,2580767),(1137,3121499),(1138,1134987379708313724),(1139,76169447916704787734986908),(1140,3579082717203525926944),(1141,4746623653796788394650044915073158),(1142,1414228693312036890),(1143,68915892971990466314748043),(1144,932347937941610635),(1145,932341891634380959),(1146,14315123807345938333762),(1147,7084265876919165763648),(1148,82473171107974),(1149,788217356300238987),(1150,842269348257251467),(1151,932341340804694166),(1152,1085473625686343855),(1153,3383631),(1154,2892111),(1155,3579028681705249832974),(1156,3416411),(1157,2744607),(1158,134702658117778),(1159,87421308977267),(1160,7896143326083259367563),(1161,1134992872366907451),(1162,837755299443515453),(1163,8929061886975671803965),(1164,19647110820264355939139598),(1165,4169432588349073522705),(1166,842269899086766219),(1167,932347939015483531),(1168,2170465435547780508135207559380998),(1169,95668787273862),(1170,8633913992245169733770),(1171,106114617516174),(1173,837756402579324955),(1174,1876152),(1175,16174882992),(1176,8855446075509857976462),(1177,3481969),(1178,1135030266030686301),(1179,1080987070167130256),(1180,309519165923766777377276010522),(1181,11806208971939372072977),(1182,70730204160228680669446282),(1183,34156139382775536758947882),(1184,2974017),(1185,125359426347153),(1186,1135037413930401964),(1187,9298249016213182505127),(1188,2089335797133173826439968242941962),(1190,132506990542897),(1191,11142315338119445266446),(1192,19647258394225192691040270),(1194,264943046905883796468719206417),(1195,1753275),(1196,9298244486775166017692),(1197,76171218835662161023672476),(1198,87971601793171),(1199,7933036814230610911367),(1200,932333094467453063),(1201,1058466322848465038),(1202,86868264230945),(1203,14020088508102268911676),(1204,72845455256518530608226440),(1205,968389382431228047),(1206,968389382431228038),(1207,8412728725739107090582),(1208,13577366650333239574576),(1209,7084252354570109820987),(1210,118211594215559),(1212,27808651491857247890653210),(1213,792729752087675019),(1214,8855301946026721869968),(1215,125359426822348),(1216,968389382498336903),(1217,3579028655864109252622),(1218,15302664396),(1220,8929151952371149299727),(1221,7084387452663326171179),(1222,130873008645351149733797930),(1223,97868213043334),(1224,783714306764202118),(1225,104879849167558158858846234),(1226,62871522186872349894213771),(1227,720663361889640587),(1228,125359426773199),(1229,111225787599529899735777297),(1230,123709823721632),(1231,968361891486384273),(1232,1013397337668722827),(1233,13577312604388663763017),(1234,118211594494102),(1236,157786428899360),(1237,5801308950768048777592174132060182),(1238,10551929440923711389721),(1239,869293696008708198),(1241,18136064199188913963876366),(1242,1292566082363932698),(1243,9335151509361906786461),(1244,11806479192865420607517),(1245,111527207249060129654824974),(1247,13356005721448725102666),(1248,12322861933837510909966),(1250,1085495067773632685),(1251,157786428801056),(1252,3579028655864109285390),(1253,9298244509316563935374),(1254,10551803340134145040406),(1255,133605092688019),(1256,12765709902292852490266),(1257,73147686864567117368443026),(1258,114363102093451),(1259,190771777732640),(1260,3579082731498653351962),(1261,94904624852840169098043423),(1262,3579028681705518579744),(1263,3579028655864109285398),(1264,13577312604388730871887),(1265,97318457368710),(1266,138554908754100),(1267,932332544376094859),(1268,309517654212968340240143351840),(1269,6368958896100940945220405467365416),(1270,1139544312495145137),(1271,1135040162575089844),(1272,106690913674791253176475662),(1273,563003284097794077),(1274,114363102478471),(1275,1292583126337929242),(1276,8892393620597372199057),(1277,8633778846316015902747),(1278,963884683359764680),(1279,13356171399),(1281,101167016558760),(1282,1562802403186180128),(1283,97318121816214),(1284,87421711687819),(1285,14161477779),(1286,936862535235461255),(1287,16108036264),(1288,4169450602747650113553),(1289,71032804631084653700833480),(1290,932325396946477086),(1291,12765561280205473407007),(1292,3579082724901046706193),(1293,123617277192009961460531234),(1294,4612172457219889520669),(1295,8117288055794293702795),(1298,1085496714558021774),(1299,66498742218955219549765772),(1300,123708816728209),(1301,282280554205720108030715330578),(1302,8412557569159909957800),(1303,176478126473248),(1304,24181431311140196295327761),(1305,981886983818403975),(1307,34155069322960336895287313),(1308,133603012108435),(1309,15570739350),(1310,1058442681200550027),(1313,13023964301730452537376),(1314,4169432588351288246304),(1315,932333094467453073),(1316,579421832738870292026138124488),(1317,19647258430245742634549270),(1318,792729753094414482),(1319,968361891486376071),(1320,72542670448848202592682128),(1321,1445724207648178236),(1322,14020088509201847386163),(1323,12765709898993713274909),(1325,118211594018951),(1327,1558361475721682970),(1328,132506990485680),(1329,1085473625417711761),(1330,1085473625417687185),(1331,209463475404832),(1332,118209446797447),(1333,176478126571552),(1334,29319845686869884500394006),(1335,101165741334675),(1336,1085492869623152800),(1337,10588994098295986184221),(1338,1135013221654552753),(1339,12765583798204147130397),(1340,116009685147786),(1341,12953551024),(1342,37782916796570231252451357),(1343,1089973375546343570),(1344,1085484072388919469),(1345,15302582476),(1346,11806479192865622130720),(1347,11806479192865622065184),(1348,16980443317),(1349,102815478497427),(1350,7084346957107501006992),(1352,37782510941170765541015584),(1354,968361341394993287),(1355,596758432052601336326569279510),(1356,37782510941170765608124448),(1357,2974049),(1358,1585320400517603353),(1359,235851754373152),(1360,544757697290793402271590924428),(1361,869297544769167533),(1362,1094477526137708718),(1363,932332544577454225),(1365,139104328523944),(1366,1825580289944514897476308764278790),(1367,114363102224523),(1368,123616834470152191827386402),(1369,34458075464564892649193490),(1370,111230178284951948858630252),(1371,12953551008),(1372,309514329630138468605683433504),(1373,14020088505352482938909),(1374,96768164479022),(1375,130872714015405558066536474),(1376,8412683685340961161351),(1377,11843372707404541722672),(1378,123615100291544634567647238),(1379,11806479192865420779552),(1380,114859759342597481028821024),(1381,117269494144196338226946082),(1382,37781330205425513064038426),(1383,122407096840658888262115334),(1384,1026944424931295389),(1385,11806208973589042167833),(1386,122105197422654854925770786),(1387,3579078222949680152605),(1388,1085463728873414798),(1389,309514329630138468605683425297),(1390,1085463729074946190),(1391,932356186829086859),(1392,34458075581661781965504552),(1393,1085463728604979342),(1394,1085496716772638891),(1395,2515266397298923014271456770277404),(1396,1504313881274138638),(1397,3579082731498653696032),(1398,3579028681705518268430),(1399,1013430876330262673),(1401,1085497266528559277),(1402,544755278406032920444406988938),(1403,7932901688646181142558),(1404,94905289007702009469853725),(1405,105563720261665),(1406,968388282986668167),(1407,8265082710607321956496),(1408,19647258443765338347929626),(1409,98416425255046),(1410,8633913992245169840270),(1411,986406529719754886),(1412,16616688737389691836617105506075492358),(1413,309519165923712737481087778833),(1414,788210208669253766),(1415,133605696028768),(1416,8634008573885262413959),(1417,968391031765778567),(1418,968376734960574611),(1419,133057081778345),(1420,968382784086392978),(1421,309519165923789295375412863002),(1422,127555698335923),(1423,8855274904080005603375),(1424,72543814313632103021019278),(1425,936862535705018507),(1426,12685058198),(1427,8929061896873693036687),(1428,96718677547955175890878481),(1429,716157012677836886),(1430,134156526223527),(1431,101166211129482),(1432,2398346971400487747601),(1433,2398328957001978265617),(1434,8412728721890547925152),(1435,1026944424864243872),(1436,1053963823470960778),(1437,14020088509751939129404),(1438,720663362090942603),(1439,12885614656),(1440,14362869824),(1441,927828394320977935),(1442,100949475365900790123339790),(1443,13577312602188029493265),(1444,4169401053257889218574),(1445,1135039612953428137),(1446,594267439737468380210417491995),(1447,1585335794820972573),(1448,16107880560),(1449,12322934001327489499150),(1450,123159664451680),(1451,8929021365024385925136),(1452,1089970077414260850),(1453,8412584591307564245127),(1454,68915892971992665942253714),(1455,579413066993516285054074077322),(1456,837768498281513018),(1457,788217906391597191),(1458,8412526042313250930856),(1460,864790096045736000),(1461,7084337941660231131200),(1462,9298244509318241452204),(1463,815247750492995727),(1464,747684959385444494),(1465,6862977020473640075402),(1466,1080977169931051089),(1467,106114684625056),(1468,623994928445985477490598428826),(1469,8265123232005697019962),(1471,968361891486474387),(1472,8966086007002491936902),(1473,1094506663195861159),(1474,599227965676762812595817373842),(1475,968370137823658119),(1476,968361340858089606),(1477,8929061897423448850567),(1479,968361340858146959),(1480,564566853982301698837080866956),(1481,1625855543258439686),(1482,711604477467279377),(1483,96768768532615),(1484,8892141388779454971934),(1485,129758144315562),(1486,14362820666),(1487,9298249016213182513319),(1488,1067478468093370536),(1489,752189109372567687),(1490,12987016787981905813536),(1491,864770299802419233),(1492,10604142622),(1493,109413085282471),(1494,86867928686625),(1495,16241639454),(1496,86441406101644783734988825),(1497,117658348216350),(1498,8892272009660383608988),(1499,8043492043707663343646),(1500,12765628834750780792858),(1501,1085492868750647441),(1502,4612122900030191558685),(1503,72846488427326089379168412),(1504,9298140884736309698590),(1505,8043618171433854951451),(1506,8043694749126906568850),(1507,1013423729169260689),(1508,12953469094),(1509,132505379643537),(1510,106114617516192),(1511,73147945114480550346129558),(1512,134704335896755),(1513,1080981022584717456),(1514,9298212923638247186507),(1515,1135040162575163572),(1516,1139516820946280621),(1517,96768768655499),(1518,1089973376754548902),(1519,94906506713487256108621874),(1520,1089975026021990566),(1521,968376734893326470),(1522,8634058125027780444298),(1523,235851754471456),(1524,842274297200631967),(1525,932341341542989959),(1526,9039985566143269421200),(1527,139101174407344),(1528,76472970675214403706912936),(1529,9298086833846011830353),(1530,106115490029744),(1532,74055635513298408805941390),(1533,968387179649744979),(1534,8929061902373264670888),(1535,16175112368),(1536,132505983910064),(1537,12349202567),(1538,8265082685865290072207),(1539,11843372707404541820988),(1540,309519165923789313519502458912),(1541,87971601817747),(1542,579421832738865784024302960774),(1543,7896138802688328556678),(1544,134156526223510),(1545,7084252339176946802713),(1546,792729752087707787),(1547,7121168378859754864656),(1548,101165808476307),(1549,788217906391654539),(1550,828758549375107210),(1551,788217356098846858),(1552,127556033904821),(1553,8265069165717538734161),(1554,1089990971020664967),(1555,15705227370),(1556,842268797897433222),(1557,12685058214),(1558,564555066033151200969620537478),(1559,8412584591307564245134),(1560,106114214789265),(1561,1058463574069207179),(1562,932346289680801930),(1563,139101174407328),(1564,12765628834200420999194),(1565,9298023757610624966720),(1566,62871780364736984255660168),(1567,68915893012529460567990439),(1568,132504104689837),(1570,702630268192399451),(1571,1026919682631073959),(1572,8412526040113757872262),(1573,9298212957725321977899),(1574,1085473625619153064),(1575,1012654900665982928595003260938),(1576,842272647530389643),(1577,8412584595155989176465),(1578,133603213639815),(1579,8412557571908487667847),(1580,13023964328121953026096),(1581,1013396787711590534),(1582,896303197399957638),(1583,846779546632274067),(1584,8855148803289835233310),(1585,118209849475219),(1586,9298249016762938327209),(1587,118209849376903),(1588,102816350978078),(1589,87421308977176),(1590,86446239585456102966550550),(1592,1026919682631098536),(1593,80273610948723),(1594,133050705985670),(1595,101167217819795),(1596,14630674522),(1597,15704416362),(1598,16242262122),(1599,981870484633411611),(1600,86446239585456102966550542),(1601,12483190842),(1602,264946977058585753522872246294),(1603,1982551),(1604,118209849327775),(1605,1008905284121591904),(1606,85771571437601),(1607,711654509138894875),(1608,6862891406993494630427),(1609,963872585442344983),(1610,123155906691105),(1611,225322920576877649162462814222),(1612,15033172055),(1613,98967590600806),(1614,15034138720),(1615,70727990267133884027461647),(1616,225322920576877649162462814225),(1617,1085495067438088337),(1618,12322780866295170981919),(1620,11806425149670160719904),(1621,1008859097451470879),(1622,1008889338719428704),(1623,23878056036510077672480790),(1624,123159665188911),(1625,100953939423923432374001678),(1626,716158662750658705),(1627,86441553675605619815735313),(1628,264946673646399610962649014289),(1629,594281947880267333963476230187),(1630,1002758937318736161087940681743),(1631,122408351372412926619615298),(1632,123315045737123898500644930),(1633,837770697841623155),(1634,43221496398194944313212960),(1635,1008923970047057953),(1636,788217906391629969),(1637,968376735900000390),(1638,106390084321065885076029457),(1639,932341891634380939),(1640,113811266068615),(1641,67705712670180088998838368),(1642,986402681496125579),(1643,1085487920612253835),(1644,106115490029728),(1645,8929151952371149709393),(1646,7896044218846057586715),(1647,1099001469213524152),(1648,9298249016213182513320),(1649,132505044066449),(1650,788225053955334286),(1651,963817603619627037),(1652,96218677100593),(1653,11585037196439035723823),(1654,7896075762190894997590),(1655,842269349196734606),(1656,963817601472126993),(1658,113810192195719),(1659,309514329630138465305336471574),(1660,963856087935885343),(1661,963849491604750369),(1662,264946977058585738679398146062),(1663,279805581670185881383974608910),(1665,10551893420373096783894),(1666,9298140883638609731611),(1667,14020088509750865256508),(1668,1026944424058552477),(1669,122406174417886809864421391),(1670,1085491220019667089),(1671,1085495068646301872),(1672,63145348290970494991996903881989120026),(1673,69293027771475730904177011535785713690),(1674,86441406191725022686732313),(1676,41875144472763757057525538908229812372),(1677,96218610016398),(1678,1445717610041507888),(1679,8892357563211104788625),(1680,1089987120783999126),(1681,86441553765684210439553055),(1682,23878683284360327426474001),(1683,7600923328665922953231),(1684,9298140877039728304144),(1685,8855419025868774957083),(1686,29319845736439718850330655),(1687,309514329630133965006056054801),(1688,968389382431506582),(1689,8043708243427744768027),(1690,792372904576340262918207832078),(1691,1059696320886729280101571313679),(1693,981886983952621703),(1694,264946673867810079443064709137),(1695,37782510941182860168790047),(1696,12765561280206010277919),(1697,133606233538741),(1698,8043645193034236928064),(1699,1085495066498629805),(1700,1026919682966642856),(1701,10551803340134145040398),(1702,16107069552),(1703,16242311280),(1704,8855491099955487432747),(1705,7600896314764337471503),(1706,9298249016213316763828),(1707,869297544030847121),(1710,8929093430319905046642),(1711,981883686357368922),(1712,14362591262),(1713,16242032718),(1714,12885844032),(1715,16241918016),(1716,10551803339584254976022),(1717,226505905635360),(1718,10551749296938616537105),(1719,14631485530),(1720,86441406047601588206510097),(1721,708145227010688799494803505167),(1722,851281496790909096),(1723,106114214764689),(1724,1135040159957786793),(1725,46528334586882875688620297865438298118),(1727,981834202629136455),(1728,16913186940),(1729,981870487519322139),(1730,1089975026156241062),(1732,264946977058585738679398121486),(1733,1794262),(1734,1794135),(1736,828761299496566952),(1737,102816350814342),(1738,16912449651),(1739,1044951124510441651),(1740,9298140900131283918875),(1741,86446092146665936258908192),(1742,1585335794821455904),(1743,8855387517168890831015),(1744,1085481873164558512),(1745,16175112400),(1746,1139544312495145127),(1747,1139544312495145110),(1748,869298094525005998),(1749,6494042137350181625995),(1750,623989788998456924400863551535),(1751,869295894897729693),(1752,41875611087040486634792030763651694639),(1753,11585118260681968443421),(1754,14508844018487257410519057),(1755,67706930236360894685855894),(1756,986406526565703814),(1757,716157562231423000),(1758,470970237928200221631537325737655631298570),(1760,95667579043891),(1761,968370137823658123),(1762,932341340804694163),(1763,1085463728873414795),(1764,73148055835488382084071558),(1765,4543804502870635771214118203326608),(1766,132502896591017),(1767,8929174493463057711238),(1768,8892357580805170086086),(1770,557138910998504083376164716682),(1771,11585361481450796834863),(1772,1026944424797135051),(1773,8929206034605582499975),(1774,7637740263871517638790),(1775,104876713198547078530416663),(1776,1950091627960025114),(1777,777488611213829415970521333810),(1778,309519165923708233881460408337),(1779,37783101309046414865981457),(1780,85771571175457),(1782,1080943082922844193),(1786,932332544376094855),(1787,309512818472836928721450778650),(1788,8855301943827094438029),(1789,264946674421302480245042307086),(1792,5111761502069282085085689812615227),(1794,702640711069343775),(1798,15237492540627860709402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fcc389828b0ac1 0x2354358415d862e 0xff439b4161885e 0x7660c986f0837f) (w 0xade4b388e31771 0x1ffa16dcde10dd9 0x281450b4381814e 0x29a432843a18336)) (q (w 0x6360c6869687fb 0x267a067c0cf1071 0x10b441544059816 0x219c43844858ffa) (w 0x216a244c1bd0e0a 0xf444df42f185e2 0x2084691876089e3 0x66c4eb8a1689eb))) (q (q (w 0x48419b897889f7 0x1f746558760866f 0x2e9c3ee44fd95f6 0x67c39a456182b6) (w 0x6260c4818d0e2e 0x1cec3ab8a730a2d 0x32a20c6c7c30fa6 0x2b24565451791ae)) (q (w 0xabc15a8b608aef 0x17e60e48492856b 0x216a348ca090e31 0xdbc4b84697885a) (w 0x1bbc46486cb174a 0x1a5a1b7c42d0d82 0x1a5e209841107a2 0x259a067c0cf1079)))) (q (q (q (w 0x4e454a45178a2e 0x1bae11981d48d77 0x124a38cc43119fd 0x149c522471d8662) (w 0x1cd40d186f48e43 0x1cbe5db87688347 0x161a39bc21313d9 0x1adc17c47498a76)) (q (w 0x68e70281a28ef7 0xbfc534810303a9 0x27f41fc8a4883ab 0x19423c6c44b0b16) (w 0x1ee6038807b04f6 0x112c39c8da31bb1 0x9742c547398956 0xe0c53d87bd8a16))) (q (q (w 0x3642401c30f055a 0x1dec2d448978592 0x14ec40188970ef7 0x200e2ec830f0b9a) (w 0xf4411384d3025d 0x27f40048b38825f 0x4844bc43f787ee 0x1d1c19f87ca916f)) (q (w 0x1f3467e873a91c7 0x2ff2494c7c30f7e 0x252e6268a0305ca 0x1f2c3b381ed0e8d) (w 0x32cc40c49538e56 0x21d4648497787a2 0x1e40ba497982e2 0x269e2e98864930f))))) (q (q (q (q (w 0x133426e89b1905a 0x26fe3188986937b 0x2a124e1c5d510c9 0x187a4ebc8a510de) (w 0xf3c02d4a018956 0x134c25d81590bde 0x1b944848623023a 0x1f4448b889e80b7)) (q (w 0x28862e985d5105a 0x2652233c4670cb5 0x114e27c898508a6 0x245a32dc08b0841) (w 0x1d341b989b91386 0x288e4268a82932b 0xc2c10e88b518cd 0x101c2b680bb16b2))) (q (q (w 0x14ec29c858b1446 0x5ac0e344078b1a 0x77c53d82e7009a 0x31dc61582f70212) (w 0x318a0e3cc0305fa 0x2240e98a23858e 0x300c5ac81c70ee2 0x129c60085cb1796)) (q (w 0x2bc2c6853b1402 0x71e63181d2815f 0x1fa2057c0af080d 0x280441d80a7051a) (w 0x1a040818a3a946b 0x2ec035806116b2 0x9f40fe88b50a7e 0x155442e4a3f9a36)))) (q (q (q (w 0x278413a83d10aae 0x149417f882d0a22 0x128c2e280e708f2 0x10c07b839b0c06) (w 0x24cc0b981750822 0x1aa435686311206 0x40c28183cf0d66 0x1a042168b490186)) (q (w 0x224047876d1016 0x28fc0388093012e 0x194454184ad0e62 0x21340578861146a) (w 0x280441d879b0fee 0x20b2057c187092a 0xc4451640e7960e 0x29a417e8a7f04ee))) (q (q (w 0x1716005810b03fa 0x2d6402f83cb0175 0x171642685c50616 0x21724f0c5e11059) (w 0x2142084a2d8ba2 0x974602858a947f 0x286a520c6cf1b5e 0x2f645ac4a49860a)) (q (w 0xbe44a382e914b3 0x20ec053865105fa 0x1aca52ec30f1402 0x24c4451880b137e) (w 0x2f241528b5704e6 0x194417782e914f6 0x6542bc87e9014e 0x6563988a011076)))))) (q (q (q (q (q (w 0x1db40ca8a5913c9 0x297407981090942 0x187c256853f0b9a 0x280441d80a70ca2) (w 0x6563f4830f0af2 0x2c0c1928dab0389 0xbdc1a681090216 0x120c18a861f05fa)) (q (w 0x6540fc829f16ee 0x1fa40538651061e 0x101a0caca011076 0x2a0c08481c508aa) (w 0x2d641ab82e305f2 0xe0c4268275049e 0x2c5c6ae8d850c3e 0x65443082a714f6))) (q (q (w 0x280441d80a70ca2 0x74a18ac7e9061e 0x318c08481c51b8e 0xe0c1ab82e305f2) (w 0x2f3a192c1fd054e 0x129c38d81c502fa 0x36bc12e858b0162 0xc5413d832516b2)) (q (w 0xe0c6ae861f1b0a 0xa9c1878b1714f6 0x29c328819510c2 0x280441d884d0fd2) (w 0x2fa40848bce832b 0x105c5404315814a 0x282c69884a3094e 0x247c2f08dc8864b)))) (q (q (q (w 0xbe419281d305a2 0x9ec0fc8b5903fa 0x336c28143258c3e 0x371c04e86a9069b) (w 0x40c0ba81d30c4e 0x1db40cd832501e6 0x654500883b062a 0x9ec03881fd0c3e)) (q (w 0x20ec0798982862b 0x1d32192c76d1402 0x1b6c0e4811b02c6 0xb9428d82e70fa2) (w 0x336c405832505f2 0x1143b687110716 0x29345b78dc7013a 0x280441d884d03a6))) (q (q (w 0x7f40fc819506da 0xc540f3827b00e2 0xc5630f83151446 0x13fc20bc8c91121) (w 0x1d3448b89bd0236 0xb9c54181bf02d6 0x1f4442682f505ca 0x280441d81950336)) (q (w 0x4ac2b48a968db7 0x6fc261882d0bc6 0x1f444268a83093e 0x280441d81950336) (w 0x1b6c17c861f01e6 0x14c02b88af0eda 0x74c11982370092 0x9d40fe861f1446))))) (q (q (q (q (w 0x2ef44324237862a 0x171c0b585f50e9a 0xafc457876d10d6 0x74c63180e301b2) (w 0x8b42c585890fa2 0x2e841158251049e 0xc5413a823716b2 0x20ec42681f903fa)) (q (w 0x1a0211bc61f1402 0xbf460183158206 0x187c11b827d17b6 0x5d466d89c6846f) (w 0x20ec0388089013a 0x128421146db9402 0x1b6c13d80570fd3 0x2bec08581030d02))) (q (q (w 0x280441d819506da 0x3cc30f81090eda 0xc7419c89a69307 0x20c00386570586) (w 0x18c4306882d02ea 0x277c359812b0246 0x260c405842d1106 0x8b43e88b5905a6)) (q (w 0x7e413d821f0466 0xec3cd87f717b6 0x42c08186810db6 0x20ec0ca836d15f6) (w 0x187c084876d1402 0x195e11b886101e6 0xb4436dc2e91659 0x195c17c82fd046e)))) (q (q (q (w 0x17544a34983801e 0xbe411b8983134f 0x35524c1c65705fa 0x74c1638659046e) (w 0x187c17c81fd1306 0x28824dfc65705fa 0x1c445418295074e 0x8dc430884d012e)) (q (w 0x280441d81950336 0xb1c5ac80d901c6 0xbe40fe898303a6 0x195c17e81f90c3e) (w 0xbe41638bcf137e 0x7f44c181d30cb2 0x26fe30f865705fa 0x1c424e3cbcf0c3d))) (q (q (w 0x140c27b8425187a 0x20b2510ca011076 0xc7409589171722 0x2884359860d0646) (w 0x271c25184ad0782 0x9ec367821f04a2 0x3643e88b59137e 0x196450580e3058e)) (q (w 0x21340cd898303a6 0x21840ca8a011076 0xbf40fe81f9046e 0x187c32b82f9057e) (w 0x2944bd88fe846f 0x36e46e143c1986a 0x25b450586811b92 0x7f411b876d0782))))))) (q (q (q (q (q (q (w 0x8de30f865705fa 0x1d3421284cd0a29 0x20b46e4813713aa 0x1f445378db90d02) (w 0x9cc30f8be3115e 0x280441d82fd03fa 0x187a1e0c281032a 0x8dc1e086578212)) (q (w 0x21341ee8a828783 0x187c04e87e912f7 0xc5608583148fd3 0x1fa63f489838c3e) (w 0x18544dfc0c51af5 0x92c29981dd0c02 0x160416e83050106 0xddc0ba89870afe))) (q (q (w 0x18c430e893306ea 0x220c35986ad0cee 0x212c216819b13be 0x8dc140879b0fee) (w 0x280441d81950eda 0x260c398803b1016 0x215c1e080f30fd2 0x336c03c8324938f)) (q (w 0x271c43082a90e22 0x66c11b87e91016 0x20ec0ca83c10eda 0x13bc0b643259402) (w 0x2a1c48b886500ca 0x1f440ca884d06ea 0x336c4bd841e82db 0x5b433a88c90a06)))) (q (q (q (w 0x14e42c28a830392 0x28ec17282e70d02 0xa745ac851b1446 0xa041b6884d0552) (w 0x6541e0876d0336 0x7e417c8a011076 0x8dc17e827303fa 0xbf20b6c3250c3e)) (q (w 0x5b419282f90db6 0x3c4d382d08fd3 0x5b417e87e905f2 0x7240b1497b864a) (w 0x196407180d9122e 0x28bc1ba897b03a6 0x95412b8711087a 0x21843f48b590536))) (q (q (w 0x7e40fe861f02da 0x66c19282fd05f2 0x8dc14083c10eda 0x6541b68a011076) (w 0x5b64c182fe82c7 0x29aa0cdc5cb0b11 0x26dc2fa8995098a 0x2d6418084ad0b92)) (q (w 0x1cc40d683110616 0x654500883b02c6 0x15bc54142378c3e 0xc2c5ac861f046e) (w 0x8de42681630622 0x1c4433a843d153d 0x6b44de84fe84af 0xc2c5ac83630e9a))))) (q (q (q (q (w 0x1b1c33a88c90622 0x58c18087310662 0x8dc0ca8a011076 0xddc12b8860846f) (w 0x9ec140829d0536 0xc441858b590602 0x20ec0b18731035a 0x218212bc1951402)) (q (w 0x1712192c43d15ba 0x109419287110536 0x8b430f8a011076 0x58c188830b16b2) (w 0x280454e883a864b 0xc961928731032a 0x1acc33b8ce906ed 0x1cc40d68301064a))) (q (q (w 0x8b40ca8a011076 0x58c188830b16b2 0xdcc38e874c864b 0x20ec39881ad1372) (w 0x336c51781951402 0x13402280990392 0x3c1928089013a 0x6b4185830106da)) (q (w 0x280441d81630e62 0xc9611b8865032a 0x6b4051808f0699 0x23240ca8a011076) (w 0x129c540408f8cea 0x13dc2128861053a 0x5d407c881d1106 0xc441858b590eda)))) (q (q (q (w 0x20ec0b18731035a 0x189c03881951402 0x1c4433a88c90cda 0xf046e2834c8783) (w 0x280441d8731035a 0x1a0433a88c9032a 0x13fc26580e6869b 0x20ec0d680970c3e)) (q (w 0x19d446481951402 0x8dc432808f0d02 0x1402073c3250e62 0x4d40a38cdb126a) (w 0x39c1e0834d014a 0x19d4464808f0d02 0x280441d8731035a 0x23e1928237032a))) (q (q (w 0x9e2073c2cb0279 0x8ac07386810052 0xa043a687d10662 0xddc4dc8a8506e6) (w 0xc2c5ac8301011e 0x58c39881ad0622 0x21940ca8a011076 0x2b0a047c325046e)) (q (w 0xa6c1bb886119b6 0x2fac42e8281053a 0xc04115823504f6 0x6b4188830b16b2) (w 0x280441d81630e62 0x23c11b8865032a 0xb440b640e783fa 0x1a040fe81630616)))))) (q (q (q (q (q (w 0x39e192868101ce 0x218209ec08f04ad 0x129c2e58a21138a 0x4ac4168b070796) (w 0x45430f88af0eda 0x19d432f88c90642 0x1f4419c8a850cda 0x87c126822b04a2)) (q (w 0x23c073800b027a 0x2d64180823710ca 0x1cc40d683110616 0x654500883b02c6) (w 0x39e1098482811f 0x4243b68afb1231 0xdb4500883b01e6 0x22740ba413d832a))) (q (q (w 0x2a0a0b6c07702c7 0x162427582358ad2 0x8de0f0853b0622 0x936004800f0219) (w 0x20ec128c1ad0e61 0x1db212bc1951402 0xc1439843258cae 0xf061028266869b)) (q (w 0x187c42684431505 0x23c3db80851016 0x45c5734443864a 0xb7401f82430632) (w 0xddc1ba826712e2 0x14d433b864f1266 0x291435986ad0a4e 0x342a08bc50313be)))) (q (q (q (w 0xc660408615137e 0x152a2b7c9c30fa1 0x886110855d0cce 0x202c03884a10841) (w 0xc9404787b7010a 0x2b52221c4430c3e 0x26c22aec11105c2 0x1aa427f84c709aa)) (q (w 0x3cc22181750c4e 0x95c500883b064a 0x230412181628b8b 0xc0c1828ad503ba) (w 0x4f42ae837282c7 0x6543cd884b02c6 0x187c398808f0f6e 0x189c336862b0c36))) (q (q (w 0x95c079844302ea 0x128432d413d864a 0x4f432a84291016 0x13fc21283f30b8a) (w 0x20ec3fb884b0a06 0x1aa430f83151402 0x3cc22181750c4e 0x20b209ec32504ae)) (q (w 0x21940b1c4c70ba6 0x13fc21c8cbf0d06 0x280441d87f70a06 0x81416e81dd0c0a) (w 0x90c3cd8b33117e 0x654598828b02da 0x5d431386a91096 0x1edc09e871100ee))))) (q (q (q (q (w 0xc9412b80f3011e 0xc5421a8502862b 0x1dc0ba86270d52 0x95c192813d0e22) (w 0x1edc500883b01e6 0x814584413d811e 0x9a406480410036 0x193c0ba817304d6)) (q (w 0xc1a102c2dd0c62 0x18cc2fb865d01ea 0x1e6c3fb884b0bfe 0x90c3c8826684af) (w 0x90e09e808f0f6e 0x65433b834d06ed 0xc964f087d0862b 0x277c21ac403159e))) (q (q (w 0xc5412b85ff03ba 0x814040807d0486 0xddc1ba830105ba 0x6543cd87f71096) (w 0x193c33b808f0f6e 0x280441d85030d66 0x1a0404584068873 0xa0430f8afd1996)) (q (w 0x1edc1458711089e 0x2fa203c195011e 0x2bf40578ca3043a 0x1c4422782810c3e) (w 0x65404787b70516 0x11e46008418817f 0x1a0408a882d0c3e 0x2440458173114e)))) (q (q (q (w 0x101c3e880bf00e2 0x4f4500883b089e 0x1edc14587110502 0xd2203c195011e) (w 0xdcc1708113076e 0x2b2c30b80fd0606 0x10c2fb80070c22 0x5cc0648499003a)) (q (w 0x2146818a3f081e 0xa2c14284071016 0x18c430e89030872 0x140c35986a90cee) (w 0x20ec3cd87f71096 0x23c3db81951402 0xccc1a0856e803b 0x241420940fd832a))) (q (q (w 0x7dc660852d09fe 0x464021826d15ce 0x21420186010082 0x18c468180c90c9e) (w 0x1cc2021c6370c0a 0x2b54565804301ee 0x1fdc425837301fa 0x20ec00e84290f36)) (q (w 0x65414182851402 0x23c3db86311a06 0x1e4413640439016 0xc1c07b86010082) (w 0x212c56a86330cba 0xa1409e879b0fee 0x32404787b70506 0x1cc207ec1950602)))))))) (q (q (q (q (q (q (q (w 0x10c07e81198606 0x65432786311a06 0x202c04787b7010a 0x3f608c81948087) (w 0x315a08cc13d05f9 0x135c3e8874d00ce 0x3f456586050806 0x8c00b80290176)) (q (w 0x213418081191246 0x20ec3cd87f71096 0x1edc14182851402 0x14ec1408195011e) (w 0x2ec0348a82802f 0x213449180230052 0x462011c61f011e 0x1d3401180678b96))) (q (q (w 0x14ec00b837302aa 0xa042c68281032a 0x109402186b309fe 0x74405842919b6) (w 0x5a200bca011076 0x2d64057825f04ba 0x1634140861f0a76 0x18143a682d3129a)) (q (w 0x1fdc4258cc1169e 0x1edc14182850f36 0x13fc2628195011e 0x8e1408a011076) (w 0x8c43282350b15 0x5c33a88c90c3e 0x336c212884d022a 0x20ec00e880b0852)))) (q (q (q (w 0x8d200bc2811402 0x286c16f4023909a 0x8c4328cc10c0a 0x1e6c3fb884b0aae) (w 0x162c0ca8a011076 0x23c3db8283050a 0x280441d84ff032a 0x19b435482810c3e)) (q (w 0x5cc31486270dca 0x1edc0428425002e 0x744058429011e 0x1a0a00bca011076) (w 0x280441d860502c6 0x6541bb837505ba 0x8e42587f70f36 0x1f42021c34d0329))) (q (q (w 0x10c01183350baa 0x8e0ca837706ea 0x1a0c26b84c70265 0x1e00386030c42) (w 0x22a4064801b0082 0x340c0b9826b04d2 0x8c33686271102 0x1fdc425856310ba)) (q (w 0x214500883b0f36 0x180a011c08f0f6e 0x9a4064801b0082 0x2204681817304d6) (w 0x286a021c0850c4e 0xddc1ba80af869a 0x219466080430cda 0x1e6c3fb884b0046))))) (q (q (q (q (w 0x10a404787b7032a 0x20ec00e880b084e 0x2ba011c0171402 0xddc1ba879b1096) (w 0xb1c48640af832a 0x17542c582f91a3e 0x2bc66040fd8bea 0xc0419880fd10ca)) (q (w 0x212c426837706ea 0x654500883b0fee 0x28b2057c4c5027a 0x131c4328aad1152) (w 0x3304064801b0082 0x9ac134868309ae 0x22040218d0302e6 0x8c057866d0c4e))) (q (q (w 0x10943cd87f71096 0x23c3db808519b6 0x7440584270852 0x6e00b8a011076) (w 0x1acc33b820506ed 0x5c00d84ff11d2 0x1fdc425880b010a 0x654500883b0f36)) (q (w 0x5c200bc08f0f6e 0x95c2ff81dd086a 0x90c040807d062a 0xddc18082dd040a) (w 0x193c318840711d2 0x212c27f86b30cee 0x280441d879b0fee 0x5c04787b7032a)))) (q (q (q (w 0x161c2e385f48037 0x8e30f884d046a 0x21942658a870649 0x20ec1ba83310046) (w 0x7421281951402 0x1063b6801b098a 0x21740058dc119d5 0x1f4419c85dd13a6)) (q (w 0x20ec265882d0bc2 0x23c3db81951402 0x2bca057c65f027a 0x2c945ac40fd8ad6) (w 0x3f409e85870a76 0x2bc4328023046a 0x8e262884d0c3e 0x7421280410cda))) (q (q (w 0x6e3b6801b002e 0x8dc2c6892300cd 0x2fc38880910c3e 0x5c00d82810516) (w 0x654426801d084a 0x5e3b6808f0f6e 0x12743a98b1913a5 0x232401184fe8037)) (q (w 0x1f44542866d0cea 0x187c42684a70e36 0x76500883b032a 0x30a45f1809b0d01) (w 0x8e30f813d011e 0x279459787710b99 0x7400782c70602 0x26044c7802313a6)))))) (q (q (q (q (q (w 0x23c426871b0036 0x187c2538017027a 0x1d4c4b6401b8bca 0x2d3c3a6401d8016) (w 0x1204448813b1192 0x29fc0c28975022a 0x1f4419c820d164e 0x129c0ca8a011076)) (q (w 0x5c30f801b003a 0x24ea011c08f027a 0x1c4466d8301145e 0x280441d8b8f1806) (w 0x5c04787b7032a 0xbf418089f28083 0x60c35d8b850e9a 0x280441d8041030a))) (q (q (w 0x5e00b813d032a 0x8c00b83af1631 0x4f4047801b003a 0x83200bc61f095a) (w 0x6e09e808f0baa 0x1202011c0171385 0x8c53f89750ba6 0x187c253813d0036)) (q (w 0x2ff200dc01710ca 0xb1c2c3853b0b96 0x30a400e898f0e36 0x21942b4801b0016) (w 0x187c2538a83002e 0x5e09e808f109a 0x6200dc5e71385 0x149c42840238782)))) (q (q (q (w 0x106451891b00ee 0x19dc1bb820506e9 0x100c305817080cf 0x99c2ff82570c9a) (w 0x1fdc4258227066a 0x218451a81950f36 0x2be04787b7002e 0x10dc05fc31902e1)) (q (w 0x88428181dd04ae 0x186c30588c90d96 0x192432688810d7a 0x1e6c3fb884b0c8e) (w 0x218451a88570082 0x204500883b002e 0xc0c04787b700fa 0x2b9a07ec195060a))) (q (q (w 0x5c427f81551982 0x186430e86270d66 0x1a0c01a80eb021e 0x95c30a8117086e) (w 0x90c01f860503ba 0xbf40f780af01fa 0xdd41808303060a 0x1e6c3fb884b06ee)) (q (w 0x2041f7813d032a 0x1c4443b885d00fa 0x28d442b87310082 0x23c3db801710c2) (w 0x21345418a011076 0x2fa01fc61f00e2 0xc0c18281dd04ae 0x6543cd87f71096))))) (q (q (q (q (w 0x218451a88570082 0x204500883b002e 0x2be04787b700fa 0x1a0c01a80ed0225) (w 0x17ec30181dd0c26 0xd603e80811a16 0x3d408880c502e1 0x14bc2a1857c817f)) (q (w 0x1a1429a81f1070a 0x2bc05f85fb006a 0x23241108503086e 0x1ad4377861b1266) (w 0x19cc33a86271102 0x217401f866d0ce2 0x20403e871110ee 0x1e6c3fb884b0082))) (q (q (w 0x218451a8a011076 0x170c04787b7002e 0xfbc398840b10ae 0x1c430f884d1506) (w 0x36e41ec895e806b 0x6c43a684cd105a 0x13fc27b84250e22 0x2184500883b0a06)) (q (w 0xb4201fc61f002e 0x29bc4558b851476 0xddc18082fd05f2 0x60c01f86b30cee) (w 0x1c401a876d115e 0x218451a813d032a 0x12b404787b7002e 0xd630f884d1506)))) (q (q (q (w 0x10633b864f1a69 0x254457803f0305 0x1c4430f884d1506 0xd402086b309ee) (w 0x23c3db813d146a 0x20ec00b8861032a 0x149c2be403f9402 0x1f4413583750036)) (q (w 0x189c113864b0cda 0x6540b986070c5a 0x1edc00b8861146a 0x95a00dc857011e) (w 0x22fc1a380f7024e 0x18140f786691982 0xc140aa82fd0c6a 0xddc1ba83010606))) (q (q (w 0x1cc43cd87f71096 0x1b0c1108503086e 0x21dc42e801b10ae 0x13dc388884d1506) (w 0x13fc01f876d0c3e 0x1b54500883b0d66 0x5c4308a350082 0x65404787b7027a)) (q (w 0x8a400340af806a 0x9a445480f701ea 0x19b4313888102ea 0x21dc42e801b015e) (w 0x1cc43cd87f71096 0x187c4268a8307de 0x140c21b84ff0daa 0x10435984f70e22))))))) (q (q (q (q (q (q (w 0x1edc09e8a35006a 0x5c4308195011e 0xfc3b68a011076 0x1a5434384bc800f) (w 0x325c263801b044a 0x10643e8882d0256 0x30c3a98c2901c6 0x22c048898f0d02)) (q (w 0x1c4401f876d000e 0x13fc27b8437098a 0x1a9435986d50a06 0x2a0c1f780350082) (w 0x280441d884b109a 0x218451a813d032a 0x187c04787b7002e 0x1e20588570b86))) (q (q (w 0x19c00dc6b30a05 0x1fdc425876d010a 0x1edc51a81950f36 0x20ec003880b085a) (w 0x2804047801710c2 0x6c45c28916806b 0xc04457818305fa 0xddc1ba80711312)) (q (w 0x140c35986770082 0x202c2168035003a 0x218451a861f000e 0x654500883b002e) (w 0x94409e808f0f6e 0x1e500883b032a 0x305200bc09915b9 0x10b44834035801e)))) (q (q (q (w 0x23e1a28ca8807f 0x12da057c3f50829 0x1b9c4c740bf8996 0x3164858b448187) (w 0x612075c93d0845 0x2e1417e40ed865a 0x3f6083814518aa 0x13fc35689330af5)) (q (w 0x4462e68531021f 0x30b2089ca9b09e1 0x289408bc011001a 0x20dc65c87608233) (w 0x27460741338e0a 0x4f611c823d0012 0xe620aac1150971 0x58e223871b0f4e))) (q (q (w 0x2754557809d00b1 0x91c190419587c6 0x116428642058496 0x64c68a42218372) (w 0x26dc2db8bca844b 0x27dc45242358ad6 0x16fc64d42378256 0x91e04d8cd48487)) (q (w 0x92e41a85bf1075 0x94663689790f85 0x95e646815b0fb9 0x1dc401880090921) (w 0x2c0828a7e84bf 0xb4e1178ce484d3 0x1fec16ec5c31009 0xb864bb840e85bf))))) (q (q (q (q (w 0x249c0fc8bdb0151 0xc66227858a862b 0x1c8a192c19d0e45 0xcb63bf87410342) (w 0x2684023862f08a5 0x226c1878c19118e 0x33e43ae832d1022 0x61c40a877f112a)) (q (w 0xcb41a48cd8865b 0x30c43c04347830e 0x61c1968d57068e 0xcb467387d8865b) (w 0x1d0440a8942868f 0xcb43ec8cc7068e 0xcb467d8810865b 0x6a455b87d8868f))) (q (q (w 0xcb43808723030e 0x33b41868c02869b 0x1d744678183069a 0x6740c887d90e82) (w 0x61c00487230352 0x289a186c32d0e02 0x26c684850717a6 0x231c59e804d008a)) (q (w 0x1c8c0ce87411816 0xd1c1968701102a 0xc360c388d1061a 0x1c041868cf10eb9) (w 0xc943a0430d865a 0xcb4380830d19da 0x1c043d48187156e 0xf4450c430d865a)))) (q (q (q (w 0xcb618088ca864b 0x1da21a3cb7b1251 0x1d843b5875f0a26 0xd3639a875b0eae) (w 0x350a175c2eb1841 0x133425d43138626 0xebe14a899a870b 0xd461a9835116c9)) (q (w 0x9ac1368cbb163d 0xe160908384876f 0x18a446f89091a25 0x216c3e7833f114a) (w 0x28c21e0c5d70bb6 0x216c4048b7507a2 0x176c6a743ef8e1e 0x103e1778b2c880f))) (q (q (w 0x1cd43a18a170e75 0x20ac09587ce8827 0x10d61468266882b 0xc3c55b8a750705) (w 0x110e4708db28873 0x5de6d9811b02ed 0x2944ea80530789 0xefc119813c878b)) (q (w 0x241e288af1866 0x78c052830b186a 0xf0c231413d83ce 0x111e2df8006878b) (w 0x1734229c1e3141d 0x15940b144919aaa 0x12660da899c82c7 0x22fa057c051015d)))))) (q (q (q (q (q (w 0x65c6b644d780ee 0x141e2ec877a89ef 0x9c0e4808918e9 0x27bc10b8bda8a27) (w 0xbd417982c5059a 0xb141668ce08a87 0x9e414e86f68abb 0x15742b7c2c51b9a)) (q (w 0xbd411982f3125a 0x2c5c62645438a86 0x1716166861e8b6f 0xe0a2f3cd930216) (w 0x61c64a84fd18a6 0xdd446b8d068bf7 0x1dac2bd876e8bff 0x11fa2bdc7690eb6))) (q (q (w 0x35e42ae4607890e 0x184e10b855c8c23 0x4322b7c2330add 0xd1459846159506) (w 0x1f8c42c87470e16 0xe4c5e584470c2f 0x2407982cb0c2a 0x27bc29d86f718d2)) (q (w 0x15bc2ea85b70ca2 0xbcc16685e7125a 0x17e230cc2c505ea 0x316c30a83931796) (w 0xcac5f0861900c6 0x27bc29d85b70dee 0xb1416582cd0baa 0xbcc496856f0012)))) (q (q (q (w 0x17122b7c2f50bce 0x15be2b785b78212 0x1716210850b1261 0x179a30cc27f0ca1) (w 0x19430a45438a86 0x50456881690c37 0x24b429e81890012 0x17544f7855d030e)) (q (w 0x179c16282cb059a 0x61c1bf856f0b6e 0x24b42db85fb05e6 0x136c3a3453d85e6) (w 0x111c63e88270ece 0x353c088885889b7 0x358c125844718fa 0x14f426285bd0223))) (q (q (w 0xb342ea856f05e6 0x5ac24780f08b7b 0x186c30ec2c50596 0x16dc49682cb0282) (w 0xbcc2f380090b7a 0x24d44f281108283 0x15bc29e81410bc2 0xb342ea82c505e6)) (q (w 0xb2c62d41118bbe 0x5062db85e70012 0x1d82088c3270222 0x242c652453d9782) (w 0x308c41c45bd9a06 0xa3462c461b96ea 0x20d43f188590a02 0x18862238c7d1a9e))))) (q (q (q (q (w 0x24b42db81410bf5 0x175421c414185e6 0xc9c309837c8873 0xbcc2b782cd13de) (w 0xec22fdc5d5058a 0x100420e46138942 0x1d9c598870a8c5f 0xb3419884470fc6)) (q (w 0x132c31046338116 0x216441388351116 0x2b4430e4621888e 0x205c31086170952) (w 0x17842238c870ece 0x134022808b0c66 0x50449685e701e6 0x16dc2fd865105e6))) (q (q (w 0x150c08885df059a 0x209a254c56f0baa 0x87c567805907c6 0x1c2c00c81dd00ba) (w 0x1d1c1a08343022a 0xdd40b884f70102 0x193c3188067011e 0x15642be86d50cee)) (q (w 0x1fcc3c7883f051a 0x31f43f188590ece 0x157410084471a9e 0x14c40a085e701e6) (w 0x194416282f313de 0x177c16685b70bf6 0x15bc2ea85430222 0x17c1e340198952)))) (q (q (q (w 0xc44632405d8012 0x111c26d883480bf 0xbf2088cd63011f 0x1bdc188805f128e) (w 0x17e00c82c5059a 0xc920a0c3d10f31 0xc3c2c142c58996 0x82c39b8bdc859b)) (q (w 0x2ec44708bde864b 0x20443a287611042 0x92a1e3c7c50e4e 0x135a254cda5014e) (w 0x5bc3828867192a 0x1c144aa883689b7 0x3443a244f78f8a 0x208441b883d0ffe))) (q (q (w 0x1942068c9350f8a 0x10c420845838536 0xb242da877a8b6f 0x171c3bd45e78616) (w 0x70c15283828bf7 0x26bc29f83128c2f 0xc3c1c18bcd054e 0x238c285805a8a7f)) (q (w 0x14fc28481c11162 0x210464384b1130a 0x17b202dc4950b86 0x3a46d98a5708ce) (w 0xc5c45888e309a6 0x188c2e185c1092a 0x18a4372890911be 0x80a074c12b135a))))))))) (q (q (q (q (q (q (q (q (w 0xdfc1c1833111da 0x237c02d80e90382 0xc3c39589ad0c52 0x34fc41a812b062e) (w 0xe741ea405b8b86 0x1a0c2f585450936 0x12f426784d10b5e 0x1b5c002846b1a82)) (q (w 0x90430286530d12 0x2a145438ad30412 0x2424372869b0cda 0x26b4314862b0c4e) (w 0xce409585c101f2 0x1fcc3c783210e56 0x1f8c19c812b107e 0x1972002c5c300b6))) (q (q (w 0xb5418382c30c72 0x2a1454380fb0412 0x182c3368875135a 0x170400286650cbe) (w 0x170c02d87e30256 0x182c4d6872a800b 0x4ac002831f0cca 0x170c02d87e30672)) (q (w 0x60a002c5c30ece 0x16e05288c501ba 0x3ee22283ab1425 0x2940848c33183d) (w 0xef424688928587 0x2402a42d58b9a 0x29409e82d480ab 0xc3c61a8009125a)))) (q (q (q (w 0xd405a89d485ab 0xc1e62e85c4816b 0xe760168273054a 0x146a1d5c4a10779) (w 0xbf417c8aa303f2 0x2f642d0894687ab 0x30440fc82e91b22 0x119e18782fd05f2)) (q (w 0x1c40be81770eb5 0x3cc15f82f504ee 0x1764636875a82ef 0x1bb43fd86310212) (w 0x2cb42d585eb0b86 0x175c2fe81771792 0x61c4028331049e 0xdf46aa880d0e7e))) (q (q (w 0xa645ec8daf0706 0x119c079830f03ce 0x16d422341778f7e 0x7e459688050efa) (w 0x1732235c177061e 0x2d7424dc2e9141e 0x37c187892d053e 0x17643fe44bd9792)) (q (w 0x1d6c3ff8b7519ee 0xdac0de81b30382 0x173c0c387bf101a 0xe0c1be8c2b1b0a) (w 0xc3c0bb846b097a 0xb5a0bbc46701e6 0x1d7216bcb6503f2 0x2cec40c446b95ee))))) (q (q (q (q (w 0x1b940e384bd903e 0xc3c2358c6d0c52 0x71e17a818701e6 0x170c6b7800510b1) (w 0x61c0e384950a7f 0x218c26983c0838f 0x1dac4158d2b0e96 0x40c3e043c18bb2)) (q (w 0x71c3e587750b86 0x27459685ab0782 0x1b3c13c88f300e2 0x179c16b8daf049e) (w 0x175c2e785d90a1e 0xe0c0c38b97125a 0x71e187837d0662 0x2cb42f882ef1aa9))) (q (q (w 0xc3c1be81c71b0a 0xb5608482d4838f 0xc3c49683bd1125 0x16bc63183068b5f) (w 0xbbc2dd8ab705aa 0xbd459682731aaa 0xb56152830f005a 0x2f245ee82e90921)) (q (w 0x2f7216ac30f05aa 0x30ba183c30f1556 0xc1c59682730b72 0xa7c187892d05aa) (w 0x9cc2da8c2e85ab 0xb5444b8bc9165a 0x5dc0e3829f0532 0x5de187892d08ce)))) (q (q (q (w 0x71e21183f50841 0x92a16ac30f0405 0x35dc0e1836b1b4a 0x2d52183c38303c2) (w 0x136c3b083f58212 0x3cc32888351072 0xdac6d2861e88cf 0xc1c23381c10956)) (q (w 0x278c501838303c2 0x29c18781ff1b52 0xbd401681ef0ca2 0x219c45f876083ff) (w 0x225c6c243079072 0x6dc15882ab156e 0x3065e4830f0182 0xe0c6c28255112d))) (q (q (w 0x2f241878c31156e 0x36146758b0e88cf 0x92a26dc7c50662 0xac415585af912e) (w 0x18a446f84db14f6 0x305c3e28745139a 0x119c0c381c3037a 0x29c18780ad0182)) (q (w 0xac65e482bf01e6 0x1b5437686cd1569 0x20f4067833f131a 0x5b43b081b30e8a) (w 0x1c1441c8837044e 0x61c053830f0f8a 0x27322ddca7b0502 0xbc44944438886)))))) (q (q (q (q (q (w 0x171662d84af1806 0x175c2e785bb0376 0x24b453d82bb17ba 0x2f2406f80f3061e) (w 0xaee32881ff0562 0x37c187892d0b89 0x32722e2c1bb0b77 0x89c0b687610212)) (q (w 0x1c1441c8867106e 0x36142eb85c50f8a 0x29c18781870576 0x7fc1588bc901e6) (w 0x33c36f416d8ca2 0xafc05384db107a 0x36142eb83311792 0x131459b42bb861e))) (q (q (w 0x109468444db8bda 0x24cc5a88c2712e2 0x360425584db0dd2 0x16ac1b582bb0956) (w 0x85c2eb85cd0be6 0x361461582550502 0x2adc1c18a510662 0x24b40ff82b102da)) (q (w 0x99a0b6c651061e 0xc74331864b1b5a 0x7fe62587d310c6 0x24e426985d90e05) (w 0x1dc387870d0de6 0xc74331864b04da 0x318458f8cbb169a 0x99c64f83b68563)))) (q (q (q (w 0xc7c4fd87688577 0xaec32388df19d6 0x22fc2558c92876f 0xedc37d875700ee) (w 0x70c0e081bb0562 0x9546c842b1830e 0xac41c1820b09b7 0xafc0f7833103fe)) (q (w 0x1d5c64984d683ff 0x35c43a042b18df6 0x135e39a86f30e2a 0x1ccc3b78bb1103d) (w 0x182c26b83b7067e 0x6ec15882bb0c9a 0xa040c381c30382 0x251a15dca7b156e))) (q (q (w 0x194415d82e503fe 0xbe415f82fd03de 0x7fe0b684ab061e 0x206c380828f076d) (w 0x182c6b9826c8577 0xc6c33186650c96 0xedc6308cbb169a 0x2ada124c2490576)) (q (w 0x2ff215dc1c106be 0x29ec105831b8b9e 0x19441ac82490662 0x12ac17c82bf03de) (w 0xaec187816d05fa 0x30dc6c8424983fe 0xaee0e18c310c7e 0xd661c1820b14a1))))) (q (q (q (q (w 0x6ec1248b1f0561 0x7fc15d8359030e 0xbf40f782f90ca2 0x7fe0b684ab061e) (w 0x7fc2e885d7128d 0xc3c0b682f905fa 0xc7419f883c83ff 0x191c22388df1b4a)) (q (w 0x20d40f7822704ce 0x17442eb8d548493 0x2cb41748249106e 0xd6443381b30e8a) (w 0x5b417c82bf05fa 0x7fc41c87c5061e 0x291a124c651014e 0x9260b68249036e))) (q (q (w 0xe0c61882e509b5 0x3642158c30f156e 0x36c2155c20b0556 0x36441ae8bfd0bae) (w 0x111a15dc2f90ca2 0x8441b588350be6 0xaac1be82bb03c2 0xac40de824905fa)) (q (w 0x7fc187816d05f2 0xbf436d8651014e 0xaae187816d05f2 0x32dc41085d90495) (w 0x1dc135864d0c16 0xd643828867030e 0x20e412487610556 0xbf40f781ff0f8a)))) (q (q (q (w 0x1944053830f02da 0x7fe25582de82db 0x1944053816d0ffe 0x6ec62d416d82ee) (w 0x2f241e488aa82ef 0x1082124c2c90626 0xaae134817d0c26 0xac61848c2b06fd)) (q (w 0xac41c182ad1b21 0x20d41fa8bbe8577 0x29ec401825d06b6 0x364416882ad0b4a) (w 0x37c486830f014e 0xaac2dd824a85bf 0x30ac1648a7b0b0a 0x173429c82bb05be))) (q (q (w 0x2f2417e80df121a 0xaae0b680a7061e 0xb2451d858513a5 0xc3c10182f5058e) (w 0xaec6ba8a7a8577 0x110412f42bb861e 0x162c60185d70bb2 0x351c12e87711296)) (q (w 0xc3c53d8a031b22 0x97c1568c4684bf 0x97e15d830f125a 0xaaa15dcd4b09ad) (w 0x97e0b6865104be 0xaae4918bab1419 0x12ec209833f105d 0x18a446f8909063e))))))) (q (q (q (q (q (q (w 0x324a16fcc7f1902 0x2d2a15dc1750576 0x97c1598b170bae 0x46c6da425f82da) (w 0x5b4290825e8613 0xc4e290816c84bf 0xe0c40982ad0ef9 0xd6618788d1156e)) (q (w 0x237c6f182bf1405 0x1d6c5a18d4b0c52 0x7040dd873f12b2 0xc3c1ac81870386) (w 0x19440b68313101a 0x97c1c0825f0f7e 0x1664683425f8ca2 0x1b9418f83139a82))) (q (q (w 0x4ac31488df1212 0xbe21adc4cb114a 0x87c15f827b02fa 0x34cc3d98321063e) (w 0xd760c381b30e7e 0x109417c80f314d9 0x9ec08c8ae505c6 0x1d6c095835b00e2)) (q (w 0x202c3fe84cb06ba 0x1ffc5ff85d70bba 0x61c290880d061e 0xa9c53d833106b2) (w 0x1c4212818e86b3 0x974367873f0b16 0x178c2f38b651b5e 0x14843ff8bff0ffa)))) (q (q (q (w 0x1efc1ac850f14f6 0x5b412f82a7061e 0x63c2ec8d62831f 0x30741278016831f) (w 0x17642f38a3916ca 0x143c0c7875b1ac6 0x29ec3df8bff06b2 0x5b412f82a7061e)) (q (w 0x78429d84ea831f 0xa9c1878521031e 0x63e0ff816d04be 0x10820ffcbd917e1) (w 0x184c5da81c5012e 0x7f417c8539027a 0x30ac17182eb06ae 0xa9c18783831202))) (q (q (w 0x9744798bbe827b 0x4f45b28daf049e 0xc3c1c1890117fe 0x175c58b413d854e) (w 0x4f40f181e105ae 0xb5a09ec2a717fe 0x2ffc0f189590ac6 0x15944c24359854e)) (q (w 0xd76225858b17fe 0x143c39c85fb0bc5 0x7fc5b282e306ba 0x7042c5825d06b2) (w 0xe0c09e844b1a1e 0x2ffc0c7830f1202 0x4f60b6825f054e 0x2a94308416d8baa))))) (q (q (q (q (w 0x63e1878a7b1b52 0x322c17b821117ad 0xc3c1a583270692 0x1944053818f0bb6) (w 0x84609e816d03ff 0xcbc0bc839d1ac5 0x2fd4124826f18be 0x7e40fe8c490692)) (q (w 0x2a8c1ea805f05ee 0xc3c49684390422 0x5da0b6c13d02da 0xd245fa826f18be) (w 0xbdc0fc81fd1892 0x10e455183d50032 0x4f4108c30f125a 0x2fb45cf425f82da))) (q (q (w 0x2cb421c81c3061e 0x5b412f85d5061e 0x6417e416d827a 0x9be1878bc904bf) (w 0x4f42ed813d02da 0xd2e2ed813c82db 0xd245fa89010405 0x315c1a58b171892)) (q (w 0x14841378c4100be 0x5b409e830f125a 0x6ac6358960827b 0x61c00486fd0716) (w 0x6ae497839882db 0xbda1a5c3d90839 0x14ec2c6425f84be 0xd7628f8ba086b3)))) (q (q (q (w 0xaaa1afc28d1aa1 0x62c37e437f83f6 0x68e0d1873d0eb2 0x32d21c0c00b1995) (w 0x36ec635439d826a 0xf260058b06876f 0x86a00bc22d002d 0x78402e421b89a6)) (q (w 0xf56467846a80bb 0x27f21fac43908cd 0x8641e544139222 0x119e0b789aa8433) (w 0xfa2235c00b1321 0x6640b043e981c2 0x12ee05288ea82c3 0x17ea26bc2c90a0d))) (q (q (w 0x14646de44db8b96 0x141e58b894a89d7 0x60c017c02f0755 0x113404a841d0372) (w 0x2b740288b9a8757 0x3222028c22f0ace 0x40c00e40fd81fa 0x10762da84d6803b)) (q (w 0x141a14fc29f0629 0x21cc0b94315861e 0xfaa26bc0770516 0x112457e450787f2) (w 0x10446bf880e8ac7 0x3cc0ba42e185c2 0xa3c43888168823 0x1c0440d87c1061a)))))) (q (q (q (q (q (w 0xc3c1924585901e 0x173c5ee432583c6 0x16965f78599861e 0x2f6416685cf03a1) (w 0x9bc2cc45b5861e 0xb3420782b08b33 0x2adc187838304aa 0xc3c50f8286881f)) (q (w 0x1d9c0c880048b77 0x214c2ee88270b76 0x1c2c3958de715a2 0xc3c49685c310b2) (w 0x1d72002c13d0962 0x20642dd85dd0b0a 0x207c3808de715a2 0x239c618892d000a))) (q (q (w 0x3c42588bcd0ca2 0x2d4425781e301be 0x82c17e8d791792 0x103c255830f0706) (w 0x12ac5ce813d0872 0x110c3b340058872 0x1d72207c74710b2 0x170c3a0881f0886)) (q (w 0x175c25e4585881e 0x35a4314861f0dca 0x1c8c40f875d067e 0x130c41344bd8e82) (w 0x1d9c51b80e9079e 0x2164385892b0e56 0x16ac25e45bb8b86 0x29e406e85bb165a)))) (q (q (q (w 0xbdc016824d02ee 0xc3c2c282bf05f2 0x7040e181bb030e 0x1428484ab027a) (w 0xbf45c18946897b 0xc3c25e80f305f2 0x14261b58a7a897b 0x103e39580f9081d)) (q (w 0x261a2c2c5d9088d 0x12ac64987c1018a 0x1bec3e5875700f2 0x6ec0c3813d097a) (w 0x2d42002c0050386 0x1600280c58956 0xda453d83490599 0x14108818e86d3))) (q (q (w 0x8462ed8b9e831f 0x1412f818f0692 0x36945004005861e 0x14187834f0b4a) (w 0xb345ec8bfc831f 0xc3c4f683251556 0x140c785d5064b 0x19442548598800b)) (q (w 0x16d41878bef000a 0xc941878bef069e 0x128c5aa418f8baa 0x2eac2d182f5064b) (w 0x79c0f08b9f1406 0x63c32880a7106a 0xd261878b2d000a 0xc3c5018897128d))))) (q (q (q (q (w 0x12241b5434f831e 0x1d842ed81870f8a 0x29ec1c187891472 0x78c10581fb173e) (w 0xc3c09e8349069e 0x194405388351072 0x2e7a0fdc005031e 0xc3c0c781e30bb2)) (q (w 0x15745e883248693 0xd245018bab05ea 0xc3c59681fb1042 0x63c32880a7106a) (w 0x32b458141fb800a 0x20d40fd8bc905fa 0x1432880a7061e 0x175c486849083f7))) (q (q (w 0xbf406f826f031e 0x126a192c30f1792 0x63c1878d5503a2 0x7461378bc903f6) (w 0xc945ad8b5f14f5 0x9bc187892d1806 0x1e940fd81d10492 0xc3c5e482fd01be)) (q (w 0x1aa448182e081bf 0x20820e8cba5085a 0x1f14393881101d2 0xd3408181d1107a) (w 0xbe40be87a50782 0x36bc2d085d9126a 0xbbc0c382d7173e 0x9cc53d838306d2)))) (q (q (q (w 0x102c0c7892d00e2 0x2cb40fe81f9027a 0x7ec002830f01be 0xa643678a7a81d3) (w 0x37c0fc8249059a 0x187a074c0e903f6 0x251c0e981d198c6 0x7f4187818f01d2)) (q (w 0x742074c1fb01be 0x3a42eb818f128e 0x7f463a830f01be 0x7ec06f80e90bae) (w 0xbf46cf896c81bf 0x102c08480e985f2 0x37c004830f027a 0x18ec658865083f7))) (q (q (w 0x37c00281b3026e 0x14146c0424983f6 0x2d4445885d7184e 0x63c5ba8b9d0c3e) (w 0x32740fd813d0816 0x7ee12481fb000a 0x208445e812b1461 0x20dc2ec82998816)) (q (w 0x308c3b084470bae 0x20e438287c5106a 0x7ec09e840b000a 0xdf41408a10864b) (w 0x14142ac874706ae 0x17646aa844710b2 0xc942058b75061e 0x214a1a4c13d031e)))))))) (q (q (q (q (q (w 0xd262ee83490b0a 0x216441380f319ed 0x4f420584471b92 0x37c0078009031e) (w 0x102c1928b750c3e 0x22946b7434d827a 0xb8617086930c62 0x240c1a7c6a9072d)) (q (w 0x102c074437d827a 0x37c004830f027a 0x5d4313834e81d3 0x175c17080e901e6) (w 0x102c5ba8349069a 0xb8609e8079064a 0x20ac20a85d707dd 0x4f4192840b069a))) (q (q (w 0xb8442a858505c2 0xd262c2870a85c3 0x34b407980e90e01 0xd243818d2919ee) (w 0x102c5ba82e10e26 0x3a60c78325027a 0x15ec3b485250819 0x111c48189330bae)) (q (w 0x1d7c28086a90d5a 0x63c09e840b1782 0xd262c2876685c3 0x7ec074876705c2) (w 0x4f4205832516ea 0x1f341e887c281d3 0xdf42eb85d916a6 0x1f2c3e78325088e)))) (q (q (q (w 0x1d5c09e86fb00f2 0x223a074c1fb01d2 0x2d0c5cf830701e6 0x102c3288bed014e) (w 0x240c78005027a 0x97c59681ef01be 0x7120fdc30f01d2 0x2a8c0fc82cd18a2)) (q (w 0x10e406f81fb0466 0xc3c074825f000a 0xcbc1bd836883f7 0x23f4119854303f2) (w 0x10e4187825f031e 0x842170c0df0292 0x2cb40fd82e117da 0x63c18780e904be))) (q (q (w 0x140c781fe81d3 0x7e4152836883f7 0x3a4187825f03f6 0x7fe17788ee83f7) (w 0x2244968b2d03f2 0xc3c1528a7b01be 0x8b41b5421181d2 0x6f41088c2b04ee)) (q (w 0xa940448a7b0706 0x3a406f818f061e 0x110c3a2421183f6 0xafc07981bd182e) (w 0x2f2417e83f50182 0x3063e280ad061e 0x78c0f08d770a11 0x20f4060892313c6))))) (q (w 0x7ec1088651014e 0x240c7800501d2 0x82c0ff40e981be 0x24b459689e304e6) (w 0x1bd8012 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2312459644815663563120083462258719),(1,3874275668825586860071),(2,16107970753),(3,1982578),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(11,1085463729074856075),(12,12550824087),(13,237501021814816),(14,118211325837459),(16,117660630597718),(17,50180425894265383641185104880162127906),(23,1630359),(26,96768768565387),(28,532374065546827429634485895303),(30,20771479611373918284407259527203119136),(31,4169401053257620783118),(32,130871754289266088239955982),(33,8377647825138995449960361045000223),(40,1085496714558021771),(42,117661636976779),(45,932341340871843987),(46,6494033124651959435403),(47,1135032462973755564),(51,71946493676246668789299004826024402958),(57,1094496220117393614),(58,132503030833198),(71,599233709439694725470430552078),(83,12952805423),(85,510083890325488161882828259462),(87,119860794843279),(90,7637740264971633303691),(95,12765709902292852555850),(96,554655475133583241693566337056),(97,97868213043343),(98,16107970672),(103,9298240005718076661856),(104,5111746643766496111482519551737903),(107,66498742345067554189582476),(109,116562393989269),(111,16107708554),(115,1089973376284745897),(116,16107708448),(117,8634058125027579117706),(118,6899870504772298784910),(119,73751411801025943633633427),(125,581900735537845483117227393159),(126,7932942225991166812295),(135,309519165923820841466545692704),(136,599233709439694751858844467214),(137,106692315775975040398090319),(139,8412526041763293757582),(140,72846451628415734097707150),(143,132506990543049),(150,309517351501898090115840081937),(151,37782879876059936313434141),(152,29319845682389375690997777),(153,38884462527692584542482336373040078880),(158,1581134),(160,264946674421302465400494309390),(170,1558330689396105298),(173,123154966519841),(174,41875428490876226608705872226968625199),(175,62871116281940435107168392),(176,3579082724898160984081),(177,72846451628434428278726861),(182,554659706595213737088952827937),(187,8301904116418201403526),(196,105563720744993),(198,41875103893079899000691297442077204512),(199,16980508865),(202,8080610766818475344011),(205,132506990354608),(209,864778000343892001),(213,1085492868750606512),(222,72542670471371698891710603),(223,132505983885488),(227,113813212414094),(232,133053256450195),(233,91819019944070),(234,7932901688647523549322),(235,98416089710726),(236,648554082684100624),(237,155186539809360769894013406616960666820642),(238,14905419600110310195234),(239,99515601338502),(246,26296350451642499535708185),(250,1324083581899038726),(251,1324114368224616454),(257,101167016583342),(258,1414190210337841178),(262,8929061896873693036678),(263,11678310537),(268,12416262278),(269,37782879876059936313393181),(270,15637487750),(272,8412728728488221335697),(274,86441406191734919298015257),(282,9335137978770003304593),(283,27506087995559712257204238),(284,1053944579064430763),(285,1053937981860438154),(286,1053944578930204810),(289,98967590600819),(291,986402681496264843),(292,1080970025924550813),(293,16242180192),(294,117658348609675),(296,86446239720617418101612566),(299,1008911880117420065),(303,12550865062),(304,584376614251204040031361687691),(306,94902890714776554564698127),(308,1089973375546417287),(311,12953542822),(312,71335294263840300300902575),(323,8965946370125880074378),(331,2271877479334687806636249575604240),(332,37222805712219426084036016719066816529),(335,62266800941588708511056006),(341,936862533624856743),(344,106115020144800),(346,8892168412026620747834),(347,309519165923766794971609792538),(349,47524241745527376853850762416065077262),(353,1058459723630895255),(354,37782879903088132489469969),(358,106114953085096),(360,1089973376486105234),(361,1058442131310518414),(362,106114818908334),(363,70730573000521916825854124),(365,1715904447336759322),(366,13825138766),(367,2810190652146569483155411855225516885367054350),(369,1085473625216540847),(373,15570804917),(376,7018308004812538888719964559761467),(388,146091433479693359695507202065),(390,14362001441),(393,517286689366230118061172669833153459150879),(394,1090003613928366254),(396,1085497266461343889),(397,9334890271994874806440),(406,458071970269077539887304269856),(411,27808651491859996669722653),(419,38884462676264130927638662805811617806),(420,14698135582),(421,8080610766820489085070),(423,1855545175393820704),(424,68915745429563624255717533),(428,132505111232681),(429,2535585955985303143781221217329166),(430,130304208887976),(431,72544183090809514660061227),(435,1135012671898730652),(436,106115422879912),(439,7362824205291480153206371719323709),(444,41875550224951558102990071812973871160),(447,936862533624848519),(448,118210050769043),(450,12765583798203610259485),(453,1008911880251637793),(455,1008923428546789520),(456,15369765078),(459,1585329197751590944),(462,87421711704209),(464,240188176272882659873069162527),(467,9334975834338937225364),(469,1013423729169129617),(471,111225787599529899735916561),(475,716157563036729368),(477,963884133267914886),(478,14362927238),(479,70427825131357038657519750),(482,1080987069898653840),(483,37222805977165798200087597716752187424),(484,120410953334931),(485,11275411590),(486,133606837706953),(489,37782510941167466200686609),(490,6567829103197779836958),(491,12175328519691929477130),(496,1058466322915647630),(498,9298240006266692165771),(500,70730278001249820706267283),(506,106114013462673),(507,70730314890238766813405384),(510,118209446469678),(513,117570471193471488694116358),(514,968361891486474385),(515,16107659376),(519,5111558456324505619608756539359263),(520,1288112508703596558),(521,963884683359748235),(522,8855419042361449373723),(523,106693237896980102620905498),(524,544759813907237043329574289551),(526,133605830885557),(538,11142342363015744405542),(540,12953542816),(543,73450656270314461604733078),(546,1026944424327389391),(547,1982567),(548,1026937277300465809),(553,16108036277),(555,8892357587952934846621),(556,1026944424327389329),(563,708167596529302768272017711126),(565,95668250337427),(566,12470512451469814947858),(574,119861130453138),(577,1089973376754507945),(578,8855419053355559501905),(585,56826155070416369027793036),(587,8117553796212875042955),(588,1013430875927601309),(605,579421832738865770831304278150),(619,19647258389713345988214801),(621,1094502817724055730),(624,1026944424931451080),(625,67708000345700844627566736),(627,1026942225773822109),(628,932333094467510411),(629,57491484122092335728539755907505143818),(630,125359426871453),(631,1139536064882999453),(632,109412398870107956041179215),(634,5801323809674264364125649811922976),(635,38884462597017226742409589121752621094),(636,9298172442926029996188),(637,29319845736432572427624479),(638,123158188507169),(642,309519165923789306921090285597),(643,1067481769178652810),(647,1917155),(648,1982691),(649,4908897779256200520052799907709071),(650,29319845686888028321480733),(651,309519165923766780676683456544),(653,1026923531391565992),(656,16980517057),(667,197919140020263),(670,9298167939323516395550),(671,76170370379994962885828640),(676,7383693401798483610300883088785451),(679,13355924648408021327914),(681,130305752514731),(687,7707909931336695836263705259753531),(688,123158188392481),(689,8412683688093565460615),(695,132503701971095),(696,1135039063399415980),(697,1080994218401956011),(698,34458075464564892649193495),(699,528181378281776867204016186337521666637856),(705,97318390079534),(706,1794151),(727,8264970105771150082144),(731,12322933991431280402446),(734,23879015370789649801011222),(755,133605831164085),(761,139104530268344),(763,14351864145614343323654),(764,37222278570141407825091914340938940556),(766,8855491110951476633678),(767,309520072249192106574746091552),(768,14942159955973048975366),(769,15089733908562725388294),(770,15089887040847405711394),(771,133055269986450),(772,1661864000654606384),(773,3514655),(774,3547451),(775,936862532081139847),(778,8412634118807092347014),(779,1013416031379906705),(780,93469629595694),(781,1080987069696835665),(783,1982678),(786,3547421),(787,3383583),(791,7637875395503328444557),(792,3547423),(795,3186983),(797,788217906391629963),(798,14647165200672710262850),(801,3350823),(802,19647258394225192691089440),(805,3481903),(807,3547439),(808,1425454),(809,34458075442046894512341010),(812,118210050850963),(815,3383611),(816,13023883234188380749871),(821,80273610948675),(827,3547457),(828,80273610948709),(829,1080959577744744497),(830,711649014735487006),(831,80273610948710),(833,15052993570294320398402),(837,34156139369251542462447686),(838,264946977058590268120166260767),(839,3481935),(840,5866771760855215292440),(843,827016490425324027076103684110),(846,2842945),(847,27808651527885493341773846),(849,3514715),(851,1080944184179867760),(855,3023201),(856,10551893412126692425745),(858,3383655),(859,14631461015),(860,111611974123661),(862,3416427),(863,3481963),(868,702641815480746012),(871,103915594293390),(872,96218677321870),(876,1053922586415644778),(878,11585118278274758623261),(879,1418702609883955260),(880,9298212975316300472413),(882,3416445),(885,842269349062525062),(887,3383659),(892,1058460275534569670),(900,810742502202146832),(908,34155954789203220348674062),(909,1085492868750647503),(912,34155954870285605894676512),(919,8634058098081557733406),(924,132506252435663),(932,132506990543017),(938,76171219020332837369405644),(952,1085495614979235974),(954,837749804301860922),(956,864771402066083904),(958,927840490828922958),(962,981864992377716826),(964,1008886590141939808),(965,34156139261156903793066016),(966,596757829398017483857800528048),(970,986405980098650317),(972,24181431311140196295327758),(974,23879015370781403396653070),(976,1135006073687965820),(977,1085485721589465289),(978,101164868780166),(981,9298244509318241714379),(982,133055538421906),(983,932341339932188702),(984,1026942225236975816),(986,15975290227836303171606),(988,792726998207307791),(990,8892344057359823642785),(1033,1085473625753428145),(1076,1080969473349263407),(1077,15302631633),(1078,113813011112078),(1079,2629919),(1082,10551947470165694996502),(1083,1058459725644046478),(1084,932357836364963985),(1085,1589867979603378208),(1086,1292568830941724704),(1087,8264979067335235330075),(1088,3383599),(1089,1585320400517603359),(1090,981886980193509403),(1091,2535581004225145997741678519263246),(1092,264943046905883796468719206431),(1093,1080943082252017745),(1094,8855148803293056737310),(1096,129360597014754399646646298),(1099,1094475876534681768),(1100,11806425149669892284448),(1101,87971601719431),(1103,455589439917763151975300726815),(1104,12482961466),(1106,10551947470165694996494),(1108,11142315338119512449038),(1109,131957033336999),(1110,1013406134097330321),(1111,118208171557006),(1112,14362574876),(1113,132506722082992),(1114,13423141001),(1115,27808651491857247890653213),(1116,2170378777931900061016850704842769),(1117,19647258394225192422604814),(1118,8265123242997524987979),(1119,14508844000472858901004302),(1121,3121505),(1122,932341340871843994),(1123,963850593868234838),(1124,3514721),(1126,1445708812874547232),(1127,87421308977238),(1128,132504104542368),(1129,31738103154494604124217358),(1130,1292586425543950368),(1132,3383643),(1133,132502896582795),(1134,2842939),(1135,3416379),(1138,1134987379708313724),(1140,3579082717203525926944),(1144,932347937941610635),(1146,14315123807345938333762),(1147,7084265876919165763648),(1148,82473171107974),(1149,788217356300238987),(1151,932341340804694166),(1152,1085473625686343855),(1153,3383631),(1156,3416411),(1159,87421308977267),(1161,1134992872366907451),(1162,837755299443515453),(1166,842269899086766219),(1167,932347939015483531),(1168,2170465435547780508135207559380998),(1169,95668787273862),(1170,8633913992245169733770),(1171,106114617516174),(1173,837756402579324955),(1174,1876152),(1176,8855446075509857976462),(1177,3481969),(1178,1135030266030686301),(1179,1080987070167130256),(1183,34156139382775536758947882),(1184,2974017),(1185,125359426347153),(1186,1135037413930401964),(1188,2089335797133173826439968242941962),(1191,11142315338119445266446),(1192,19647258394225192691040270),(1193,56220880485825171643924522),(1195,1753275),(1197,76171218835662161023672476),(1198,87971601793171),(1199,7933036814230610911367),(1201,1058466322848465038),(1202,86868264230945),(1203,14020088508102268911676),(1204,72845455256518530608226440),(1205,968389382431228047),(1206,968389382431228038),(1207,8412728725739107090582),(1208,13577366650333239574576),(1209,7084252354570109820987),(1210,118211594215559),(1214,8855301946026721869968),(1215,125359426822348),(1216,968389382498336903),(1218,15302664396),(1219,10551893412126692392977),(1221,7084387452663326171179),(1223,97868213043334),(1225,104879849167558158858846234),(1227,720663361889640587),(1228,125359426773199),(1230,123709823721632),(1231,968361891486384273),(1233,13577312604388663763017),(1234,118211594494102),(1236,157786428899360),(1241,18136064199188913963876366),(1242,1292566082363932698),(1245,111527207249060129654824974),(1248,12322861933837510909966),(1252,3579028655864109285390),(1253,9298244509316563935374),(1255,133605092688019),(1256,12765709902292852490266),(1258,114363102093451),(1259,309512515282083774287235506190),(1260,3579082731498653351962),(1261,94904624852840169098043423),(1262,3579028681705518579744),(1265,97318457368710),(1267,932332544376094859),(1268,309517654212968340240143351840),(1269,6368958896100940945220405467365416),(1271,1135040162575089844),(1272,106690913674791253176475662),(1274,114363102478471),(1275,1292583126337929242),(1276,8892393620597372199057),(1278,963884683359764680),(1279,13356171399),(1280,1982689),(1281,101167016558760),(1282,1562802403186180128),(1283,97318121816214),(1284,87421711687819),(1285,14161477779),(1287,16108036264),(1289,71032804631084653700833480),(1290,932325396946477086),(1293,123617277192009961460531234),(1294,4612172457219889520669),(1297,118209849499795),(1299,66498742218955219549765772),(1300,123708816728209),(1301,282280554205720108030715330578),(1304,24181431311140196295327761),(1305,981886983818403975),(1308,133603012108435),(1309,15570739350),(1310,1058442681200550027),(1311,12322785372643577421855),(1312,40047537110673792343730278093211050142),(1313,13023964301730452537376),(1314,4169432588351288246304),(1315,932333094467453073),(1316,1012672734756945604285812719641),(1317,19647258430245742634549270),(1319,968361891486376071),(1321,1445724207648178236),(1322,14020088509201847386163),(1325,118211594018951),(1327,1558361475721682970),(1328,132506990485680),(1329,1085473625417711761),(1330,1085473625417687185),(1331,209463475404832),(1332,118209446797447),(1335,101165741334675),(1336,1085492869623152800),(1339,12765583798204147130397),(1341,12953551024),(1342,37782916796570231252451357),(1343,1089973375546343570),(1344,1085484072388919469),(1345,15302582476),(1346,11806479192865622130720),(1347,11806479192865622065184),(1348,16980443317),(1349,102815478497427),(1350,7084346957107501006992),(1352,37782510941170765541015584),(1356,37782510941170765608124448),(1358,1585320400517603353),(1359,235851754373152),(1360,544757697290793402271590924428),(1363,932332544577454225),(1365,139104328523944),(1367,114363102224523),(1368,123616834470152191827386402),(1369,34458075464564892649193490),(1371,12953551008),(1372,309514329630138468605683433504),(1373,14020088505352482938909),(1374,96768164479022),(1375,130872714015405558066536474),(1376,8412683685340961161351),(1378,123615100291544634567647238),(1379,11806479192865420779552),(1380,114859759342597481028821024),(1381,117269494144196338226946082),(1382,37781330205425513064038426),(1383,122407096840658888262115334),(1384,1026944424931295389),(1386,122105197422654854925770786),(1387,3579078222949680152605),(1388,1085463728873414798),(1389,309514329630138468605683425297),(1390,1085463729074946190),(1391,932356186829086859),(1392,34458075581661781965504552),(1393,1085463728604979342),(1394,1085496716772638891),(1396,1504313881274138638),(1397,3579082731498653696032),(1398,3579028681705518268430),(1399,1013430876330262673),(1402,544755278406032920444406988938),(1403,7932901688646181142558),(1404,94905289007702009469853725),(1406,968388282986668167),(1407,8265082710607321956496),(1408,19647258443765338347929626),(1410,8633913992245169840270),(1413,309519165923712737481087778833),(1414,788210208669253766),(1416,8634008573885262413959),(1417,968391031765778567),(1418,968376734960574611),(1419,133057081778345),(1420,968382784086392978),(1421,309519165923789295375412863002),(1422,127555698335923),(1424,72543814313632103021019278),(1425,936862535705018507),(1427,8929061896873693036687),(1428,96718677547955175890878481),(1429,716157012677836886),(1431,101166211129482),(1433,2398328957001978265617),(1434,8412728721890547925152),(1438,720663362090942603),(1439,12885614656),(1440,14362869824),(1441,927828394320977935),(1443,13577312602188029493265),(1445,1135039612953428137),(1447,1585335794820972573),(1448,16107880560),(1449,12322934001327489499150),(1450,123159664451680),(1457,788217906391597191),(1458,8412526042313250930856),(1460,864790096045736000),(1461,7084337941660231131200),(1462,9298244509318241452204),(1464,747684959385444494),(1465,6862977020473640075402),(1466,1080977169931051089),(1468,623994928445985477490598428826),(1471,968361891486474387),(1472,8966086007002491936902),(1475,968370137823658119),(1476,968361340858089606),(1477,8929061897423448850567),(1479,968361340858146959),(1481,1625855543258439686),(1482,711604477467279377),(1484,8892141388779454971934),(1485,129758144315562),(1486,14362820666),(1487,9298249016213182513319),(1489,752189109372567687),(1490,12987016787981905813536),(1492,10604142622),(1494,86867928686625),(1495,16241639454),(1497,117658348216350),(1500,12765628834750780792858),(1501,1085492868750647441),(1504,9298140884736309698590),(1505,8043618171433854951451),(1506,8043694749126906568850),(1507,1013423729169260689),(1508,12953469094),(1509,132505379643537),(1513,1080981022584717456),(1514,9298212923638247186507),(1517,96768768655499),(1522,8634058125027780444298),(1523,235851754471456),(1525,932341341542989959),(1529,9298086833846011830353),(1532,74055635513298408805941390),(1533,968387179649744979),(1534,8929061902373264670888),(1535,16175112368),(1536,132505983910064),(1537,12349202567),(1539,11843372707404541820988),(1540,309519165923789313519502458912),(1541,87971601817747),(1542,579421832738865784024302960774),(1545,7084252339176946802713),(1548,101165808476307),(1549,788217906391654539),(1550,828758549375107210),(1551,788217356098846858),(1554,1089990971020664967),(1555,15705227370),(1557,12685058214),(1562,932346289680801930),(1564,12765628834200420999194),(1565,9298023757610624966720),(1566,62871780364736984255660168),(1567,68915893012529460567990439),(1568,132504104689837),(1570,702630268192399451),(1571,1026919682631073959),(1573,9298212957725321977899),(1575,1012654900665982928595003260938),(1576,842272647530389643),(1579,8412557571908487667847),(1581,1013396787711590534),(1585,118209849475219),(1592,1026919682631098536),(1593,80273610948723),(1594,133050705985670),(1595,101167217819795),(1596,14630674522),(1597,15704416362),(1599,981870484633411611),(1600,86446239585456102966550542),(1601,12483190842),(1602,264946977058585753522872246294),(1603,1982551),(1604,118209849327775),(1605,1008905284121591904),(1607,711654509138894875),(1610,123155906691105),(1611,225322920576877649162462814222),(1612,15033172055),(1613,98967590600806),(1616,225322920576877649162462814225),(1618,12322780866295170981919),(1620,11806425149670160719904),(1623,23878056036510077672480790),(1630,1002758937318736161087940681743),(1632,123315045737123898500644930),(1633,837770697841623155),(1634,43221496398194944313212960),(1636,788217906391629969),(1638,106390084321065885076029457),(1639,932341891634380939),(1640,113811266068615),(1641,67705712670180088998838368),(1643,1085487920612253835),(1646,7896044218846057586715),(1647,1099001469213524152),(1649,132505044066449),(1652,96218677100593),(1653,11585037196439035723823),(1655,842269349196734606),(1658,113810192195719),(1659,309514329630138465305336471574),(1665,10551893420373096783894),(1666,9298140883638609731611),(1668,1026944424058552477),(1669,122406174417886809864421391),(1670,1085491220019667089),(1672,63145348290970494991996903881989120026),(1676,41875144472763757057525538908229812372),(1677,96218610016398),(1678,1445717610041507888),(1679,8892357563211104788625),(1680,1089987120783999126),(1681,86441553765684210439553055),(1682,23878683284360327426474001),(1683,7600923328665922953231),(1687,309514329630133965006056054801),(1691,1059696320886729280101571313679),(1693,981886983952621703),(1694,264946673867810079443064709137),(1695,37782510941182860168790047),(1696,12765561280206010277919),(1698,8043645193034236928064),(1700,1026919682966642856),(1701,10551803340134145040398),(1702,16107069552),(1704,8855491099955487432747),(1705,7600896314764337471503),(1711,981883686357368922),(1712,14362591262),(1713,16242032718),(1714,12885844032),(1715,16241918016),(1717,226505905635360),(1719,14631485530),(1728,16913186940),(1729,981870487519322139),(1732,264946977058585738679398121486),(1733,1794262),(1734,1794135),(1737,102816350814342),(1738,16912449651),(1739,1044951124510441651),(1740,9298140900131283918875),(1741,86446092146665936258908192),(1742,1585335794821455904),(1743,8855387517168890831015),(1744,1085481873164558512),(1745,16175112400),(1746,1139544312495145127),(1747,1139544312495145110),(1751,869295894897729693),(1755,67706930236360894685855894),(1756,986406526565703814),(1761,968370137823658123),(1763,1085463728873414795),(1764,73148055835488382084071558),(1765,4543804502870635771214118203326608),(1767,8929174493463057711238),(1768,8892357580805170086086),(1770,557138910998504083376164716682),(1771,11585361481450796834863),(1773,8929206034605582499975),(1774,7637740263871517638790),(1775,104876713198547078530416663),(1778,309519165923708233881460408337),(1780,85771571175457),(1782,1080943082922844193),(1786,932332544376094855),(1787,309512818472836928721450778650),(1788,8855301943827094438029),(1789,264946674421302480245042307086),(1792,5111761502069282085085689812615227),(1798,15237492540627860709402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2522541 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac41b582491929 0xe0c12a81bd07ea 0x3a40c38439156e 0x37c0c78005061e) (w 0xfd40c380c0800b 0x80c2c740c184de 0xc3c1c683c3128a 0x2db206fc0050a42)) (q (w 0x4243b08caf0502 0x173424680df0966 0x315c09e82630ee2 0x61c12f81ef0bbe) (w 0x17c17c80f30872 0x24b400285211882 0x30fc48040df861e 0x97c002892d054e))) (q (q (w 0x29c06f40e9861e 0xc5206fc0e90ca2 0x3a653d80050bae 0x142908b4b1405) (w 0x22243e2418f861e 0x13dc41b81b70ec2 0x98c09e818f057e 0x29ec198830f0706)) (q (w 0x3a406f81ef014e 0x16bc16a40e984c6 0xab41598263061e 0x3a605380e9000a) (w 0xc3c15682b3112d 0xe8c574418f800a 0x93c12d883500b2 0x4240be836b1022)))) (q (q (q (w 0x1d8459781b302f2 0x1994347860b1a06 0xcc40c38ceb0cc6 0xb240c78a7b0706) (w 0xbf40798bc9057e 0x1ec06f87c5061e 0x148441e80c10e0a 0x4f405380e9000a)) (q (w 0x20d2060c0a70496 0x175c12540e98b7e 0x29c060883702f3 0xf9c22a8afe814f) (w 0x8bc028858b0aaa 0x27bc16685390ace 0x1774290813d0816 0xa9c2eb8511162e))) (q (q (w 0xc3c0538651000a 0x20d420e844680a3 0x30618781790a1e 0x74c50582cf16f1) (w 0x5c0bd82f9037b 0x93c13c8c0302fa 0x298422f81bf15fe 0xe0c12e858b0162)) (q (w 0x2d2c06082cd0d9e 0xc3c480852102f2 0x1944153813d0816 0x71400280df014e) (w 0x1b3c12e858b0162 0x2d2c06082cd1b5e 0xe0c480852102f2 0x140538651054e))))) (q (q (q (q (w 0x290448040c1861e 0x29c32882a70706 0x1b220fdc005061e 0x1d020ffc8e5169e) (w 0x7fc631881f169e 0xf540ba86270d52 0xa9c1c181870a42 0x30400280a70ca2)) (q (w 0xbe40798c0300e2 0x175c64341ff861e 0x12542598393128a 0x224058858b03fe) (w 0xb8c1758539038a 0xe0c480852106d6 0x37c0538651054e 0x2c60fd8005061e))) (q (q (w 0x29941ab829f0599 0x4f42058c030162 0x1405386511202 0x2ea058c1fb061e) (w 0x9340248a8308aa 0x18c41288bae8093 0x177449a84ff0d66 0x714024823d0bae)) (q (w 0xd5c17c80f30796 0x249c0fe8c7105c6 0x7ec058827d04f6 0x61c4808521125a) (w 0x29c32882a70706 0x304187800501be 0x2b944a2858a8093 0x4242598393071e)))) (q (q (q (w 0xb8c17582f90a72 0x102c13d86cf18e2 0x6dc480892d027a 0xe0c02481b312b6) (w 0x37c0538651054e 0x2c6002830f0a42 0x2bfc22f81bf0379 0x14412e858b14c2)) (q (w 0xbe417e82e3059a 0x300c0be817b0132 0x6dc0d9895b0162 0xa9c48083830092) (w 0x102c06f80a70ca2 0x14290830f027a 0xb8c3de82cc8093 0xa9c1c189010092))) (q (q (w 0xbe2028c30f000a 0x2a4007805102ee 0x185c1c181bb053e 0x1409e840b054e) (w 0x1461878c030092 0xb32053c1c314c5 0x23441c182551026 0x2c6002830f156e)) (q (w 0x30600282a705a9 0x3040c78a010091 0x140288adc8183 0x37e0608a7b049e) (w 0x5de6cd82bb1765 0x5ee3e08cdd063d 0x5ec2e1840f0f95 0x5dc31488df1ac2)))))) (q (q (q (q (q (w 0x37c328840b1686 0x29c290813d06d6 0x6ec0e08187061e 0xcc400280490162) (w 0x30453d82e5057e 0x24b4620805e814f 0x17e0028521061e 0x12402f84ab014d)) (q (w 0x14285858c80bf 0x29e06080490162 0x142c0078ae50479 0xda4028827b18b6) (w 0x14053853b0ee2 0x30402480b10376 0x17c17c82f7005a 0x37c5014005861e))) (q (q (w 0xc3c02f800503c2 0x11440f48984800b 0xb612e82550b16 0x542024c04d00b9) (w 0x123c0b28049050e 0x96c12a839908be 0xc6422a81e910d6 0x2d02024c25d04aa)) (q (w 0x1241c5815b1912 0x3672028c005030e 0x1f743f287bb0cc2 0x1c1202ec7eb0fb6) (w 0x19b428183750516 0x17e332865f1192 0x1c3441b8adb1051 0x2a62053cceb10be)))) (q (q (q (w 0x1f4c37d87c30516 0x17e02f80a70f8a 0x84053c53f1141 0x2f2c02484a70362) (w 0x1764028805d00be 0x109415f83310bae 0xd9c12e82550b16 0x2ff432882cf005a)) (q (w 0x140f08a0303ce 0x78450183270a72 0x97412a8588805b 0xd5418d402d805a) (w 0xb60f081e7005a 0x20d440289f11105 0x142e18d610fc6 0x19fa024c0210716))) (q (q (w 0x1402440518b86 0x12422889848093 0x840288dc7002e 0x7f40f4800512da) (w 0x93c56e807104f2 0x97412a858b084a 0x12404e88f88093 0x136c17a82cf0b4e)) (q (w 0x16242eb85d90a1e 0x93c56e827903fa 0x176c12a825d005a 0x1760e887a48093) (w 0x17e2b7827903fa 0x178430f84ab0221 0x1c402f891f002e 0x7841a8824f15ba))))) (q (q (q (q (w 0xb42ef825503d2 0xc9c17c405f8092 0x1104054405f80be 0x7a430f8a8308aa) (w 0x7f412e858b15ba 0xb412a824f04f2 0x79c17c82d1001e 0x187a058c04900be)) (q (w 0x2b7405888ff12d6 0x38c505802d049e 0xbe402f81e705a2 0x72457a40b18092) (w 0x2e6c2ee80ae8183 0x3c40b2808e815f 0x21ac289838f1ac6 0x3c6e38035013a))) (q (q (w 0x7a40f3800500ba 0xbd403881fd04b6 0x162c05780b104f2 0x9740168add0092) (w 0x14202ec255049e 0x23e04c88cf01fe 0x2c40478a0100b9 0x95413c81fd0092)) (q (w 0x176016824f15ba 0x37406a84e70181 0x2742e98c7506ce 0x298422584410632) (w 0x181a060c0050b16 0xd40df84c3093e 0x2a422f8aff001e 0x31d427383e8806b)))) (q (q (q (w 0x7a401a808908aa 0x9542c580af14c2 0xd6127825d15ba 0x114427283e90c29) (w 0x7a42e98367006a 0x2b7412a858b015e 0x7a4060824f04ba 0x2c402f827903fa)) (q (w 0xb456e82550092 0x1402e824f04ba 0x2b740fe80b1011e 0x93c12a802d04f2) (w 0xd668c8166805b 0x1c0a024ccef0ca1 0x1bec37e87131572 0x1dbc55c875880bb))) (q (q (w 0x30e202fc75f0eae 0x2f0c0b9408f8256 0x82c50340a99902 0x217c1e88236815f) (w 0x20343b7882f0fa6 0x3065ea882e8163 0x153a06ac21f0f71 0x17206ec6290d7a)) (q (w 0x1b0a06fc70516ea 0xa5437a41118f6a 0x17e02f87590ed6 0x1f4a09ec4cb1019) (w 0x546489873b068a 0x1f6a09ec13d0ff9 0x6c444d41679876 0x5ee19c89e882ef))))))) (q (q (q (q (q (q (w 0x302c47b8b3d0ef1 0x2cd41d5417d8816 0x1de20c7c4f9089a 0x5f20d9c14b028e) (w 0x1cf41c5818702da 0x5b63ee86fd034a 0x1f5a010c0050041 0x1f3a0bec7e7085a)) (q (w 0xa8c1ac41a5885a 0x6ee2b28748836f 0x13fc28184291981 0x70616d85ee837b) (w 0x16a20e1ca2912fd 0x143c16789cf0b92 0x2e544a841c588f6 0x194437a82270516))) (q (q (w 0x54403887af142a 0x176c0e287590eae 0x1cea0e8c769000a 0x31fc3e1811d191e) (w 0x7ee2e0802083cf 0x19a0ffc5c30041 0x1fd4434870f032e 0x80e3f38797108e)) (q (w 0x28aa105c6090afd 0xdd412280c705b2 0x19dc0ac815706e6 0x2c5c040c78c4a) (w 0x31c0cf86f082af 0x17b42cb86fd0e0e 0x236430686e30dba 0x86c0908bb90d4a)))) (q (q (q (w 0x1437e834509a6 0x61c286838a818f 0x58e1c9816282b3 0x1c7a108c19709ad) (w 0x69e38a8727034e 0x279a0cfc19f0e89 0x176c6b3423793aa 0x9262ee8852848b)) (q (w 0x59e2ec85cf02cd 0x13f2125c0051681 0x93e002818719ea 0x1d64128c1051be9) (w 0x96e00281150256 0x976145807700cd 0x1d1a137c14d04a1 0xfaa143c859068a))) (q (q (w 0x244fa858b0ada 0x1e3c41f825c853f 0x1d9c152c70b0fe6 0x2dcc1c8800c854f) (w 0x28c0fe800912ae 0x54447483c6855b 0x170c4a942b1926a 0x1ba159c02102a2)) (q (w 0xacc24986b90c5e 0x7244b183651a76 0x346c60e89ff0be6 0xab410b821301ce) (w 0x2dcc005824b000a 0x87c0048957124a 0x28c0fe827d17d6 0xc2c58e82f680df))))) (q (q (q (q (w 0x372a10bc1fd00de 0x142298ae319be 0xbdc17382e91856 0x24944ff89631a76) (w 0xc2c60e80a303fa 0x255c004800b00de 0xa0412582170562 0x2c60e824f04fa)) (q (w 0x27fc4b182f7057e 0x255c492806f0616 0x1744051800903fa 0x7f44ab80a3124a) (w 0x4cc3e2406f8012 0x347c1c580a68267 0x216210bc0210b16 0x20fc41a87cb007a))) (q (q (w 0x309c2e182ad8fe6 0x14fa158c02116a2 0x17640b78c870b9e 0xace4ab8021190e) (w 0x8215dc187014d 0x2f941fb42cd814e 0xaec28642d18012 0x8407d85cf05a2)) (q (w 0x56405340fb888a 0x12c450985cf07ee 0x2442228021000a 0x21d2053c4af01f6) (w 0xc0407dca8510de 0x20943d0819301f2 0x1ca449687650b9e 0x7ac0f281e90f92)))) (q (q (q (w 0x29e010824b014e 0x187a07cc00b1715 0x375412840a7814e 0x2c00480a719ea) (w 0x363401040a78956 0x29e2558957014e 0x76a013c0270c1d 0x1fcc3c788590672)) (q (w 0xa042e18c270f96 0x173c2eb800d053e 0xc0418583110b22 0x108401889ff04d2) (w 0x841258da30142 0x29c037865112ae 0x141c10b400d9b16 0x29fc17f85cf0bae))) (q (q (w 0x1418583110556 0x255c004800b1b46 0x346c580a700de 0xbf2006c02713ea) (w 0x1bc013800d06fe 0xb7c0e8400d814e 0x59415f8935031a 0x172c69d80f105f6)) (q (w 0x161c2e785db0bce 0x93c32887ad0a1e 0xf6437c83f907f6 0x28c01481c9079e) (w 0x11943d880710142 0x2bf44fa8a83095a 0xeb44c08b131582 0x2c6d1800d0216)))))) (q (q (q (q (q (w 0x21ea006c0a7000a 0x2ffc12785030602 0x2a0c3f08833125a 0x110421280a7000a) (w 0x173c42c4027801a 0x321c2e1870b1652 0x140c35986771142 0x1bc328824f1932)) (q (w 0x9c4ab824b0042 0x29c0068425089e 0x36945fc85cc801b 0xc040508105165e) (w 0x19dc15283770ece 0x291428185310d66 0x2154131867b0012 0x2ca2013c00d1116))) (q (q (w 0x9c35988590cee 0x222c38587cb0a06 0xa9c3594027801a 0x176c240850304de) (w 0x255c08589811626 0x34005888b004e 0x80c390826a804f 0xa628186b30c9e)) (q (w 0xa403b8da700b9 0x17a014c447000a 0x22ac6cb405d8b9e 0x174597815985f2) (w 0x19dc1bb83010052 0x1400485030d66 0x12b4131800d0cf6 0x84085898108ee)))) (q (q (q (w 0x9c22385c30bb6 0x29c05089308053 0xd202ec3ad001a 0xe403880a90b9e) (w 0x232427f84c50556 0x3c433686750c4e 0xc04185831106ee 0xeb4006867b0016)) (q (w 0x29c00281c91626 0x260423b805d1a76 0xbf201cc5db0216 0x174446803902b2) (w 0x26042568029084a 0x111c2ed80210216 0x9c131800d0b86 0x2a0c224834a804f))) (q (q (w 0x2c4c6ed84471082 0x9c048810b075a 0xf846b740298c3e 0x173c42c82b11b3a) (w 0x19d44648503084a 0x2d4401088990b86 0x24400680a712ae 0xe61808029004e)) (q (w 0x257c33a8425153d 0xe5442483eb1132 0x11dc2eb85630012 0xe408589811626) (w 0x9c00683010052 0xbf46cf82f88053 0xe6006810b1302 0x5dc4ff89631465))))) (q (q (q (q (w 0x1f2c159876704a2 0x24401c80210b86 0x255c0858ac08153 0x2a649680910152) (w 0x255c4ff810b1631 0x173c15841598016 0x2a40ac80390c3e 0x3405380270052)) (q (w 0xcc0598420804f 0x1bc08583ad1262 0x29c05181fd04fa 0x25042a64029801a) (w 0x33c1808227150a 0x173c01c87c5107a 0xf3c1ec87ad0bb6 0x112443b895f106e))) (q (q (w 0x2604006800b0122 0x20cc541810b1626 0x29c0148651004e 0x176c02e81328067) (w 0xa3400587ad1042 0x3405380271072 0x42c4c080290ca2 0x3449840398066)) (q (w 0x17601980a7075a 0xf6c10f83ff1735 0x208401c8ca10df2 0x111c2ed84770f8a) (w 0x1c1402e80a10ec2 0xeb44c08a830066 0xa3441a88330216 0x3405380271072)))) (q (q (q (w 0x20d45aa80290ca2 0xa432880a7004e 0x132c2e787ea801b 0x1eec3ed825b13b2) (w 0x1f7422385db08ee 0x119400287e3014e 0x34125810b1302 0x2c42006c0a7049e)) (q (w 0xa7413c40278012 0x162014c1fd0456 0x27541ee8061155e 0x6b41db40338116) (w 0x17667486508073 0x622030c5bf0e8d 0x78c4be406f8302 0x2862ec80068123))) (q (q (w 0x1de2053c4cb1069 0x19e433586d9007a 0x1c12054c8e50d4e 0x1bca059c61b1616) (w 0x302a063c703018e 0x6e46644133836a 0x606600850c82b3 0x636211805701d5)) (q (w 0x746543869d13a1 0x1942101c0050489 0x132c6fb4217924a 0x131c26488f48457) (w 0x226c6058690848b 0xdb40d38bad030e 0x1c7a0d3c15b0e4e 0x1a125c1a7000a)))))))) (q (q (q (q (q (q (q (w 0x25ac0c2424f8bb6 0x9a60c5830884b7 0x46c0c589b51a95 0x173c003411b80ee) (w 0x9be2eb80068317 0x1c7a0abc157000d 0x38043dd4279834e 0x7660ec86f4853f)) (q (w 0x7640d481970e2d 0x4ac19c831e832f 0x10bc46a898683b3 0xa9e2e983e4854b) (w 0xaae1f184e7092d 0x1d1c28281a10495 0x216415388530556 0x11bc2f085d30f96))) (q (q (w 0x107c43684250892 0x21045e388350776 0x21541f1808b0012 0x2c6c12441a199ae) (w 0x21642f087cb10aa 0x129441a424b8ba6 0x241dd8cd70496 0x68432883e30116)) (q (w 0x92e23b80068343 0x1a153c2c9000d 0x16c400342b18b52 0xaee23880068567) (w 0x11fa164c475000d 0x169c00342d18b22 0xb662c885e285ab 0x1a16dc5b3000d)))) (q (q (q (w 0x28e400342cf859e 0xb861e6800685bf 0x29fa106c5910419 0x164459342e38b22) (w 0xb9e2c88b9e85cb 0x358a174c5910c3d 0x164424142ef8b22 0xc1e2c88dce85f3)) (q (w 0x3092184c9cf000d 0x1644690430f8b22 0xc6621f8006862b 0x1a18dc5911b91) (w 0x1644073407380e6 0xc962c889ee81cf 0x1a1a2c5910f59 0x714003434b8bce))) (q (q (w 0x1e0b38006838b 0x1f9207cc59101f1 0x1f6c3ac87bb13b6 0xd3607f8b7082cf) (w 0x16fc16981c51021 0x61409a81cb0b86 0x20d400280ff0306 0x614537830b0026)) (q (w 0x3fc419834d03f2 0x16fc0ab8810869b 0x29407f88350b86 0x4d412b434d869a) (w 0x61c0c1817f012a 0x3b40188b1884af 0x3b604f81070016 0x37740b78af70635))))) (q (q (q (q (w 0x52412781d7029a 0x12da083c0ed028a 0x23641e88351188a 0x19b4413884110b2) (w 0xdcc2df8c7b05de 0x119419785d50662 0xc0412d827304ea 0x93c2ef81f90792)) (q (w 0x196410182cb1516 0x2c540c288ff030e 0x41c0768b890202 0x3442076c1071b86) (w 0x40609084d3067e 0x41e150829b0021 0x1aca101c13711f5 0x23a427f8281157e))) (q (q (w 0x2e1c47d81d284b7 0x2594088854c8537 0x1f8c3e5876707a2 0xc72088c5bf104e) (w 0xa862ce85930dbe 0x18343718a550639 0xa842a586c30dde 0x174c3e588590672)) (q (w 0x16fc00287e30bc2 0x444079831a8543 0x2400780531b86 0x87c177823d0472) (w 0x16542f44111800a 0x12ac41a84cb096e 0x1b8c08885d510b2 0x153436086ef0d46)))) (q (q (q (w 0xba4150882707a2 0x154417782530b7e 0x154463d8557043e 0x1f5c10d873c8223) (w 0x143c1a5421b8fca 0xffc0db835d043f 0x62c11c89450ae2 0x1544088824f0142)) (q (w 0x7541d8411184a6 0x147c1c98dd1071a 0x8f419489f504ea 0x2abc11d83f9083e) (w 0x154408889450882 0x2a0c1dd41d584a6 0x8f42a98009009e 0x147c0ea85d50ad2))) (q (q (w 0x13e08882530aa2 0xffc2ea8aaf0479 0x44402785730ae2 0x2aaa027c55104a6) (w 0x16fc0c5411183c6 0x69a0eac5d3104e 0x2da464581a7835a 0x8ee5278cd28473)) (q (w 0x8f61cc8401144d 0x5ea129c25506c9 0x27e212ac2810aae 0x15ac11a853908b6) (w 0x9d61168cce846b 0xa862b484410b15 0x2dfc5048a4f0ef1 0x67e0d6819e8597)))))) (q (q (q (q (q (w 0x9e40cf8c130fb9 0x32a41468d1c833f 0x1e240d78778863b 0x25cc3f541af802a) (w 0x12ac40a432982a2 0x7940f58c9b0b86 0x794121433f83d2 0x93c121c1eb03d2)) (q (w 0x232454e872886a3 0x24b418083710cea 0x2da419c833f1066 0x7ac0f481e50f42) (w 0x161c5ff84250502 0xd443e4851f0a3a 0xd5e121818a86ab 0x42c07c435586aa))) (q (q (w 0x7ac0f2823886b3 0x9ba11cc33f03d2 0x299c4b3435d8486 0x28441284cb0472) (w 0xd54424833f1066 0x2da41ab87a10672 0x1f240f481eb03ca 0xd44121835d108a)) (q (w 0x3408641e5800a 0x89c63d410d81c2 0x7a62df87cb0bba 0x7ae43a812b13ed) (w 0x1eea086c49f0219 0x2820a8c32902a2 0x38423e848705a2 0xbda070c10d0212)))) (q (q (q (w 0x1abc666410d8602 0xac211cc43d12e2 0x70a121c26f0a1e 0x7941cc41c383ca) (w 0xb460f2896e8563 0x2612194c1e512fd 0x794009433f83ca 0x460f280108027)) (q (w 0x2a0a1a8c1e50ea9 0x794273435583ca 0xd760f2899886af 0x11621b3c1e509dd) (w 0x79438d436983ca 0xdb60f28b6486d7 0x9821b8c1e50a35 0x794276426183ca))) (q (q (w 0xdf60f28d0886f7 0x347a18cc1e50631 0x794270437f83ca 0xe3e0f28ad08707) (w 0x2eea08cc1e50231 0x79408b439183ca 0x8860f28220822f 0x11221cac1e51a91)) (q (w 0x79416b439983ca 0xe8e0f28c4685af 0x250a0c7c1e5031d 0x7940b143ab83ca) (w 0xeb60f28a7082c7 0x115a0d5c1e50355 0x79415543b183ca 0x41e0f281068557))))) (q (q (q (q (w 0xdca0f2c1e50479 0x12741de423d9436 0xe241c380be876f 0x1fb42e187f2817f) (w 0x1aa40d38d9c870f 0x62c3fc80bf11b2 0x2843f780050faa 0x12ac1c340bf8fe2)) (q (w 0x9bc0e240bf817e 0x2fc2df87f2870f 0x1fc0948172817f 0x2fc07a8c4e80ff) (w 0x3294294854e8713 0xf44350868f0d7e 0x274425587dc8783 0xf045a0818b0fd6))) (q (q (w 0x35943f187590256 0x1de21e0c3d1044e 0x62a1e3c1771412 0x158409843cb9aca) (w 0xf1c3ee86fd0996 0x170c010801d0956 0xf363f182630816 0x86a1e3c39d078d)) (q (w 0xc5c1e587eb079a 0xf4411385410816 0xe442c5421b8782 0xf2e43e81728783) (w 0x1012046c08d0309 0x26d40b843cd8362 0x1bf40c8875887ab 0x17a0c8c1970e3e)))) (q (q (q (w 0x4ac1ea405f911a 0x2c1ce80aa832f 0x2ae07f8135001e 0xe740bb8a0911c9) (w 0x5d465e817087c3 0xa745404175817e 0xfa663b8cc287cf 0x106c04583290789)) (q (w 0x98c4c743298846 0xfae2c28854878b 0xdd41b9820913d5 0x33221f7c6770c1a) (w 0x233454243f58362 0x23246ce43f78996 0x2d446a6838687f7 0xf442a4854e87ff))) (q (q (w 0x5c403f8388880b 0x103e05f8920881b 0x180a20dc0bf0c01 0x2fc31e441d817e) (w 0x108e05f88f48843 0x17da21cc0bf0d05 0x2fc567443f817e 0x111605f8ac48887)) (q (w 0x76a223c0bf1291 0x2fc66041db817e 0xf605f803c8893 0x100a226c0bf1a15) (w 0x2fc0334403817e 0x10e05f804280cf 0x9720dec0bf0379 0x2fc122425d817e))))))) (q (q (q (q (q (q (w 0x91604e86a6817f 0x79a18bc3170041 0x66415241e782de 0xa9600283c68333) (w 0xc5a1d6c3b10759 0x145c3e643178a7e 0xec63dd87cf0fa6 0x1da438684d70fc9)) (q (w 0xc1c0328194878f 0x38423782b106d6 0x1e8c05080090556 0x844328445187c6) (w 0x107c3b3892b013a 0xdaa108c3e3048e 0xce42288211094e 0x1f2c3f1870b10b2))) (q (q (w 0x146c680210b7e 0x8462f08cd70142 0x1d5c123c1e91601 0x45405080050eb2) (w 0x91c37d44518296 0x114408a80a109ae 0x1f92123c00510d2 0x1cf408d82270bba)) (q (w 0x114412387bb0dfa 0x140a8821110d2 0x1c2c58588588237 0x320c6a685bf18f6) (w 0x6541f284251aca 0x844050811b0ca2 0x68208dc047000a 0x21b415880610b7e)))) (q (q (q (w 0x45405083e310f2 0xa345664061809a 0x35340f487cb10b2 0x84405081150b7e) (w 0x359408d80610ca2 0x52c0c480050142 0x140374061800a 0x26c0d1406f830e)) (q (w 0x1be002806f0116 0x46e05081e912a1 0x1bf439e81e904d1 0x284002811b0f76) (w 0x27432888691752 0x284038808b0136 0x544030806f0422 0x24ac26b411b800a))) (q (q (w 0x84457870b0ece 0x5446b285c10b7e 0x39c15e414b800a 0x128451d40e7800a) (w 0x39c5ed82d71156 0x37e466740e7845a 0xeec07380590da2 0xf8c0048adf10da)) (q (w 0x39e05085dd000a 0x284073814b0ca1 0x18408d806f0422 0xf8c00483ba80df) (w 0x11bc24584c281cf 0xf8c073841f0732 0x18603780610236 0x2b7c43683b70555))))) (q (q (q (q (w 0x1841f18009013a 0xe341d4832880df 0xc1a08dc3e30556 0x284004811b01c2) (w 0x26c12682e48237 0x284007811b01ce 0x1784108806100de 0x2aec3e240618ba6)) (q (w 0x1be067883d0e8a 0xb540048a5b1249 0x39e1378a6903fa 0x2c6232824b0161) (w 0x46e0608d990f39 0x2fcc060807b15d9 0x20341f0826f0e26 0x21413780b08297))) (q (q (w 0x2b5c3a7814b0ede 0x20f4399882f035a 0x12ac232824b0ca2 0x93c25187d301ce) (w 0x203400287eb0216 0x2772058cd81001a 0x161c41e815b084a 0x1e8415782590956)) (q (w 0x28ec18880c11166 0x143f589ff0142 0x341aa880d0216 0x172c4ff414b8736) (w 0x2c613780b10296 0xc443d0829d0335 0x15b41aa414b8616 0x21642e1881f0296)))) (q (q (q (w 0x6aa0a5c3110f42 0x2b7413084a70ada 0x44116829d005a 0x52c18487a511b6) (w 0x207c05080b1043e 0x1602016c8590b86 0x542058c9bb11a6 0xc5a0a5c149026e)) (q (w 0x64c12787d30956 0x143f5876f0e66 0x8241208ab282b7 0x656137802c8327) (w 0x1d3c0a88d051171 0x66e3f5828b0fa6 0x66c0d0c1b50759 0x22dc1e8880c8337))) (q (q (w 0x13143a78151031e 0x1c4c68681b907c2 0x1944625815b0336 0x14137885f032a) (w 0x56e417824f0fa6 0x9f417e8213022d 0xcf410285ee832b 0x68e4c587e48337)) (q (w 0x2fa0d5cba31bb9 0x4ac3dd40bf886e 0x12ac39341e98fb6 0x8265bf823a840b) (w 0x1cf2108c3450945 0x6766f486fd033a 0x13f40c481c30321 0x84c1ca41c3800a)))))) (q (q (q (q (q (w 0x130a109c27d04fe 0x107a09fc479027e 0x140cf423b8732 0x9040c382088483) (w 0x61c0d382ca8413 0x69e1048241000a 0x2e405e8215006d 0x8264d282b0817b)) (q (w 0x12ac00281a70ac1 0x85613b8650834f 0x90a0d3c1a70385 0x90615d81c385b6) (w 0x194204bc0970ca1 0x110c56a42478552 0xa601486508497 0x1942126ca431b39))) (q (q (w 0x6dc328425995ba 0x9a643f882084c3 0x9de1348acd1079 0x7360e781cd04d9) (w 0x73e3ed8d230fad 0x9f6136835f04d5 0x91214ec8c91a6d 0x18140de40a38146)) (q (w 0xfa43d242458606 0x61c57781908557 0x3e607c8650855f 0x9fa15dc4cd066d) (w 0x7620c6c651031a 0x197c46c86e50626 0x9fe19c866d0cde 0x84a15eca5306e5)))) (q (q (q (w 0x7f453482fd054e 0x21405842a78216 0x107434c42cb851a 0x9c32842d588da) (w 0x2a1c0658192804f 0x19b40ec8321150a 0xce4314862711be 0x334432841938256)) (q (w 0xc4e4d481728613 0x46e40680850235 0x73632781cd00cd 0x157a0d2c1a50f7d) (w 0x13ea194c5011186 0x166c202433787a2 0xd7e48486bd011e 0xd7c314840d0e55))) (q (q (w 0x131c21084390d8a 0x31ec41f878f066e 0x10a409585790b7e 0xd842fa4337884e) (w 0x2b641b6804f0b72 0x8d432882a91a36 0x1c2c03880850e8e 0x28c43cc84c5099a)) (q (w 0x16fc63d83d10742 0x320c17783370256 0x288a11ac5e50ba2 0x288c0ef43378616) (w 0xd6416c8119147a 0xc04385865105f2 0x2a140b080850502 0x1c42df82ef150e))))) (q (q (q (q (w 0x132c1ad802104fe 0x4ac6ca83391a7e 0xdb208cc2351906 0x15da11ac1b71796) (w 0x1b9433688bf087e 0x18a4313852d074a 0x57a1afc4670b7a 0x25b44b584a3004a)) (q (w 0x3c4034846502d6 0x3cc0ab835515d6 0x454094812506be 0x19446a983471b12) (w 0x1f3415a83d1046a 0x10bc37d826f043e 0x1f2c3b987c7084a 0x1cc3e984cb0f7e))) (q (q (w 0x5bc0c582cd094e 0x5cc1d2824a804b 0x5bc6a98a3f00ce 0x18c43df87730f8e) (w 0x496154823480cf 0x1f3416286fb0722 0x19c328826f043e 0x19dc48186e51592)) (q (w 0x140435986a90d56 0x5bc16684a7004a 0x1f4c26587bf0f96 0x14a406e40258316) (w 0x1944625811b1a46 0x2164406885f005a 0x1c22033c18b04de 0x87c09281b707ce)))) (q (q (q (w 0xc140cd824481bb 0x1cb446f86e50d52 0x18a431387931086 0x21469189d71b12) (w 0x4ac0b080dd0ca2 0x1df208dc26f0996 0x1992092c1b707ce 0x57e190812987f6)) (q (w 0x201c0928651044e 0x87c19c812b0236 0x3cc20b411b84de 0x109467b8501024b) (w 0x132c01084a70236 0x4ac03383391a7e 0x1c92012c119004a 0x9463c4067848a))) (q (q (w 0x109421780dc8233 0x5ae1c880dc8237 0x40c0ab419b8e06 0x45401a81e68207) (w 0x1e40e480f11392 0x5bc08d819b015a 0x1e0c0334035843e 0x11140de40f19046)) (q (w 0x22040b9894f03e6 0x3c4542866d0c4e 0xa1414183ef0d66 0x1944042822712a2) (w 0x1cc2538103006a 0x1ff44118783104e 0x1f0c0c5882f0672 0x9408c826f1052))))))))) (q (q (q (q (q (q (q (q (w 0x5bc08c818b059a 0xd62e88d94804b 0x348c313834f1a99 0x2e940928cf680e7) (w 0x132c6a680f1885a 0x320c09580350672 0x3cc5fd411985de 0x189c46c8875011e)) (q (w 0x353463d8125869e 0x55e1ac82ef1906 0x55c328807305dd 0xba401281191906) (w 0x34fc6c0407398f2 0x55e039826e8233 0x43c28085230225 0x1f340c587d30996))) (q (q (w 0x1f2c3df87cf034a 0x218c07381248227 0x377c642412590be 0x4ac0b7885b05e2) (w 0x49419c84cb01e2 0x3c6089812b0316 0x1a5c296800110a5 0x18b4325868f04fa)) (q (w 0x3c43288d23010a 0x15d40ec40018226 0x18c43068a8510ea 0x1bb414982910cee) (w 0xce42fe896702f6 0x2024400880d027a 0x44c000818b100e 0x840c581188003)))) (q (q (q (w 0x940ab81130002 0x346c08b400180e6 0x151c29740f185a6 0x1b5436583ef0d6a) (w 0xe7c4d181f50d16 0x106c21186410a66 0xa4414982cb0806 0x44e09181270f16)) (q (w 0xfe04183a5007d 0x292c31386a900cd 0xce4411878302e2 0x466464839680cf) (w 0x44c03380f31122 0x1e2c1498291007e 0xca42ac84d909aa 0x1f0c0c5882f0672))) (q (q (w 0x208c24287fd1056 0x9bc41488270f06 0x601280730002 0x10ac14c402582f2) (w 0x227c30282970872 0xc1426884cf0446 0x32141ea83010606 0x2084418878701f6)) (q (w 0x5ac382403f8672 0x1c9c01f81930d62 0x208441887c504c6 0xfe2bc883704d2) (w 0x13d41138193032d 0x20f419c803f0ca2 0x1f140b784a70316 0x20dc41087ff1062))))) (q (q (q (q (w 0x2b8201fc83503fe 0x237c44f81d90526 0x7ac31483010446 0xce443a80fb07aa) (w 0x23c06682d480cf 0x229403f86a30106 0x19c07981931122 0x20f419c82b7099e)) (q (w 0x125441887870316 0x7fc45e88210ffe 0x20dc074803f1072 0x1f1441a8269004a) (w 0x24ac18940018002 0x13c1e0402582de 0x1c2c33f8dc70552 0x3cc0cc85bf007f))) (q (q (w 0x131424584bf12da 0x59417680da809f 0x50c03284c302d2 0x13743a3406787be) (w 0x7240334073804a 0x129c01f82b1015a 0x1e403940678cfe 0x5bc42c8067007e)) (q (w 0xd6402785bf094e 0x42e984ad0792 0xb8c10780ba807f 0x127c24b404f85ca) (w 0x326c1fc810b03be 0x2f2c1e08b4b009e 0x1c2c140839100d2 0x1cc692895106ae)))) (q (q (q (w 0x31ec42c82270672 0xac42ee83c90b7e 0x194404284ad094e 0x42e98c83007e) (w 0x12b41ab403f85d2 0x8b451d8116809f 0x9ec261849f141e 0x129c15883df1a36)) (q (w 0xaf2033c0890286 0x2ac439585ad0606 0x19e03383b30892 0x1c2c140804f1812) (w 0x15640398b0b0f16 0x20fc2e988590672 0x31ec6a6842d0f1e 0x16fc1ac867f0bba))) (q (q (w 0xc4417c404f8792 0x1314140806680d3 0x1414604878b0e8e 0x174c42c83390ab2) (w 0x31ec02780790e16 0x320c1ac867f0bba 0x1e3c41f80010792 0xfc6a6842d0b7e)) (q (w 0x49c1f883d6809f 0x22a45a98689174a 0x240c02186b302e6 0xd3c0e686271102) (w 0x13c3288085051a 0x16fc6a6883f0f1e 0x401f8c83096a 0x405082ef05d2)))))) (q (q (q (q (q (w 0x47c12a858c807f 0x13e26283570a72 0x4050803f01d1 0x14344ce84608003) (w 0x16c0d58b04807f 0x216202dc8c5014a 0xa3c11c4067999a 0x360c5dc885280ff)) (q (w 0x58c19f4083904e 0x23e0fc86508113 0x1942056c22f0ca1 0x27c32840db83fa) (w 0x3ee1518650813f 0x1942085c2630571 0x26432841138466 0x24e04986508133))) (q (q (w 0x194208fc2730ca1 0x294328409d813a 0x48e48f8650814b 0x832092c2631245) (w 0x2c34328412784c6 0x50e13182e4827b 0x19420abcb990ca1 0x2dac328416396e6)) (q (w 0x5ae3d7865082cb 0x19420b7c8ff0ca1 0x307c3284179983a 0x65e61a86508327) (w 0x19420ccc2630ee1 0x22b4328419b987a 0x6ae25d8650834b 0x19420dbc3bf0ca1)))) (q (q (q (w 0x98c1c041cd84e2 0x77e131830683b3 0x19420f5c26308d5 0x18ec32841f387ca) (w 0x7e66e1865083eb 0x278a0fec8db0ca1 0x98c107420d84c6 0x88e6db8650841f)) (q (w 0x30a116c2631519 0x98c00e40c384c6 0x45e08b8650803b 0x194200bc0170ca1) (w 0xb5c32840b5816a 0x8ce1618650845f 0x194211ac91d0ca1 0x564328424b9836))) (q (q (w 0x9565c3865082b3 0x1942138c6eb0ca1 0x96c32842738536 0x41e083865084b7) (w 0x194213ac2750ca1 0x3774328427b869a 0x3b60768650851f 0x2aa101c2030ca1)) (q (w 0xfd432840ab84c6 0xb6016865084c7 0x1942073c0e70ca1 0x84c3284195832a) (w 0xa465b186508427 0x194208dc11b0ca1 0x3c432840a38146 0x1a6034865081e3))))) (q (q (q (q (w 0x194206ec0dd0ca1 0xd64328405b80b6 0xa6615386508527 0x2c214dc1a70619) (w 0x28145dc42a380f6 0xaa61bd82ae854f 0xabe0da835d06f9 0x622158c00509f9)) (q (w 0x63c6f442a98552 0xad61d58188831f 0x11041ed81cd0b15 0x69c04441cd8aca) (w 0x51e0a3816e8113 0x17e002805f0ec1 0x75215bc0050551 0x24c2b042b9896a))) (q (q (w 0x98e09d8262857b 0xb0e38981a90e65 0xd42165c0751501 0x602169c36b0f2a) (w 0xa6a0c0c45d048e 0x6a439642d59142 0x2440ca41a98e1a 0xa3c06d830902c6)) (q (w 0x60c00281b1026a 0x246101816f014a 0x1c454380ad00b9 0xcdc1ad827f0026) (w 0x209c33f83390996 0x1f2c3f188590ece 0x1a400282cd0b7e 0x7cc2ee800d0ba2)))) (q (q (q (w 0x72a02ec0e90ba2 0x7cc0cb830b01e2 0x8cc2e881830122 0x176002805d014a) (w 0x7241cc85830335 0xe4c1b3806d01ae 0x142568355006e 0xd8c0888069001a)) (q (w 0x94038825a80db 0x1b448a8747099a 0x20d43b388851936 0xba42df87cb0fc6) (w 0x1408881d50ba6 0x2c2c385402580d2 0xf6420f823b084a 0x216416c84a706aa))) (q (q (w 0x1b600287e30f96 0x25c385888b1615 0x1f8c42c883500da 0x353417485bf0f96) (w 0x174002802518f6 0xe64035819a804b 0xe4c01b81cb0b06 0xd5425681830122)) (q (w 0x45c00680050212 0x7ec03480a50222 0x64c0a3813c80db 0xb64056c0a500c2) (w 0x174006802500da 0x1bea02ec26f004b 0x1b614081070472 0x1f0a078c275045d))))))) (q (q (q (q (q (q (w 0x1f3c3e987c500da 0x14543a7406d8f9a 0x7240b44111926a 0x2f1402583a1098a) (w 0x35a0a3c005079e 0x24dc23184010392 0x51c436841f1642 0x20bc389843d0222)) (q (w 0x1f6a06bc0050fd6 0x4463f286fd0472 0x2a4441483af0e05 0x44454386731266) (w 0x35e02f800501ae 0x744566854502f5 0x20ac43184150996 0x1406b87e710b6))) (q (q (w 0xe2410240d780be 0xfcc26784391496 0x1e2c0bd843b0602 0x9a43828339113e) (w 0x20c441080cf107a 0x35c3ee88390f0e 0x94c083805f00da 0x4f401d80f10502)) (q (w 0xd2c0c58005038a 0x174287800d0142 0x62c05082cd004a 0x714166406d804a) (w 0x52088c77501af 0x1e144728789110e 0x27404b80710146 0x17c02e811101ae)))) (q (q (q (w 0x1b404b809d0142 0x56012800d0316 0x60c04880b50395 0xe1c08488af051e) (w 0x17600680a5000a 0x72c16d84f31541 0x186407082f50486 0xf740b78253020e)) (q (w 0x7d407880570096 0xeec0d5800f00aa 0x9bc287834b00ba 0x294006818b015a) (w 0x3e0028025002a 0x60a00ac27f150d 0x9627e82bd0466 0x12e0078187000a))) (q (q (w 0x61c02d805503e9 0x12c27e805b834e 0xba2007c00f000a 0x176007804b8956) (w 0x69c174405f84de 0x85c030818c80db 0x28e255800e8123 0xb3205acc0d01d5)) (q (w 0x174050818b0146 0x74c08689d68147 0x1dd4472877903ae 0x140e2878502d6) (w 0x1c4050818b004e 0xc6411b40d7813a 0x3861c38109051e 0xeec0d583dd067d))))) (q (q (q (q (w 0x28c05280ad01c2 0x17c007802700ba 0x17402d82a880bb 0x3e007800500be) (w 0x3c0e6835503f5 0x6dc54483a280bb 0xef402b809104b2 0x174c01383bb016a)) (q (w 0xcdc47c405f801e 0x107c017811707ba 0x129c22081c70596 0x9c007805f06aa) (w 0x17e1aa82e8805f 0x161c08f85cb0555 0x17c2b482a10882 0x174013802f013a))) (q (q (w 0x31ca017c00f00d2 0xbc16c8061004e 0xcdc009402780ba 0xe4c22082d30596) (w 0xb64034802700be 0x9e007805d005e 0x7f4008807501e1 0x71409e402f801e)) (q (w 0xb240e1405d816a 0xb2c130801280bf 0x87c167805f06d6 0xc5a02fc26f0142) (w 0x17402f877501ae 0x9bc050821f005e 0x3c013818b001a 0xa3c10f802e80bb)))) (q (q (q (w 0x3402f826f0142 0x9e007802700ba 0x960c380890049 0x9402d82a909f9) (w 0x3e013800f000a 0x41404681771465 0xf140718126804b 0xf12013c109115e)) (q (w 0x68a017c0ff059e 0x28243a2405b800a 0x95a02ec5610f12 0x61c67a878901fe) (w 0x5b4152819e80bf 0x2260028d6480eb 0x209c42c84cb0029 0x17746a685bf051a))) (q (q (w 0x17445d480e9001e 0x12c1378c830112 0x1427e801584de 0x216200ac015056e) (w 0x16fc156408d807a 0x3c04482b918f6 0x140a048c3eb002a 0x167c21f89d9017e)) (q (w 0x232443a89db01ea 0x19b433a86270cbe 0x237c16089da8147 0x8c0ee8647089a) (w 0xcd40518899060a 0x2c04040807d0666 0x209c4428c970e56 0x89c3c7883f106a)))))) (q (q (q (q (q (w 0x353463d85bf051a 0x224641800f002a 0x284011cba90122 0x246011818a80fb) (w 0x99c226828903b9 0x59a051c447129e 0x3340658d4111ba 0x29600287db0f76)) (q (w 0x18a406988df02cd 0x1eec05281710d3e 0x29600287db03d2 0x2940518be70c99) (w 0x132c0e0833d0676 0xec04887eb0ab2 0x170c01081c50ef2 0x16c3ee81e90fb6))) (q (q (w 0x1f7c3f387e30fca 0x3400287bb0eee 0x54011807d001e 0x149c295893e80b7) (w 0x1b4a052c28d086a 0x12e2056c57d17ce 0x189c46c8175019a 0x9f40408443089a)) (q (w 0x14d40ee8d6b1102 0xd0c1a080ad0a4e 0x1f4c2ac84cb0762 0x1f143e1828d0316) (w 0x1f1c3e687cf0f96 0x20600780050ee6 0x10dc21988d909d5 0xec095866d0bfe)))) (q (q (q (w 0x20a454383391572 0x20dc42f86d90dc2 0x131c2348d40815b 0x10dc31484391212) (w 0x1ccc07a8a4502e2 0x156c29381f10c0a 0xec05284350146 0xa34113884f0f3e)) (q (w 0x194c10081248077 0x3cc065830105f6 0xc8c43a8899057e 0x220446f860b0cda) (w 0xcd401d86470c9a 0x213c4178b010666 0x89c146800d1b32 0x17fc411403b801e))) (q (q (w 0xec01e83390a32 0xa3400680050152 0x23201dc1c5001e 0x89c13b803b107e) (w 0x24416681c5015a 0x34007840b051a 0x8c03e805b0102 0xce40af403b802a)) (q (w 0x10540c58863011b 0xec41c8d511056 0x3c03e805b0102 0x1dba01dc023002a) (w 0x1d843b4803d0316 0x1d5c3b187590ed6 0x5400280230076 0x2a43c44015801e))))) (q (q (q (q (w 0xee02580148047 0x12ac166403d8142 0x5401d818b00b7 0xadc1588015807a) (w 0x9945434015802a 0x132c1ad827f0252 0x16fc4428835104e 0x320c01a80890672)) (q (w 0x3ba01ac00f0bba 0x326c1988915058e 0x2c042e585c70cfe 0x161c67180331796) (w 0x11042b4870b0502 0xd542538d3d0542 0x22143f18827044e 0x174c2df8c7b05d2))) (q (q (w 0x3c00680051906 0x4fa01dc035002a 0x107c0388073009e 0x19fc1aa844107b2) (w 0x1f2c42c88350fc6 0x1403085bf05d2 0xf601d8015001a 0x20d441382270119)) (q (w 0x31ec3e58859110a 0xec01e80890b7e 0x9bc01ac00f006a 0x9743598d9c8077) (w 0xd5422080330df6 0x1f0c16681c50eea 0x1f1c3dd87c50fa6 0x28400680050ee6)))) (q (q (q (w 0xec01a800f0316 0xcc389403d802a 0x20bc472885f1a7a 0xf4c37e404f8fd6) (w 0x1f743ed87790066 0x7141aa8441009e 0xec050803d062e 0x3400a80350316)) (q (w 0x2542039c005001e 0x2a04381828100ee 0x1e146af82270066 0x1f622083931052) (w 0x20636c8033078d 0x1c41408da1083d 0x20411389b3159a 0x17e2040c3390882))) (q (q (w 0x19401981e106ca 0x4ac0f3878500fa 0x1cc19c8081022a 0x7141aa8441009e) (w 0x28410f803d062e 0x34002818b0076 0xd601a8015001e 0xf6137803b9752)) (q (w 0x1bd420f828b1989 0xdac33e803307ba 0x358412081c506aa 0x1d7c0948ceb057e) (w 0x62c3b780a10672 0xf43b482270076 0x1d5c00a800f001a 0xd43b080050eb2)))))))) (q (q (q (q (q (q (w 0x16a01ac04b0067 0xd40c580330e72 0xadc1588015802a 0x222c00d4015802a) (w 0x9c03880950082 0x20d43f1828d0212 0x142df8d4d05d2 0xce0068015001e)) (q (w 0x2c6c39e403584de 0x1bf44f382a5022a 0x1fc1c381091712 0x2842e187db0042) (w 0x1f943ee87e30fd6 0x3c00287bb0fce 0xd40c5800d002a 0x132c1d8403b8066))) (q (q (w 0x8445787c30296 0x1dd42e1809b00c2 0x143e587c50fa6 0x62c0068015001e) (w 0x1ba01ec033006a 0x232432f86e309fe 0xafc4488935063e 0xf1408a81370296)) (q (w 0x26c01d8109115e 0xf40118061002a 0x3401a80330316 0x145a027c005001e) (w 0x35bc2e18339014e 0x845a88c271b02 0xf40118061009e 0x62c006800f000a)))) (q (q (q (w 0xbc01d8033006a 0x540078033001a 0x162c1168b9a8047 0xf6c2b284410376) (w 0x14013809506aa 0x54137800d001e 0xce011826f03f6 0x72c1d380af0215)) (q (w 0x7ac06c80e30542 0xf140ef8209012a 0x4242538027024e 0x62c006800f000a) (w 0x8c0c582e9002a 0xd542718418806b 0x2e240ef809512ba 0x1408480271b72))) (q (q (w 0x18400a800d001e 0xcc01a82d905d2 0xd542208236804f 0x3408483871712) (w 0x113c56d870a8067 0x1f2c33f8413084a 0x2cfc2e18d6f1b02 0xb84050800d000a)) (q (w 0x9c0198021001e 0xbc00a8023006a 0x9c0068015001e 0x170c0198020804f) (w 0x5401188350b7e 0x9e0258023804e 0x137c001402f84de 0x19143a383b907e6))))) (q (q (q (q (w 0xa3418e878b02f6 0x156419c8227055e 0x170c6c087cb0fc6 0x12ac0108c2716a2) (w 0x14013802f0316 0xe0118015001e 0x1eac10685cb165d 0xcc4fe84130f1a)) (q (w 0x62c13780a105c2 0xc2258027001a 0xe0118015001e 0x17c5238039154d) (w 0x54c60584e9035e 0x61c67a819f00ea 0x61c157818e801f 0x9e03680028047))) (q (q (w 0x140018b3f0535 0xbc0508022805f 0x5400780270316 0x2ea2001c003000a) (w 0x22400180050002 0x1f6a00ac26f001f 0xc3eb81e90282 0x14943464023800a)) (q (w 0x2843ed84cb021e 0x5f43f1818b0fd6 0x1f9c3eb87dd0fca 0x5400280010f76) (w 0x14f2013c00f0006 0x1dbc19c8c090142 0x1dac3b087690316 0x9c3ab87590eb6)))) (q (q (q (w 0x3c0018015000a 0xc045058272801f 0x19dc4488a85022a 0xce41cb86b31192) (w 0xbbc2df87cb10b2 0x224001896d062a 0x3c08482930ba2 0x1c4576401583f6)) (q (w 0xc6c1e880e5115e 0x9e084896d104e 0x4241e48db904e5 0x16fc0138c7a805f) (w 0x22bc049861b05de 0xc54017831b01ca 0xa4c001801512da 0x560fd800f0212))) (q (q (w 0x424171802f0635 0x7ec013c0030526 0x3c00a83ff005f 0x7ec13d8026802b) (w 0xa7200ac00f002a 0x4ec1358397122a 0x7bc10881151102 0xb8c01888af069e)) (q (w 0x49c0a182ef0f96 0x16fc0848003003a 0x5444744033851a 0xd61468005126a) (w 0x3c00a80330111 0x21a4020401583f6 0xce0848071171e 0x5607480151a99)))))) (q (q (q (q (w 0x80c01cc0e71711 0xee08480030206 0x59445782990365 0x1400180150206) (w 0x236453b403d801e 0x25b45d284650d52 0xf43ed8a331a8a 0x594457803b0e7a)) (q (w 0x1eec00781090206 0x5400280030fae 0xf600287e303fe 0x7e2027c09f0531) (w 0x25b447c846502aa 0x2364027805b8212 0x1f0c2658ba50d52 0xe1c00187bf0fa6))) (q (q (w 0x16c5d287fc809f 0x24d444886a31192 0x7e4101814b022a 0x424001800511f2) (w 0x2840c5804f01ce 0x3c00a803d070e 0x27c1858212809f 0x17e33f817901b6)) (q (w 0x1c2a032c01504dd 0x29f458588b104c6 0x1f2c4028559085a 0xc2e18c271b02) (w 0x13c0c58021007a 0x1be032800f002a 0x201419c84cb1811 0x309c6c08d6f0f96)))) (q (q (w 0xc032806f0b86 0x13c0c58021007a 0x9bc3f2403d802a 0x1f5c05087db0436) (w 0xf400180050f76 0x2ae4406404f802a 0x1be00187bf0ffa 0x2c43598067104d)) (q (w 0x37c037807b0082 0x62c01a83cd0c36 0x424027828d0142 0xf400a800f000a) (w 0x358006 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67707446821770989517668383),(1,1695930),(2,193),(3,864753807128240192),(6,1695879),(7,1080987068354773024),(8,98967590600843),(9,98967590600851),(10,1080987068354420768),(11,1085462628623540270),(12,12550824087),(13,237501021814816),(14,118211325616175),(16,14362820694),(17,539798076127001435043195510798),(18,981886984019648647),(19,7932937708646771351598),(20,1085470326144426030),(22,9298244509310993186862),(23,837756951664156718),(25,71949333582535699220597544489668960288),(26,72543814286598954411630624),(28,64986625709234352456351790),(29,7932937708647509540910),(30,72543814155954431969312800),(31,72543851202616101191286928),(32,130871754289266088239955982),(33,1022662088029581465168818470943),(36,842268247806033966),(37,1843315),(39,72543814155954431969460256),(40,80273610948695),(42,117661636976779),(45,7018246099345917112572016753074222),(46,554655171905914080014148837404),(47,716152614362595374),(48,14698537099),(50,1080993118219092000),(52,102265923723310),(54,942113),(65,856725237389413639797416255547),(68,942144),(71,11342766126),(73,87420906364974),(75,113809185431598),(76,87420772114478),(78,113809051181102),(80,1794162),(85,927828944950026287),(89,326708294806515845435940535640251162910752),(90,70730204191756073326166150),(94,62871522038245865408266374),(96,9298212975317508284491),(97,97866602373167),(98,16107970672),(99,539789010548616072404778049552),(103,9298240005718076661856),(104,5111746643766496111482519551737903),(106,792676968012324879),(110,596757829139736041923325313040),(116,15033327712),(118,118210050646062),(124,837752003123634222),(125,132503030800430),(126,7932942225991166812295),(128,940939013525403961419945697309),(129,118211325616242),(131,810745249437671470),(137,102815813951534),(139,810742502202130478),(140,1932106369059119136),(141,4888640136312717232088172492087342),(143,97317987409966),(145,932347939015188526),(146,92370185011247),(147,6862864415637401133103),(148,1418702608608747552),(150,309517351501898090115840081937),(151,37782879876059936313434141),(152,29319845682389375690997777),(153,123705729720467),(161,6862864415638005112879),(168,1135012671697158205),(171,8892141388778313203742),(172,1013397337668722734),(173,9298244504369499177074),(174,41875428490876226608705872226968625199),(176,3579082724898160984081),(178,7084265876919165648942),(187,87421711687815),(188,828749752409604142),(192,1085491215993020462),(196,105563720744993),(197,2072690),(200,105563720646689),(204,1085495614509203503),(206,864776900026048537),(207,123158188490785),(208,132506251944093),(210,1013397337400287278),(211,1761313),(212,1053921484755968033),(219,70427825131354287999336494),(222,123323420671525002857275424),(223,132505983885488),(231,5801308950768269715189291750260767),(236,118210050547759),(237,18943669410322057190275958781101072418),(242,544757698065646727009542578330),(244,8043645209524696244251),(245,87971601735727),(246,26296350451642499535708185),(251,1324114368224616454),(253,14362820723),(254,132502493683758),(255,14362820711),(257,716158662482157614),(261,34156139261156903793131568),(263,11208302639),(264,8043748798918967836787),(266,792727004046802990),(268,12416262278),(269,58032387354604975325405231),(270,15637487750),(271,128657491665010),(272,1013430876665798801),(273,67706930164301651246235694),(274,86441406191734919298015257),(277,309514329630111447007919161370),(279,8633913994994620137518),(282,842269897073451054),(284,309519165923789312967666040849),(286,8296297847301297351307029624668192),(289,134154512908402),(290,3925101312742167678799194081404364583195639833),(291,132503030603822),(292,14697709670),(293,720663362090917934),(294,37782510941170765541081120),(295,1532018),(296,113810125045895),(298,968361341394935854),(303,12550865062),(311,1925234),(312,842267148361449518),(316,123158187483160),(323,1134992874849968189),(328,720663361621123118),(331,2271877479334687806636249575604240),(335,5111761502069282085085691826634816),(337,34155954793723862473629713),(338,87421711687744),(339,264948488252807814700314394650),(345,16980549746),(346,1013415479879016481),(349,29319808766378283138105373),(353,1134986279256596513),(354,37782879903088132489469969),(357,1085484072388894766),(358,9298140915528608497696),(360,1013428127551553686),(362,12482723873),(365,16443416690),(366,13825138766),(367,101165741269106),(369,837760800223543411),(371,9298239978227333652595),(372,1753203),(373,15570804917),(375,13825368142),(391,981902925864427635),(394,950361787097858163),(395,9298140915526728638496),(397,65894390196772981538078835),(402,1135034661795692659),(406,458071970269077539887304269856),(411,14429888659),(418,119860928594035),(420,14698135582),(421,124259445153906),(426,1761484),(436,123709286916241),(439,7362824205291480153206371719323709),(440,102816351092904),(444,41875550224951558102990071812973871160),(446,123709018079389),(447,1085466478256726161),(449,123709890977992),(450,12765583798203610259485),(451,14429610098),(452,15089589791725851959306),(453,1008911880251637793),(455,123709890822301),(456,132505379938449),(462,87421711704209),(469,15100780689),(470,132506251952285),(477,963884133267914886),(480,1085497266796888209),(482,97866602299439),(485,19647110820264355939172366),(486,118208171581585),(503,8782565638935674197615564604915744),(507,309514329630138468605683499040),(510,118209446469678),(511,16107331696),(515,16107659376),(519,264949393471234821048244518918),(520,1288112508703596558),(521,963884683359748235),(585,56826155070416369027793036),(588,1013430875927601309),(632,109412398870107956041179215),(636,9298172442926029996188),(638,123158188507169),(647,1917155),(667,197919140020263),(688,123158188392481),(706,1794151),(731,12322933991431280402446),(781,1080987069696835665),(787,3383583),(792,3547423),(795,3186983),(801,3350823),(802,19647258394225192691089440),(815,3383611),(827,3547457),(831,80273610948710),(849,3514715),(859,14631461015),(882,3416445),(908,34155954789203220348674062),(919,8634058098081557733406),(978,101164868780166),(1076,1080969473349263407),(1088,3383599),(1096,129360597014754399646646298),(1100,11806425149669892284448),(1101,87971601719431),(1111,118208171557006),(1112,14362574876),(1113,132506722082992),(1114,13423141001),(1117,19647258394225192422604814),(1118,8265123242997524987979),(1123,963850593868234838),(1124,3514721),(1127,87421308977238),(1132,3383643),(1140,3579082717203525926944),(1144,932347937941610635),(1148,82473171107974),(1153,3383631),(1159,87421308977267),(1162,837755299443515453),(1177,3481969),(1178,1135030266030686301),(1204,72845455256518530608226440),(1206,968389382431228038),(1210,118211594215559),(1225,104879849167558158858846234),(1227,720663361889640587),(1231,968361891486384273),(1248,12322861933837510909966),(1253,9298244509316563935374),(1260,3579082731498653351962),(1267,932332544376094859),(1284,87421711687819),(1285,14161477779),(1294,4612172457219889520669),(1299,66498742218955219549765772),(1305,981886983818403975),(1316,1012672734756945604285812719641),(1327,1558361475721682970),(1347,11806479192865622065184),(1352,37782510941170765541015584),(1372,309514329630138468605683433504),(1374,96768164479022),(1379,11806479192865420779552),(1381,117269494144196338226946082),(1404,94905289007702009469853725),(1425,936862535705018507),(1428,96718677547955175890878481),(1429,716157012677836886),(1433,2398328957001978265617),(1443,13577312602188029493265),(1448,16107880560),(1476,968361340858089606),(1479,968361340858146959),(1481,1625855543258439686),(1486,14362820666),(1490,12987016787981905813536),(1492,10604142622),(1504,9298140884736309698590),(1513,1080981022584717456),(1537,12349202567),(1539,11843372707404541820988),(1540,309519165923789313519502458912),(1541,87971601817747),(1548,101165808476307),(1555,15705227370),(1573,9298212957725321977899),(1576,842272647530389643),(1597,15704416362),(1613,98967590600806),(1620,11806425149670160719904),(1653,11585037196439035723823),(1665,10551893420373096783894),(1682,23878683284360327426474001),(1683,7600923328665922953231),(1687,309514329630133965006056054801),(1702,16107069552),(1712,14362591262),(1717,226505905635360),(1719,14631485530),(1728,16913186940),(1729,981870487519322139),(1737,102816350814342),(1742,1585335794821455904),(1771,11585361481450796834863),(1778,309519165923708233881460408337),(1780,85771571175457),(1782,1080943082922844193),(1789,264946674421302480245042307086),(1798,15237492540627860709402)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2522541 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x19d2033c00305b9 0x36043e58a870232 0xa34033818b0b86 0x5401a8021009e) (w 0x86c3dd4035807a 0xf600280030fae 0x5e446c800900b5 0xfdc28083010d52)) (q (w 0x264c1c240098996 0xf34457874b022a 0xce4004861b0126 0x20ac0c583d110c6) (w 0x20241ff81090142 0x1f3c00287e716a2 0x216c0018015001e 0x2ae2004c03500ca))) (q (q (w 0x1f9c001861b10d2 0x2401a87cf000a 0x25b43518a5e8013 0x22bc0908a331122) (w 0x241e68b8f0e96 0x4241ff882b0996 0x3c0c588630672 0x1f9c3e78003002a)) (q (w 0x540508005006a 0x20d2004c03516a2 0x2ca01ac00903fe 0x22f450e8745079a) (w 0x20f41378837019e 0x28441c88210316 0x143ee87c5006a 0x54004800f0006)))) (q (q (q (w 0x197c6eb82f68013 0x1914336830103de 0x89c1468ca903b6 0x562558008801f) (w 0xe4c0f2403585d2 0x4ec01f84990a1a 0x3e201fc1b509ca 0xd4050404f820a)) (q (w 0x1f9403c802280b7 0x143ac87d70dfa 0x540ff40238006 0x540c5831680cb) (w 0xd402d80650f96 0x1960828290802b 0x852033cde5018d 0x14c27c80b7116a))) (q (q (w 0x2640ac81b9008e 0x2e240ff867e80a7 0x6d4099824b00ca 0xc1bc829e80cb) (w 0x9545c4406f800a 0x22c40808d8080e7 0x1bc0398d6f184e 0x19bc32f88d90dca)) (q (w 0xc040ac83730cda 0xa7c0a88179029e 0x5402d80650316 0xd413780050006) (w 0x12ac010406f8012 0x1d63e580738b86 0x2d42029c10700a5 0x36042e1880500ce))))) (q (q (q (q (w 0x14c2558021184e 0x1414f850f0696 0x194001818b00ea 0xd402d826f002a) (w 0x19c40240538012 0x309c6c081a50b86 0x40c07f80c50042 0xa7c03a805300de)) (q (w 0xc00280650316 0xd4137805b002a 0x73c3ac40358012 0x14e00180050f76) (w 0x16e00280730fc5 0x84418d803105c5 0x19e0018109003a 0x2454007826f10a5))) (q (q (w 0x170c3f187cb0f1e 0x267c01082e916a2 0x140dc83ab03d6 0x3e0048015006a) (w 0x1f8c37e8d270e31 0x21a400187e70fae 0x10c4151406f800a 0xc3df87cb0df6)) (q (w 0x19e03382e880f3 0x209c6fd885304de 0x21a403c807b007e 0x1c2c2188035000a) (w 0x540398805001e 0x2e4a00ac0030012 0xed400f8537040e 0x240c49985b7168e)))) (q (q (q (w 0x32a445d866d0ce6 0x144348015122a 0x3c385807b00de 0xc0048073100a) (w 0x240398855006a 0x140c581508013 0x12c41c18220801f 0xf43f24015895e)) (q (w 0x2200fc0050fb6 0x2201ac00509fa 0xad401a403d80da 0x64201ac009000a) (w 0xd601a8009000a 0xe7415281ad00b9 0x226c13c819f02a6 0x1760028561030e))) (q (q (w 0x87425783690171 0x13e405e406f8b9a 0x1bc16d82b306d2 0x1e940438997008e) (w 0x226c1d580151832 0x1adc179824280df 0x1340f5814e80f3 0x1e40d2817f0306)) (q (w 0x5401e806f0b92 0x61c01a805d0756 0x300c0c140158012 0x289c09b87a5020a) (w 0xf0c230838f0802 0x1be1be8bd30266 0x82a03ccded0fcd 0xb0c0d483390ab2)))))) (q (q (q (q (q (w 0x10940c5801f05aa 0x21a4037830106fa 0x61c03c803d00ca 0xd402e8003007e) (w 0x9bc00280150012 0x67438f4035807a 0x1400a80351bd2 0x1400040098012)) (q (w 0x28416640018006 0x8c1c880dc802b 0x1c08d81e902c2 0x8413784a70142) (w 0x1f743f185c30b7e 0x2400180050fae 0x52011c4ab0002 0x5601182e90316))) (q (q (w 0x400285850fc5 0x189c2658d6a8047 0x1fac01180530fb6 0x1f8c3ee85bf0316) (w 0x600280150002 0xd617480238956 0x62c3858b291b01 0x19b43e580350756)) (q (w 0x201439582250c4e 0xc00085c30fc6 0x140118021002a 0x7b411382488003) (w 0xd400088b1001e 0x542e1872b0f96 0xb32000c0230042 0x8c01a80010316)))) (q (q (q (w 0x240c06a89c08003 0xc14181829707de 0x2ae411f86b30d52 0x8bc19c850107ee) (w 0x2f0408d875f02ae 0x284397821f005a 0x16fc137818b094e 0x1d8c3a887570af2)) (q (w 0xc3ad80050eb2 0x400487170ece 0x3c2558760801f 0x41a4400f8002) (w 0xce414188e8802b 0xa042ab83c08047 0x2ca454385ef0dea 0x1acc35586770dca))) (q (q (w 0x9341828023048a 0x2f0419c87630ea2 0x129c3b780150ebe 0x1d5c3b085bf0316) (w 0xc3ad80050eb2 0x400787170ece 0x46b084ab0012 0x6241d684fc8003)) (q (w 0x240028001030e 0x3e0c08de88003 0x560008c0b005d 0xf0c22f85cb1165) (w 0x4c595811f0596 0x4d45058473062a 0x9c101896d066e 0x1a400184950212))))) (q (q (q (q (w 0x6c400481a1009e 0x561748001002a 0xc0558109024d 0x8e00a800103f6) (w 0x50c0c2813b00cd 0x540558023020a 0x88a00ac0010006 0x424013896d01ca)) (q (w 0xba40278003000a 0x560258001002a 0x50c4ba84c1115d 0x42400e812705c6) (w 0x5400182e900ce 0x132c09840158002 0x1f343e986fb07a2 0x4b441b401d8f86))) (q (q (w 0x8e3ff883d0e0a 0x20bc0608c4b0575 0x45415340278e9e 0x129c0b281850236) (w 0x170c01083870212 0x28400387e30fb6 0x9bc3f280030fae 0x1400480150002)) (q (w 0xb600a80a0800f 0x143ee8007003e 0x402e801504de 0x5dc5048050800f) (w 0x5401c8000803f 0x400a803a805f 0xb7c00b8178806b 0xe61408301045e)))) (q (q (q (w 0x9bc0c583cd0039 0x54000802d00ba 0x2e7400187bf0f8a 0xf600a818a8077) (w 0xce4126803911d1 0x35bc6c088350996 0x62c01085c30f96 0x87c003805d006a)) (q (w 0x54000826f005a 0xe601d80358012 0x1ff437f828b1521 0xd401e815d00ba) (w 0x54000826f005a 0xee00380390006 0x45415f80c3115d 0xf44094822b19d6))) (q (q (w 0x424692870d0e06 0x34bc386403f8672 0xfe01f82271052 0x54137815d0076) (w 0xf401c800700ba 0x41e6802d0006 0x9bc1e68023006a 0xe4003805d002a)) (q (w 0x40018035007a 0x349400f870a8047 0x170c1138339100a 0x8c0108c271b02) (w 0x1c02e801504de 0xd4055803d0072 0x4200fc0010006 0xba00bc01703fa))))))) (q (q (q (q (q (q (w 0x264a011c015070e 0x360c02f808301fe 0x842e188050f96 0x1c02e80030046) (w 0x7c01e8151126a 0xb410f8017000a 0x24000801504de 0x119408a89d88047)) (q (w 0x945c7896d115e 0x1743df87c3003a 0xb401e80d1126a 0xe1c001826f003e) (w 0x8c0008109002a 0x201c0948af8803b 0xbe39f880d0ffa 0x2ec10c820f05f9))) (q (q (w 0xf14457804706fe 0x945c7839111f2 0x740178027007e 0x17408484a7070e) (w 0x8c068821f000e 0x7c016803d0006 0x2400a800104de 0x201409787ca800f)) (q (w 0x309c6c088b10b86 0xc00380211ade 0x7c01e801504de 0x5e2003c023005a) (w 0x1d4003401d85be 0x8602d8006803f 0x20146c184d31c19 0x35bc61388b10cda)))) (q (q (q (w 0x6840a8837300e6 0x5c00e8301000a 0x12ac001826f043e 0x7c003818b02b6) (w 0x2400a80a10042 0x61c00740178002 0x1c0d08021002e 0x1d1a007c0010012)) (q (w 0x20144138853025e 0xc0ad801f00e6 0xf400a800f04de 0x400381a1005a) (w 0xe2ea80018012 0x2003c5df0001 0x53400040098656 0x560a48000801f))) (q (q (w 0x200bc1390001 0xcbc000401d828a 0x862f08000803f 0x2011c24f0001) (w 0xc9c00040258226 0xb61188000804f 0x2017c3530001 0xdc400040358246)) (q (w 0xee62880008073 0x201ec0490001 0x3f4000403f83b2 0x1262038000808f) (w 0x2027c25f0001 0x8d400040198032 0xa6014800080a3 0x2029c2710001))))) (q (q (q (q (w 0x23c4000405b81da 0x66c9800080bb 0x17e188808f009d 0xc3c55e834512e9) (w 0x3ec01c40658016 0xa601483fd00ca 0x15400f81b705d5 0x45c05a8039004a)) (q (w 0x3402f8097007a 0xa1c6038374804b 0x14c01a803b0502 0x3418583370f4a) (w 0x143f1800310b2 0xe604b803c806b 0xe438582950471 0x1f8c26580351936))) (q (q (w 0x16fc63d882710b2 0x1c02f800505d2 0xe2a01ac0490006 0x9600281a7004a) (w 0xe61c984410595 0x2741aa84411645 0xe464d403b8cfe 0xea01cc33706aa)) (q (w 0xba42df8039001a 0x1c012805f006a 0x12da012c0e90042 0x1aa427888d90b36) (w 0x132c6048ba506de 0x209c42c87e307a2 0xc2df82ef18f6 0x9401080050092)))) (q (q (q (w 0x6fc2044035800e 0x4c22a856d00d6 0xfb433f833706aa 0xb14385824700a2) (w 0xa43b3882710b2 0xba42df82ef18f6 0x17c01080350006 0x1b40748025000e)) (q (w 0xba401140138046 0x4e009805b004b 0x92014c3dd05a1 0x9b2009c0130956) (w 0x10440204025881e 0x91411e40358c62 0xe60de8283050a 0xee1bb8a4906e9))) (q (q (w 0xe633686a90071 0xe240fb822904d9 0x9201ec0f70c86 0xa14565863703ee) (w 0x941818ac6804b 0xf40de86b30cee 0x340c06480f7050a 0x21401c862702e6)) (q (w 0xea012c0391102 0x1acc0de80430cda 0x20d43958025006a 0x16fc3c7883f10b2) (w 0xbbc003808518f6 0x4c001804b0112 0x367441a40259752 0x216433a88c90956)))))) (q (q (q (q (w 0xb9c0f18124806b 0xd444c8301009e 0x209c044800310aa 0x4c01f867f00c2) (w 0xba4012800d0b7e 0xe62278968806b 0x124c02c80290391 0xf143a3802700c6)) (q (w 0xf2c0798115023a 0xe4385828b1666 0xb40308827000a 0xa6006803f0cfe) (w 0x9c24984ab0391 0x3cc08e83c50e8e 0x1c2c1458b330796 0xa402680450116))) (q (q (w 0xc441858c9b006e 0x18441380050602 0x34009803f0cfe 0x4940f18324804f) (w 0x1c2a014c04f0332 0xdc03880770072 0xc4418580271936 0x12b401a80030052)) (q (w 0x224174803f0cfe 0x9400680130b7e 0x6a012c06d1752 0x10b401f88af0066) (w 0xba46a687e3106a 0x9400985bf05de 0x20d419680468037 0xbbc1748d4d0fc6)))) (q (q (q (w 0x17042df88cf11f2 0x3c00b801d126a 0x4c001801b002a 0xfc5c44017804a) (w 0x34009810913ce 0x6e012801705d2 0x745c485c1118d 0x5c006801b002a)) (q (w 0xc6a006c06d004a 0x84417440178212 0x6e08281850056 0x94009803f002d) (w 0x6a00bc2e90042 0x9401080170016 0x5e48780248017 0x7c008802f0395))) (q (q (w 0x15c1858311089e 0x272c1dd80290826 0x17404d80030032 0x940098109002e) (w 0xe0058007001a 0xc4f380010789 0x94400580250026 0xbfa000c0250016)) (w 0x3c10880310012 0x42400e80151712 0x141748001004a 0x230096))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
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
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h59 h76 h91 h95 h97 h108 h111 h115 h124 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4106,(R u1 Z9 1),(R u1 Z9 1)⟩,Z970,(R u98 Z1944 98),Z3325⟩,⟨Z317,Z1182,(R Z2115 u97 97),Z3639⟩,⟨Z551,Z1394,(R (R Z2459 u47 47) u64 64),Z3907⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1656 u95 95) u128 128),(R (R Z2884 u55 55) u64 64),Z3996⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4124,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1027,(R (R Z2009 u111 111) u119 119),Z3446⟩,⟨Z344,Z1214,(R u108 Z2205 108),Z3738⟩,⟨Z628,(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2587 82) 98),(R Z3928 u76 76)⟩,⟨Z790,Z1753,(R u125 Z2945 125),Z4016⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4142 u115 115),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1077 18),Z2040,Z3505⟩,⟨Z405,Z1254,(R u125 Z2321 125),Z3808⟩,⟨Z652,Z1513,Z2700,Z3950⟩,⟨Z819,(R u98 Z1829 98),(R u63 (R u59 Z3030 59) 63),Z4054⟩⟩,⟨⟨⟨Z277,Z4162,Z277,Z277⟩,Z1126,Z2060,Z3591⟩,⟨(R u65 Z447 65),(R u18 Z1305 18),Z2356,Z3868⟩,⟨Z713,Z1545,Z2779,Z3972⟩,⟨(R u82 Z906 82),Z1892,(R u127 (R u125 Z3166 125) 127),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4110,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z981 18),Z1955,Z3335⟩,⟨Z329,Z1189,(R u98 Z2148 98),Z3670⟩,⟨(R u91 Z557 91),(R u91 Z1421 91),(R u108 Z2474 108),Z3911⟩,⟨Z778,(R u34 (R u1 Z1668 1) 34),(R (R Z2907 u119 119) u128 128),Z4000⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4128,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1039,Z2016,Z3462⟩,⟨Z348,Z1218,(R u108 Z2254 108),Z3758⟩,⟨Z633,(R u125 Z1491 125),(R u59 Z2608 59),(R Z3933 u76 76)⟩,⟨Z794,Z1777,(R Z2962 u123 123),Z4023⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4146,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1087 18),Z2044,Z3539⟩,⟨(R u1 Z417 1),(R u91 Z1265 91),Z2331,Z3823⟩,⟨Z658,Z1527,(R (R Z2721 u55 55) u61 61),Z3956⟩,⟨(R Z828 u76 76),(R u108 (R u98 Z1839 98) 108),(R u124 (R u108 Z3113 108) 124),Z4058⟩⟩,⟨⟨Z288,(R (R Z1153 u31 31) u55 55),Z2071,Z3602⟩,⟨Z460,(R u82 Z1323 82),Z2364,Z3877⟩,⟨Z721,Z1550,Z2793,Z3976⟩,⟨(R u82 Z912 82),(R Z1901 u97 97),(R (R Z3198 u61 61) u64 64),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4115,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1000 82),(R (R Z1983 u47 47) u55 55),Z3351⟩,⟨Z333,Z1197,(R u98 Z2160 98),Z3686⟩,⟨(R Z588 u44 44),(R u124 (R u91 Z1429 91) 124),(R (R Z2538 u97 97) u115 115),Z3915⟩,⟨Z782,(R u98 Z1737 98),Z2912,(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4133,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1057,Z2021,Z3467⟩,⟨Z388,Z1225,(R u124 (R u108 Z2266 108) 124),Z3763⟩,⟨Z639,Z1500,Z2647,(R Z3937 u76 76)⟩,⟨Z805,(R (R Z1796 u97 97) u115 115),(R u124 Z2992 124),(R Z4028 u115 115)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4152,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1108 82),Z2051,Z3546⟩,⟨(R u1 Z424 1),Z1286,Z2337,Z3830⟩,⟨Z670,Z1532,(R u125 Z2735 125),Z3961⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,(R u127 (R u125 Z3152 125) 127),Z4062⟩⟩,⟨⟨Z300,Z1158,Z2093,Z3616⟩,⟨(R (R Z509 u66 66) u76 76),Z1337,Z2375,(R Z3895 u76 76)⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2801,Z3982⟩,⟨Z924,(R u34 Z1910 34),(R u125 Z3210 125),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4119,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1010 82),Z1997,Z3432⟩,⟨Z340,Z1210,(R u59 Z2190 59),Z3706⟩,⟨Z620,Z1455,(R u34 (R u18 Z2561 18) 34),(R Z3921 u76 76)⟩,⟨Z786,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2922,Z4010⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4137,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1071,Z2029,Z3495⟩,⟨Z401,Z1229,(R (R Z2299 u47 47) u61 61),Z3794⟩,⟨Z647,Z1504,(R u124 Z2690 124),Z3943⟩,⟨Z812,(R u34 Z1811 34),(R u124 Z3004 124),Z4033⟩⟩,⟨⟨⟨Z244,(R Z4157 u115 115),Z244,Z244⟩,(R u82 Z1115 82),Z2055,Z3560⟩,⟨(R u65 Z440 65),(R u18 Z1296 18),Z2343,Z3854⟩,⟨Z695,Z1539,Z2755,Z3966⟩,⟨(R u82 (R u65 Z866 65) 82),Z1880,(R u127 (R u125 Z3162 125) 127),Z4068⟩⟩,⟨⟨Z309,(R (R Z1177 u95 95) u119 119),Z2103,Z3620⟩,⟨Z519,(R (R (R u91 Z1390 91) u95 95) u123 123),Z2380,Z3900⟩,⟨Z751,(R Z1632 u64 64),Z2859,Z3988⟩,⟨(R u91 Z948 91),(R u98 Z1937 98),Z3318,Z4101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4107,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u18 Z971 18),(R u98 Z1948 98),Z3327⟩,⟨Z318,Z1184,Z2117,Z3641⟩,⟨(R u91 Z554 91),Z1406,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3908⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1657 u95 95) u128 128),Z2898,Z3997⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4125,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1032,(R (R Z2010 u111 111) u119 119),Z3452⟩,⟨Z345,Z1215,(R (R Z2222 u111 111) u123 123),Z3739⟩,⟨Z630,(R (R Z1473 u31 31) u61 61),(R u59 Z2596 59),(R Z3929 u76 76)⟩,⟨Z791,Z1763,Z2948,Z4018⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4143,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1081 18),Z2041,Z3506⟩,⟨Z406,(R Z1259 u27 27),(R Z2324 u111 111),Z3809⟩,⟨Z653,Z1515,Z2707,Z3951⟩,⟨Z823,(R u108 (R u98 Z1836 98) 108),(R u63 (R u59 Z3035 59) 63),Z4055⟩⟩,⟨⟨⟨Z281,Z4164,Z281,Z281⟩,Z1129,Z2063,Z3594⟩,⟨(R u65 Z449 65),(R u82 Z1316 82),Z2357,Z3873⟩,⟨Z718,Z1546,Z2781,Z3973⟩,⟨(R u82 Z907 82),Z1893,(R u125 Z3175 125),(R Z4073 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4111,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z997 82),Z1958,Z3337⟩,⟨Z330,Z1190,(R u108 (R u98 Z2154 98) 108),Z3680⟩,⟨(R u91 Z558 91),(R u124 (R u91 Z1424 91) 124),(R u108 Z2479 108),(R Z3912 u115 115)⟩,⟨Z779,(R u34 (R Z1729 u2 2) 34),(R (R Z2909 u119 119) u128 128),Z4003⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4129,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1051,Z2018,Z3463⟩,⟨Z349,Z1222,(R u124 (R u108 Z2255 108) 124),Z3759⟩,⟨Z634,(R u125 Z1492 125),(R u59 Z2609 59),(R (R Z3934 u76 76) u115 115)⟩,⟨Z795,Z1779,Z2965,Z4024⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4147,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1094 18),Z2045,Z3540⟩,⟨(R u1 Z420 1),(R u91 Z1273 91),Z2332,Z3826⟩,⟨Z659,Z1528,(R (R Z2722 u55 55) u61 61),Z3957⟩,⟨(R Z829 u76 76),(R u108 (R u98 Z1840 98) 108),(R u124 (R u108 Z3117 108) 124),(R Z4059 u115 115)⟩⟩,⟨⟨Z289,(R (R Z1154 u31 31) u55 55),Z2077,Z3613⟩,⟨Z463,(R u82 Z1325 82),Z2368,Z3878⟩,⟨Z722,Z1551,Z2794,Z3977⟩,⟨(R u82 Z914 82),(R Z1903 u97 97),(R (R Z3199 u61 61) u64 64),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4116,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1007 82),(R (R Z1984 u47 47) u55 55),Z3352⟩,⟨Z334,Z1200,(R u98 Z2161 98),Z3688⟩,⟨(R Z591 u44 44),(R u124 Z1433 124),(R u34 (R u18 Z2551 18) 34),Z3917⟩,⟨Z783,(R u98 Z1739 98),(R u59 Z2914 59),Z4007⟩⟩,⟨⟨⟨Z139,Z4134,Z139,Z139⟩,Z1063,Z2025,Z3488⟩,⟨Z398,Z1226,(R u108 (R Z2271 u76 76) 108),Z3764⟩,⟨Z643,Z1501,Z2653,(R Z3939 u76 76)⟩,⟨Z806,Z1799,(R u124 Z2994 124),Z4029⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4153 u115 115),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1109 82),Z2052,Z3553⟩,⟨(R u1 Z426 1),Z1288,Z2339,Z3831⟩,⟨Z671,Z1534,Z2736,Z3962⟩,⟨(R u82 (R u65 Z859 65) 82),Z1874,(R u127 (R u125 Z3153 125) 127),Z4064⟩⟩,⟨⟨Z304,Z1161,Z2094,Z3617⟩,⟨Z512,(R u91 Z1370 91),Z2376,Z3896⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),Z2802,Z3985⟩,⟨Z936,(R u34 Z1916 34),Z3221,(R Z4091 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4120,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1011 82),(R (R Z2005 u111 111) u119 119),Z3434⟩,⟨Z341,Z1211,(R (R Z2192 u44 44) u47 47),Z3719⟩,⟨Z621,(R Z1468 u31 31),(R u98 (R u82 Z2577 82) 98),(R Z3922 u76 76)⟩,⟨Z787,Z1746,(R u59 Z2926 59),Z4011⟩⟩,⟨⟨⟨Z194,Z4138,Z194,Z194⟩,Z1072,Z2030,Z3496⟩,⟨Z402,Z1231,(R (R Z2300 u47 47) u61 61),Z3801⟩,⟨Z648,Z1507,(R u124 Z2691 124),Z3945⟩,⟨Z813,(R u98 Z1826 98),(R u124 Z3007 124),Z4050⟩⟩,⟨⟨⟨Z247,Z4158,Z247,Z247⟩,(R u82 Z1119 82),Z2056,Z3561⟩,⟨(R u65 Z441 65),(R u18 Z1297 18),Z2344,Z3857⟩,⟨Z701,Z1540,Z2756,Z3969⟩,⟨(R u18 Z891 18),Z1881,(R u127 (R u125 Z3163 125) 127),Z4069⟩⟩,⟨⟨Z310,(R (R Z1179 u95 95) u119 119),Z2106,Z3632⟩,⟨Z525,(R (R u91 Z1391 91) u123 123),Z2435,Z3902⟩,⟨Z752,Z1646,(R (R Z2880 u55 55) u64 64),Z3991⟩,⟨(R u91 Z951 91),(R u98 Z1938 98),Z3319,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4108 u115 115),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z972 18),(R u98 Z1949 98),Z3328⟩,⟨Z320,Z1187,(R u34 Z2125 34),Z3644⟩,⟨(R u91 Z555 91),Z1411,(R (R Z2461 u44 44) u64 64),Z3909⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),Z2904,Z3998⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4126,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1037,Z2011,Z3458⟩,⟨Z346,Z1216,(R u108 Z2250 108),Z3741⟩,⟨Z631,Z1478,(R u59 Z2602 59),(R Z3930 u76 76)⟩,⟨Z792,Z1765,(R u125 Z2956 125),Z4019⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4144,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1082 18),Z2042,Z3536⟩,⟨(R u1 Z411 1),(R u91 Z1262 91),Z2329,Z3813⟩,⟨Z656,Z1516,Z2710,Z3952⟩,⟨(R Z825 u76 76),(R u98 Z1837 98),(R (R u59 (R Z3042 u27 27) 59) u60 60),Z4056⟩⟩,⟨⟨⟨Z282,Z4166,Z282,Z282⟩,Z1132,Z2064,Z3595⟩,⟨(R u65 Z450 65),(R u82 Z1319 82),Z2359,Z3874⟩,⟨Z719,Z1548,Z2782,Z3974⟩,⟨(R u82 Z909 82),Z1894,Z3177,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4113,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z998 82),(R (R Z1979 u47 47) u55 55),Z3339⟩,⟨Z331,Z1191,(R u108 (R u98 Z2157 98) 108),Z3682⟩,⟨(R Z560 u76 76),(R u91 Z1425 91),(R (R Z2485 u111 111) u128 128),Z3913⟩,⟨Z780,(R u98 Z1735 98),(R (R Z2910 u119 119) u128 128),Z4004⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4130,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1052,Z2019,Z3464⟩,⟨Z353,Z1223,(R u124 (R u108 Z2257 108) 124),Z3761⟩,⟨Z637,(R u125 Z1493 125),(R u59 Z2614 59),(R Z3935 u76 76)⟩,⟨Z796,Z1790,Z2972,Z4025⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4148,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1103 82),Z2046,Z3542⟩,⟨(R u1 Z421 1),(R u91 Z1274 91),Z2333,Z3827⟩,⟨Z660,Z1529,(R (R Z2724 u55 55) u61 61),Z3958⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1841 98),(R (R u124 (R Z3119 u123 123) 124) u128 128),Z4060⟩⟩,⟨⟨Z293,(R (R Z1155 u31 31) u55 55),Z2088,Z3614⟩,⟨Z475,(R u82 Z1331 82),Z2370,Z3879⟩,⟨Z723,Z1606,Z2795,Z3978⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1904 u97 97),(R (R Z3200 u61 61) u64 64),Z4081⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4117,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1008 82),Z1988,Z3357⟩,⟨Z335,Z1202,Z2170,Z3697⟩,⟨Z618,(R u124 Z1438 124),(R u34 (R u18 Z2557 18) 34),(R Z3918 u76 76)⟩,⟨Z784,(R u98 Z1740 98),(R u59 Z2915 59),Z4008⟩⟩,⟨⟨⟨(R Z164 u2 2),(R Z4135 u115 115),(R Z164 u2 2),(R Z164 u2 2)⟩,Z1064,Z2026,Z3489⟩,⟨Z399,Z1227,Z2276,Z3784⟩,⟨Z645,Z1502,Z2654,Z3940⟩,⟨Z807,(R u34 Z1802 34),(R u124 Z2995 124),Z4030⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4154 u115 115),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1113 82),Z2053,Z3555⟩,⟨(R u65 Z434 65),(R u18 Z1290 18),Z2341,Z3832⟩,⟨Z681,Z1535,(R Z2749 u119 119),Z3963⟩,⟨(R u82 (R u65 Z862 65) 82),Z1875,(R u127 (R u125 Z3154 125) 127),Z4065⟩⟩,⟨⟨Z307,Z1167,Z2100,Z3618⟩,⟨Z513,(R u91 Z1381 91),Z2378,Z3897⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),Z2804,Z3986⟩,⟨(R Z938 u27 27),(R u98 Z1932 98),(R Z3229 u128 128),Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4121,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1012 82),(R Z2006 u111 111),Z3439⟩,⟨Z342,Z1212,(R u108 Z2198 108),Z3733⟩,⟨Z622,(R (R Z1469 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),(R Z3924 u76 76)⟩,⟨Z788,Z1751,(R u59 Z2927 59),Z4012⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4140,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1074,Z2031,Z3498⟩,⟨Z403,Z1234,(R (R Z2302 u47 47) u61 61),Z3803⟩,⟨Z650,Z1509,(R u124 Z2693 124),Z3946⟩,⟨Z817,(R u108 (R u98 Z1827 98) 108),Z3016,Z4051⟩⟩,⟨⟨⟨Z275,Z4159,Z275,Z275⟩,(R u82 Z1120 82),Z2057,Z3582⟩,⟨(R u65 Z443 65),(R u18 Z1299 18),Z2345,Z3861⟩,⟨Z710,Z1541,Z2757,Z3970⟩,⟨(R u18 (R Z900 u2 2) 18),Z1882,(R u127 (R u125 Z3164 125) 127),Z4070⟩⟩,⟨⟨Z314,(R (R Z1180 u95 95) u119 119),(R Z2112 u97 97),Z3633⟩,⟨(R Z536 u27 27),(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3903⟩,⟨Z755,(R (R Z1654 u95 95) u128 128),(R (R Z2881 u55 55) u64 64),Z3994⟩,⟨(R u91 Z960 91),(R u98 Z1942 98),Z3321,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4109,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z974 18),(R u98 Z1950 98),Z3331⟩,⟨Z328,Z1188,(R u108 (R u98 Z2145 98) 108),Z3661⟩,⟨Z556,(R (R Z1418 u27 27) u60 60),(R u108 Z2472 108),Z3910⟩,⟨Z777,(R u34 (R u1 Z1666 1) 34),(R (R Z2906 u119 119) u128 128),Z3999⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4127 u115 115),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1038,Z2013,Z3460⟩,⟨Z347,Z1217,(R u124 (R u108 Z2252 108) 124),Z3756⟩,⟨Z632,(R u125 Z1480 125),(R u59 Z2603 59),(R Z3931 u76 76)⟩,⟨Z793,Z1768,(R u125 Z2957 125),Z4022⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4145,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1083 18),Z2043,Z3538⟩,⟨(R u1 Z414 1),(R u91 Z1264 91),Z2330,Z3817⟩,⟨Z657,Z1525,Z2719,(R Z3955 u115 115)⟩,⟨(R Z826 u76 76),(R u98 Z1838 98),(R u124 (R u108 Z3111 108) 124),Z4057⟩⟩,⟨⟨Z287,(R (R Z1151 u31 31) u55 55),Z2065,Z3596⟩,⟨(R u65 Z452 65),(R u82 Z1322 82),Z2362,Z3875⟩,⟨Z720,Z1549,Z2783,(R Z3975 u115 115)⟩,⟨(R u82 Z910 82),(R Z1900 u97 97),Z3197,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4114,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z999 82),(R (R Z1982 u47 47) u55 55),Z3341⟩,⟨Z332,Z1192,(R u108 (R u98 Z2158 98) 108),Z3684⟩,⟨(R Z587 u44 44),(R u124 (R u91 Z1427 91) 124),(R (R Z2537 u97 97) u115 115),Z3914⟩,⟨Z781,(R u98 Z1736 98),(R Z2911 u128 128),(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4132,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1053,Z2020,Z3465⟩,⟨Z381,Z1224,(R u124 (R u108 Z2261 108) 124),Z3762⟩,⟨Z638,(R Z1494 u95 95),(R Z2617 u55 55),(R Z3936 u76 76)⟩,⟨Z797,(R (R Z1795 u97 97) u115 115),(R Z2989 u60 60),Z4027⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4151,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1107 82),Z2047,Z3543⟩,⟨(R u1 Z423 1),(R u91 Z1277 91),Z2335,Z3829⟩,⟨Z669,Z1530,(R (R Z2726 u55 55) u61 61),Z3960⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,(R u127 (R u125 Z3151 125) 127),Z4061⟩⟩,⟨⟨(R Z296 u66 66),Z1156,Z2091,Z3615⟩,⟨Z491,(R u82 Z1332 82),Z2374,Z3881⟩,⟨Z724,Z1620,Z2799,Z3980⟩,⟨Z917,Z1905,(R (R Z3201 u61 61) u64 64),Z4083⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4118 u115 115),Z88,Z88⟩,(R u82 Z1009 82),Z1991,Z3427⟩,⟨Z336,Z1205,(R u59 Z2186 59),Z3703⟩,⟨Z619,Z1447,(R u34 (R u18 Z2560 18) 34),(R Z3919 u76 76)⟩,⟨Z785,(R u98 Z1742 98),(R u59 Z2916 59),Z4009⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4136,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1065,Z2028,Z3493⟩,⟨Z400,Z1228,(R (R Z2297 u47 47) u61 61),Z3793⟩,⟨Z646,Z1503,(R Z2671 u60 60),Z3942⟩,⟨Z811,(R u34 Z1803 34),(R u124 Z3003 124),Z4031⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4155 u115 115),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1114 82),Z2054,Z3559⟩,⟨(R u65 Z437 65),(R u18 Z1293 18),Z2342,Z3849⟩,⟨Z694,Z1538,Z2753,Z3965⟩,⟨(R u82 (R u65 Z864 65) 82),Z1877,(R u127 (R u125 Z3161 125) 127),Z4067⟩⟩,⟨⟨Z308,(R Z1176 u95 95),Z2102,Z3619⟩,⟨Z517,(R (R (R u91 Z1389 91) u95 95) u123 123),Z2379,Z3899⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),Z2805,Z3987⟩,⟨(R Z941 u27 27),(R u98 Z1936 98),Z3317,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4123,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1023,(R (R Z2008 u111 111) u119 119),Z3445⟩,⟨Z343,Z1213,(R u108 Z2200 108),Z3735⟩,⟨Z625,(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),(R Z3925 u76 76)⟩,⟨Z789,Z1752,(R u59 Z2928 59),Z4015⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4141 u115 115),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1076,Z2039,Z3500⟩,⟨Z404,Z1235,(R u125 Z2308 125),Z3806⟩,⟨Z651,Z1510,(R Z2696 u115 115),Z3949⟩,⟨Z818,(R u98 Z1828 98),(R u63 (R u59 Z3029 59) 63),Z4053⟩⟩,⟨⟨⟨Z276,Z4161,Z276,Z276⟩,(R u82 Z1121 82),Z2059,Z3589⟩,⟨(R u65 Z446 65),(R u18 Z1303 18),Z2348,Z3866⟩,⟨Z711,Z1542,Z2762,Z3971⟩,⟨(R u82 Z903 82),Z1887,(R u127 (R u125 Z3165 125) 127),Z4071⟩⟩,⟨⟨Z315,(R (R Z1181 u95 95) u119 119),(R Z2114 u97 97),Z3635⟩,⟨(R u91 Z550 91),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3906⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1655 u95 95) u128 128),(R (R Z2883 u55 55) u64 64),Z3995⟩,⟨(R Z966 u115 115),(R u98 Z1943 98),Z3323,Z4105⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
