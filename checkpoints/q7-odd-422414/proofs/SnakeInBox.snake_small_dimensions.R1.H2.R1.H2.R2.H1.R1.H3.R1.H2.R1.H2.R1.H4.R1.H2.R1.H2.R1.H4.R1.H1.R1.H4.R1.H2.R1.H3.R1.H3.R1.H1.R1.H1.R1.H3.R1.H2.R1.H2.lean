import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1245208) (lf 155655) (lf 155655)) (lf 123705863905425) (lf 50033081294923) (lf 129207784521898)) (node (node (lf 25840603750411) (lf 128657491050586) (lf 25840603750411) (lf 25840603750411)) (lf 1053944578930204810) (lf 1080987069563076752) (lf 16712106168)) (node (lf 47832447000599) (lf 837769598330101906) (lf 53332287348761) (lf 3522863)) (node (lf 102815008776339) (lf 12685107379) (lf 53332555800609) (lf 3359079))) (node (node (node (lf 10134610055) (lf 100066161770526) (lf 10134610055) (lf 10134610055)) (lf 10847144912192706764806) (lf 120410416439435) (lf 62129722695729)) (node (lf 113811198713999) (lf 15906349229) (lf 133605361361107) (lf 8658034785)) (node (lf 118207768879239) (lf 16443187381) (lf 12765570287955624935450) (lf 3522875)) (node (lf 51131384569883) (lf 12685058205) (lf 16242262243) (lf 3309933))) (node (node (node (lf 1138699) (lf 113261912113206) (lf 1138699) (lf 1138699)) (lf 7046832169) (lf 1941709) (lf 134706483716307)) (node (lf 9731940489) (lf 62125695688745) (lf 6241853525) (lf 3383707)) (node (lf 48932092911641) (lf 12416639143) (lf 53332555767837) (lf 3359055)) (node (lf 17044242358287) (lf 1630279) (lf 66528037642343) (lf 3342709))) (node (node (node (lf 13624369291) (lf 136351925076026) (lf 13624369291) (lf 13624369291)) (lf 58827831877675) (lf 15101190345) (lf 16443662517)) (node (lf 12013756563) (lf 32439284441139) (lf 103366625961301253300994070) (lf 3244321)) (node (lf 32437673615379) (lf 136901614297257) (lf 123709890863261) (lf 3440987)) (node (lf 53328528793625) (lf 127007486173319) (lf 136904835670185) (lf 85771570872336)))) (node (node (node (node (lf 1204363) (lf 126454038577176) (lf 1204363) (lf 1204363)) (lf 1417385) (lf 58829174300683) (lf 1639370194860736556)) (node (node (lf 43432789794823) (lf 126458870415456) (lf 43432789794823) (lf 43432789794823)) (lf 4094009387) (lf 63228026200147) (lf 16443613405)) (node (lf 30238650327047) (lf 3825639475) (lf 66526963769429) (lf 3309875)) (node (lf 120409073901723) (lf 12550824091) (lf 12987084341976450695200) (lf 3506535))) (node (node (node (lf 13355901063) (lf 117658348077086) (lf 13355901063) (lf 13355901063)) (lf 127005875364007) (lf 981897982156300426) (lf 1657395039200706608)) (node (lf 96217938911367) (lf 26941189316623) (lf 120410953375891) (lf 3195139)) (node (lf 118208171532423) (lf 1499191) (lf 121510733373595) (lf 3350935)) (node (lf 103914386186389) (lf 1532079) (lf 1612345848116297798) (lf 3457393))) (node (node (node (lf 5033287691) (lf 126456051843126) (lf 5033287691) (lf 5033287691)) (lf 11342766217) (lf 43435743043599) (lf 134156727894194)) (node (lf 1204243) (lf 132503030849709) (lf 16443416787) (lf 3244303)) (node (lf 6789122479188201341064) (lf 100617327796375) (lf 123709890978005) (lf 3490127)) (node (lf 10551960965571011592206) (lf 56630687948871) (lf 66527500754985) (lf 3449251))) (node (node (node (lf 42333143965709) (lf 1835104) (lf 42333143965709) (lf 42333143965709)) (lf 58827831861259) (lf 15101190289) (lf 1117027414004367540)) (node (lf 86321931657363) (lf 32439284424723) (lf 118211661586583) (lf 3260709)) (node (lf 50031738740763) (lf 833265998702641304) (lf 8265136760400524181660) (lf 3293533)) (node (lf 53328528777233) (lf 1035945575462789254) (lf 1925227) (lf 1179664)))) (node (node (node (node (lf 1543626759) (lf 86871887822876) (lf 1543626759) (lf 1543626759)) (lf 1368103) (lf 12175328519691929477130) (lf 132507057873069)) (node (node (lf 81605370723237347941498886) (lf 128658296356966) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 7315365933) (lf 63227757748243) (lf 16376496316)) (node (lf 84023517546404981246148614) (lf 7852204085) (lf 66526963769369) (lf 3473719)) (node (lf 8043618172539944263826) (lf 33539064504349) (lf 1859683) (lf 3309929))) (node (node (node (lf 9740205152083657170950) (lf 128653464518686) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1035927981128999046) (lf 6241755211) (lf 16175145137)) (node (lf 7600842263877932630150) (lf 1360113478899384334) (lf 981902380739747986) (lf 3293443)) (node (lf 7895918115861830975622) (lf 30239992635415) (lf 120960977617050) (lf 3227973)) (node (lf 8117414157133615939732) (lf 1433759) (lf 128108608643271) (lf 3391859))) (node (node (node (lf 9597722763) (lf 1523770) (lf 9597722763) (lf 9597722763)) (lf 15637815465) (lf 12322848423038629232654) (lf 2007157)) (node (lf 3422773267) (lf 132503030833297) (lf 16443416725) (lf 3244315)) (node (lf 828750302635278472) (lf 66524279136309) (lf 14832853205) (lf 3342675)) (node (lf 10671579279) (lf 12027664488512367419398) (lf 132506789404873) (lf 3359103))) (node (node (node (lf 95118293049483) (lf 1982578) (lf 95118293049483) (lf 95118293049483)) (lf 129204361732267) (lf 16174915729) (lf 70926621024345)) (node (lf 810733705035423890) (lf 11289920813158069854226) (lf 118211594469526) (lf 3211559)) (node (lf 87421711769747) (lf 1531963) (lf 6510338079) (lf 3473761)) (node (lf 88521357631633) (lf 7047159881) (lf 1630362445917470762) (lf 126453501706256)))) (node (node (node (node (lf 4765048839) (lf 119857237147676) (lf 4765048839) (lf 4765048839)) (lf 30239724199943) (lf 129207314784459) (lf 16175177901)) (node (node (lf 87420906365063) (lf 131957099724906) (lf 87420906365063) (lf 87420906365063)) (lf 12685025453) (lf 12470512453668838203410) (lf 134156258083004)) (node (lf 87421443301511) (lf 12148170901) (lf 51133398212635) (lf 3309881)) (node (lf 1286173) (lf 12685107381) (lf 194621209395299) (lf 3457387))) (node (node (node (lf 110512261177481) (lf 1425454) (lf 110512261177481) (lf 110512261177481)) (lf 3825541159) (lf 14832738507) (lf 1666395641519816786)) (node (lf 26940249612303) (lf 11745452175) (lf 1744981) (lf 3449251)) (node (lf 7896026205551422750854) (lf 1396146124410372118) (lf 1810525) (lf 3211591)) (node (lf 1302559) (lf 1679561) (lf 127558852821158) (lf 3539315))) (node (node (node (lf 10403045515) (lf 123157785346106) (lf 10403045515) (lf 10403045515)) (lf 8560118009301034123400) (lf 113813011087502) (lf 16712114419)) (node (lf 14161191059) (lf 1080961229026328720) (lf 48934106587159) (lf 3473695)) (node (lf 50029859676187) (lf 11511308765289616048152) (lf 14832853149) (lf 3473751)) (node (lf 18144022470681) (lf 127008023060679) (lf 128108608430249) (lf 3473791))) (node (node (node (lf 1171471) (lf 123159664394326) (lf 1171471) (lf 1171471)) (lf 129204361715851) (lf 16175079569) (lf 13872528070709319761976)) (node (lf 17044108140563) (lf 133603213615283) (lf 66526426882133) (lf 3359023)) (node (lf 120407060603027) (lf 1414163272303001642) (lf 6376054863) (lf 3162467)) (node (lf 123705863954577) (lf 1908937) (lf 130307900137643) (lf 85772107743256))))) (node (node (node (node (node (lf 141838208024582) (lf 117657945423896) (lf 141838208024582) (lf 141838208024582)) (lf 725166411895472272) (lf 58829174317131) (lf 1941613)) (node (node (lf 43432789794827) (lf 131956025983066) (lf 43432789794827) (lf 43432789794827)) (lf 1053944579064422538) (lf 1728595) (lf 136905574121656)) (node (lf 30238650327059) (lf 1089971177462849682) (lf 66526426882121) (lf 3244337)) (node (lf 120407194820755) (lf 12685107371) (lf 12987084341976450695256) (lf 3408231))) (node (node (node (lf 11208351879) (lf 102265185058846) (lf 11208351879) (lf 11208351879)) (lf 127005338443943) (lf 129206509461643) (lf 1657395039200706664)) (node (lf 96217938911371) (lf 8707709976289488486540) (lf 120410819158163) (lf 8657969249)) (node (lf 118209782161559) (lf 12685058197) (lf 12765570287405265141786) (lf 3178813)) (node (lf 51131384602653) (lf 12684992669) (lf 1892455) (lf 3342701))) (node (node (node (lf 1812045835) (lf 117659958689846) (lf 1812045835) (lf 1812045835)) (lf 7046897705) (lf 1679501) (lf 134706483585203)) (node (lf 11879456905) (lf 62125695688721) (lf 7852466261) (lf 3211529)) (node (lf 88520954929301) (lf 12416639127) (lf 53332555702301) (lf 3408207)) (node (lf 10551960966121102983190) (lf 47834058006599) (lf 62129454243913) (lf 3252619))) (node (node (node (lf 13624500363) (lf 1687630) (lf 13624500363) (lf 13624500363)) (lf 32438747488267) (lf 16174932169) (lf 16712114389)) (node (lf 14161240211) (lf 63225610018867) (lf 12617996333166656897046) (lf 3178789)) (node (lf 50029859659795) (lf 136901614297241) (lf 15101304989) (lf 3490139)) (node (lf 53328528793617) (lf 127008023044231) (lf 1080992019110232232) (lf 86871082516496)))) (node (node (node (node (lf 9799024774) (lf 128653061865496) (lf 9799024774) (lf 9799024774)) (lf 1482921) (lf 58829979607051) (lf 1639371844329504812)) (node (node (lf 43433863536647) (lf 128657893703776) (lf 43433863536647) (lf 43433863536647)) (lf 7315234859) (lf 63227623530515) (lf 16443482301)) (node (lf 47830836371463) (lf 4094074931) (lf 53332287332377) (lf 3359031)) (node (lf 120409073868947) (lf 12550758555) (lf 12987084341976450662432) (lf 3539303))) (node (node (node (lf 13356032135) (lf 119857371365406) (lf 13356032135) (lf 13356032135)) (lf 127005875298439) (lf 1053955576194228362) (lf 1657395039200673840)) (node (lf 113810124955783) (lf 25841409253391) (lf 133605092909203) (lf 3227907)) (node (lf 118209782210711) (lf 31339772796967) (lf 120410684874907) (lf 3547567)) (node (lf 121508719730837) (lf 1532063) (lf 1612345848116297766) (lf 3482023))) (node (node (node (lf 2885902347) (lf 128655075131446) (lf 2885902347) (lf 2885902347)) (lf 15637749927) (lf 1504253957890457670) (lf 134156727763122)) (node (lf 1812127763) (lf 97318524493969) (lf 14295916693) (lf 3490065)) (node (lf 720660063086346376) (lf 12282290327) (lf 123709890977997) (lf 3539279)) (node (lf 10805829787) (lf 47834057990151) (lf 66528037642313) (lf 3187075))) (node (node (node (lf 9887797121271134789642) (lf 1884262) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 10994520702001000833034) (lf 16174932113) (lf 2039929)) (node (lf 117108257235091) (lf 63225878470707) (lf 14430126278) (lf 3309861)) (node (lf 50031738707987) (lf 1116994424628740264) (lf 6510338139) (lf 3318163)) (node (lf 53328528744465) (lf 1646665) (lf 59930565173323) (lf 113259361976336)))) (node (node (node (node (lf 2617368583) (lf 102265050841116) (lf 2617368583) (lf 2617368583)) (lf 30239724216359) (lf 120410416455883) (lf 15906726093)) (node (node (lf 87420906365067) (lf 131956831289446) (lf 87420906365067) (lf 87420906365067)) (lf 11879686315) (lf 63228026183699) (lf 16376365244)) (node (lf 87421443301523) (lf 7852236853) (lf 1794139) (lf 3506487)) (node (lf 8043618172539944263818) (lf 33539064438813) (lf 63229100089443) (lf 3342697))) (node (node (node (lf 84122371432583) (lf 131951999451166) (lf 84122371432583) (lf 84122371432583)) (lf 1035927981531652230) (lf 7315497035) (lf 132506990739632)) (node (lf 7600842271574581174410) (lf 1360112928808026126) (lf 1089988771796639890) (lf 3326211)) (node (lf 7896026205551489900690) (lf 1396146674501828646) (lf 120960977551514) (lf 3293509)) (node (lf 8117414157133615939724) (lf 102266796621982) (lf 128108608413863) (lf 3424627))) (node (node (node (lf 10403029131) (lf 113262180548666) (lf 10403029131) (lf 10403029131)) (lf 12416524425) (lf 13893198023) (lf 66528306159669)) (node (lf 5570256915) (lf 132503030800529) (lf 1098999269653364884) (lf 3359007)) (node (lf 828750302635262088) (lf 66524279136297) (lf 121510733455517) (lf 3359063)) (node (lf 10671546511) (lf 12027736546106405347334) (lf 132506789404841) (lf 3383707))) (node (node (node (lf 95118293082253) (lf 2031736) (lf 95118293082253) (lf 95118293082253)) (lf 102815948431499) (lf 16175079625) (lf 13872528070710125199448)) (node (lf 954862087250813074) (lf 11289920815357093109778) (lf 14430027926) (lf 3309863)) (node (lf 87421711769739) (lf 33539064487979) (lf 6376087639) (lf 3490145)) (node (lf 123705863954589) (lf 5973286921) (lf 1630362445917274154) (lf 128652524994576)))) (node (node (node (node (lf 10134560903) (lf 123155772080156) (lf 10134560903) (lf 10134560903)) (lf 56628540203047) (lf 120410282221707) (lf 1080994218401956012)) (node (node (lf 113809185431687) (lf 136355146301546) (lf 113809185431687) (lf 113809185431687)) (lf 11879686285) (lf 120410953392339) (lf 1056863)) (node (lf 100615985504407) (lf 16443154611) (lf 50033349713947) (lf 3391803)) (node (lf 33537319477275) (lf 103916399599773) (lf 133606435250403) (lf 3506539))) (node (node (node (lf 900812294115631238) (lf 123156980039726) (lf 900812294115631238) (lf 900812294115631238)) (lf 2751782921) (lf 15906480331) (lf 1666395641519816754)) (node (lf 10035244966473436872716) (lf 792729753094504590) (lf 5973385299) (lf 3482023)) (node (lf 1253401) (lf 12416639155) (lf 53332555817045) (lf 3342663)) (node (lf 18144022454295) (lf 1745097) (lf 127558852591782) (lf 3178869))) (node (node (node (lf 11476787339) (lf 126456320278586) (lf 11476787339) (lf 11476787339)) (lf 1400875) (lf 15101190349) (lf 136905641320661)) (node (lf 10403111059) (lf 1080961229026295952) (lf 48934106488855) (lf 3490079)) (node (lf 32437539397651) (lf 101717107974297) (lf 15101305045) (lf 3490135)) (node (lf 18144022470673) (lf 118210990497927) (lf 136905372803273) (lf 3506559))) (node (node (node (lf 25840603766799) (lf 136353804124246) (lf 25840603766799) (lf 25840603766799)) (lf 129205167022219) (lf 1080987069697327304) (lf 136905641238713)) (node (lf 17044108140551) (lf 133603213631667) (lf 48934106603545) (lf 3408175)) (node (lf 102814874558603) (lf 1414163272303001626) (lf 6376054815) (lf 3260771)) (node (lf 88521223381137) (lf 1646729) (lf 129758144512202) (lf 86871619387416))))) (node (node (node (node (node (lf 1138823) (lf 119856968712216) (lf 1138823) (lf 1138823)) (lf 1008894837821505680) (lf 58829979639883) (lf 62129722712141)) (node (node (lf 43433863536651) (lf 133055537627226) (lf 43433863536651) (lf 43433863536651)) (lf 1417261) (lf 50033618231379) (lf 16712007864)) (node (lf 47830836371475) (lf 1089973376486105234) (lf 48934106505241) (lf 3162419)) (node (lf 102815008776331) (lf 103916399648923) (lf 12986944728738600517664) (lf 3424615))) (node (node (node (lf 13355835527) (lf 1294366) (lf 13355835527) (lf 13355835527)) (lf 127005875314855) (lf 129207314768011) (lf 13577380161132188991536)) (node (lf 113810124955787) (lf 1433647) (lf 133604958691475) (lf 3162371)) (node (lf 118208171532435) (lf 16443220149) (lf 121510733439179) (lf 3244349)) (node (lf 103914654638235) (lf 851282596235411612) (lf 57731273482279) (lf 3285391))) (node (node (node (lf 1812062219) (lf 119858981978166) (lf 1812062219) (lf 1812062219)) (lf 11879653543) (lf 15906611405) (lf 133605898215603)) (node (lf 11879587985) (lf 11216124826914660876304) (lf 7852499029) (lf 3326221)) (node (lf 84122774184073) (lf 12282388647) (lf 12839352759550854397980) (lf 3440975)) (node (lf 10551960966121102983182) (lf 56630151028807) (lf 62129454243881) (lf 3375481))) (node (node (node (lf 7453250302387237781643) (lf 1753174) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 58827831894059) (lf 13893181585) (lf 16712114357)) (node (lf 14161436819) (lf 63225878454323) (lf 12617996333166656798742) (lf 3195173)) (node (lf 32437673615371) (lf 136901614280857) (lf 14832803997) (lf 3539291)) (node (lf 18143888220177) (lf 963883583378350214) (lf 1117020816129196200) (lf 100065222246416)))) (node (node (node (node (lf 1105927) (lf 133051108442136) (lf 1105927) (lf 1105927)) (lf 1482925) (lf 12175256455500821782538) (lf 16175177963)) (node (node (lf 43433863667727) (lf 131956428636256) (lf 43433863667727) (lf 43433863667727)) (lf 4094042157) (lf 63228026216531) (lf 15906611389)) (node (lf 47832447049751) (lf 7852171315) (lf 66526963769417) (lf 3408183)) (node (lf 120409073868939) (lf 846779546229620890) (lf 15101304993) (lf 3178857))) (node (node (node (lf 7305658333200028598407) (lf 123155906297886) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 819750800968704134) (lf 1053962173263995018) (lf 16175177961)) (node (lf 113811198697607) (lf 1360113478899417126) (lf 133605361344659) (lf 3260675)) (node (lf 118209782145159) (lf 31339772796951) (lf 120960977617098) (lf 3178821)) (node (lf 6936696433977169445004) (lf 1499311) (lf 1612345848116068390) (lf 3506545))) (node (node (node (lf 5033385995) (lf 131953610063926) (lf 5033385995) (lf 5033385995)) (lf 12416589993) (lf 1504253957890457614) (lf 1099011914909499570)) (node (lf 3422740499) (lf 132503030849705) (lf 16443482325) (lf 3522833)) (node (lf 828750302635278484) (lf 828762948696850582) (lf 15101305051) (lf 3162451)) (node (lf 10805829783) (lf 56630151012359) (lf 13282196226605859799080) (lf 3219847))) (node (node (node (lf 86321394720907) (lf 1917034) (lf 86321394720907) (lf 86321394720907)) (lf 10994736874783114616842) (lf 16175079629) (lf 70926621122649)) (node (lf 99516339658901) (lf 63225610002451) (lf 118211594469526) (lf 3326245)) (node (lf 50031738707979) (lf 1116994424628740248) (lf 6510338135) (lf 3375457)) (node (lf 10625473221738958618640) (lf 5973286983) (lf 59930564976683) (lf 119856431841296)))) (node (node (node (node (lf 4764852231) (lf 1277980) (lf 4764852231) (lf 4764852231)) (lf 56628003282983) (lf 129206509478091) (lf 15906726061)) (node (node (lf 96216999387275) (lf 133056342933606) (lf 96216999387275) (lf 96216999387275)) (lf 12684992683) (lf 12470404365078758055954) (lf 15839494332)) (node (lf 100615582834835) (lf 12416622771) (lf 51133398278219) (lf 3522871)) (node (lf 8043618171440365453450) (lf 1423171020843745308) (lf 194620672491619) (lf 3391851))) (node (node (node (lf 92919001391241) (lf 136350046027806) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 7315628109) (lf 1990771)) (node (lf 7600842271574581174406) (lf 11879702699) (lf 1089990970819895442) (lf 3350935)) (node (lf 7896026202252887867526) (lf 1396146674501828630) (lf 990912328639266970) (lf 3342661)) (node (lf 8117414155484147122316) (lf 630857) (lf 127008828350631) (lf 3473779))) (node (node (node (lf 11476770955) (lf 117660227125306) (lf 11476770955) (lf 11476770955)) (lf 15637881001) (lf 13893197967) (lf 1675403390463148084)) (node (lf 10403094675) (lf 797232803100295312) (lf 1761367) (lf 3408159)) (node (lf 1269787) (lf 66524279136281) (lf 14832853197) (lf 3408215)) (node (lf 720663361889681550) (lf 118211393167559) (lf 136904835915977) (lf 3408255))) (node (node (node (lf 112710479126669) (lf 123159127523406) (lf 112710479126669) (lf 112710479126669)) (lf 129205167038635) (lf 15101141137) (lf 13872528070710125199416)) (node (lf 954862087519248530) (lf 133602945179827) (lf 118211594469526) (lf 3244331)) (node (lf 120407194837147) (lf 33539064422427) (lf 6376087631) (lf 3514795)) (node (lf 88521357598865) (lf 1646791) (lf 1630361895557480490) (lf 131951059927056)))) (node (node (node (node (lf 11208302727) (lf 128653330300956) (lf 11208302727) (lf 11208302727)) (lf 56628003266567) (lf 129206375243915) (lf 1974385)) (node (lf 96217938927759) (lf 15906250925) (lf 133605092925651) (lf 25636634718)) (node (lf 118208171548823) (lf 12685090997) (lf 12765570287955625001034) (lf 3440955)) (node (lf 51129505521691) (lf 12685107373) (lf 15705358563) (lf 3178861))) (node (node (node (lf 900812294652502150) (lf 102266795671606) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046766631) (lf 13758980237) (lf 1666395641519685682)) (node (lf 10035244966473436872712) (lf 1450033) (lf 6241820755) (lf 3514795)) (node (lf 31338296188951) (lf 101717107957927) (lf 53332555817037) (lf 3162443)) (node (lf 18144022454287) (lf 1745101) (lf 127008761233574) (lf 3277173))) (node (node (node (lf 13624270987) (lf 128655343566906) (lf 13624270987) (lf 13624270987)) (lf 32438747504683) (lf 16174932173) (lf 136905641320629)) (node (lf 12013723795) (lf 1080961228892078224) (lf 47834326425623) (lf 3522847)) (node (lf 32437539397643) (lf 136901614297269) (lf 123709890928797) (lf 3539287)) (node (lf 53328528793629) (lf 127008023109831) (lf 136905372803241) (lf 3539327))) (node (node (node (lf 43432789811215) (lf 123159932829786) (lf 43432789811215) (lf 43432789811215)) (lf 837765199746654346) (lf 1008919579920498832) (lf 16712106216)) (node (lf 30238650343447) (lf 133602945163411) (lf 53332287348809) (lf 3457327)) (node (lf 120407060603019) (lf 1414163272302936090) (lf 6375989279) (lf 3309923)) (node (lf 123705863938201) (lf 15638012041) (lf 129758144512170) (lf 100065759117336))))) (node (node (node (node (node (lf 1204359) (lf 123155503644696) (lf 1204359) (lf 1204359)) (lf 160532187676712) (lf 50033081278475) (lf 62129722712109)) (node (node (lf 25840603750407) (lf 136354072559706) (lf 25840603750407) (lf 25840603750407)) (lf 3288703019) (lf 63227757764691) (lf 136905574121656)) (node (lf 47832446984211) (lf 1482805) (lf 66526426882073) (lf 3277107)) (node (lf 120407194820747) (lf 12550824107) (lf 106390194929471084095537184) (lf 3457383))) (node (node (node (lf 11208417415) (lf 113260301500446) (lf 11208417415) (lf 11208417415)) (lf 127004935774343) (lf 1053962173398221003) (lf 1657386792527921200)) (node (lf 113811198697611) (lf 26941189349391) (lf 133605361377491) (lf 3187075)) (node (lf 118209782145171) (lf 16443154581) (lf 121510733439131) (lf 3309885)) (node (lf 86322065875085) (lf 1532087) (lf 57731273252903) (lf 3375473))) (node (node (node (lf 2885804043) (lf 123157516910646) (lf 2885804043) (lf 2885804043)) (lf 12416524455) (lf 1695823) (lf 134156727894226)) (node (lf 6493974569610265067656) (lf 97318524526737) (lf 14832804051) (lf 3211535)) (node (lf 101715631349911) (lf 12282388631) (lf 12839366271999003951132) (lf 3457359)) (node (lf 10551960966121102950414) (lf 56630687899719) (lf 66527500755017) (lf 3424633))) (node (node (node (lf 15944059559947) (lf 1785946) (lf 15944059559947) (lf 15944059559947)) (lf 58827026554891) (lf 16175079631) (lf 16443416757)) (node (lf 7748434236364146507923) (lf 63225475784723) (lf 12617996332616565440534) (lf 3227941)) (node (lf 50029859659787) (lf 136901614182553) (lf 14832738461) (lf 3244381)) (node (lf 53328528777241) (lf 1035941177416278150) (lf 1117024664621220008) (lf 102264245534736)))) (node (node (node (node (lf 2617319431) (lf 136349643374616) (lf 2617319431) (lf 2617319431)) (lf 12081004712) (lf 12175328513094859710474) (lf 132507057873101)) (node (node (lf 81605370651179753903570950) (lf 136354475212896) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 7315267629) (lf 50033618214931) (lf 16376496348)) (node (lf 47832446984199) (lf 4094107701) (lf 53332287234073) (lf 3424567)) (node (lf 6862900449933387776138) (lf 1548349) (lf 15101296800) (lf 3211625))) (node (node (node (lf 13745036271623) (lf 126454441230366) (lf 13745036271623) (lf 13745036271623)) (lf 1035923583082487942) (lf 1679437) (lf 16175177905)) (node (lf 6420178585566483398790) (lf 1360113478899417102) (lf 1089990970954121427) (lf 3285391)) (node (lf 6715326495144419672198) (lf 31339772698647) (lf 990912328639266970) (lf 3195205)) (node (lf 8117288054694580748428) (lf 1499295) (lf 1612345298024710182) (lf 3539313))) (node (node (node (lf 5033517067) (lf 136351656640566) (lf 5033517067) (lf 5033517067)) (lf 11879653513) (lf 1504253957890424846) (lf 133605831098546)) (node (lf 5570224147) (lf 132503030849681) (lf 14832803989) (lf 3277079)) (node (lf 828746454143238280) (lf 1515577) (lf 123709890977949) (lf 3277139)) (node (lf 10671579287) (lf 56630687883271) (lf 136905372803303) (lf 3416479))) (node (node (node (lf 95117487743115) (lf 1966192) (lf 95117487743115) (lf 95117487743115)) (lf 10994736881380184383498) (lf 15101173905) (lf 66528305946681)) (node (lf 117108525703317) (lf 63225878437907) (lf 14430126230) (lf 3162407)) (node (lf 85232590957988797898440714) (lf 1116994424628641944) (lf 6510338127) (lf 3440993)) (node (lf 88521357631641) (lf 7047028807) (lf 1630362445917470794) (lf 123154966773776)))) (node (node (node (node (lf 2617434119) (lf 113260167282716) (lf 2617434119) (lf 2617434119)) (lf 56628540153895) (lf 113813212455051) (lf 16175177933)) (node (node (lf 113809185431691) (lf 136354877866086) (lf 113809185431691) (lf 113809185431691)) (lf 15906218155) (lf 12470512451469814947858) (lf 134156258083004)) (node (lf 118207768879251) (lf 12685058227) (lf 51133398278171) (lf 3211577)) (node (lf 8043618172539877081226) (lf 103916399665309) (lf 194621209362531) (lf 3441003))) (node (node (node (lf 110511187435657) (lf 100067235512366) (lf 110511187435657) (lf 110511187435657)) (lf 3288670247) (lf 1679563) (lf 63228563054643)) (node (lf 1187857) (lf 11745452199) (lf 1089990970954113170) (lf 3416479)) (node (lf 7896026205551489900678) (lf 1396146674501730326) (lf 120410617757850) (lf 3162439)) (node (lf 8117414157133615890572) (lf 178126521466952) (lf 127558852821190) (lf 3506547))) (node (node (node (lf 13624254603) (lf 119859250413626) (lf 13624254603) (lf 13624254603)) (lf 15637749897) (lf 13893165199) (lf 1675405039931916340)) (node (lf 12013707411) (lf 1080961229026328744) (lf 48934106587207) (lf 3440927)) (node (lf 32437673631771) (lf 11511025036863824265240) (lf 121510733389981) (lf 3424599)) (node (lf 1318945) (lf 127007486189767) (lf 136904835915945) (lf 3441023))) (node (node (node (lf 918828891648401546) (lf 126457662455886) (lf 918828891648401546) (lf 918828891648401546)) (lf 102816082649227) (lf 16174882961) (lf 13872528070710125068344)) (node (lf 1237015) (lf 102816485367955) (lf 53332287348821) (lf 3309867)) (node (lf 102814874558611) (lf 32439015923739) (lf 6376087583) (lf 3539297)) (node (lf 123705863954585) (lf 15638012103) (lf 130307900334283) (lf 136349106503696)))) (node (node (node (node (lf 13355786375) (lf 136349911810076) (lf 13355786375) (lf 13355786375)) (lf 10847144907794660253702) (lf 129207314800843) (lf 70926084186217)) (node (lf 113810124972175) (lf 12684992653) (lf 118211795902611) (lf 8658034801)) (node (lf 100615582834823) (lf 12416622741) (lf 12765570287955625000986) (lf 3473723)) (node (lf 51129237069837) (lf 12685107357) (lf 16242229475) (lf 3244397))) (node (node (node (lf 900812294652559497) (lf 1490998) (lf 900812294652559497) (lf 900812294652559497)) (lf 3825606697) (lf 1810637) (lf 1666395090623021106)) (node (lf 9731956873) (lf 62125695688749) (lf 7852433491) (lf 3547567)) (node (lf 48929945346057) (lf 101717107957911) (lf 53332555816989) (lf 3342667)) (node (lf 18144022421519) (lf 14228750536) (lf 1908841) (lf 3309941))) (node (node (node (lf 11476885643) (lf 131953878499386) (lf 11476885643) (lf 11476885643)) (lf 58827026571307) (lf 13893214353) (lf 16443662549)) (node (lf 14161207443) (lf 1466419) (lf 12617996333166656897094) (lf 3178785)) (node (lf 50031738724379) (lf 101717107875993) (lf 15101305037) (lf 3391835)) (node (lf 18144022437905) (lf 118211393151111) (lf 132506789159081) (lf 83572547584016))) (node (node (node (lf 43433863553039) (lf 126458467762266) (lf 43433863553039) (lf 43433863553039)) (lf 1053944579064430763) (lf 1080977173958426768) (lf 136905574121656)) (node (lf 47830836387863) (lf 133603213598867) (lf 66526963769431) (lf 3506479)) (node (lf 120409073885339) (lf 1414162721943142426) (lf 1843297) (lf 3342691)) (node (lf 123705863938193) (lf 1663051) (lf 129758144315562) (lf 102264782405656))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20ea44ec4a709d5 0x20e241dc7ef0586 0x22863f4889f8586 0x1162451c56f0895) (w 0xf0427548a587ea 0x22a6450862a914f 0x1e02455c07b055d 0x1f4c36948ad8fa6)) (q (w 0x22be0b481c28da7 0x1f1a458c05b015d 0x5a442c48b38f92 0x22de2cd85b6916b) (w 0x162c3e387c90edd 0x19ca45cc6770f8f 0x1b4c3b648bb8b82 0x1a7245fc1c7117b))) (q (q (w 0x230e35e88c18fb6 0x231e0e388c58db6 0x232636087d10d39 0x1f4c3e248cb8f8a) (w 0x1db43e987d0919b 0x23462c588cf8d3a 0x81c399876b0dd5 0x232c33b48d3876e)) (q (w 0x235e35d878691ab 0x232c45d48d98b5e 0x1c2e466870a91b7 0x179a466c41f0a59) (w 0x105c00548dd8496 0x105e1ea83df077e 0x1f4446fc7d30f4d 0x1f462e0869d0c56)))) (q (q (q (w 0x238622f8465077d 0x71436ec6bf0db9 0x238e34e87dd02d2 0x1e7a472c25b0bf9) (w 0xedc30487310f86 0x1b2e3ba86ca8c13 0x86c15648e78f5a 0x23ae32085fa91d3)) (q (w 0x23b634e86bf0fb9 0x23be37e87ab0db1 0x23c600584ad0859 0x712479c12109e5) (w 0x170445448f582d2 0x23de13282ae9153 0x1c1247cc2ff0015 0x81c17886e30f96))) (q (q (w 0x23ee1fa84f28e0b 0xefa3c0c8df0f01 0x237e1fa83e708ba 0xc0247ec8ef0389) (w 0xa5c34848ff862a 0x15344344901852a 0x192a482c8671207 0x18342fd49078cb2)) (q (w 0x242e1cf88509213 0x52a486c5db0cf9 0x1dd43b9490f823a 0x244e3d587469223) (w 0x1bfc3a4c7750e91 0x1c3e35c870e922b 0x2a48bc8bd0b11 0x246e0bc891982fa))))) (q (q (q (q (w 0xefa48ec7cf0e35 0x157c2ad891f88c2 0x152c48f49218b1e 0x1f5e3eb869c9247) (w 0xefa476c8ed0e29 0x218a492c55f0ab6 0x104c29949278842 0x1aec37e49298aaa)) (q (w 0x24b61a783369257 0x24be434856d10c9 0x6460c980090321 0x64e431845b077d) (w 0x24c6412857b10c9 0x60c499c1870015 0x1c2e3858336926b 0xcdc49bc6bd0e25))) (q (q (w 0x1f243ab49398db6 0x139449dc6d70eaf 0x1d4e3e98752927b 0x1eba49fc70f0dad) (w 0xce24a0c62b0d7e 0x1f6249bc6db126e 0x1bf634e86fd0f56 0x1afc38049438562)) (q (w 0x251e3ab8744928b 0xefa4a4c44f09ca 0x13fc427494b8aaa 0x1db24a6c8471086) (w 0x1af436d494f8ea6 0x1c5c3e686e48d7b 0x1abc38346db840e 0xeda357c6e905e6)))) (q (q (q (w 0x1ad437647078e5a 0x108429946b5840e 0x254632c86808ddb 0x13ba4a9c4e908b1) (w 0x29400549558952 0x2474386495790c6 0x256e32c864892b3 0x1d024aec59b0bf9)) (q (w 0x1f4e3b687418fa6 0xefa4afc7cf0ebd 0x258633185db08da 0x19f24b1c7850b59) (w 0x1a7c43949658cb2 0x25a648986d892cf 0x1ae44b1496b889e 0x21a435088728d73))) (q (q (w 0x25b646b875892c7 0x21fa4b7c7c90e89 0x21c244ac895091a 0x16b24b8c867091a) (w 0x252443149738b82 0x164c418494990ca 0xac447781c692eb 0x25de24f84ee91df)) (q (w 0x179631983f90bc9 0x1ea23edc7750fb5 0xa842ff47a98d76 0xef42404979852a) (w 0x9941be497b8776 0xdbc105836c92fb 0xdbe241853686db 0x1c744bfc7c90f65)))))) (q (q (q (q (q (w 0x260621b842c8e3b 0x15602a805b018d 0xdaa4c1c6030c65 0xb524c2c209041a) (w 0x86c43f4987849a 0x126c1df487f908a 0x1ec43e7870c9313 0x26363e286789317)) (q (w 0x263e09481250015 0x1b8c4c8c7cb0d49 0x99c4c9c2070006 0x1f3c3d8499584be) (w 0x266613282b2932f 0x1e0e3d887cf0f05 0x1a9635386a50005 0x1a9e22c83f507d1))) (q (q (w 0x14c24cdc7cf0df5 0x118c1df499d8312 0x268606d800a933f 0x16ba35fc6bf0e41) (w 0x1aec38847218436 0x17c03086008d77 0x269620f84589347 0x269e02d805d0c01)) (q (w 0x18aa4c6c5c11319 0x18342fe49a98586 0x26b6328868e9357 0x19444d7c38f0d25) (w 0x25664ac83329363 0x252a4d9c60d0d1d 0x26d6296894b8aa2 0x26de0c584a90a6d)))) (q (q (q (w 0x26b23d8c99b0f61 0x14c24cdc6390c06 0x1eac3cc49ad8316 0x1a3a4dcc71f0f33) (w 0x1e1a4ddc695064a 0xbac1bd46bb8d76 0x26f613285f28f0f 0x9942f989b906f9)) (q (w 0x26fe301868e9373 0x1c344e0c7cf0f29 0x2716250852c9387 0xe924e3c4c90965) (w 0x1f243cb49c982ea 0x18e42f787b38f66 0x273635f83789397 0x1d324e7c4cd0d29))) (q (q (w 0x16fc2d4474d8f96 0x1cf63e5873c93a3 0x14da491c5491245 0x198c34949d3883e) (w 0x14cc071893293ab 0x276649189d78a5a 0x276e498892f0056 0x219c2bc8863083e)) (q (w 0x27624eec8650ae6 0x107c4ee84590156 0x15e44318931125e 0x2776432857310ce) (w 0x218c49889d9125d 0x21942b988670af2 0x277e2df867c93b3 0x2786454862b10e6))))) (q (q (q (q (w 0x24c44ec80ab08b1 0x2766432857910c6 0x218c2b989db10cd 0x27664ec88650af2) (w 0x21ca4edc35510e5 0x1a3c43586631152 0x180c2df85910b6e 0x1e54314862b0bea)) (q (w 0x1bec36086b70f4e 0x152445082ad0df2 0x119c13283bf10de 0x214441c846108d2) (w 0x1a6c01583ab0762 0x21b4498892f0422 0x276420983ff13ba 0x15e4431857310ce))) (q (q (w 0xf5c2db46b790ca 0x23c425185a1077e 0x1bee210800b0826 0x1bec2988549123d) (w 0xec411682330496 0x1adc49a8413075e 0x27644ee8931125e 0x15cc433857910c6)) (q (w 0x255400546b790ca 0x15dc43384210df7 0x10844334795904a 0x49c412800b0aee) (w 0xebc3ca48a98256 0x20923cac6b71152 0x23c62be88a9875e 0x13ca3cac79510c6)))) (q (q (q (w 0x114c27949d987aa 0x9c01584f293bb 0x1e5635b879513c7 0x1e124f2c4a70a6d) (w 0xf7422c47c98f92 0x218c230819293cf 0x27a62a585328327 0xefa4f5c49b0325)) (q (w 0x152c1df49ed87aa 0x27c62a4852c93df 0x13ba4f9c54b0a59 0x27c40c949f5824e) (w 0x15dc434886713d6 0x23c41d788250ae2 0x8ca3cac6b70f2a 0x27ae1ee88f18762))) (q (q (w 0x209435b879509d6 0x64c4f888670aee 0xac27649f1888e 0x1adc4f889f7804e) (w 0x27dc49a853693e3 0x15c44fbc867104a 0x1adc4f888690ad6 0x15f42ba89f693e3)) (q (w 0x27c635b89f110c6 0x255e43180ab12ad 0x255c4f189eb08b1 0x15d42bb8863104a) (w 0x1adc24d849f10ce 0x27ae0c989f10f2a 0x15f4412854d13ad 0x278c4f5857510ce))))))) (q (q (q (q (q (q (w 0xac22c49e38d6e 0x15bc254895710c6 0x15ac4338571104a 0x1adc4f889e310d2) (w 0x116421f89ec93d7 0x126c4ab89eb13ae 0x219c43188250952 0x21a42b5856f0ae2)) (q (w 0x278e35b89f113c6 0x106c1df49eb88a6 0x13bc254849b0016 0xac1d8823307b2) (w 0xefc2a485308467 0x263c20d88f107b2 0x219c49a823309d2 0x15bc2ba882510d2))) (q (q (w 0x1adc4f588630afa 0x8ce01589e30f2a 0x13aa4f5c4390a61 0x27c611986b70952) (w 0x21a40c9849f09d9 0x27c443385750ad6 0x2c11986b7131e 0x15dc4f8886693ef)) (q (w 0x27c600589f7104a 0x15c42be819310d1 0x23c41fc85b693ef 0x209427584a70b42) (w 0x8cc3ca83bb13ee 0x15d443384250d6e 0x21a24fbc9f113c6 0x108423088670ad6)))) (q (q (q (w 0x27c44f189f710c6 0x15bc493886693ef 0x83416e49278ad6 0x92c1d8822c85bb) (w 0x13ac24e85a10b6e 0x219c2bb882511e2 0x111c21184210326 0x21a411987950d6e)) (q (w 0x1e564f189f1124e 0x106c1df849b09d5 0x8cc35b857510ce 0x23c64f189f113ee) (w 0x1e56478879510c5 0x9c11984f30d6d 0xe9434a42338f2a 0xfc104820b0c36))) (q (q (w 0x8cc016846108ce 0x8ce0e5858e807f 0x14a427a892f1262 0x18421b842d0a56) (w 0x184229842a8d6f 0x219a35bc6b7086e 0x105420c88630aea 0x23c627788648f2b)) (q (w 0x218c21485790a56 0x277443249e380c2 0x27c6433857313bb 0x1e563ca89e3083e) (w 0x1ada4f1c3b11049 0xf7c27a46b78f2a 0xefa4fbc00b0f2b 0x13cc21b89f987ea))))) (q (q (q (q (w 0x2194277849b13f7 0x27f62ba857910ce 0x126c254841709e5 0x105e4fe886309de) (w 0x64c01f84a30015 0x1634298842108a6 0x7cc0fc81f7083e 0x104c49781d50756)) (q (w 0x105c49889fd10c6 0x27f443189f10d6e 0x13cc432403f88aa 0xfc4fe8862882f) (w 0x1ade300886c807f 0x21424f8c1cb0a65 0x128c4ab49fd84ca 0x27fe43184590326))) (q (q (w 0x219449885790a5a 0x1162500c03f09e6 0x12a4431882512ae 0x21a427a856f0ae2) (w 0x280601f8a01125e 0x11644ab849f0325 0x15cc432856b10d2 0x20942ba8863007e)) (q (w 0x13d450088670aee 0x2804433857310ca 0x280e26383be9403 0x15240c94a0591f6) (w 0x15e42b98867140f 0x28042798865125e 0x282607184ee9403 0x20fa4f7c54913dd)))) (q (q (q (w 0xeac4284a0b875e 0xb6c10482d8941b 0x228434d89e085b3 0x96c13286b685b7) (w 0x86c36086f9055a 0x20e4450883f0f4e 0xec41d782db10a2 0x1274264859f0756)) (q (w 0xfc1ee84ef10d6 0x21bc2348a010326 0x14ca16dc86308ce 0x15cc360c8670466) (w 0xb6e01f82db10ca 0xfc16d85750d81 0x64c24d84ee85b7 0x24c42bb857d10ce))) (q (q (w 0x23c216dc2db104a 0x131c2a488670ae6 0xfd416d843f077e 0x280c27742db9402) (w 0x24d41ea8533087e 0xfc2b8882507be 0x15bc431856b10ce 0xb6c4978a0110d2)) (q (w 0x249c0528952807f 0x218c2b88825131e 0x14dc01f88690ade 0x20944c78927030e) (w 0xb6e01f88690ae2 0x21b2360c4470325 0x249e43586f98b26 0x240e16d857f1205)))))) (q (q (q (q (q (w 0x13aa4a9c3f509d5 0x278606d800b0052 0x2806481803f0a62 0x14b2507c9030a61) (w 0x240c5008a0f00c2 0x20942be81929403 0x17ba508c187141f 0x7342c7499b9336)) (q (w 0x218c2be88251427 0xb6c50885330842 0x280424d803f1206 0x240c4c78a0e9207) (w 0xfc16d8a010936 0x240e35d833685b7 0x16fc500c6510cf9 0x1a0412a85e2941f))) (q (q (w 0x131c5094a118cfa 0x15dc41284eb142b 0x21a42ba8193007e 0x285e16d88670ad6) (w 0x1a6c31587810b59 0x94612886848f03 0x284a50cc3b11071 0x1704439867d099a)) (q (w 0x228410d87810b7e 0xf7443583b11072 0x119c4378a170782 0x4ac41f819308d2) (w 0x15dc4318869104a 0xb6c43385750ad6 0x73c49842db807e 0x17ca3c0c03f05b6)))) (q (q (q (w 0x15e45034a178f32 0x219c3c08531125e 0x1e0616d88650ae6 0x1e042928a13125d) (w 0x24c4432857310ce 0x27fa3c0c03f05b6 0x219c4eb852d0052 0x21942bc85730f02)) (q (w 0xfc16d892f1262 0x219c2bc892f140e 0xfe16d88650ae6 0x1c0216dc92b055d) (w 0x264439647019282 0x264a396c3b70006 0x163a170c2e105d2 0xefa3c0c4ef098e))) (q (q (w 0x10fc2c7492f88e6 0x25061c786949263 0x1eb24c8c06108b1 0x129c27747ad8eea) (w 0x155420c853293af 0x281e266864693ff 0x1a4a50dc4a10a62 0x9543404a1d8a9a)) (q (w 0x1ec3f24a1f8cfa 0x1abc1034837906e 0x49c096800a8d5f 0x27ae4f585369443) (w 0x288e2bd80ff0385 0x1b52512c5b50b3d 0x233c2c34a278f9e 0x28ae4af87d49453))))) (q (q (q (q (w 0x1cb2516c69d0a3a 0x16ea517c401080e 0x191a518c3f907ea 0x1842154a338b36) (w 0x71a51ac5310a5a 0x83a51bc335127e 0x287c347831d0542 0x7fc23f4a398d02)) (q (w 0x28ee1de83bb0b1e 0xdde2fa83770c7d 0x28f6272894f0b15 0x1cb23afca270ebd) (w 0x1a72513c48f090a 0x1eae3d587d98fb2 0x1482497c46d125d 0x1d8a51fc40502b2))) (q (q (w 0x22f42c548c39186 0x290e0ab81c29483 0x170428887c70cf1 0xefc24d84288f8f) (w 0x291e1ee84f4948b 0x1eda3eac7d50d39 0x29263b186390eea 0x103c35987290e7d)) (q (w 0x184c2fd4a4b8006 0x1dca527c415149b 0x23b419a47738f5a 0x11443d587468f5b) (w 0x1eae46281c28e8f 0x70a476c93f0669 0x24f40e14a419482 0x8942e985b8927b)))) (q (q (q (w 0x1a743ed875a94a3 0x22ba529c4e50fb7 0x1f3c3ea4a55918a 0x1cd639a83b68f9f) (w 0x1d6a52bc62d0cf9 0x434529475b8eea 0xdfc35f87dc94a7 0x108c0054a598d3a)) (q (w 0x1c56395871494b7 0x297608083550f59 0x297e275802909dd 0x1a02530c8cf0b05) (w 0x8422c4a6386c6 0x299e3ca83df14cb 0x13aa534c7150671 0x1a12535ca5f07ce))) (q (q (w 0x5a452c4a6d86c2 0x29c6188865494df 0xefa539c10d0385 0x17042d44a758882) (w 0x1dbc3ab84e294ef 0x29e61ff86008edf 0x175c2dc82470d09 0x29f619d864894f7)) (q (w 0x29fe2eb82250b71 0x2a0632e82f50c91 0xeda541ca390d25 0x89c00547318e62) (w 0x16e401583e4950b 0xf842de4a878b6e 0x16dc46e85bc9513 0x1c6e3e7871a91bb)))))))) (q (q (q (q (q (q (q (w 0x173c33e47cf86fa 0x2a3632c868e9517 0xdfa547c9790749 0xf042784a9182d2) (w 0x27ce20c89f289e3 0x1482549c5910b51 0x1ccc1db4a9582d2 0x2a5e14786088e67)) (q (w 0x16a42d7823d0b99 0x123c2428a2e847b 0x1d8e3ba87629533 0xcd23bac18d0a6d) (w 0x3bc2694a9b821a 0x1c6e38d837a953b 0x10a254fc5510d1d 0x2a862fe85fb00c6))) (q (q (w 0x1a3a3c2c96f0f09 0x2a8e32f896f8ab6 0x147a467c8cf0b11 0x57c515c69d1456) (w 0x2a9e492868e954b 0x228a554c3c90895 0xf742754aab8792 0x2abe03e81c4955b)) (q (w 0x712558c3c1089d 0x22ea4b5c07d12d6 0x45c4bb48bb8d3e 0x22be2bb88ae9567) (w 0x28ea55ac6a30b15 0x15b451e4a3b8aba 0x29062b88a40947b 0x1f1a4b5c57d12d5)))) (q (q (q (w 0xfc4a447c78d42 0x1ac635880029293 0xa359c6b30005 0x1aac00146a98d52) (w 0xe35680028d57 0x81a356c6e3040d 0x1b9c10346e38dca 0x1b9e37482068dcb)) (q (w 0xeda103c6eb040d 0x1f7434e43b78e5e 0x1b3639586cc8d3b 0x1cda374c7cb0ef1) (w 0x1f2c37746eb8f96 0x1aa63e686a88ddf 0xeda371c7cd0dc5 0x1f0c35543b78f9a))) (q (q (w 0x1b963e186e48d57 0x1dea395c7c30e61 0x1e94001472f8f4a 0x1b9e3d286e68007) (w 0x1ac2398c76b0ed1 0x1dac39946b18ed6 0x1b1639486c48e67 0x29ca359c7290d65)) (q (w 0x15ec52947298af6 0x140c27c87328e6f 0x1dae2028aa88ed3 0x23fa3bcc95f0e85) (w 0x394324433f867e 0x1ac4384477b8962 0x1f0e0ac87288f4b 0x193a3e5c4c7140d))))) (q (q (q (q (w 0x7123e6c6490992 0x281e22887dd92d2 0x294e34982a10c35 0x72c298496f92de) (w 0x42c08286b294e7 0xf2c1e1872c9553 0x2ae624e8aac956f 0x17ba55dc7a90c51)) (q (w 0x230c51f4abd8b22 0x2b06359877e957f 0x752561c6b30ea1 0x1f742264ac581ee) (w 0x56451147dd80fa 0x2b1e46185209447 0x13ba564c9c10bdd 0x120c2984acb8246))) (q (q (w 0x76c4b54acd82aa 0x2b464bf8744959f 0x124c5174ad38c72 0x14743b1878895ab) (w 0x1e2620283c90b52 0x13ca56bc4c90d25 0x4042714ad981ee 0xf2c1e18a2e95b7)) (q (w 0x1e46399879095bb 0x2a8256fc9970c71 0x2b042ca4ae18c1a 0x27864f084ee95c7) (w 0x13ca462c8c5155d 0x4840054ae59426 0x2ba618e820e95cf 0x2bae359873b07a5)))) (q (q (q (w 0x198c529ca530d1d 0x2bbe0aa853295db 0x13ba578c6630d1d 0x19443404af38906) (w 0x2bde192869495eb 0x1d82192c3250cd1 0x292428e476192fe 0x6cc06a80f29493)) (q (w 0x9427a4af9836e 0x28b62028a2c89eb 0xc9634783250d29 0x147255ec6031579) (w 0x1acc39d4afb880a 0x2bfe08e84ee95fb 0x2c062b28567077d 0x164431f4b038d2a))) (q (q (w 0x197c24e8a9c960b 0x1e8e35a87a2953b 0x2c1e16982d1041d 0x13cc27580df0969) (w 0x16da585c3d91613 0x2c3e1ec8b0d8ba2 0x16da588c5910c75 0x166c5874b1387b2)) (q (w 0x2c5e1fc8632962b 0x17ea58cc11d09e5 0x29c433c4b1b8b36 0x197c24e864694e3) (w 0x29c65388672963b 0x16ea58fc12309e5 0x19843244b2187b2 0x183430b8a349647)))))) (q (q (q (q (q (w 0x2c9e218844a964b 0x112c02480110d65 0xe841074b29889e 0x2cb60bc800a9657) (w 0x2cbe39587670a89 0x2cc630784190bf5 0x113c22580490821 0x2cd6254800a9667)) (q (w 0x188c3158435152d 0xf042794a978b82 0x10d421885ee966f 0x2cee1ec84ea9673) (w 0x279259ec66f0c79 0x10942994b3f82fa 0x2d0e01a82589683 0x2d162de83f70b71))) (q (q (w 0x26ca3b7c76f0b0d 0x2a82475c60d11d6 0x2d1e2cd8b1b0872 0x1a425a4c3e309e5) (w 0x45c0054b4b8c82 0x2d2c5504b4d8242 0x14cc07184b29697 0x152c20c89f3169f)) (q (w 0xf2426f454b877a 0xeec1fa8b0893e7 0x2c2e1dd8b0a96a3 0x18f25a9c0f715e5) (w 0xffc2994b558906 0x38c215853296af 0x2d6651a84b30012 0xefa5adc39d041d)))) (q (q (q (w 0x9b25aec5570aa6 0x2d2237ac6e50dea 0x4a42794b5f8252 0x2d8e015822c96c3) (w 0x266a5b2c6170d1d 0x14c4299848307fe 0x16e45b185b69337 0x2d9e1ec84f296c7)) (q (w 0x2d8a5b4c34f0d01 0x16e453d86850682 0x2db620c83be96d7 0x2dbe248810509cd) (w 0x2c4a5b8c5d50b6d 0x2d3c2964b138baa 0x287c4bc8ae8969f 0x25e434a4b738d02))) (q (q (w 0x184c1df4b758c2a 0x2f409f81c696ef 0x2de60bc8530827f 0x19fa5b5c5cf16d5) (w 0x1bca5bdc66506ba 0x106452646f38d62 0x19941cc8692949b 0x224359873e96fb)) (q (w 0x2dbc2278b330106 0x25fc31c4b338792 0x16fc2db4b7f8fae 0x2e0e1ae86809703) (w 0x18545c2c3a30d29 0x2e262eb8a6c970f 0x18cc5c5c24d0d09 0x5425c6c60d0bba))))) (q (q (q (q (w 0xa4c16a4b8f806a 0xe841d1820e9723 0x2b562448ad49727 0x1f6c4f9c48d13e5) (w 0x2e0e32e8b828fb7 0x2a325cac4ad0c9d 0xa843494b979296 0xcec1c483009733)) (q (w 0x70a5cdc31501c2 0x10ec2964b9d81fa 0x24443cd4b9f888a 0x2e8e21f83be9743) (w 0x2e9632e82f90c95 0x15a25d3c073018d 0x19645468691073e 0x2eae30c86909753))) (q (q (w 0x2eb61df86171519 0x191a5d7c4a11296 0xf742db477b8ef6 0x2ece2098b4e9763) (w 0x9f25dac415077d 0x198c5084bb7852e 0x2ee25ddc3bf1773 0x25c22c4bb98776)) (q (w 0x2efe04b800a977b 0x103a5e0c31d0749 0xefa207c7070e7a 0x1324466473d8cc6) (w 0x140456d4bc3899a 0x2bb657683be95b7 0xefa5d9c3bd1765 0x53a578c94b15e2)))) (q (q (q (w 0x53e1f48029003e 0xc921f4cb5d0a65 0x2c225e2c3bf0c26 0x39a5e3c3bb07aa) (w 0xedc39c40eb81d6 0x2f261dd85688e73 0x85e2e482170b55 0x8b25e5c10d038d)) (q (w 0x252c5764bcd8046 0x27d625589f4979f 0x28425e8c65b0c8d 0x11744cf4bd38cb6) (w 0x2f5625584ee933f 0xc025ebc10d115d 0xffc22c4bd9862e 0x2f76328864a97b7))) (q (q (w 0x19e2501c4391405 0xe1429848cb9196 0x197c25086930c9a 0x19362ea867c870b) (w 0x1efa5efc2df0c7d 0x9a42fa4be18e66 0x2a261158a8897c7 0x16ea5bcc4ad16f1)) (q (w 0x2ab25f2c22b07c2 0x2f9e1ee84f301be 0xc925f4c6510c79 0x1a125f5c3bd0c2e) (w 0x2fbe2eb8bed86ce 0x186a5b8c3d716e1 0x1dcc3154bf1877a 0x12342714bf3956a))))))) (q (q (q (q (q (q (w 0x2fde0b881d497eb 0x18aa5fcc48d09bd 0x10840054bfb8b82 0x2636464898c97fb) (w 0x2f125ffc3d509d5 0x1a2433e4bc5924a 0x300e33286809803 0x1a42602c0fd146d)) (q (w 0x2b7c3aa4c078cc2 0x302638a833695bf 0x2bc2605c6b10f7d 0x11b4239866314ae) (w 0xa743484c0d925e 0x10f621e8076981f 0x2372608c15f0a3d 0x37c0054c138b36))) (q (q (w 0x13ca60bc027182b 0x2ac42794c1987be 0x166c3004ab18e82 0x116422f842c9837) (w 0x307e2888a28983b 0x30860b081650d65 0x308e0b181670d61 0x15862b0855d077d)) (q (w 0x2f6a4eac56513a9 0x29c22c4c2580f2 0x30a618b8692984f 0x2892525c0491495) (w 0x38c2964a258c6a 0x88c2dc4c2b8a66 0x2f865f08a70985b 0x30be0d980d5036d)))) (q (q (q (w 0x30c614c829d0d29 0x1922619c24b0461 0x17ca61ac2f90cba 0xa7c03b4c378806) (w 0x71203bc1af0362 0x204214fc1590aee 0x252c2984c3983d2 0x30f610885bc9877)) (q (w 0x30fe2dd82110561 0x310605380ad0015 0x1a0a621c7830c71 0xc6c1814c458ca2) (w 0x18e44c58336988f 0x19f43428651069e 0xa6411882ba9317 0x13ca624c3a50412))) (q (q (w 0x2a625c4eb182e 0xb242f24c4d8042 0x1c0415845e58412 0x313e21b847c8e03) (w 0x2e8a628c0dd0015 0x14dc2998c53898e 0x315e18d830098ab 0x193a62cc64f0c8e)) (q (w 0xc6c3274c5b894e 0x193a62ec4a70c8e 0x31762538c5d0602 0x16dc2de824b0459) (w 0x3186074814c98bf 0x318e57f84cb0299 0x2b12632c46b0fdd 0xf6462f4ac580f2))))) (q (q (q (q (w 0x25664ac837a98cf 0x2ede3008bb70bf5 0x3152634c3dd0b79 0x31b622c8c6b87ea) (w 0x28c2637c3d9077d 0xf7462f4c718422 0x87410a899298e7 0x1a442228568843b)) (q (w 0x164c31c4c758d26 0x31e616187e698ef 0xf4263dc2eb0c79 0x10fc24047398e72) (w 0x31fe4cb863c98fb 0xcca640c9450559 0x1a1444b4c8385d6 0x13ca642c34f06aa))) (q (q (w 0x27641df4c8787ba 0x32261fb84f293b3 0x1a0450f831d06d1 0x8c01285bc9917) (w 0x323e2ac8532991b 0x2409a4c9182ea 0x131c2594c93800a 0x325e10d8888992b)) (q (w 0x32661df84a11875 0xeec2a88ad71875 0x163c2ae86c095af 0x9942c985f09937) (w 0x27464e8867c993b 0x327e35486f10441 0x1a42650c5930c75 0xc541078615073a)))) (q (q (q (w 0x3943408a1f11fe 0x328e32c86490c8e 0x32962fe843b0c01 0x329e03f808d0fc5) (w 0x329c413807b0fd5 0x329e1e4844e8fd7 0x231a37ec6fd0565 0x325c4234ca9811a)) (q (w 0x32ae08684e2992f 0x21a441281e30fd1 0x27a620c89e8995b 0x214c4138157102d) (w 0x32be3518622902f 0x1a72341c3f90d05 0x23441249cd939a 0x1ac437b4cb190c6))) (q (q (w 0x1db2135c26b1967 0x131c25a4ab19562 0x2a40054cb58a4e 0x32de20288668153) (w 0x2a054c0a30151 0xdaa0c0c181030a 0x6161238315067a 0xf9219ec3e10059)) (q (w 0x166c2de4cb9968a 0x21ac1e488649977 0x32fe2cd85b8997b 0x19a2660c4c70961) (w 0x2e6434749cf939e 0x330e30a85fc9733 0x14443fc4cc584e2 0x144440247f9903e)))))) (q (q (q (q (q (w 0x7ac3e34805910e 0x216429f88128f8f 0x33263068632998f 0x1a42665c4050895) (w 0x164c4244ccd8cb2 0x333e02e89e49093 0x1a4434984450c35 0x13bc52f812e8c37)) (q (w 0x11bc23a83be99a3 0xfe4316847a99a7 0xa5c1074cd58882 0x33662668ba299af) (w 0x14ca66dc6110bfd 0xc266ec42502fa 0x11f2007c3f3001e 0x9343194031877a))) (q (q (w 0x18962e0862499bf 0x177c670c3f50b6d 0x338e01b814a8bbf 0x339626f89470895) (w 0x26ca673c3bb125d 0x1a5257bc60d15ee 0x18ca66cc69119b2 0xe643484ce98b9e)) (q (w 0x25fc31f4ceb8cca 0x33be3318a1e99db 0x1a42678c6650cf9 0x19943474cf38c1a) (w 0x33de202852099eb 0x14c267cc477077d 0x1e142d44cfb82fe 0x310e62185a88f0b)))) (q (q (q (w 0x12d4584800707cd 0x33fe1d0869299fb 0x29f62cd8a7d1945 0x16e2680c2650be1) (w 0x24541584d038bae 0x192417a8ca29a0b 0x342629c86949a0f 0x13ca685c061032d)) (q (w 0x22f42c24d0d8696 0x140434d853f1446 0x164c46c87d88b0b 0x23660af8ac68d37) (w 0x179a563c48d1821 0x141c4034d0f87f2 0x14044474d1189fe 0x200a407cd11101e))) (q (q (w 0x1fea43cc8790a22 0x3941824d118a22 0x18fa321c31b0c86 0x11fa3c1c5a90f06) (w 0x21ea689c3bb077a 0x29aa43cc80f10f2 0xea43dc4eb07ee 0x48c4144d1587f6)) (q (w 0x119c23c87ea9a2f 0x3741a38c569a33 0x1f3424e84ef0c8e 0xee421688a498af) (w 0x2e760ec8b9c9a37 0x347627583f70d09 0x163a68fc6130d29 0x11042ff4d218a9e))))) (q (q (q (q (w 0x3b40a94d23886e 0x349e04688409a4b 0x1a4c694c667077d 0x38c65a4d2b8882) (w 0x10f602b843c996b 0x2a7a007c23b001d 0x15dc54a423b8cbe 0x2a7e2bd8caa952b)) (q (w 0x336a5fac57317e9 0x15d451f427184e2 0x1dae2ba876a947f 0x23d2557c57d155d) (w 0x15d44f948f58aee 0x2dbe2bd8b6e93e7 0x2f2a511c1d91445 0x1a8c2c4457b8af6))) (q (q (w 0x1f6e2ba87da9797 0x236a2c2c1d90b09 0x1a8c53048db8d3e 0x1f762be87dc94c3) (w 0x33921c2c5510709 0x15e43c44cab8af2 0x2cce2be8b328f13 0x2ce05980050169)) (q (w 0x2d60998007026d 0x2b6a099c5651539 0x15cc5fc41378ada 0x15ce2b7844c8adb) (w 0x298254ec56f1795 0x15d45164a618ade 0x2b6e2bc88c8945b 0x24254bc69f152d)))) (q (q (q (w 0x13d2048c6ab0d92 0x1c0c744f58042 0x14e429846c9800a 0x2fe62c985aa9797) (w 0x30ca66dc41f18d9 0xa022d9c02b0b66 0x30ce2fc8063052e 0x13ca672c4370851)) (q (w 0x18c3534d2d87ce 0x79e0f388149a5f 0xd5e371871706ad 0x17f42fd806304f9) (w 0x34c61e38a268e2f 0x2b1e29c8ac71209 0x16f2699c3a50d25 0x108c3534cb99972))) (q (q (w 0x10142914d35800a 0x34e620285f49a6f 0xf269dc4c909dd 0x345c3fd4d3d87fa) (w 0x34fe24686389a2f 0x2eae30c89cf1755 0x178a473c8e70179 0x170433a4d4187f2)) (q (w 0x351625386469a87 0x14ca6a3c4a714bd 0x120c5654d4982fe 0x1dd621287749597) (w 0x19a26a5c9cf0d21 0x2fc630d8d4b17e2 0x1a126a6c6630d01 0xb0c3f14d4f87f2))))))))) (q (q (q (q (q (q (q (q (w 0x2f2e2418bca9aa3 0xcd26a9c2251971 0x2f9c0054d5585d6 0x355e1b4868097cf) (w 0x2062471c07d11c5 0x71447a8d5982ae 0x34043d9863a9ab7 0x2d8a3d9c2eb0b26)) (q (w 0x1ec41564d5d8b9e 0x101443e47b18c76 0x5a46ac487590ea 0x34044e183329ab3) (w 0x270e17585930436 0x173421984bf0f21 0x18fc31d83ef0482 0xab42d585af0bea))) (q (q (w 0x24ac2c982651386 0x265c388879911ae 0x86c17583330e1a 0x43407e88028e1b) (w 0x20f4132884a8e23 0x200e07b84ee8f23 0x307a4e1c6a1119d 0xfc42c87ff0d42)) (q (w 0x357e35088d0983f 0x20460af81691021 0x210a6b0c1591025 0x1c4638887fd01fe) (w 0x1ff60ef81e10fdd 0x3f403d821b11dd 0x1ffc3f3885b1046 0xabc48a844c9087)))) (q (q (q (w 0x3206640869c9ac7 0x22726b2c3f71139 0x108443d4d6787ea 0x192c2d880dd0016) (w 0x13343e58d47113a 0x275c4f28d65077e 0x351e253853113d6 0x359654e808d117d)) (q (w 0x1142503c57d140d 0xcda6b4c3c9011a 0x55c5ce4d6b821a 0xbe617c8b229adb) (w 0x16aa661c2751985 0xba419c46bb8d76 0x8e418882069adf 0xd941ae812e9ae3))) (q (q (w 0x258a6b9c009000a 0x2344774d758cca 0x31ee2468c7a9aef 0x22426bcc8a110dd) (w 0xac447b884b0436 0x35ee12682d69123 0x7126bec5390365 0x162a6bfc16900f6)) (q (w 0xd4435a4d818a1a 0xd7c10746b586a6 0x361625689ac9b07 0x30aa6c3c7990be1) (w 0x323465c4d89883e 0x142428687389b17 0x363e2e7867e9b1b 0x16e2681c2231a05))))) (q (q (q (q (w 0x16fc4c14d918b7e 0x163c2ae8cd29307 0x193c3e684b09b27 0x365e08486a49b2b) (w 0x33226ccc25b0575 0x1d7c51f4d9b8ba6 0x367658b894a947f 0x195a6cfc53f1821)) (q (w 0x1bbc3564da1897e 0x2d563288b548ddf 0x26ca6d1c55b125d 0x19643494da58ca2) (w 0x36a6175871a9b4f 0x31f26d5c3930d59 0x1a7c6a14c7d914a 0x16bc1f785cc9b5b))) (q (q (w 0x175434245cd8b56 0xd4c10983329b5f 0x365e0818d969b63 0x27326d9c5990b55) (w 0x198c4cf49cd84ca 0x18ec6d0863e9b6b 0x36de2cd8ca29b43 0x18ea6dcc6071a01)) (q (w 0x1df410385950ca6 0x21c04086b09b77 0x36fe07283009b7b 0x18a26e0c65f0d25) (w 0x20a26e1c28d0522 0x15342c74dc58e22 0x3726492858e9b8f 0x18044d3805f18d9)))) (q (q (q (w 0xa4c14e85fe9b97 0x33e62388cf8853b 0x1a426e6c26506f1 0x18fa6e7c321063a) (w 0x2cc45784dd18b26 0x1e8e3d1860a9ba7 0x2c0a6eac6650c35 0xd8c6d74b0388ee)) (q (w 0x1f544e085f49b5f 0x1e4c2e64dd78b26 0x376604688f48f27 0x163a4dec4051379) (w 0xd6c6924ddb8402 0xbce3d282f29bbb 0x16ea3d2c8bf0b15 0x1b440b748bf8782))) (q (q (w 0x120c54f416f8d56 0xbce06882f28d57 0x1b4608688ed0e51 0x328a476c3c90e41) (w 0x17843424ddf8c8a 0xa6467445e1877e 0x32c44634de18542 0x16ea6f1c8251072)) (q (w 0x349c4104de58bae 0x276e4ed88009a4f 0x135438881010ff5 0x37a604681c69bcf) (w 0xd943404deb81fe 0x1dea6f7c6651bdb 0x2ed42fd4df18cb2 0x86c4a14b7796ee)))))) (q (q (q (q (q (w 0x1d6c28b84e29287 0x2ed64608a290f56 0x17fa55dcabb0db1 0x1fc3f44df3884a) (w 0x37de1588df590c6 0x37e606a84d101e9 0x1a126fdc6a50f39 0x180c55d4dfd930e)) (q (w 0x28fe51f829e9bff 0x15062a185410e69 0x150e10d8d05194d 0x1c763c3871d18f5) (w 0x205e65488170f55 0x313a122c2450c65 0x173c3424d05962e 0x380e35e829e9c03))) (q (q (w 0x233a702c365041d 0x8ac19e4e078a7a 0xcf6019811f0136 0x65a704c0730365) (w 0x20f2705c005000e 0xe8c7044e0d82d2 0x383e07781ae9c13 0x1eaa708c0ed0291)) (q (w 0x1ba46d94e13820a 0x2e3e1af8b8e9b67 0x385630a83a31999 0x21c6de8c231c25) (w 0x5ec0bb800a9c27 0xd9432e86809c2f 0x37b63288dec9c33 0x19fe1b385d70cfd)))) (q (q (q (w 0x18fa70dc0ef0299 0x1ac270ec2eb091a 0x2af43194e1f82da 0x387e0b58e1e957b) (w 0x2e061e08b81195d 0x1782485c90b1029 0x1b6c1ac45e19772 0x14d624185348db7)) (q (w 0x1cd2710c4870e59 0x21c0df86b31c0e 0x9945374e238102 0xbee16f82fb10a2) (w 0x29be2718d3109c9 0x1efc39a85c714e1 0x28a470986b30a76 0x20453781bf020a))) (q (q (w 0x23243e284ff010e 0x160a537c7d70eae 0x23243b68a6f0a7a 0x77440a4a6f89fe) (w 0x2a461328a909a63 0x148a709c53f1029 0x83a712c1670816 0x86c5fc4e278526)) (q (w 0x10140ac87dc9c53 0x14fc48b829e9c57 0x7740f187e0922f 0x35466a888328fc3) (w 0x1f863f08c390fc5 0x214e429808d1045 0x290a61ccc7910bd 0xdc23d4c7983ba))))) (q (q (q (q (w 0x206a716c0c7086e 0x7844004e2f83b6 0x140407f8bb49c63 0x38ce2888860976b) (w 0x4fe36e86cd027d 0x300a71ac0f71bc5 0xa5c58d4e3786ba 0x38cc3ff4e399836)) (q (w 0x78c0f587fa8fff 0x1f8c0f087de9c67 0x1d7c67b47df9c66 0x133c0794e33838a) (w 0x2eda71dc1ad0366 0x183438b4e3d883e 0x1ffc63c87f89c7f 0x1fb40b487e68ff3))) (q (q (w 0x39060e381c300f6 0x2ef2721c4530a5d 0x343c5d84bbd8846 0x9ee13d86009c8b) (w 0x215a30dcc0f0c35 0x34ec3344c0f998e 0x331e15f82068cd3 0x2b6e2c58adb0ed9)) (q (w 0x8ba4d4c5c11351 0xb0c5f9402b8056 0x290c457881897e7 0x391e2c9899a9a77) (w 0x218247ec8fd055d 0xfec01e4c1f983e 0x95c69e403d818e 0xc9e1938df89a7b)))) (q (q (q (w 0x379a6bcc2a51af1 0x15e46534de78652 0x332e2ba8cca994f 0x31e26cfc56b1b3d) (w 0x15dc71245718ae2 0x35a62bc8d6898f3 0x36026bbc57d1aed 0x1a7c3124d818ade)) (q (w 0x26a634f89a88c4b 0x2eaa4b7c55b12dd 0x15e46f54bab841a 0x37ae0ed8e2a8af3) (w 0x359245cc6a11171 0x15f4654456f8ade 0x15ae2b589169953 0x1d1a48bc03f158d))) (q (q (w 0x15f446247478aea 0x4fe0ef813e8afb 0x33da462c6a11b01 0x197c4b74ac78aea) (w 0x33de2bb8d7e92df 0x238a2b5c1dd0ad5 0x15dc17d45758aea 0xc61dd803085f7)) (q (w 0x290a2bbc15f1039 0x244c65348e381fe 0x1ec0ed829e9acb 0x360629c8dda9aff) (w 0x215642a84ff10b1 0x1f843f78e2f1059 0x37e61e08ad88fc3 0x17ca39dc73b07a1))))))) (q (q (q (q (q (q (w 0x92c7224e258a32 0x14b25d8cbb118d2 0x1e046694e2b894e 0x2cee59d83be8f03) (w 0x1c1437880010441 0xc2c11b80018dc6 0x2a441be82b3051a 0x20aa371c26511ee)) (q (w 0x23da382c8111ab2 0x78c55a4e2f80fe 0x39261c789b89c8b 0x2092725c12712a9) (w 0x9241174e4d9c62 0x7ae0f587e8845f 0x2002727ccb10565 0x25c69a4e518a22))) (q (q (w 0x14cc232894a9ca7 0x385c40a4e558842 0x6060c0882503ba 0xefa34bc6030d2d) (w 0x1bb270bc3d51252 0x2b6c51488630a72 0x32c43d246ed90ce 0x1fa452a88671caa)) (q (w 0x20942e0851117e6 0x3dc43588511002 0x1e961d38839075e 0x21444128a550dd9) (w 0x14e43b746ed89fe 0x1dbe29b85330906 0x46c09186ed10c9 0x46e1d380f70f4a)))) (q (q (q (w 0x2962376c5110b15 0x388c4b980cd0556 0x13fc284850d0e72 0x23d46ec80870b16) (w 0x381c3b686bd0f92 0x295446488c10fae 0x2144412886702d2 0xe9c1d7883910d6)) (q (w 0x218c3a4844e8f4b 0xf0470b88c11962 0x219427784f30936 0xebc3d288d109fe) (w 0xefa08dc8390236 0x119422f8b011c1e 0x2b6465e47a580da 0x218c0e4844f0782))) (q (q (w 0x5a440a87a51962 0xebc726882503ba 0x1af43a489a90fd2 0x219c46488c10f4e) (w 0x75c41c886b10a2 0x7ae0f5880095b3 0x17471682bd0fa1 0x156403687a50a66)) (q (w 0x32b441281dd102a 0x15fc43583af1c9a 0xe9c08d8ad903ae 0x44427f858a8237) (w 0x20437680030d9e 0x1db435e88f5010e 0x44652a88c91182 0x2194400812312a9))))) (q (q (q (q (w 0x219c46884ff0a22 0xca41d788250222 0x2c06488511072 0x382459581b08223) (w 0x1b3e01a80371602 0x83c03983a30359 0x1b3c0a4835b06be 0x4540ee881501d2)) (q (w 0xebc7268cad104a 0x15fc005811103ae 0x522088c11b074e 0x1b3a08dc0e903f6) (w 0x17ac54b46ed81d2 0x1704291851f0c46 0x1ada3d2c50d0a12 0x219c25388710b26))) (q (q (w 0x120c2d485910f4a 0x48c27984ef0782 0x13fc28888651002 0x1e9c3b187c91abe) (w 0x170446488c10fae 0x554030805f10d6 0x1e9627f88f08d6f 0x2c06d80e31abe)) (q (w 0xafc1ab46b78d6e 0x236c18887d10582 0x4ec2e083291196 0x147a478c86b1072) (w 0x13fc2c088651596 0x219c460876311e2 0x20940ee881502fa 0x1adc0aa83af1c9a)))) (q (q (q (w 0x46c117834c91e3 0x3841d78e4d0322 0x34c4412411b81b6 0x2b660c181791597) (w 0xd3c4d4811b0fd1 0x2b6446488cb0f4e 0x2c06d80e30f4a 0x21ac2e086b711e2)) (q (w 0x21bc1d381111072 0x1fe43fd4111875a 0x201208dc0f70246 0x48c3fd87ff115e) (w 0x164c1bb46b781ee 0x120c253880b101a 0x14cc29883ff084a 0x1fec3ff85590f56))) (q (q (w 0x1af407b81230236 0x1f544cb89c11182 0x3dc3d58d168237 0x1ffe24e864a8ff3) (w 0x14c2402ce1310cd 0x34dc431480b8ab2 0x6d2406c86d10ce 0xbf45ca43198632)) (q (w 0x446088887291e3 0x2b6625a83bb1a59 0x21b256dc48d1ba1 0x2e5643588710d36) (w 0x2fce43284ff1abd 0x345e4288a551049 0x1fa235bc12b0d6d 0x209467b8d2d88d6)))))) (q (q (q (q (q (w 0xf9c46086bd10a2 0x13cc25a83af0776 0x357c28886b70f4a 0x2446086bd17e6) (w 0x2fce1d388390222 0x345a56ccad909dd 0xeb45f94cf781ee 0x21b417d882497e7)) (q (w 0x13cc24e88de9a2f 0x144443286b70f4a 0x23046af86bd09fe 0x237e1d38bf30222) (w 0x2fac1df849f0015 0x1e945a888cf0a72 0x13fc28888650d6e 0x44446086bd11a2))) (q (q (w 0x2a35bc3a711be 0x234427f886513ea 0x2eaa46fc6b711be 0x27d671f89ab052a) (w 0x17925f9c3ad1071 0x237c4334d318c22 0x26ac14a8e3e91bf 0x37461e08b189a6f)) (q (w 0x3672707ce4710d9 0xc6c6144d9d8d1a 0x384e1fa83e69853 0x1e94279849b1c2e) (w 0x392c435800b0236 0x144427f8865075e 0x46e46f83a71abe 0x383e4358e0f10e1)))) (q (q (q (w 0x218a70bccbd10c5 0x388e43588710fb6 0x137a35bc6b710cd 0x38b629684831c2e) (w 0x391e03080590d4d 0x21ac4288c9d10e1 0x126c192860310da 0x1f5427789c10a4e)) (q (w 0xebc1d688390ff2 0x234427f851110ca 0x1adc1d3811b02aa 0x1a540bc83a48a4f) (w 0x1794294800b15ee 0x18344fa89a30bf6 0x167c1d386b70a4e 0x193a293c11b0222))) (q (q (w 0x38b2294c0e101c6 0x14e400580611c8e 0x13fc3eb8a290eae 0x179608d88df10ca) (w 0x13bc0918e511451 0x2c030852d0a72 0x237c29485e5094e 0x149e08d85270b3a)) (q (w 0x17c2f2c60d0bfd 0x44408d800b00c2 0x1e9446845278a4e 0x46c29380db01c6) (w 0x11ac71188668237 0xebc2bf8cad0a4f 0x219427f811b0222 0x219427f85268d6f))))) (q (q (q (q (w 0x11ac56c4527995a 0x3934091857f195a 0x52a46fc3af0ff3 0x237c07481230d9e) (w 0x39346568acb0d6e 0x75c088857f075e 0x15fc29346b78236 0x48c50487f88a4f)) (q (w 0x1adc1d78e4d0a4e 0x3652293c11b0222 0x1ade433859d1a2e 0x137c6b485c71531) (w 0x166470b88630b52 0x1df435b85e91ca6 0x724082810b0d62 0x219c4128a6f02d2))) (q (q (w 0x1f243ab863510a2 0x244c34e86dd0fae 0x219427f80410fb2 0x171e435857f195a) (w 0x1f3c28f838f1af9 0x21b432782650906 0x1f544af859d1a2e 0x23aa35bc82502d2)) (q (w 0x147c291853907fe 0x5a435b84ef0906 0x257c4288867104a 0x171c091806d0faa) (w 0x39340eb81110016 0xebc565857f195a 0x11ac70b45c78236 0x219427f86b789be)))) (q (q (q (w 0x3a407384830956 0x1d5c2e382fd022a 0x32b456583a70fae 0x15fc1d788391c9a) (w 0x171e293811b0222 0x11ac32784831019 0x1794433859d1a2e 0x2c685805f0222)) (q (w 0x257c2bf8cad02aa 0x60608d81810faa 0x17961a78bdd0ced 0x17941a6822f0291) (w 0x36c06a80e30f4a 0x23243e2818101c2 0x171c1d78e4d1072 0x35608d81d70a4e))) (q (q (w 0x383a0a4c41b07d1 0x27042cf855913ea 0x2b2c3eb87d512fe 0x46c06a83a7075e) (w 0x1d5c35b41818222 0x219427f88650fae 0x32b44058483094e 0x4440c08acb0afe)) (q (w 0x246c08d80d5075e 0x46c06a83af1596 0x218c2c98d3881ab 0x20540f487e88237) (w 0x3561d680d48303 0x8720f4c4911c41 0x354439422f85ca 0x171e5cc8d328a4f)))))))) (q (q (q (q (q (q (q (w 0x26945db83e10b3d 0x1ffa2f2c005083e 0x127427746b78cbe 0x52a3fcc6c10d9f) (w 0x63429947ff8996 0x126c36048df8836 0x246e6f38dc491d7 0x119c22d896f0d81)) (q (w 0x2b661d4883894df 0x2f761de84a11469 0x2f5264ec0a503a9 0xf6c2764bd5824a) (w 0x2d060c38b409a17 0x163a44ecc6f1139 0x12745354d1783ee 0x19646458da69a67))) (q (q (w 0x35f62b0858e9ad3 0x131c2668aad1421 0x379e1d88c729b8b 0x2f72707c42d08b1) (w 0xf844d24e2193de 0x54418f80f49c47 0xfc4644e2d8296 0x39464ed883e9c97)) (q (w 0x3956012802109e5 0x20ac4138a2d1061 0xfc0b4851e9caf 0x396e457875f1cb3) (w 0x200443485111195 0x397601f8e5110e6 0x1f7c40387fd1059 0x1ff601f88c28fbf)))) (q (q (q (w 0x205440081d91049 0x28a601f8a289cbf 0x1bf601f821b0df9 0x395a536c5dd14d9) (w 0x24c0054e579cb2 0x398e06e833e9cc3 0x13ac33e85b10c8d 0x399e47b886c9ccb)) (q (w 0x20c2734c27d0bfd 0x304440e4afb95f6 0x3162735c03f145a 0x39b65ea84ef0256) (w 0xfc3ea895f1cd5 0x120c43188671cd7 0x249429c83f509d6 0x259c4374e6f8ac6))) (q (q (w 0x39c61ed88f292cf 0x156c737892f12cd 0x39443d6883e9cdf 0x28b44364e73807e) (w 0x258c29c88671ceb 0x39e629c8e749cef 0x206a73bce7710c5 0x13ac0af83c11146)) (q (w 0x257c3a48483158e 0x10143ea88c11cd6 0x218c433886d007e 0x39ae737853912c6) (w 0x2cec24189631cf1 0x219c43185670aca 0x39da73cce6b1cde 0x167473684831cde))))) (q (q (q (q (w 0x21a2736c3711cf2 0x2a544164acb9596 0x193a43ac88b10ea 0x39de2778c5901ba) (w 0x1f544af88cf10e9 0x13bc0918e769cf3 0x11dc5804e7b8906 0x39e601f8e789cfb)) (q (w 0x2bee01f8e5915f5 0x2bea73cc5391cf1 0x14e459d84831186 0xfc2b2856712c6) (w 0x395c73d8e4c9187 0xdc43ea895f10ea 0x218c461859d007e 0x39bc4b185391cf2))) (q (q (w 0x21d64338e6b1cda 0x230e07481170295 0xec41df83af18cd 0x166c5af8445163a) (w 0x229c4b94afb968e 0x20fc608821b0906 0x21ac439881510de 0x1f243ea895f007e)) (q (w 0xebc01f8c118fae 0xec41df883908e6 0x2bec29c855f0ab6 0x259a633c86910ea) (w 0x319c72bc9631b46 0x120c67b84ee98cf 0xdc43ea895f0a3e 0x319c29c803f1022)))) (q (q (q (w 0x183458b4c679cae 0x395e2b1886899ef 0x2c742b44c6798ce 0x39ae5a3859b088a) (w 0x15a2633cc6710cd 0x39b62638569887e 0x39e62bf8e6f94d6 0x39e45e4c3b91791)) (q (w 0x39e62bf88751cd6 0x15fc4b18539119d 0x233a633cc67007e 0x39fe29c8e7b807e) (w 0x2f22740c9251cdd 0x2d1c7408e8388e6 0xfd445b4e818c1a 0x3a16735892507f2))) (q (q (w 0x249401f8aa51035 0x2a9629c8a6b0906 0xec40958c111071 0x28aa608c03f11f6) (w 0x13ac2418c111022 0x3a047428aa507ea 0x395c01f88750a72 0x259c2b18e80954b)) (q (w 0x2a944334c1192c6 0x39e4552c8751822 0xb4c0a981ea9caf 0xe8c107824d049e) (w 0x33dc5a583a10356 0x75c30683bf12a6 0x34920d5c5650ace 0x92c0c2820f006e)))))) (q (q (q (q (q (w 0x19246568e4d116e 0xf642de86150d12 0x75c5a3859b15f6 0x37442d641858afe) (w 0x20fc2e0821b1cba 0x20e4435887310de 0x1f5c3e4857f0762 0x2c040c28c11075e)) (q (w 0x319c5528e570356 0x1822127c03f10ea 0x18ac54a828f0802 0x1e9c3b18509195e) (w 0x23244608a610b82 0xfc412887310de 0x14e4127886310d6 0x6141f58c110bd2))) (q (q (w 0x2a9472b81ab1602 0x616433887518ce 0x196433e83f91249 0x19647368e64849f) (w 0x15a22d6c185049e 0x93c2d6859d163a 0x12ac19f45ad830a 0x32242ce887b0c92)) (q (w 0xdc42d68b010baa 0x61432c867d12a2 0x16b632c8a7c867f 0x31d4501831d151d) (w 0x19641b8824f1792 0x21ba304c4c712a2 0x21a446788758d46 0x7ac43448c9807e)))) (q (q (q (w 0x6b403688c903d7 0x2c1d0831f02e6 0x4ac09481cd06d2 0x20b2464c4ab1632) (w 0x39ea467c87d1cb6 0x233e07b88cf10ea 0x39341b28e15041d 0x322446488cf10d2)) (q (w 0x158c58085db07ee 0x16b443d84830c12 0x287c4a88539067e 0x6160c286590cfa) (w 0x2d14279802718bd 0xefa19fc59b07b2 0x18263068b4b12a6 0x22b430187a7195d))) (q (q (w 0x164432085ab0d22 0x205455f8824915b 0x232601f886310da 0x29aa0c2c18510a1) (w 0x2fec43548cf898e 0x1f9253ec87310de 0x20fa547c7f10436 0x32c44358aa58dfa)) (q (w 0x2bee01f8e32957f 0x1142278c48309e1 0x28b44898483114e 0x39d2453c4050fb2) (w 0x88c6f24b478906 0x113e01f844e8447 0x2eda5a5c2470b75 0xe9c0c24bfb8b22))))) (q (q (q (q (w 0x224c10d884c9823 0x2e9450f8d569127 0x2ac25d2c4c7099a 0xfc2b78a9d01ee) (w 0x1f5e01f87d68adf 0x24e601f89391bd1 0x2ac61d588c910cd 0x28fe40a8a3f10d9)) (q (w 0x368c29c89671561 0x258c4644ab1830a 0x2ac40c283ab0a72 0xcfc1df48c990ce) (w 0x39ac58e855f0752 0x1c02558c1850b36 0x21bc3f48d7900fe 0x86c2e0847518cf))) (q (q (w 0x21ac439886f124a 0xea441c886312ce 0x232455881851b46 0x2f247374d57907e) (w 0x23266ab88c91562 0xeac27783a91c69 0x14e44368a2d0906 0x15ba516c03f10c6)) (q (w 0xeac43788251962 0x15942b385390c12 0x158c4348863073e 0x61451683a91072) (w 0x23242b1886712c6 0xcfc5a38b3a8adf 0x182601f88a6867f 0x269c1fa88ad09d5)))) (q (q (q (w 0x170438082bd018e 0x182443681ab10de 0x1b419f886b0436 0x230c41c800b1962) (w 0x393473880370752 0x15bc0eb83ab195a 0x21cc41f88691602 0x159c29c886710c6)) (q (w 0x258c0c2839f0aca 0x28aa0d5c8c90ac6 0x183466c433f807e 0xe741cc820e8adf) (w 0x6145d285688c13 0x31d2453c1ab049e 0x61446788ad96b6 0x23265e481ab0cb2))) (q (q (w 0x232473284c71159 0x229c4a88a1f06ca 0x6ac32c8185049e 0x19f42b18cd4849f) (w 0x15942b18ba90cb2 0x6140d5824f0ace 0x233c67e41859822 0x70a0d5c18514d6)) (q (w 0xfc0e341c3807e 0x93e01f84de838f 0x161a26fc03f0b15 0xfc0e24587807e) (w 0x72601f81c8838b 0x147a290c03f0a41 0xfc28e451f807e 0x162601f85888a3b))))))) (q (q (q (q (q (q (w 0x13922c1c03f0b05 0xfc27344e5807e 0x138e01f84e289cf 0x1382291c03f0a45) (w 0xfc22644e1807e 0x112e01f844a889b 0x231a228c03f08a1 0xfc477458b807e)) (q (w 0x22b601f8a36914f 0x290a463c03f1569 0xfc3d648c9807e 0x23be01f8a5c8f5b) (w 0x1a7246ac03f11a9 0xfc3ea469d807e 0x230601f88c08fab 0x29223ecc03f0fb1))) (q (q (w 0xfc5944a2b807e 0x28de01f8a58945b 0x2c9a3d5c03f0f55 0xfc4684a43807e) (w 0x236601f88d891a3 0x2dfa34dc03f0d35 0xfc45c4a49807e 0x1f1e01f87c69173)) (q (w 0x2e7246dc03f11b5 0xfc6b14a59807e 0x2ac601f8d5a94bb 0x1c6a421c03f1085) (w 0xfc6b6471b807e 0x2c9e01f8d5e956b 0x27324e1c03f1385 0xfc6eb49cd807e)))) (q (q (q (w 0x2cee01f8c809653 0x150a4a1c03f1285 0xfc6f14543807e 0x2dfe01f8e06968f) (w 0x4fa3e7c03f0f9d 0xfc5da413f807e 0x2e9601f8c04973b 0x23f25d4c03f1b51)) (q (w 0xfc4c648fd807e 0x2ed601f8d3a931b 0x238a602c03f1c81 0xfc46548e3807e) (w 0x205e01f88169197 0x2e5206ac03f01a9 0xfc4064b95807e 0x44601f8110901b))) (q (q (w 0x24f23e8c03f0fa1 0xfc52a493d807e 0x304601f8de894ab 0x39123b7c03f0edd) (w 0xfc2934c75807e 0x149e70188c0807f 0x198c640ca570d1d 0x34ee3ad84e499ab)) (q (w 0x246e388891b1041 0x20526abc33b11fd 0x210c41e4d5b83e6 0x19644868bac9087) (w 0xf243c284509abf 0x20fc1b188009ac7 0x77c3f44d6d81fe 0x1f2c3e48a929b53))))) (q (q (q (q (w 0x2a4e1ff844b0e8a 0x27ba49dc93b09cd 0x18b45504dd788e6 0x257c28f4de388da) (w 0x22bc6b04de58daa 0x1f40e34d618386 0x380e6fc844e9bd3 0x1cd2703c06d035d)) (q (w 0xda2285c50b0a1e 0x4b460c450f8642 0x38d6046844e9c67 0x1a041a683a70c85) (w 0x390629e85888c87 0x113a722c43708f5 0x32242f14e5792d2 0x396e0ab81c48bc7))) (q (q (w 0x4c272ec0f90d65 0x137a098c0050012 0x3044732c6d30eda 0x12f4069872c9cd7) (w 0x39be11c82ac9cdb 0x2d0a73ac4a9148d 0xd7e11285d306be 0x16225a1c6631515)) (q (w 0x392c3b64e798fa6 0x1a8427f85831d03 0x3a1e36e869c9d0b 0x5cc0d74e898392) (w 0x99451b4e8b80da 0x137c3e9844e9d1b 0x3a3e3518b9c8fa7 0x14ca455c2c31155)))) (q (q (q (w 0x2fd44334e918312 0x3a560ef88009d27 0x116274bc95f0a45 0x1d8429149819302) (w 0x251c4f94e998c7e 0x123419f4947994e 0x3a6e49d81c893e7 0x2bc2549ca930b3d)) (q (w 0x1b4274ec47708e2 0x1b4274fc2eb02ae 0x5644854ea185d6 0x1234291490b82d2) (w 0x1a0418e86929d47 0xb3441c4ea58cca 0x1d7e3af85229d4f 0x182a3c4c5930f11))) (q (q (w 0x37d450c4dfb9bf6 0x3aae21c84289d53 0x712756c2b11071 0x21aa757c74b0dba) (w 0x3ace1e48eb1950e 0xc341e6821d04d5 0xddc025828b01a2 0x18e431f85a90b56)) (q (w 0x1f242918d390bde 0x1d144af89c1132e 0x3ad620285930e86 0x395e03e8e571bd1) (w 0x3ade1b183af0405 0x21a275cc46712c5 0x3af63608ebb90ea 0x322c3494ebf933e)))))) (q (q (q (q (q (w 0x1a040a383431d83 0x198c6e28921190e 0xeec4b38ebb1772 0xaec57f83b29b8b) (w 0xd0c22b85b306d2 0x19f426384ef09d6 0x83c14a8299073a 0x198c50f8681063a)) (q (w 0x20fa2d9cdc51d72 0x21ac43688710e1a 0x18642d9868e8e1b 0x1a0450f831d041e) (w 0x3afc6e28eb90cc6 0x19f431686908b67 0x371475c86630b66 0x2d6c34845b39d7e))) (q (q (w 0x1dec4384b5b99d6 0x33ae75c89668ef7 0x267c6e2c6630cf9 0xad416c4eb98c62) (w 0x3aea75ccceb1d72 0x156c5764ebf8326 0x3aec230845b1d7e 0x198c4804ec3888e)) (q (w 0x140538d2e9d8b 0x2d6a140c27f0502 0x295c697c6330bba 0x198c2d98ec50502) (w 0x3b0c75c899f1686 0x2ba4340428199d6 0x3b0e1d783689d73 0x3ae2762c3671c09)))) (q (q (q (w 0x24043498ec7943e 0x3aec75f86630ab6 0x1a42764cceb088e 0x198c4808ec79d8e) (w 0x3b243068ceb133e 0x18c433e42818502 0x21a42c288149d93 0xd8c1d78801104a)) (q (w 0x16161a7866b0e1a 0x20944388ea1107d 0xec41d68cad1022 0x1f2c1a785851072) (w 0x18743478b011a9a 0x167443385b310ca 0x2d0c3318d2f10a2 0x11741df86631d92))) (q (q (w 0x295c2338ceb08c6 0x118c22e83bf0cc6 0x57c4ac458599d6 0x20e441f88150436) (w 0x214400382310576 0x18c416f833b1aae 0xe3c22a834f16b6 0x35345c6867d0c96)) (q (w 0x33642ff8b01098e 0x26ac30689b30b3e 0x198c5a1886b0b0a 0x118c22e8867077e) (w 0x19f2140c28119d6 0x176c60044559aea 0x1c3648388708b0b 0x2752483c1f71d81))))) (q (q (q (q (w 0x3aec0fe86631916 0x83c5c38aec92b3 0x287c340895906ba 0x24842ad8ceb0cc6) (w 0x111c230845b1d7e 0x1f0a1aec2811d76 0x20924acc1590ebe 0x198c41f8959120e)) (q (w 0x3adc0eb8ebb0ab6 0x219c2d988651242 0x198c340835d102a 0x111c1408ebb1d7e) (w 0x25ba1aec3ff19d6 0x120c24688711466 0x2ba434949079d76 0xd74576895996ea))) (q (q (w 0x241c3408a1f0ab6 0x16cc43288671772 0x118475f8ceb0cc6 0xa0475d845b088e) (w 0x198c2a88a828503 0xd7475e899f06bb 0xd961b2868686bb 0xd7414045b39aea)) (q (w 0x714412428199d6 0x26ec107435d995a 0x16a430f85ee93ab 0x5a46ad88248c3f) (w 0x37342bb4b5b82be 0x24a443345779102 0x11ac2348eba99d7 0xe341d942818502)))) (q (q (q (w 0x353614088629a5f 0x124e24982ef1d31 0x356e13482611bf5 0x2d62249c16b0925) (w 0x23fa6fdc6590d12 0xc54072820f06c2 0xd864b1895b0c8e 0x1ec610d82eb0f61)) (q (w 0x214247fc2811be9 0x25f44284e99874e 0x1b7435f835d1d22 0x19442c986390f72) (w 0x21b42418155071e 0x14b462a8cd90d1e 0x11f42208c4f1662 0xa040188bad10e2))) (q (q (w 0x21b2018c9631d76 0xe3c69b837d04ca 0xd7642882a51d76 0x167c2ff82b519d1) (w 0x33d4107447d8b42 0x3aec4b182c9059a 0x2004080883e92fb 0x21445ad89b8975b)) (q (w 0xa44145837c9373 0x3a862af8bea99eb 0x93a655ce171955 0x7fc2c74adf95be) (w 0x147a75ec5631d6f 0x257c51188011b02 0x2fd43ae87550dba 0x3aea3aac159091a)))))))))) (q (q (q (q (q (q (w 0x16b45294d8188ea 0x24945538a110882 0x21c44a886591b02 0x259c75e88150eaa) (w 0x2a6422647559d76 0xf0c3ab891309c6 0x395c36b86d90796 0x20526c0c07d038e)) (q (w 0x75c0ed858f0ac6 0x3aec3aa87e91b02 0x36065ba886c8eab 0x10dc0fe88151bd6) (w 0x24941df820f0b1e 0x251c4358daf17de 0x21c46f78ebb00fa 0xd8c340866312a2))) (q (q (w 0x43441f80ff1002 0x24924a3c9670eaa 0x3b066ed8ebf88ea 0x20044a38ec98fd2) (w 0x1d5675d875501fe 0x25624a3cebf1d75 0xffc765c681143e 0xffc4ac4ecd90da)) (q (w 0x1a0450f880d0a46 0x198c2898281120e 0x1b544af8bb912ce 0x11bc66988011446) (w 0x20540ac89471bb6 0x241e75d89671d7a 0x2dd44a3cdef041d 0x21b470b83ff17de)))) (q (q (q (w 0x37ac56782030fba 0x259c140819902b2 0x241c3f484d50372 0x256675d858f03ae) (w 0x58c3b385470a3d 0x11342008a2f0e56 0x135c1e5895f1226 0x71c72b86d50db2)) (q (w 0x200407f850509f6 0x75c4ac881503fa 0x1d5475d88750b1e 0x141648387e900fa) (w 0x2b3c14f84d71bc9 0x158c40a81db02b2 0x1fa403e85050a72 0x135e75d8755120e))) (q (q (w 0x234282cbf3107d 0x1d9436e81c514b2 0x24940c28b508a8f 0x21942898ebb0502) (w 0x198c766475589ae 0x244c6698ccb0896 0x70c56786d90fd2 0x13bc27580f70782)) (q (w 0x75c4b384d710ca 0x56475d87550b1e 0x1d9e76589668ecb 0x83c6698bef0405) (w 0x2dd43b386650cc6 0x1d9e75d858f12ce 0x2c24279814712a1 0x1fa41018acf0782))))) (q (q (q (q (w 0x219428981b919a6 0x1d542c7896709ae 0x241e0ac81991d76 0x203429183ff0ecd) (w 0x20042a385130502 0x241c6898bb90402 0x6640ac87650906 0x75c4b381b90502)) (q (w 0x151e75d87550b1e 0x25942d682551a81 0xf044368b0912a2 0x144c3ee896b080a) (w 0x75c4b384d710ca 0x7fc3f482811476 0x1d542c78547102a 0x29d434a41ff9d76))) (q (q (w 0x7fc4858da716a2 0x1d542a388151476 0xa0428984d710ca 0x11320ffcebb12ce) (w 0x3dc03e8de912d2 0x126c66989fb0fd2 0xffc298858f03ae 0x15ec6b644d78a66)) (q (w 0x11343a586dd1bd2 0xefc3f48d4f00fa 0x163c0eb896719a6 0x7fc482843707fe) (w 0x2b5a2a3cebb10ea 0x21942a386631472 0x14cc75d896709ae 0x7fc4338875120a)))) (q (q (q (w 0x11bc3b38aec89af 0x3aec4b38ebd08ea 0xfe42208aec88df 0x12cc4b28a8d1b6e) (w 0x139c70b846f1a26 0xa04241852b01c6 0x322a071c86512ce 0x198c6898a1d0402)) (q (w 0xa04071852d0a8e 0x219443381b912ce 0x75c0e186d70eae 0x21d40ff89050b1e) (w 0x38e26b81551d76 0xffc226808d17e5 0x2e0c5cc820e8eab 0x2e2468984b30cb2))) (q (q (w 0x120c2738e1708de 0x38c3aa852d1856 0x1b5c36c87571226 0x6e44b382810386) (w 0x24142c781d710ce 0x55475d887503fe 0x2d3a071c86509ae 0xd8c68989510a8e)) (q (w 0x434400883f1bb6 0xa0443280e301fe 0x7fc482886712ce 0x80a071cebb10ea) (w 0x11be091812d1232 0x214434982eb17d1 0x3aec2c78d49034a 0x21422a3c52d0906)))))) (q (q (q (q (w 0x237c31e875585d6 0x353c0058651077e 0x80c0a381210d02 0x13cc237883f0a8e) (w 0x25ac36a83c1132e 0x21c466987e9155e 0x30ac71584830936 0x219c0dc89670a5a)) (q (w 0x7fc482858f03ae 0x135c0aa8ebb10ea 0x14ac4f0446f81c6 0x135c071846f00c2) (w 0x37da071c1ff10ce 0x8cc41241ff8502 0x11be75d854d01c6 0x252226bc0e313c5))) (q (q (w 0x16ec27d8bad1c2e 0x3243598735075e 0x7dc40088650966 0x25941fa83eb1a26) (w 0x259c21b847f07f2 0x7e414088391bea 0x2b9475d854d0b1e 0x844017806900ce)) (q (w 0x1b340ff80bd0176 0x37d4226874b128a 0x14c426b88391142 0x10dc23f83f508de) (w 0x75c437828107fe 0x7dc40081f3102a 0x15342c781f90fd2 0x27c407188251d76)))) (w 0x209475d854d0b1e 0x2f81c6 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(7,1188999232510689289),(21,1035937327380496551),(23,131956093231183),(24,37555234685434904737244954295712210958),(30,435805674616520401644369838214),(31,9150620989088540393569),(42,6494024117452704669832),(59,544755278406032920444406988938),(72,23575750664013640577925126),(84,96217938935951),(89,927837191354318991),(90,963870386419859607),(106,74961887142613322904313953),(113,131950053023775),(117,64383048328715367900954771),(136,74962256289190918019350625),(141,109415387251655096578826282),(152,963857191877664907),(153,1094492921246490777),(155,12618009843415447429145),(159,130869503709918554684006414),(164,8080597252170094690443),(167,69521130735134064464044180),(183,27202970889757340920266758),(192,85771571437601),(194,1094496220117393614),(200,981886983952629915),(201,15101231182),(213,8486497689285240144072),(225,1288047087694594070),(226,1288047087694594062),(227,1288047087694561294),(228,1288046537603203086),(243,85768416796697),(244,34759827421229969580310534),(245,123155504037921),(255,11142482009788632129574),(259,222104838832168),(267,13208413748962376736809),(270,31131758528153741401669642),(273,1121523314097250473),(279,2332732137901572505995236178280458),(281,123709823377563),(285,133606502260949),(286,891425031574052344718489616454),(290,1085497268139008167),(295,1540279456911474758),(296,136901547139241),(309,17531121683048928624328710),(312,1085496716369977517),(317,1058470170803527819),(320,1695873),(334,129206173704365),(335,10551947455322220896270),(364,131953275027600),(365,1914056233065988110),(366,1080963428250878096),(368,17833685210871661313736710),(377,34456525915544701768908806),(380,133605830910133),(381,601694174053453080856019460127),(396,66497856869826268782346380),(402,1117025764334338260),(403,134700644655253),(414,8523328107792261324935),(415,576511335945879578),(427,2103172047373022330904),(430,777494657245019666799711871002),(431,72846303851798961763590289),(432,604188189753744392773382275201),(434,1121530463204581529),(438,136351858475160),(439,120410080493651),(443,7505387856700126030729720984199195),(450,1094498968963555515),(475,216059672625224),(500,986399382491603098),(519,32039633624114613744893962),(523,13288783958),(542,111611974123661),(549,183623744045126),(550,183623744045070),(551,183623744012302),(552,1504245711217672206),(554,1121523865597943937),(574,75264561580639609352175791),(585,4243192539749424783379),(623,1585337444088872992),(624,12617969311018801217558),(625,1540279456911474710),(626,1540279456911376406),(627,1540278906820018198),(632,118207566995527),(634,118211594018951),(642,442414),(645,1837521980254421017),(647,1103483625746530456),(654,1558296054712647754),(655,1558296054712647706),(656,1558296054712582170),(657,1558295504352788506),(659,4722776328030002585614),(660,133605830647955),(666,990912328102002771),(672,1837521980522823709),(673,31133049944360137064308750),(677,8929282601297611768013),(688,123709890822301),(692,1008927827197329564),(693,4722803382063359827982),(694,12618090910408166268998),(695,132506923368636),(696,10551974491763392094230),(697,1504255607157899278),(698,38688983890906357032017937),(699,52176945458194211648724393209652174875),(700,86441406191725022686732313),(701,10551929453568162258958),(702,4722722284834474115089),(705,1585337444088905816),(706,1121528814273011913),(707,12987084341976316444704),(708,1585337444088905760),(709,576478346570022926),(726,1121529913650503865),(729,9187523506978356928641),(739,1098999267841179804),(742,891425031574052344718489354278),(751,1085494518957547689),(752,9187559539075454533801),(753,8855486620552029077654),(754,599234011486632664189098901639),(772,12685107368),(781,1099010266178748593),(783,7343118680582060154419973536170054),(786,13577348635934797389872),(801,9187428909396083916950),(806,136905574113481),(820,9150688575523980214422),(831,1121530463137374361),(833,136905573867704),(843,134155184078957),(845,4722884455657577693222),(846,3539072),(850,213856219643910),(851,8486466158039661658246),(852,216055242899462),(853,12618523254323059023903),(854,213308745809960),(855,34456525915544702910005266),(856,222652312666118),(857,224851335921670),(858,1842038771873669164),(859,133605092925618),(860,1896072624640409638),(861,1400676665629884454),(862,3514655),(863,3547451),(864,15101231311),(866,3350797),(868,837756402579759239),(869,3514641),(870,3547409),(871,133605092925590),(872,26296202859679909463449626),(873,3383583),(877,4427475311459307946008),(878,3547423),(881,3501628076212217737214886696519013108675723278),(882,218256548134952),(883,220455571390504),(884,3187043),(885,3187015),(886,48362825755862776908226697),(887,162181455118376),(889,162179173138438),(890,32038452888361113923944458),(892,128650578813027),(893,986406525961584774),(894,4722830383870988599310),(896,38689795660229544629288974),(898,981871590654828571),(899,213310893555784),(901,1697887849535553558),(902,136903291977842),(903,3449143),(904,963870386016215063),(906,3547447),(907,8707921672960638042284),(909,576493741612089370),(910,287236849089221411937397956634),(912,13208332681418425950255),(916,10551929453568162258970),(917,218258695880776),(918,3099395317538511470598),(919,3285347),(920,3318109),(921,222656742391880),(922,224306009833544),(923,4722762847470307696671),(924,25995004526041467670028294),(925,15052930516600733884422),(926,136905641001160),(928,3383631),(931,4722776353871411855374),(932,3514703),(934,3187027),(937,3383639),(938,102262299353139),(939,3449175),(941,3514711),(943,1292583126337929242),(944,3039579),(945,3514715),(948,1824024375511933004),(949,12322906983029065572431),(951,4442347877523953975019148354519062),(953,3023201),(954,1058466323049701515),(956,2842959),(957,9003029041347177382002),(960,1013428124396994705),(961,34760454700612563551961138),(962,1508763056686776390),(963,11585073225236054728730),(964,2332742055024220923773504356761679),(968,8633913996085943459883),(969,1010267275345448851108805279782),(970,968389382498336903),(972,3481963),(977,4132561606655254822952),(978,945838393240854617),(980,3481969),(981,576478346570055702),(982,576491542320398358),(984,2353044271366085089298874074783786),(985,287236849716500806075570118703),(993,86441553801710807428620317),(995,36574175471427282584936465),(996,3449191),(997,133605831188693),(998,133605831123122),(999,576493741612023834),(1000,576527280341049392),(1001,38689205292378635859394574),(1002,3408000),(1003,3440768),(1004,3473536),(1005,38689869442725882091987023),(1007,1008893188151312417),(1008,1008893188419747873),(1013,927828394320977935),(1020,1094498418939256982),(1022,2842752),(1023,7859263322892843270280),(1025,14430126103),(1026,119857237205085),(1029,120410617389210),(1030,12766200861180406939674),(1031,1117015863091470423),(1032,711654509138894875),(1035,4178636939805184104210838994542614),(1051,6715398548333900587023),(1053,8264925050529462878257),(1057,38219077857660543034895253730585075744),(1060,8486321992267675230262),(1065,7600896314764337471503),(1066,8265105217604838694970),(1082,16107184225),(1084,1117015867252736089),(1085,1049465171444646094),(1087,8486484158686758821927),(1096,747786514375139103323181146126),(1097,8855473083357954695207),(1098,8929260079443331440723),(1102,8966158071747718054092),(1103,95665095319569),(1104,95667176218673),(1105,1504255607157899334),(1106,113813011112078),(1107,14508844000472858901004302),(1108,1499166),(1109,11142342353119804121105),(1110,16926990841650492131688462),(1111,10551947470165694996502),(1112,6420237140058287759494),(1113,3449209),(1114,8264979067335235330075),(1115,1094503917638443206),(1116,4464634536726706454560),(1117,13872496542763753201752),(1118,2892063),(1119,127558852329543),(1120,3506304),(1121,7932820613957418115208),(1122,12987052816778052313120),(1123,1585329197751664672),(1124,10551803340134145040406),(1125,576527279736946744),(1126,1058466873409683663),(1127,8486497687635838484680),(1128,70375254458400),(1129,3099395317540793450536),(1130,576527280542253112),(1131,3481959),(1132,4722780864068108902429),(1133,544999334170386520),(1134,9150666051479267770566),(1136,14228775057),(1137,86441406101644783734988825),(1138,129758144512043),(1139,13613913316773089886216),(1140,11142297321521979711530),(1141,1013430327111737551),(1142,108202661326189092844003375),(1143,4722911466257004249113),(1144,1094498968963309715),(1145,118210788794503),(1146,10551947470165694996494),(1147,11142315338119512449038),(1148,1094477525801844870),(1149,14430052502),(1150,14508844018487257410519054),(1151,79173494628367),(1152,16375980203),(1153,1616823056242884630),(1154,14831845466),(1156,132506923581642),(1157,103909955985435),(1158,136905574195401),(1159,7932820615056929751176),(1160,3514721),(1161,3481935),(1162,2744623),(1163,104580237375512742778593309),(1165,963870386419859479),(1166,3416379),(1167,123709286899916),(1168,15101190304),(1169,123709890977999),(1170,15101305032),(1171,128658296430691),(1172,120410416455834),(1173,3481903),(1174,1396217593001721878),(1175,16175079636),(1176,15101173920),(1177,986375739971616902),(1178,120407194820742),(1179,1292563332980850710),(1180,195611453197918226425913270294),(1181,1292580927314640918),(1182,26599578080260235488083990),(1183,2547999),(1184,15839494205),(1185,4722830383871055749134),(1186,3547439),(1187,136900741759129),(1189,14832853192),(1190,9150593984536427307062),(1191,2892119),(1192,16712097976),(1193,14430126281),(1194,120410952876179),(1195,87420973473870),(1197,136905506963634),(1198,1094504467595583658),(1199,3416411),(1200,1121531013564801249),(1201,16644833409),(1202,16712098024),(1203,16644964481),(1204,2744607),(1205,2914900833214291722257),(1206,2941271),(1207,8966198612391372693708),(1208,133055537406035),(1209,13208413754460270542886),(1210,8633787858466026315806),(1211,118211795402899),(1212,129206173802669),(1213,131956429463696),(1214,8707872130065598111873),(1215,3449203),(1216,8634058125027579117706),(1217,132502963200105),(1218,136351858475181),(1219,833263249520951440),(1220,986406530055766216),(1221,616564261504849560192244039702),(1222,4722911480553876947000),(1223,118208171532426),(1224,932353984919879819),(1225,1918659564040838266886),(1226,32340684347767820887670790),(1227,3416435),(1228,11142315338119445266446),(1229,916185044975410292786373419106),(1230,990912328639144095),(1231,16174973135),(1232,85222285721734),(1233,129207784136843),(1234,1058466322848465038),(1235,129207784038539),(1236,13577348635934461386769),(1237,132506923581610),(1238,990912328639144083),(1239,16376365117),(1240,14764908605),(1241,134156593750236),(1242,120410617757896),(1243,986406529451647123),(1244,4564002723179489224994332432891951),(1245,15839494325),(1246,109411771653779054783848495),(1247,16376365165),(1248,3416427),(1249,66526963793952),(1250,1094495670428672202),(1251,1103514963975757970),(1252,66195662330929307807113371),(1253,35063092006408789468790858),(1254,4722848401019082522671),(1255,9150688575525389566132),(1256,13208990287230585815110),(1257,1058466323049865370),(1258,129757137436840),(1259,133605361377430),(1260,968390482010407062),(1261,136349642858551),(1262,113813077803094),(1263,16712106089),(1266,1094495120404332698),(1267,1040449725315760270),(1268,1058469622188712090),(1269,120410617782426),(1270,968390482010407111),(1271,123709890977992),(1273,4722884447410435317786),(1274,74962330125735402235445422),(1275,7933045821426375999626),(1276,14228750535),(1277,118211728728214),(1278,102261762416683),(1279,129207314784410),(1280,16712007797),(1281,121510196502728),(1282,995413729310507158),(1283,23879015370781403396653070),(1284,118207903088787),(1285,1302582),(1286,1302586),(1287,16711065705),(1288,1121530463741853896),(1289,123709823377559),(1290,1013427028307992727),(1291,1914089222441615402),(1292,1302574),(1293,1094498968963555482),(1294,134155519877308),(1295,16712106153),(1296,118209782145162),(1298,124807925784691),(1299,27506272503542194532073478),(1300,576514084792107040),(1301,35063091961364546388115530),(1302,15090940898005362073618),(1303,27506161805062804009533446),(1304,15503794342),(1305,1099011915513651410),(1306,8634067138824709456076),(1307,576493191252230170),(1309,1080987619922919581),(1310,38689205292383033905905686),(1311,579403089887133719752108924942),(1312,38689205292352794718846998),(1313,1504253408134668358),(1314,64987548258139110620332170),(1315,1040449725517127830),(1316,576524531696156754),(1317,32039412254177976394047494),(1318,129207784661197),(1319,129207784562893),(1320,1085494518957400233),(1321,1099010266179010764),(1322,4722776342873476685846),(1323,136905574195437),(1325,1058459725509836934),(1326,2914918856409968099342),(1327,14430126215),(1328,508960090381549647),(1329,136905573720217),(1330,932356186828890247),(1331,968389382498762887),(1332,1950088878576943126),(1333,1035946125889749192),(1334,136905372393641),(1335,133606368092367),(1336,931043344366741608341088960596),(1337,990912328638931103),(1338,15906537672),(1339,13208413754460270772294),(1340,129207784259659),(1341,136904701657257),(1342,13577920662914649292848),(1343,1121523315976364201),(1344,1121529913046130869),(1345,16712106204),(1346,1040424433863508106),(1347,8560329705974331457736),(1348,1040455772629557383),(1349,136905574195431),(1350,136905507045596),(1351,8486322008206566809616),(1352,94904624852840169098043423),(1353,4665516300418730521124240043401286),(1354,12765561280205473407007),(1355,911160443089524823708240871496),(1356,27506272503543844001349638),(1357,11437373169657520209951),(1358,12987016787981905813536),(1359,12617969311018801094687),(1360,8707921672962785788108),(1361,133606502310101),(1362,6715191360210583502862),(1363,134156258123976),(1364,1842020078430904330),(1365,12322888965331752706122),(1366,127008023134415),(1367,10551893412126692425745),(1368,86446239585456102966550542),(1369,118211795427475),(1370,10551803352778528759833),(1371,26297235985448724523532298),(1372,1094501717474189519),(1373,1292603469383696432),(1374,109416679050727388246532170),(1375,69520835506141548071215146),(1376,195164521971718),(1377,186368428949510),(1378,720663361888641039),(1379,12765628834750780792858),(1380,1878060425422848074),(1381,123155906789409),(1382,120960976576539),(1384,3039567),(1385,1508769654561849426),(1386,34759974995184208725999622),(1388,1531950),(1389,111829881547431942942285874),(1390,27506272508047443628711954),(1391,35063091961362347096424518),(1392,8892389113699881304268),(1393,3911169165215450349574),(1395,968358042658816138),(1396,103916265373864),(1397,30830486416546749686562822),(1398,9187559541275551695048),(1399,120960977551387),(1400,1121526064285843656),(1401,14429634643),(1402,16711614581),(1403,132506923532469),(1404,544757697290793403921059741836),(1405,264946977058585738679398121486),(1406,179771359182854),(1407,118211594150041),(1408,14832697501),(1409,1085497265186119825),(1410,1666456664415027250),(1411,132503232192657),(1412,1089990971021230278),(1413,1089998118048161993),(1414,1085494518957547718),(1415,1085494518957662409),(1416,1666456664482406450),(1417,1121523315976626377),(1418,8966203116541158547657),(1419,132506990485680),(1420,118210788843673),(1421,1094504467595583690),(1422,133605831139541),(1423,118210789040281),(1424,1044962121573015718),(1425,133605830860978),(1426,8892398117600668303566),(1427,66526963761184),(1428,4722884455657577725994),(1429,103915392925853),(1430,986374640459923590),(1431,3431499767861029175324),(1432,1085496717980950733),(1433,56831271429371022594851252093531553823),(1434,986406530055225478),(1435,14429634631),(1436,1630361895557636173),(1437,576487143736950822),(1438,111830102944381927290249266),(1439,8966104026352293486731),(1440,1058466873409265803),(1441,136905372786901),(1442,127008761258150),(1443,7600842271573506523158),(1444,127008022642823),(1445,1044962120432033961),(1446,118207768879242),(1447,8929215044004330766538),(1448,133055538454729),(1449,14429085719),(1450,1666466566462398514),(1451,120960977158219),(1452,599233709292125307270466224332),(1453,1013398432951787547),(1454,121510733349021),(1455,127008022716551),(1456,118210788843655),(1457,8560329705972183711912),(1458,134156593627341),(1459,127008023060630),(1460,16712106041),(1461,1121528813870399662),(1462,1058466323184050376),(1463,12618090908207934595091),(1464,1121523315976560841),(1465,1121530463406080189),(1466,129207381868717),(1467,1058470171474780360),(1468,1094495670428213395),(1469,136904768413877),(1470,136903963140277),(1471,576514084724908064),(1472,111229698818183583327068231),(1474,129757137445021),(1475,129207381631133),(1477,136904768364713),(1478,136905372819625),(1479,6752269527285920612497),(1480,797232803033186448),(1481,12684951709),(1482,8929278100440655380518),(1483,1121529913717514440),(1484,16376365229),(1485,12416606363),(1486,38689205305893830237872153),(1487,130306826453197),(1488,2974049),(1489,14832795848),(1490,16926990841650492131713038),(1491,53199119357155448965939336),(1492,4722884429816101527578),(1493,1117025764669620397),(1494,100065759387671),(1495,9187573055922657452232),(1496,9150666051479267893455),(1497,8929215044004330725581),(1498,86446239585456102966550550),(1499,8670987639222433071242),(1500,136905305669845),(1501,1121528264047296712),(1502,1058459725174284427),(1503,932325396946477190),(1504,851282596570955932),(1505,1103511116020621519),(1506,9150675060877478756552),(1507,1089990971021189321),(1508,1008927827197239452),(1509,120406858768467),(1510,819750800968704143),(1511,9187559541275484586184),(1512,1121529913046376658),(1513,9187573055373639852232),(1514,133605092483219),(1515,86441553801713007995387935),(1516,851282596369686674),(1517,113812742193227),(1518,8966171583096624423118),(1519,1666430276136091730),(1520,7626502960197297506168624367894600),(1521,13355924648406880313355),(1522,1044962121035997319),(1523,1040449725315235974),(1525,1117025764669882573),(1526,136904768299161),(1527,136904701190297),(1528,74962330121231250302075052),(1529,1499182),(1530,12618090910408166268950),(1531,5903674262249538740366),(1532,13208386729564038815782),(1533,8670879544034477555811),(1534,986402131471908998),(1535,118211594543305),(1536,136905104359645),(1537,16711614645),(1538,708167595791243854139286085654),(1539,133606502006965),(1540,1950089428668301334),(1541,205060126621702),(1542,136905372737755),(1543,8265123232005697019962),(1544,10551893420373096783894),(1545,74962367014719950362837190),(1546,116008611299462),(1547,116009685147786),(1548,118211392749703),(1549,1094503917571096746),(1550,70730204160225928333607050),(1551,74961665795205130460020768),(1552,1842004685268148230),(1553,1824007878944710662),(1554,113812741644303),(1555,932356186829086859),(1556,14765433011),(1557,120960977551507),(1558,1044962122311000233),(1559,8117414157133615882380),(1560,14765400237),(1561,130305752514731),(1562,1121529913046163637),(1563,13355929156954645700650),(1564,8855274904080005603375),(1565,120410617741466),(1566,127008761233447),(1567,91282459710595072717611022),(1568,113811198722191),(1569,35063091988392191936053318),(1570,136904768422005),(1571,1103514961828012178),(1572,38219138714800128892264596842663231622),(1573,118210788909194),(1574,83022926962826),(1575,1008919579853389968),(1576,98416425255046),(1577,14832787656),(1578,120410080870554),(1579,1094498968695120058),(1580,8966135548799832473746),(1581,1094498968963571890),(1582,73450582456316567458594962),(1583,8523413684433464967302),(1584,6789122481387425939603),(1585,64987621946012021447401622),(1586,1085490669390921744),(1587,72540862415688911043289126),(1588,1040455773166624934),(1589,120410080862362),(1590,986402131404865678),(1591,1040449725651321031),(1592,15503794215),(1593,69823804979453883109982342),(1594,12987016787981636984849),(1595,13651113095330943262802),(1596,12765628834200420605963),(1597,111829918476942290041921591),(1598,72543814313632103021019278),(1599,1878064824006098994),(1600,136905574195420),(1601,11437499272096421175334),(1602,8560325134194445836313),(1603,127008023109782),(1604,128107534688406),(1606,127008760782983),(1607,120410080518298),(1608,120410080534685),(1609,963870386017198219),(1610,1089992620221554834),(1611,8486511180284925698087),(1612,1094495119666118810),(1613,123708950970525),(1614,7637672709877644050571),(1615,30829600828698431366184966),(1616,13651113095330943262770),(1617,1121529913650462902),(1618,129207784546474),(1619,1504258906229694478),(1620,4722722293080878473238),(1621,569517103203079232084247175242),(1622,123155906691105),(1623,1657386792527921249),(1624,113260301246479),(1625,164378196393990),(1626,133055739748507),(1627,119853948723275),(1628,8523413693231168536710),(1629,1094503917571063974),(1630,126458199138375),(1631,1094503917638443174),(1632,995415378779332754),(1633,129207784399021),(1634,129207784300717),(1635,14905478146905801613352),(1636,132506923630768),(1637,1504261105521385542),(1638,136905507045564),(1639,8966104026349072146571),(1640,7933045807683017572498),(1641,15101231249),(1642,136905372696789),(1643,130304208887976),(1644,15839330492),(1645,1058466322848104590),(1646,1058466873409249419),(1647,1085497268139139241),(1648,127558852821193),(1649,7416311777694326096017),(1650,119860593516682),(1651,16175079625),(1652,1121528814205984944),(1653,113813212053594),(1654,1896078671618916402),(1655,16711852201),(1656,16712007861),(1657,134156593750204),(1658,1414190210337841178),(1659,132506923376816),(1660,16174973073),(1661,990912328639144093),(1662,599232500292500700848365093064),(1663,134155184021661),(1664,13355929156955920621615),(1665,1121523315976298665),(1666,72846488503903778537603216),(1667,9187577560622870315189),(1668,15839232093),(1669,968389382095683719),(1670,118210789040295),(1671,136355549880488),(1672,5829855740962542395422),(1673,131955691208848),(1674,92368641532038),(1675,123709823377561),(1676,1085491215857999887),(1677,8634058125027780444298),(1678,1121514518809747640),(1679,129207381893308),(1680,123709756276893),(1681,15772262570),(1682,6789217058629136621704),(1683,7600878300365559554063),(1684,134703866249397),(1685,1067474071389175989),(1686,16174931984),(1687,56826228938466804081344666),(1688,9150670557278186627245),(1689,8966153565948933161160),(1690,8671005660219421343883),(1691,8892389113697934983342),(1692,13355924648408021327914),(1693,1932092624492609558),(1694,128103306305670),(1695,13651113095330339184727),(1697,113643749955257346237980728),(1698,1099011914909573335),(1699,1094502817254269082),(1700,990912328102273181),(1701,1117025764334076084),(1702,1056846),(1703,16711753912),(1704,8855148803289835233310),(1705,69823804974949733793865862),(1706,11437499272096421175318),(1707,102266997989522),(1708,981870484633411611),(1709,277331515976455218006417620998),(1710,75264524642109965081100456),(1711,1121529914053066964),(1712,86445058993852977741291542),(1713,31435871780660140250316814),(1714,1914086472320409614),(1715,133605361377481),(1716,1121529912643469464),(1717,11437373169657520111647),(1719,11437247068317056942099),(1720,1819518574713471015),(1721,9187311814154826997899),(1722,134705208270977),(1723,23878056036510077672480790),(1724,131951059410991),(1725,1080965627274182828),(1726,123708481208477),(1727,10551947463568558104593),(1728,120959836463210),(1729,833266548458487961),(1730,1094495670428459155),(1731,1914089222441812010),(1732,1058466873409659027),(1733,8523413693231168536719),(1734,299610809242095478857383075846),(1735,1121530463808970936),(1736,127008760971369),(1737,123705796829329),(1738,8966135553199758000274),(1739,1751930493697449994),(1740,792729752825872427),(1741,1085496718316142761),(1742,1085489020929548464),(1743,12765583798204147130397),(1744,112443752355270242096021554),(1745,16175079645),(1746,132506923532405),(1747,136905506914492),(1748,79167052046361),(1749,14314948153214964662301),(1750,13872496542763753201720),(1751,1121523314298642585),(1752,11437526291494759424041),(1753,117581244339748101895807014),(1754,136905641304271),(1755,1121529913650503862),(1756,109411956121223638827786285),(1757,8195009592078595304595239553302568),(1758,1823983689688825871),(1759,950361788171845811),(1760,133605428469948),(1761,1657395039200321581),(1762,16712007893),(1763,15101288608),(1764,15101132960),(1765,8670987648569691422859),(1766,11585037196439035723823),(1767,15839207605),(1768,118208171548743),(1769,75264524664632913973436616),(1770,9187559541273404022956),(1771,132506252452059),(1772,86441553765684210439553055),(1773,123709823328401),(1774,6752323570481717518472),(1775,9187573052623585460403),(1776,1121528813870096557),(1777,72846451650959024357851342),(1779,69823804979453883109859462),(1780,10551893412126692392977),(1782,136901345615989),(1783,16711590041),(1784,9187573047676253159636),(1785,1062978719373934731),(1786,113259361722383),(1788,14428987415),(1789,5050926653566004646696821179662540),(1790,9187523481139364069520),(1791,1292663393774084144),(1792,136905372786872),(1793,1504320478343520270),(1794,1121498023584923801),(1795,66496823744058005491163275),(1796,8117346603139205382289),(1797,981886983952621703),(1798,6863008500583537827867),(1799,70730204160229230425260170),(1800,55617266144289887205113992),(1801,126457663250566),(1802,1121529913650028701),(1803,126458200178759),(1804,136905506594969),(1805,7859141725703172726934),(1806,111829881506892948957519927),(1807,1824007880823758854),(1808,73450877631245545411035336),(1809,8671010166567827783815),(1810,109411771653780155100643355),(1811,98967926169768),(1812,108203104088588605979025455),(1813,1094495670428688586),(1814,64078972100324597892792456),(1815,91277847339953085911261201),(1816,83569393541151),(1817,118211393020039),(1818,1504245710949048351),(1819,16711606453),(1820,1094503917571096749),(1821,465519862336850895076083253388),(1822,71032730817082911062605962),(1823,8892389113697733558444),(1824,12987084341976249245728),(1825,8117553796213210931354),(1826,1080987069697319112),(1827,8486466158036507517062),(1828,57125729955436995786694682),(1829,3383424),(1830,86871619936289),(1831,11142761248908380553254),(1832,136351656902713),(1833,8671005660219421368459),(1834,14429577351),(1835,2914900833214291689489),(1836,12765561280206010277919),(1837,10551803340134145040398),(1838,15089576277628300640262),(1839,86871888822305),(1840,716152614832693382),(1841,102266997989527),(1842,1292603468309790752),(1843,11142887295272188502030),(1844,71335294236807155785498762),(1845,316941969755165772315776770070),(1846,28110587807869520008265734),(1847,11142090152090762821673),(1848,118210990121095),(1849,9150404799263593086998),(1850,8523382168583599734931),(1851,8966135551550222188726),(1852,1508776250423607328),(1853,70375254491168),(1854,132505983492241),(1855,121504625598496),(1856,2891904),(1857,1085489020862537884),(1858,66526963794007),(1859,2351232),(1860,576477796478664718),(1861,66496823753066854013345931),(1862,4722848400468722704410),(1863,34155733482338970832723993),(1864,990912328102273183),(1865,12618554794363924963350),(1866,83565098557457),(1867,1878051077896093722),(1868,1499194),(1869,26297162157915291007500302),(1870,1121528814205886609),(1871,284752505349182113926925770781),(1872,1117025764669923533),(1873,12765664862997775466522),(1874,16711909557),(1875,132503030800430),(1876,113260369149967),(1877,995415378242396298),(1878,1360182748199043086),(1879,1508723469435748366),(1880,8560307181378587918438),(1881,574472490433358989129492848711),(1882,829454586886590367537233018959),(1883,123709823361169),(1884,1121530460318826664),(1885,16107962497),(1886,15100780689),(1887,15101304977),(1888,15100747921),(1889,833264898385633432),(1890,136901614207129),(1891,136905574154412),(1892,15100747792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17fc4898ccb10d9 0xe941bd82950e3e 0xbac4dd8695071e 0x2054433885102be) (w 0x2c241e0887103e6 0xbc5a883bf0882 0x20942c781f91a26 0x19e75d828101c6)) (q (w 0x1a61408ea9089d 0x228412d8df5055d 0xa041d885ff1072 0x35a41d580668193) (w 0x209475d858f03ee 0x19e41f896701c6 0x21b420285930c3d 0x25144e087c90192))) (q (q (w 0x1a43a587430e8a 0xf041fb867d0d12 0x11d44388b0910d6 0x24942ad81851616) (w 0x20944378ebb0502 0x259c017886701c6 0xfdc1d7806687ef 0x2b4a033c0e3104a)) (q (w 0xfde246876b0b26 0x326064891500d1 0x1dac1fb8a0f1d69 0x21ac70b80c910da) (w 0x38c41289670502 0x2194438848d10de 0x326017886700ce 0x31ea237c0e31151)))) (q (q (q (w 0xeac42889170ec2 0x175440a867d0ca2 0x259c43a89250ac6 0x219c07188251d76) (w 0x57c38e44d7805e 0x1a544288651071e 0x7cc40a83ab0d1e 0x20fc26b8ebb0b1e)) (q (w 0x219c071882510e2 0x2194064846f005e 0x2d2c76140c980ce 0xfd46a7867d0cca) (w 0x163c23f81f70baa 0x38c41289670502 0x1932237cebb0882 0x259c23789250d12))) (q (q (w 0x1694313446f9d76 0x20e445081ff0c72 0xec44a289970f4e 0x1a43a587430e82) (w 0x7fe301848d0ca2 0xec43d388a10c4d 0x19f42df80690e82 0x11bc4358e1703fe)) (q (w 0xa0443880c90c06 0x219c071882512ce 0x21bc0338865005e 0x1a42c887848193) (w 0x2ee44358e171be2 0xbc07188250502 0x1a64b389650b7e 0x24945768441154d))))) (q (q (q (q (w 0x196403485ad0baa 0x259c064895112ca 0x3722033c0671d76 0x19c034c1f908ea) (w 0x19e75d80e3104a 0x123422587790a39 0x91c11640c98792 0x16ec1d88d4f075e)) (q (w 0x2a820fcc3f907ea 0x19f44328e1703fe 0x21c4433886f16a2 0x140fc859f10d6) (w 0x259401784270852 0x19c21b83bf07f2 0x209403482811a26 0xbe4b38ebb01c6))) (q (q (w 0x2c2033c0ff1cad 0x249450940b18762 0x7cc2c740e388e6 0xd3c48141ff8ac6) (w 0x86c2c98d1d0b5e 0x16845b5886b14d6 0x20e431a828110da 0x13bc07b84eb0782)) (q (w 0x3804332836888df 0x254c5c68a6b1516 0x20fc071896308de 0x219457f84ef0256) (w 0x120c01782810762 0x21ec33e412b891a 0x3722237ca8b06d3 0x2d6c50644d788e6)))) (q (q (q (w 0x13ee017896309ae 0x3362295c663125d 0xa044a9846f0d16 0x378467c89868a8f) (w 0x254c5358e0119d2 0x11bc33183b10d2a 0x10a22d2c5470502 0x355c21f85ff0012)) (q (w 0x18344d989010756 0x192c2ce8315041e 0x196432385dd0b9e 0xa04438895112ca) (w 0x187e551892e8b5b 0x192c06b8c2901e1 0x24bc2ad865f09a6 0x135c0fb887103fe))) (q (q (w 0x144c09585ad12c6 0x29ca06bc02f0906 0x258c43384d70a9a 0x4ae66a892e81e3) (w 0x24942ed852b0cf9 0x120c06b80f10256 0x33e4682412b805e 0x1a5433183a50532)) (q (w 0x2c94140868f1376 0x14b4298899d02ea 0x373c34346278502 0x176c5c5464d9aea) (w 0x164c3d8471f805e 0x21b45b5826510d6 0x1d0641c88710b42 0x1d2e31d8ad10899)))))) (q (q (q (q (q (w 0x26ac2ff859107fe 0x1a4447f86510e82 0xb2414c82931072 0xaf4175871f041e) (w 0xebc58b883f08ee 0x19344b2887110a2 0x219c313894b0bb6 0x120c06b80f10256)) (q (w 0x176c60083ab005e 0x4ac43386271296 0xbc24180d701e2 0x4ae2c2896281af) (w 0xb2434886510e81 0xaf438f820f0532 0x19341d78b17107e 0x252c2ed89650256))) (q (q (w 0x21444b1802f0c4e 0x11f413e412b8312 0x33dc2fd85ff053a 0x6240c3812b0c1a) (w 0x252c2ed89650a6e 0x4ae4b1802f0c4e 0xbac47f85910e95 0x214441c89ab0ca2)) (q (w 0xeac16482930d22 0x20fc38f820f0532 0x33dc32683af08ee 0x176c4b288710c1a) (w 0x258c01786271296 0x29720c4c12b07fe 0x2c5c23b82bd11fe 0x189c4a5885104ca)))) (q (q (q (w 0x4ac1ff802f12c6 0xeac50c818910da 0x189c4a585db1802 0x272a095c963005e) (w 0x19f443586510b26 0x180c1dd84b3161e 0x25942d0887110da 0x10ac00483ff12c6)) (q (w 0x626140860d0c2e 0x185c0c48dc5077d 0x2f04343442b92c6 0x252c3318e910d26) (w 0x11f66488963077e 0x20e22c2c67d12c5 0xec4435883f0f66 0x3a445878a6d10a2))) (q (q (w 0x19943448dfb041e 0x11f41dd85850ca2 0x259443885a10856 0x186430189630502) (w 0x10ae306886d0c2e 0x21441e482eb0f05 0x2df42c9883f10ca 0x21ac1d7849b10e2)) (q (w 0xefc4a58baf041e 0x16fc2ed85dd0b9e 0x185c306886d0856 0x258c06b802f0c32) (w 0x134117442b8256 0xde42d585f501a2 0x1afc46b879906ba 0x18e413287b90f6a))))) (q (q (q (q (w 0x164c14288511072 0x83c1c7839d0762 0x1a54438865110da 0x21ac5b28b311376) (w 0x2bc44a58baf0b3e 0x16fc2ed85dd0b9e 0xa64319422f92c6 0x11f62aa835d8d2a)) (q (w 0x1d022c2c68b0cf9 0x20fc15e82c9053a 0x1a4432883af162e 0x2bc41ae85250b0a) (w 0x21444b1896508fa 0x252c5c58b1686bb 0x258c326835d041e 0x113447f88388b0b))) (q (q (w 0x244c3198cf912fa 0x18f464887b507fe 0x1a543288663074a 0x20fc17585850d1e) (w 0x21441ae820f14da 0x8bc4b288710c9a 0xbc06b812b0856 0x3362095c3ab12c6)) (q (w 0x2c24345822f87ea 0x259426384af0cfa 0x33e46fe435d92c6 0x1a3c34a86630532) (w 0xbc1ae863312fa 0x12ba1aec12b12c6 0x10ae347866319fa 0x176c0958281151a)))) (q (q (q (w 0x258c017835d0b9e 0xbc1ae85db18a6 0xd844a8435d92c6 0xf3470f436192c6) (w 0x1d8c3df85a90a46 0x1e5c3cd86570f92 0x21c42c985ef1396 0xc1c5be885106c2)) (q (w 0x167425c8663098e 0x173c1df820f10d6 0xbc2df85db0bba 0x21b420289630cd6) (w 0x164c50089ca860f 0x258c4b28871080a 0xefc1ec84ae8b0b 0x16144358b430b6e))) (q (q (w 0x21b418389650b42 0x180c30c86170c1a 0x258c06b802f06ba 0x2daa183c12b10ce) (w 0x18341aec5a10762 0x16b431a835c895f 0xbc4b1812b060e 0x3aac00281f886bb)) (q (w 0xd742ff869519b2 0x93410782930532 0x199434284af19d2 0x18d41408a8b0b9e) (w 0x4ac4b183070b5a 0x10dc57041f9805e 0xfda1aec2810bf6 0x169434788650ca2))))))) (q (q (q (q (q (q (w 0xd74436886b10ce 0x16b431a81f90b3e 0xbc0958963060e 0x19444ef878887ef) (w 0x14e42a38a2b10ca 0x21b4202859307ee 0x21ac43380d706ba 0x16b431a81f90b3e)) (q (w 0xbc0958963060e 0xf24237886487ef 0x19443cb87c90b52 0x16144e585ef0b7e) (w 0x183443684050b26 0x7e443583f70c06 0x4ac43383070b5a 0x35c017828112c6))) (q (q (w 0x4ac497802e8257 0xbc31681f99b8a 0x25842ed8aa6860f 0xbc095830703f2) (w 0x4ac6d1802e83f3 0xa0426a8a86860f 0x20e41d589b887ef 0xbc09584d70762)) (q (w 0x21b4301838f080a 0xc1c4d9868f0d26 0x148a183c867005e 0x18e43db876309f6) (w 0x2b8443684050b26 0x35c14085a30b3e 0xbc09586351d42 0xc1c32881f910ce)))) (q (q (q (w 0x12be0fc84fa88df 0xe3c257871d1419 0xebc41f865119b2 0x4ac017847310ce) (w 0x18b41fb44af860e 0x1684237886b095e 0xbc09584730c6a 0x38e07184ee88df)) (q (w 0x24bc264846f10ca 0x11be183812b005e 0x21945d68d551419 0x18e43dc871501c6) (w 0x11bc2648ae10b22 0xebc41f8e51125e 0x135c0fb80d70502 0x4ac0fc86351d42))) (q (q (w 0x38e1838651005e 0xedc46b878f0479 0x19c41f884030f6a 0x310c56f89cb0c72) (w 0x286211ec5930792 0x329c2d785f10556 0xf2448988d70f32 0x93c3368872860f)) (q (w 0x164c11e83070eb2 0x7e406b861d0792 0xfdc43540d7805e 0x1684301862d01ae) (w 0x26cc347886510da 0x11cc25c84c90936 0x144c2a680f1125e 0xbc0fc863501c6))))) (q (q (q (q (w 0x101472440d78256 0x197c433869316b6 0x11cc2c6892f1932 0x214409584d70396) (w 0x21c41d888390756 0xbc30b860301ae 0x4ac017892f1546 0x38e43680d710e2)) (q (w 0x21c4071860d0c3d 0x35e095802f01ae 0x258a071c6b7125d 0x1132078c02f1b46) (w 0x28d4095c86d196e 0x1b64264860d1226 0x1f46f486930d2a 0x11e410187e9073e))) (q (q (w 0x355442880f1125e 0xb7c07188711d42 0x135c0eb8281066a 0x3f4728802f12c6) (w 0x35c412883f1002 0x7e623c87e881c7 0x1af46f48963005e 0x200407e80e30e26)) (q (w 0x135c0eb80d7104a 0x38e41f802f12c6 0x21b44d984c909d5 0x244c2268405047b) (w 0xa7c4b586d90782 0x135c0eb886702b2 0x24bc06b882500fa 0x2aba183c963005e)))) (q (q (q (w 0xffc0aa844d12d2 0xc1c24d852d1876 0x1f4078892f08e6 0x35c41287e9102a) (w 0x135c10081fd03ae 0x8f2183c963005e 0x113422784050782 0x209447a86d91226)) (q (w 0xe9c428892f03ae 0x38c07884d701ae 0x38e0178963060e 0x202c59281a50d29) (w 0x1f407188670936 0x24bc23c82030fd2 0x2094140830701e2 0xbc4b184d701ae))) (q (q (w 0x3c6757844c81c7 0x14b461d83ff02aa 0x554759896a834b 0x1fa407188650502) (w 0x26cc25085a108f2 0x694264868f0c5a 0x35c41281d708e6 0x258c26b858d125e)) (q (w 0x164c7584203805e 0x1d0c4e089971336 0x80c29983ff089a 0x21c42d0886d0c5a) (w 0x132425089b30d1e 0x35c4128281034a 0x163423980e303ae 0x258c017892f09ae)))))) (q (q (q (q (q (w 0x8f60fe88148407 0x71c14f80ff1002 0x21c214fc1d712c6 0x2a8c32885911a7e) (w 0x21b430689b315c2 0x265c489844d080a 0x219c14f86d50db2 0x11b42c6892f0406)) (q (w 0x135c06b88250502 0x38c432802f12c6 0x38c03e81f881c7 0x35c0178963104a) (w 0x148c0e084e681c7 0x1d0c3a2895f0eae 0x7e620283c90ed6 0x80e30682711d8d))) (q (q (w 0x80c57085bf1525 0x80e5a186631992 0x101432380c910e1 0xf24101886d0b3a) (w 0x198c5a184c710d6 0x38c140843f19f2 0x14e401782cf10ce 0x80e32388708193)) (q (w 0x16740fc8483091a 0x2d0c4d9886b10da 0x1fa40648cf90cc6 0x219c046807d1072) (w 0x38c06b802f104a 0x38c66a8cf88193 0x2d0c46741f9805e 0x1fa423b8cf903f2)))) (q (q (q (w 0xa04412886500fa 0x32407180d7005e 0x7e63318a568193 0x1f43f48e9d19f2) (w 0x35c07180c9104a 0x193410740c9805e 0xbc31782cd0592 0x23ec432427181c6)) (q (w 0x86c49c80f7021a 0x353c1a780d7104a 0xf24033429f81c6 0xbc2ed863280cf) (w 0x311c69742cf81c6 0x13ac06f8343196a 0x35da183c68b09e6 0xa7c086886b18e2))) (q (q (w 0x21aa14fc0d7104a 0xd0440085bb00ce 0x219414f883f06c6 0x93441c8b91060e) (w 0x1a2416782bd04e2 0xfd43f48d4f0cfa 0xefc2ed896508ee 0x15642a888251596)) (q (w 0x35c017854d0aaa 0x30c467b406781c6 0x357c5bd8b59041e 0xa041dc83bb0bb6) (w 0xbc0718a6d00ce 0x186423e83be84e3 0x2dec33e820f0cc6 0xa7e01780e314da))))) (q (q (q (q (w 0x21ac2cf8e9d0061 0x2ebc14f85cf0c5a 0xeb441c8271034a 0x19c06480e3005e) (w 0x271a0d2c0d7104a 0x30ac2968a8b0cb2 0x113465383ff10d6 0x20fc2bd86d91226)) (q (w 0x324071802f034a 0x135406b882500ce 0x9c63068dd2834b 0xc2183c1550389) (w 0x2ebc1df859f08e2 0x173c43d886b0936 0x19c0648281053e 0x38c01783ad1072))) (q (q (w 0x1a5414c82ce8063 0x176c5bd820f0c32 0x38c0178a6d0062 0xc60d2886500ce) (w 0x14cc1e083ff08a1 0x71407b815509e6 0x1ed436e8913038e 0x2424436429f8f72)) (q (w 0xea45b5886b0b26 0x18f42c882eb10a2 0xb3e071802f0c72 0x83c4358b8d0df1) (w 0xbc1d4839d16d6 0x18f21a0c59101c6 0x33421dbc8ad16a6 0x18e41b38483135a)))) (q (q (q (w 0x21441ce8341041e 0x20fc1a783b705d6 0x35c412829f0062 0x21c433286510192) (w 0x6944328a830cb2 0x21b21a0c0e300ce 0x167c138848318ee 0x38042ed887b10d6)) (q (w 0xa7c01782810d0a 0x194406480d7104a 0x2194541865910e2 0x9c60718067034a) (w 0xefc2418189059d 0xd0434a8617164a 0x196443882710cf6 0xa7c54186510cc6))) (q (q (w 0x6944328031107e 0x324071802f0502 0xc606b882500ce 0x21a20c4c6191709) (w 0x17745f641a59c9a 0x83c6ba8cfe84e3 0x2b2c0c481a504e2 0x38c06b802f0062)) (q (w 0x38c0178c0d00ce 0x3242bd883e8063 0xbc06b882514da 0x359436c406781c6) (w 0x19e0648067053f 0x259453d8b8d0b41 0x19c43542cf8bba 0xbc07182cf10ca)))))))) (q (q (q (q (q (q (q (w 0x71c4b4845080cf 0x20fc43680fd080a 0x2c2440083c110ce 0x287c342866306ce) (w 0xc40648067171a 0x259406b882514da 0x19e071802f0bba 0x35c01782710349)) (q (w 0x75c26b806701c6 0xba033c02f00ce 0xba138c1d709ae 0x9c45658cad1cfa) (w 0x624107434181ae 0xd040c4894686cf 0xbc1388acb034a 0x9c603380e301ae))) (q (q (w 0x180c36a85931591 0x1a6420288f510e2 0xe8443688511b4e 0x83c6ba8af716fa) (w 0xbc2e7818910d6 0x9c403380c901c6 0xc443380d7104a 0xd0422a83668683)) (q (w 0xd0603380e3005e 0x17bc2fa8b391ab5 0x164c4e083cd0926 0x21c436a8afb140e) (w 0x10141b08ab102d2 0x2df4436859d10a2 0x18741068d7515ee 0x35c41282710192)))) (q (q (q (w 0x21ac1a0803110ce 0xd86071802f0b9e 0x358c432842b14d5 0xd7443684050b26) (w 0x186454688710b3e 0x173c4358361041e 0xbc14085bf0bb6 0x219c03380c901c6)) (q (w 0x56440a42818062 0x21921b3c86706c3 0x148c1dbc48d1612 0x21c44338a070782) (w 0x257c071828112ca 0xd041b381c50daa 0x209413880c90062 0x10146c0434181ae))) (q (q (w 0x19f4331834107fe 0xa04018886701c6 0xd3c1758ba48683 0x1a1c400883f10a2) (w 0x35d42d98b7b16fa 0x25944388341041e 0x19c06480e30502 0xa0606b882504e2)) (q (w 0x2dca1a0c67d01c5 0x1834290869107fe 0x2bec36a886d12be 0x176c5808367038a) (w 0x324071802f0682 0x219c06b882504e2 0xd0614085390062 0xd0414086631745))))) (q (q (q (q (w 0xedc515436781c6 0xfd414e859107fe 0xc44338cc906ba 0x1a2433186510a72) (w 0x19c332820f0502 0x176c1a0865910e2 0xd7601780e306ce 0x1234432822f1611)) (q (w 0x2dac43585931456 0x1a2433186510752 0x168401788710d16 0x101407183410cb2) (w 0x21b457d816910a2 0xa0429c827106ba 0x219c06b88250192 0x14ac34740318062))) (q (q (w 0xbc6d180308193 0x38c01886190192 0x33c410740d7805e 0x3266d180c90c5a) (w 0x322117cb43125d 0x38c018806701ae 0x1014078402f805e 0xbe0178d4c8063)) (q (w 0x20f2033c07b0389 0x326448885b1286 0x162a06bc94b0d25 0x123427340e3805e) (w 0xa0603c80e284e3 0xd060178e7b10d1 0xd762358467195a 0x267a1b3c02f1c95)))) (q (q (q (w 0x7e62318cd903f2 0xede5da8d6110ad 0x14e410786190d1d 0x1a4c340831d143e) (w 0xd741e6c5391b6a 0x177466f868686bb 0x10ae0178e7a87ef 0x1a3434583f71d71)) (q (w 0x21a40c08e7a87ef 0x119c01783f70746 0x32020fcc1f908d6 0x7e61e681f91b6a) (w 0x2a821e6c0051c1d 0x1a521fbc5fb086e 0x18644d5843f052a 0x18ec4bf87d688ab))) (q (q (w 0x11f60fc886288df 0x1e9a249c5390b11 0x2a1a257c62b1c96 0xbc51b44fb99c2) (w 0x151e01787d48a57 0x265c2a3458592be 0x169601788c08b1b 0xbac2d6c02f0f59)) (q (w 0x16de3ad84e68b67 0x16922f8c02f1491 0x1374228461f8eb6 0x1f5226ec7490392) (w 0x2340e4462798fe 0x72422484e68c5b 0x244c3ec464d8a46 0x19c650b87d88cdb)))))) (q (q (q (q (q (w 0x113233dc4731af9 0x1af42d24687880a 0x28a236ac1c30d1b 0x16c433e46f9805e) (w 0x82c10682d68e27 0x19f4287868485af 0x1c763cc87d88a1f 0x250a38fc1f71241)) (q (w 0x3941814741805e 0x1d0e0aa8a1a81cb 0x37523a2c6370a45 0x7f433d474b841a) (w 0x18341678d4a8eb3 0x1d862d0859f0416 0x19c2016c0330059 0x3a1c0e24671880a))) (q (q (w 0x1d9e017869c8ecb 0x148a3bcc9711019 0x27bc2c74783880a 0x1e2653b886a8f0b) (w 0x11c00882611325 0x1af43d581c506fa 0xdf63ea891d1182 0x1e3e27b84fd0e69)) (q (w 0x23423b5c66d0ed5 0x34ec4604797805e 0xbc3eb479b8792 0x1c7638e85f48f5b) (w 0x21a23d8c10d107d 0x29a434e47b39c62 0x1ede017871c8f6b 0x28da3dcc02f1399)))) (q (q (q (w 0xbc59d47dd85d6 0x139c25d849890eb 0xa542fe489189ca 0x3a1c47a42958d2a) (w 0x1ec55d81c49153 0x233e20f8dca915b 0x338a46fc0fd14a9 0x28ec23d48f583f6)) (q (w 0x240e20f88a491ff 0x1142483c1770359 0x1ec4534909811a 0x43449d857a922b) (w 0x11be2c9846e922f 0x32a248cc02f0f35 0x2f2c2714939805e 0x25263eb87571452))) (q (q (w 0x3ada4acc6b30f1d 0xf2413849618ac2 0x258e749886484e3 0x12344428ca11101) (w 0x132425a48818c7a 0x381a4b3c681110b 0x75c5658cad02f6 0x25ae1fc8e4492d3)) (q (w 0x25c60eb80c71959 0x25f603c858b1049 0x31a44f384230b41 0x14037803c9337) (w 0x20946588a3e933b 0x1472349ad90c6 0x272e21b84589373 0x223441d88a71059))))) (q (q (q (q (w 0x229e23487e89077 0x21944388adb10cd 0x21c24e6c86d10d6 0xbc436886b08de) (w 0x277e2aa8bb288df 0x35a45dc4ff1175 0x161a06bc3bb0cc6 0x126c61d458789fe)) (q (w 0x7dc6e349e18776 0x197c250864a93c7 0x28064058aca93e3 0x205441281db0fd1) (w 0x191e32c864683b7 0x25ba503c13b0f65 0x764471496f877a 0x238e2aa8bea83b3))) (q (q (w 0x3a2a1afc2d306bd 0x1a8c2c44a0d83e2 0x35635080d4941f 0xfa4cec2091339) (w 0xeec470403f805e 0x285e0f08b9c9427 0x39aa3e8c69f0fa1 0xeec47f4a238d46)) (q (w 0x28a60178e7291ff 0x25f2456c2c31159 0x19ac06a497d805e 0x1a7e34f898c81ab) (w 0x1f4a4c6c02f1729 0x1a8c46847d38d46 0x28de2338de29457 0x23fa0f0c1e11d1d)))) (q (q (q (w 0xbc5a348ff877a 0x28fe0178abe9473 0x22b217dc02f05f5 0x5a437146a38d46) (w 0x22b65ab844c8dc7 0x112a524c8a514e9 0x1c0c1624a5787fe 0x35943ec42c58dca)) (q (w 0x109e21b84268e07 0x296602c805d18a9 0x189c4cb88811129 0x398c32548818a8e) (w 0x183e30783f6912b 0x65c0c88053036d 0x174c12285b880a7 0x9163fe85228323))) (q (q (w 0x21623c1c1690f05 0x21f4423880711be 0xbfc3274807905a 0x1640cb48df8956) (w 0xcdc18482f2832f 0x3f449c42f38672 0x2144457886694d3 0x29b646086bd104a)) (q (w 0x29ce0eb81b31595 0x1f1a307c60f15c1 0x1fec41987e306aa 0x20b44178821106a) (w 0x369c1508a8c8f8f 0x1fee73281c48543 0x218c3f4857510a1 0x15d6412802f10ce))))))) (q (q (q (q (q (q (w 0x54253ac25b11f9 0xbc7404a83840a 0x39e08b80e6950f 0x6c2549c66119fd) (w 0xf24127405380a6 0x197c1c08692849f 0x2a8627583f5077e 0x2a9e2998c950a6d)) (q (w 0x107c36089231389 0x71c6ff85fe938b 0x32b4613805b113e 0x238400588250fd2) (w 0x1e472a89570d82 0x1274437802f08b2 0x13cc07b84eb0956 0x1f242d7489f90c6))) (q (q (w 0x18023ebc5910fae 0x1f72558c5fb19ae 0x14e44d94abb805e 0x2b261d78cac957f) (w 0x21a2567c48309c5 0x109459f41818302 0x18544bc8ccc95a3 0x2b5e32e8d0695a7)) (q (w 0x109427789a10a61 0x268671584a714be 0x7d601981f50295 0x264a56bcad71561) (w 0x2b7e1a9810f020e 0xb1e16382cb041d 0x2fd2165c0e9120d 0xb0c2a149078c3e)))) (q (q (q (w 0x350c439454380fe 0x392c3e2886f10d6 0xbc53e4ae5805e 0x2bee01789f294fb) (w 0x2362592c02f0fb1 0x235c5924b3f805e 0x1f644898450968f 0x15f6017857c9697)) (q (w 0xc7e0a8831f0295 0x204a5acc0f71d11 0x356442b81591022 0x204e2ea89249023) (w 0x1de25adc659143d 0x13723bcc02f0ffa 0x9943e744dd8d7a 0x1e1c4d88c7a8ffb))) (q (q (w 0x21124d8c997123a 0x2d6c10748459c1a 0x2dae1668d9a96cb 0x20025b9c47903b5) (w 0x17ba2bcc8630af2 0x21b420287d90f32 0x22da5bdc02f10ce 0x17661e08e170bb2)) (q (w 0x151c2d284dd1d2d 0x10aa5bec08d080a 0x21437e4b838a7e 0x41c6b74b8584c6) (w 0x90c11c85aa9713 0xa5630a82948487 0x12843258b9b0d01 0x118c4cf8c550cb6))))) (q (q (q (q (w 0x239c3154b8b883e 0x2ba21f9c3f107e6 0x18ae6d3895116b6 0x2d12294c59b0a51) (w 0x239e2cd83d91896 0x21a2574c5651b81 0x216a0f3c80103ce 0x212a5c6c85d0b26)) (q (w 0x13fc46848499092 0x23a613288e89723 0x14445cac02f09bd 0x2004543857f140e) (w 0x2acc0054b9b90e6 0x19b6017866c973b 0x274a5d1c3c9089e 0x218c4ab84ad0306))) (q (q (w 0x2e964c789d68307 0x2ebe0178cbd1695 0x2f341df85d91695 0x166c65c8a1b11e2) (w 0x14dc1ff8ba5175e 0x2c49a84ad13d6 0xbc04c8093013a 0x2c204ec44700f2)) (q (w 0x1e404e8baf191a 0x2761ff8183088e 0x2edc12d83a71549 0x20e403c802f0c02) (w 0x942de886b0152 0x14dc256800b0046 0x2762cd89a7013a 0x32f44608749089d)))) (q (q (q (w 0xbc03c81d1013a 0x333c5d2409d8306 0x27425384f5126a 0x2a65d18864813b) (w 0x1c03c89571caa 0x8c0128cbb10d6 0x60e37b826e8163 0xa1c0b38c2302d2)) (q (w 0x74637e89431d12 0x72441f81691d31 0xbc34e86dd03a2 0x17662338d7883a3) (w 0x2ca4a1c1d71241 0x3fc40089431d82 0x20fc1d388511152 0x17a400681d1021a))) (q (q (w 0x2194058882500f2 0x9465d886b1072 0x2ce434802f0046 0x32b404d8ca710c5) (w 0x214445480b30afe 0x744086883f074e 0x1e441c88c10e92 0x2094006802f0bd2)) (q (w 0x21ac43288670162 0x2ce01180251976 0x2b40e8c70310c5 0xbc03c88650166) (w 0x8c0128cbb10d6 0x2b6012802109e6 0x21a420f8e7f0a65 0x712059c02f138a)))))) (q (q (q (q (q (w 0x2cc0aa87038d1a 0x2b4058882500f2 0x13d625384f492af 0x21ac43280791745) (w 0x32ec05684f510c6 0x255e4ab8023004a 0x396a552c3ff175d 0x397a5a5c69d0dba)) (q (w 0x75c2a4854f1c5a 0x27145d188628a93 0x2e8e65d886b10ca 0x26c43180a910d5) (w 0x2b427a8ba3195a 0x1e401180251976 0x2cb2011c9570162 0x1e45d7402580b2))) (q (q (w 0x14dc1ff89d310c6 0x742054c023004a 0x2ca056c02f00f2 0x153c0568097195a) (w 0x2a4256800b19ba 0x135404e8023004a 0x76c05940258b46 0x2a6012809d012e)) (q (w 0x27ba058c29f1cb5 0x76c5658549006e 0x3dc07f88010162 0x205441281571d36) (w 0x2ce23a89ee8163 0x20fc48b81db1596 0x385c0588851074e 0x14cc24180a910c6)))) (q (q (q (w 0x1e4004805d0a6e 0x168c26a809d104a 0x2a9443140a9804a 0x2c25689d30a6e) (w 0x135401180790152 0xbc5a540a98b46 0x2d2c4e28aca8163 0x2c0c58851015a)) (q (w 0x9440a80a900b2 0x2094011802f00f2 0x8443da4025813a 0x20fc65c82df021a) (w 0x14a447889d30c9e 0x166c4d3800b095a 0xbc26a802510d6 0x9604e88250046))) (q (q (w 0x162c0d2854f1cbd 0x14c407b805d169a 0xbc03c89d713ca 0x2194253809d104a) (w 0x36c4eb409d804a 0x8c04e80590016 0x397a012c02510ca 0x2760eb81a51b26)) (q (w 0x1e41d480af0b16 0x4945a68825005e 0x2a607b80230016 0x2a442881691d11) (w 0x1e407b8125104a 0x2c0128867005e 0x1a340e440a98046 0x12ac05484ee815b))))) (q (q (q (q (w 0x1f5a054c0230016 0x86c4d3886b005e 0x2b64435883f0152 0x62e0178b5881b7) (w 0x13ca0e8c85102d2 0x20941d481d11c26 0x8c03c80a70146 0x28e054802510ce)) (q (w 0x111c2338457113d 0xe9c1e080da83a3 0x1a8c0b48851113e 0x20e4012886710de) (w 0x32b430687e90146 0x17fc30181d110d2 0x8c05788b100ba 0x28e22388250146))) (q (q (w 0x28e05180970151 0xcda054c2a10c55 0x1dfc35a88cb09b6 0x1f6446b85ab0b32) (w 0x176206dc69d0e2a 0x170471441d188d2 0xbc2df84ae853f 0x3a5222bc86f1af2)) (q (w 0x32b227ac7e90eb2 0x309a2a4c1db0ac6 0x2f9c1ee85d98846 0x55466d88668c57) (w 0x15ec0e188af00f2 0x2e42351c851021a 0x144459347d7805e 0x21cc08e889f9002)))) (q (q (q (w 0x245e29c80a89163 0x255e04c811903a9 0x1b407983230365 0x2e8426f40f38012) (w 0x21a40d285f50a02 0x20e423483ff04ca 0xe9c1d6845910a2 0x8ac2de8591005e)) (q (w 0xcf4400809b07c2 0xcf65ae88cc8647 0xbec746874310cd 0xc8c2ce87cd05be) (w 0xebc412802f10da 0xeb441c83a710a2 0x128419e86c88e87 0x290219ec3bb19b6))) (q (q (w 0x2004726850101fe 0x52a4d3c825005e 0xcc0fd89c581de 0x11a443489a7023e) (w 0x2094428886702d2 0x11640a78800934f 0x236435e83ff03b2 0x166c325833b1182)) (q (w 0x1f2c26784c7099a 0x2094432802f0a72 0xeec1d38851075e 0x2b2c4028e7a829f) (w 0x7660178ddb10d2 0x200472f80ff14a9 0x20540a781d90677 0x1d0c19e8867134e))))))))) (q (q (q (q (q (q (q (q (w 0x26c432802f11c2 0xe9c42883af104a 0x2094017833a829f 0x76429c89f28677) (w 0x55c01788670676 0x21aa0ecc825102a 0xffc19182651652 0x76466d8aa710da)) (q (w 0x26c432802f0d92 0xeb441c8851075e 0x7661d3814f10e2 0x11ac19dc4c914a5) (w 0x21ac59483ff0a5a 0x2d74436832304ca 0xeec1de89a70bca 0xebc04d8865005e))) (q (q (w 0x21c41d6883910a2 0x23840ec83a7029e 0x5a4291414f8016 0x219c1ff81d9891a) (w 0xc8e4288bb7083e 0x16a446884db0b15 0x119c2df88691592 0xaf46bc86030c66)) (q (w 0x21b42c988f71a02 0x24ac46b87990646 0x167c46087d90ec6 0x2144432802f10e2) (w 0x20943f4807b074e 0xeb441c85a3075e 0x13fc48b88728647 0x21a456488d11cf6)))) (q (q (q (w 0x23dc6bc802f08ce 0xbc43687d91256 0x20e403d83a710a2 0xebc41287e9075a) (w 0x157407780768b17 0x2b240ed88010d82 0x382c45481d703be 0xbc20a841f10ce)) (q (w 0x1fa403d83a710a2 0x20e42c583af104a 0x1de1918865075a 0x21bc3e88bd310e5) (w 0x168c360846703a2 0x35e453a85fe8abb 0x31b44cf8a4902aa 0x2b244548867067a))) (q (q (w 0x8c03b88a50aba 0x219401783230b16 0x20e403d83a710a2 0xebc41287e9075a) (w 0x219c0aa8aa68047 0x1de01788a9038a 0x1dc564846708ad 0x1ec01788c10d7a)) (q (w 0xebc41287e91072 0x166c5f283ad10a2 0x21ac1f0822b0b7a 0xe9c005814f0046) (w 0x12340b4824480ef 0x1dc1ff841f10ce 0x2194017859b10e2 0xebc41283a710a2))))) (q (q (q (q (w 0x21ac1f0822b0b7a 0x1de005814f0046 0x74462a8ac9060d 0x23dc371886707f2) (w 0x1af4495891d07fe 0x23043ec87d50e3a 0x21b42d082650c6a 0x2f942de859100ee)) (q (w 0x8c435822b07c2 0x2094428883900f6 0xca41d783a7075a 0x53c3f4800b005e) (w 0x1fd403d88328047 0x53e20a8bb680ef 0x91600280070045 0x912183c3af0349))) (q (q (w 0xf7c47942459c66 0xd6e1ad8e108647 0xebc56589c511c1 0x47c0eb8ac90066) (w 0x21a4463886e882b 0x15764bc8e6888af 0xc1a096c12d0f29 0x12f424b4307882a)) (q (w 0xae01584f2882b 0x2b2c0ed81d70f01 0x2b2c23481da8b17 0x1d0e23a87848bcb) (w 0x179a16ec20b05b9 0x1a7a12bc3fd04ae 0x1a2c32543fd89fe 0x24c0ea468b97b2)))) (q (q (q (w 0x13a462c469f82e6 0x1fc343478598be 0x1e664e583be8f2b 0x1f460c28ab9133d) (w 0x196c27788950d01 0xeec6994895893a 0x23664a98a6a91a3 0x24ca479c0fd115d)) (q (w 0x275c4f58129024a 0x2f6418c4917894e 0x7c434f43198602 0x12741ee87988d3f) (w 0x1c4c2754799955a 0xbd617a8d948e27 0x1b0a48ecdd70b1d 0x233c71e46c38d52))) (q (q (w 0x25e62ac8d489267 0x269e1ce86190d29 0x58c3d580cf0a45 0x13923d5c8c10ec6) (w 0x11324e2c3c909fe 0x14c41ff85391cf2 0x124c29649d38a6e 0x3c436983ff0eda)) (q (w 0x3c64e98155038a 0x26ca249c355066d 0x33dc2b749d39b3a 0x1f3e01787ce93cb) (w 0x19324f9c5150895 0x113a326c48f020a 0x142a53aca2b09b6 0x19b4665450b9cba)))))) (q (q (q (q (q (w 0x232e01788ca954b 0x205255cc1690391 0xffc1bb4ac982be 0xb9c245863e86ef) (w 0x1e743cf86a50e56 0x904310860b0f46 0xfbc0248015051e 0x25145fc82b31676)) (q (w 0x265c3ec88d70d3a 0x164c38e84330faa 0x119c468892e85cf 0x1a762a687d08917) (w 0x2a8406e83470601 0x1adc24e8c2909de 0xd1e34e892f08da 0x1a76054881312c9))) (q (q (w 0x163a38ecd6713dd 0x75c72f872b8ac6 0x1c7638e81848f3b 0x1e7e03e8e031bd1) (w 0x1f460af8585158d 0x112a3eaccbb10e1 0x1e6c27384fd1532 0x23043ad87490792)) (q (w 0x160426c851e8f37 0x22c1e5844e8fb3 0x13dc2c0851d145e 0x14f438348d189fa) (w 0x32c3ec4a998a76 0xf2412788d109ce 0x329c045879a8fb3 0x1d6c3b187d909b2)))) (q (q (q (w 0x160a3cdc8c10e92 0xf242d2891113e6 0x3ce0798a0c8fb3 0x21c2460c53d0b05) (w 0x316c43848d19946 0x1f74566862693e7 0x1a8426f4aa185d6 0x43403d883a89bf)) (q (w 0x1a864238c970fde 0x2002566c48d10c9 0x15342984b2981fa 0x193e3278870965b) (w 0x21c259dcb1719b1 0xb841bc4b4b9c42 0x164431b864e96b3 0x30e442146378906))) (q (q (w 0xe44172837a9087 0x26c629c89b09723 0x2a3255cc08d1571 0x1c543b34a8d830a) (w 0x1d0a5d1c3391743 0x76a3a1c1db03ae 0x2e965658e5f1d82 0x95c2f3825502a5)) (q (w 0xbc046876484ab 0x12be01784ae8ecb 0x2ebe14d829915f1 0x101e0b384070a45) (w 0x21ba326c1630c99 0x2b7422647898f12 0x2ece0468e3515bb 0x1f7417582ab0f69))))) (q (q (q (q (w 0x257443842ab805e 0x1f7668888348f6b 0xc12253c4a710e1 0x197443843058c6a) (w 0x198633088708cbb 0x21c2324c64910e1 0x166c438464b8c96 0x23e647c88708b37)) (q (w 0x21c22d0c6350b41 0x190443846458c8a 0xc0e31a83028c83 0x21c225ac6350969) (w 0x197c43846598cb2 0x19de01786768cbf 0x19ca33cc02f0cf1 0xbc33a4673805e))) (q (q (w 0x127624e88708ceb 0x21c2250c4a110e1 0x18d425944a5894a 0x12de31a84b68967) (w 0x21c2256c4ad10e1 0xbc31444ab8956 0x188e01786228c53 0x160a2c4c02f0b11)) (q (w 0x196c4384583805e 0xbfe17f88708cb7 0x271a17ec2fd10e1 0x18d42cf495d8c6a) (w 0x271e0178a3c8b3f 0x23ba50dca1b10e1 0xbc52048ef805e 0x29065518870947b)))) (q (q (q (w 0x21c239bc02f0e6d 0x18d4192496f92de 0x2a8e31a8b08864b 0x21c2584cb1d10e1) (w 0x22dc4384b15962a 0x235601788d4916f 0x29c2099c13310e1 0x1f2c4384a71805e)) (q (w 0x1f363e688708f97 0x21c211dc23b10e1 0x18d45854b1b9636 0x2c7631a8b4e9617) (w 0x152a5a7c63516a1 0xbc3ed454b8c6a 0x2d4631a8bc48fb7 0x2f1a5dacc1310e1))) (q (q (w 0xe144384bc58c6a 0x2de65bc8870870b 0x21c25e3cc5d10e1 0x32644384bcb986a) (w 0x2f4e0178be0979b 0x32d24e7c635139d 0xbc34d4be18c6a 0x256e4ad88708d37)) (q (w 0x2eaa5f2cd4510e1 0x33344384bab8c6a 0x2fa662b887097cf 0x352a591cb2310e1) (w 0x18d45f84beb8c6a 0x2fc662c887097db 0x1c6a5cbcb9710e1 0x351c438471b805e))))))) (q (q (q (q (q (q (w 0x30366b388709803 0x21c24ebc9d710e1 0xbc3a342f985f2 0x304e6d388708e8f) (w 0x21c24a8c95110e1 0x36544384a819502 0x30d66db88709863 0x21c261cc02f1b85)) (q (w 0x36144384c1b9836 0x2dfe0178b7e9887 0x21c250bc02f142d 0xbc2b542fb85f6) (w 0x311e71c88708ad7 0x19a25d4c02f1751 0x28cc43846698c6a 0x205e01788169467))) (q (q (w 0x4424c6c6351319 0x23c44384111805e 0x1ade35b887091e3 0x29524fac63513e9) (w 0xbc3b74a55805e 0x238e31a88e28edf 0x21c23fcc7f910e1 0xbc37e4185830a)) (q (w 0x312e73b88708dfb 0x21c25eecbdd10e1 0xbc6334c539c56 0x315e70a887098ab) (w 0xcfa44ec89d10e1 0x2f54438433f805e 0x31666ef887097ab 0x3902380c02f0e01)))) (q (q (q (w 0xbc0644c5b805e 0x31766f888708193 0x21c2323c64710e1 0xbc1be496592ca) (w 0x319e65f887086fb 0x19c2293c02f0a4d 0x18d43b04671805e 0x1dae017876a8ec3)) (q (w 0x25222c3c02f0b0d 0x18d44e64949805e 0x29be5378870939b 0x11ba4b3c63512cd) (w 0x18d44ef446f8c6a 0x189e017862693bf 0x266a4f8c9f110e1 0x18d4442499b8c6a))) (q (q (w 0x2f465e88870910b 0x1fea553c635154d 0xa8443847fb805e 0x1de631a87788543) (w 0x21c2569cad310e1 0x26844384b6596ca 0x2a4e54988709343 0x22a2638c02f1d19)) (q (w 0xbc53648a9805e 0x2d6e5ad887094db 0x201a568cad110e1 0x2e2c4384807805e) (w 0x237e46f88709717 0x21c21f9c02f07e5 0xbc5c24ad795ae 0x2ba65748870970b))))) (q (q (q (q (w 0x21c2473c8e710e1 0xbc3fe42f585ea 0x14a629488708ffb 0x21c2012c02510e1) (w 0xbc440468b8d16 0x1e1443848818c6a 0x1e663cc88708f0b 0x21c2054c0a910e1)) (q (w 0x1b3c4384895912a 0x39631a80e48d9f 0x21c231ac91710e1 0x28c438433d867a) (w 0x3c601780f08147 0x36a3d5c02f0f55 0xbc17340db805e 0x122e245887085cf))) (q (q (w 0x21c21a3c34710e1 0x1c74438469d8d3a 0x1e6e017879a8e3b 0x23023ecc02f0fb1) (w 0xbc55048c1805e 0x245e6038870805f 0x21c2546ca8d10e1 0x228475648719c32)) (q (w 0x2ce0598dda9143 0x20944288a9110d9 0x46c4334a9190ce 0x14e44a0411b90d6) (w 0x1a4c30b8d289283 0x164c6c346178d2a 0x18a44194aa1964a 0x37341898626980f)))) (q (q (q (w 0x31de3b386bf05ca 0x207e4478d9f103d 0x20f2447c5c117f1 0x2fe642e885b1c52) (w 0x11ba63fc5390df1 0x20fa640c83f05d6 0x322e435886d1c52 0x235264ac2eb18e1)) (q (w 0x72264bc64b0ca2 0x57c57d4c998112 0x10642aa8b1c9943 0x1247514ca3877a) (w 0x32d63b68b949953 0x129c21b89a11469 0x3647164cbb98a6 0xfd41fd890f09da))) (q (q (w 0x4740ff89250ab6 0x22fe45f84e48ab7 0x35ea267c4cf0299 0x192a487c0c719f2) (w 0xb7c32540e181c2 0x32fe0aa86d4997b 0x326a665c54f16ad 0xa646ce4ccd83fa)) (q (w 0x1be2667c2a117ce 0x604439886909fe 0x15342ac853905a2 0x252c30c8865162e) (w 0x21ca668c94b181a 0x394443c88691172 0x20940e781cb029a 0x14cc0aa83270e52)))))) (q (q (q (q (q (w 0x8341b58b990ca2 0x21940c481810412 0x267c67c8c4f18a6 0xa6458b8329125e) (w 0x186411d8cd10d2a 0x186466787670dba 0x20e403f87408397 0xd02193c2bd0592)) (q (w 0x14e44a584770302 0x2ea245cc5590a9a 0x55429a4c4f82aa 0x21441758ba90c7a) (w 0x1eb44bf8651086e 0x1a541c785db15e2 0x2e640e589a70c32 0x1a5414c86331172))) (q (q (w 0x21b229ac6191172 0x2ea22edc2eb0f72 0x20e41d8882502ae 0xbac40a886d0f72) (w 0x14d45d583a3071e 0x2eac1ce88510396 0x30ea319c1cb0a6a 0xefc2648851189e)) (q (w 0xa6458b863313a6 0x238c5d5838f073a 0x72e30c81cb0a6a 0xbac430885511a9) (w 0xbac31345358b5a 0x235429a885509b2 0x75c26b886510e6 0x14e4742886889b3)))) (q (q (q (w 0x135c43288731732 0x136626c865103ae 0x14d6106839d17d5 0x222226cc61909b2) (w 0xc9c03f83f5187e 0x13fc2df87ef077e 0x251445986770cea 0x20e415e87670f5a)) (q (w 0x267c431407f8592 0x197c328886500fe 0x21cc26c86190d22 0x1fe30c86950ace) (w 0x1fc319c6191675 0xb44319407f8302 0x197c497807f0c67 0x1fe26c86190d22))) (q (q (w 0x186431eca41125d 0x37426781e68fdf 0x1a3c263868b0c96 0x1fbc0c08cf90cbe) (w 0x1fc1ce83a306d6 0x824106832909b2 0x318a03fc1d70c32 0x79c67c811d03ae)) (q (w 0xdac1d181811596 0xca426b8209041a 0x75c26b436b83ae 0x61432f899e899f) (w 0x18645d586950d22 0x72c03f836b09b3 0x30c42ff859c80ff 0x16c02e8a311756))))) (q (q (q (q (w 0xc040d981d51602 0x8341d5817300e2 0x18cc0c0468b8c32 0x2c1d8822d0d16) (w 0x75c0e584d90412 0x20143e846338652 0x1cc433886d102a 0x279443182830546)) (q (w 0x1864168846b0762 0xeac42880090396 0xa0c63081808507 0x1fc43489db069e) (w 0x14e4742428383ae 0x60443981890d17 0x21a40e584d910ca 0x2e9c1d581948fa3))) (q (q (w 0xb444ab80990066 0xa0c31980050fa2 0x1fc0eb89db0396 0x31c01b8cd8832b) (w 0x1864168809300de 0x1c434581b280df 0x1bc0c0887302e6 0x65408c81130016)) (q (w 0x72c26c886513b6 0x1be0eb807f10d2 0x241c20285970f6d 0x21b412d89190dd2) (w 0x279415188630d5a 0x4341a9835109fe 0x219c03982d108d6 0x2b2c656882510e6)))) (q (q (q (w 0x13644328619050a 0x1bc03f88690396 0x3a12037c1d709ae 0x135c4398869100a) (w 0x21941d181d70396 0x1f62037c06f06d6 0x20544358d9f0f36 0x2194434807f90ce)) (q (w 0x257c5928913151a 0x15da089c8630a8e 0xbac5d48d370f72 0x1afc42881130b3e) (w 0x11ac1d888390ece 0xe3c0e586190302 0x1bc1ce83a31bc2 0x44e1d184cf1596))) (q (q (w 0x21a403f81ab10c9 0x214434a88631792 0x2b2c1d888390756 0x151c4af8b251226) (w 0x604168846b19d2 0x18640e5806f0226 0x11dc580818880ff 0x5546388a18832b)) (q (w 0x2d3c43241ab8366 0x2f9c67489e51102 0x2c2c56642838ca2 0xa0c193886b0c4e) (w 0x2c0423e86910ca2 0x214417587e910ce 0x1fc0ca8cad0756 0x18640898be70396)))))))) (q (q (q (q (q (q (q (w 0xa6c674428380de 0x19444368c810356 0xbac1418699170e 0x18645f3832910a2) (w 0x1fc0ca8cad0756 0x133c0eb806f0226 0x33a41648d5c80df 0xfd4586407f8412)) (q (w 0x65624686268227 0xd020d5c07b0e81 0x186434a85390ac6 0x221a141c06f0746) (w 0x320c4114285903e 0x7e4570429b9ad6 0xeac4d642a388aa 0x14e441c847d088e))) (q (q (w 0x21441ce86950752 0x1bc30c82a310ce 0xa8e0e5859f0506 0xa8c30c853510a1) (w 0x1a443288c808547 0x2ea412d838f1356 0xca4433815f1576 0xa8c2cf81cb0c32)) (q (w 0x1fa151c283102a 0x1a445d586511622 0x2b2443342c98c32 0xb241c7878705a3) (w 0xa8c141832905d6 0x1eb44bf87670d7e 0x3a0c34a42c98396 0x1fc6f085a10ade)))) (q (q (q (w 0xb24428407f8c32 0xca4151807f0a6a 0x1fe14181cb0c32 0x10aa151c5390855) (w 0x1bc0e582c9900a 0x1622037c8690506 0x1db42c441cb9222 0x1fc3f7806e8507)) (q (w 0x1fe67c8cac80df 0x21aa193cacb0aca 0x2d14417436b8436 0x317a22ac2110436) (w 0x2b2267c00518de 0x50448344d98556 0x2eb45d08d5510ce 0x214450588650652))) (q (q (w 0x158c0d285591002 0x5041d581a48283 0x2d3c1df41418ac6 0x5042b385590aca) (w 0x79423a87e88283 0x79c40a8801124a 0x328448241418282 0x15fc29c8851102a)) (q (w 0x5040c0855b10ca 0x14d60ed83ab03ae 0x77443e455b9d7e 0xb0415845679032) (w 0x6fc6cb86ad0426 0x156e2ad8aca8aef 0x113c2d385bb10d5 0x25143a485bf1142))))) (q (q (q (q (w 0x35e43b385a5095e 0x280230cc8390c3a 0x3744eb4633965a 0x32f206ecbc713e6) (w 0x44c1df47878ca2 0x166c598860d0476 0x1e6e2c889d08477 0x18345cb86591219)) (q (w 0x1a665ec86988fa3 0x121e24384c50be1 0x113a3ecc6a51531 0x1eac35247ef8782) (w 0x20660b68aba900b 0x169240fc2cf0a1d 0xa2c13745b78b6e 0x6ae16181aa84df))) (q (q (w 0x138a42acbbf1959 0x20a441a84ff0c3e 0x37c5df84589053 0x69414048819c66) (w 0x209409180f70d82 0x21a42b58814910f 0x3dc071456b90ce 0x76a450c079104a)) (q (w 0x2284459c1d7035e 0x132c440805900a2 0x2ba443c887098e 0x22047198887075a) (w 0x221e03d80e29103 0x1d7a440c88108b1 0x1f9c602875f82d2 0x2c21083a70fda)))) (q (q (q (w 0x1f9e241888707fe 0x1e62450cda91001 0x1f9a45cc99b1462 0x38cc09188811142) (w 0x1f9e07b80df104a 0x2fca3afc75f115d 0x1d7c42847e78fce 0xfc434475f90ce)) (q (w 0x12741a589671172 0x38cc06f846911c2 0x10843f380970686 0x204436a43439102) (w 0x38cc1a1800a8697 0x12841df434381be 0x26944e585a11462 0x8a3f3c0210b7a))) (q (q (w 0x1162440c34301be 0x10842f28d2110aa 0x6ba450c1d7000a 0x2154656806d1322) (w 0x24365d281d7000a 0x22ce02c80511165 0x18602b8061035d 0x132c0eb858f1219)) (q (w 0x22864508cc10962 0x1d7a486c1fd00c1 0x120c07b895787fe 0x22041d388251142) (w 0x30124d3c0df0686 0x1a3661388390d1a 0x7ec0368cbf035d 0xa0422c468d8d1a)))))) (q (q (q (q (q (w 0x269c346834a935b 0x330425884cb074e 0x220409888a101ee 0x4c606f88250686) (w 0x22841a5c0f71359 0x10841a180df104a 0x1b52098c8810262 0x120c2db434395de)) (q (w 0x13a407b88650782 0x381a098c1310d1b 0x74453e41fb83f6 0x22061b387a708ce) (w 0x1b04264846714a5 0xa44d289cb1246 0x4c406f81390042 0x1fc471487f29143))) (q (q (w 0x7e424049a78fca 0x272c45084b30776 0x37c09c80290042 0x11ac50849ad8262) (w 0x12cc4ae83bb135a 0x116429280a901be 0x37c09c80210052 0x1f5c43949ad8262)) (q (w 0x280643289d190d2 0x228645089ad195a 0x2284235833b11c1 0x116429289cb134a) (w 0x37c09c80210052 0xa401387e70262 0x228609880df0272 0x70a4d6c2c31229)))) (q (q (q (w 0x163c0eb81fd06c2 0x1d9c43386dd01ee 0x228406f8cc1104a 0xeec2408131016a) (w 0x37c45084b1077a 0x8401483cc816b 0x4c409c80b51366 0x12c426483bd1982)) (q (w 0x20a205ac0df1142 0xd8607b882d0152 0x14f40b3816312b1 0x1d8c271851d0a46) (w 0x3407b85a50eb6 0xa422c83ff06c2 0x219405a84690042 0x12dc24181310272))) (q (q (w 0x21a406f88a11982 0x228405a846910ce 0x2d424e88e0816b 0x21fc0f189ac86c3) (w 0xf3641587ed1106 0x1206315859b18bd 0x28a315c0df1881 0x48427481310902)) (q (w 0x296c22c40a3816a 0x13a406f81210146 0x29541e640a3816a 0x1f1c3ef8843100e) (w 0x964661820e879b 0xf3417c82d906da 0x1824348448191a2 0x17dc16c836d04b2))))) (q (q (q (q (w 0x259424083cd0c82 0x6c1b080f71072 0x267c22c80270faa 0x844e583bf07f2) (w 0x28c097849d09d2 0xb6605a80df0262 0x19042fb82a30d1d 0x19243288ae4879b)) (q (w 0x394415d82dd0602 0x2c8c18b89168903 0x30cc15a8259041e 0xdb41e68cc50902) (w 0x201c24e899f12ca 0x1f5400d83610fbe 0xefc1fc8459004e 0x127427480211396))) (q (q (w 0x4bc16c83a9016a 0x6e06f81310146 0x37c44289b312f5 0x13a400d8aa3098e) (w 0x37c57340a3816a 0x17dc3474259816a 0x209216ccbb918d2 0x2e6c3ee43619736)) (q (w 0x116416c88690f2e 0x964097802108d6 0x131c06f88850262 0x2d4274801b1546) (w 0x69200dcc170146 0x9640d242d995ce 0x13a40518bbd0036 0x3544603401b816a)))) (q (q (q (w 0x1dc436e87a9038e 0x1f8441d85890eee 0x14e430182110ab2 0x20e429985ff1462) (w 0x16402d8a590b3e 0x1e420f88cf0bb2 0x267c470800b134a 0x129c24d89a50042)) (q (w 0x13a406f80f70036 0x37c626401b816a 0x2d427484590147 0x20d42df898a84b3) (w 0x26a425785930436 0x1f8c4198d51105e 0x1fda1b6c8211062 0x223c2df85f1188a))) (q (q (w 0x6ac3f989a70b26 0xf3610d87ad0f92 0x223403b81e3038d 0x24b41e640778fea) (w 0xf363b387150436 0x1fc444481e3110d 0x120641b80e283c7 0x1dc0f183cd107d)) (q (w 0x16943d386bd06da 0x309c41c8c7306ce 0x267c12c800511c2 0x13a4098848301ee) (w 0x2d425385a10936 0x1f7c24042598036 0x78c03b8121079a 0x120c07b88390016))))))) (q (q (q (w 0x1de2d286bd01be 0x17d42f7828b04d5 0x150450741e3854a 0x2264445816f0d66) (w 0x18fc17682eb03c6 0x1eb44bf83670eda 0x35520b7c5471382 0x20241d48b8d190a)) (q (w 0x1140b7886d0b26 0x4843ef80e30daa 0x1d9c38a80f7001a 0x20fc00585a118d2) (w 0x37c241807707f2 0xefc1f583ff0a26 0x305c634849b0826 0x6c2d082590842))) (w 0x267c05a84a70262 0x126c47080b50936 0xd816a 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(6,67707926522696850000240671),(7,1188999232510689289),(13,8670978636972389810327),(17,963884131992879242),(18,129207314276466),(21,8486470643495065673878),(22,59847953079089831810809991),(23,66499000275189672045895722),(24,32342123337914710390685710),(30,435805674616520401644369838214),(31,1117019163707097185),(41,4462669911486872350414054800654482),(42,6494024117452704669832),(48,8117481711128026448011),(51,10551749296938616569873),(52,15100797073),(55,16174653495),(63,1085490669726973985),(72,23575750664013640577925126),(78,86871620329505),(81,116008611340426),(84,16711909490),(86,17044175241230),(88,265729972281516046),(89,123709756219537),(90,963886332626845847),(100,747786514375157185341655736334),(106,1035928528602734689),(107,136903896244412),(109,20106885893416393068330141798646513702),(110,8338914727845095194738),(112,1098993768202395762),(113,17594266599438),(114,950359589014364275),(115,64987511238522682488291475),(117,64383048328715367900954771),(120,66196436693304502038814734),(121,4462655047742924050855373231497355),(136,9150666050926625734753),(137,132506655146185),(141,109416273159295822887477290),(149,1504330933032574990),(150,968389382498607239),(152,950373333110866071),(153,968391028410359922),(155,12618009843415447429145),(159,130869503709918554684006414),(160,121506236358689),(164,8080597252170094690443),(167,71032730763038616022532234),(192,123155772473377),(193,14905446625006609326090),(194,995415378846400626),(196,132505916514461),(197,83015208484878),(200,1085497268072366249),(201,15101231182),(202,522480784801194034),(203,8043618172539877081231),(210,123155906756641),(213,4169428061659701960721),(225,1288047087694594070),(226,1288047087694594062),(227,1288047087694561294),(228,1288046537603203086),(229,235851754471456),(232,123708950061103),(236,104576326557677776622018591),(237,86871888756769),(240,4169401059855831392281),(243,123155772538913),(244,34759827421229969580310534),(245,123155504037921),(250,5866753748655930482823),(252,16712081615),(253,66496713050082214595928203),(255,15100797085),(257,134155586912370),(259,222104838832168),(267,13208413748962376736809),(270,31131758528153741401669642),(273,1121523314097250473),(279,136905372786913),(281,123709823377563),(285,1085496718316494962),(286,123705863905308),(289,1612345298024603689),(290,13893034119),(295,12618036865563303231567),(296,136901547139241),(298,74962256302711064495333524),(299,136355549880457),(300,67707926522696852953088151),(311,10994750418568285085706),(312,103367400792108542871592982),(317,1058470170803527819),(320,78617229123606),(321,226505905635360),(322,856729468851422472749632340027),(330,129207784669357),(333,767579045237236939775961128998),(334,129206173704365),(335,886401642377635721902182293551),(336,136903963025522),(337,14831853600),(341,34758794277445106273533967),(354,4132304886632550826000),(355,98967926202513),(356,119857237205024),(357,56826413324833400894414988),(359,136905372786857),(360,119857236893723),(363,131953543487662),(364,67707778710022692942200865),(365,1914056233065988110),(366,131953543487632),(368,17833685210871661313736710),(371,284759156212289103443089768486),(377,6287829244992428595538186706436102),(378,68312352552513623454531698),(380,124257364779122),(381,55314960695216860261900319),(382,100617327632498),(383,102816350888050),(385,819754100241612915),(386,837768498751094899),(387,1008920128266493985),(396,544749839051600474697813344396),(399,815239503753166984),(401,118211392774279),(402,1117022464725647475),(403,1085490670330953761),(413,8855491118653964443852),(414,4766908538978287230469930816168050),(415,50583642456090),(416,15033139232),(417,8117553791803418992662),(419,1085494518890553458),(421,7637861882502268059679),(427,2103172047373022330904),(429,55315034689386229911437448),(430,136905372590238),(431,8892371075658583056529),(432,136350046290017),(434,1121530463204581529),(435,413),(436,9187577553474702426318),(437,126447528566823),(439,120410080493651),(443,7505387883296789250697935456788507),(446,2170366398229017461856369264246802),(450,1017933926604693618),(475,86446239720617418101612566),(500,986399382491603098),(505,34155438253347557710372878),(507,1062978719844090062),(510,4464621029226963460152),(515,12765556771658379026443),(519,32039633624114613744893962),(522,12470512455318239862802),(523,13288783958),(531,128657491869899),(533,6510313504),(542,111611974123661),(549,183623744045126),(550,183623744045070),(551,183623744012302),(552,1504245711217672206),(554,68311725110943160459386910),(555,1585399025262854176),(567,1053968764427460658),(574,16712081486),(579,517967839459205205),(581,1085493969134739570),(585,11437526291493953937430),(590,118211795902578),(592,120410819158130),(594,117112149532786),(595,120410953375858),(597,118211661160562),(598,120410684416114),(599,7584153648),(601,963886882650996851),(602,981901281160478835),(603,981902380672106611),(615,571996610391708740530277302411),(619,16175079584),(620,34758794277445106609111062),(622,1062178850905948235338357096462),(623,1585333595798175776),(624,12617969311018801217558),(625,1540279456911474710),(626,1540279456911376406),(627,1540278906820018198),(632,118207566995527),(634,8892344039765488967711),(637,1044962122311319758),(642,442414),(645,240187269024894923367306575878),(647,1121523862779265176),(654,1558296054712647754),(655,1558296054712647706),(656,1558296054712582170),(657,1558295504352788506),(659,409845160357371918),(660,1058472916428152946),(661,32438948806682),(666,995381289220464673),(673,34155954825249060334985233),(675,416),(676,121506639249441),(677,8670983144970533838963),(685,995382389537398817),(686,71335294236808805858263178),(688,123709890822301),(691,8265123215508592926751),(692,1008927827197329564),(693,1008926173767655438),(694,12618090910408166268998),(695,132506923368636),(696,10551974491763392094230),(697,1504255607157899278),(698,8043708259925788590112),(699,50180648889354908932115562439477747722),(700,86445796845599329597259807),(701,10551929453568162258958),(702,355801964828901393),(705,193520556802136),(706,347),(707,12987052816778924843040),(708,193520556802080),(709,968360791773462561),(710,371),(717,129208120270962),(719,15436898419),(720,15705333875),(722,428),(726,30790016974870),(729,517946396499173398),(731,47834259308566),(739,1098999267841179804),(742,891425031574052344718489354278),(749,8633594173442526470191),(751,1085494518957547689),(752,9187559539075454533801),(753,8855486620552029077654),(754,113810057953313),(760,63779392733266),(772,12685107368),(775,1085496717980942542),(779,1085488469898657973),(780,59848248285538505636569102),(781,1099010266178748593),(783,343),(785,202317723697256),(786,13577348635934797389872),(787,63779392602162),(788,202317723697200),(789,950373332573937807),(790,10551893420373029634070),(793,986403777719517217),(794,986406529652744306),(795,97863179329587),(798,132506990682226),(800,134705409843314),(801,9187428909396083916950),(802,124808731189362),(803,136904365981810),(804,134155586650226),(805,134154512908402),(806,856757880895007686586643243027),(807,124258908258418),(812,16712114290),(813,136905641074802),(814,136905640812658),(815,16443416690),(816,16443154546),(820,9150688560678224183411),(822,335),(824,486447589735653418),(825,1693419988130267224),(826,1693419988130267192),(827,1693419988130136120),(828,1693419987324829752),(829,132506251952285),(831,1121530463137374361),(833,136905573867704),(835,1504261105521385486),(837,121504155836503),(838,14161600663),(843,134155184078957),(844,73753182850589355383611538),(845,517972787932479526),(846,136904701649010),(847,716158662482206859),(848,2676402520823317751747073096962196836840636447),(849,708172734500929640585205383199),(850,213856219643910),(851,8486466158039661658246),(852,216055242899462),(853,12618523254323059023903),(854,213308745809960),(855,34456525915544702910005266),(856,222652312666118),(857,224851335921670),(858,1842038771873669164),(859,118211795632242),(860,1896072624640409638),(861,1400676665629884454),(862,3514655),(863,3547451),(864,15101231311),(865,145686498721798),(866,3350797),(868,837756402579759239),(869,3514641),(870,3547409),(871,118211795402866),(872,26296202859679909463449626),(873,3383583),(874,17594266632214),(877,4427475311459307946008),(878,3547423),(881,427444833521999235499864098696168592367630),(882,218256548134952),(883,220455571390504),(884,3187043),(885,3187015),(886,48362825755862776908226697),(887,162181455118376),(889,162179173138438),(890,32038452888361113923944458),(892,53332488683552),(893,986406525961584774),(894,463901001343385614),(896,4169432561411038691342),(897,17594266632206),(898,981871590654828571),(899,213310893555784),(901,1697887849535553558),(902,136903291977842),(903,3449143),(904,963870386016215063),(905,9187577554025263587538),(906,3547447),(907,8707921672960638042284),(909,32989308665882),(910,1013431426623324274),(911,123708950962329),(912,13208332681418425950255),(916,10551929453568162258970),(917,15100805277),(918,3099395317538511470598),(919,3285347),(920,3318109),(921,222656742391880),(922,224306009833544),(923,396364600662482975),(924,25995004526041467670028294),(925,15052930516600733884422),(926,136905641001160),(928,463901001410535438),(929,1013430323286081569),(930,104576326593708772664172570),(931,409871001766641678),(932,3514703),(933,1121528264315601077),(934,3187027),(937,3383639),(938,102262299353139),(939,3449175),(940,132506251927705),(941,3514711),(943,65893319727128563497033750),(944,1085492317383893107),(945,3514715),(946,355810211233259546),(947,432),(948,1824024375511933004),(949,481941791085092943),(951,542278793642921171429886263318),(953,3023201),(954,1058466323049701515),(956,8634058124472252817434),(957,9003029041347177382002),(960,1013428124396994705),(961,104576031409769848825667615),(962,38386042735230309766337391595998986354),(963,115456573587507),(964,13208949747138566045766),(967,1837521980254511180),(968,8633913996085943459883),(969,1010267275345448851108805279782),(970,12322906976431190171665),(971,6510280736),(972,8523364149786573914226),(973,13208990287238907355206),(974,123705662570529),(975,100955858443749050693181457),(977,4132561606655254822952),(978,945838393240854617),(980,3481969),(981,409868250168680467),(982,420),(984,100061396852759),(985,123155503128607),(986,1062978720179241074),(987,58830449360938),(988,481918149437308975),(993,86441553801710807428620317),(996,3449191),(997,124259646742642),(998,124259109585010),(999,32989308600346),(1000,1121528814138777714),(1001,34155733468823776454246414),(1002,1058472919313989746),(1003,66526963752992),(1004,29319882629919617180581894),(1005,4243215057748501389391),(1007,1008893188151312417),(1011,571994494623927941041799487623),(1013,927828394320977935),(1015,183631797149710),(1020,1013428127551111282),(1021,3579064684661128249358),(1022,481918149437284378),(1023,7859263322892843270280),(1025,14430126103),(1026,117571393598228069070487558),(1029,120410617389210),(1030,12766200861180406939674),(1031,1117015863091470423),(1032,8043618172539943247899),(1033,1121524415823880413),(1035,510087517066062468189822115862),(1036,4243160996958571937803),(1039,9187564043776405455000),(1051,6715398548333900587023),(1058,8043618185727237677083),(1060,8634112154473641828406),(1065,7600896314764337471503),(1066,67707483562114764608946209),(1080,136901345615986),(1082,26391433527334),(1084,1117015867252736089),(1085,1049465171444646094),(1088,1117019166526267439),(1090,1103501769634365555),(1091,211686776753012753),(1096,846853145309220564801958363154),(1097,8855473083357954695207),(1098,1121514519010951282),(1102,8523382168583935721586),(1103,83571004678176),(1105,1504255607157899334),(1106,113813011112078),(1107,15101190160),(1108,409860003831472142),(1109,11142342353119804121105),(1110,12323415953562860642318),(1111,10551947470165694996502),(1112,9150553421901130899488),(1113,66496749916543816112889889),(1114,8264979067335235330075),(1115,1058473471284658290),(1116,8523364149784292212875),(1117,113643491678320666228826199),(1118,2892063),(1119,103371717906723774963310614),(1120,1585320401255989325),(1121,7932820613957418115208),(1122,12987052816778052313120),(1123,1585329197751664672),(1124,10551803340134145040406),(1125,66527433523256),(1126,1058466873409683663),(1127,1058470171944542347),(1128,1121525514999611506),(1129,3099395317540793450536),(1130,66528238829624),(1131,3481959),(1132,126458267320526),(1133,544999334170386520),(1134,9150666051479267770566),(1135,1017931725836279922),(1136,14228775057),(1137,1117025213437550707),(1138,129758144512043),(1139,8671010164368401842290),(1140,91277847448039477437923375),(1141,1013430327111737551),(1142,108202661326189092844003375),(1143,544983387359035417),(1144,1017933924591100018),(1145,86441553675610017862246425),(1146,7416298266895443984529),(1147,11142315338119512449038),(1148,842271545871089778),(1149,14430052502),(1150,14508844018487257410519054),(1151,131955691208861),(1152,16375980203),(1153,1058466322848489614),(1154,14831845466),(1155,517963990832963606),(1156,12322780866295170981919),(1157,103909955985435),(1158,68010194835032369567793291),(1159,4300328926383309274431919636971656),(1160,3514721),(1161,3481935),(1162,14508844000472858901004305),(1164,463919145969901590),(1165,963870386419859479),(1166,132506252435616),(1167,123709286899916),(1168,15101190304),(1169,123709890977999),(1170,15101305032),(1171,128658296430691),(1172,120410416455834),(1173,3481903),(1175,16175079636),(1176,15101173920),(1177,8670987648569691291822),(1178,120407194820742),(1179,1292563332980850710),(1180,355810211233259542),(1181,1292580927314640918),(1182,26599578080260235488083990),(1183,2547999),(1184,15838453821),(1185,15101190177),(1186,3547439),(1187,136900741759129),(1188,66194370657973198062354454),(1189,14832853192),(1190,9150593984536427307062),(1191,2892119),(1192,16711614578),(1193,14430126281),(1194,120410952876179),(1195,65893947384805828914831382),(1197,136904365719666),(1198,1103499570611110003),(1199,3416411),(1200,123708481183889),(1201,12618554848791562485782),(1202,16712007794),(1203,9187460449436949430387),(1204,67707963308071667656384545),(1205,1080992018707628235),(1206,2941271),(1207,1080992568530608242),(1208,67706339863979995392180257),(1209,13208413754460270542886),(1210,8633787858466026315806),(1211,118211795402899),(1212,120410080764061),(1214,86871015424022),(1215,3449203),(1216,8634058125027579117706),(1217,132502963200105),(1218,136351858475181),(1219,833263249520951440),(1220,986406530055766216),(1221,616564261504849560192244039702),(1222,1053968764359983142),(1223,118208171532426),(1224,932353984919879819),(1225,1918659564040838266886),(1226,32340684347767820887670790),(1227,3416435),(1228,11142315338119445266446),(1229,69823399115032921807872115),(1230,53199119357152700186869899),(1231,16174973135),(1232,1058466873409724530),(1233,129207784136843),(1234,1058466322848465038),(1236,13577348635934461386769),(1237,132506923581610),(1239,16376365117),(1240,1032476752812825342963425402906),(1241,134156593750236),(1242,120410617757896),(1243,986406529451647123),(1244,1035945575932190859),(1245,15839494325),(1246,109411771653779054783848495),(1247,16376365165),(1248,3416427),(1249,66526963793952),(1250,103367622153040725921095702),(1251,3579064714900315308054),(1252,66195662330929307807113371),(1253,113813212414094),(1254,111834272426527470155358258),(1255,9150688572223633391731),(1256,136354474942496),(1257,9003096604687772131504),(1258,129757137436840),(1259,120410952876146),(1260,968390482010407062),(1261,136349642858551),(1262,113813077803094),(1263,986405980031524979),(1264,120410953392282),(1265,123709756268697),(1266,132506923270320),(1267,1040449725315760270),(1268,1058469622188712090),(1269,120410617782426),(1270,968390482010407111),(1271,123709890977992),(1272,120410818887794),(1273,1017933926738837618),(1274,74962293205220706565341299),(1275,7933045821426375999626),(1276,14228750535),(1277,118211728728214),(1278,102261762416683),(1279,129207314784410),(1280,136354475982880),(1281,121510196502728),(1282,995413729310507158),(1283,123147517157401),(1284,118207903088787),(1285,1302582),(1286,8117283551094550700171),(1287,1585329197751697440),(1288,1121530463741853896),(1289,13893181585),(1290,1013427028307992727),(1291,436899197472727065),(1292,1302574),(1293,1017933926604423282),(1294,134155519877308),(1295,16712106153),(1296,118209782145162),(1297,279803768576604364068803043350),(1298,124807925784691),(1299,27506272503542194532073478),(1300,1116992773346967574),(1301,62128917250080),(1302,15090940898005362073618),(1303,27506161805062804009533446),(1304,15503794342),(1305,1099007517198532722),(1306,8634067138824709456076),(1307,8892389117548709028058),(1308,927837191353401366),(1309,1080987619922919581),(1310,3579064684661128249366),(1311,8486430115495793778730),(1312,129757473316978),(1313,1504253408134668358),(1314,64987548258139110620332170),(1315,1040449725517127830),(1316,1067469673812541582),(1317,32039412254177976394047494),(1318,129207784661197),(1319,129207784562893),(1320,1085494518957400233),(1321,1099010266179010764),(1322,409860003831472150),(1323,183632065585222),(1324,120409946185867),(1325,1058459725509836934),(1326,2914918856409968099342),(1327,14430126215),(1328,508960090381549647),(1329,136905573720217),(1330,932356186828890247),(1331,968389382498762887),(1332,2914833287466285522969),(1333,1035946125889749192),(1334,981886983951613974),(1335,128657961640050),(1336,113652751966364216383438932),(1337,67707963312575267686416417),(1338,826978101976098343806891646990),(1339,13208413754460270772294),(1340,129207784259659),(1341,136904701657257),(1343,1121523315976364201),(1344,1121520564311597170),(1345,554652754017426409053639278728),(1346,1040424433863508106),(1347,353),(1348,1040455772629557383),(1349,136905574195431),(1351,8486322008206566809616),(1352,94909310897861870236352559),(1353,120958427046002),(1354,12765561280205473407007),(1355,911160443089524823708240871496),(1356,1747449987975569480),(1357,11437373169657520209951),(1358,12987016787981905813536),(1359,12617969311018801094687),(1360,517973337956999210),(1361,981902930495455347),(1362,58829979639878),(1363,8080637785666051260531),(1364,1842020078430904330),(1365,12322888965331752706122),(1366,127008023134415),(1367,10551893412126692425745),(1368,1058470170803470504),(1369,118211795427475),(1370,10551803352778528759833),(1371,26297235985448724523532298),(1372,86441553765684210439544854),(1373,517946396431958042),(1374,109416679050727388246532170),(1375,134156593750109),(1376,195164521971718),(1377,186368428949510),(1378,720663361888641039),(1379,12765628834750780792858),(1381,123155906789409),(1383,1540347076943732758),(1384,8670956121169920614514),(1385,1121525513388925042),(1386,34759974995184208725999622),(1387,9187537018878160076914),(1388,1531950),(1389,111829881547431942942285874),(1390,826971452515142071075974823950),(1391,299607785746815195682787483658),(1393,3911169165215450349574),(1396,117110606110834),(1397,30830486416546749686562822),(1398,9187559541275551695048),(1400,1121526064285843656),(1401,14429634643),(1402,16711614581),(1403,132506923532469),(1404,544757697290793403921059741836),(1405,517964540790104090),(1406,179771359182854),(1407,118211594150041),(1408,14832697501),(1409,1085497265186119825),(1410,1666456664415027250),(1411,132503232192657),(1412,124259244089458),(1413,1040451375120064627),(1415,1085494518957662409),(1417,1121523315976626377),(1418,8892389116448459006066),(1419,132506990485680),(1420,118210788843673),(1421,1062978720179503218),(1422,8117553798412569755763),(1423,118210789040281),(1424,1044962121573015718),(1425,124256962101362),(1426,424),(1427,66526963761184),(1428,83566574952471),(1429,103915392925853),(1430,123709756686490),(1431,3431499767861029175324),(1432,1085496717980950733),(1433,56831271429371022594851252093531553823),(1434,986406530055225478),(1435,14429634631),(1436,1630361895557636173),(1438,111830102944381927290249266),(1439,414381198463688733),(1440,1058466873409265803),(1441,136905372786901),(1442,127008761258150),(1443,359),(1444,127008022642823),(1445,70730462468694406227099762),(1446,118207768879242),(1447,119861197480051),(1448,9150643530181656510579),(1449,14429085719),(1450,1666466566462398514),(1451,120960977158219),(1452,6368825186185023938097789209231366),(1453,16711491698),(1454,121510733349021),(1455,127008022716551),(1456,118210788843655),(1457,8560329705972183711912),(1458,136901278662770),(1459,127008023060630),(1460,16712106041),(1461,1085496718316134569),(1462,1058466323184050376),(1463,12618090908207934595091),(1464,1121523315976560841),(1465,1085491215858892833),(1466,129207381868717),(1467,1058470171474780360),(1468,990912325082046578),(1469,1053962166820683855),(1470,32342123373969347006685210),(1471,53332421484576),(1472,111229698818183583327068231),(1473,53332421115933),(1474,3800385095994014294027),(1476,11437373171306787553299),(1477,9187564045424867795058),(1479,6752269527285920612497),(1480,11585073224685896048666),(1481,12684951709),(1482,193520556769312),(1483,1121526064285810802),(1484,16376365229),(1486,968391028141801606),(1487,130306826453197),(1488,311),(1489,30239925518358),(1490,10604478497),(1491,53199119357155448965939336),(1492,517946946456313882),(1493,1117025211356913779),(1494,100065759387671),(1495,544757696995631995089851752600),(1496,9150666051479267893455),(1497,826971452515142071074364317714),(1498,74962256311735308865028210),(1499,8670987639222433071242),(1500,136905305669845),(1501,1121528264047296712),(1504,851282596570955932),(1505,1103511116020621519),(1506,981902930159935603),(1509,1121520564580032626),(1510,986400482003206258),(1511,9187559541275484586184),(1512,1121520566325100658),(1513,930967483754975380807849967688),(1514,118208171499634),(1515,86441553801713007995387935),(1516,851282596369686674),(1517,113812742193227),(1518,8634067138824910782578),(1519,1666430276136091730),(1520,121510196109427),(1521,13355924648406880313355),(1522,1099002568590942322),(1523,136905036890226),(1524,1017931727581429874),(1525,1117022462577901683),(1526,74962256307208068395270259),(1527,136904701190297),(1528,8338874179505261527154),(1529,1499182),(1530,12618090910408166268950),(1531,5903674262249538740366),(1532,7261682063565781206096727329161263),(1533,8670879544034477555811),(1534,986402131471908998),(1535,118211594543305),(1536,1049459124130234482),(1537,16711614645),(1538,708167595791243854139286085654),(1540,1950089428668301334),(1541,205060126621702),(1542,120410953293938),(1543,8265123232005697019962),(1544,10551893420373096783894),(1545,136903963148402),(1546,116008611299462),(1547,116009685147786),(1548,118211392749703),(1549,1058472919582457970),(1550,70730204160225928333607050),(1551,74961665795205130460020768),(1552,1842004685268148230),(1553,1824007878944710662),(1554,113812741644303),(1555,932356186829086859),(1556,14765433011),(1557,120960977551507),(1558,1044962122311000233),(1559,8117414157133615882380),(1562,1121525515335155826),(1563,13355929156954645700650),(1564,202317723312173),(1565,120410617741466),(1566,127008761233447),(1569,990912327095312498),(1571,1058472919582482546),(1572,38219138714800128892264596842663231622),(1573,8338896710697806643314),(1576,98416425255046),(1577,990912328974811250),(1578,8855085730906832756774),(1579,1121525511442636914),(1580,9187537010630480781426),(1581,1585320401255899168),(1582,9187496482084272898162),(1583,8523413684433464967302),(1584,6789122481387425939603),(1586,1085490669390921744),(1587,1058473471284396146),(1588,1040455773166624934),(1589,120410080862362),(1590,986402131404865678),(1591,1040449725651321031),(1592,481917599077490714),(1593,69823804979453883109982342),(1594,12987016787981636984849),(1595,4243233067197262110767),(1596,12765628834200420605963),(1597,111829918476942290041921591),(1598,72543814313632103021019278),(1599,121502545149984),(1600,8634112154473709068347),(1601,11437499272096421175334),(1603,127008023109782),(1604,128107534688406),(1605,108207494967663784778072111),(1606,127008760782983),(1607,120410080518298),(1608,120410080534685),(1609,963870386017198219),(1610,4243233054552609906714),(1611,7748434218219788238904),(1612,10551893411576601034759),(1613,123708950970525),(1614,7637672709877644050571),(1615,30829600828698431366184966),(1616,4243165518152532975645),(1617,1058466323318284403),(1618,129207784546474),(1619,1504258906229694478),(1620,104576326557677773400432651),(1621,569517103203079232084247175242),(1622,123155906691105),(1623,1657386792527921249),(1624,113260301246479),(1625,164378196393990),(1626,226505905602592),(1627,119853948723275),(1628,8523413693231168536710),(1629,990912328974844018),(1632,995415378779332754),(1633,129207784399021),(1634,129207784300717),(1635,14905478146905801613352),(1636,132506923630768),(1637,1013430323218956363),(1638,123708950945945),(1641,15101231249),(1645,1058466322848104590),(1646,1058466873409249419),(1650,119860593516682),(1651,16175079625),(1652,1121528814205984944),(1653,113813212053594),(1654,1896078671618916402),(1655,16711852201),(1657,134156593750204),(1658,1414190210337841178),(1659,132506923376816),(1660,16174973073),(1661,990912328639144093),(1663,134155184021661),(1664,13355929156955920621615),(1665,1121523315976298665),(1668,15839232093),(1669,968389382095683719),(1670,118210789040295),(1671,136355549880488),(1673,131955691208848),(1674,92368641532038),(1675,123709823377561),(1676,1085491215857999887),(1677,8634058125027780444298),(1679,129207381893308),(1680,123709756276893),(1681,15772262570),(1682,6789217058629136621704),(1683,7600878300365559554063),(1685,1067474071389175989),(1686,16174931984),(1688,9150670557278186627245),(1690,8671005660219421343883),(1691,8892389113697934983342),(1692,13355924648408021327914),(1694,128103306305670),(1703,16711753912),(1705,69823804974949733793865862),(1706,11437499272096421175318),(1709,277331515976455218006417620998),(1710,75264524642109965081100456),(1717,11437373169657520111647),(1720,1819518574713471015),(1721,9187311814154826997899),(1724,131951059410991),(1725,1080965627274182828),(1726,123708481208477),(1727,10551947463568558104593),(1729,833266548458487961),(1732,1058466873409659027),(1733,8523413693231168536719),(1734,299610809242095478857383075846),(1735,1121530463808970936),(1736,127008760971369),(1737,123705796829329),(1739,1751930493697449994),(1740,792729752825872427),(1743,12765583798204147130397),(1744,112443752355270242096021554),(1745,16175079645),(1746,132506923532405),(1749,14314948153214964662301),(1750,13872496542763753201720),(1751,1121523314298642585),(1752,11437526291494759424041),(1753,117581244339748101895807014),(1754,136905641304271),(1756,109411956121223638827786285),(1757,8195009592078595304595239553302568),(1758,1823983689688825871),(1759,950361788171845811),(1763,15101288608),(1766,11585037196439035723823),(1768,118208171548743),(1772,86441553765684210439553055),(1773,123709823328401),(1774,6752323570481717518472),(1779,69823804979453883109859462),(1782,136901345615989),(1783,16711590041),(1785,1062978719373934731),(1786,113259361722383),(1788,14428987415),(1792,136905372786872),(1794,1121498023584923801),(1796,8117346603139205382289),(1803,126458200178759),(1805,7859141725703172726934),(1806,111829881506892948957519927),(1807,1824007880823758854),(1809,8671010166567827783815),(1810,109411771653780155100643355),(1811,98967926169768),(1812,108203104088588605979025455),(1814,64078972100324597892792456),(1815,91277847339953085911261201),(1817,118211393020039),(1818,1504245710949048351),(1819,16711606453),(1821,465519862336850895076083253388),(1823,8892389113697733558444),(1825,8117553796213210931354),(1831,11142761248908380553254),(1832,136351656902713),(1833,8671005660219421368459),(1834,14429577351),(1836,12765561280206010277919),(1837,10551803340134145040398),(1839,86871888822305),(1840,716152614832693382),(1843,11142887295272188502030),(1846,28110587807869520008265734),(1847,11142090152090762821673),(1848,118210990121095),(1850,8523382168583599734931),(1858,66526963794007),(1871,284752505349182113926925770781),(1873,12765664862997775466522),(1874,16711909557),(1875,132503030800430),(1886,15100780689),(1888,15100747921),(1890,136901614207129),(1892,15100747792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x118c2f8865114a5 0x31a4006882f12ea 0x104c21083bf182e 0x126c2d082590a4a) (w 0x6c05a8483094e 0x75c0308aca801b 0x309c1ff875f00ef 0x30140fd83b682df)) (q (w 0x146028845883c7 0x303a12cc1af00c2 0x159c0e4851f0556 0x75c41f82591022) (w 0x1644c841e383c6 0x169435e876303c6 0x14097816f1072 0x37c412848301ee))) (q (q (w 0x13a455184c70996 0x5be09880b5001a 0x5bc2168a650015 0x13a455183bd01be) (w 0x5be00d80b5001a 0xef4216834b1049 0x3405a84e91546 0x2d406f82d90036)) (q (w 0x1ec6968a5283c7 0xea441c896901c6 0x132c263816f03c6 0x3dc5518885077a) (w 0x2d400684e901be 0xbca0b7c8250036 0x20dc03d8087151e 0xdc402083a91072)))) (q (q (q (w 0x15c1cf81b483c7 0x1c5403c81e313ce 0x5ec3b386d501c6 0x209407b817b03f6) (w 0x4c4002812f016a 0x78a02bc16f01be 0x1d9c36a80e30e2a 0x91c1d4822c836b)) (q (w 0x1e6445c83fb02a6 0x1e42b541e3800a 0x23840da820503c6 0x209400680f700ae) (w 0x4bc05a816f093a 0x15e06f8131000a 0x21c41168d0f0b75 0x238410581b50752))) (q (q (w 0x12744cf800501ea 0x1c421e805081eb 0x23840bd839f0366 0x3dc02b814301ea) (w 0x5bc24e882509d2 0x4c4002812f016a 0x19141c6405181be 0x6d44f384cf00c6)) (q (w 0x127421f839f0752 0x1274470828102f6 0x3407b80510ad2 0x2d40b7849d104a) (w 0x255c61340518262 0x169435e8c051072 0x14424e88e10906 0x5bc412800d01ee))))) (q (q (q (q (w 0x32b2028c0b509d2 0x1274028805791c2 0x1f7a028c0b502de 0x2602038c00b0242) (w 0x3dc03880e300f2 0x6c00684e901be 0x238405a8051104a 0x3605a816f093a)) (q (w 0x18ac00dc8eb1301 0x14600680b509d2 0x6c0108469015d 0x3405a84e900a2) (w 0xea43ce8a6c8037 0x12bc4374021934a 0x16fc23381d100a3 0x284444040718b76))) (q (q (w 0x484010883900e2 0x1b0423384c9182a 0x305c00d80a308c2 0x3405a84e901ee) (w 0x168463988808037 0x25f422c40219072 0x163c0eb80210846 0x14360849d098e)) (q (w 0x4c400d84e901ee 0x163a010c0b5001a 0x12742638967028e 0x2d401086c10936) (w 0x6c002812f001a 0x1162010c0df0262 0x1c645981db121a 0x1c441283a90ebd)))) (q (q (q (w 0x11a43608a030996 0x309c47583ff08c2 0x6c002812f0042 0x4c405a84e9001a) (w 0x3606f848301ee 0x1b0200dc3c10b6d 0x32d2010c00d142a 0x253c27040718ea6)) (q (w 0xebc00640a3972a 0x3d62928cc0816b 0x138a097c02110d1 0x3dc432887900e2) (w 0x22c2098c0210906 0x34223812f08fa 0x140403881368287 0x200441f814310ca))) (q (q (w 0x1c609780b50906 0x50e00681291829 0x394406f896712a1 0xdac07b8337069e) (w 0x28643d6870f107e 0x22c20a3c00d016a 0xec411682470d06 0x379c2d086410f32)) (q (w 0x4a405a81471172 0x108c0068143014a 0x50e09781430842 0x9c4e587e70859) (w 0x324c014800d0156 0x50c06f80b5026a 0x25741dd8a108157 0x4bc09880a90966)))))) (q (q (q (q (q (w 0x1c405580df01ea 0x104c25840ab8286 0x28440984147877a 0x12c43ea83bb0992) (w 0xa4055841f096e 0x1c40a18135004e 0xa605a80df025e 0x148a038c28510c1)) (q (w 0x21f440d885902be 0x46406f8a5a8157 0x1c2097c00d0052 0x1d8c27180ab09fe) (w 0x18405485a50eb6 0x10b426583ab039a 0x120c07b84b70962 0x3d443283ff0042))) (q (q (w 0x34014811d028e 0x4645fe812f01be 0xa600680df0052 0x340e781d318d9) (w 0xc045ec8d2a80e3 0x2c6c00587cd04f6 0x1162055c3bb0b36 0x34014868d03a6)) (q (w 0x1d6c09b88688053 0x46443288010b4a 0x342418c150252 0x3d605a883f0042) (w 0x238450184cb00c1 0x11640f581e708ca 0x2d40108c9309d2 0x3d4052802903ae)))) (q (q (q (w 0x11ac52940b5801a 0x116421180610302 0x132400d80a503ae 0x12c466083bd0996) (w 0x8406f848301ee 0x2d408e886501ea 0x1c2006c029001a 0x3607a800d0842)) (q (w 0x1a1200dc4b50309 0x155c00d40218bba 0xe446d54029877a 0x5740ad87b90d4a) (w 0x84c10c8c9505d6 0x2d6080849280e3 0x12ec0698ac30931 0x2241e489190b6e))) (q (q (w 0x37e07186d5008a 0x113a07ac4a710c9 0x14e4054410195ba 0x7140cf806a825f) (w 0x169436586bd0176 0x181c30287350d8a 0xb0c1f984c10c52 0x32c361800e80d7)) (q (w 0x71c0e280bd002e 0x1b74366813f0562 0x162403587af128a 0x3e54382c3118e) (w 0x10c37f86cb0175 0xb0c13388fd1156 0x321a021c079001e 0x2682035caad001a))))) (q (q (q (q (w 0x2cc45f283bf099a 0x114205dc59b162a 0x89c3ea40bd8cda 0x4c62cd89328197) (w 0x343a09ac55115d9 0x184421486c10cb6 0x83c55887b5194a 0x193c5f8831b070e)) (q (w 0x1445b824b0406 0x1f54115859b000e 0x316451b8bb4827f 0x22dc2cd83bb0f9a) (w 0xefc2368bb48287 0x4fc0a184b111ce 0x1f541158005000e 0x51e21b83be827f))) (q (q (w 0x8ac2cd88d1027d 0xfe41df413f8faa 0xea415b8be9194a 0x166c62f88b70faa) (w 0x12945e8415d827e 0x1b0451b8d0f02bf 0x5be125800b0852 0x245f881430961)) (q (w 0xadc60d8ca502de 0x317c45b87d50752 0x50e0ae813f0b36 0x1f542cd83450c9d) (w 0x166c1a287cc82bb 0x12c20cfc1430faa 0x1f540ae819f1a1a 0x2eda0aec0090286)))) (q (q (q (w 0x179c1dc83a702de 0x4fc45b824b0b36 0x5743ea81430452 0x17540a38ad682df) (w 0x5ba0a3c24b0b36 0x1f542cd8147146e 0xbf40054147916e 0x5740a3816f8f9a)) (q (w 0x4fe2cd813f0286 0x4fc2cd8ca513f1 0x114c51d83a48287 0x197c3498c290702) (w 0x1f343e589ab0c2a 0x166c3da8c1b0286 0x197c2e34143827e 0xfd423f83bf1d7a))) (q (q (w 0x6143bd41479852 0x51e0a387cb0d12 0x16e40e885bf00a1 0x2ac13c83451072) (w 0x197c51984a50016 0xf841eb83bf124a 0x17e42cd8387028e 0x4fc309860d0286)) (q (w 0x1443e689f880a3 0x14609f859b0c26 0x14452086c107ed 0x175428740518b36) (w 0x20c0b381c48157 0x16b43288b68827f 0xbec32741438c4e 0x17a449387b6828f))))))) (q (q (q (q (q (q (w 0x2034241814682bb 0x209451f81690b0a 0x17a42ce8513088e 0x51e202826502ba) (w 0xb4459f89410ff9 0x51a0cfc513102a 0x6140544147875e 0x7365f48cf8836b)) (q (w 0x7360e6876b10c9 0x21941c781850d29 0x21bc160876b16b2 0x16742898371039a) (w 0x111c6fa8b850bd2 0x1d9c35f86fd0116 0x21d4338828f0c06 0x21ac0a3883f0436))) (q (q (w 0x51e202826502ba 0x19c20cfc405033d 0x67e132819f0c06 0x18fa0e6c77910c9) (w 0x16ea0e7c5a909e2 0x2d2460b8a450ba2 0x63a0e8ca5f07c6 0x2a0c7c5331856)) (q (w 0x127c07541d38956 0x78e28886f881d7 0x20043f481df1049 0xf7439b886483bf) (w 0x49c73a41fb8782 0x80e5b383be824f 0x10742778b4903a5 0x2c2410186131636)))) (q (q (q (w 0x21435241d38b36 0x7c45fb408b8116 0xc2c18981948407 0x58c00a8aea8453) (w 0x1b542db84fd008a 0x8b6246890701c6 0x96616f86510c91 0x148c0228a430e59)) (q (w 0x13e451787470a3a 0x137a135c48d0a06 0xfb4552428189fe 0x24fc0e142859532) (w 0x322459042b7866a 0x9c1f187d485b3 0x19b471a42fb9692 0x230c129814c85fb))) (q (q (w 0x16b218dc0e903fa 0x4340714335821a 0xd2e28a824e868b 0xdae2d287490201) (w 0x2c121b6c12503a5 0xede63983878906 0xefa05ac21b0169 0xc6c68a43cd91ea)) (q (w 0x12ac073431b9186 0x224c604876681cf 0x16b21eec84d1072 0x17921f9c8d50f0e) (w 0x6c66043f78372 0x10761068bae8037 0x2b2a21ec1dd1705 0x6e42a4445196e6))))) (q (q (q (q (w 0x11860dc881688a7 0x2094434807b001d 0x1b04007c7e910da 0x10840208c1b11c2) (w 0x5f45d2886f00be 0xeb441c83af0942 0x12844cf84a71372 0x2144058881488db)) (q (w 0x108415185328163 0x153429942a390d2 0x15c151447d8842 0x14dc25083af08fa) (w 0x108463640578842 0x16421088a48547 0x10844da448180ae 0x15e02b846d0902))) (q (q (w 0x11b665684f503b5 0x14cc00688fb1295 0x10840048aa70a6e 0x2ffc4a5448180ae) (w 0x3c437449397c2 0x162c4cf88e10d82 0x124c296800d0936 0x1044f3859f1266)) (q (w 0xe9c1d780570842 0x120402c817d1072 0x5444078796801f 0x114468a820510d2) (w 0x24cc529846b08ce 0x38dc18e834d0b6a 0x1a4c2e3820b062e 0x277c0be83af000a)))) (q (q (q (w 0x116458e84c910ca 0x3c296800d1372 0x1642108057074e 0x22944a5400f8902) (w 0x10842408059001e 0x312434a400f875a 0x252c24d8a491376 0x5f41d488a5136a)) (q (w 0x10844f3800f00be 0x20fa02bc0a7000a 0x31b2228c8511752 0x15e053842100ae) (w 0x2a0c388880f1279 0x12844ae8a528903 0x27bc360845b0a5a 0x15c452800908ce))) (q (q (w 0x1ca222dc421014e 0x20fc249c10d1276 0x11044ef8b968933 0x22944a5835d15da) (w 0x61c02b8421014e 0x261401d8480893f 0x1a5441283a50412 0x229452488e11376)) (q (w 0xcea01dc8650272 0x20b201dc03b077a 0x203c051833b927a 0x171c18e814d1236) (w 0x81426484cb0d26 0x120c01d846b133e 0xf0445289b51296 0x55421080a7184e)))))) (q (q (q (q (q (w 0x140048139031a 0x116c0be81870bca 0x3c02b8865093e 0x203c4e3833a8077) (w 0x11a4062814d1236 0x171c265831d05ba 0x19f44da894b0d26 0x292415d8bc30c5e)) (q (w 0x17fc60d85b1144a 0x22942f2803b119e 0x1a9c4328c270782 0x17c0aa8421014e) (w 0x61c09c818d02fa 0x15c00780050012 0xee21080a718da 0x15e4268a0f108d))) (q (q (w 0x28e41c86a11059 0x294004800510a9 0x75c69040a78546 0x25c0ed80a7018b) (w 0x2962053c2a3014a 0x14dc151800d11f6 0x10c42541398842 0xd12021c7e5109a)) (q (w 0x25c4cf804300f2 0x4e443280a70546 0x108429b8533098e 0x10e01d8839001e) (w 0x1e40218345108d 0x219423e80a70546 0x20b2021c00f0272 0xa8c05280430856)))) (q (q (q (w 0x14cc29c847d014e 0x131c4cf40438842 0x53621085370a66 0x8162bd86d30505) (w 0x15c16187730c51 0x53410287e5109a 0x209430188651072 0x14e4021805b0bfe)) (q (w 0x29c23e81390a66 0xa8c03c8097014a 0x15e210800f0076 0x306c02b899f0145) (w 0x14cc55384c70086 0x11f409c88650a6e 0x25c02d80a5014e 0x3c21080090546))) (q (q (w 0x154462940438076 0x17fc69a859f1492 0x16402f8421119e 0x126c4da40578086) (w 0x1445286a7133e 0x16e02180590842 0x1af408688370389 0x167406e89b8812f)) (q (w 0x3c021818d00ae 0x1cfc302840c814f 0x20f43598d010f6e 0x2124425884d0f22) (w 0x151c4e0810d020a 0x536007883e8273 0x1acc2e1873b0d35 0x217c42d8bf90436))))) (q (q (q (q (w 0x40c4368283992a 0x7140088139029a 0x1eb436a86bd0f92 0x144c22380a70b4a) (w 0xec41c81550082 0x10c0c6805700b6 0x444484139801e 0x1ab4170874d079e)) (q (w 0xa343ad82c110ca 0x21d406e830b05d2 0x14ac3fe85a50dfa 0x20cc132821b192a) (w 0x2084418882f1046 0x2e920a6c59d0a26 0x26e402142a382fa 0xc76176833885bb))) (q (q (w 0x2174043821b0506 0x1c5426c80ad10b6 0xcee3d687c90ece 0x207415f8b910aed) (w 0x6fc14180c910ba 0x135419d81030212 0x251435f87c905ba 0x21bc05387670f5a)) (q (w 0x16c0a68139107e 0x3c020844700ae 0x5f40aa803b1072 0x15e0218187031a) (w 0x16e02181870545 0x29e02181871049 0x23842d280970da9 0x279c43281550076)))) (q (q (q (w 0x10c02c842100ae 0x25e053805b001e 0x229404b84a11369 0x25e021842100b2) (w 0x1e4441e89af0f9d 0x252c241895d0926 0xec41c8009136a 0x11641e088a502aa)) (q (w 0x279c43280a700b6 0x3c02c842100ae 0x25e021818d012e 0x55424984831369) (w 0x16c22c83c1114a 0x10844f38865014e 0x32602b804300b2 0x4e623488370e05))) (q (q (w 0x211c3eb867d109d 0x29245e180c90272 0x25c46785ff0b62 0x1164432805b014e) (w 0x17c02c805713ce 0x3c01d804302aa 0x3624005400f8842 0x180c314403b801e)) (q (w 0x15e25385308087 0x1e3a02cc9a303a9 0x41c26d8a2d1486 0x25e316883880b7) (w 0x2f8a053c54d15ed 0x12c1bd40c98812 0x2d6c2f1413986f2 0x27f4436414d92ca)))))))) (q (q (q (q (q (q (q (w 0xa0e2cd8bf0831b 0x159403983a3036d 0x1fe2bf807e8547 0x2bea16ec2e71541) (w 0x6fc0de8bf50b02 0x2f61e480bc837b 0x255219dc2791be5 0x3f415b43a3824a)) (q (w 0x72a206c2eb06aa 0x2c0430b41cb8a7e 0x10c421544218742 0x116e2d28749089a) (w 0x214207cc0f90d61 0x1f6223ec86702d2 0x112c226801507da 0x112e09f81630a32))) (q (q (w 0x365c3cb85090e0d 0x12062d286bd027e 0xc7a249c7651071 0xefa18fc1210066) (w 0x4f419c449f81de 0x192a09ec2eb1906 0x2d8a190c321062a 0x214c05644a58b36)) (q (w 0x1ffc27744b189b2 0x12ac07044b79c5a 0xf046fa844e81c3 0x12ee2d2874909e6) (w 0xec441c8c1910c6 0x1d8c40644cf8252 0x31c21b829d0b4a 0x69c0ba83bf121e)))) (q (q (q (w 0x54425b84830ffe 0x5540038aff03ea 0x133c0198e7103aa 0x4a472a8c190762) (w 0x110c06341a783ae 0x214464a886c83eb 0x5541d583af107e 0x39541d8883903aa)) (q (w 0x339214ec1d70252 0x133e002844382ea 0x13563f481e51029 0x7540d38801099e) (w 0x1414e8bb71832 0xeac1d88b5f0b3e 0x13660eb81291caa 0x13643c0844303cd))) (q (q (w 0xeac60c829d176e 0x167c72a81d50762 0x69c094800503ae 0x133c0f3429d96be) (w 0x30640ea8781034e 0x110e0eb81290132 0x17fc1c787fd10d9 0x107416b827d15f2)) (q (w 0xef403a844103ea 0x79c41c81d708f6 0x127452f427d90a2 0x107467c827c883b) (w 0x110c5b0801f07b6 0x5540f38175030a 0xeac0ea8c190f02 0x140eb80990762))))) (q (q (q (q (w 0x9f614e81a70252 0x4a43fc871d0b1d 0x75c0d381eb053a 0xd6c10741a784fa) (w 0xa763ce81a484fb 0x75c6568d7d03b5 0x2721edc3fb034e 0x2760d383db0066)) (q (w 0x342a1edc1a70f39 0x163c2a785610036 0x52c00380ef0d82 0x2740eb83db0242) (w 0x75c1ed8121096e 0x1a521edc09d000e 0x93410782990882 0xefc0fa831f02a2))) (q (q (w 0x52c0778e551ce2 0x2b2c0d2809d0242 0x69c1ed81d7195a 0x39c452f83bf0052) (w 0x52c07788e1000e 0x69404e81d70242 0x69c1ed8cad1596 0x12a40bc852e8053)) (q (w 0x12a40bc8632813b 0x5f464741219596 0x2b2c01481210016 0xbac22a8ba2834f) (w 0x48c52e883f011a 0x20e40a8826501ee 0x31c15e82c7049a 0x16841df820f006e)))) (q (q (q (w 0x3bc4318e0910da 0x17420d805701da 0x1dc007817d084a 0x484005855900da) (w 0x2b2c0d2802903ae 0x69c1ff8851195a 0x1dc3a180c500ef 0xa449a8b2c80ef)) (q (w 0x69e01489348243 0x75402e8c6b09e5 0x334c3f4405d823a 0x17440081e503eb) (w 0xe8c01488150016 0x126c0d38d2103ae 0x2a090c1d70242 0x1dc1d181a78052))) (q (q (w 0x2c643a487ee83cb 0x17218fc8630b4a 0x2bd44ed405d83ae 0xbac2d98627069e) (w 0x17544f5847a87b7 0xf6c3428e010906 0x21ac2d989db069e 0x1d9c38a813d0436)) (q (w 0x20040f5869f01ee 0xf6e00783b11072 0x154c2ab889d0b39 0xf6c02b80dd15a2) (w 0x17442883af107e 0x17603b812103ca 0x60408e8e6103a9 0xe8c014805d03ce)))))) (q (q (q (q (q (w 0x24d403b812103ae 0x367a02ec02900ee 0x16943b1881515e6 0x214402e886910ce) (w 0x267203bc1e7023a 0x474032827f0526 0x5cc34f809300da 0x263c4bb800a80cb)) (q (w 0x380447f41218052 0x86c514834f10d6 0x20fc09e82eb1aaa 0xc64268864a83cb) (w 0x7940c2849d141a 0x200442887670e2a 0x1b441c80f7023a 0x241d881730d3e))) (q (q (w 0x1dc1d7805d0242 0x21cc28883f28243 0x21aa0f2c8951ca2 0x4f4108821b1336) (w 0x20e43b3871503ca 0x263c40088510762 0x20fc07b811d001a 0x48404f8869075e)) (q (w 0x1a7c101800a827b 0xa4090809f027a 0x5cc079412180ee 0x3cc0a0818481e7) (w 0x4f60eb811d131e 0xe3c2ae85db1071 0x2c0eb8c2f0762 0x1a7c1d7883f0052)))) (q (q (q (w 0x2f5434f81a683cb 0x10dc220885103ca 0x238409e8075087e 0x69e03b805d0242) (w 0x2edc3d6859119d9 0xbac0d8838f0bb6 0x20e424184ab01b2 0x75c0b883b109de)) (q (w 0x17421483af107e 0x12d427741e58d3e 0x794005427f80ba 0x214434f88e10052) (w 0x17409088e1027a 0x230a0d3c1a700ee 0x50413f81710dda 0x238409e81a7030a))) (q (q (w 0x48403b805d03ae 0x4f60b98c9c8243 0x20e43a0806b10d5 0x69c4cf8d78834f) (w 0x5c40ea8ab300f2 0x4f41d7883f0016 0xa40eb83b11072 0x20e209ec1eb023a)) (q (w 0x4f443183b10976 0x1dc09081eb023a 0x48659b844e80ef 0x4f603b81d71261) (w 0x163c0c28b4f0ac1 0x281457f41719936 0x135440041a7823a 0x75c2c78171034e))))) (q (q (q (q (w 0x1a403b805d027a 0x3af45d2407780ee 0x45c18d413d80ee 0x13b20d3c02903ae) (w 0x11fc00d83f50316 0x1f468989310b1e 0x75c412847d0fd2 0x76c0d3875900ba)) (q (w 0x1dc09e886303be 0x62e552886c827b 0x34920d3c49d09d5 0x30e16380c31ae6) (w 0x101411887b510d9 0x55402f85230576 0x51423d81af0882 0x30c0638035006e))) (q (q (w 0x218c0d281d7012a 0xde6568acb00da 0xefc21f8a09035d 0x75c46188f50182) (w 0x2b2c0d280e9022e 0x17e03b813d195a 0xce204acb1b0315 0xc3c38a86f50472)) (q (w 0x16cc1448767154a 0x114417584b11576 0x13bc07b8123107e 0x209402e847d096a) (w 0x10dc220809500ee 0xf041fa83e7077e 0x218c4338851034a 0x17c005804100ba)))) (q (q (q (w 0x1060148077027a 0x20e42cd827914f1 0x1d8c658880d0a46 0x11f443385a5015a) (w 0x17c005882500ba 0x13cc07b80770052 0x25602084eb0906 0x180443985910f11)) (q (w 0x9e41ff8449006e 0x32c440685231072 0x1eb405687630f92 0x3dc24180950b4a) (w 0x219c0c284f309d6 0x33e4412805d08fa 0x17c0058863195a 0x6940208b1f0052))) (q (q (w 0x1045518077027a 0xb4c4b8403780ba 0x6bc0cb8b93006a 0x1740d281d700a6) (w 0x2b2c014800b00da 0x1dc1938077195a 0x2b2c0d280ef1566 0xeec1de847b00ee)) (q (w 0x2b2a01bc13d006e 0x32b40d288e10266 0x230a020c03700ee 0x2c0402981b70182) (w 0x2ee40888451071e 0x2094434847d0082 0x11ac02e802903ae 0x2b2c47080ef08ca))))))) (q (q (q (q (q (q (w 0xdc0d28cad00d6 0x33340ed404180ee 0x176234805383be 0xde03b80370082) (w 0x2aea020c00d09d5 0xeb441f405f82aa 0x2562d9883e80ef 0x5fc02b8c0d16b9)) (q (w 0x6ca060c0371596 0x5ec470806d030a 0x39a061c03703ae 0x2c47c817701d2) (w 0x2b2c0d280370052 0x3041cf80c281cf 0xdc0738acb195a 0x30656581a50266))) (q (q (w 0x6b2061c39f14e5 0xe32073c0ed072e 0x9cc076c3a70606 0xe6c165800b02f6) (w 0xa40eb820d00e6 0x32b456581a5006e 0x39c07640738182 0x2e3a076c1d7006e)) (q (w 0xe7c07641118246 0x2b2c0bd80090182 0x2c2a076c037034a 0x21d410d886b12f2) (w 0xdc0eb8111107e 0x3046568acb034a 0xefc21f80c28183 0x9340a980ef0182)))) (q (q (q (w 0x18c02a8839057a 0xd4076825b04ee 0x75c0bd80e7041e 0x32b456581a5006e) (w 0xd40a5405580e6 0x45c07480e7041e 0x75c02a800b02ee 0x2b2c0d280370052)) (q (w 0x3aa02ac073195a 0xd41df820f05ee 0x5dc08b80e911ea 0x1b403a800b1186) (w 0x2b2c656807300aa 0xdc01481d7034a 0xa409d879c8053 0x15675e8028806b))) (q (q (w 0x162c07b83a9012d 0x219c2d281590d7a 0x11a423a886313de 0x1544128815006e) (w 0xd44008ddb0052 0x34840b840358052 0x75c014803503b6 0x1ab2014c0370756)) (q (w 0xffc5fd40358116 0x120c1e085230b5e 0x1d8c0948a5f09e6 0x21b43d687c90b4a) (w 0x218c433821b028e 0xeac1d785a3107e 0x55460c83b11072 0x7c409481d502ea))))) (q (q (q (q (w 0x21aa01bc00b0132 0x2c01b81291692 0x218a01bc3ab10a2 0x1562d287490242) (w 0x494101809f00f2 0x94c2874037806e 0x143a031cd3d0d0a 0x18c06382d30c62)) (q (w 0x14e42d98c1e80e7 0x47472880f70052 0x282c01b869f075e 0x132c07940758756) (w 0x6a04bc1f1141a 0x25c2638075094e 0x1a7c08e8009001a 0x2d7402b4099806e))) (q (q (w 0xebc1418065084e 0x3060f881730012 0x13444d9842700c9 0x30403a8a0d0a62) (w 0x11dc67c846b14d6 0xec41d581f10132 0x7c4039803702e6 0x1b40498005075e)) (q (w 0x19601b869f023a 0x25c47f85590035 0x6e34f8009001a 0x1ce1b387a70c51) (w 0x1a3c035860307ba 0x283407984d111fe 0x6c27583f51602 0x4741d780f7057a)))) (q (q (q (w 0x214200dc1f10d3e 0x2c0407986b7012a 0x6c01e80c70072 0x1b407b80050602) (w 0x39440f880090126 0x6e1d7869f023a 0xe610582d70079 0xa645c98d7b04a1)) (q (w 0x38ec00d8063018e 0x1b408e80650072 0x24049869f02e6 0xeac1d88037000a) (w 0x1eb200dc1f1075e 0x307201bc0db0d72 0x54a01cc00507c2 0x2d4c19f403d81d2))) (q (q (w 0x36c413640638daa 0x365c35886ad0dee 0x2ea45c880470726 0x55c08481031576) (w 0x19617585711cb6 0x1db452a8c5b0901 0x1bac1e9406d86ce 0xb7c19c40758e0e)) (q (w 0x2560448c208127 0x1efc32a830d0b59 0x5434d40978e66 0xbac19c40998026) (w 0x30e11f8e6e8183 0x2594063c5d51295 0x88c41c40db8152 0x11f457d886681cf)))))) (q (q (q (q (q (w 0xce416f863681d7 0x21a2076c21b11da 0x166c30740f386c2 0x45e2508bd08223) (w 0x215a090c6f3043d 0x18ec31c82eb091a 0x49645a887c8247 0x2dfc7518a4b0389)) (q (w 0x4a62d287630d7a 0x1aa404181650159 0xce41a9821f0de2 0x1d9c38a82eb1aaa) (w 0x4f63ab89628267 0x2cca060c10d0181 0x51654e83c91486 0x8b45bf8aa90f1d))) (q (q (w 0x1ccc6b8414b8f2e 0x21bc3f7861882a7 0xac410885a50e92 0x1d9c4a288391af2) (w 0x52c65488a882e3 0x1d8c423883d108a 0x8b409241738b4a 0x1af40b9810d0e52)) (q (w 0x33ca092c8650b4a 0x16620b9c6610742 0x376443141779582 0xb24434417b90ce) (w 0x124a0c5c1b91596 0x82c16a4197875a 0x27946798b03139e 0x27520d6c60d1756)))) (q (q (q (w 0x2c2c43241af8312 0x6bc29c8b0115f6 0x12020d7c60d16d6 0x218441e81b3918a) (w 0x6de2d2891118b6 0x226c3cb8d970509 0x169435e813f109e 0x2314240883e83b7)) (q (w 0x244462d842b03b6 0x6bc43486d50b4a 0x219c0c583ad08fa 0x1e0c0d7886c83cb) (w 0x219c428848d02d2 0x62c0f2802910ca 0x1d920d7c54712be 0x6bc0f2c83908fa))) (q (q (w 0x16546d285f083d7 0x14e443686b30efe 0x39643c184070216 0x2144246864d1572) (w 0x168c0f5802910ca 0x1d6c35e854712be 0x219c0d788390b4a 0x6de0db8858835f)) (q (w 0x212c38384051009 0x7ae2d286bd027e 0x76c29d88c500da 0x1b544888c5b0856) (w 0x169435e81c50112 0x11f436a81b710d2 0x111c0d78111075a 0x2af461641b783ca))))) (q (q (q (q (w 0x10142e982d31072 0x624436820f16fa 0x111c19381111526 0x2704236802910ca) (w 0x21440b481b90a8e 0x219c0d7818b036e 0x6e423c85748317 0x11b20d7c18b088e)) (q (w 0x6e40d781b788f2 0x1d6440a418b8316 0x74c43241af9002 0x218a0edc0f7021a) (w 0x52c63241e58316 0x20403d8c8710ca 0x168c52a88a901ee 0xeb441c818b10a2))) (q (q (w 0x7c60f2846703ca 0x218c03584670249 0x7c60f8818b0b46 0x4962d1806b0249) (w 0x19a2101c06b10c9 0x87e58086930842 0x88e1788dbd0e11 0x267a118cd370add)) (q (w 0x118c118424d8aca 0x88a118c3ad0b36 0x22a452a830b019a 0x8c44368c710ffa) (w 0x7c419483ad1072 0x7c6428816903ca 0x1db4233828110d1 0x20fc4398bd70da6)))) (q (q (q (w 0x21440f8806b10ca 0x311c10741e583ca 0x166c004842305ea 0x8c6234886883e3) (w 0x218a0f2c1e510cd 0x794236825188d6 0x1ab20c5c1b90316 0x14343cb41e59b2e)) (q (w 0x2192036c06d04a7 0x3dc0408c870296 0x22a452a83ad1072 0x80a0a5c4470b46) (w 0x13e403a427389fe 0x241c0e483ed002a 0x1d9c36e862d0b6e 0x16943b185230862))) (q (q (w 0x21a200acafb091a 0x23cc03688011d82 0x65c2ba86dd107e 0x219c0dc88630ece) (w 0x49203ac85108fa 0x219c434814b088e 0x229a092c07510a2 0x9e6454827780f6)) (q (w 0x80a13fc85117e6 0xa1641f8a55021a 0x219c03a812504fe 0x121c080407590a2) (w 0x42c358877d0b2a 0x1234203808d1572 0x1d8c3b386dd0c9a 0x1d243ad802910ca))))))))) (q (q (q (q (q (q (q (q (w 0x326409941018b4a 0x4045f9883f021a 0x1b743ad87630c9a 0x17a43b385a501d6) (w 0x11f42d18863039a 0x219c014886510a2 0x360c01e410180ea 0x2fc07482a306b6)) (q (w 0xf0422c885511c2 0x21a418384ff0ada 0x21940eb8873195a 0x20041ff858f0052) (w 0x3dc07f85391d46 0x54075875b0ec6 0x11f42d18bf30b4a 0x21940dc8ba503ae))) (q (q (w 0x40443380750052 0x13fc483401590e6 0x2484014886510d2 0x40400a883f021a) (w 0x1d40eb802910ca 0x65a00ac86710e6 0x1d4420a403d88fa 0x21b4359880d158e)) (q (w 0x20c0ed8103021a 0x22a452a87630112 0x218c01e883f0b4a 0x214423e8867002a) (w 0x200476089d0807b 0x295403d80ff0fd2 0x2fcc03588651152 0xa1401e885110ce)))) (q (q (q (w 0xf64338851007a 0x95203ac96f19a5 0x166c6338b45093e 0x20c55b84e4817f) (w 0x160c29d836b037e 0xd9c3b684ff1182 0x16943ad87630c9a 0xa443287670dba)) (q (w 0x1f403a87e88203 0x21b4406840509ba 0x1d8c080886900a2 0x219c00a88630b4a) (w 0x2194439818b08fa 0xf32080c03d0052 0x2c0b7811501d2 0x117c05f822503e2))) (q (q (w 0x2e9401481d7060e 0x14465681a50b36 0x7ec23288dc824b 0x13fc092883f02df) (w 0x1442cd8cad10d2 0x21cc0c580150372 0x40401e802910ca 0x138c2478222824b)) (q (w 0x31c43fe81bf0616 0x168c1948bf30dc6 0x1afc4a2802910ca 0x62e2d2875b0ece) (w 0x160c077853900c1 0x11644e588e1085a 0x43405681fb00f2 0x21a427f818b107e))))) (q (q (q (q (w 0x2e940eb81a5195a 0xd9c3b6886d10ce 0x250c01488650372 0x21444398101024a) (w 0x5600a803d08fa 0xefc4e984c91875 0xf647189e519ee 0x1e7a030ccb304d9)) (q (w 0x1d9c2d286dd0e92 0x319c4d18c0081df 0xbec4f9834918a2 0x270a080c59b03a6) (w 0x1d940aa85330a72 0x2c5a092c86310e6 0x18344a585ff056a 0x126c30683248317))) (q (q (w 0x62e00a818b0a5a 0x62c0e6c7d710c9 0x21cc00a81251072 0x74437d412590d2) (w 0x109407981cd169a 0x540dc81250832 0x732079c86910e6 0x21cc00a80f30176)) (q (w 0xf0417e40bb90d2 0x2cd2079cbf3163e 0x33745a684ef1692 0x3cc41f8065102a) (w 0x1c3c43286bf1002 0x1d9c28885390d7a 0x270c2d287ad13a2 0x21442f480151456)))) (q (q (q (w 0x2ec437886910e6 0x844727406590c6 0x540808a008177 0x37450040f380ca) (w 0x54032859b01e6 0x13fc63f8d8880cb 0x21cc03588650046 0x54032800f10d2)) (q (w 0x1dbc0aa8a3c81e7 0x1ac43284ff021a 0x21a443980f3107e 0x19600a8065083e) (w 0x2d442128c171461 0x2784299853113f6 0x354c75e86c881e7 0xfe46878bcd08fe))) (q (q (w 0x4042cd8a4d09f6 0x12842948282824b 0x13ea0c5c59b1436 0x166c52683bf07f2) (w 0x153c3a488ac83a3 0x1d9405885a502aa 0x19400a81b91962 0x3b2440040b190c6)) (q (w 0x3cc0aa840d0afa 0x54032854d10e6 0x4ca0edc851107e 0x1b5407181610112) (w 0x20fc0ed8865021a 0x21442d180b117e6 0x6ba058c86310e6 0x24e40cb80ff02ae)))))) (q (q (q (q (q (w 0x4044328bf310a2 0x6e400a8065024a 0x742080c0b110c6 0x40406e81258316) (w 0x2c600a80b10b36 0x8c41f810d0685 0x1ac4918c2b10ca 0x194058841f001e)) (q (w 0x5544564065802a 0x16943a486bd0c5a 0x40601987fe8163 0x233401d8b1d001a) (w 0x62e20f846516ba 0x166c1158a4d017d 0x6be0dc81b6817f 0x2d74530847710dd))) (q (q (w 0x13fc0dc8cad0a72 0x218c014886510d2 0x406080800a836f 0xffc58e8c2b0a5a) (w 0x32c4058844d01ee 0x6e465681a503ae 0xa443185a50e92 0xf2c24881328163)) (q (w 0x20fc0868737153e 0x16943ad80b117e6 0x168c43181b719ba 0x13fc5d28851002a) (w 0x21cc014886510d2 0x540c580650372 0x6945d2802903ae 0x2c60dc8065195a)))) (q (q (q (w 0x37745838ba7041d 0x1aac141418b86be 0x16943ad818b107e 0xa443284ff03ae) (w 0x2c019802510e6 0x21a42ac8b7919ba 0x32b400a80b1174a 0x62e0dc8065034a)) (q (w 0xa0c241861f153d 0x2c0c580bf107e 0x542ac8cdd16f2 0x6e40d28ba503ae) (w 0xa4432886909fe 0x2c6058887300ca 0x1940dc80c51749 0x83a032c0b1002a))) (q (q (w 0x5c64f40b18842 0x262451a4017846e 0x2fe2d08b0f11c6 0x31621a8b811485) (w 0x58447b80171331 0x65c658893902ca 0x168c0dc832917e6 0x5e3b3894510c6)) (q (w 0x161c4328b0f1295 0x13fc54f418b8a72 0x2fc51a88650906 0x168400a818b11c6) (w 0x5c41f85a50eb6 0x21cc43683670eda 0x365a0c5c06510a2 0x1c1c72d88c90106))))) (q (q (q (q (w 0x142406281b7965e 0x62c4378a2b153a 0x144c4628017107e 0x21cc42885a1002a) (w 0x1db4431886910da 0x1d2435e83670f4e 0x9f20c5c0650b4a 0x362c08f801f174e)) (q (w 0xaf410885bd1972 0x294465888f71332 0x21b442885a117e6 0x18ca00fc767128a) (w 0xf2c0998c9502aa 0x2a7c39b84830922 0x16943ad81b9021a 0x1bba099c02910ca))) (q (q (w 0xf2c0f4822118ee 0xafc20184090786 0x15cc4cc82fd0582 0x7c658886f11ee) (w 0x13fc099883f17e6 0x21940d28acb195a 0x25140c581d70052 0x218c2d287670e92)) (q (w 0x2144439886d10d2 0x19400a85a30372 0x3c093800a803f 0x1ac50041279512) (w 0x32b20c5c01f0267 0x7c0dc818b08d6 0x2d742518e428317 0x5e423288e111ba)))) (q (q (q (w 0x6e401189d11596 0x1fa42d08bb1001e 0x1db443984ff18ea 0x76e434886f06ce) (w 0x20fc0fd8c3d0181 0x1d9c27f871503b6 0x21a40c58bb110ca 0x168400f885110e6)) (q (w 0x291a00fc065002a 0x62e00784a71442 0x76e1d687fd1071 0x25220f8c94b1469) (w 0x13fc0fdc6d502aa 0x3c2112c10d0443 0x5400f89d101ea 0x6e4658886310d2))) (q (q (w 0xf2c64f40f197e6 0x18b4272816502c2 0xa34185800081eb 0x3d40dd87fd18e2) (w 0x251415782b3046e 0x16943b386bd0eb6 0x3c4014886509fe 0x168c0dc88631962)) (q (w 0xca44348873003e 0x21b44288bf304ca 0x2b2c2c3400180ca 0x30ac29b853902f2) (w 0x16943db891107fe 0x219425688f10b22 0x4007818b0046 0x5400f8bf304ca))))))) (q (q (q (q (q (q (w 0x21b443988510372 0x7c2000c86900ca 0x1b52078c47708e2 0x1aca04ac0e3012a) (w 0x25604a81090206 0x2a742848b39036d 0x1fa4078886f1456 0x37425380ef0b22)) (q (w 0x20fc43688510a26 0x151c4e085a50d7a 0xd9c3b68863118a 0x14e42c140f1839a) (w 0x1fa07ac3670eda 0x219427f80f517ba 0x6e400080f10052 0x21a400a8065003e))) (q (q (w 0x10bc597407f90e6 0x298429c84bd146a 0x120c1e1807f10de 0x77427f8a9f0e6e) (w 0x1d6c078802910ca 0x7c28988630b4a 0x21a40328873002a 0x219203fc001107e)) (q (w 0x21a4439806b044a 0x5403f8001107e 0x3d62c887b681e3 0x27c432f86030d31) (w 0xffc2c888e10bde 0x15640bc852d02de 0x270443680150c66 0x1d6c54f84830a8e)))) (q (q (q (w 0x219427f846b0b4a 0x20fc43988690052 0x1fc0788acb195a 0x6e4032801f0002) (w 0x118475e87ea8003 0x169435e81b9038e 0x214400b886c803f 0x34845d2401780ca)) (q (w 0x75c00080150372 0x200bc01700ff 0x229a078c01708ce 0x214443682651156) (w 0x21bc0b7c767128a 0x41d6883901e2 0x2a7a00bc01700ca 0x21942418a9b167a))) (q (q (w 0x2fe47180bf146a 0x2fa078cb291451 0x400a854d05d6 0x1d6c41f887310a2) (w 0x1eb44bf870f0b4a 0x1fa205fc01700ca 0x2ad455788010402 0x2d2c497417982ae)) (q (w 0x400a80bf19ce 0x3c441f40bf80ca 0x371c0bc823c81e3 0x400a82eb01e2) (w 0x1af441f886310a2 0x21920c5c0170b4a 0x15f42bd815500ae 0x153403a87e900fa))))) (q (q (q (q (w 0x275c4324075907e 0x1d203ec0f7021a 0x169435e80bf0316 0x4032801510c6) (w 0x42338015802e 0x3334464881480eb 0x1694078810d0d7a 0x403a8bb110ca)) (q (w 0xbac03285a1002a 0x29bc00b883f10a2 0x1fc0008065002a 0x333423481de8003) (w 0x5e328802e802b 0x1edc2f787ab1ab5 0x10d452a88a90022 0x20e2017c5ef152a))) (q (q (w 0x38cc06a40759b32 0x2fe241837680ff 0x2a5a06ac1050251 0x3c63d385090a1a) (w 0x2a744628509152d 0x11cc2b741059456 0x62e5948d548253 0xea0ddc6050c45)) (q (w 0xad44f241dd8a9e 0xb3459541df9356 0x11f40ab803d102a 0x77c1c787cf02aa) (w 0x27d44d58d3104b6 0x77e00088510b3e 0x1e8a0f8cd0117e5 0x78c59c81f10522)))) (q (q (q (w 0x21cc42888011ca2 0x1f2412185471382 0xc3c000886b0f5a 0x1b540f2835683c7) (w 0x2a8402783750512 0x1eb43e482430bde 0x10d44e141e5861e 0x4ec0f282910f46)) (q (w 0x21cc428830f03c6 0x1f2412185471382 0x78e000886b0f5a 0x5740aa8b5708f9) (w 0x19bc1d68c8083e3 0x11f2100c8510df2 0x1142112c1550a66 0x14e41128237875a))) (q (q (w 0x20e41ff8201047b 0x27044288d010bde 0x80643689270a8e 0x214414581f119e9) (w 0x194c172846e83e3 0x14e459c81f10f46 0x90c0f182010856 0x21440ef892710da)) (q (w 0x1f2430e886b10e6 0x27043b386bf0f5a 0x83a0f1c0010a8e 0x29c01e8201859a) (w 0xe3c3e7815508fa 0x26ac698825b0252 0x2144000859f13ea 0x81c07d80f8807b)))))) (q (q (q (q (q (w 0x13c1ba82890daa 0x90c2f78aa103ca 0x29e18787ad0f92 0x2a5407cc9050d29) (w 0xa443d184350866 0xe3c18780a70c06 0x151c4e085a50ec6 0x29e3d687c90486)) (q (w 0x4a623e854d0449 0x1c6c06682e506f9 0x2fc59641e58daa 0x4a60aa847d0252) (w 0x21b412180a703ca 0x78c434803d124e 0x1f2430e886b10a2 0x151c4e087ad12fe))) (q (q (w 0x1e9433c403d8002 0x33c35882070b92 0x3dc00886530906 0x1b540e2846f0c7e) (w 0x13c1ba828906e6 0x21ac42885ef1542 0x169435e83670f8a 0x151c4e087ad12fe)) (q (w 0x10aa027c86d124e 0xe3c02786031a12 0xffc11e842a809f 0x214468085ef1072) (w 0x21b449385471382 0x55c2ac8814814f 0x214467a81f108fa 0x151425c832483c7)))) (q (q (q (w 0x14e4428816902ae 0x441778d5a82d3 0x1b543e7871b038a 0x182c3d0873102d2) (w 0x180c0f1842b1672 0x21cc428804f014e 0x1afc2d286bd0c3a 0xf42a389c10ece)) (q (w 0x77c4368001124e 0x28745bd8862807b 0xdcc237865108ce 0x21b4493886b1542) (w 0x119c08d404f871e 0x3e4289802f0bda 0x21441c7804f0c06 0x27042d287630c3a))) (q (q (w 0x21b400089270a8e 0xbe01e886903be 0x1eb44bf812910a1 0x1142027c5471382) (w 0x21a4017804f03b6 0x77c493886d007a 0x3632017c00110a2 0x270c5938623086a)) (q (w 0x1e242d5801913a2 0x21ac439886f0b82 0x1eb43e483670f4e 0x284499403d90d2) (w 0x13e0aa847d19b6 0x219c23e87450a55 0x17f41ff841f04b6 0x16943b188510bf6))))) (q (q (q (q (w 0x46e3018622814f 0x414431803d014e 0x21bc2e0859f10d2 0x1e9c3b6886b10e6) (w 0x17a4000802f06ce 0xeb4594883e814f 0x21bc2e086228253 0xd9c3d3886b10e6)) (q (w 0x76e000802f02d3 0x153434784c90649 0x77e0aa847d165a 0x1242198ad5081d) (w 0xcfc54a83eb0912 0x3e434a8539124a 0x180c2bf85a50ec6 0xe3c47287ce83c7))) (q (q (w 0x1b540e2801103c6 0x29c0ed860303be 0x1af4428859f0bd2 0x892053c0010b4a) (w 0x20542ac880b017e 0x21440aa847d02ae 0x151c4e087ad12fe 0x23142408504817f)) (q (w 0x1db40dc88631962 0x143463a41db86ce 0x9a43528a990122 0x5743d58a9504ca) (w 0x16943b183670eda 0x21440ed844717b6 0xd9c3d3886d0376 0x249c2d580190782)))) (q (q (q (w 0x1eb43e4886b0b82 0x6dc41f409180f2 0x231441c83ad0a12 0x218c6588a2b153a) (w 0x186a0dbc8510372 0x20e423782bb0ca2 0x214412d826506e6 0x5720edc38f10da)) (q (w 0x20e20aec07917b6 0x57413281db046e 0x1db44288091036e 0xf041b387a70376) (w 0x17042d582110f12 0x1eb43e4886b10de 0x2fc0e280790daa 0x169435e892710da))) (q (q (w 0x2a8415e80748123 0x7aa03ac6251a02 0x3b0425e83ad1652 0x20341e28ac71072) (w 0x1d8c4318cb10aea 0xd9c3d381b90376 0x21ac2e085ab0032 0x1af40e287ad0f92)) (q (w 0x21b405f86d50b4a 0x116200cc867124e 0x5742f681d913ba 0xf043b188670032) (w 0x1e403a86d501ee 0x169435e80bf038a 0x1f242e085ab0422 0x151c4e089270f5a)))))))) (q (q (q (q (q (w 0x214443583670f4e 0x90c33a401990da 0x1a3c1c7865103ca 0x64289854d01f2) (w 0x24443480750c06 0x84405f81c500f2 0x249c43687890b56 0x1af43e489c1014e)) (q (w 0x151c2e087a70f8a 0x21bc1b385a50f5a 0x21ac4398851005e 0x2cc3f440198002) (w 0x112c54e402f955e 0x2f40e080de80eb 0x1f4c0e089c68123 0x33dc5e640a789fe))) (q (q (w 0x190469b40b393fe 0x3e630689b30d2a 0x5762ce8b09133d 0x11741ea86cf077d) (w 0xa0443241b789e6 0x7661b3876d00fe 0x3c253812d0015 0x15344d0412d91e2)) (q (w 0x77e3d8886483b7 0x26820f1c0f713ae 0x336a0f2ca9d0a72 0x5543b741eb80f2) (w 0x1b428241f18386 0x77a036c8630eca 0x295407b81d9036e 0x21cc433847d00da)))) (q (q (q (w 0x1b6000801910a2 0x1834036863d10d1 0x1ba454c406d8032 0x2194286859900c6) (w 0x4143eb8b27007a 0x219c43588730032 0x1db443785e908fa 0x403683670f4e)) (q (w 0x4a441c403d90d2 0x6e42ba8cb11d82 0x214443388a914aa 0xeb413b883880c7) (w 0x4343fc886480db 0x22a4031806d107e 0x21444338a5501ee 0x1f6201ec019007a))) (q (q (w 0x10ac04188c5019e 0x22a40088863101a 0xd9c3b6886714aa 0x365a031c5a50ec6) (w 0x1c1c41f848318f2 0x1434284807f1896 0x18c3eb8b2710ca 0x11f4439801916fe)) (q (w 0x219c52a886d0b3a 0xf42d2876310a2 0x376c40040638002 0x1acc3a8849701fe) (w 0x20c06784bd0a72 0x218c2ba880d158e 0x44436847d0372 0x21444338a551152))))) (q (w 0x1fa2036c5a50ec6 0x29bc036407f9d7a 0x6401e806310d2 0x3e40c48200807b) (w 0x5cc059880b0ab2 0x21440aa8157102a 0xc7 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136354945515551),(1,220453289410566),(6,14161666199),(7,14698537099),(10,1013423726216323105),(11,74054824005140013426073642),(12,1116994969887047711),(13,1008924524702572689),(15,68009678249576630774390806),(16,136905372401833),(17,963884131992879242),(18,129207314276466),(20,1761313),(21,8486470643495065673878),(22,59847953079089831810809991),(23,708169712628953838594004607002),(24,32342123337914710390685710),(26,23878203610465966420541455),(27,2454453844411180794473893188698150),(28,70730683825116388485349511),(29,1058466873409659014),(30,1117012566837821471),(31,1117019163707097185),(32,118211393142935),(33,202326045237296),(39,71032730763028167909433371),(40,1058472921126355058),(41,1013423726216216609),(42,118211325640718),(43,990912328974418034),(44,71032730551344142352498827),(45,826973266125254944300972040215),(46,123708950954017),(47,698121168120897578),(48,32038231518424478720802822),(49,72846451587886631891492891),(50,1117021915707818015),(51,10551749296938616569873),(52,15100797073),(53,15503909071),(55,16174653495),(56,34760565182894980355907613),(57,7584186416),(58,479173073694554327207190252339709734019099),(59,1433654),(62,986350994248163351),(63,15100780560),(69,1751943688910684175),(72,2312449737668424247289652399300635),(73,1396214294466838550),(74,123615579906902095955222538),(75,289712426678033318798936170518),(76,517972787932028935),(78,8117553798961654112403),(81,39881505382408466216133134021791768608),(83,2454451365810391832186183173267483),(84,16711909490),(85,9187518990734413070488),(86,17044175241230),(88,1085477472903168157),(90,93696215596118192817561625),(93,11142761253863632003114),(94,463918595677175822),(95,6862706768207549816859),(96,93695994163116321102151711),(97,1360118426701742121),(98,7464753747913861870062463093432397),(99,1121524415823847643),(100,13355924648407215857675),(101,8671010155020405497970),(106,156547503022194906266844678020992598204422),(107,136903896244412),(109,136904701599858),(110,8338914727845095194738),(111,282281462117727569246406565910),(112,1098996516981465202),(113,17594266599438),(114,950359589014364275),(115,1121523314097201198),(117,8043618148896148742175),(118,7261870192064704909931283600498710),(119,968317352741691409),(120,1020099166546638287899632312409),(121,5030619483347846502358454019244147),(122,124801751007274),(128,527426233476203905599208038538),(136,8892389116448660373618),(137,132506655146185),(139,1121520566727778418),(141,202326045237352),(144,30829305680793252013359110),(145,916141522391061676920597569591),(146,581901642010849261904649961586),(147,8523413695980551921847),(149,1504330933032574990),(150,8338914727846504489074),(151,16711041117),(152,71032915284523648158122098),(153,1117019716214972448),(154,75264487762128770334032072),(155,12618009843415447429145),(156,1414163272303001611),(158,15533140412437671641110),(159,10551947481160811274251),(160,121506236358689),(161,9186996507748172447766),(162,32156849903345165088026223914710504380701331423263),(163,8485984209099603533871),(164,8080597252170094690443),(165,4685749180932399450771056817864735),(166,9187559539076192452722),(167,71032730763038616022532234),(169,35364179619045444489150503),(174,8892384612299075870834),(175,1121520566324584562),(180,136355549855852),(183,70730462414636361049301023),(184,1080959577744859150),(187,4206335084793312657414),(188,5801326268324235253167705597141021),(189,86446239810636085341716511),(192,123155772473377),(193,14905446625006609326090),(194,995415378846400626),(197,93697359348278565242593311),(198,128655343083563),(199,66499000662538279307149450),(200,1085497268072366249),(201,15101231182),(202,522480784801194034),(203,824202164665835546),(207,5755866086190589894703),(210,123155906756641),(211,118211795796082),(213,4169428061659701960721),(214,74962293205199815038967923),(215,132506250911775),(217,58488486226286213858576681870402248727),(218,1121516168412774514),(221,1657386792460812365),(222,846785747067592254316488155151),(225,1288047087694594070),(226,1288047087694594062),(227,1288047087694561294),(228,1288046537603203086),(229,1932097572563058717),(230,117655865139232),(231,7505377983404543734616880419979314),(232,71032915284527498193911922),(233,1058472920454709362),(237,1058469622188793970),(238,8670983144970063683718),(240,4169401059855831392281),(241,986388381602930711),(242,7139990078500473355283763900833824),(243,123155772538913),(244,34759827421229969580310534),(245,1058466322848104463),(248,5801311425435917693062990772035606),(250,15101231120),(252,16712081615),(253,66192267688615845080326166),(255,15100797085),(257,15503843414),(258,29319845718407726342856718),(259,222104838832168),(267,13208413748962376736809),(270,31131758528153741401669642),(271,614091105199181172742953287795),(272,66193153172863779785138198),(273,282266651374322593258251894799),(276,517963990765641781),(278,2332729673507765141262236626706454),(279,136905372786913),(280,13892722784),(281,123709823377563),(285,1085496718316494962),(289,1612345298024603689),(290,13893034119),(294,132505983901853),(295,12618036865563303231567),(296,16174424142),(297,66526963638304),(299,136355549880457),(300,124252666609715),(309,471006293541859169428238257925715126272006),(311,10994750418568285085706),(312,103367400792108542871592982),(313,1040445321497026649),(315,1013423718766206991),(316,68009714715229411669704735),(317,1058470170803527819),(320,1585333595798167584),(330,129207784669357),(333,767579045237236939775961128998),(334,10604445729),(335,886401642377635721902182293551),(336,136903963025522),(341,34758794277445106273533967),(347,16926990841650492131721238),(354,4132304886632550826000),(356,119857237205024),(359,136905372786857),(360,119857236893723),(364,1040449724912812182),(365,1914056233065988110),(366,34760565381062160053256230),(368,17833685210871661313736710),(371,284759156212289103443089768486),(377,6287829244992428595538186706436102),(380,124257364779122),(381,1058472920454586482),(382,43435407302687),(383,102816350888050),(386,837768498751094899),(387,1008920128266493985),(398,11437499269896189689875),(399,968387180253880334),(400,115461137539186),(401,118211392774279),(403,1085490670330953761),(410,391843957598208031),(413,1062978719373975691),(414,4766908538978287230469930816168050),(415,50583642456090),(416,15033139232),(418,391843406298734606),(419,1085494518890553458),(421,846782120142559458392667709515),(429,55315034689386229911437448),(430,136905372590238),(434,1121530463204581529),(435,413),(436,9187577553474702426318),(437,3357699280767509741582),(438,8671010164365583343730),(439,120410080493651),(450,1017933926604693618),(451,1666456670857748530),(465,120410952949907),(475,61481480574048798025138995563043119154),(500,986399382491603098),(505,63473070155292609173970966),(507,113809922727967),(510,4464621029226963460152),(523,13288783958),(533,6510313504),(542,53332421107741),(552,837769593967050778),(553,121505698816031),(555,1585399025262854176),(557,436892599731879950),(566,1085454381278830623),(567,1053968764427460658),(574,119859249930267),(581,1085493969134739570),(588,55009334895268107410202650),(592,120410819158130),(594,71032952232041246404968562),(595,120410953375858),(598,120410684416114),(599,7584153648),(601,963886882650996851),(619,16175079584),(625,1540279456911474710),(626,1540279456911376406),(627,1540278906820018198),(637,1044962122311319758),(645,240187269024894923367306575878),(647,1121523862779265176),(654,1558296054712647754),(656,1558296054712582170),(657,1558295504352788506),(659,409845160357371918),(666,995381289220464673),(673,34155954825249060334985233),(675,416),(677,8670983144970533838963),(685,995382389537398817),(686,71335294236808805858263178),(695,132506923368636),(697,1504255607157899278),(698,8043708259925788590112),(700,86445796845599329597259807),(701,10551929453568162258958),(707,12987052816778924843040),(708,193520556802080),(710,371),(717,129208120270962),(719,15436898419),(720,15705333875),(722,428),(726,30790016974870),(731,47834259308566),(742,891425031574052344718489354278),(751,1085494518957547689),(752,9187559539075454533801),(753,8855486620552029077654),(772,12685107368),(775,1085496717980942542),(785,202317723697256),(786,13577348635934797389872),(787,63779392602162),(788,202317723697200),(790,10551893420373029634070),(794,986406529652744306),(798,132506990682226),(801,9187428909396083916950),(803,136904365981810),(805,134154512908402),(806,856757880895007686586643243027),(807,124258908258418),(812,16712114290),(813,136905641074802),(814,136905640812658),(815,16443416690),(825,1693419988130267224),(827,1693419988130136120),(828,1693419987324829752),(829,132506251952285),(831,1121530463137374361),(835,1504261105521385486),(837,121504155836503),(843,134155184078957),(845,517972787932479526),(846,136904701649010),(849,708172734500929640585205383199),(850,213856219643910),(851,8486466158039661658246),(852,216055242899462),(854,213308745809960),(855,34456525915544702910005266),(856,222652312666118),(857,224851335921670),(858,1842038771873669164),(859,118211795632242),(861,1400676665629884454),(862,3514655),(863,3547451),(864,15101231311),(871,118211795402866),(872,26296202859679909463449626),(874,17594266632214),(877,4427475311459307946008),(878,3547423),(882,218256548134952),(883,220455571390504),(884,3187043),(894,463901001343385614),(896,4169432561411038691342),(898,981871590654828571),(899,213310893555784),(901,1697887849535553558),(902,136903291977842),(903,3449143),(905,9187577554025263587538),(906,3547447),(907,8707921672960638042284),(909,32989308665882),(911,123708950962329),(912,13208332681418425950255),(916,10551929453568162258970),(917,15100805277),(919,3285347),(922,224306009833544),(923,396364600662482975),(924,25995004526041467670028294),(926,136905641001160),(928,463901001410535438),(929,1013430323286081569),(932,3514703),(933,1121528264315601077),(938,102262299353139),(939,3449175),(940,132506251927705),(941,3514711),(944,1085492317383893107),(945,3514715),(946,355810211233259546),(947,432),(948,1824024375511933004),(954,1058466323049701515),(962,38386042735230309766337391595998986354),(964,13208949747138566045766),(969,1010267275345448851108805279782),(970,12322906976431190171665),(971,6510280736),(973,13208990287238907355206),(974,123705662570529),(975,100955858443749050693181457),(980,3481969),(982,420),(985,123155503128607),(987,58830449360938),(988,481918149437308975),(993,86441553801710807428620317),(996,3449191),(997,124259646742642),(998,124259109585010),(1000,1121528814138777714),(1003,66526963752992),(1005,4243215057748501389391),(1013,927828394320977935),(1020,1013428127551111282),(1021,3579064684661128249358),(1022,481918149437284378),(1025,14430126103),(1029,120410617389210),(1033,1121524415823880413),(1036,4243160996958571937803),(1039,9187564043776405455000),(1060,8634112154473641828406),(1080,136901345615986),(1082,26391433527334),(1085,1049465171444646094),(1091,211686776753012753),(1097,8855473083357954695207),(1103,83571004678176),(1105,1504255607157899334),(1108,409860003831472142),(1109,11142342353119804121105),(1111,10551947470165694996502),(1115,1058473471284658290),(1117,113643491678320666228826199),(1118,2892063),(1119,103371717906723774963310614),(1123,1585329197751664672),(1125,66527433523256),(1126,1058466873409683663),(1128,1121525514999611506),(1129,3099395317540793450536),(1130,66528238829624),(1131,3481959),(1132,126458267320526),(1133,544999334170386520),(1134,9150666051479267770566),(1135,1017931725836279922),(1136,14228775057),(1137,1117025213437550707),(1140,91277847448039477437923375),(1142,108202661326189092844003375),(1143,544983387359035417),(1144,1017933924591100018),(1147,11142315338119512449038),(1148,842271545871089778),(1152,16375980203),(1153,1058466322848489614),(1155,517963990832963606),(1156,12322780866295170981919),(1157,103909955985435),(1160,3514721),(1161,3481935),(1162,14508844000472858901004305),(1164,463919145969901590),(1165,963870386419859479),(1166,132506252435616),(1167,123709286899916),(1169,123709890977999),(1170,15101305032),(1171,128658296430691),(1172,120410416455834),(1173,3481903),(1175,16175079636),(1177,8670987648569691291822),(1179,1292563332980850710),(1180,355810211233259542),(1185,15101190177),(1186,3547439),(1187,136900741759129),(1189,14832853192),(1190,9150593984536427307062),(1192,16711614578),(1193,14430126281),(1197,136904365719666),(1200,123708481183889),(1201,12618554848791562485782),(1202,16712007794),(1205,1080992018707628235),(1206,2941271),(1207,1080992568530608242),(1209,13208413754460270542886),(1210,8633787858466026315806),(1212,120410080764061),(1215,3449203),(1217,132502963200105),(1219,833263249520951440),(1221,616564261504849560192244039702),(1222,1053968764359983142),(1223,118208171532426),(1225,1918659564040838266886),(1226,32340684347767820887670790),(1227,3416435),(1228,11142315338119445266446),(1231,16174973135),(1232,1058466873409724530),(1233,129207784136843),(1234,1058466322848465038),(1236,13577348635934461386769),(1237,132506923581610),(1240,1032476752812825342963425402906),(1241,134156593750236),(1242,120410617757896),(1243,986406529451647123),(1245,15839494325),(1246,109411771653779054783848495),(1247,16376365165),(1248,3416427),(1249,66526963793952),(1250,103367622153040725921095702),(1252,66195662330929307807113371),(1253,113813212414094),(1254,111834272426527470155358258),(1259,120410952876146),(1260,968390482010407062),(1263,986405980031524979),(1264,120410953392282),(1265,123709756268697),(1266,132506923270320),(1268,1058469622188712090),(1270,968390482010407111),(1272,120410818887794),(1273,1017933926738837618),(1274,74962293205220706565341299),(1275,7933045821426375999626),(1279,129207314784410),(1280,136354475982880),(1283,123147517157401),(1285,1302582),(1287,1585329197751697440),(1288,1121530463741853896),(1289,13893181585),(1291,436899197472727065),(1292,1302574),(1294,134155519877308),(1295,16712106153),(1297,279803768576604364068803043350),(1299,27506272503542194532073478),(1300,1116992773346967574),(1301,62128917250080),(1304,15503794342),(1306,8634067138824709456076),(1308,927837191353401366),(1311,8486430115495793778730),(1313,1504253408134668358),(1315,1040449725517127830),(1316,1067469673812541582),(1318,129207784661197),(1319,129207784562893),(1321,1099010266179010764),(1323,183632065585222),(1325,1058459725509836934),(1328,508960090381549647),(1329,136905573720217),(1331,968389382498762887),(1332,2914833287466285522969),(1335,128657961640050),(1336,113652751966364216383438932),(1338,826978101976098343806891646990),(1339,13208413754460270772294),(1341,136904701657257),(1343,1121523315976364201),(1344,1121520564311597170),(1346,1040424433863508106),(1347,353),(1349,136905574195431),(1352,94909310897861870236352559),(1353,120958427046002),(1355,911160443089524823708240871496),(1357,11437373169657520209951),(1358,12987016787981905813536),(1359,12617969311018801094687),(1360,517973337956999210),(1362,58829979639878),(1363,8080637785666051260531),(1365,12322888965331752706122),(1368,1058470170803470504),(1371,26297235985448724523532298),(1372,86441553765684210439544854),(1373,517946396431958042),(1375,134156593750109),(1378,720663361888641039),(1379,12765628834750780792858),(1381,123155906789409),(1383,1540347076943732758),(1385,1121525513388925042),(1387,9187537018878160076914),(1388,1531950),(1389,111829881547431942942285874),(1391,299607785746815195682787483658),(1393,3911169165215450349574),(1396,117110606110834),(1398,9187559541275551695048),(1400,1121526064285843656),(1401,14429634643),(1402,16711614581),(1405,517964540790104090),(1406,179771359182854),(1408,14832697501),(1412,124259244089458),(1413,1040451375120064627),(1415,1085494518957662409),(1417,1121523315976626377),(1425,124256962101362),(1426,424),(1427,66526963761184),(1428,83566574952471),(1431,3431499767861029175324),(1432,1085496717980950733),(1434,986406530055225478),(1436,1630361895557636173),(1440,1058466873409265803),(1441,136905372786901),(1442,127008761258150),(1443,359),(1446,118207768879242),(1448,9150643530181656510579),(1450,1666466566462398514),(1451,120960977158219),(1453,16711491698),(1454,121510733349021),(1457,8560329705972183711912),(1458,136901278662770),(1459,127008023060630),(1460,16712106041),(1462,1058466323184050376),(1463,12618090908207934595091),(1464,1121523315976560841),(1466,129207381868717),(1467,1058470171474780360),(1469,1053962166820683855),(1474,3800385095994014294027),(1476,11437373171306787553299),(1477,9187564045424867795058),(1481,12684951709),(1484,16376365229),(1486,968391028141801606),(1487,130306826453197),(1488,311),(1490,10604478497),(1492,517946946456313882),(1494,100065759387671),(1496,9150666051479267893455),(1497,826971452515142071074364317714),(1499,8670987639222433071242),(1500,136905305669845),(1501,1121528264047296712),(1504,851282596570955932),(1505,1103511116020621519),(1506,981902930159935603),(1509,1121520564580032626),(1510,986400482003206258),(1511,9187559541275484586184),(1513,930967483754975380807849967688),(1515,86441553801713007995387935),(1519,1666430276136091730),(1523,136905036890226),(1525,1117022462577901683),(1526,74962256307208068395270259),(1527,136904701190297),(1529,1499182),(1537,16711614645),(1541,205060126621702),(1542,120410953293938),(1544,10551893420373096783894),(1545,136903963148402),(1548,118211392749703),(1553,1824007878944710662),(1554,113812741644303),(1556,14765433011),(1558,1044962122311000233),(1562,1121525515335155826),(1563,13355929156954645700650),(1564,202317723312173),(1569,990912327095312498),(1577,990912328974811250),(1578,8855085730906832756774),(1579,1121525511442636914),(1582,9187496482084272898162),(1583,8523413684433464967302),(1584,6789122481387425939603),(1587,1058473471284396146),(1591,1040449725651321031),(1592,481917599077490714),(1595,4243233067197262110767),(1597,111829918476942290041921591),(1598,72543814313632103021019278),(1600,8634112154473709068347),(1601,11437499272096421175334),(1603,127008023109782),(1605,108207494967663784778072111),(1606,127008760782983),(1608,120410080534685),(1610,4243233054552609906714),(1611,7748434218219788238904),(1613,123708950970525),(1616,4243165518152532975645),(1617,1058466323318284403),(1619,1504258906229694478),(1621,569517103203079232084247175242),(1622,123155906691105),(1623,1657386792527921249),(1624,113260301246479),(1627,119853948723275),(1628,8523413693231168536710),(1629,990912328974844018),(1632,995415378779332754),(1633,129207784399021),(1634,129207784300717),(1635,14905478146905801613352),(1636,132506923630768),(1637,1013430323218956363),(1641,15101231249),(1645,1058466322848104590),(1646,1058466873409249419),(1652,1121528814205984944),(1653,113813212053594),(1655,16711852201),(1657,134156593750204),(1659,132506923376816),(1660,16174973073),(1661,990912328639144093),(1663,134155184021661),(1664,13355929156955920621615),(1665,1121523315976298665),(1675,123709823377561),(1676,1085491215857999887),(1677,8634058125027780444298),(1679,129207381893308),(1680,123709756276893),(1681,15772262570),(1683,7600878300365559554063),(1686,16174931984),(1690,8671005660219421343883),(1691,8892389113697934983342),(1692,13355924648408021327914),(1703,16711753912),(1706,11437499272096421175318),(1710,75264524642109965081100456),(1717,11437373169657520111647),(1720,1819518574713471015),(1724,131951059410991),(1727,10551947463568558104593),(1732,1058466873409659027),(1735,1121530463808970936),(1736,127008760971369),(1737,123705796829329),(1739,1751930493697449994),(1744,112443752355270242096021554),(1745,16175079645),(1750,13872496542763753201720),(1751,1121523314298642585),(1752,11437526291494759424041),(1753,117581244339748101895807014),(1754,136905641304271),(1756,109411956121223638827786285),(1757,8195009592078595304595239553302568),(1758,1823983689688825871),(1759,950361788171845811),(1763,15101288608),(1766,11585037196439035723823),(1768,118208171548743),(1773,123709823328401),(1782,136901345615989),(1783,16711590041),(1786,113259361722383),(1788,14428987415),(1792,136905372786872),(1794,1121498023584923801),(1803,126458200178759),(1805,7859141725703172726934),(1806,111829881506892948957519927),(1807,1824007880823758854),(1809,8671010166567827783815),(1810,109411771653780155100643355),(1811,98967926169768),(1812,108203104088588605979025455),(1815,91277847339953085911261201),(1819,16711606453),(1823,8892389113697733558444),(1831,11142761248908380553254),(1832,136351656902713),(1833,8671005660219421368459),(1837,10551803340134145040398),(1839,86871888822305),(1843,11142887295272188502030),(1846,28110587807869520008265734),(1858,66526963794007),(1871,284752505349182113926925770781),(1874,16711909557),(1875,132503030800430),(1886,15100780689),(1888,15100747921),(1890,136901614207129),(1892,15100747792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568061 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9441c83ad03c5 0x64031806d8daa 0x792031c863007a 0x3c44e140b3950e) (w 0x2192078c3671456 0x18c43787d70166 0xf4439801910c6 0x384005406390d2)) (q (w 0x3c19e8bc30d4e 0x2ce0128cdb083e 0x219401184830931 0x31f46298d89119a) (w 0xf04059899f11c2 0x107c66d89a502aa 0x38601281b9001e 0xf4000801900c6))) (q (q (w 0x21941ff809080c7 0x20542a789a10a66 0x144c428815502ae 0x21ac00c886300da) (w 0x1b6031803d0002 0x1b422380b30325 0x6400081b900c6 0x13fc1274063807a)) (q (w 0x202c02b848310ca 0x5540ab88150ab2 0x16943ad886b10a2 0x1b61d680dc80af) (w 0x1b4432872900ed 0x21cc02b87651072 0x1af42ce8019007a 0x15e00080630b4a)))) (q (q (q (w 0x8a036c12d01b9 0x434011c83f11e2 0x1b443284ff03f6 0x21cc02b8863001e) (w 0x42ce8019007a 0x153c40a405780c6 0x1de0aa81570a62 0x214425380dd032e)) (q (w 0x332c40a40b390c6 0x144c0aa81570122 0x37c07f8801005e 0x214443180b310ca) (w 0x169435e851310d6 0x14cc209891e805f 0x1dc40a84a10a9e 0x246434815502ae))) (q (q (w 0x219404887290045 0x21a4017800f00da 0x16742d286bd00ae 0x64428803d00c6) (w 0x42c13540198002 0x1f6c1e4864d04e2 0x1d8c3ad87490d7a 0x140c51340238b4a)) (q (w 0x6fc04480831232 0xa44328523017a 0x10043b48a70805f 0x1f1419f8521090a) (w 0x1df42d2876306ce 0xd2a01ec72f0f7a 0xf4521802f0ed2 0x1d8c3ad87490efa))))) (q (q (q (q (w 0xa443283c90b4a 0x1014521802e807b 0xa443283c9158e 0x15e1da8a96805f) (w 0x2464031c1bf194d 0x2194036c5a50e92 0xf42cc40898052 0x16943b18749005e)) (q (w 0x120c52b852c805f 0xf24031854f09ce 0x1d6c3a4802910ca 0x13fc044403d8b4a) (w 0xfa031c02910ca 0x21ba01fc869060e 0x14f45e985c108d6 0x2a7c1e384851d0a))) (q (q (w 0x20fc086813d0e6e 0x1d6c0318863007e 0xd9c2d287ad0f8a 0x32b4000886b10ce) (w 0x21cc43484ff0372 0x18e00c802910ca 0x21a427f806d10d5 0xa4431886510e6)) (q (w 0x294a036c0190002 0x272c4d2846b0ab2 0x19cc41c86510142 0x214406085a70436) (w 0x6e4656886b174a 0x2194439886909fe 0x6401f883f0052 0x21b2044c3c10002)))) (q (q (q (w 0x15645e988cd0376 0x21bc2e088db097e 0x2a7c241808908d6 0x1f143ad870f078e) (w 0x16943d687370f4e 0x32b44358ba506ce 0x21cc43484ff0372 0x20fc031802910ca)) (q (w 0x400c806d007e 0x1e242e0802e807f 0x1eb40d787c910de 0x2194433847d0046) (w 0x218c01f886b10e6 0x400c80291c2e 0x8c01e886a8047 0x645d2800110c6))) (q (q (w 0x14a011c03f0372 0x6401f80230372 0x6601f802308d2 0x8e33e866319f1) (w 0x33e2017c5cf09f5 0x19741b2403d9686 0x14e32184ee807f 0x2792031c17d0291)) (q (w 0x34dc4d58e3f0526 0x1d2453a80e280db 0x19641b440898b4a 0x120c4c54091894e) (w 0x16ec27580f70422 0x2862ea83d916ce 0x185434081a91781 0x35c4f0849b09a6)))))) (q (q (q (q (q (w 0x252c1df8af10cc6 0x2f65268b130167 0x37e32884830e25 0x3e62c8863b0c7e) (w 0x120c5298b9f0d1d 0x3fe31d863f0ca2 0x2d5a082c2390241 0xf041ec89091296)) (q (w 0x13cc24d8c6e8217 0x89c107412189de 0x58408283388253 0x7c2082c2eb1aaa) (w 0x196c340412d917a 0xa0427f812c8293 0x177c252412d883e 0x740a841618ba2))) (q (q (w 0x762de8c5f004e 0xfa2013c5590ab5 0x5ce5a285b912d6 0xf2c54f84311cd9) (w 0x1d6c39b8a610786 0x5820bec04d0b4a 0x120c1f941618b36 0x2ecc27b817c8313)) (q (w 0x2b43a481630ae6 0x1c9a0bec10d0b4a 0xafc17041938d62 0x17144c941978582) (w 0x18ec0e780cf0626 0x25fc3e4837b0c7e 0x3dc3b386bf0f5a 0x18ec25f84948353)))) (q (q (q (w 0x9a40d441af8c7e 0xbac55d85930512 0x6a636a81091752 0x1d3c1ca81cb035d) (w 0x365c00183130e46 0x164c14482690c76 0x25fc5d482eb1576 0x169435e87290f5a)) (q (w 0xe36a81090206 0x18202bc0570855 0x2aec08180470512 0x712023c0111752) (w 0x1af4066830b0446 0x169463887fd0daa 0x6be29c820480c3 0x4240818afd07a1))) (q (q (w 0xb8c4ca41b7821a 0x38c19c808705da 0xbca0dcc7ad0e1e 0x6ee022821b010e) (w 0x12c14386b10305 0x4240e086fd0e82 0x1e9c02b404b8206 0x1342b9405786ce)) (q (w 0x1042026c083038a 0x70403a857308b6 0x1d2402683670eda 0x276203ac5a50d7a) (w 0x20e1df83d50082 0x1c540e181bb038d 0x1aa436341838dba 0x3872047c011011e))))) (q (q (q (q (w 0xeda0ddc10f15c6 0x6ec4328a471832 0x6fe17585a301ee 0x238402480f50f99) (w 0x111c1988999011e 0x99405b8767128a 0x80a07ac2e905be 0x70e2d289110b0e)) (q (w 0x1a5a0e3c2e70e41 0x146431385f30ca2 0x151c4e085390a2e 0x31dc28d837e8397) (w 0x73e3b386bf05ca 0x17a0ecc4ff1455 0x1094553405f84b6 0x7a20c3c009030e))) (q (q (w 0x219465384fd0132 0x18fc328848306d2 0x25d40648b390c76 0x20cc1758a2b153a) (w 0x1d244118827105e 0x1eb44bf85a51222 0x340204cc5471382 0xd44cc40c9838e)) (q (w 0x1c41c8839302b6 0x251417587b9192a 0x15c38340358ece 0x15e1298b270a12) (w 0x5dc08780ed0b6d 0xf244768b851712 0x1d9c38a85e90436 0x16220bbc7ad0f92)))) (q (q (q (w 0x129c31a8a350a72 0x77e097842a838f 0x1edc1ff8c0d1369 0x99406e84a70b22) (w 0x256c6df864681bb 0x2a8415e898283c7 0x79613288e91c52 0x7a620f800f031d)) (q (w 0x7a20f8c9b115f5 0x2b3c1f941e99246 0x2be15280ae8403 0xeca102c2a505a9) (w 0xae441c4223854a 0x89e1528986844b 0x2eda11bc2a516c5 0xa9462f423d854a))) (q (q (w 0x9561528d5c849f 0x28e2134c2a50e2d 0xa944fa426b854a 0x9c6152893284db) (w 0x20e2036c2a500d9 0x331441c427d9a06 0xa0e616883884ff 0xaa142c2a50f09)) (q (w 0xa940a7402b854a 0x28e15280a2829f 0x20e20b8c2a502e1 0xa94252428b8676) (w 0xa4e152855c851b 0x6b2098c2a50261 0xa940df41ad854a 0x5861528160837f))))))) (q (q (q (q (q (q (w 0x219200ec2a50039 0x29469a42998052 0x50e2468142814b 0xa8e13883871199) (w 0x6760d1819d0e35 0x68e2ea873d0d01 0x66e638819b0f71 0xa962c88e1d0b35)) (q (w 0x3c2101c5010405 0x2092157c3fd0532 0x9c450c42b18032 0x46c2fe42b58b3e) (w 0x23c19c411b8b82 0x286410d89a90dfa 0x96c55d816d02d6 0x1d9c3d387150236))) (q (q (w 0x21bc43382eb06ce 0xac400c885110d6 0xac415a84470b3e 0x12456f408f90e6) (w 0xa3c55589c5194e 0x1d6c657829906a2 0x12bc15787a70e92 0xd9c2d285c101e2)) (q (w 0x21ac434886f10c6 0x126439808f0bd2 0x167c024826d1431 0x286415840498562) (w 0x15c3e48db2811f 0x17a402bc5c10f5a 0x97415f82ac81e3 0x17043b38037128a)))) (q (q (q (w 0x86c07882990436 0x21cc434886f1432 0xac402485e910d6 0x69c432403790a2) (w 0x1c841e0899f0502 0x16943d689110f92 0x3c6435806d0b22 0x1d046fa81a719f1)) (q (w 0x385c2df8cc9057a 0x1f2439085ab0782 0x3c4435821b0f5a 0x1644024887310d2) (w 0x3c601b808f00da 0x267c742865f157d 0x218c5a388ec8237 0x21ac43988690236))) (q (q (w 0x23c03685910092 0xde0788299006e 0x2e92024c6cf0105 0xcca078c1d70e56) (w 0x36b4641811b84b2 0x1d9c38a83670f8a 0x170410d85ab0b22 0x218a0d3c7ad0f92)) (q (w 0x394438f8ec118aa 0x21bc10d85c1034e 0x18f212cc32910d6 0x964306806d0b3e) (w 0x23c158803710a2 0x9660f9867a806f 0x20a01bc03710e5 0x293c54d88651772))))) (q (q (q (q (w 0x2192136c59f05d6 0x22bc5eb80f7029a 0x214413680e110ce 0xdc3b387150dba) (w 0x1d402381c484db 0x1346aa80950e7e 0x9b443181df1456 0x21bc43488510bd2)) (q (w 0x1d243b387150dba 0x83a03ac0370b4a 0x9fc5278c030bc2 0x9b42cf895084db) (w 0x2d5443d426d806e 0x512140c6850d02 0xbac140886517ae 0xd3c136886303be))) (q (q (w 0x209442885e900ea 0x265c437886910d6 0x1b741b3876d0a8e 0x16943ad87490ece) (w 0x21c45b24075806e 0xc3c36d414598ae 0x8e42288abb0512 0x167c6aa80c1009e)) (q (w 0x21443358329028a 0x43401b87670e2a 0x3ac013852c809f 0xffc2c08483028a) (w 0x385c55589190b6e 0x2b2c086804f10c6 0xa6465687b3140e 0x16943a480750052)))) (q (q (q (w 0xdc412886b10d2 0x240c1128600809f 0x2ee41df8bc5083e 0x61203ac59f149e) (w 0x13a048c0a90122 0x1a8c412404f9432 0x616194822281d7 0x2f145dd41df809e)) (q (w 0x1a943dd8656844b 0x14742628311021e 0xccc19c8b8902da 0x86c0f8848d18f6) (w 0x2144435886705d6 0x1d8c3b387150a8e 0xffc3d6897f0b4a 0x89443280a5047a))) (q (q (w 0x19ac2cf8271149e 0x16fc4b240a5806e 0x8e6435821b0b56 0x23442c887ad0f92) (w 0x13c19481df014a 0xa0443241df806e 0xccc19c805b069e 0xbac10d8a2b153a)) (q (w 0x21ac434886f10c6 0x1c541b3876d10a2 0x25fc2d287490ece 0x5dc431426d8f5a) (w 0x21940bbc85110d6 0x9b4048c0910513 0x9b601b804f03be 0x32c407b80590479)))))) (q (q (q (q (q (w 0x329c19c83ff00f2 0x218c175821b1556 0x1c54428886b10d2 0x167c2d287490ece) (w 0x9b414c81d7009e 0x5dc14c405983be 0x13c13681df00b2 0x1b7450c80ea809f)) (q (w 0xdc03a88650ece 0xd3c762818a80b3 0x9fc50c8281104a 0x1da03ac2eb0b3e) (w 0x1ca42db847d0906 0x21443b386dd021a 0x3ae50c882480ef 0x219470b807780ee))) (q (q (w 0x1c54027885100ea 0xdc3d6897f0ece 0x2864078405980b2 0x16602780590317) (w 0xffc1908ad3041d 0x1c1419f85210906 0x16943b1886710a2 0x2d6c29c85630a9a)) (q (w 0x16450c89510152 0x61402cc04f006e 0x150c7648bac830b 0xce41a7828110ca) (w 0x21bc431821b1906 0x1d9c38a832910d6 0x214417587ad12fe 0x1640278185014a)))) (q (q (q (w 0x164411c404f806e 0x1eb43e4804f11a2 0x13e01b832900b2 0x16675e879f0fd1) (w 0x6ba052c1f31935 0x107c66d853300f2 0x6be3cd88d0830b 0x77e39481550309)) (q (w 0x13a0f9c2631031 0x33ca11cc03703f2 0x3a9c713838f0cca 0x2bc412d8cf706f2) (w 0x1afc598860d1356 0x2144175859f0ece 0x13c307804f006e 0x1f44131c59f0472))) (q (q (w 0x1ca2136c037009e 0x6d4412886508fa 0x8e43b386dd04da 0x9b601b82631432) (w 0xca40d7865b19f1 0x218c1e487ad0f92 0x9b414c886b195a 0xdc02782631432)) (q (w 0x167c03641af8472 0xa060d78263809e 0xdc14082390121 0x1d44284091835e) (w 0x1eb44bf87670e2a 0x24201bc0370472 0xdc70b886500ee 0xa2201bc2630472))))) (q (q (q (q (w 0x13c01b826d0916 0x183a01bc0910472 0x75c48e82390b3e 0x1d60278091006e) (w 0x19ec5d281771431 0xdc0eb829900ea 0xde02782390122 0x13e01b806501d5)) (q (w 0x21cc43481d910dd 0x3b0429a8d1680eb 0x24611980f280ef 0x14446fa831f1001) (w 0x21a400d845704e6 0x37d41f1802c81e7 0x2d0402a800b00f2 0x25fc1d1894b0546))) (q (q (w 0x84444f82d90f5a 0xbac2d68c8301ee 0x3cc16487670e2a 0xdc43483670eda) (w 0x106402f85fe805b 0x474090861313fe 0x3cc164802d1ca2 0xd9c3b6807510ca)) (q (w 0x2094194887310d2 0x214401b8065009e 0xb40ff8824805b 0x11fa02ac03700ca) (w 0x17e5a883bd00d2 0x17c585854d0121 0x194016882500d6 0x14e4650405f806e)))) (q (q (q (w 0x1a66e3858f10ce 0x2194477880103ee 0x21cc02a881500be 0xbac01b8065104a) (w 0x15ca016c02d10a2 0x120c43184e3158a 0x156429883ff083e 0x6ea02ac1751922)) (q (w 0x219c4b1810703e6 0x3a1202fc2990052 0xa644348815033a 0x21a427f805f00aa) (w 0x1d2417582990bd2 0x1eb44bf85a50eb6 0x7fc03b405583ae 0xbac477880100aa))) (q (q (w 0x20942d1885110e6 0xa6401b8065009e 0xb44228402d805a 0x33cc580894b071e) (w 0x120c32889531366 0x1b42c8863f0c76 0xca43d6897f10a2 0x280402ac85105d6)) (q (w 0x205202fc02d009e 0x20040fb875900d2 0x13c02a886511de 0x1944128873005a) (w 0x17c42882eb006e 0x43c10c833880ab 0x21cc6d88dba80bf 0x4e412e805f0d62)))))))) (q (q (q (q (q (q (q (w 0x1944679838f06f2 0x25fc31f863b0922 0x1d9c3d687150d7e 0xbac14c85a30bd2) (w 0x2144027806d0b22 0xb601b802d00aa 0xbec0e9836d0509 0x1b403a40558b36)) (q (w 0x13c02a88650b36 0xdc0168065104a 0xf0412740698652 0x1de07b811909ca) (w 0x1a402881310249 0x194412804f00aa 0x1560168329006e 0x1d9c46a87150235))) (q (q (w 0x8442df8c6680d3 0x1a62cd80691196 0x95c6338249046d 0x1dc0a840918b36) (w 0x1a43ad834f1ca2 0x21cc43484ff0b4a 0xa640eb8065104a 0x13c2cd806d0122)) (q (w 0xb4194803700aa 0x13c6e38050809f 0x1540eb802d006e 0x20542ac8cfe805b) (w 0xdc05e88651d3e 0x13e016866510a2 0xadc07e8def1001 0xbac016804f08fa)))) (q (q (q (w 0xd3c601404f90a2 0x9f413f820f009e 0x202a027c037005a 0x3a7c368881502aa) (w 0x18fc07c848310ca 0xbac01b802d0b1a 0x22a202ac59110a2 0x219c23e82b7008e)) (q (w 0x214417585e900aa 0x163457a863a808f 0x164442882eb005a 0x20940278047069e) (w 0x143a023c3290446 0x2ca027cea5018e 0x15601b802d0142 0x2c10783e301cd))) (q (q (w 0x26ec0c7809d16ea 0x184c2aa84190516 0xb401b822300aa 0x2bc2032c5910652) (w 0x131c38940698c2a 0x2c2c1df86631732 0x1de67783be80db 0x2f2048c1a30d09)) (q (w 0x56c55b409d81f2 0x16c1558085165e 0x15cc27e84f7018a 0xffc5158a9d1146) (w 0x144c138823d10c6 0x1d241b387a70eda 0x25fc04e88650b4a 0x2144175886f0f5a))))) (q (q (q (q (w 0x13a02dc037005a 0x1754034820f1bde 0x18ec328867d143e 0x328c0c3805b0b22) (w 0xbac3d6897f013a 0xdc50c832910a2 0x2d04149404f805a 0x184c2aa84190d2a)) (q (w 0x2f42c8805480b7 0x11a02ac037005a 0x3a94107404f809e 0x2a7429c8a7b052a) (w 0x5ac0b681be80d3 0x1ac43281f10286 0x1db44bf806910c6 0xbac1b387ad0a8e))) (q (q (w 0xca4428886f10ce 0x1a601680370bd2 0x10e42ea873d1201 0xa5455882370bfa) (w 0x27610682090c2a 0x13c02380691431 0x18ec06f886480d3 0x1eb44bf82a50c7e)) (q (w 0xdc428886705d6 0x1da050c591005a 0x28403440779616 0x3802027c869009e) (w 0x1bc6648023044e 0x11c50c804f0b9e 0x692023c037005a 0x286413e827f128e)))) (q (q (q (w 0x1e9c311886e809f 0x29ec11b85bf06ce 0xdc19482690c06 0xca4027809d005a) (w 0x13e0238037005a 0x37bc0f3814119fd 0x194450f40698cca 0x164442882eb0c76)) (q (w 0xb402787ad12fe 0x19443aa863a813b 0x185457885d50cfa 0x328c034809d041e) (w 0x1eb44bf85910052 0xb401b8047009e 0x2144152886680d3 0x48a04ec299006e))) (q (q (w 0x272050c7ad12fe 0x13c3d6897f00d2 0x16c050404f808e 0xbc11385910122) (w 0x32b43288db51432 0x1bc66480230cfa 0xa414c804f0b9e 0x8e01b802d008e)) (q (w 0x199475288130cf9 0x8da017ca7b041e 0x82413f82951026 0x28c41df402f805e) (w 0x1a1450f82470cc6 0x272403240478bae 0x11c2a589e91a3e 0x3a94194802f041e)))))) (q (q (q (q (q (w 0xb401b80230a9a 0x8445d0829a808f 0x219451889e3069e 0x1542ea850f0d0a) (w 0x2dd43318419077e 0x153402382091732 0xca401b802d0046 0x24946f780aa808f)) (q (w 0x282027c20f1d4a 0x287c43280558ca2 0x8c017859100ee 0xdc01680470652) (w 0x1ac0ff857480b7 0x347c1d28961008e 0x16c1dc820b0abe 0xdc0168023009e))) (q (q (w 0x28443240658652 0x1a3c32880470b22 0x13c02d855f0c26 0xca401b802d005e) (w 0xa4032404f8046 0x1545cc404f809e 0x13c03688650b22 0xb4011802f008e)) (q (w 0x19f202dc329006e 0x16c49285d500aa 0xbc2c8806d10ca 0xca401b802d0046) (w 0x2dd2017c04f008e 0x13c017855f086e 0x5541b740238046 0x25fc1758abb0c7e)))) (q (q (q (w 0x2fbc702402f8f5a 0x13404a40479c02 0x16943a487670dba 0x57c0a783be809b) (w 0x30d401640098012 0x8e0118329006e 0x1ca2016c3bb0269 0x20944368927017e)) (q (w 0xde01187670dba 0x8c41680991061 0xf7c020404f8562 0x27b427540419832) (w 0x104c4da4055805a 0x10459a80550772 0x10600782b10046 0x106020803710c9))) (q (q (w 0x21b449380bf0005 0xe011886b10d2 0x1060208851009e 0x11f443681a91399) (w 0x1eb44bf886b10de 0x214402082eb0046 0x9c07f4041904a 0x164c1758e1d10ce)) (q (w 0xa64436886b10a2 0x8c3d6897f0082 0x249c07f40279432 0x8c3d6897f0a9a) (w 0x9e42882eb004e 0x19444328bc51421 0x249c00c863b15b6 0x21ac412886710da))))) (q (q (q (q (w 0x286401187ad12fe 0x10642882eb004e 0x85c32983c511a5 0x12fc1b4887314ee) (w 0x194430386050906 0x32045bd89cd0c7e 0x21bc431886d124e 0xbac3e4832910d6)) (q (w 0x9c01187ad12fe 0x3402013c04110a2 0x249c64588e90c42 0xca4435886f10da) (w 0x1f243b3894510a2 0x8c2a389c10f5a 0x2eb45144027804e 0x1065d8871f10ca))) (q (q (w 0x9c000c00101d5 0x5940098104809f 0x304086857b0e52 0x1ac009c86501d6) (w 0x1d9c38a86dd0b46 0x17ac017886680ab 0x228c55283ff0bda 0x1e9c1f883ed195e)) (q (w 0x21bc2d2874906ce 0x1cd402680ea805f 0x2a7426080c5005e 0x21a402a8863118e) (w 0x1d241b387a70eda 0x2052026c86f0b4a 0x163c075805902f2 0x1d9c36e8b13124a)))) (q (q (q (w 0x15443185a50e92 0x16840278013009a 0x1b7442880270b46 0x8c43687670e2a) (w 0x219c4ef80908027 0x43454d8143069e 0xa43b38715104a 0x1361758a190532)) (q (w 0x3fc65785eb1145 0x219c58085bf0782 0x50c5a285b90b7a 0x2b2c060810d0422) (w 0x1e9c17585a1104a 0x1d243b3871506ce 0x21b43d6897f0b4a 0x2864434829910de))) (q (q (w 0x40c5804d10c6 0x9c01188510026 0x4e4ef8bce8003 0x20542ac80170d25) (w 0x1ee40ab8a91071e 0x20941758265192a 0x1d9c35f885110da 0x2052026c0230002)) (q (w 0x1d401a886501e6 0x21cc6d8813310c6 0x1c541b3876d004e 0x8c436804d0ece) (w 0x13e000885105d6 0x1564a5892915d9 0x15443381cb141d 0xd9c3b685a116e2))))))) (q (q (q (q (q (q (w 0x1660aa886d10de 0x6845978605186d 0x2a7401784c10396 0x13c02c8863118e) (w 0xd9c3b6802710d2 0x99443785471382 0x21b43dc838f192a 0x442882eb0046)) (q (w 0xd40ff8814805f 0x21cc0208db110c6 0x1d9c38a85a10652 0xb42020c2eb10da) (w 0x5545b880a500aa 0x153400b8a1c809f 0xb443ca807e802f 0x13c431801710ce))) (q (q (w 0x1ee41c7802f0082 0x16844368265192a 0x42d28749004e 0x2144175804d0046) (w 0x35c259880a802f 0x132c07484b2805f 0x13e2ac880b0362 0x13c43381cb1d09)) (q (w 0xbac477880100ab 0x30e41ca405982aa 0x16e70f82290e4e 0x202c01780d90361) (w 0x21cc02d88670ab2 0xbe40a838f02aa 0x19ac02c804110d1 0x17c1c78815005e)))) (q (q (q (w 0x99464a87b90336 0x21bc436804d05d6 0xd9c3d3802710a2 0x8c00087670e2a) (w 0x5c14c802903ae 0x78c18b874a8003 0x4011832912b6 0x2c042ea8964802f)) (q (w 0x9e33f8b931826 0x3744432402f8cb2 0x69c3eb89731ca2 0x21ac43488730436) (w 0x21443d687c90652 0x21bc00c808f104a 0xcb425f84e28083 0x1143e08c710caa))) (q (q (w 0xafc1e789930d6a 0x25cc5c4835306a2 0x22ec47486fd09fe 0x21a4439821b034e) (w 0x25141b387c510d6 0x16943ad87670e2a 0x413287ad0f92 0x21b4428808f0532)) (q (w 0x10643780230082 0x71c4eb800f131d 0x10400080f30592 0x23c2d289110562) (w 0x73443988690046 0x2922022c86910e6 0x294c34783bd0876 0x13604f8a131602))))) (q (q (q (q (w 0x3a143148539137d 0x13614c804d1af2 0x21d4108832f117d 0x19cc2df88e11af2) (w 0x134328865f0cee 0x1d6c1b387c50f4e 0x13fc43682650b4a 0x36e2026c29910d2)) (q (w 0x1b8437486e50b2e 0xb0c71740598dbe 0x17cc2018b2e80b7 0x22a02fc265137a) (w 0x25c38388f7020e 0x131402f86050c42 0x251446588d50b96 0x17e2a389c10ece))) (q (q (w 0xd541a8805903d9 0x298402d805f0186 0x25140cc804d10c6 0x9942a389c10ece) (w 0x13fc2d1886d104a 0x138a026c29910d2 0x1662d2875b01ea 0x21d468086210ce5)) (q (w 0x192c19585910ca2 0xd9c3e28c970c9e 0xb7c13285471382 0x21d4042819680bf) (w 0x43c19888631332 0x17c24184e300b2 0x1340c088150336 0x251414c886909fe)))) (q (q (q (w 0x9942d2875b0ece 0x2144047887310da 0x11400080410032 0x283a020c86f0046) (w 0xd9c3b68869025e 0x11643780410002 0x11456580270349 0x167400086591432)) (q (w 0x9e0118041002e 0x1e404f8d791ccd 0xca4006822303aa 0x1ff40aa894503ae) (w 0xe3c6e682df0e1a 0x2704680860317ce 0x21b400b85910a8e 0x9c02287670d7e))) (q (q (w 0x402088510046 0x101406d8866808b 0x9943db804510c6 0x16442ce802710da) (w 0x40118041002e 0x1a742ce402790a2 0x4011808f002e 0x45374017804e)) (q (w 0x7d2020c0270046 0x21b4020886300b6 0x25bc00b885110de 0x251401380230002) (w 0x7dc26b40018ece 0x1ac0f7804e802f 0x72c0d08867102a 0x21cc0f2886b0386)))))) (q (q (q (q (q (w 0x25141328019104a 0x5543d687c90ece 0xbac3dc838f192a 0x21b404788510002) (w 0x2c3c10f40278046 0x72c4334041823a 0x554432804f0b0e 0x1040f2886a808b)) (q (w 0xd440a81ef008a 0x64412802710c6 0x25142d2891104ca 0x36c42d087ad0f92) (w 0x325443987670e2a 0x417587b9071e 0x8c436808f10a2 0x66c02a8814804f))) (q (q (w 0x9c0eb80290532 0x32540aa826510e6 0x214417587b9071e 0x9e011886d011e) (w 0x86c4658d9110d5 0x200464185110422 0xca42d080271ca2 0x1d9c38a887310a2)) (q (w 0x218a013c023011e 0x219c436814702ba 0x218c6fa8686806b 0x6c433803500d6) (w 0x2094428832901ba 0x21b42d287490032 0x9c000808f0046 0x21a443981cd10d2)))) (q (q (q (w 0x1ac0cf88628037 0xca406e8867006a 0x21b404788510002 0x73443480270046) (w 0x6e43488730036 0x7b436f808b04a1 0x1bf45c480b90fd2 0x994435821b11d2)) (q (w 0x118c5e640418532 0x11664881750826 0xe3c3018e250ff9 0x99432f8ae90d1e) (w 0x3a144cf85471382 0xa640228867049a 0x16443018190808b 0x2a4c3db85f3041e))) (q (q (w 0x2704648855907fe 0x644058404d8a8e 0x34e430185910226 0x218c0268867137a) (w 0x1bc0cc8041008a 0x1c544a28265104a 0x1062a389c10ece 0x67c43389f119f1)) (q (w 0x66c16f846b10c6 0x6c0208181102a 0x214400c88730276 0x8c000886d011e) (w 0x4da00dc869004e 0xca414c8bad0312 0x200428887970a22 0x21a4013801b1ca2))))) (q (q (q (q (w 0x16943ad88730652 0x96403888148037 0x9e3b387151906 0x2d443280dd0069) (w 0x1d9c38a887310d6 0x5c72880271002 0x2094047801b0652 0x2144011886d0032)) (q (w 0xd1c00040358002 0x2eb428382008083 0x9c01a804110ca 0x6c00b8e511002) (w 0x209404785a50eb6 0xca4428886d10e6 0x5e00080190046 0x256c0f1831512a1))) (q (q (w 0x6e16782548033 0x64428800301d5 0x5c01183290b3a 0x320c1a78d8e8007) (w 0x16e410782110cca 0x173c03785a104fa 0x9c2e78964804f 0x1d9c38a80230006)) (q (w 0xe00b800110a2 0x249c132821b0191 0x27043e4886d10d6 0x8c013c7ad0a8e) (w 0x167400c800310a2 0xd600b80230652 0x173c00d85a112c9 0x8c1948003006a)))) (q (q (q (w 0x2a2a001c0170002 0x6c141820f0cca 0x1bc01183290b42 0xd600080170b9e) (w 0xdc31f8af310c9 0x25fc01189271432 0x355407b82eb0f5a 0x9c42887670e2a)) (q (w 0xde201bc8510046 0x1b9c1308aa10522 0xc446d082430f7a 0x21b4237886b124e) (w 0x25fc3e487670d7e 0xbac01b80418f5a 0x5c335802310a2 0x256c61481e2806f))) (q (q (w 0xca42ce80371b46 0xc00b80010046 0x173c023881e8007 0x403783290006) (w 0x9c50c4003802e 0xbac54d88250046 0xa643b3871510a2 0x214417580410006)) (q (w 0x6401180170cd6 0x5c01183290b3a 0x173c4b280350007 0x600080170006) (w 0x20fa001c00d0299 0x665f980178002 0xac2011c3bd0059 0x282a013c017075e))))))))) (q (q (q (q (q (q (q (q (w 0x88c00c402d8002 0x89406a8864806b 0x1b544548011149e 0x209423e886910ce) (w 0x9c42f48027088e 0x4642880190b3e 0x10f440a8c5716c9 0x38dc00880e110ce)) (q (w 0x21a44128027006a 0x240c23280ae8023 0xde007803b1296 0x2094434814b10cd) (w 0x242020c03510a2 0x14e41a0404586c6 0xee01a82450076 0xee01d80410021))) (q (q (w 0x2a040048a5b1561 0xec2cd8a7f16e2 0xd412280190022 0x9e44334009804e) (w 0x464288019104a 0x91400881dd03d1 0x2382004c009006a 0x394c00581151c36)) (q (w 0x2b2c01481d7048a 0x460d28363195a 0x9c01dc45f0089 0xd40088cad034a) (w 0x2402e8009004e 0x8c47087e88013 0x6343b389451156 0x21bc00c8009104a)))) (q (q (q (w 0x21c0c94011804e 0x102c30382ef072a 0x31c40e7843d1152 0x219c3db8aa10ffa) (w 0x634434892708fa 0x21bc435882510da 0x4400c800910a2 0x3c478800a8023)) (q (w 0x182011c59d048a 0x4428886d08fa 0x8e01180458032 0xab46de82c1040d) (w 0xd2023c21d1332 0x209400880090046 0x2dc409380128023 0x4401a85a10082))) (q (q (w 0x202a008c0270012 0x3c40a800b095a 0x184022815502ae 0xd412280010022) (w 0x64004886d10a2 0x4e66080a88023 0x62008c0111049 0x44004886f02de)) (q (w 0x8541594011904a 0x11c39280810dca 0x1ff417782e5072a 0x1d9c4a280bf18e2) (w 0x99455086070b26 0xfdc0cc886b0032 0x21bc004885110da 0xd4013803b0022))))) (q (q (q (q (w 0x260088cad034a 0x2382011c36312a1 0x6941b18cad0292 0x2401a80270022) (w 0x209400883f7002a 0x26016802706ba 0x22407b83c1082d 0x218c412826b05fa)) (q (w 0x21bc43480091962 0x218a008c02d0032 0x2400c87eb02e2 0x460088ebd002b) (w 0x20946588e5b1029 0x1af4008800910a2 0x2092008c0190b4a 0x1af4004885102f6))) (q (q (w 0x4201ac0190b4a 0x2092008c017075e 0x64004886305fa 0xa64431886b0792) (w 0x334a00bc0090022 0x397c5318ddb099a 0xffc553403b9b26 0x18b42b9886702aa)) (q (w 0x20944348cb11572 0x214400488630052 0xd342c88bde8083 0x96c69140459972) (w 0x123402282111c9e 0x386c1df806310ce 0x641b1802903ae 0x1eb44bf8b251256)))) (q (q (q (w 0x20fc6d780090532 0x69401380170002 0x102022c0111596 0x64005804501ee) (w 0x169435e8b251226 0x45463040418022 0xd8c56581d70082 0x6940138001107e)) (q (w 0xd6c18240418022 0x8ac08f8033069a 0x441f81d7000e 0x99405d85bc800f) (w 0xf94020886d0b42 0x2c944958daf000e 0x2b2c00a80170052 0x6941b1800910a2))) (q (q (w 0x9c0008011107e 0x20fc0d280230032 0xec00880270002 0x20fc01381d7002a) (w 0x1e01680010022 0xd8c010802b00a5 0x4465388648023 0x24e459280f71226)) (q (w 0x20fc658886b000e 0x64004800110c6 0x142c3cb40018562 0x1d9422d80fb02ca) (w 0x21a4431885104d6 0x440080091962 0x126c49740118032 0x3dc2778035000e)))))) (q (q (q (q (q (w 0x440048019003e 0x1af400485788023 0x6400888650b4a 0x2192000c8250002) (w 0x3bc3cb82fd09b6 0x1fa4004886304d6 0x644348007007a 0x1c11782b10002)) (q (w 0x641282b10002 0x16943a48ca710d5 0x4431808d0532 0x2641280090032) (w 0x1c004803d0561 0x1c23688248013 0x601680010012 0x2003c0130c8d))) (q (q (w 0x1894439400986e2 0xe64000401190de 0x5613a80008027 0x200bc8f90001) (w 0xe34000401982fe 0x861cf8000803f 0x2011c3a70001 0xeac000402795b2)) (q (w 0xb61c480008057 0x2019c38b0001 0xe0c00040358702 0x10617f80008077) (w 0x2022c39d0001 0xe1400040478736 0x14e5e58000809b 0x202accfb0001)))) (q (q (q (w 0xbe400040598eea 0x176621800080b7 0x202fc27b0001 0x330c00040618c12) (w 0x19600486ae80c7 0x9ba034c8df0001 0x26dc000406d8012 0x64bc800080e3)) (q (w 0x60a025c0090095 0x212431f40098012 0x1d608180cd019e 0x163a03bc6bb0671) (w 0x2e940eb8ebd08a6 0x22632d8a10810b 0x22e41f87c310cd 0x20fc51f81eb0df9))) (q (q (w 0x4f2047c02710d6 0x21cc41f84ff021a 0x17e45f5409590ca 0x25cc03c83c108b2) (w 0x20fc51f821b0dfa 0x235c12d886b10e6 0x21bc013803b164a 0x2fac14b8bec812f)) (q (w 0x71204bc0970076 0x180c0b4404b8096 0x38a04ec5fd0133 0x180c008404b8096) (w 0x20fc02582a70bfa 0x1af441285e910d6 0x461b387a70b4a 0x25e04b859f0139))))) (q (q (q (q (w 0x21cc41f829f10d9 0x21bc59288d710d6 0xd6204bc027012e 0x1c641718869142e) (w 0x308c19c82351d7a 0x4346b5820f102a 0x219403187c30e52 0x336c22f822510ce)) (q (w 0x12c03c8cb1010e 0x25c335859f0bd2 0x1eb438785a50d7a 0x20fc435821b104a) (w 0x43420b4097804e 0xf0416e81b901ee 0x21b4645898d0b8a 0x6ac10d87e9012e))) (q (q (w 0x235c412886b107e 0x25e4378027164a 0x96c37e81bd10d1 0x43419c82df003e) (w 0x1c3c2d2875b0532 0x219c435821b0f5a 0xa45658021009e 0x209407881d7034a)) (q (w 0x25c04ec027107e 0x694010804e812f 0xa40eb80f11596 0x183401d8bea809f) (w 0x27e04b859f1356 0x2654171865308dd 0xb740dc80750212 0x322c10d85c90d36)))) (q (q (q (w 0x21ac439883f10da 0x25fc59288d7104a 0x9c04f80a18f5a 0x183c12d808e813f) (w 0x1e32047c1f91356 0x6e413385cd1b2e 0x1c8410782dd046a 0x21b4493821b00de)) (q (w 0x1874412886b107e 0x19ac0478b2511ae 0x25c2cf8027013e 0x169435e804a811f) (w 0xb8c1a883328097 0x1ac410b8206813f 0x424133825f0b26 0x38c37e804b00ea))) (q (q (w 0x27c4bf8b2511ae 0x27e3d6870f0436 0x90413386b30f25 0x1d0437e80750212) (w 0x16ac3d6897f01c6 0x1d659288d70436 0x1ec052cd2d1961 0x21ac439809f0153)) (q (w 0x1d204fc825004e 0xb1203ac04b0b26 0x1d0437e823f050e 0x2ac04682508157) (w 0xcdc30e846d016e 0x1eb4387833905c6 0x9c10d8299021a 0x21ac04b808f107e))))))) (q (q (q (q (q (q (w 0x1ec6968862811f 0x23c4124097811a 0x199c04c8690811f 0x35e41538a3f11c2) (w 0x4204cc013004e 0x167c04c887504b6 0x17a4025821b011e 0x178a008c86b004e)) (q (w 0xd3c33e833701ee 0x266332820b1806 0x2644328b691ad5 0x9c3d6870f0436) (w 0x23c008886b0cca 0x21d4160886e8023 0x4441240998426 0xfbc0db4011907e))) (q (q (w 0x4c3a580a08157 0x4604780270022 0x9a047c2db1649 0x12c03d8011014a) (w 0x28601385e910d6 0x2092052c1030639 0x1d2050c83f0142 0x19ac412861d0152)) (q (w 0x21ac0508011013e 0x4604e883f004e 0x20a03ac0ed09cd 0x200422f8323173a) (w 0x3f403389a30fd2 0x1af439488650daa 0x32c401381550b4a 0x440aa859f038a)))) (q (q (q (w 0x209401385a50d7a 0x2ac34d4067907e 0x2c9446b886d1c52 0x714040886b0436) (w 0x1b740aa86d50eca 0x4441280270ece 0x218a033c83f00ce 0x1ca407b8865190e)) (q (w 0x1d9c36e808d0daa 0x7c11a80608107 0xce416f825b0372 0xab204ec7670e2a) (w 0xc2404e8099198e 0x29419c83371b7a 0x2663b389450e2a 0x21cc0ca8ceb0121))) (q (q (w 0x16b41a783511ae2 0x2046de899305c6 0x84c0e08155010e 0xfb40a94081804e) (w 0x16b427186270986 0x20406880d316de 0xaa403986070c0a 0x9c2d2875b0132)) (q (w 0x219443781c102aa 0x9c033808300d6 0x206046886280e7 0x9c040807310d9) (w 0x7a039c027012e 0x2fbc072820f008a 0x32dc484408389de 0x13cc01383c10216))))) (q (q (q (q (w 0x3dc2d2874910c6 0x1d9c36e81c502aa 0x321c071810d10ca 0x3dc086886510da) (w 0x2094033807301c6 0x388c01b4073907e 0x21e49c8862806f 0x6b2046c8e30241)) (q (w 0x149c3b288151216 0x2194046886710c6 0x9c04380f7021a 0x32c4039882500ce) (w 0xec6914087804e 0x198c3b08d4f077e 0xf433e8205044e 0x21c00d8ce90b9e))) (q (q (w 0x1cc013806f0c1a 0x27fc090401b80ce 0x36ec17186ac8077 0x18a201ec2c1057e) (w 0x1bdc01e808f00da 0x219c09f8c231b2e 0x4244bf81550076 0x1d943d386dd01ee)) (q (w 0xd9c3b380e30f5a 0x20942f485a3004e 0x21cc00d886f10c6 0x219200dc06700e6) (w 0x209400d803b868a 0x6e01388250102 0x2fbc0418015041d 0x3dc0aa88011bde)))) (q (q (q (w 0x9c071876514d2 0x19c03988630076 0x9c658801b104a 0x219c11682308037) (w 0x1e403d80370fd2 0x111c2d1802701c6 0x1cc0358865021a 0x6e00d882500ce)) (q (w 0x20fa01bc939004d 0x37e417e401b8036 0x4c3a5403b9272 0xf6211805e8027) (w 0x2b2a00dc0230035 0x6c078804f0032 0x18e4261836a809f 0xf2c358877d0b2a))) (q (q (w 0x58c0b3897f0b6e 0x2b43d6848d120e 0x218c658804f10ce 0x6c14c810d004e) (w 0x17e2d1883f0bd2 0x19e014809510d1 0x1d244318cb10255 0x13c013805f0b4a)) (q (w 0x43465880ac809f 0x9c00d8299107e 0x8c027801102aa 0x6423283e8809f) (w 0x128c006810080bf 0x75c5ae83bf00aa 0x6945658cad001e 0x13c02f841308ca)))))) (q (q (q (q (q (w 0x3600d8acb195a 0x75c690801b0e86 0x7a006c00d0036 0x18e200ac015008e) (w 0x7e2c8820f1bda 0x5400f8ec50039 0x75c5f7814305be 0xf0441f87ad12fe)) (q (w 0x5614c848d0b6e 0x1d8c0568c250a45 0x26c01c401d8b4a 0x55400a85a1049e) (w 0x4342db83c1003a 0x2b2c656804f107e 0x9c433848d034a 0x8c006801b0532))) (q (q (w 0x8c03387ac802b 0x56006801b002a 0x23740028c8d1a35 0x250c0274005849e) (w 0x7200ac0150036 0x4340aa85b70782 0x54027883f0022 0xa640068867091a)) (q (w 0xac41280230036 0x4620f8070801b 0x56006823b0221 0x14402681db03a1) (w 0x9a00dc00d0b36 0x17545b6401d84d6 0x7e53d828d15ae 0x3f401cc0090ecd)))) (q (q (q (w 0x209407e8036808f 0x6944008863107e 0x218c5948036809f 0x2094027879d107e) (w 0x93a01bc02b0046 0x2ddc1eb8b450252 0x166c59187cd00c6 0x13e0068023004e)) (q (w 0x5c10783e10195 0x13c02d803d00c6 0x1ada01ec00d0b36 0x118c4cf856f006a) (w 0x1ac01b4035801a 0x20fc023886a809f 0x8c01388251002 0xb44f84047801a))) (q (q (w 0xb600683bf179a 0x2004434820303f5 0x13c48d8865104a 0x38a02fc0370046) (w 0x9c02f882504ee 0xdc011804f1236 0x205403f886880bf 0x38c04581e100f6)) (q (w 0x2094400886f10ce 0x1d9c36e8023004e 0x13c432891b00be 0x3464434404f8046) (w 0x20044338a1701c6 0x219448d805f104a 0x8c013804f00d6 0x129c5334037806e))))) (q (q (q (q (w 0xde01b8046809f 0x2a023c00d1715 0xa7401b400b809e 0x2443b40378056) (w 0x9c00687671272 0x17e22d81b2809f 0x3c20f80110015 0xe4013400b801a)) (q (w 0x45c00f4011801a 0x342cd8023004e 0xbec02c8016803f 0x342cd84a713e6) (w 0x210405387fa802f 0x213c4a6884d1a4e 0xf0400e810d108e 0x2d14107824b116e))) (q (q (w 0x18c526805b005a 0x166c4128027007a 0x5e00b8865001a 0x9c5988161077d) (w 0x5c006859b009a 0x2f9a00bc023003e 0x2d6c5b280610c2a 0x7601b800d10e2)) (q (w 0x129c4eb80591699 0x22200fc00d006e 0x434412402d8776 0x209400b804e8073) (w 0x20fc00f88650072 0x17fc3d480428073 0x6140ef80330db2 0x35e40518825083e)))) (q (q (q (w 0x2194013802d11c2 0xe40068017003e 0x1fd408689148067 0x219401988331126) (w 0xb44708d79003e 0x9c01c800d002e 0x1c3c03a402d907e 0x2436b875d0f16)) (q (w 0x218c4358e170af6 0x43400680271962 0x209400f8865008e 0x20fc00b8023005a) (w 0x4b443940098046 0x2c4328869021a 0x2401c8825107e 0x4444440098046))) (q (q (w 0x5e08680108017 0x9a00fc83f10d6 0x13fc511402d8076 0x218c0168865021a) (w 0xf441f8825004e 0x74434886f10e6 0x21ac10d8056805b 0x3441f886910e6)) (q (w 0x7401680270bd2 0x44200ec02310de 0x12a016c00d007a 0x20fc2f480339962) (w 0x2400e802d10d6 0x5c4324039804e 0x20fc4358039006a 0x209400e8009005a)))))))) (q (q (q (q (q (w 0x20fc019886a8013 0x260118008802f 0x4443280f70ff1 0x20fc435801f002e) (w 0x6a00bc5e9004e 0x76c432801f007a 0x5a00dc009001a 0x24006801b00a2)) (q (w 0x512004c023104a 0x2a1200bc037001a 0x156466e817300ba 0x166c0048ba50032) (w 0x6e01e8015001a 0x83c00d817d10cd 0x16c4318cb110de 0x166c01e801500c6))) (q (q (w 0x2414c800d004e 0x32ac431401590d2 0x466d848307fe 0x9400c855900aa) (w 0xa6443484ff0052 0x345d2801710e6 0x1c2c33c40018012 0x1b740b181c88033)) (q (w 0x16ac03b878b00ca 0xd4c35a877f0b32 0xafc380401b86a2 0x170400c800d0036) (w 0x43427f80270436 0x16ac4b68a9e8037 0x1dfc6de8599091e 0xd4c00686b5040e)))) (q (q (q (w 0x9c10d801906a2 0xafc2574019821a 0x13fc2e0801b0032 0xc9c34a4019804e) (w 0x64433401b8c1a 0x21a400a886b0002 0x5c43982990bd2 0x2e94010801b10de)) (q (w 0x6412883f0012 0xa644318cb102f9 0x214000401590d2 0x641280090046) (w 0x42004c00d01b5 0x24435800d00fa 0x842ac8c128013 0x26004883e802f))) (q (q (w 0x1c3443282df0669 0xefc3e584c70e26 0x2444b2834f0baa 0xa840228be7088a) (w 0x4c32c867f041e 0x4e000800d006e 0x1964037867f041d 0xdc00685cf007e)) (q (w 0xc0da40138026 0x256c3238041000e 0x24009859d001a 0x1bc5b240038002) (w 0x1674001800d00a6 0x209441f80130002 0x1ac401826a8007 0x1e013800d094e))))) (q (q (w 0x32c4431805f04d5 0x1ac004c3670eda 0x734013800710ce 0x20fc001886910e6) (w 0x1f449b8c10800f 0x4e16f800d004e 0x218c0078b4d13ed 0x9c435821b0026)) (q (w 0x27cc00684a7006e 0x42ce800d00d2 0x4444b400f800e 0x434005810d0442) (w 0xc003800f10ca 0xb907e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1925278),(1,136901412765728),(2,41210936227063030651470699544855363631),(3,8523404668436505427999),(4,4178567603978243409050639890907167),(5,8265127733406434852895),(6,115),(8,463901000336662550),(10,4543769830270899000433759301672991),(11,136903895785586),(16,1548445),(17,183),(19,46),(20,1761313),(21,159),(23,1121523311345606770),(24,32342123337914710390685710),(27,152),(36,968387733029568626),(42,120960977617053),(50,4206091864026900660242),(53,15503909071),(73,1396214294466838550),(120,15100788769),(174,8892384612299075870834),(297,66526963638304),(332,704545),(435,413),(505,63473070155292609173970966),(595,120410953375858),(722,428),(807,124258908258418),(837,121504155836503),(862,3514655),(864,15101231311),(903,3449143),(917,15100805277),(923,396364600662482975),(924,25995004526041467670028294),(939,3449175),(982,420),(987,58830449360938),(996,3449191),(1082,26391433527334),(1091,211686776753012753),(1132,126458267320526),(1209,13208413754460270542886),(1226,32340684347767820887670790),(1336,113652751966364216383438932),(1359,12617969311018801094687),(1396,117110606110834),(1412,124259244089458),(1427,66526963761184),(1490,10604478497),(1541,205060126621702),(1582,9187496482084272898162),(1622,123155906691105),(1629,990912328974844018),(1660,16174973073),(1727,10551947463568558104593),(1888,15100747921)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568061 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x94c4b985090e71 0x124437842f164e 0x434084886502ba 0x4422387c901ee) (w 0x219c10d80090f5a 0x34434887310d6 0xc0038001004e 0x8c412883f0016)) (q (w 0xbc2ce8c5c8007 0x3400b802115d2 0x45d28029006e 0x86c04940078006) (w 0x262ce886b0c9e 0x2a7c241868b00a9 0x1c439886909fe 0xa6441f87ad0eae))) (q (q (w 0x302a005c003174a 0x16fc3db8a710816 0x84410c85bb132a 0x341b387c5004e) (w 0xafc12f8874801f 0x1644007833900ca 0x21b44378015000a 0x123c39b83c10e1e)) (q (w 0xd4c0058867090a 0x2a7c24183f306a2 0x21a427f87ad0eae 0x4340008027001a) (w 0x1c439883f0532 0x2ba467c40058006 0x2e940108cad000a 0x120c004800d0006)))) (q (q (q (w 0x21cc43484ff153e 0x1d5c387810d000e 0x20fc00080270f5a 0x209400680030532) (w 0x1ac65d40038046 0x1caa002c54d001a 0x2362003c03703fa 0x2600684a70d82)) (q (w 0x20fc3f4810d110d 0x9c002800b90ca 0x1600180371d82 0x1ac0ac803110c5) (w 0x2054005886700f6 0x4013886d0fd2 0xc00380371d82 0x2c0134005800a))) (q (q (w 0x20546bf88668017 0x2c58480090fd2 0x142ce85a50d7a 0x3b04000800d004e) (w 0x20940018007006e 0xac011800301e2 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  intro h32 h55 h59 h61 h95 h96 h97 h104 h108 h126
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u40 := (R u104 Z2011 104)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3925 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,Z821,Z1854,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z314,Z4128,Z314,Z314⟩,(R Z1074 u81 81),(R u104 Z2063 104),(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z522,(R Z1282 u81 81),Z2230,Z3543⟩,⟨Z656,(R u95 Z1474 95),Z2448,Z3784⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3964,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z941 u17 17),Z1893,Z2872⟩,⟨Z336,(R u82 Z1120 82),Z2096,(R u63 Z3270 63)⟩,⟨Z547,(R u82 Z1329 82),(R Z2300 u61 61),Z3596⟩,⟨Z681,(R u126 Z1545 126),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3816⟩⟩,⟨⟨⟨Z194,Z4038,Z194,Z194⟩,(R u18 Z983 18),(R u104 (R u98 Z1943 98) 104),Z2946⟩,⟨(R u104 Z392 104),Z1189,(R u34 Z2128 34),Z3341⟩,⟨Z584,(R u95 Z1372 95),Z2342,Z3680⟩,⟨Z735,Z1746,Z2652,Z3849⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4063,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1032,(R u104 Z2042 104),(R u126 Z2998 126)⟩,⟨(R u65 Z449 65),Z1236,Z2192,Z3471⟩,⟨Z630,Z1429,Z2370,Z3737⟩,⟨Z784,Z1791,Z2693,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3934,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z906 82),Z1868,(R (R Z2778 u50 50) u62 62)⟩,⟨⟨Z318,Z4135,Z318,Z318⟩,(R u18 Z1081 18),Z2070,(R u126 Z3220 126)⟩,⟨Z529,(R u18 Z1290 18),Z2235,Z3560⟩,⟨Z660,(R u95 Z1485 95),(R Z2459 u40 40),Z3791⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3970,(R u65 Z129 65),(R u65 Z129 65)⟩,Z961,(R Z1900 u97 97),(R (R Z2883 u40 40) u55 55)⟩,⟨Z343,Z1135,Z2103,Z3319⟩,⟨Z556,Z1341,Z2311,Z3613⟩,⟨Z703,(R u127 (R u95 Z1594 95) 127),(R (R Z2615 u55 55) u59 59),Z3829⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4044,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z999 82),Z1971,(R (R Z2960 u123 123) u125 125)⟩,⟨Z406,Z1212,(R u98 Z2151 98),Z3385⟩,⟨Z612,Z1381,Z2356,Z3686⟩,⟨(R Z750 u31 31),Z1763,Z2656,Z3861⟩⟩,⟨⟨⟨Z262,(R (R Z4070 u32 32) u96 96),Z262,Z262⟩,Z1043,(R u104 Z2046 104),(R Z3015 u114 114)⟩,⟨Z486,Z1247,Z2211,Z3493⟩,⟨Z634,(R Z1441 u96 96),Z2377,Z3747⟩,⟨Z792,(R Z1796 u97 97),Z2700,(R (R Z3903 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3940,(R u1 Z99 1),(R u1 Z99 1)⟩,Z917,(R Z1877 u33 33),Z2783⟩,⟨⟨Z323,Z4153,Z323,Z323⟩,(R u18 Z1094 18),Z2080,(R (R u126 (R Z3225 u125 125) 126) u128 128)⟩,⟨Z536,(R u18 Z1303 18),Z2242,Z3577⟩,⟨Z667,Z1506,Z2488,Z3799⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3976,(R Z165 u2 2),(R Z165 u2 2)⟩,(R Z967 u81 81),(R u34 Z1910 34),(R u104 Z2904 104)⟩,⟨Z349,(R (R Z1154 u31 31) u55 55),(R Z2112 u97 97),Z3325⟩,⟨Z560,Z1355,(R (R Z2325 u111 111) u125 125),Z3635⟩,⟨Z720,(R u127 (R u95 Z1599 95) 127),Z2623,Z3835⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4050 u32 32) u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1009 82),(R Z1984 u55 55),Z2965⟩,⟨(R u1 Z423 1),Z1224,(R u98 Z2163 98),Z3445⟩,⟨(R Z616 u108 108),Z1398,(R u126 Z2361 126),Z3706⟩,⟨(R u95 Z764 95),(R Z1768 u33 33),Z2679,Z3880⟩⟩,⟨⟨⟨Z281,(R (R Z4076 u32 32) u96 96),Z281,Z281⟩,Z1053,(R u104 Z2053 104),Z3088⟩,⟨(R Z506 u66 66),(R Z1259 u17 17),(R (R Z2220 u108 108) u123 123),Z3500⟩,⟨Z645,Z1447,(R u63 Z2392 63),Z3761⟩,⟨Z805,(R u34 Z1813 34),(R (R Z2722 u55 55) u61 61),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3951,(R u1 Z104 1),(R u1 Z104 1)⟩,Z934,Z1886,(R u126 Z2794 126)⟩,⟨⟨Z331,Z4158,Z331,Z331⟩,(R u82 Z1113 82),(R Z2089 u33 33),(R (R u126 Z3229 126) u128 128)⟩,⟨Z543,(R u82 Z1322 82),Z2285,Z3586⟩,⟨Z671,(R u126 Z1533 126),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3806⟩⟩,⟨⟨⟨Z186,(R (R Z4019 u32 32) u96 96),Z186,Z186⟩,(R u18 Z972 18),(R u98 Z1936 98),(R (R Z2933 u59 59) u61 61)⟩,⟨Z361,(R u95 Z1169 95),Z2117,Z3333⟩,⟨Z564,(R (R Z1367 u31 31) u59 59),Z2329,Z3644⟩,⟨Z724,(R u98 Z1735 98),(R (R Z2642 u119 119) u123 123),Z3841⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4056,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1021,(R (R Z2010 u111 111) u119 119),(R u126 Z2992 126)⟩,⟨(R u65 Z441 65),(R Z1232 u96 96),Z2174,Z3464⟩,⟨Z622,(R Z1420 u32 32),(R u126 Z2365 126),Z3721⟩,⟨Z778,Z1780,Z2683,Z3884⟩⟩,⟨⟨⟨Z300,Z4115,Z300,Z300⟩,Z1065,(R u104 Z2057 104),(R Z3096 u59 59)⟩,⟨Z513,Z1268,Z2226,Z3536⟩,⟨Z651,(R (R Z1469 u31 31) u61 61),(R u63 Z2399 63),Z3765⟩,⟨Z812,(R u104 (R u98 Z1837 98) 104),Z2736,Z3918⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3929,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z824 u96 96),Z1855,Z2753⟩,⟨⟨Z315,Z4129,Z315,Z315⟩,(R Z1075 u81 81),Z2064,(R (R Z3121 u108 108) u123 123)⟩,⟨Z524,(R Z1285 u81 81),Z2231,Z3547⟩,⟨Z657,(R u95 Z1475 95),(R Z2456 u40 40),Z3786⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3965,(R u65 Z126 65),(R u65 Z126 65)⟩,Z950,Z1894,(R (R Z2880 u40 40) u55 55)⟩,⟨Z340,Z1126,Z2097,(R u63 Z3272 63)⟩,⟨Z548,(R u82 Z1331 82),(R Z2302 u61 61),Z3598⟩,⟨Z687,(R u126 Z1546 126),Z2594,Z3817⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4039,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z985 18),(R u104 (R u98 Z1944 98) 104),Z2948⟩,⟨(R u104 Z398 104),Z1192,(R u34 Z2131 34),Z3352⟩,⟨Z592,(R u95 Z1373 95),Z2344,Z3682⟩,⟨(R Z747 u31 31),Z1751,Z2653,Z3854⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4067 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1037,(R u104 Z2043 104),(R u126 Z3003 126)⟩,⟨(R u65 Z450 65),Z1239,(R Z2193 u59 59),Z3488⟩,⟨Z631,Z1430,(R u126 Z2371 126),Z3739⟩,⟨Z786,Z1792,(R Z2696 u114 114),Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3935,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z907 82),Z1872,(R (R Z2779 u50 50) u62 62)⟩,⟨⟨Z319,Z4136,Z319,Z319⟩,(R u18 Z1083 18),Z2074,(R u126 Z3222 126)⟩,⟨Z530,(R u18 Z1293 18),Z2236,Z3572⟩,⟨Z663,(R u95 Z1487 95),(R Z2460 u40 40),Z3792⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3971,(R u65 Z130 65),(R u65 Z130 65)⟩,Z963,(R Z1901 u97 97),(R (R Z2884 u40 40) u55 55)⟩,⟨Z344,Z1141,Z2106,Z3321⟩,⟨Z557,Z1343,Z2320,Z3620⟩,⟨Z716,(R u127 (R u95 Z1595 95) 127),(R (R Z2616 u55 55) u59 59),Z3830⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4045,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1000 82),(R (R Z1979 u40 40) u55 55),(R (R Z2961 u123 123) u125 125)⟩,⟨(R u1 Z417 1),Z1214,(R u98 Z2152 98),Z3397⟩,⟨(R Z613 u108 108),(R u95 Z1384 95),Z2357,Z3688⟩,⟨(R u95 Z753 95),Z1764,Z2664,Z3866⟩⟩,⟨⟨⟨(R Z272 u2 2),(R (R Z4073 u32 32) u96 96),(R Z272 u2 2),(R Z272 u2 2)⟩,(R Z1044 u17 17),(R u104 Z2047 104),Z3071⟩,⟨Z489,Z1248,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3495⟩,⟨Z637,(R Z1442 u96 96),(R u63 Z2385 63),Z3756⟩,⟨Z795,Z1799,Z2706,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3945,(R u1 Z100 1),(R u1 Z100 1)⟩,Z922,Z1880,(R u126 Z2787 126)⟩,⟨⟨Z328,Z4154,Z328,Z328⟩,(R u82 Z1103 82),Z2083,(R (R u126 (R Z3226 u125 125) 126) u128 128)⟩,⟨Z539,(R u18 Z1306 18),Z2276,Z3578⟩,⟨Z668,Z1508,Z2499,Z3800⟩⟩,⟨⟨⟨Z172,Z3977,Z172,Z172⟩,(R Z969 u81 81),(R u34 Z1911 34),(R (R Z2907 u119 119) u128 128)⟩,⟨Z350,(R (R Z1155 u31 31) u55 55),(R Z2114 u97 97),Z3327⟩,⟨Z561,(R (R Z1363 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3639⟩,⟨Z721,(R (R u95 Z1600 95) u96 96),Z2630,Z3837⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4053,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1010 82),(R u104 Z1985 104),Z2969⟩,⟨(R u1 Z424 1),Z1227,(R Z2166 u108 108),Z3460⟩,⟨(R Z617 u108 108),Z1403,Z2362,Z3716⟩,⟨(R u95 Z767 95),(R Z1769 u33 33),Z2680,Z3881⟩⟩,⟨⟨⟨Z287,(R (R Z4077 u32 32) u96 96),Z287,Z287⟩,Z1057,(R u104 Z2054 104),(R Z3092 u59 59)⟩,⟨(R Z509 u66 66),(R Z1260 u17 17),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3505⟩,⟨Z646,Z1452,(R u63 Z2394 63),Z3762⟩,⟨Z807,(R u34 Z1814 34),(R (R Z2724 u55 55) u61 61),Z3913⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3952,(R u65 Z116 65),(R u65 Z116 65)⟩,Z935,Z1887,(R Z2802 u114 114)⟩,⟨⟨Z333,Z4160,Z333,Z333⟩,(R u82 Z1114 82),Z2091,(R u63 Z3235 63)⟩,⟨Z544,(R u82 Z1323 82),Z2294,Z3591⟩,⟨Z674,Z1534,Z2525,Z3808⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4025,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z973 18),(R u98 Z1937 98),(R (R Z2934 u59 59) u61 61)⟩,⟨(R Z377 u40 40),(R Z1178 u119 119),(R u34 Z2119 34),Z3335⟩,⟨Z565,(R u95 Z1368 95),Z2330,Z3651⟩,⟨Z725,(R u98 Z1736 98),(R (R Z2645 u119 119) u123 123),Z3842⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4059,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1023,(R u104 Z2039 104),Z2994⟩,⟨(R u65 Z443 65),(R Z1233 u96 96),Z2179,Z3465⟩,⟨Z624,Z1423,(R u126 Z2367 126),Z3722⟩,⟨Z779,Z1781,Z2690,Z3885⟩⟩,⟨⟨⟨Z308,Z4122,Z308,Z308⟩,Z1069,(R u104 Z2058 104),Z3112⟩,⟨Z517,Z1274,Z2227,Z3538⟩,⟨Z652,(R (R Z1470 u31 31) u61 61),(R u63 Z2401 63),Z3771⟩,⟨Z814,(R u104 (R u98 Z1838 98) 104),(R (R Z2747 u119 119) u125 125),Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3930,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z827 u96 96),Z1866,Z2756⟩,⟨⟨Z316,Z4130,Z316,Z316⟩,Z1076,Z2065,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z525,(R Z1286 u81 81),Z2232,Z3553⟩,⟨Z658,Z1479,(R Z2457 u40 40),Z3787⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3966 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,Z952,Z1898,(R Z2881 u55 55)⟩,⟨Z341,Z1129,Z2100,Z3317⟩,⟨Z551,(R u82 Z1332 82),Z2307,Z3601⟩,⟨Z700,(R Z1547 u96 96),Z2598,Z3823⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4040,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z997 82),(R u98 Z1948 98),Z2958⟩,⟨(R u104 Z399 104),(R Z1208 u32 32),(R u34 Z2134 34),Z3380⟩,⟨Z593,(R u95 Z1378 95),(R Z2354 u62 62),Z3683⟩,⟨(R Z748 u31 31),Z1752,Z2654,Z3858⟩⟩,⟨⟨⟨Z244,(R (R Z4068 u32 32) u96 96),Z244,Z244⟩,Z1038,(R u104 Z2044 104),(R u126 Z3004 126)⟩,⟨(R u65 Z452 65),Z1242,(R Z2195 u59 59),Z3489⟩,⟨Z632,Z1436,(R u126 Z2374 126),Z3741⟩,⟨Z788,(R Z1794 u97 97),(R Z2697 u114 114),Z3901⟩⟩⟩,⟨⟨⟨⟨Z88,Z3937,Z88,Z88⟩,(R u82 Z910 82),(R Z1874 u33 33),(R u126 Z2781 126)⟩,⟨⟨Z320,Z4137,Z320,Z320⟩,(R u18 Z1087 18),Z2076,(R u126 Z3223 126)⟩,⟨Z531,(R u18 Z1297 18),Z2240,Z3574⟩,⟨Z664,(R Z1498 u125 125),(R u104 Z2476 104),Z3793⟩⟩,⟨⟨⟨Z139,Z3972,Z139,Z139⟩,(R Z964 u81 81),(R Z1903 u97 97),(R u104 Z2897 104)⟩,⟨Z345,(R (R Z1151 u31 31) u55 55),Z2109,Z3323⟩,⟨Z558,Z1344,(R (R Z2323 u111 111) u125 125),Z3632⟩,⟨Z718,(R u127 (R u95 Z1597 95) 127),(R (R Z2619 u55 55) u59 59),Z3831⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4046,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1007 82),(R (R Z1982 u40 40) u55 55),(R Z2963 u125 125)⟩,⟨(R u1 Z420 1),Z1215,(R u98 Z2160 98),Z3399⟩,⟨(R Z614 u108 108),(R Z1391 u123 123),(R u126 Z2358 126),Z3697⟩,⟨(R u95 Z756 95),Z1765,(R Z2673 u50 50),Z3868⟩⟩,⟨⟨⟨Z275,(R (R Z4074 u32 32) u96 96),Z275,Z275⟩,(R Z1046 u17 17),(R u104 Z2051 104),Z3083⟩,⟨Z497,Z1251,(R (R Z2218 u108 108) u111 111),Z3496⟩,⟨Z638,(R Z1443 u96 96),(R u63 Z2388 63),Z3758⟩,⟨(R Z798 u32 32),(R u34 Z1801 34),Z2710,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R (R Z3946 u32 32) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,Z924,Z1881,(R u126 Z2788 126)⟩,⟨⟨Z329,Z4155,Z329,Z329⟩,(R u82 Z1107 82),(R Z2086 u33 33),(R (R u126 (R Z3227 u125 125) 126) u128 128)⟩,⟨Z541,(R u82 Z1316 82),Z2281,Z3579⟩,⟨Z669,(R (R Z1526 u32 32) u62 62),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3803⟩⟩,⟨⟨⟨Z184,Z3979,Z184,Z184⟩,Z970,(R u34 Z1922 34),Z2912⟩,⟨Z351,(R u95 Z1157 95),(R Z2115 u97 97),Z3328⟩,⟨Z562,(R (R Z1364 u31 31) u59 59),(R Z2327 u125 125),Z3641⟩,⟨Z722,(R u34 Z1719 34),Z2636,Z3839⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4054,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1011 82),(R u104 Z1988 104),(R (R Z2990 u50 50) u62 62)⟩,⟨(R u65 Z437 65),(R Z1229 u96 96),Z2170,Z3462⟩,⟨Z618,Z1404,(R u126 Z2363 126),Z3718⟩,⟨(R Z772 u111 111),Z1777,Z2681,Z3882⟩⟩,⟨⟨⟨Z288,Z4105,Z288,Z288⟩,Z1058,(R u104 Z2055 104),(R Z3093 u59 59)⟩,⟨(R Z510 u66 66),Z1265,(R (R Z2222 u111 111) u123 123),Z3521⟩,⟨Z648,Z1455,(R u63 Z2396 63),Z3763⟩,⟨Z808,(R u104 (R u98 Z1826 98) 104),(R (R Z2726 u55 55) u61 61),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3956,(R u65 Z117 65),(R u65 Z117 65)⟩,Z936,Z1888,Z2859⟩,⟨Z334,(R u82 Z1115 82),Z2093,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z545,(R u82 Z1325 82),(R Z2297 u61 61),Z3593⟩,⟨Z675,(R u126 Z1535 126),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3810⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4034,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z974 18),(R u98 Z1938 98),(R (R Z2935 u59 59) u61 61)⟩,⟨(R Z378 u40 40),Z1182,(R u34 Z2122 34),Z3337⟩,⟨Z571,Z1369,Z2331,Z3661⟩,⟨Z726,(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z3847⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4060,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1025,(R u104 Z2040 104),Z2995⟩,⟨(R u65 Z446 65),(R Z1234 u96 96),Z2185,Z3467⟩,⟨Z626,Z1424,Z2368,Z3724⟩,⟨Z781,Z1789,Z2691,Z3886⟩⟩,⟨⟨⟨Z309,Z4124,Z309,Z309⟩,(R Z1070 u81 81),(R u104 Z2059 104),(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z518,Z1277,Z2228,Z3540⟩,⟨Z653,(R (R Z1471 u31 31) u61 61),(R u63 Z2402 63),Z3773⟩,⟨Z816,(R u98 Z1841 98),(R (R Z2748 u119 119) u125 125),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1867,Z2757⟩,⟨⟨Z317,Z4131,Z317,Z317⟩,(R u18 Z1077 18),Z2067,(R (R Z3123 u108 108) u128 128)⟩,⟨Z528,Z1288,Z2233,Z3559⟩,⟨Z659,(R u95 Z1484 95),Z2458,Z3789⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3969,(R u65 Z128 65),(R u65 Z128 65)⟩,Z953,(R Z1899 u97 97),(R (R Z2882 u40 40) u55 55)⟩,⟨Z342,Z1132,Z2102,Z3318⟩,⟨Z554,(R u82 Z1334 82),Z2309,Z3603⟩,⟨Z702,(R u127 (R u95 Z1592 95) 127),Z2604,Z3826⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4041,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z998 82),Z1958,(R (R Z2959 u123 123) u125 125)⟩,⟨Z400,Z1211,(R u98 Z2148 98),Z3384⟩,⟨Z597,(R u95 Z1379 95),(R Z2355 u62 62),Z3684⟩,⟨(R Z749 u31 31),Z1754,Z2655,Z3860⟩⟩,⟨⟨⟨Z249,(R (R Z4069 u32 32) u96 96),Z249,Z249⟩,Z1039,(R u104 Z2045 104),(R u126 Z3010 126)⟩,⟨Z455,Z1245,(R Z2196 u59 59),Z3491⟩,⟨Z633,Z1440,(R u126 Z2375 126),Z3745⟩,⟨Z790,(R Z1795 u97 97),(R Z2699 u114 114),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3938,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1875 u33 33),Z2782⟩,⟨⟨Z322,Z4139,Z322,Z322⟩,(R u18 Z1089 18),Z2077,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨Z532,(R u18 Z1299 18),Z2241,Z3575⟩,⟨Z665,Z1500,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3794⟩⟩,⟨⟨⟨Z146,Z3975,Z146,Z146⟩,(R Z966 u81 81),Z1905,(R u104 Z2901 104)⟩,⟨Z347,(R (R Z1153 u31 31) u55 55),(R Z2111 u97 97),Z3324⟩,⟨Z559,Z1349,(R Z2324 u111 111),Z3633⟩,⟨Z719,(R u127 (R u95 Z1598 95) 127),(R (R Z2620 u55 55) u59 59),Z3832⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4048,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1008 82),(R (R Z1983 u40 40) u55 55),(R (R Z2964 u123 123) u125 125)⟩,⟨(R u1 Z421 1),Z1218,(R u98 Z2161 98),Z3427⟩,⟨(R Z615 u108 108),Z1394,Z2359,Z3703⟩,⟨(R u95 Z762 95),Z1766,Z2678,Z3875⟩⟩,⟨⟨⟨Z276,(R (R Z4075 u32 32) u96 96),Z276,Z276⟩,(R Z1048 u17 17),(R u104 Z2052 104),Z3087⟩,⟨Z498,Z1254,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3498⟩,⟨Z643,(R Z1445 u96 96),(R u63 Z2390 63),Z3760⟩,⟨Z804,(R u34 Z1802 34),(R (R Z2721 u55 55) u61 61),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3949,(R u1 Z102 1),(R u1 Z102 1)⟩,Z926,Z1882,(R u126 Z2793 126)⟩,⟨⟨Z330,Z4156,Z330,Z330⟩,(R u82 Z1109 82),(R Z2088 u33 33),(R u126 (R Z3228 u125 125) 126)⟩,⟨Z542,(R u82 Z1319 82),Z2283,Z3582⟩,⟨Z670,Z1532,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3805⟩⟩,⟨⟨⟨Z185,Z4017,Z185,Z185⟩,(R u18 Z971 18),(R u104 (R u98 Z1932 98) 104),Z2932⟩,⟨Z353,(R u95 Z1166 95),(R Z2116 u97 97),Z3331⟩,⟨Z563,(R (R Z1366 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3642⟩,⟨Z723,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R Z2641 u119 119) u123 123),Z3840⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4055,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1012 82),(R u104 Z1991 104),(R (R Z2991 u50 50) u62 62)⟩,⟨(R u65 Z440 65),(R Z1230 u96 96),Z2172,Z3463⟩,⟨Z621,(R Z1415 u32 32),Z2364,Z3719⟩,⟨Z777,Z1778,Z2682,Z3883⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4108,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1063,(R u104 Z2056 104),(R Z3094 u59 59)⟩,⟨Z512,Z1267,Z2224,Z3524⟩,⟨Z650,Z1464,(R u63 Z2398 63),Z3764⟩,⟨Z810,(R u98 Z1828 98),Z2732,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3959,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z940 u17 17),Z1892,Z2870⟩,⟨Z335,(R u82 Z1119 82),Z2094,(R u63 Z3269 63)⟩,⟨Z546,(R u82 Z1328 82),(R Z2299 u61 61),Z3594⟩,⟨Z680,(R u126 Z1536 126),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3813⟩⟩,⟨⟨⟨(R Z193 u66 66),(R (R Z4035 u32 32) u96 96),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u18 Z981 18),(R u104 (R u98 Z1942 98) 104),(R (R Z2938 u59 59) u61 61)⟩,⟨(R u104 Z386 104),Z1186,(R u34 Z2125 34),Z3339⟩,⟨Z574,Z1370,Z2333,Z3670⟩,⟨Z729,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2647,Z3848⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4061,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1027,(R u104 Z2041 104),(R u126 Z2997 126)⟩,⟨(R u65 Z447 65),Z1235,(R Z2191 u59 59),Z3469⟩,⟨Z628,Z1428,(R u126 Z2369 126),Z3735⟩,⟨Z782,Z1790,Z2692,Z3895⟩⟩,⟨⟨⟨Z310,Z4127,Z310,Z310⟩,(R Z1071 u81 81),(R u104 Z2060 104),(R (R Z3119 u123 123) u128 128)⟩,⟨Z519,Z1280,Z2229,Z3542⟩,⟨Z654,(R (R Z1473 u31 31) u61 61),Z2435,Z3774⟩,⟨Z818,Z1852,(R (R Z2750 u119 119) u125 125),Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
