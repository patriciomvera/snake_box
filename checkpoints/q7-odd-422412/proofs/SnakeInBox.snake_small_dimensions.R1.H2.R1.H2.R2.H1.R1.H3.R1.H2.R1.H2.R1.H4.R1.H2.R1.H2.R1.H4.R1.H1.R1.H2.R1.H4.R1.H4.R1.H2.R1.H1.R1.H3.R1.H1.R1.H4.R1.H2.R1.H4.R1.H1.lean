import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1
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
private def s2573322 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 101717107957927) (lf 129758144315562) (lf 17314234374)) (node (lf 100066162573463) (lf 127008023060679) (lf 3424567) (lf 100066162573463)) (node (lf 2214846489) (lf 114912858316945) (lf 3383707) (lf 2214846489)) (node (lf 12684992683) (lf 120960977551514) (lf 1523770) (lf 12684992683))) (node (node (lf 111062084173964) (lf 12416524441) (lf 1990771) (lf 111062084173964)) (node (lf 6789122479188201341064) (lf 15638143177) (lf 3162443) (lf 6789122479188201341064)) (node (lf 1417385) (lf 133055269994707) (lf 128652524994576) (lf 1417385)) (node (lf 11812593834) (lf 778327) (lf 1982578) (lf 11812593834))) (node (node (lf 97316510998665) (lf 12685107381) (lf 208914994659388) (lf 97316510998665)) (node (lf 120409073885339) (lf 15772278987) (lf 3408225) (lf 120409073885339)) (node (lf 126456052383911) (lf 16443416725) (lf 113260167282716) (lf 126456052383911)) (node (lf 63225610018867) (lf 1585317652275527712) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 117108525703317) (lf 1515681) (lf 3522841) (lf 117108525703317)) (node (lf 8117414157133615939724) (lf 5436465227) (lf 3375473) (lf 8117414157133615939724)) (node (lf 32438747504683) (lf 5973401685) (lf 100067235512366) (lf 32438747504683)) (node (lf 7852204085) (lf 127558852821158) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 13745036271623) (lf 101167352135846) (lf 7315742797) (lf 13745036271623)) (node (lf 1253401) (lf 126458200129735) (lf 3359035) (lf 1253401)) (node (lf 2214830097) (lf 114912656949392) (lf 3506559) (lf 2214830097)) (node (lf 12684992653) (lf 6241869853) (lf 128656685744206) (lf 12684992653))) (node (node (lf 13758603405) (lf 11584834534455804051498) (lf 134156727894226) (lf 13758603405)) (node (lf 7969822190145161560200) (lf 1663051) (lf 3162451) (lf 7969822190145161560200)) (node (lf 1368103) (lf 7852433491) (lf 86871619387416) (lf 1368103)) (node (lf 3288719405) (lf 6376087631) (lf 3288719405) (lf 3288719405))) (node (node (lf 936845489248239752) (lf 12684992669) (lf 3162371) (lf 936845489248239752)) (node (lf 14698373275) (lf 7315497035) (lf 3514795) (lf 14698373275)) (node (lf 7046897705) (lf 12617996333166656897046) (lf 128653330300956) (lf 7046897705)) (node (lf 11289920815357093109778) (lf 194621209395299) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 30238650343447) (lf 1679561) (lf 3440927) (lf 30238650343447)) (node (lf 18144022454295) (lf 114363102478534) (lf 3506545) (lf 18144022454295)) (node (lf 1342130966160048171) (lf 5973286937) (lf 102266795671606) (lf 1342130966160048171)) (node (lf 12148170901) (lf 7047274537) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 109962438246537) (lf 1515577) (lf 130307900154029) (lf 109962438246537)) (node (lf 101715094462613) (lf 5973352521) (lf 3350935) (lf 101715094462613)) (node (lf 10805829785) (lf 50033618214931) (lf 86871082516496) (lf 10805829785)) (node (lf 1433647) (lf 761885) (lf 128657222615126) (lf 1433647))) (node (node (lf 2080514055) (lf 103366643826858) (lf 2007157) (lf 2080514055)) (node (lf 50031738724379) (lf 120410416455883) (lf 3359063) (lf 50031738724379)) (node (lf 56628540137479) (lf 14564368595) (lf 117657945423896) (lf 56628540137479)) (node (lf 97318524526737) (lf 6375989279) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 3422740499) (lf 4228341791) (lf 3293443) (lf 3422740499)) (node (lf 103914386186389) (lf 14027432139) (lf 3342691) (lf 103914386186389)) (node (lf 15637749927) (lf 119311441748119) (lf 102265185058846) (lf 15637749927)) (node (lf 133603213631667) (lf 16242262243) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 47830836371475) (lf 1630279) (lf 3309861) (lf 47830836371475)) (node (lf 86441664369572614550798358) (lf 13893189830) (lf 3449251) (lf 86441664369572614550798358)) (node (lf 129205167038635) (lf 119311240331416) (lf 126456051843126) (lf 129205167038635)) (node (lf 16443187381) (lf 1925227) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 1663117) (lf 12416639145) (lf 7047094321) (lf 1663117)) (node (lf 119309428007063) (lf 13490512009) (lf 3293509) (lf 119309428007063)) (node (lf 10805813393) (lf 133605092925651) (lf 113259361976336) (lf 10805813393)) (node (lf 11142112670088899674150) (lf 121510666338460) (lf 133055537627226) (lf 11142112670088899674150))) (node (node (lf 3154370567) (lf 1548349) (lf 16443654356) (lf 3154370567)) (node (lf 10671595675) (lf 14698520779) (lf 3391835) (lf 10671595675)) (node (lf 127005875314855) (lf 14832836821) (lf 1245208) (lf 127005875314855)) (node (lf 11879653521) (lf 1585318752055656528) (lf 11879653521) (lf 11879653521))) (node (node (lf 5570453523) (lf 1548473) (lf 3514795) (lf 5570453523)) (node (lf 121508719730837) (lf 15906513101) (lf 3309929) (lf 121508719730837)) (node (lf 12416524425) (lf 118761685926038) (lf 126454441230366) (lf 12416524425)) (node (lf 133053390700723) (lf 1612345298024710182) (lf 133053390700723) (lf 133053390700723))) (node (node (lf 100615985504407) (lf 12027664488512367419398) (lf 3457327) (lf 100615985504407)) (node (lf 10738720918) (lf 5436465169) (lf 3391869) (lf 10738720918)) (node (lf 15772115115) (lf 12765570287955624935450) (lf 117660227125306) (lf 15772115115)) (node (lf 1499191) (lf 1630362445917274154) (lf 1499191) (lf 1499191))))) (node (node (node (node (lf 188423) (lf 101717107957911) (lf 129207784521898) (lf 188423)) (node (lf 117658348617879) (lf 127008023109831) (lf 3473719) (lf 117658348617879)) (node (lf 2214846481) (lf 114912858284177) (lf 3408255) (lf 2214846481)) (node (lf 15906218155) (lf 120410617757850) (lf 117661569302606) (lf 15906218155))) (node (node (lf 10537279629) (lf 1531963) (lf 1666395641519816754) (lf 10537279629)) (node (lf 7969714099905612644488) (lf 14564270217) (lf 3244363) (lf 7969714099905612644488)) (node (lf 1482921) (lf 133055538430163) (lf 133050571571216) (lf 1482921)) (node (lf 11812593830) (lf 778319) (lf 11812593830) (lf 11812593830))) (node (node (lf 114910844559497) (lf 12685107373) (lf 208914457788476) (lf 114910844559497)) (node (lf 12550660251) (lf 15772377291) (lf 3440993) (lf 12550660251)) (node (lf 126456052433063) (lf 1761367) (lf 117658213859356) (lf 126456052433063)) (node (lf 32439284424723) (lf 1859683) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 116560313417877) (lf 1450145) (lf 3490077) (lf 116560313417877)) (node (lf 8117414155484147122316) (lf 5436465223) (lf 3408241) (lf 8117414155484147122316)) (node (lf 58827026571307) (lf 5973401673) (lf 102266258800686) (lf 58827026571307)) (node (lf 7852236853) (lf 127558852591782) (lf 7852236853) (lf 7852236853)))) (node (node (node (lf 40133852274697) (lf 101167352135830) (lf 7315742765) (lf 40133852274697)) (node (lf 84628054252200188107210772) (lf 1646665) (lf 3391803) (lf 84628054252200188107210772)) (node (lf 2214797329) (lf 1728595) (lf 3539327) (lf 2214797329)) (node (lf 15906349229) (lf 6241869853) (lf 133054732320846) (lf 15906349229))) (node (node (lf 95118293082253) (lf 11584834534455804051482) (lf 134156727894194) (lf 95118293082253)) (node (lf 1269787) (lf 58829979639883) (lf 3277139) (lf 1269787)) (node (lf 30239724216359) (lf 6241853525) (lf 100065759117336) (lf 30239724216359)) (node (lf 3288719401) (lf 6376087583) (lf 3288719401) (lf 3288719401))) (node (node (lf 936845490254913676) (lf 851282596235411612) (lf 3187075) (lf 936845490254913676)) (node (lf 981886983952629915) (lf 6241787981) (lf 3539297) (lf 981886983952629915)) (node (lf 11879653543) (lf 12617996333166656798742) (lf 1277980) (lf 11879653543)) (node (lf 102816619602099) (lf 133606435250403) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 47830836387863) (lf 1745097) (lf 3490079) (lf 47830836387863)) (node (lf 2214846491) (lf 114363102478534) (lf 3424627) (lf 2214846491)) (node (lf 102816082665643) (lf 119311441764505) (lf 113261912113206) (lf 102816082665643)) (node (lf 16443154611) (lf 1621353597059530792) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 109962438312073) (lf 1405154423310975000) (lf 15906717900) (lf 109962438312073)) (node (lf 119307280507029) (lf 14027399367) (lf 3547567) (lf 119307280507029)) (node (lf 10805829777) (lf 63228026183699) (lf 95667175669776) (lf 10805829777)) (node (lf 3288719403) (lf 121510733455517) (lf 1753174) (lf 3288719403))) (node (node (lf 3154370577) (lf 103366643826842) (lf 7852679221) (lf 3154370577)) (node (lf 32437673615379) (lf 129206509478091) (lf 3424599) (lf 32437673615379)) (node (lf 10847144907794660253702) (lf 14832804051) (lf 119856968712216) (lf 10847144907794660253702)) (node (lf 11879702697) (lf 6376104025) (lf 11879702697) (lf 11879702697))) (node (node (lf 5570224147) (lf 4228309039) (lf 3326211) (lf 5570224147)) (node (lf 121506840682637) (lf 14832738507) (lf 3359079) (lf 121506840682637)) (node (lf 12416589993) (lf 119311441649815) (lf 113260301500446) (lf 12416589993)) (node (lf 102266796671155) (lf 1892455) (lf 102266796671155) (lf 102266796671155))) (node (node (lf 47832446984211) (lf 47834058006599) (lf 3309863) (lf 47832446984211)) (node (lf 88521357615255) (lf 1712209) (lf 3187075) (lf 88521357615255)) (node (lf 15772000427) (lf 1794139) (lf 128655075131446) (lf 15772000427)) (node (lf 16443220149) (lf 59930565173323) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 1400987) (lf 12416639129) (lf 202317388120144) (lf 1400987)) (node (lf 101715094446217) (lf 14564335817) (lf 3342661) (lf 101715094446217)) (node (lf 10805780625) (lf 133605361361107) (lf 117657408552976) (lf 10805780625)) (node (lf 97318524510375) (lf 121510666272924) (lf 1785946) (lf 97318524510375))) (node (node (lf 5301854215) (lf 4094124085) (lf 16443408564) (lf 5301854215)) (node (lf 102815008792731) (lf 15772262603) (lf 3490139) (lf 102815008792731)) (node (lf 127005875364007) (lf 16443449557) (lf 86871887822876) (lf 127005875364007)) (node (lf 797232803100295312) (lf 1585318752055656480) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 15944596496403) (lf 1548465) (lf 3547567) (lf 15944596496403)) (node (lf 6936696433977169445004) (lf 15906611405) (lf 3391851) (lf 6936696433977169445004)) (node (lf 15637749897) (lf 118761685827734) (lf 128653464518686) (lf 15637749897)) (node (lf 1482805) (lf 128108608643271) (lf 1482805) (lf 1482805))) (node (node (lf 118208171548823) (lf 12027736546106405347334) (lf 3522863) (lf 118208171548823)) (node (lf 10671571094) (lf 663629) (lf 3416479) (lf 10671571094)) (node (lf 4094009387) (lf 120960977617098) (lf 119859250413626) (lf 4094009387)) (node (lf 11437260579666835947542) (lf 1630361895557480490) (lf 11437260579666835947542) (lf 11437260579666835947542))))) (node (node (node (node (lf 319495) (lf 101717107859607) (lf 1941613) (lf 319495)) (node (lf 117659959230615) (lf 117661570236615) (lf 3522871) (lf 117659959230615)) (node (lf 18143888220177) (lf 114912791199888) (lf 3441023) (lf 18143888220177)) (node (lf 12685025453) (lf 1810525) (lf 119860592590926) (lf 12685025453))) (node (node (lf 11611021453) (lf 33539064422427) (lf 1666395090623021106) (lf 11611021453)) (node (lf 7969822190145161576596) (lf 15638012041) (lf 3342667) (lf 7969822190145161576596)) (node (lf 1482925) (lf 5973385299) (lf 1179664) (lf 1482925)) (node (lf 11745444006) (lf 778271) (lf 11745444006) (lf 11745444006))) (node (node (lf 792721505079361672) (lf 12685107357) (lf 778303) (lf 792721505079361672)) (node (lf 14698143899) (lf 1679437) (lf 3473761) (lf 14698143899)) (node (lf 1384489) (lf 48934106587159) (lf 119857237147676) (lf 1384489)) (node (lf 63225878470707) (lf 63229100089443) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 1237015) (lf 103366442483872) (lf 3359007) (lf 1237015)) (node (lf 8117414157133615890572) (lf 5302214727) (lf 3457393) (lf 8117414157133615890572)) (node (lf 58827831877675) (lf 5973401625) (lf 117659421818926) (lf 58827831877675)) (node (lf 12416622771) (lf 127008761233574) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 92919001391241) (lf 101167352037526) (lf 893005) (lf 92919001391241)) (node (lf 84628054252200188107210760) (lf 5436416071) (lf 3506491) (lf 84628054252200188107210760)) (node (lf 10805829789) (lf 50033618231379) (lf 83572547584016) (lf 10805829789)) (node (lf 15906218125) (lf 761941) (lf 1687630) (lf 15906218125))) (node (node (lf 112710479126669) (lf 11584834534455803985946) (lf 134156727763122) (lf 112710479126669)) (node (lf 32437673631771) (lf 1486237360290627659) (lf 3293523) (lf 32437673631771)) (node (lf 30239724199943) (lf 7852466261) (lf 102264782405656) (lf 30239724199943)) (node (lf 3288719377) (lf 6376054863) (lf 3288719377) (lf 3288719377))) (node (node (lf 7674638256168252833928) (lf 4228341815) (lf 3227907) (lf 7674638256168252833928)) (node (lf 85837127663781805736280084) (lf 5436448781) (lf 3162467) (lf 85837127663781805736280084)) (node (lf 12416524455) (lf 12617996332616565440534) (lf 95668115193886) (lf 12416524455)) (node (lf 133602945179827) (lf 15705358563) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 47832447000599) (lf 1745101) (lf 3522847) (lf 47832447000599)) (node (lf 2214846487) (lf 13960339658) (lf 3309941) (lf 2214846487)) (node (lf 11745468587) (lf 119311441666201) (lf 117659958689846) (lf 11745468587)) (node (lf 12685090997) (lf 15638249672) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 1269901) (lf 12416639157) (lf 15906717868) (lf 1269901)) (node (lf 101715094462601) (lf 14564270279) (lf 3178821) (lf 101715094462601)) (node (lf 88521223381137) (lf 12470404365078758055954) (lf 100065222246416) (lf 88521223381137)) (node (lf 4228259887) (lf 121510733389981) (lf 126458467762266) (lf 4228259887))) (node (node (lf 5301854225) (lf 103366643761306) (lf 1675403390463148084) (lf 5301854225)) (node (lf 50029859659795) (lf 13893214411) (lf 3490135) (lf 50029859659795)) (node (lf 100617059377319) (lf 16443416787) (lf 126454038577176) (lf 100617059377319)) (node (lf 11879702673) (lf 6241853473) (lf 11879702673) (lf 11879702673))) (node (node (lf 3422773267) (lf 4228309023) (lf 3449251) (lf 3422773267)) (node (lf 103914386137229) (lf 15906480331) (lf 3424615) (lf 103914386137229)) (node (lf 11879653513) (lf 118211661586583) (lf 117658348077086) (lf 11879653513)) (node (lf 133053122248883) (lf 1612345848116297766) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 30238650327047) (lf 56630687948871) (lf 3309867) (lf 30238650327047)) (node (lf 87971601793174) (lf 5436465229) (lf 3219847) (lf 87971601793174)) (node (lf 12550791339) (lf 12765570287955625001034) (lf 1490998) (lf 12550791339)) (node (lf 16443154581) (lf 1630362445917470794) (lf 16443154581) (lf 16443154581)))) (node (node (node (lf 1663131) (lf 101717107875993) (lf 202317387923504) (lf 1663131)) (node (lf 119309428007061) (lf 15638077641) (lf 3211591) (lf 119309428007061)) (node (lf 725166411895472272) (lf 133605361377491) (lf 119856431841296) (lf 725166411895472272)) (node (lf 96768768688294) (lf 121510263619740) (lf 1884262) (lf 96768768688294))) (node (node (lf 5301985311) (lf 4094124077) (lf 208914994790492) (lf 5301985311)) (node (lf 12550643867) (lf 129207314800843) (lf 3318163) (lf 12550643867)) (node (lf 100067236446375) (lf 16443482325) (lf 100066027552796) (lf 100067236446375)) (node (lf 1466419) (lf 1585318752055590944) (lf 1466419) (lf 1466419))) (node (node (lf 46731190542357) (lf 1548449) (lf 3383707) (lf 46731190542357)) (node (lf 8117288054694580748428) (lf 8707854109071898132620) (lf 3457387) (lf 8117288054694580748428)) (node (lf 8560118009301034123400) (lf 118211594469526) (lf 133051511095326) (lf 8560118009301034123400)) (node (lf 3825639475) (lf 127008828350631) (lf 3825639475) (lf 3825639475))) (node (node (lf 118209782161559) (lf 118211393167559) (lf 3309875) (lf 118209782161559)) (node (lf 1318945) (lf 663625) (lf 3506557) (lf 1318945)) (node (lf 4094042157) (lf 990912328639266970) (lf 126456320278586) (lf 4094042157)) (node (lf 11437260579666835849238) (lf 129758144512202) (lf 11437260579666835849238) (lf 11437260579666835849238))))) (node (node (node (node (lf 581639) (lf 100617327796375) (lf 893035) (lf 581639)) (node (lf 117659959279767) (lf 126457663258823) (lf 3309881) (lf 117659959279767)) (node (lf 2214830105) (lf 114912791167120) (lf 3473791) (lf 2214830105)) (node (lf 15906250925) (lf 761947) (lf 126457662455886) (lf 15906250925))) (node (node (lf 11611119757) (lf 32439015923739) (lf 133605898215603) (lf 11611119757)) (node (lf 7969822190145161576584) (lf 8560262142083443769480) (lf 3359055) (lf 7969822190145161576584)) (node (lf 12081004712) (lf 6241820755) (lf 85772107743256) (lf 12081004712)) (node (lf 1450033) (lf 6376087639) (lf 1450033) (lf 1450033))) (node (node (lf 936836693155217544) (lf 12685058205) (lf 25636356158) (lf 936836693155217544)) (node (lf 120409073901723) (lf 5436448843) (lf 3490145) (lf 120409073901723)) (node (lf 3825541159) (lf 103366625961301253300994070) (lf 126454307012636) (lf 3825541159)) (node (lf 63225610002451) (lf 194621209362531) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 47830433718291) (lf 178126521466952) (lf 3408159) (lf 47830433718291)) (node (lf 1302559) (lf 12322848423588720623686) (lf 3482023) (lf 1302559)) (node (lf 58827831894059) (lf 5973385241) (lf 1425454) (lf 58827831894059)) (node (lf 12685058227) (lf 7047274569) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 110511187435657) (lf 100617260679318) (lf 892973) (lf 110511187435657)) (node (lf 84122774184073) (lf 5973286983) (lf 3522875) (lf 84122774184073)) (node (lf 88521357598865) (lf 63228026216531) (lf 85771570872336) (lf 88521357598865)) (node (lf 8707709976289488486540) (lf 761933) (lf 119861129461846) (lf 8707709976289488486540))) (node (node (lf 918828892453732493) (lf 11584834533905444192282) (lf 133605831098546) (lf 918828892453732493)) (node (lf 50029859676187) (lf 1486246156383649867) (lf 3342675) (lf 50029859676187)) (node (lf 56628540203047) (lf 7852433429) (lf 113259898847256) (lf 56628540203047)) (node (lf 11879702701) (lf 6376054815) (lf 11879702701) (lf 11879702701))) (node (node (lf 1543675923) (lf 4228341807) (lf 3260675) (lf 1543675923)) (node (lf 85837127663781805736280076) (lf 7315628109) (lf 3309923) (lf 85837127663781805736280076)) (node (lf 11342766217) (lf 119311441748167) (lf 100066161770526) (lf 11342766217)) (node (lf 133603213615283) (lf 16242229475) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 30238650327059) (lf 14228750536) (lf 3178789) (lf 30238650327059)) (node (lf 2080595991) (lf 13960339654) (lf 3252619) (lf 2080595991)) (node (lf 12550774955) (lf 119311374647496) (lf 119858981978166) (lf 12550774955)) (node (lf 12416622741) (lf 15638003880) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 1400973) (lf 101717107974297) (lf 15906472108) (lf 1400973)) (node (lf 119307280507017) (lf 15638012103) (lf 3195205) (lf 119307280507017)) (node (lf 10805813401) (lf 12470512453668838203410) (lf 102264245534736) (lf 10805813401)) (node (lf 3154468903) (lf 121510666338508) (lf 128657491050586) (lf 3154468903))) (node (node (lf 5301985297) (lf 102816283967642) (lf 134706483601589) (lf 5301985297)) (node (lf 50031738740763) (lf 129207314784459) (lf 3359067) (lf 50031738740763)) (node (lf 127005338443943) (lf 14295916693) (lf 128653061865496) (lf 127005338443943)) (node (lf 11879686289) (lf 5973352481) (lf 11879686289) (lf 11879686289))) (node (node (lf 5570256915) (lf 4228243487) (lf 3482023) (lf 5570256915)) (node (lf 121506572181645) (lf 14832771277) (lf 3457383) (lf 121506572181645)) (node (lf 15637815465) (lf 118761685926086) (lf 119857371365406) (lf 15637815465)) (node (lf 133053390684339) (lf 1612345848116068390) (lf 133053390684339) (lf 133053390684339))) (node (node (lf 47832447049751) (lf 56630687883271) (lf 3359023) (lf 47832447049751)) (node (lf 10738720922) (lf 663631) (lf 3375485) (lf 10738720922)) (node (lf 15772016811) (lf 12765570287955625000986) (lf 113262180548666) (lf 15772016811)) (node (lf 9002857885867424759956) (lf 1630362445917470762) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 1663147) (lf 12416622745) (lf 202317119488048) (lf 1663147)) (node (lf 119309428007049) (lf 14027399305) (lf 3342663) (lf 119309428007049)) (node (lf 160532187676712) (lf 119861130461395) (lf 126453501706256) (lf 160532187676712)) (node (lf 96768768688294) (lf 778331) (lf 1917034) (lf 96768768688294))) (node (node (lf 1216014783430656006) (lf 4094124061) (lf 208914994790460) (lf 1216014783430656006)) (node (lf 14698127515) (lf 14698537163) (lf 3375457) (lf 14698127515)) (node (lf 126455515512999) (lf 14832803989) (lf 102265050841116) (lf 126455515512999)) (node (lf 32439284441139) (lf 1585318751787155488) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 99516339658901) (lf 1515697) (lf 3244303) (lf 99516339658901)) (node (lf 8117414157133615939732) (lf 1695823) (lf 3285391) (lf 8117414157133615939732)) (node (lf 1400875) (lf 1777753) (lf 1294366) (lf 1400875)) (node (lf 4094074931) (lf 127558852821190) (lf 4094074931) (lf 4094074931))) (node (node (lf 118209782210711) (lf 127007486189767) (lf 3359031) (lf 118209782210711)) (node (lf 2214846493) (lf 663569) (lf 3359103) (lf 2214846493)) (node (lf 11879686315) (lf 120960977617050) (lf 128655343566906) (lf 11879686315)) (node (lf 11437260579116744491030) (lf 129758144512170) (lf 11437260579116744491030) (lf 11437260579116744491030))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9ba2d1c31d06ad 0xbcc17645a58536 0xbc414982ec8b4f 0x16ae13883568b53) (w 0x134a2d6c0330a3d 0x140423244d38a02 0x16be18082ec88cb 0xf7a2d8c29b06e1)) (q (w 0xdb413745b38796 0x11de280847686db 0x15f22dac4f10985 0x12fa2dbc595016e) (w 0x13fc22345b988ca 0x140425f445d88ba 0x12fc28084fe8b77 0x16fe1df85bd888e))) (q (q (w 0x12fc244c5010911 0x126425e84708b83 0x135a2e1c267023e 0x171e1ec85c588ae) (w 0xbc22e4c2bd06f5 0x5441f745cb86aa 0x173e18e837a8b9b 0xbbc2e8c2d10b49)) (q (w 0x175616882ee8ba7 0x175e27f850109c1 0x1766180830304dd 0xa222edc2dd04dd) (w 0x11b22eec2f10b52 0x4bc0cc446d88b6 0x17860e882308bbf 0x11642f1c509088d)))) (q (q (q (w 0x9c417745e588d6 0x17a6032820a8bcf 0x17ae17f810b077d 0x163a2f6c5d905d1) (w 0xbc22f7c39f0742 0xa0c2ca45d38ba6 0x1fc07d45f18b1e 0xd6419d84288be7)) (q (w 0x7c421d45f58632 0xa4c14d835a83e3 0x17e60f281d28bef 0x49a2fdc13b07c1) (w 0x13ec26045fd843e 0x1ec07c45ff89f2 0x180e26484c68c03 0xef222ac4550901))) (q (q (w 0x9342a844818b72 0x12de28084b68c0b 0x11642464607897e 0x182e27d848a8c13) (w 0x13da304c6090975 0xa0c174460d896e 0x141628284468c1f 0xdb22fec2210bf9)) (q (w 0x44407b436d86d6 0x11de23b84f68c23 0x160a2b2c3a10ac9 0x1552309c553075e) (w 0xeb630983b1075a 0x12ca1d8c50108fd 0x11a6234847f89e2 0x141a258c5010961))))) (q (q (q (q (w 0x11e6223847909ce 0x68223dc45b08f5 0x12c425f461382da 0x13e230bc34b0c2b) (w 0x1164235461989f6 0x11ae06180f688b3 0x8c230dc49504cd 0x15e230ec2330036)) (q (w 0x30c07d45798742 0x188603f80f88c3f 0xffa2ffc5ff0781 0x4ec0d146238796) (w 0x189e1d083bc8c4b 0x129e25f8501094d 0xbba25cc4fb0971 0x9f417745018506))) (q (q (w 0x153412885628c53 0x95c12785508ac7 0xafc1bd45638ac6 0x18b609d81a48c57) (w 0x18a317c3c50ab5 0x5d40d0406383d2 0x4d40d981a28c63 0x142626485088c67)) (q (w 0xbc414d82d10611 0x115c272429b85de 0x6040c5840089cb 0x18de16c84168c6b) (w 0x18e6135826d0611 0x18ee11f81670459 0x112275c4f109d5 0x4bc2ca463d802e)))) (q (q (q (w 0x7b4119463f8ade 0xec427b464183ca 0x190e0b581a08763 0x11bc322c4f30891) (w 0x58c323c11f0002 0x112c224800082c7 0x112e08680f68893 0x110c271c61909c5)) (q (w 0x16040b385668c93 0x19361d1858a8c97 0x1632327c3a30ad5 0x31c1bf46518746) (w 0xe7c1d185848ca7 0x116e22d848e8cab 0x13da247c12f07b1 0x115c24146578912))) (q (q (w 0x120e16082f088af 0x6c32cc01d0805 0x19761d085828cb7 0x197e1d185ef057a) (w 0x1986094815f0349 0x1972331c01b01ed 0x139c26e465d8746 0x6040c281a089bb)) (q (w 0x6160a581a08303 0x136a22bc45709ad 0x6e402244d789f6 0x139e22d822889b7) (w 0x1282254c4f30951 0x101c22144a189e6 0x199e18e83828ccb 0x1352334c4070839)))))) (q (q (q (q (q (w 0xa0c17844d589e2 0x19ae33181a089e3 0xd64336c33904dd 0x682337c2d70bee) (w 0xa8c13746718036 0x7417646738676 0x19de0bb81a48ceb 0x99c00086450929)) (q (w 0x16c0058009092b 0x414045808d00ba 0x6fc0e186468013 0x16e0f9843a8017) (w 0x176013824901b5 0x8da045c0c501ed 0x90c11a408d83a2 0x19161d18588820b))) (q (q (w 0xe6a33cc2950509 0xefa1ccc39904da 0x74178439b85fe 0x13a626484e88cf7) (w 0x10a233ec31d06b1 0xc6c1bf867f867a 0x1a0e15e82e88d03 0x1a162b080330a29)) (q (w 0xdfa343c1b50341 0xf3a344c38305a6 0x16f41dd468b87ba 0x1a3e25c85028d1b) (w 0xdea348c44706ea 0xfd2349c37f003a 0xa6400943f5880e 0xefa0acc1590d2b)))) (q (q (q (w 0x3c234bc34b0c2a 0xde234cc0b704a2 0x8c234dc2ab015e 0x3c234ec1eb03e6) (w 0xd7234fc251015a 0xe1c1bc46a18506 0x6160c281a48d47 0xbb2352c503088d)) (q (w 0x181c1dd46a78552 0x124425246a986ee 0x1aae00082af08a6 0x131a356c10f01f1) (w 0x742ee44e989d2 0x1ac60e8842a8d5f 0x106e1f382fd0835 0xb9a356c07b0d59))) (q (q (w 0xeea173c3bf094e 0x232253c4b30b6a 0x44c07a408d82f2 0x111c28484b481eb) (w 0x179434c44b38696 0x16d61c8868c8a13 0x140a2f2c3870d19 0x10f422384f909f6)) (q (w 0x126e24d826689f3 0x1582281c4f7087d 0x141c223456184aa 0x13fc2dd83b88a0f) (w 0x12d626484b489ff 0x12ce03b82550965 0x111c117845b0a15 0x1ace07e80f68b77))))) (q (q (q (q (w 0x142c242c4930909 0xba235ac44703f6 0x110a35bc27105e6 0x131e26384c909fa) (w 0x3e227ec23f0455 0x60c20b46b98226 0x1af624281fe8d77 0x10ea35fc28706ad)) (q (w 0x1b06214842f03d6 0x4fa361c13f0411 0x1b02362c2090246 0x181c1de46c78796) (w 0x1b2e03b80f08d93 0xd222ebc5d7088d 0x822261c4c308fe 0xa141ef46cd8432))) (q (q (w 0xf7c2e683e48d9f 0x122c27d86a48b9b 0xbb227dc22d0917 0xbcc35346d18582) (w 0x1b4e05b83788d4f 0xdea24cc49904cd 0xf0c21442b7856e 0x13fe27f84468dab)) (q (w 0xe0a25dc4c90975 0x1dc0fd46d78192 0xffc00f83fc8db3 0x1b7603c80f88db7) (w 0x1532245c48b0455 0x1a3c1bb45618ac2 0xa0c1ab468f888e 0xff400f86228dbf)))) (q (q (q (w 0xcf402d46238796 0x1a661d586988dc3 0x1b2a351c39f0d45 0xe8434b46cb84aa) (w 0xb9e1d182e68d2f 0x1aa22f2c39f0bc9 0x114400046a9873e 0x114e229800088a3)) (q (w 0x2226c44d0001 0x11bc08f4001889e 0x47e238811e889f 0x111a133c49704cd) (w 0x132423144478a16 0x1186249846088c7 0x99a237c4f30999 0x13bc226426789ea))) (q (q (w 0x626f8000889b 0x1142238c4bd0959 0x12f424c4451897a 0x114e24884528927) (w 0x18ea248c3af0d95 0xebc2594497849e 0x126605884fc875f 0x1072256c2b505d9)) (q (w 0x114423e44b38bae 0x12f605580f688fb 0x10ba264c3330cfd 0x141a266c42b066a) (w 0x18341bc44df89ba 0x8fc1c580b10886 0x13ce05c80f689df 0x1b5227ac38b0d35))))))) (q (q (q (q (q (q (w 0x10ec21644fd8616 0x175e22984ae8a17 0x12ca306c30b0859 0xc2c1bf44b3880e) (w 0x3c231dc3490156 0x100a33fc5e308b2 0x1b2e1fe869b8d76 0x13622f4c1bd0bd1)) (q (w 0x179c1a544d98926 0x10342e145e788fe 0x127c13d440d881e 0xaf4365427b88a6) (w 0x170e1858358881f 0xe2e057838b06ed 0x13fa348c2ab0d21 0xc8c1ab44ff85ee))) (q (q (w 0x1b561e583fc8d97 0x1b8e05f82c30701 0x572372c247024d 0x10c421546e7801a) (w 0xf9414b83e08dd3 0x130e26183ba8dd7 0x1b1621d81f10d89 0x1bb611a81e703a9)) (q (w 0x120407846ef846e 0x1bc605e82348903 0x5c411a46f382f2 0xa0436546f58486) (w 0x1942e146f784d6 0x1be60e882088b87 0x9ba374c3c30dd1 0x1aea1c9c3950726)))) (q (q (q (w 0xe561fe840305b6 0xfaa35dc5bd0779 0x62402543eb89b2 0x8fc26383bc8313) (w 0x4f41f044c78722 0x8340f281d689b3 0xcc42e841e5841e 0xce416b85a4841f)) (q (w 0x1746190837a8b4b 0x8c237dc00d014d 0x9ba37ec1d102e2 0xac02246ff85ae) (w 0x1c0e0e886c28e03 0x1742237c46f089d 0x103e207839504da 0xf7a2e8c2bd05d9))) (q (q (w 0xaa417847058506 0xcf419a85c88e0f 0x1c2617986ba866b 0x1072207c2bd081d) (w 0xe4c1c0470b89d2 0x10cc0e084228e1b 0x10ce16084f08383 0x100c0c186370ba1)) (q (w 0xafc17443fd87fa 0x99e133849c85d3 0x10d224ec2bd0b4d 0x19b2249c49309da) (w 0xcb424942d385a6 0xbcc36841e383c6 0x110c0f1843c865b 0x124e15985ae83c7))))) (q (q (q (q (w 0xbc42d3c01d01ed 0x1c3e0f381d28b5f 0xbb2388c67501ed 0xa842e64713857e) (w 0xb64137471587be 0xba614182e88e2f 0xd5a38cc30f0691 0x1c2c1cd471b84fa)) (q (w 0x2c41bb439b85fe 0x1c761e584028e17 0x19a238fc23f0885 0x5e411b4721835a) (w 0x1c9605984528e47 0x8da393c0b508a1 0x10a2394c23503ce 0x692395c33b0662))) (q (q (w 0x5dc396c1850282 0x1cc60e782308e5f 0x1a6a399c2490dc9 0xfd234dc6d50796) (w 0x2c424b44fd89fa 0x1cde13f826e8e6b 0x199239cc1090a75 0x195e11f84970cae)) (q (w 0x199239dc12907c9 0xc222ffc2ff0bfe 0xd3c2e9473d85ae 0x8fc1c885fe869f) (w 0x1cfe16c86d08bff 0x157a22bc45707b1 0x98c0d14741874a 0x1d1613181a08e87)))) (q (q (q (w 0xe0c1c083330dfd 0x1bfe17882ed0526 0x10bc21481eb03a5 0x1d2600d872c8e8f) (w 0x1d2e07c801b0e89 0x83e177820f06b5 0x1cb23a6c0b90895 0x6c178874f8506)) (q (w 0x1d4e07b801d0ea3 0x19543aac08b0e81 0xd6414a82868eaf 0xc74217428786ba) (w 0x10a40f5842e8eb3 0x5ec32341eb863a 0x7ac0e9842e8c8f 0x138c332475b863a))) (q (q (w 0x1d0e3a1875689c7 0x1d7632a80c50e81 0xe8c08685ff0a81 0xf741e645ff81fa) (w 0x19923afc75b0b46 0x71411f81ff0762 0x1d7c086864d0a82 0x14642ff835f0766)) (q (w 0x19541d08583088a 0x1d0c09481f90eae 0x1d743a080fb00ca 0x44c32283a30aee) (w 0xba1d8c7410eae 0x8416d818701a6 0x5dc20081a10702 0x195408983b10586)))))) (q (q (q (q (q (w 0x863a0875d0eae 0x840ba825d0469 0x17ca010c7570eba 0x1d04010864f0eba) (w 0x861d083a30b06 0x84017c2bf0dfd 0x3ea069c741018a 0x7fa1d8c7410e96)) (q (w 0x16640e283c508ae 0xf3409181d3085e 0x17c414183550282 0x7c2cb82f104e2) (w 0x6842bd812902ee 0x111413186310346 0xec403f856f00ca 0xe7c06983a10b1e))) (q (q (w 0x1fc3a987410042 0x84069858f0762 0x863a083a1073e 0xf7c1f281510279) (w 0x4f612f804481a7 0xf920a0c39f0b35 0x9c41ec43b18506 0xf7e3aa81408767)) (q (w 0x82a22bc28301a5 0x4fc091814d03ae 0x3140a0414d83ca 0x13a41e041e58e82) (w 0xe4432b43c18cd2 0x163e202840089d3 0x1cf2133c26704f1 0x44c17882ed04fa)))) (q (q (q (w 0x7941ef82bf0702 0x6620a0c1410e82 0xafc27841e588f6 0x13c410786a08b33) (w 0xcc41a7420f8506 0x5060a08650869f 0x15922f8c5f70c51 0x1bfa010c1410042)) (q (w 0x31c32e85658cbe 0x17fe0a085ef0e82 0x1b5c19083330701 0x8e427186688c8b) (w 0xccc19081d10466 0xafc36b8381070a 0x97411944e3818e 0xbfc27180848c9b))) (q (q (w 0xf7c08881130a36 0xe842ff85910cba 0x17bc3a080c701f6 0x44c28d44e38282) (w 0x8fc32445ff835a 0xe041c284070cd2 0x15e42f7865d057e 0x150c01085ff09c6)) (q (w 0x44c28d82ff021a 0x1d040a083a107be 0x842b285908043 0x5041d085ef0cba) (w 0x5043a085ef018a 0x50619983208043 0x9340df823b0451 0xffc16a84028643))))) (q (q (q (q (w 0xdc01e851085ab 0x154c01985188743 0x138e02483df8742 0x159612b82530a9d) (w 0x15022bcc02d0099 0x16462bb8553015a 0x111a2f7c3df0acd 0x1b241bc44e789ce)) (q (w 0x11d22ffc4450712 0x6bc093447588a2 0x18142a746498366 0x193e18786a88c0b) (w 0x194612a82510ad1 0x49a2b0c5650ac1 0x194430245658c26 0x10ac26681f08c0b))) (q (q (w 0x19560c082348ca3 0xc7a32ec6eb0509 0x5ac32a465f8666 0x4ec17682868cab) (w 0xe2429f474180fe 0x1d4e26883c68e87 0x8ca354c3870d51 0x1512320c64103aa)) (q (w 0x16123aac3870722 0x1c623abc51d006e 0xf142b844a7894e 0x144c12985148ebb) (w 0x1d7e203839a8a27 0x1d862af82550ae9 0x10c4306476388d6 0x1d9604083588c1b)))) (q (q (q (w 0xc1a321c1870c85 0xef2182c30504d2 0x3c051430785ee 0x1da615583788ecf) (w 0xfda3b5c2a107dd 0xe1c2ab476d82ce 0xacc39f86d48edf 0x62c071853a8567)) (q (w 0x101420b84ef031a 0xacc160869a81c7 0xc7e161831e8567 0x1b021d0c0490741) (w 0xf2c1358281063e 0x190c0e884d8863f 0x49c1f780e30aa2 0x9bc26684c907fe))) (q (q (w 0x105a071c3cb05aa 0x10dc1a080e30242 0x7414283190852 0x9bc16185570752) (w 0x7c1ff82d5063e 0xacc2a983cb0552 0xc7e136869a81c7 0x13640e686510415)) (q (w 0xe821a0c12307de 0x4e41f0815702b6 0x10ec093842b03a6 0xb6436083550682) (w 0xa142a6831f04de 0x154c0bb8179002e 0x100c36a81830566 0x1220adc3cb01c6)))))))) (q (q (q (q (q (q (q (w 0x11e40cc83df034e 0x5e400b854d0ac6 0x38c201815f02ee 0xacc1d682990526) (w 0x56c37581290502 0x9a434d40e38796 0xf940a8801f07de 0x56e07185b30796)) (q (w 0xa1621584cd0875 0x49409d864303a5 0x100c16084e28527 0xa4c2a683cb02b6) (w 0xa74152843b0856 0xf940a883ef04d6 0x61c09280e30b66 0xffc16a8417031a))) (q (q (w 0x141a071c3cb02b6 0xfba0adc3c50b8e 0x9342ba418d853a 0xa961b285388527) (w 0x1b2438542b38b26 0x11142a5838905fe 0x14bc1b2858285b3 0xd5c14b86be863f)) (q (w 0x75e0eb82088683 0xacc03f874b0be5 0x159c14982510abe 0x44436e4357849e) (w 0x9341ab85750743 0x682126c2510abe 0x30c2f9435782ee 0xde43038626875b)))) (q (q (q (w 0xbc417782a905e6 0x9d434b4437874e 0xe141bf875488f3 0x9ce13983ea899b) (w 0x1b4a1f5c05f0151 0xe9c38c44d98756 0xe2e1d5838a874f 0x9ca1d5c3a909e9)) (q (w 0xe8c183427384ea 0xe8e1d184fe860f 0xdfa277c3a90d21 0x2c432744f5870a) (w 0xf141ea44ff849a 0x158e15e86fe8a9b 0x16ce28782f90a81 0x8642e3c215024d))) (q (q (w 0x189e06280fa8c0f 0x1772321c1e70415 0xe2427f464f803e 0xf8437583ee89ff) (w 0x1a4600f82ec87c3 0x19ac364c2510abd 0x1b7600f81a08da7 0xbdc17f851905da)) (q (w 0xbcc36981130dd7 0x16a42f982888e33 0x68400f801b05e2 0xa2614981a30276) (w 0x1cfe18582d90b35 0x1fc14385f3018a 0x68c09d85930a4a 0x44c08680fd0526))))) (q (q (q (q (w 0x166a3a5c2890da6 0x11e427f80650c4e 0x9342ce858d0b42 0x3f43a582930276) (w 0x1b4c14487190346 0xf241f984c689ff 0x114426984cf07b2 0xc1738067097e)) (q (w 0x163413a8479077e 0x934222859d0a72 0xa4c0d1813b0252 0x1c64369811101fa) (w 0x19e27f84210512 0x1fc143831d0e7d 0x13fc14985930a4a 0x3f408681130512))) (q (q (w 0xa4c0d1813b0da6 0x1b4c086854b00ce 0x93c2b382510abe 0x93e127856680cf) (w 0x98c28887110a31 0x93c0338251036a 0x94617982ff05ee 0xa2633b81cd07a1)) (q (w 0xb561ff82d5082d 0x54e0a981af0b8d 0xa4a173c65d07c9 0x54e127806702a6) (w 0x3da1f9c2c10bb9 0x19c36480c504c6 0xe6c2c7859e88f3 0x7408587550782)))) (q (q (q (w 0x111407b80b90036 0x11e412881a7049a 0x93c03381b50a4a 0x1b2414980790a72) (w 0x16340a482728173 0x139421b8009083e 0x131413882c908c2 0x2c41c485ff0996)) (q (w 0xc342f586970736 0x3f408682d90a96 0x166c29c85930172 0x19403c807f0a4a) (w 0x69c149824d088a 0x19c0da86c904a2 0x16c2004c479049e 0xaa43a083590c72))) (q (q (w 0xc3c05885ff0b26 0x44416c854b0616 0x83412880fd021a 0x11e42cd81b50a4a) (w 0x49c0e685a10d92 0x19c12781b3035e 0x54c14980090416 0x2600486c901f2)) (q (w 0x1872033c633024d 0x1f410540b98482 0xa1409c83cc82a7 0x93e0e886f9049b) (w 0x946381814b0df1 0x10a20e5c1cb024d 0x9542af4273863a 0xb6631b86d08527)))))) (q (q (q (q (q (w 0x72a186c2c30dad 0x12a1cdc1b70372 0xa54336443785e6 0xffa222c35906ba) (w 0x14421ffc2d5030e 0x55c1f04461835a 0x11e618584f482af 0x1102269c13905cd)) (q (w 0x12ec27b83770c1a 0x156a27ac5e308ba 0x7ea071c55d01c6 0x7c33341fb838a) (w 0x18a413744ff8036 0x171e10c81268abb 0x17ae2c3812f0ad5 0x15a22ffc0ad0a89))) (q (q (w 0x17fa306c00904a6 0xdc2c545ff816e 0x1a429845238a46 0x59c2b9453180ee) (w 0x41c286458b8ad2 0x2dc29d41098212 0x2bc29f40b18162 0x14ac035856c8c4f)) (q (w 0x794223452b8a62 0x1494019855e83cb 0x1a24222837e8a63 0xa842d1456d863a) (w 0xafc1a04297852e 0xb4c26485a307b6 0x1a24333829704de 0x141a14bc31d06fe)))) (q (q (q (w 0x191c0cc42a18012 0xd06108826485a7 0x7fa1bfc0090915 0xffc0d043db8386) (w 0x51c0f0811e8917 0x18a619d843883c3 0x1db2319c2570abd 0x8040cf4647880e)) (q (w 0x5bc2f042018462 0x4a41f045e18486 0x1a26010845c8cbb 0xe361c7838d0935) (w 0x1a7234bc2c30805 0x1ac40e8828502f2 0x1b2626783c68d3b 0x18942fd813b02ad))) (q (q (w 0x17ee11c826482af 0xef2369c4dd07ed 0xaf41fe46d7870e 0xfbe1f786ce87fb) (w 0xa8205dc0bb0895 0x1b5a225c4070da6 0xa4424a46cf85fe 0xb34197804f0006)) (q (w 0x3c41dd83bd0882 0x180c27b80cf019a 0x1234244846308b2 0x8fc05683910456) (w 0x1202027c3a50012 0xe9400480b7070e 0x33e1c4870a819b 0xbb2166c2ff0839))))) (q (q (q (q (w 0x160a197c5a90e7a 0x3bc0ff4463807a 0x1db4374843e8913 0x11260598448887f) (w 0x8f4096812b089e 0x16ec11483210912 0x24223845b090a 0x240b384e68257)) (q (w 0x123601c84508643 0x47a273c52b0aa9 0xdc28d411f891a 0x10022aac5830a37) (w 0x8a22c1c17f030e 0xf1422546d782ce 0x17a62f4867e8dd3 0xfea388c3850d19))) (q (q (w 0x1c661e286a509ae 0x7b60f381ed0411 0x1bc20e4c47d0391 0xbe42c6447d82ea) (w 0x56c2cf46f1877a 0x1540e4473d84ea 0x7261c3844080ab 0x123a208c4110801)) (q (w 0x1bc4292444184ea 0x1cfe1c8854a8de3 0xbdc28c47418de2 0xbfc35d451985fe) (w 0x1dc601985248e97 0xd0c295806d0a51 0x12ec1a2837680db 0xb1c01c8494868b)))) (q (q (q (w 0xddc1bc8313064a 0x1aec34684b90522 0x168405783890d4a 0xd1433f42c78a96) (w 0x1672189c68d0bc6 0x14721a2c5a10e7a 0x2dc189473d870e 0x1dce019873c8627)) (q (w 0x1dd62bb803d0aa1 0x12023bbc13903ad 0x3c023477985e6 0x166c1c383128ef7) (w 0x1dfe01180448efb 0x1bea325c64b0b3d 0x7340a9421d843a 0x17c05246fb842e))) (q (q (w 0x85e10e8127042e 0x8ca10ec1c506fd 0x101c2c44781839e 0x71418784248f07) (w 0x1e1e1c385968f0b 0xc3c1d380e906ed 0x1e260bf812681d3 0xf7a1a2c3450b19)) (q (w 0x3fc29f478b8372 0x1536097854c8f1b 0x1e3e07f81030a1d 0x166a0f9c1f30855) (w 0x16042cf854b0e6a 0x6260c4824a8857 0x1cd609181250375 0x1ce63c787390a21))))))) (q (q (q (q (q (q (w 0x1e463b1860d0acd 0x149a3c9c0ff0d3d 0x14ea3cac10101fe 0x1e563ca8529020e) (w 0x16023cbc03d0b19 0x1e6e2cd8799816e 0x424293810b0a1d 0x1c740c186d48213)) (q (w 0x1b561c885408307 0x1612378c3870de1 0xbdc2c6471d807a 0x42c294479d877a) (w 0x40428645298206 0x75a294c5290a22 0x1e0c22141ed83da 0x4640db82648887))) (q (q (w 0x19fc23f863a8f3f 0x141231dc06b0a0a 0x179e2df82f30bce 0x1cf43c381ad0ebd) (w 0xf42c8867e8ebf 0xe1431d47878c66 0x18ee1b281010d1a 0x1bf234ec3cb0d39)) (q (w 0x18cc31d46fd8486 0x4042f2871c8c77 0x18cc31d85e706ca 0x1ae03583650202) (w 0xe041c184270729 0x48c3bb83ce872b 0x17d410387588c77 0xc741e583e10d8e)))) (q (q (q (w 0x3c42dc879c8d8f 0x16e61bd80ab070a 0xa1c03282c3072a 0x164c18e86c70d86) (w 0x644080806b0c66 0x16e62dc8382872b 0xf7c08c83390739 0x19cc1ef85b1008e)) (q (w 0xae400c833b0d26 0x1941ee85b90b46 0x82c104842f085a 0x16421cec31d0c66) (w 0xe4c23680f1007a 0xf8c3ce82810996 0x15b414b8385040e 0x18cc2dc801d0d26))) (q (q (w 0x1cac3604281863a 0x83433e835d07ba 0xc741ce828100ca 0x9ac19d86be8503) (w 0xa041e682730d82 0x1ac1ca8593063a 0x1a4a14bc0890202 0x11121cac1f1067a)) (q (w 0x541bd818f05b6 0x80c2b684ff003a 0xc741ca842d024e 0x8542c9825f04b2) (w 0x16e214bc06b052e 0x1b040328681003a 0xe760358462872b 0x4841e584ff05a9))))) (q (q (q (q (w 0x19416185b8888b 0x111618e8445050e 0xa041e68395050d 0x8641ce831d088a) (w 0x4040448633052e 0x1943bc86748503 0xa5e055813f041a 0x19d20f8c33503e1)) (q (w 0x7c421682030cde 0x199c3638385052e 0x7c618e82bd0b92 0xf3436084c90c55) (w 0xc740f88599052f 0xcd631b840083e3 0xaf433384ff0cea 0x7c40908599052e))) (q (q (w 0x6441408593063a 0x7c603581010c66 0xa062c080cd0b35 0x10aa14bc6f10b35) (w 0x1e7a1cac4670c16 0xd541f2439d8492 0x1d7c1dd442b884e 0x16043c9854a888b)) (q (w 0x6341774395872a 0x119e14183e308c7 0xc64216833b0dbd 0xbbc168830304de) (w 0x1b7a19dc28309e2 0x81c21583e30ed6 0x11219dc2830676 0x4c0db818f04ba)))) (q (q (q (w 0x6418181270826 0xbbc16082d1003e 0x1c24024418f85e2 0x6dc1ce80250eaa) (w 0x7340c78695024e 0x6443b8833b0d86 0x1e5c2c981010112 0xb46319806b03e2)) (q (w 0x109c181c71506b5 0x4fc1f1c6a10506 0x164c168820b041a 0xb463cb806b0322) (w 0x4c0ac82a306b5 0x564012804882b3 0x1b442d483088827 0xf3416081730822))) (q (q (w 0x1a54022417388ce 0x171c0b9818f004a 0x22410182050ca2 0x5ce12f8261042a) (w 0x49c0ac80250089 0x97c0b987710112 0xb4410a859304c2 0x145a0acc79700d6)) (q (w 0x3c4019851d016e 0x18e41aa850a82e7 0x63e16086d105e2 0xa02101c7550d75) (w 0x194368820585e6 0xa063cb81f10202 0xdc436d842706b1 0x9f436886390c6e)))))) (q (q (q (q (q (w 0x46410142d18906 0xbcc31b84010c7a 0x52c16082d10da2 0xa04105820d029e) (w 0x1e5c0f881010112 0x164c0ac82190242 0x1b32101c06b0c66 0x12a126c123049a)) (q (w 0xe5408c8023040a 0x40403287710372 0x7c60ac820303e2 0x9bc102c3010959) (w 0x17c41e687710bea 0x80c12681f107c6 0x1ac3cb81590b26 0x1140c7851882b3))) (q (q (w 0x32400a87550902 0x53c12e82450156 0x94430e808d0246 0x1942c9869d0d86) (w 0x1bf430386f90416 0x1784093418f83a2 0x93a0f8c1d10172 0x63c05c81f10432)) (q (w 0x18cc0c8815903a2 0x195a05cc06b0202 0x1c120acc391015a 0xdf20c7c28308c6) (w 0x13c2a54203817e 0x1dcc1dd404f8b02 0xefc17b86d4849f 0xa0c18142518776)))) (q (q (q (w 0x1cfc371859a8503 0x1632168c385070e 0x1632180c03d0866 0x1bda0c7c03d031e) (w 0x1c542e6818d05d2 0x63a0c6c2830e0a 0x126a0c7c30107a2 0x1c9417d82fd06ce)) (q (w 0x12fc1de868d0072 0x160422e82d10cfe 0x1ba2174c6330202 0x16842ce859f0c96) (w 0x63c17482fd8b02 0x164c05c819100ca 0x2dc354418f80d6 0xcc42d886830b36))) (q (q (w 0x1a84141830b06b6 0x404044803d0b1a 0xd6c141879685d3 0x63c2c082e906be) (w 0x1e5a174c06b0b26 0x2e417483d10502 0xba60c7806b0b26 0x63c05c81910299)) (q (w 0x48c3bb414d85d2 0x18dc36884e2831f 0xbf416a86db002e 0x63c0eb814f0296) (w 0x48c09082190c76 0x53605c8191029a 0x164c0c6843307a1 0xba605c806b0f2e))))) (q (q (q (q (w 0x5c637a81710cb1 0x19fc055816f0469 0x832121c24300ca 0x1b0c0e58243027e) (w 0xbfc20985248603 0x49c12185bf05e6 0x164c180821504be 0x224319819105d2)) (q (w 0x90e0a6806b0202 0xc06122811904c9 0x6e418085bd04a1 0x183a181c63307be) (w 0xf441608179066a 0x86418143318762 0xc0e080814d0486 0xd540dc83010999))) (q (q (w 0x2ac01982ef0a4a 0x16fc346867f05e6 0x1221bec21900ca 0xcc17685250032) (w 0x53c0a585bf05e6 0x164c181837d041a 0x40431982430432 0xd6a0a5c14d00d6)) (q (w 0xbec13342438506 0x65c0c983d9083a 0x99e1e2840707ee 0x167c0b8817905a9) (w 0x1174270803904ce 0x141426a86a509ae 0x16742d0879705be 0x18cc1748171879e)))) (q (q (q (w 0xda41b3814d0172 0x1632133c06b0296 0x4e4159803d0662 0x5e420142e98242) (w 0x99c17481708607 0x5340a5836706d2 0x1ac04486330172 0xd7414a837080d7)) (q (w 0x1d0c2bd408986b2 0xf1c0d4846e8173 0x1ae035855e8297 0x53619d83e30415) (w 0x19e20b8c39b0c39 0x1ac29c426786a6 0xba611c8320852b 0xcc608b873304c9))) (q (q (w 0x1b4413486fb07dd 0xf2c31b8417024e 0xd9e2f383de8677 0x91c011871101c9) (w 0xda6093811b00be 0xdf62cf81590a95 0xe5631985e70f0d 0x7342c9820b00ca)) (q (w 0x18cc1b481270df6 0x16fa1b4c771052a 0x6dc0128633086e 0xa543b8811b06d2) (w 0x62c0c38264804b 0x62e1e586db0676 0x112c0f283c30cb9 0xcc40d3833b82ce))))))))) (q (q (q (q (q (q (q (q (w 0x18cc3c785210a2e 0xda607e818b0206 0xe140cc84770879 0x7dc07281290862) (w 0x91c01181a70412 0xcc420381cd00be 0x644325859f024e 0x104e0c583ef873a)) (q (w 0xcec22581ab0295 0x59c21083d303b6 0x135c0de843e8297 0x1174352832109ee) (w 0x49c0db82650472 0x152429f84070296 0x3fc0c583690826 0xa54319802501fa))) (q (q (w 0x1b6c16c84d2804b 0xd9a0a5c1210796 0x45c3bf42d98c66 0xda6125826486cf) (w 0x340dc83670236 0x194090812305b2 0x11ba16cc07d0b26 0xc841e3823d0476)) (q (w 0x148428b81670896 0x114011824a847b 0x8f400681b904ca 0x52c16c80fd0206) (w 0x834104807d037a 0x48c09081450272 0xf4c2108295004a 0x1464341824e804b)))) (q (q (q (w 0x11742df84bf05e6 0x5fc0eb83ff0d16 0x5160c881bb0e6a 0x2ac05080650cfd) (w 0x10607280df0082 0xe14020805f024d 0x9940a2839d0d1a 0x63c3998117031e)) (q (w 0x18cc03580250a72 0xaa43078592828b 0x17442cd84d901d2 0xee41d182f30b1a) (w 0x12fc25a84bb05a2 0x16042d0845d0bc6 0x3a60128633028a 0x18cc39c873f0d19))) (q (q (w 0x12fc2e88250828b 0xbcc346875508ba 0x8f607486330b7e 0x8f4125c0ff0a95) (w 0xe542c940e981d2 0x79c321815300ca 0x69c32581e4847b 0xf84094819104ca)) (q (w 0x1ccc08b818f07a2 0x1ac0128539031e 0x14fa127c0e90c66 0x9461c885490676) (w 0x69c132823d0311 0x1a342df82f304a2 0x93c0a2811b031e 0x1ac012853901d2))))) (q (q (q (q (w 0x96127824b0c66 0x4e40a5807d0419 0xe4c3be40e98316 0x1f42c98041001e) (w 0x49c10b805f07d6 0xe7439982650b02 0x3e08b80e9031e 0x6c00e858f0839)) (q (w 0x117401180db09c2 0x49c007805f076e 0xe743998265034e 0x45c074818f0ee2) (w 0x1d2c292400f86be 0x2b42f440418e7e 0x3a62c0854b009e 0xd64052833700c5))) (q (q (w 0x3a2031c07d02a6 0xa54007854b01fe 0x1e5a007c0250c66 0x943b882b3029a) (w 0x9940de82e8804b 0x46401281b9049a 0x14b429b81590a96 0x96035800f0ee2)) (q (w 0x136a03ec11b07dd 0x46c011807d001a 0x3a61be858080fb 0x18cc3b8802500fa) (w 0x69c1324025801e 0x192c09381e5048e 0x6441ce83e10252 0x3a408d83d1031e)))) (q (q (q (w 0x3c01287710a72 0x1492007c06b0c66 0x5fc1ff40258206 0x1f639982650376) (w 0x1b0c074c1cd024d 0x340dc877e828b 0x6441ce811b028a 0x152c07f804e828b)) (q (w 0x4840dc8368809f 0x6f4027414b8246 0x6440a2814b0d86 0x1dc414a811b001e) (w 0x4fe09f81d6809f 0xb5400b801b01b5 0xb520a2c24700be 0x4fc00681b90c7a))) (q (q (w 0xf3c08d839d028a 0x1dd42c8822e828b 0x18dc22d86d1007a 0xffc36d844702be) (w 0x6f409281e704ca 0x5140a586c3027e 0xa5408d804f079e 0x1dc400786330322)) (q (w 0x4fc0c882fc827f 0x3e2af804f001e 0x1ac007821b0a71 0x163401a8524801f) (w 0x1a7c34c8544809f 0x1be409c81f0827f 0x52e20384f8828b 0x1874132839b0ee1)))))) (q (q (q (q (q (w 0x53610d8245022e 0x166c17987130b19 0x1cfc16386bb060e 0x51422e84bf029a) (w 0xa5410d800f0c66 0x32427a859a828b 0x23416882390156 0x744381824d0c3a)) (q (w 0x1284156408d8436 0xd841e2861b07ea 0x18c20785930b3e 0xd7c14882fb0b1a) (w 0x1aec183859b0236 0x1cfc16380410d1a 0x1a9425f84d7029a 0x2341e785a108ba))) (q (q (w 0xa5410d81450b3a 0x18e00786330322 0x149412281710601 0x40c29c821b0a96) (w 0x3c035806301fe 0x18e0e8861c801f 0x1ae0b780bd0209 0x23622e84bf0e81)) (q (w 0x16fc0a2c2ff0a49 0x91408b8264829b 0x5c612286f282b3 0x157a0bfc2cd0a49) (w 0xacc346400f801e 0xe442d941898eaa 0x63e34685bf0317 0x117425f81090e81)))) (q (q (q (w 0x75e17f850e8377 0x79e17982ef0a31 0x7c62df85b503ad 0x85e29383650a85) (w 0x8be08482b303e1 0x8f628787210a91 0x166c06786090931 0x93e0048580849b)) (q (w 0x7c20ebc1d70479 0x198c16a423d8212 0x1f6086807d0242 0x1d52128c74d001d) (w 0x63e0c7868d07fa 0x17cc093801d0305 0x82c10681cd0272 0xf2c0c7413980fe))) (q (q (w 0x42400781390566 0x18e4368413984a2 0x22603f82870112 0x9320c1c2510479) (w 0x82c33e830b037a 0x1604159807f0112 0x4e40c1835f0a96 0x1462044c251001e)) (q (w 0x6242df82f30e26 0x2ac2b641398212 0x126411586d70b2e 0x6f42c081d7047e) (w 0x1314272845b0416 0xf8c28c83bf0996 0x3c09c807f0416 0x4e604482510212))))) (q (q (q (q (w 0x166c14b85c10931 0x82c33e81bd07c6 0x152c2c082b300fe 0x424007813906be) (w 0x1824385413984a2 0x16042a5859b0932 0x6f4185831d0eaa 0x1fc2fa820b0d82)) (q (w 0x22409c822f079a 0x226127800f04a2 0x1b6c28c8405098d 0x8341ad83dd0506) (w 0x152c2c082b300fe 0x42400781f106be 0xa040dd413984a2 0xf4411e82b300fe))) (q (q (w 0x22400782510272 0x3c03e82fc8273 0x2240c88139079e 0x1f4084804080fb) (w 0x44c2794041849e 0x226007804100fb 0x14e434681070a95 0x22c12787550566)) (q (w 0x44c04486210226 0x3c1d08041001e 0x7c2044c2610083 0x42415985810012) (w 0x1884020821b04a2 0x4a044c089001e 0x4e022804b053e 0x3dc00a8607036e)))) (q (q (q (w 0x44c02082190436 0x49a020c00f0112 0xdc2c64089836e 0x129c2aa41398a4a) (w 0x146a0c1c7570a46 0xefc25f84b10692 0x133436a818b0616 0x63e0d886128313)) (q (w 0x8aa036c1f900d9 0x2411641b18012 0x75e00482288377 0x1b3a067c39f019d) (w 0x242dd41f1873e 0x86e1d28480841b 0x1222114c00909f5 0x240fd422b84ae))) (q (q (w 0x8b612a86d883f7 0xeea117c3a90ed1 0x193211ec3bf0316 0x9840e8820b01e6) (w 0x93615f864481e7 0xdc0ca83c10a41 0x7c11a82390886 0x23428c81890c8a)) (q (w 0x130430c804101e6 0x44c08882b3047a 0x3c03280fd021a 0x9c430b8444811b) (w 0x81c17383e5049a 0x5e407d83d100ca 0x164c12e8233046a 0x444159811301fa))))))) (q (q (q (q (q (q (w 0x626007804101e6 0x60a046c24d0119 0x23403287550c9e 0x44c12e823502f2) (w 0x44415980fd021a 0x3c02080f30312 0x104061800f01f6 0x11ac007408d801e)) (q (w 0x3a046c08d0082 0x3e0468041075a 0x19a020c3450b25 0x147a033c2470492) (w 0x127c13c408d835a 0xde4383857681e7 0x14fc05c80af0756 0x5440c641838af6))) (q (q (w 0x6c20c4c7050762 0x75a0c6c23f015a 0x159a0cac23902be 0x5d43a241ad801e) (w 0x99211ec46b040f 0x96c318424d87fe 0x9560da863084a3 0x66e104819b0461)) (q (w 0x964100816b024d 0x5ae10a825f0432 0x6bc0d981cb0335 0x6b4103825104ca) (w 0x5fa0b5c1ad02d6 0xffa0cdc59f080e 0x13940cd41cb82ee 0x72c0cdc24f0a0e)))) (q (q (q (w 0x6d40b583cf034e 0x5ac0cd41cb835a 0x66e0d681b5034e 0x3a60d981af01d1) (w 0x1e603c84f30211 0x37c084c01501c9 0xee41c280790e72 0x10b40f381f50b7e)) (q (w 0xd241a5830b04e2 0x1942f184b50c06 0x107c1f4840c80f3 0x13941b0836302fe) (w 0x2417f82a100f2 0x76c2ce85810a4a 0x164c074820b024e 0x6bc13181a702d6))) (q (q (w 0x72c0d681b3036a 0xbcc368851880f3 0x2416886ba82ff 0xcd436841db8b02) (w 0x14a40ed41e78582 0x1884074815302fe 0x6d40e5819b00f2 0x1e60b581ad04c6)) (q (w 0x1aec15981170e7d 0x93c29282ff029a 0x1684374859e81d3 0x16042ce81a102be) (w 0x1e40d6814d86ae 0xbcc375417f82d6 0x68c09a85648337 0x5fc03c81ad039a))))) (q (q (q (q (w 0x3f40b580e88397 0x199a074c07904ca 0x1d6405f83cd0586 0x16042af80cd0b36) (w 0x54c03f811d0336 0x72c105806501d2 0x99407e81ad02d6 0x49a03fc17f00f2)) (q (w 0x20a066c1cd031e 0x4d4066820b0236 0x5fc03f81130346 0x20e0d6807904ca) (w 0x242af81830afd 0x1e7425f84b708ba 0x1d54217835505e2 0x5dc27f801f079a))) (q (q (w 0x33410580830342 0x46408981a3026a 0x99407e817f00fe 0x1e60b581ad00f2) (w 0xbfc35d80670e7d 0x5ac2c085250012 0x1cca033c1ad00f2 0x19c39c81a3026a)) (q (w 0x1e412d825d0cd6 0x193c0204067835a 0x160400483570342 0x96c0b581ed0252) (w 0x7ca020c1ad00f2 0xd5c09383cd039a 0x1040d18135031e 0x19c0d6807904b6)))) (q (q (q (w 0x96c0b5814c8083 0x49a03fc1ad00f2 0x68400b80130df6 0x68c09a807f031e) (w 0x1e412d825d0082 0x1922009c067035a 0x55c10486250512 0x4e00981ad0276)) (q (w 0x854093825f0c25 0x4e00981ad0432 0x100417681870c6d 0x1060bb82c10342) (w 0xe0418583850985 0x5dc34b40678706 0x1fe08a80da80f3 0x122a041c3890a8d))) (q (q (w 0x13241cb40cd82ee 0x1b603684e681d3 0x15cc29e84970ad1 0x4d60ba872c823b) (w 0x155c2a984ef0ab5 0x8405b83768277 0x8bc1128664829b 0x137425d84f707f2)) (q (w 0x2415085e308ba 0xe5a0a9c021080e 0x3a20abc26904d6 0x3a631183cb05b6) (w 0x16342cf82ab02a5 0x157a0a9c59b070a 0x5341bb816b897a 0x3f401086bf0616)))))) (q (q (q (q (q (w 0x12e4301858d060e 0x241c286a50bc6 0x840a980e902ae 0x241d140e98b36) (w 0xe14074835f0b1a 0x54e277859e81d3 0xfaa0bfc2f70aa5 0x1b120c1c1d30bf2)) (q (w 0x13f20c3c6b103a2 0x52c27784d70862 0x63e01082ab0d4a 0x66e28f812f0a29) (w 0xfda0d6c0210d75 0x63a0e5c5890f06 0x15dc2bf85670c1a 0x736122847c831f))) (q (q (w 0x3c0c741d18b02 0x72a007c0210ace 0x5620c7c02109be 0x1d940e5c2210f16) (w 0x72c1b841db8ace 0x8cc21381db0672 0x1c9a0e5c567048a 0x133c1bb822b025a)) (q (w 0x14141e384b908aa 0x154c2b5818f0d4a 0x1b0418581530042 0x10841c281cb0992) (w 0x6f411a815f07a6 0x15842b380bd0466 0x49c12280630176 0x8cc0e7823502de)))) (q (q (q (w 0x7440078245017a 0xe641c280e902ae 0x8ac2b5400f8b36 0x8cc0de803d0bd6) (w 0x12e422a83770156 0x4ec2b386a50a0a 0x2ec0e681870ec2 0x3a41c28581048a)) (q (w 0x1324360830b0732 0x166c010800f079a 0x18e0748580801f 0xe640318171001d) (w 0x18e010868e801f 0xefa05dc02101e1 0x841bc40e98042 0x4b6010837681e3))) (q (q (w 0xef209dc02106e9 0x841dc41538042 0x61e010834a82e3 0xd220c7c0210699) (w 0x841a341cb8042 0x73e010868c839b 0x111a0e8c0210d69 0x8428241db8042)) (q (w 0x7ce01086a483db 0x141a0fac0210bc5 0x8410642018042 0x826010867e840f) (w 0x16fa105c021098d 0x840ad420d8042 0x856010837e82b7 0x4aa10cc0210965))))) (q (q (q (q (w 0x8438c412b8042 0x79601081e4845f 0x8a2118c0210625 0x843ce42298042) (w 0x876010821c84a3 0x4fa0a5c0210295 0x840b9413f8042 0x976010829682e7)) (q (w 0x1422009c0210025 0x8403342618042 0x19e25a81868043 0x1b6295806d0a9d) (w 0x63a13cc1a30acd 0x8fc2be428188d2 0x1a6431342898a8e 0x8c06e42918176))) (q (q (w 0x54c167841c852b 0xa5e17d84bf09c2 0xa8619380570929 0xaae0fa860302e1) (w 0xb1e06e85a50151 0x7ca166c0c30e45 0x59c10342cf8c32 0xb56187806285a3)) (q (w 0x15ea16cc1c503fd 0x8d209fc13f0522 0x13741004291848a 0x101c344850285cf) (w 0xbbc158873685d3 0x54a158c5d905da 0xe1c0d642f785fe 0xd841b1849a85fb)))) (q (q (q (w 0xc0600f82f085ff 0x7d2189c3910359 0xc8613a806780ce 0xfea193c4b503e9) (w 0x5e437642e785ce 0x1af40ed42cd859a 0xce60e28206866b 0x61c0c78325062d)) (q (w 0xcee08a8766830f 0x28405282a30cd9 0xd1608d804c8547 0x72a1a3c3650a19) (w 0x7b423f81cf08f2 0xaee15d84008693 0x19921a5c76f0359 0xe1c11842cf859e))) (q (q (w 0x5d43a780848463 0x157c0fc87630222 0x93c2af82f10c3e 0x1b7413185a683f3) (w 0x7e62c6855f03f2 0x7e60fc82530acd 0x7e4127c0130ae9 0x6c31686ae83f3)) (q (w 0xd5e0098760869b 0xbc20fcc1f901ce 0xbba1b2c26f0baa 0x88413243678bb2) (w 0x177a1b4c11b0372 0x95c0b9437184a6 0x95e004826082e7 0x1e22130c6e10859)))))))) (q (q (q (q (q (q (q (w 0x1c5c176437580be 0xc4c10b43778b52 0x62c0e74217841a 0x1a42b7418b841a) (w 0x42406543798a66 0x161405b85768197 0xa9c2ed41098aa6 0xd2e3b0834a854f)) (q (w 0x7f402ac1dd00a9 0x6cc2f741dd83fe 0xdfe009860486fb 0x1612065c0cb01bd) (w 0x5041c14395870e 0x9c41eb41418702 0xdc4097841905d6 0x45434a439985e6))) (q (q (w 0x28a024c04b0092 0x14fa051c0a703de 0x17fc2bd80af0162 0x2be0b38228814f) (w 0xf6a058c667001d 0x51c1ea407380e6 0xdac1ac41498292 0x1d742b941ef8632)) (q (w 0xe7e0b383708737 0x1cc21d0c2410f01 0xc9c0c742418482 0xdc424686c88747) (w 0x6ac08f43a582ce 0x47e32383a50352 0xd92130c70f04c1 0x1b7c18c83658506)))) (q (q (q (w 0x44c01b8512874b 0x4c3c8835703f2 0xf2c32d40378ace 0xeae08980f68753) (w 0x2405d80310891 0xeb612d86e68063 0x61a171c2e30419 0xccc21643b1895e)) (q (w 0x8fc10a43b7867a 0xee62ec855c842b 0x47a095c1670255 0x13740e281bf0386) (w 0x76c100812b08f6 0x96012855e823f 0x7d2095c42f0b41 0xa0c33d43bb88b2))) (q (q (w 0x15d414983ba877b 0x92c2ba84910026 0x157c05e834d0b26 0xa4e05580c3077a) (w 0xa4e14980130269 0x1ca411a8181024d 0x6d42924181830a 0x6061498180869b)) (q (w 0x48c1f5829f0021 0xafc1c982028247 0x7140cb83348407 0x1682129c2530672) (w 0x10a42d04293863a 0xc7621685a0853f 0x10e219ac3cb0b41 0x10841e843bb8842))))) (q (q (q (q (w 0xefe21385a0877b 0xc8a0eac42103a9 0xc642d043238842 0xc6e18d85a08633) (w 0xf3a0ecc42103b1 0x1a042d043c18842 0xf3e36085a08797 0x16821e8c4210d95)) (q (w 0x168c2d043d58992 0xf6e3ad85a087af 0x16820f5c1eb0b41 0x108437743e18d36) (w 0xf96210864087c7 0x1682142c2850b41 0x1d1c2d0427384e6 0xfde33e85a087df))) (q (q (w 0x6221fdc56d0b41 0x3c2d041898842 0xffe2e785a0801f 0x18a2166c4210599) (w 0x10840a0440d8842 0x2c605885a08283 0x16821d0c3a10b41 0xea42d042418482)) (q (w 0x98613085a08753 0x16821d2c3a50b41 0xedc2d041ef83de 0xea610e83a8876f) (w 0x103e10083c50da5 0x104e0fc85870b12 0x105e2bf815b0af9 0x15a2067c0cf0a95)))) (q (q (q (w 0x10662bf857d0a9a 0x11220fc1c505a1 0xcfc151442181aa 0x33c2cd426d84da) (w 0xa8e07f8544819f 0x109e07680eb04a5 0x8cc06f81e903a9 0x3740ab80108853)) (q (w 0x5b4093805f07d6 0x101c207442b802e 0xc9e19381ca885b 0x10be00c801d01b9) (w 0x45414a443385e2 0xb7c0fc83a2822b 0x10de0098086852b 0x186a21cc1030a39))) (q (q (w 0xe1c1c7857b0062 0x834195873d08b2 0x372018c1ad03ea 0xd5424140dd822e) (w 0x172c21b432b886e 0xc040d2443d857e 0x10fe180872c834b 0x7c34384570285)) (q (w 0x4c177863905e2 0xd541e8832b077a 0x110e21e843706a2 0x4560b98115027d) (w 0xa8c09682530171 0x3f42ba8433014e 0x19ec16f81f9022a 0x159c0fa84590976)))))) (q (q (q (q (q (w 0xb7c0fc8081034a 0xcdc2af830b00ca 0xd441aa83d10666 0x4c21b8443087a) (w 0xa8c1c5854a814f 0x7d425d80fd0866 0xf8a05cc2df03f2 0x7e410480ab003e)) (q (w 0x29c05c82f105be 0x1941e883370666 0xd541a880130616 0x29e2af8437087a) (w 0xcc01c819b03b9 0x7e409a85670d0a 0x824242822305be 0x2e616f81f903b6))) (q (q (w 0xa7438283bf046d 0xbbc17883a5003e 0x1941b380b90cf6 0x29c18c855f06a2) (w 0x2e6009843706aa 0x11640b9843f0acd 0x45616f81f903ea 0x7e41b2828b0061)) (q (w 0xbcc2ec811505be 0x19405c82ef0632 0xd54053855f087a 0x1482018c013086e) (w 0x2e60198517023e 0x10bc0d0805f0c91 0x159a08ac2f10602 0x176439c81150172)))) (q (q (q (w 0x157c19582df03f2 0x10dc1aa80a70632 0xc42ba80fd0102 0x1dec13740b98026) (w 0x4562f682b50032 0x10dc1aa80b905dd 0x4b615a83968173 0x4fe28b814d0a39)) (q (w 0x10f405c812d05e1 0x10dc1aa80a70632 0x2f418082908173 0x176408a412d8e72) (w 0x45409680b8822b 0x4c040803101fa 0x10dc053831906aa 0x29e1aa85ae8063))) (q (q (w 0x2e607486150399 0xb7c0fc82b3064d 0x3a62c9830b00ca 0x12ec11b80cf0b01) (w 0x20c09d40cf83ea 0x6f40ff863f025e 0x11540fa84bb019e 0xe2417b408383da)) (q (w 0x33e28a856f0a7a 0x7d42b386030106 0x20e16f81f90e5a 0x140417987550359) (w 0x3dc089810d0106 0xb7c0fc801d003e 0xaa4009830b00ca 0x20e01880e9057e))))) (q (q (q (q (w 0xc4041801d0c21 0xe8c2c9408385e2 0x7e4041827106aa 0x20e185806505be) (w 0x3f400980a70109 0x16ba053c0310106 0x9c414a40e981fa 0x164c185806501d2)) (q (w 0x20c01880a700f6 0x66416c858a8063 0x15642a7812f082e 0x56c290407b88c2) (w 0x16b42ba812f0066 0x11ec0f6845500f6 0x48c348407b83b6 0x187411a83e503aa))) (q (q (w 0x91405e8081022e 0x20c2d5807a8107 0x7e401886df00ca 0x15d203dc74d05be) (w 0x4a420b81d7038a 0x10ac11c81b30346 0xcbc2fe827101c2 0x5c00f816d0602)) (q (w 0x1cb43a4811702be 0x159c3a680830102 0x7e40ed845b00f6 0x1ee01886df05be) (w 0x68c022814f0661 0x17f400b8117036a 0x1ec1f740a782da 0x1cb40bb83cd014e)))) (q (q (q (w 0xc400986df026a 0xd4c1b585d280f7 0x16a4101807a814f 0x29c36f872d003e) (w 0xe0a03dc0310026 0x1c6a074c2bf017e 0x98406d41238062 0x4b608b801301ba)) (q (w 0x16542be80b704a5 0x160209ac5590ae2 0x15d409781ff038a 0x4c0f68455026a) (w 0x8d41ba807e826b 0xda41f282650046 0x4d41228083017a 0x7e42b3811700ca))) (q (q (w 0x3a436f807b05be 0x4c04380810062 0xf3c19e80e080ff 0x8d41e68017053e) (w 0x20e12280bd0de6 0x17c21d81830639 0x38406d833f011e 0x9c00b81e681d3)) (q (w 0xc2404a8700826b 0x4842c184110662 0x45c33a801b03ce 0x23c0ae81268243) (w 0x91c31a825904b6 0x4d409080e9025a 0xfb404183ef079a 0x1ec36f8143022e))))))) (q (q (q (q (q (q (w 0x1fc01880130246 0x1ee00980870102 0x74148807f07dd 0x1ec16083cd003e) (w 0x4c04380310dbe 0x4c0408087014e 0x1c3c02d831c80f7 0x16e009800f0196)) (q (w 0xb5c0dc86e50195 0xa41ce8047008a 0x1052022c0bd017e 0x1fe06582dd0492) (w 0x100c03f838502e1 0xdfc1e081f50c06 0x1c52041c519060a 0x6c16d82bb077a))) (q (q (w 0x159c09b8676814f 0x91c124812707be 0x20c05380cb00fe 0x74014835f00b6) (w 0xc1405e801b017e 0xdb41b58117008a 0xd7c28c82aa803b 0x9141bf80dd070a)) (q (w 0xdb4014811701b6 0x1140dc8344808b 0xb1c1238249024e 0xdb4014801d01b6) (w 0xd440498099012e 0x20408b808704ce 0x9e200ec07b0026 0x53c0aa807b07be)))) (q (q (q (w 0xa60098081001a 0xf5c0ec83bb03ed 0x16e191800e808b 0x55c00983e30089) (w 0x9ac14c80190162 0x45c06f80db0022 0x9c00b81270046 0x254014873301b6)) (q (w 0x4c0408117010e 0x17f200bc01d00f6 0x45c00b80a900ba 0x5e00e80130102) (w 0x9940d7839d0bdd 0xda41be4019822e 0x45c1328019024e 0x5c02f809100f6))) (q (q (w 0x105a00cc0130102 0xa1415381c504e2 0x5dc00f83cd082a 0x1942ba81ff0342) (w 0x54409483050492 0x68c09b81ed08aa 0x18406a85ef0366 0x1ec00e808f00be)) (q (w 0x5c06c80810e66 0x9141bf80130e1e 0x1ccc06a84db0032 0x45c00b808f0032) (w 0x17ba00bc0130102 0x340a78155033a 0x1ccc06885fd0152 0x6600d81170492))))) (q (q (q (q (w 0x8841b4837d04c9 0x55c0654027822e 0x49c1f5805f0022 0x45c0d081af0bfa) (w 0x1ec00c80270bde 0x5c05f80bd0036 0xa60098081003a 0x7640fb833d0775)) (q (w 0x23c09380cb001e 0x12c02381b704be 0x640138015022e 0x7400b80bf017a) (w 0x4c043808100f6 0x10c1f58126808b 0x10e08b8265073a 0x11402180950279))) (q (q (w 0x640138015022e 0x20403d801d002e 0x164a00ac0290026 0x175c18b4017841e) (w 0xc841d1832500ae 0x66104803b04ea 0x7636f80310485 0x164a013c2a10395)) (q (w 0xa61388283075e 0x10e2c98065041d 0x160401b823d06ad 0x31430840098012) (w 0x62c17c8346806f 0x832022c009042e 0x242f240478012 0x2417180668097)))) (q (q (q (w 0x784098845080af 0x2403b822d03fe 0x67c0ca826480bb 0x1fe00481ce80f7) (w 0x7f2040c0090175 0x240ff40838012 0x24600481d0811f 0x76a049c0090d11)) (q (w 0x240f640958012 0x26600481f2812f 0x802053c00903e9 0x2410440a98012) (w 0x2ee004815a8163 0x86a068c0090359 0x2416940d58012 0x376004821881b3))) (q (q (w 0x79206fc009045d 0x240a540e98012 0x18e0048062822f 0xba2090c00905a9) (w 0x2417341238012 0x4c60048312825b 0x19a09ac0090691 0x2411840678012)) (q (w 0x4ee004818a826f 0x47a039c00900e5 0x24216411f8012 0x52e00483a2827b) (w 0xb3a0a6c00905f9 0x24207414f8012 0x26004801882a3 0x37200cc05b0cbd)))))) (q (q (q (q (q (w 0xafc2ee405b85e6 0x4c15f875081bb 0x2e20aac2bf0dfe 0xdbc051806d054a) (w 0xc2c2c982630c92 0xb5c39c801106f6 0x9c42d4826f0bb2 0x21c05f82ed05e6)) (q (w 0x19c40c28013018a 0xafc0aa82f10036 0x440da86388023 0x4615f867105da) (w 0x28e03b82810921 0x4615f80110dfd 0x18da05cc2f301a1 0xffc1db81d3024a))) (q (q (w 0x17441f983c106ee 0x4c15f83fd0802 0x49601780c90036 0x1aba0aac1310a75) (w 0x32409283cd07b6 0xab20abc013005e 0x1db409684a50812 0x15cc2c5856908a6)) (q (w 0x135c03b80710736 0x2ac08e40718132 0x32404a845b017e 0x159c0928013005e) (w 0x3cc05d411d8022 0x1064097845307ce 0x632079c41f0afa 0x3cc2bf8549038a)))) (q (q (q (w 0xc038811d00de 0x25c058845b09aa 0xdcc16f8157012a 0x442b380bf0156) (w 0x4c01780c9024a 0x9dc001818680e3 0x164c227800b0952 0x70c0be84b50356)) (q (w 0x29c07483db03be 0x4bc20f8207015e 0x156c2ac855102ce 0x4761e683730a9e) (w 0x4bc07981c7011d 0x94c2be857f0072 0x25c26a8095090a 0x55c06e834301da))) (q (q (w 0x49408e80710aea 0x442b3801305be 0xbc06280c90156 0x2ac129878c80e3) (w 0x442b380bf0192 0x13c42c9857500ee 0x4c01782bf00e2 0x9b42fc831c81bb)) (q (w 0xac418d8693067a 0x32405f87390f2a 0x31400984f1010e 0x1c401782bf01fa) (w 0x15440e28214810f 0x15d404380dd0a76 0x31406480bf0156 0x82a043c013005e))))) (q (q (q (w 0x107c2ad8401080a 0x6c05580110ace 0x153c04382ed05e6 0x2fc29d82bf0026) (w 0xbc06480c50aa2 0x37427480e281bb 0x442b3853b0aa2 0x31406480bf0156)) (q (w 0x8a2062c02f00e2 0x162c29e8569047e 0x1dc05840dd8ace 0x2fc055801101ba) (w 0x164c06280870192 0xbc15f807109e2 0xe1406a40118026 0x1dc051830b0b92))) (q (w 0xbcc17882710156 0x164c062808705da 0xbc15f801109e2 0x82c2b4407180e2) (w 0x100420280710a7a 0xbb417980870022 0xbc00d80bf0192 0x8c2bf0026))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,26910801926),(4,282281462117727569246406565910),(5,2176963526717732093958),(7,995415378846400626),(8,1794255),(9,183),(10,10604486807),(11,127007485771862),(12,995415378645115086),(14,127008090284239),(16,66196141802109452939427862),(18,10604380193),(19,6936814367895756473024914393317382),(20,8523328116583991533599),(24,14161666199),(27,14698143897),(32,15772278959),(33,127007485247511),(34,529900602249921688370739273760),(35,5906235424),(36,62871485216827957417484428),(37,6107627552),(39,13825605663),(42,4206118888923669422086),(43,396364601266274326),(45,14026629168),(46,6287836686234260446678971253514258),(49,50583642456090),(51,48384350666774),(53,12550774941),(54,963870386419859479),(57,11437373171306787553299),(60,129207784661167),(61,777481961752963220729441509426),(62,10671595665),(63,6174736416),(64,1288047087694594070),(65,1396146674501730326),(68,98967926145169),(69,14698152095),(70,1035907085977919535),(71,1396146124410372118),(72,30790016974870),(73,413),(74,432),(75,420),(76,416),(83,428),(84,424),(87,481918149437284378),(88,17594266632214),(92,14026506272),(93,517972787932479526),(101,544759510679549847462653173908),(102,15772434607),(103,106393515726244408491163680),(104,6174670880),(105,1040455772025569454),(108,6125438744705404038538038238920710),(111,517972787932512298),(116,26391433527334),(120,1558296054712582170),(122,87421510402193),(130,102815948423322),(132,8043708259925788049435),(138,7822351841238105399441),(139,7785504860),(143,481917599413035039),(144,517964540790104090),(145,7785504828),(149,124258908258418),(150,58830449360938),(152,5368971293),(154,8080367507011749019670),(155,409875398806208543),(156,13825605679),(157,927827294809686048),(158,63229100089386),(159,856720400505489511869548060688),(160,986405979695562867),(162,1179729),(164,1612345298024603689),(165,47834259308566),(166,6107562016),(167,7181402172),(168,517973337956999210),(169,193520221159456),(170,711654508400476190),(172,842274297200484505),(177,32340684347767820887670790),(181,10737664027),(191,113260301525022),(192,113812004266154),(194,11745444009),(195,846853145309220564801958363154),(196,1040455773166624883),(199,1540278906820018198),(205,8486322008206566809616),(216,1414163272303001626),(221,1414163272302936090),(224,1666395090622799925),(228,208914994651196),(234,100067639189619),(236,102266796662899),(240,1819518574713471015),(241,114852159207477920639057992),(243,129206509207722),(245,1017933926738862194),(247,968391028141899890),(248,193520153657361),(253,11437499272096421175318),(258,13893214353),(270,517946946456313882),(276,32989308600346),(277,93693780387187691532574747),(286,12550791327),(288,102816485294194),(293,10469253151),(294,8670987631525717426336),(295,54),(296,193527871668256),(297,4243016879570935824406),(298,12550791313),(299,409860003831472150),(302,1585386929427447840),(313,1099002568590942322),(317,3763487111394866905094),(323,1035946125889749142),(324,1035930179346415677),(328,102815746990234),(329,120410953375858),(331,226504563097632),(333,119310904770704),(335,134155586912370),(345,14362542169),(347,1058466873409683661),(358,8670811987840037240947),(360,481917599077490714),(379,193520220766225),(383,224306345467980),(384,13893157035),(385,129207784521915),(387,193520221151264),(390,129207314825403),(398,134154512908402),(399,963883580156223566),(406,15772278865),(410,129208120270962),(412,517946396431958042),(413,65289410557456870878118033),(416,103365905481785),(421,8043600158136333500446),(422,11879702544),(423,119311441748175),(435,116562125701265),(436,103365435662481),(438,119311441690777),(440,11142297321521979711530),(444,8043600154838469697559),(454,27381178440),(457,121510733349021),(458,119860592615502),(460,7261850416460390495037289012781098),(461,8634112154473641828406),(463,91277847448039477437923375),(464,102816485163122),(467,12618090910408166268950),(468,71032914996212449377968154),(469,10671571089),(470,70124671235663605653512337),(471,396364600662482975),(472,1010262439420710375717817466898),(473,1612398074918617126),(476,968390482010407057),(478,15705333875),(480,15436898419),(485,1017933926604423282),(490,124259646742642),(493,8338914727845095194738),(495,113260302041135),(496,1058472919716937842),(497,842273197286178931),(503,1017928976990388338),(505,129208053055695),(506,199018786078794),(507,986407080079573106),(509,986406526230118514),(510,129207784661199),(518,16443449459),(521,70730646877534465519370282),(525,202317388111945),(527,4243233054552609906714),(528,57128238951367436309504136),(531,4243016879570935881759),(532,544750443698991235197847158899),(540,981863889644036127),(544,108202661326189092844003375),(550,26642366470),(552,27179237382),(553,27447672838),(554,3449143),(555,8523413693780991590574),(556,3514655),(557,3547451),(562,3383583),(565,12550668447),(566,3547423),(568,3318099),(570,20065697798),(573,3547439),(578,3547447),(582,222654258995218),(583,13208332681418425950255),(584,10551929453568162258970),(585,129206509478033),(590,129207314800721),(602,3514711),(605,3514715),(614,115459191160925),(618,3449191),(619,3416427),(622,3481963),(629,3449203),(652,13825605713),(664,10604380207),(678,108203104088588605979025455),(689,129207314800794),(700,62871706577752443885592712),(722,14832836817),(727,113812742340767),(731,8486484160886587252763),(737,118761684885527),(738,3481959),(740,1058466873409683663),(748,116562259992721),(750,126458200187082),(757,8486430115490425069607),(763,118211527385238),(765,101166882226237),(766,12416549017),(768,118208238706841),(769,3514721),(780,3416445),(782,12617998514),(791,8633787858466026315806),(799,8486484158686758821927),(803,1630361895557357615),(807,126458200187051),(809,990912328639144095),(810,102816082665626),(813,15772434587),(816,11744403495),(820,202317320814640),(826,13960339611),(840,13960339627),(841,14765744338),(849,190221619118106),(851,13892198475),(853,3911061066183835009030),(854,118208171548817),(857,10671570977),(859,113813010128967),(860,10671538321),(896,6494033124652764766344),(902,986399382491603098),(911,1711427238203187229),(914,1842004685268148230),(916,102816485294234),(919,129208052793519),(921,12684951709),(924,86871888756769),(925,127008761233447),(926,119856431865872),(927,1278045),(932,126456052441243),(934,1302685),(937,224308023312483),(938,14631010397),(939,981897978128842799),(950,13355929156955920621615),(954,927843788423381039),(961,128656685768782),(962,111829881506892948957519927),(971,13824811039),(972,102260688543771),(973,119859249930267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x48200dc33507dd 0x3b407583a7076a 0x14e4080855e805f 0x152c03e852480e3) (w 0x1f603881070216 0x21e00984270ae9 0x2a03ec07d0a71 0x116c0d8822902c2)) (q (w 0x7a430e40a3812a 0x316123802301b6 0x28206ac2530ee9 0x3411080150842) (w 0x3f403e81b906d2 0x26c38085fc801b 0x159a050c2650196 0x3439940dd810e))) (q (q (w 0x87c006812681c7 0x1f407e80e304ca 0x26c2fb804c81db 0x2fc07080db0726) (w 0x1f4076802b002a 0xae07e80e304ca 0x9bc2ec802d0091 0xd6c19d83330032)) (q (w 0x15e2016c0cb06b2 0xb41b6809f0b4a 0x1764026402d8196 0xd6405080d70032) (w 0xb4030809d0136 0x3f403e801504ca 0x34399802b001a 0x87c03581268033)))) (q (q (q (w 0x3403e801902b2 0x22405e80c48033 0xae00c800d01fa 0x3e2d28675001d) (w 0x3c0ec840d03ed 0x29406d80e5017e 0x87c02f80150046 0x1f401581270026)) (q (w 0x640db800d01fa 0x66185812a801f 0x152c0068733001d 0x36012855f01fe) (w 0x1c32007c73d027d 0x40c00740238572 0x1f4300800c801f 0xd3c1ae400d81fa))) (q (q (w 0x170c031402b86b6 0x2ac09a402d8162 0x13605a80b08093 0x159a02fc1c5011d) (w 0xb2c01340618caa 0x1fc25a828d000e 0x11c05380670162 0x9e17283f4800f)) (q (w 0x19e099845108e5 0x15d202fc07700bd 0x242c6406b80ee 0x6f400c40098b3a) (w 0x114c26840198296 0x6842b3407d8792 0x34417080f08113 0x1dc00b409b870e))))) (q (q (q (q (w 0xe3c0a9401780ca 0x11d40b4409d85ea 0x1c9404e82fe813f 0x24c058803b097e) (w 0x15d403b805780ae 0x28639d805e813b 0x2c2052c3fb0b25 0x191c2cf40498092)) (q (w 0x12ec05b809a816b 0x1dc052409b814e 0x7bc1dc40a580ca 0x147c03484930a6a) (w 0xb2062c0650ae2 0xb61c3804b06be 0x8604080ab0041 0x63c02c84530761))) (q (q (w 0x8a01dc4b50076 0x51c0334023817e 0x19e12b859a80b3 0x19c2bd87990161) (w 0x2fe04d859a80cf 0x2fc2c281090059 0x1612065c58101ce 0x1dc2c0825700ae)) (q (w 0x15a202bc0cb0b26 0x15c2b7856b0136 0x6d402740578026 0x159c19c815f0342) (w 0x13e2c0803d01de 0x23c094834d0345 0xf422a80350ace 0x13c2c081c5012e)))) (q (q (q (w 0xe1434940358b1a 0xa4c1fb835f00fe 0x164c01a805700ca 0x541fd404f80ee) (w 0x26c04e85928137 0x2c405580ad0a96 0x160402b80e70026 0xd62c6804f006a)) (q (w 0x7ec0598059011d 0xd42ba404f838a 0x5e00b80358026 0x11e17782f3008d) (w 0x11a00bc01700cd 0x4401a40478052 0x1d4a00bc24f002e 0xd60b3812d08a6))) (q (q (w 0x166a011c2690045 0x1dc138814b061e 0x25c22a80a080af 0x5c2ba800d0b26) (w 0x1e142cd40598026 0x13ac2c080590786 0x4c2ba809700ae 0x4400b800d0b26)) (q (w 0x39c07580d480af 0x164c009857500ee 0x15e02b8017001a 0x4a403d81b50049) (w 0x115422d821100be 0x71404b80950122 0x15d403b80fd01ce 0x160400685930026)))))) (q (q (q (q (q (w 0x15e02b8567002e 0x1db401482c905fd 0x133c15483c705e2 0x70c2468453006a) (w 0x26426b83d305a2 0x2dc21c40298072 0x1aac16283e0806b 0x3c35183110552)) (q (w 0x3e1f8800d0b26 0x164c2cf80eb0051 0x166a014c575001a 0x8141f082a90d46) (w 0x147202cc0a70976 0xe402c8033001e 0x29c25d802901d6 0x15c00b80130ace))) (q (q (w 0x62007c01105be 0xc04047827107ba 0x6d40d181a10252 0x39c012809708aa) (w 0x164c009857500ee 0x15c0078017001a 0x6619a80cc801f 0x15d42b3811f0b3d)) (q (w 0x8c1f040298026 0xf407f85410586 0xa400780170ace 0xc2c00d402380ae) (w 0xf42c2839500c6 0x3c00b801301d6 0x8c02b80290ace 0x844094807a8047)))) (q (q (q (w 0x25c22a8091011e 0x19a202cc09508b6 0x18e0d381b50a32 0x6ec033c2110bf5) (w 0x684094815f0106 0x115403b80fd0346 0x164c04a845b012e 0x1ee0098575001a)) (q (w 0x24c270806301d6 0x8c00780170b3e 0x160402b80230032 0x5e31f822a801f) (w 0x660d581a90015 0x4bc0d383410105 0xb42c94023873e 0x167202bc56f026e))) (q (q (w 0xca418a4063801e 0xf14048c4250846 0x1d439284af00c6 0x2dc04b84eb00ee) (w 0x54204dc1c50166 0x108c0f0840b02ca 0x14228804f078a 0x64404d81fb011e)) (q (w 0x2cc04b84eb08aa 0xbec0f14005838a 0xaa41c0838501a2 0x135c04984f707f2) (w 0x48a027c4070132 0x89c112816500ba 0x2cc04b8455009e 0x2ac03b813506c6))))) (q (q (q (q (w 0xf6c2c980630b3e 0x167c1e68013000a 0x1e6c007824f0052 0x2441e2859c800b) (w 0xf6c0e280010956 0x25c275801306e6 0xb42ca40018b26 0xc1c17b803e809f)) (q (w 0x1134229845f071a 0x138425f84070836 0x1bc0c8859f0126 0x402780b100ea) (w 0x2c42c9806f00ea 0x167c1e680050922 0x93c05384590052 0xaa406f4001801e))) (q (q (w 0xc2c02e838302ca 0x7141e284250846 0x4c2ba800d0b26 0x1632002c0b30156) (w 0x9d41e5802506ce 0x342c980e704e2 0x8ec21a403f8156 0xd842768117029e)) (q (w 0x61c1d78471076a 0x15d42c98077007e 0x2cc05b80a7096a 0x25c22a84eb000a) (w 0x167c1e68013001a 0x1e6c031800f0002 0xce4330805e800b 0x1ea01fc09708aa)))) (q (q (q (w 0x1402ec103069a 0x334000c0290002 0x152a002c00f0782 0x5607383fb002a) (w 0x164c03b85630011 0x2ac3cd800f002a 0x400280b7015a 0x27a002c0130aea)) (q (w 0x87419c806f02f6 0x14058824f0006 0x2600083f10322 0x1fc1c285c9050d) (w 0x5614983f706be 0x19400a806b0b25 0x3c00980090162 0x1612004c001000a))) (q (q (w 0x164c05f802d0082 0x4058800900ee 0x140098057000a 0x17ac04740058012) (w 0xff43cb4009807a 0xf0400285670002 0x2dc00b4015801e 0x25c22a85670026)) (q (w 0x1a8a00bc1c5001e 0x128c2cd8297055e 0x1bc03a8193089a 0x5c01e80b10672) (w 0x159c00083f1002a 0x1405384bb0126 0x89c00c8370802b 0x158c0048587002f))))))) (q (q (q (q (q (q (w 0x2ac052803d0072 0x25423d809708aa 0xadc1b6852e8013 0xd7c03f83850b92) (w 0x1a42c983f70526 0xf4058849100ca 0x2605384590012 0x3bc0478039002d)) (q (w 0x4c05b85b70c7e 0x25423d809708aa 0x4bc1d94017801e 0x1f43cb80c50056) (w 0x19403780750b26 0x5c01980b10922 0xfc400980150012 0x29c22c85670002))) (q (q (w 0x3c002809709aa 0xf0403c4005849e 0xec02c400981ba 0x942c681b504ea) (w 0x164c03b80fd01ce 0x29c0098575001a 0xaf42ee40158b3a 0xdcc0068015002f)) (q (w 0x400780050012 0x660758004802b 0x1f424381490425 0x20c03981bf091a) (w 0x4c2c385eb011e 0xf404b84d508aa 0x159c00b80770072 0xfc40808009002a)))) (q (q (q (w 0x342c9800f0002 0x2600980050aea 0xfc02c81b50069 0x3f40e280870ace) (w 0x242ba859300ee 0x260098005001a 0x4a411480670105 0x11540d081a302be)) (q (w 0x5f406c4015812e 0x1f40a480a30016 0x23c0418073037e 0x159c01c859d025e) (w 0x11ec004801900ba 0x25c04a845509aa 0x1dc007800107e2 0x4c2ba800d0b26))) (q (q (w 0xb2000c581000a 0xe402a400581de 0x204097808f0106 0x5aa004c46d090a) (w 0x1a9c0a6400b8002 0x5e2ab800f8d46 0x2c05384bb0002 0x84412640198022)) (q (w 0xce40fd823902be 0x52012c3c1043a 0x3c31f4015836a 0x1d3414481c8801f) (w 0x166c2d78271091e 0x23c0de831d0862 0xf0c00a8567001e 0x4c2c0802507de))))) (q (q (q (q (w 0x25424280a70976 0x25c26a809309ee 0xc403280110016 0x79a007c0190d72) (w 0x57c1088265036e 0x87419c81fb0472 0xc4007801b0b02 0x4c00c86b900ca)) (q (w 0x3e0058095090a 0x22c00cc0010abd 0x29c25d80168037 0xfbc1e180b4802f) (w 0x160400a8567083e 0x5c35c80650062 0x2c007859f0036 0x26426b80010026))) (q (q (w 0x3e0f8819a8017 0x2e200ac74901ed 0x1d3433a80178eaa 0x7c4288402581ee) (w 0x180c00080250aae 0x15d4008800b014e 0x5fc1a540018026 0x196c07b400b8026)) (q (w 0x166c1c38250804b 0x6c00080a70c06 0xd7c00e859c8003 0x101c1c8871e8037) (w 0x152c0a281308053 0x400c8113021a 0x4ec022831e8003 0x6e00d82b28057)))) (q (q (q (w 0x50a016c1b50acd 0x5d42b340338322 0xee0c28566806b 0x115a01fc19101a5) (w 0x9542b340418322 0x1560c08566808b 0x159a02bc72f0acd 0x542b34059847a)) (q (w 0x1760068592802b 0x17e000800d07e5 0x9202bc01300ad 0x3f402b84410786) (w 0x17404b84d50032 0x1674000805f0b1a 0x3f40098014804b 0x8a00ac0190002))) (q (q (w 0x2ac03280af0472 0x121423d80f701f2 0x542c0859d012a 0x3f400c80250b3e) (w 0x1d3400c40158002 0x3dc05583a88047 0x3f4011854b047e 0x160400c80150002)) (q (w 0xa42a540018b3e 0x160404984f70046 0x502000c24f0002 0x43c0424015857a) (w 0x8e11180008033 0x1ce2012c13d0b39 0x2014c001008a 0x324000404582f2)))))) (q (q (q (q (q (w 0x17e060800080af 0x2031c0c70001 0x2f400040678186 0x1ce122800080d7) (w 0x203ac2350001 0xd400040798466 0x1ee0b78000806b 0x203ec1050001)) (q (w 0xc34000406180c2 0x20e18180008103 0x2043c6530001 0xb34000408b8522) (w 0x2461f18000811f 0x204dc3a10001 0x1ca4000409d8482 0x15602a8000813f))) (q (q (w 0x2050c4290001 0x11ac000405980b2 0x2601180088003 0x1092011c03b024d) (w 0x1bc02880530736 0x27c03080228077 0x10ec1ea86928047 0x1460f582730526)) (q (w 0x8a029c13d0ae1 0x1e0c2094023806a 0x156409e855a80c3 0x14e029857280df) (w 0x2c2051c07d024d 0x1dc0a540038006 0x164c2cd8575061e 0x2b602b8022814b)))) (q (q (q (w 0x97202ac03500a9 0x2240538603005a 0xb602a80ad006a 0x8c016806b0051) (w 0xc407d402380b2 0xb63aa80d08053 0x1a44008800d002d 0x75403c80730c9e)) (q (w 0x3e007863e802f 0x114037803d00c1 0x24400b815f0046 0x5c022809e802f) (w 0x1160af809e806b 0x1674022813d0b3d 0x196a00bc017006a 0x13a01ac0170782))) (q (q (w 0x1164248859300ae 0x58a022c0ab014e 0x153401281c107d2 0x2a42e2859f078a) (w 0x25c275803b0006 0xd402280ab0162 0xbaa001c023002e 0xfd4154819300b6)) (q (w 0x18bc05484dd00de 0xd42ad80bb04e2 0x8c0018559025e 0x940138552804b) (w 0x2ec31780a909ba 0x156409780350ab6 0xf62001c0230006 0x64c20e82a90d6e))))) (q (q (q (q (w 0x14c20383f5032e 0x25c26a809309c2 0x15c41cd809909ae 0x153c01e856b0ae6) (w 0xe01180350006 0x11b405884910085 0x1e5c0114025812a 0x28201ac55f004f)) (q (w 0xe14039811900be 0x5fc183800b02aa 0xf7c05386030aa6 0x11a005c023004e) (w 0x9ea01dc01d06be 0x2942cd828f009a 0xec003c593000e 0x9405580ef0ac6))) (q (q (w 0x2c01c82df07a6 0x1a01dc0030046 0xe416f83d30022 0xef40c4802501de) (w 0x8c001800b0076 0x1cfc24e81528007 0x15d4001855e800f 0xb0404140038026)) (q (w 0x9612580028017 0x17c001800d0029 0x541de803e802b 0x1cc050839304fe) (w 0x3f4011802500be 0x5601380130006 0x5400b805f0495 0x166a00ac0030026)))) (q (q (q (w 0x17405384b5005e 0xe2af8003002a 0x5607d801901ed 0x5e07e80f70005) (w 0x1d3428c81310a95 0xc03380030756 0xc009808e8033 0x3441cc808c804b)) (q (w 0x7c0af800f01d2 0x1d340488755019e 0x25423d80a70c06 0x4c011809709aa) (w 0x4400c80030756 0x4c01183bd0082 0xa007c019004a 0x212007c00f00ce))) (q (q (w 0x4c07d80010222 0xc0338003001e 0xe0018067002e 0x202007c0090129) (w 0x141bc40178526 0xc19a800a800b 0x6603185628017 0xd41e9801b008d)) (q (w 0x7e00985750abe 0x17c23284bf000d 0xd415e85630042 0xacc009806d0b26) (w 0x6c0258594800f 0x6c00280088037 0xc0118011012a 0x16009801f006a)))))))) (q (q (q (q (q (w 0x8c04a80090035 0x1b400f80350006 0x1600280070026 0x164c03682b30091) (w 0x141e6800300a2 0x14e2002c013003e 0x1400d800900d2 0xd40018023012a)) (q (w 0x3c0114005803e 0x142af40078006 0x3d2002c0130aea 0x1d54128400980ca) (w 0x6e04984bf001f 0x5c3a6832d0059 0x5c00d8003000a 0x5e00280030e9a))) (q (q (w 0x1d3401580090269 0x2600280630b26 0x1fa00cc0050032 0x5c15980190eaa) (w 0x45a00bc0050e9a 0x3ec018829f0862 0x1d343aa83cd0b3e 0x94200cc0670006)) (q (w 0x3c0318293099a 0x24c25f80050e9a 0x44c14d400f8006 0x3c00e82830002) (w 0x14400c401b800a 0xc00d83cd001e 0x22007c017000a 0x1d5404380630052)))) (q (q (q (w 0x3c159807f070a 0x1c4002c0050e9a 0x1403386b28013 0x1dc00340058012) (w 0x263568004800f 0x3e01a80370009 0x2400ac0670029 0x1d5a004c0350026)) (q (w 0x3c0048519029a 0x4c00a40098046 0x8c0048139001a 0x360088009806a) (w 0x452007c0ff0abd 0x46c00e828306d6 0x101c0f14011800a 0x4c403f836305f6))) (q (q (w 0x26430c85930b3e 0xc004854b0016 0x3400480110eaa 0x22c03d81268017) (w 0xda4008c06b0136 0x14001800b00e6 0xfb42fe83ac8017 0x9f403e80750146)) (q (w 0x1a441778675013a 0x8c00280330006 0xbcc0a940158026 0x1d540538603002a) (w 0x26006800b0012 0x1cc1b480030021 0x2600280090007 0x15d42af80070b39))))) (q (q (w 0x4c00485930016 0x1c007854a800f 0x8a001c0050006 0x2001c0030a62) (w 0x280030222 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H4_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h48 h55 h56 h59 h60 h61 h62 h67 h69 h95 h96 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z1369,(R (R Z2750 u119 119) u125 125),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R (R Z559 u67 67) u73 73),Z1780,Z3575,(R (R Z559 u67 67) u73 73)⟩,⟨(R u48 Z784 48),Z2041,Z3881,(R u48 Z784 48)⟩,⟨(R u82 Z1107 82),(R (R Z2326 u111 111) u125 125),(R (R Z4063 u60 60) u124 124),(R u82 Z1107 82)⟩⟩,⟨⟨(R (R u69 Z244 69) u71 71),(R u96 Z1437 96),Z2912,(R (R u69 Z244 69) u71 71)⟩,⟨Z612,(R u98 Z1839 98),Z3661,Z612⟩,⟨(R u82 Z906 82),(R (R Z2114 u73 73) u97 97),Z3913,(R u82 Z906 82)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R u63 (R u48 Z2388 48) 63),(R (R Z4165 u60 60) u124 124),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z391,(R u96 Z1527 96),(R (R u62 (R Z3200 u61 61) 62) u64 64),Z391⟩,⟨Z654,(R u69 Z1894 69),Z3759,Z654⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z2163 98),Z3949,(R (R Z967 u67 67) u81 81)⟩,⟨Z1239,(R (R u48 Z2461 48) u64 64),Z1239,Z1239⟩⟩,⟨⟨Z498,(R u128 (R u96 Z1651 96) 128),Z3439,Z498⟩,⟨Z721,(R u7 Z1962 7),Z3826,Z721⟩,⟨Z1025,(R u48 Z2224 48),Z4017,Z1025⟩,⟨(R u18 Z1303 18),(R (R Z2642 u119 119) u123 123),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨Z146,(R (R Z1389 u95 95) u123 123),(R u56 Z2756 56),Z146⟩,⟨Z565,(R (R Z1796 u67 67) u97 97),Z3589,Z565⟩,⟨(R u48 Z792 48),(R (R Z2063 u112 112) u120 120),Z3885,(R u48 Z792 48)⟩,⟨(R u82 Z1119 82),(R u48 Z2333 48),Z4109,(R u82 Z1119 82)⟩⟩,⟨⟨(R u69 Z282 69),(R Z1469 u61 61),(R (R Z2959 u123 123) u125 125),(R u69 Z282 69)⟩,⟨Z617,Z1852,Z3697,Z617⟩,⟨Z917,(R u34 Z2125 34),Z3919,Z917⟩,⟨(R u56 Z1186 56),(R u63 Z2396 63),(R u56 Z1186 56),(R u56 Z1186 56)⟩⟩,⟨⟨(R Z402 u71 71),(R u96 Z1540 96),Z3317,(R Z402 u71 71)⟩,⟨(R u69 Z664 69),(R u34 Z1911 34),Z3763,(R u69 Z664 69)⟩,⟨(R u18 Z985 18),(R Z2193 u59 59),Z3956,(R u18 Z985 18)⟩,⟨(R Z1260 u17 17),(R (R (R Z2513 u17 17) u33 33) u50 50),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z518,(R u98 Z1735 98),Z3463,Z518⟩,⟨Z725,(R (R Z2005 u111 111) u119 119),Z3831,Z725⟩,⟨(R (R Z1046 u5 5) u17 17),(R u48 Z2241 48),Z4034,(R (R Z1046 u5 5) u17 17)⟩,⟨(R u82 Z1322 82),(R u56 Z2654 56),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1394,Z2789,(R (R Z190 u66 66) u67 67)⟩,⟨Z594,(R u34 Z1810 34),Z3613,Z594⟩,⟨(R u96 Z809 96),Z2077,Z3897,(R u96 Z809 96)⟩,⟨Z1129,(R u62 (R u48 Z2345 48) 62),Z4119,Z1129⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z1495 u95 95) u125 125),Z2965,(R u7 Z305 7)⟩,⟨Z628,Z1880,Z3716,Z628⟩,⟨Z937,(R u98 Z2145 98),Z3929,Z937⟩,⟨Z1211,(R u63 Z2402 63),Z1211,Z1211⟩⟩,⟨⟨(R u1 Z420 1),(R u63 Z1569 63),Z3325,(R u1 Z420 1)⟩,⟨Z703,(R u98 Z1932 98),Z3774,Z703⟩,⟨(R u82 Z1000 82),Z2200,Z3965,(R u82 Z1000 82)⟩,⟨Z1274,(R (R (R Z2539 u81 81) u97 97) u114 114),Z1274,Z1274⟩⟩,⟨⟨Z525,Z1746,Z3495,Z525⟩,⟨Z747,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3861,Z747⟩,⟨Z1058,(R (R Z2275 u112 112) u124 124),Z4044,Z1058⟩,⟨(R u82 Z1329 82),Z2700,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u96 Z1425 96),(R u56 Z2878 56),(R u69 (R u65 Z227 65) 69)⟩,⟨Z601,(R u98 Z1829 98),Z3639,Z601⟩,⟨(R u96 Z817 96),Z2093,Z3906,(R u96 Z817 96)⟩,⟨(R Z1151 u55 55),(R (R Z2378 u112 112) u126 126),Z4130,(R Z1151 u55 55)⟩⟩,⟨⟨(R u7 Z317 7),Z1500,(R (R (R Z3012 u114 114) u124 124) u126 126),(R u7 Z317 7)⟩,⟨(R u69 Z646 69),(R u69 Z1887 69),Z3735,(R u69 Z646 69)⟩,⟨Z952,(R u98 Z2154 98),(R (R Z3938 u60 60) u124 124),Z952⟩,⟨(R u96 Z1225 96),(R (R u48 Z2456 48) u64 64),(R u96 Z1225 96),(R u96 Z1225 96)⟩⟩,⟨⟨(R u1 Z426 1),(R u128 (R u96 Z1645 96) 128),Z3337,(R u1 Z426 1)⟩,⟨Z716,(R u98 Z1943 98),Z3799,Z716⟩,⟨(R u82 Z1010 82),(R (R Z2219 u111 111) u123 123),Z3975,(R u82 Z1010 82)⟩,⟨(R (R Z1287 u73 73) u81 81),(R (R Z2620 u55 55) u59 59),(R (R Z1287 u73 73) u81 81),(R (R Z1287 u73 73) u81 81)⟩⟩,⟨⟨Z544,(R Z1768 u33 33),Z3540,Z544⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u48 Z2020 48),Z3874,(R (R (R Z775 u71 71) u95 95) u111 111)⟩,⟨(R u69 Z1069 69),(R Z2300 u61 61),Z4054,(R u69 Z1069 69)⟩,⟨Z1341,(R (R Z2724 u55 55) u61 61),Z1341,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1370,(R (R Z2752 u119 119) u125 125),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z560 u67 67) u73 73),Z1789,Z3577,(R (R Z560 u67 67) u73 73)⟩,⟨(R u48 Z786 48),Z2044,Z3882,(R u48 Z786 48)⟩,⟨(R u82 Z1109 82),(R (R Z2328 u111 111) u125 125),Z4103,(R u82 Z1109 82)⟩⟩,⟨⟨(R u69 Z275 69),Z1447,(R (R Z2934 u59 59) u61 61),(R u69 Z275 69)⟩,⟨Z613,(R u98 Z1840 98),Z3665,Z613⟩,⟨(R u82 Z907 82),(R (R Z2115 u73 73) u97 97),Z3915,(R u82 Z907 82)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R u63 (R u48 Z2390 48) 63),(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z398,(R u96 Z1528 96),(R (R u62 (R Z3201 u61 61) 62) u64 64),Z398⟩,⟨(R u69 Z658 69),(R u69 Z1898 69),Z3760,(R u69 Z658 69)⟩,⟨(R (R Z969 u67 67) u81 81),Z2170,Z3950,(R (R Z969 u67 67) u81 81)⟩,⟨Z1247,Z2488,Z1247,Z1247⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u128 (R u96 Z1652 96) 128),Z3456,(R (R Z510 u66 66) u73 73)⟩,⟨Z722,(R u7 Z1965 7),Z3827,Z722⟩,⟨Z1027,(R u48 Z2228 48),Z4018,Z1027⟩,⟨(R u18 Z1306 18),(R (R Z2645 u119 119) u123 123),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z1390 u95 95) u123 123),(R u56 Z2757 56),Z159⟩,⟨Z588,Z1799,Z3591,Z588⟩,⟨(R u48 Z795 48),Z2064,Z3886,(R u48 Z795 48)⟩,⟨(R u82 Z1120 82),(R u62 Z2339 62),Z4111,(R u82 Z1120 82)⟩⟩,⟨⟨Z287,(R Z1470 u61 61),(R (R Z2960 u123 123) u125 125),Z287⟩,⟨Z618,Z1866,Z3703,Z618⟩,⟨Z922,(R u34 Z2128 34),Z3923,Z922⟩,⟨(R u56 Z1189 56),(R u63 Z2398 63),(R u56 Z1189 56),(R u56 Z1189 56)⟩⟩,⟨⟨(R Z403 u71 71),(R Z1551 u126 126),Z3318,(R Z403 u71 71)⟩,⟨(R Z667 u73 73),(R u34 Z1916 34),Z3764,(R Z667 u73 73)⟩,⟨(R u82 Z997 82),(R Z2195 u59 59),(R (R Z3959 u60 60) u124 124),(R u82 Z997 82)⟩,⟨Z1262,Z2525,Z1262,Z1262⟩⟩,⟨⟨Z519,(R u98 Z1736 98),Z3465,Z519⟩,⟨(R u7 Z726 7),(R (R Z2006 u71 71) u111 111),Z3837,(R u7 Z726 7)⟩,⟨Z1051,Z2253,Z4038,Z1051⟩,⟨(R u82 Z1323 82),(R (R Z2671 u50 50) u60 60),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R (R Z1420 u32 32) u60 60),(R (R (R Z2800 u114 114) u120 120) u126 126),(R (R Z191 u66 66) u67 67)⟩,⟨Z595,(R u98 Z1826 98),Z3620,Z595⟩,⟨(R u96 Z811 96),Z2083,Z3900,(R u96 Z811 96)⟩,⟨(R u7 Z1132 7),Z2362,(R (R Z4122 u60 60) u124 124),(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z1496 u95 95) u125 125),(R u62 Z2972 62),(R u7 Z308 7)⟩,⟨Z630,Z1881,Z3719,Z630⟩,⟨(R Z940 u17 17),(R u98 Z2148 98),Z3930,(R Z940 u17 17)⟩,⟨(R u96 Z1213 96),(R u48 Z2436 48),(R u96 Z1213 96),(R u96 Z1213 96)⟩⟩,⟨⟨(R u1 Z421 1),(R u63 Z1571 63),Z3327,(R u1 Z421 1)⟩,⟨Z712,(R u98 Z1936 98),Z3784,Z712⟩,⟨(R u82 Z1007 82),Z2205,Z3969,(R u82 Z1007 82)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2594,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨Z528,Z1751,Z3505,Z528⟩,⟨Z751,Z2011,Z3866,Z751⟩,⟨(R u69 Z1059 69),Z2276,Z4045,(R u69 Z1059 69)⟩,⟨(R u82 Z1332 82),Z2706,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R u96 Z1426 96),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u69 (R u65 Z237 65) 69)⟩,⟨Z605,(R u98 Z1836 98),Z3641,Z605⟩,⟨(R u96 Z820 96),Z2096,Z3907,(R u96 Z820 96)⟩,⟨Z1156,(R (R Z2379 u112 112) u126 126),(R (R Z4131 u60 60) u124 124),Z1156⟩⟩,⟨⟨(R u7 Z318 7),(R u62 Z1507 62),(R (R (R Z3017 u114 114) u124 124) u126 126),(R u7 Z318 7)⟩,⟨Z647,(R u69 Z1888 69),Z3739,Z647⟩,⟨Z961,(R u98 Z2157 98),Z3940,Z961⟩,⟨(R Z1231 u120 120),(R (R u48 Z2458 48) u64 64),(R Z1231 u120 120),(R Z1231 u120 120)⟩⟩,⟨⟨Z460,(R u128 (R u96 Z1647 96) 128),Z3339,Z460⟩,⟨Z718,(R u98 Z1948 98),Z3803,Z718⟩,⟨(R u82 Z1012 82),(R (R Z2221 u111 111) u123 123),Z3976,(R u82 Z1012 82)⟩,⟨Z1288,Z2623,Z1288,Z1288⟩⟩,⟨⟨Z545,(R Z1769 u33 33),Z3543,Z545⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u56 (R u48 Z2025 48) 56),Z3875,(R (R (R Z776 u71 71) u95 95) u111 111)⟩,⟨(R u18 Z1081 18),(R (R Z2323 u111 111) u125 125),Z4055,(R u18 Z1081 18)⟩,⟨(R Z1364 u59 59),(R (R Z2726 u55 55) u61 61),(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1375,Z2753,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z562 u67 67) u73 73),(R (R Z1794 u67 67) u97 97),Z3579,(R (R Z562 u67 67) u73 73)⟩,⟨Z788,(R (R Z2061 u112 112) u120 120),Z3883,Z788⟩,⟨(R u82 Z1113 82),Z2329,Z4104,(R u82 Z1113 82)⟩⟩,⟨⟨(R u69 Z276 69),Z1455,(R (R Z2938 u59 59) u61 61),(R u69 Z276 69)⟩,⟨Z614,(R u98 Z1841 98),Z3670,Z614⟩,⟨(R u82 Z910 82),(R u34 Z2119 34),(R (R Z3916 u60 60) u124 124),(R u82 Z910 82)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R u63 (R u48 Z2392 48) 63),(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R Z400 u71 71),(R u96 Z1529 96),(R u63 Z3246 63),(R Z400 u71 71)⟩,⟨(R u69 Z659 69),Z1905,Z3761,(R u69 Z659 69)⟩,⟨Z970,Z2174,Z3951,Z970⟩,⟨Z1248,Z2499,Z1248,Z1248⟩⟩,⟨⟨Z512,(R u96 (R Z1653 u95 95) 96),Z3460,Z512⟩,⟨Z723,(R u7 Z1971 7),Z3829,Z723⟩,⟨Z1032,(R u48 Z2230 48),Z4023,Z1032⟩,⟨(R u82 Z1316 82),(R (R Z2646 u119 119) u123 123),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨Z184,(R (R Z1392 u95 95) u123 123),(R u62 (R u56 Z2767 56) 62),Z184⟩,⟨Z590,(R u34 Z1800 34),Z3595,Z590⟩,⟨(R u96 Z806 96),Z2065,Z3895,(R u96 Z806 96)⟩,⟨(R u82 Z1121 82),(R u62 (R u48 Z2341 48) 62),(R (R Z4112 u60 60) u124 124),(R u82 Z1121 82)⟩⟩,⟨⟨Z288,(R Z1471 u61 61),(R (R Z2961 u123 123) u125 125),Z288⟩,⟨Z621,(R (R Z1874 u5 5) u33 33),Z3704,Z621⟩,⟨Z934,(R u34 Z2131 34),Z3924,Z934⟩,⟨(R u56 Z1192 56),(R u63 Z2399 63),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨Z405,(R u63 Z1566 63),Z3321,Z405⟩,⟨Z694,(R u34 Z1918 34),Z3765,Z694⟩,⟨(R u82 Z998 82),(R Z2196 u59 59),Z3963,(R u82 Z998 82)⟩,⟨Z1265,(R (R (R Z2537 u81 81) u97 97) u114 114),Z1265,Z1265⟩⟩,⟨⟨Z522,(R u98 Z1739 98),Z3467,Z522⟩,⟨(R u7 Z729 7),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3848,(R u7 Z729 7)⟩,⟨(R u69 Z1052 69),Z2258,Z4039,(R u69 Z1052 69)⟩,⟨(R u82 Z1325 82),(R (R (R Z2694 u114 114) u120 120) u124 124),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u96 Z1421 96),(R (R (R Z2801 u114 114) u120 120) u126 126),(R u69 (R u65 Z225 65) 69)⟩,⟨Z599,(R u98 Z1827 98),Z3632,Z599⟩,⟨Z814,(R Z2086 u33 33),Z3901,Z814⟩,⟨(R u7 Z1137 7),Z2364,Z4127,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z1497 u95 95) u125 125),(R (R Z2989 u50 50) u60 60),(R u7 Z309 7)⟩,⟨Z631,(R u69 Z1882 69),Z3722,Z631⟩,⟨Z948,(R u98 Z2151 98),Z3934,Z948⟩,⟨(R u96 Z1216 96),(R u48 Z2448 48),(R u96 Z1216 96),(R u96 Z1216 96)⟩⟩,⟨⟨(R u1 Z423 1),(R u63 Z1572 63),Z3333,(R u1 Z423 1)⟩,⟨Z714,(R u98 Z1937 98),Z3787,Z714⟩,⟨(R u82 Z1008 82),Z2211,Z3970,(R u82 Z1008 82)⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2616 u55 55) u59 59),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z529,Z1763,Z3524,Z529⟩,⟨(R (R Z771 u71 71) u95 95),(R u48 Z2013 48),Z3868,(R (R Z771 u71 71) u95 95)⟩,⟨(R u69 Z1063 69),(R Z2297 u61 61),(R (R Z4048 u60 60) u124 124),(R u69 Z1063 69)⟩,⟨(R u82 Z1334 82),(R (R Z2721 u55 55) u61 61),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z1428,(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u69 (R u65 Z238 65) 69)⟩,⟨Z607,(R u98 Z1837 98),Z3644,Z607⟩,⟨(R Z825 u112 112),Z2102,Z3908,(R Z825 u112 112)⟩,⟨(R (R Z1176 u71 71) u95 95),(R (R Z2381 u112 112) u126 126),(R (R Z4156 u60 60) u124 124),(R (R Z1176 u71 71) u95 95)⟩⟩,⟨⟨(R u7 Z320 7),(R u62 Z1509 62),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R u7 Z320 7)⟩,⟨(R u69 Z652 69),Z1892,Z3756,(R u69 Z652 69)⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z2160 98),Z3944,(R (R Z964 u67 67) u81 81)⟩,⟨Z1235,(R (R u48 Z2459 48) u64 64),Z1235,Z1235⟩⟩,⟨⟨Z472,(R u128 (R u96 Z1648 96) 128),Z3341,Z472⟩,⟨Z719,Z1955,Z3806,Z719⟩,⟨Z1021,(R (R Z2222 u111 111) u123 123),Z3978,Z1021⟩,⟨(R u18 Z1290 18),Z2636,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z548,Z1777,Z3560,Z548⟩,⟨Z777,(R u56 (R u48 Z2028 48) 56),Z3878,Z777⟩,⟨(R u18 Z1087 18),(R Z2324 u111 111),Z4059,(R u18 Z1087 18)⟩,⟨(R Z1366 u59 59),(R (R Z2747 u119 119) u125 125),(R Z1366 u59 59),(R Z1366 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1381,(R u62 (R u56 Z2755 56) 62),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z564 u67 67) u73 73),(R (R Z1795 u67 67) u97 97),Z3586,(R (R Z564 u67 67) u73 73)⟩,⟨(R u48 Z790 48),(R (R Z2062 u112 112) u120 120),Z3884,(R u48 Z790 48)⟩,⟨(R u82 Z1115 82),(R u62 (R u48 Z2332 48) 62),Z4108,(R u82 Z1115 82)⟩⟩,⟨⟨(R u69 Z281 69),Z1464,Z2958,(R u69 Z281 69)⟩,⟨Z616,Z1850,Z3680,Z616⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2122 34),Z3918,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1182,(R u63 Z2394 63),Z1182,Z1182⟩⟩,⟨⟨(R Z401 u71 71),(R u96 Z1538 96),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),(R Z401 u71 71)⟩,⟨Z660,(R u34 Z1906 34),Z3762,Z660⟩,⟨(R u18 Z972 18),Z2192,Z3955,(R u18 Z972 18)⟩,⟨Z1251,(R (R (R Z2512 u17 17) u33 33) u50 50),Z1251,Z1251⟩⟩,⟨⟨Z516,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3462,Z516⟩,⟨Z724,(R Z1979 u55 55),Z3830,Z724⟩,⟨Z1038,(R u48 Z2236 48),(R (R Z4032 u60 60) u124 124),Z1038⟩,⟨(R u82 Z1319 82),(R u56 Z2653 56),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1393 u95 95) u123 123),(R u62 (R u56 Z2768 56) 62),Z185⟩,⟨Z593,(R u34 Z1801 34),Z3596,Z593⟩,⟨Z808,Z2076,Z3896,Z808⟩,⟨Z1126,(R u62 (R u48 Z2343 48) 62),Z4114,Z1126⟩⟩,⟨⟨(R Z299 u66 66),(R Z1473 u61 61),(R (R Z2964 u123 123) u125 125),(R Z299 u66 66)⟩,⟨Z622,(R (R Z1875 u5 5) u33 33),Z3706,Z622⟩,⟨Z935,(R u34 Z2137 34),Z3928,Z935⟩,⟨(R u96 Z1210 96),(R u63 Z2401 63),(R u96 Z1210 96),(R u96 Z1210 96)⟩⟩,⟨⟨(R u1 Z408 1),(R u63 Z1568 63),Z3323,(R u1 Z408 1)⟩,⟨Z695,(R u34 Z1922 34),Z3773,Z695⟩,⟨(R u82 Z999 82),Z2198,Z3964,(R u82 Z999 82)⟩,⟨Z1268,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1268,Z1268⟩⟩,⟨⟨Z524,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3488,Z524⟩,⟨(R u7 Z735 7),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3854,(R u7 Z735 7)⟩,⟨(R u69 Z1057 69),(R (R Z2270 u112 112) u124 124),Z4040,(R u69 Z1057 69)⟩,⟨(R u82 Z1328 82),(R (R (R Z2699 u114 114) u120 120) u124 124),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1423,(R (R (R Z2805 u114 114) u120 120) u126 126),(R u69 (R u65 Z226 65) 69)⟩,⟨Z600,(R u98 Z1828 98),Z3633,Z600⟩,⟨(R u96 Z815 96),(R Z2089 u33 33),Z3902,(R u96 Z815 96)⟩,⟨(R u7 Z1141 7),(R (R Z2376 u112 112) u126 126),Z4128,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z1499 u95 95) u125 125),Z3001,(R u7 Z310 7)⟩,⟨Z634,Z1886,Z3733,Z634⟩,⟨Z950,(R u98 Z2152 98),Z3935,Z950⟩,⟨(R u96 Z1222 96),(R u48 Z2453 48),(R u96 Z1222 96),(R u96 Z1222 96)⟩⟩,⟨⟨(R u1 Z424 1),(R u63 Z1573 63),Z3335,(R u1 Z424 1)⟩,⟨Z715,(R u98 Z1942 98),Z3789,Z715⟩,⟨(R u82 Z1009 82),(R (R Z2217 u111 111) u123 123),Z3971,(R u82 Z1009 82)⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2619 u55 55) u59 59),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z531,Z1766,Z3536,Z531⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u56 (R u48 Z2019 48) 56),Z3873,(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨(R u69 Z1065 69),(R Z2299 u61 61),Z4053,(R u69 Z1065 69)⟩,⟨Z1337,(R (R Z2722 u55 55) u61 61),Z1337,Z1337⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),(R u96 Z1432 96),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u69 (R u65 Z239 65) 69)⟩,⟨Z611,(R u98 Z1838 98),Z3651,Z611⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2112 u73 73) u97 97),Z3912,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u63 (R u48 Z2385 48) 63),(R (R Z4160 u60 60) u124 124),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u7 (R Z323 u5 5) 7),(R u62 Z1510 62),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u7 (R Z323 u5 5) 7)⟩,⟨(R u69 Z653 69),(R u69 Z1893 69),Z3758,(R u69 Z653 69)⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z2161 98),Z3945,(R (R Z966 u67 67) u81 81)⟩,⟨Z1236,(R (R u48 Z2460 48) u64 64),Z1236,Z1236⟩⟩,⟨⟨Z497,(R u128 (R u96 Z1650 96) 128),Z3385,Z497⟩,⟨Z720,Z1958,Z3823,Z720⟩,⟨Z1023,Z2223,(R (R Z3979 u60 60) u124 124),Z1023⟩,⟨(R u18 Z1293 18),(R (R Z2641 u119 119) u123 123),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩,⟨⟨Z557,Z1778,Z3572,Z557⟩,⟨(R u48 Z781 48),(R u56 (R u48 Z2031 48) 56),Z3880,(R u48 Z781 48)⟩,⟨(R u82 Z1103 82),(R (R Z2325 u111 111) u125 125),Z4060,(R u82 Z1103 82)⟩,⟨(R Z1367 u59 59),(R (R Z2748 u119 119) u125 125),(R Z1367 u59 59),(R Z1367 u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
