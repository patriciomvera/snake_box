import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s1872407 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 132505178595473) (lf 3539307) (lf 1161964990027153414)) (node (lf 2214797329) (lf 990912328639266970) (lf 1876142) (lf 2214797329)) (node (lf 132503030849709) (lf 129207784521898) (lf 132503030849709) (lf 132503030849709)) (node (lf 811075) (lf 3449251) (lf 811075) (lf 811075))) (node (node (lf 114910844690577) (lf 133055538446547) (lf 3408249) (lf 114910844690577)) (node (lf 1876141) (lf 1585320401323098192) (lf 1523813) (lf 1876141)) (node (lf 7852236853) (lf 16175177937) (lf 7852236853) (lf 7852236853)) (node (lf 117661570236615) (lf 3350935) (lf 117661570236615) (lf 117661570236615))) (node (node (lf 31338296188951) (lf 12617969311018801217558) (lf 9664225296) (lf 31338296188951)) (node (lf 12416589993) (lf 1876195) (lf 119860592590926) (lf 12416589993)) (node (lf 1515577) (lf 1099011914909499570) (lf 1515577) (lf 1515577)) (node (lf 14698520779) (lf 3342675) (lf 14698520779) (lf 14698520779))) (node (node (lf 14698373275) (lf 66526426882121) (lf 12483526684) (lf 14698373275)) (node (lf 1417261) (lf 66527500755017) (lf 136354072559706) (lf 1417261)) (node (lf 103366643761306) (lf 16712016057) (lf 103366643761306) (lf 103366643761306)) (node (lf 13893189830) (lf 3440993) (lf 13893189830) (lf 13893189830)))) (node (node (node (lf 1269901) (lf 50033618231379) (lf 3408241) (lf 1269901)) (node (lf 10805813393) (lf 1810525) (lf 16241770610) (lf 10805813393)) (node (lf 132503030800529) (lf 7584194605) (lf 132503030800529) (lf 132503030800529)) (node (lf 1876169) (lf 3244303) (lf 1876169) (lf 1876169))) (node (node (lf 5570224147) (lf 7852433429) (lf 3219847) (lf 5570224147)) (node (lf 1324080283297005574) (lf 15101304993) (lf 16107651184) (lf 1324080283297005574)) (node (lf 16443154611) (lf 16174948529) (lf 16443154611) (lf 16443154611)) (node (lf 14027399367) (lf 3473729) (lf 14027399367) (lf 14027399367))) (node (node (lf 7969822190145161576596) (lf 119311441748119) (lf 85772107743256) (lf 7969822190145161576596)) (node (lf 15637749897) (lf 1612345848116297798) (lf 123159664394326) (lf 15637749897)) (node (lf 11511308765289616048152) (lf 8121131093) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1679437) (lf 3473751) (lf 1679437) (lf 1679437))) (node (node (lf 85837127663781805736280084) (lf 136903762043093) (lf 123155772080156) (lf 85837127663781805736280084)) (node (lf 15906218155) (lf 8855486620552901755048) (lf 131956428636256) (lf 15906218155)) (node (lf 499741) (lf 208914994659388) (lf 499741) (lf 499741)) (node (lf 53331750412361) (lf 3539297) (lf 53331750412361) (lf 53331750412361)))) (node (node (node (lf 1663147) (lf 102158438020455122562727954) (lf 3506545) (lf 1663147)) (node (lf 15100813457) (lf 6510321749) (lf 14362787926) (lf 15100813457)) (node (lf 133602945179827) (lf 130307900154029) (lf 133602945179827) (lf 133602945179827)) (node (lf 1630279) (lf 3326235) (lf 1630279) (lf 1630279))) (node (node (lf 47830433718291) (lf 14295916693) (lf 3441021) (lf 47830433718291)) (node (lf 100067236446375) (lf 1859683) (lf 14362001475) (lf 100067236446375)) (node (lf 101717107957927) (lf 1666395641519816754) (lf 101717107957927) (lf 101717107957927)) (node (lf 15638077641) (lf 3178821) (lf 15638077641) (lf 15638077641))) (node (node (lf 155033018785810) (lf 118761685827734) (lf 113259898847256) (lf 155033018785810)) (node (lf 129204361732267) (lf 127558852821190) (lf 131955757547606) (lf 129204361732267)) (node (lf 136901614297257) (lf 134706483601589) (lf 136901614297257) (lf 136901614297257)) (node (lf 15906513101) (lf 3391835) (lf 15906513101) (lf 15906513101))) (node (node (lf 10805797015) (lf 123709622493337) (lf 1491118) (lf 10805797015)) (node (lf 96768768688294) (lf 1630362445917470762) (lf 15705350250) (lf 96768768688294)) (node (lf 499769) (lf 2040033) (lf 499769) (lf 499769)) (node (lf 62127843434513) (lf 3424615) (lf 62127843434513) (lf 62127843434513)))) (node (node (node (lf 5301739527) (lf 133605361377491) (lf 3473779) (lf 5301739527)) (node (lf 1417385) (lf 123709890977949) (lf 13825949774) (lf 1417385)) (node (lf 133053122248883) (lf 1657386792527921232) (lf 133053122248883) (lf 133053122248883)) (node (lf 56630687883271) (lf 3195173) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 14429659287) (lf 14832803989) (lf 3383707) (lf 14429659287)) (node (lf 11879653543) (lf 128658297356515) (lf 15704342595) (lf 11879653543)) (node (lf 101167352135846) (lf 133605898215603) (lf 101167352135846) (lf 101167352135846)) (node (lf 58829979639883) (lf 3359055) (lf 58829979639883) (lf 58829979639883))) (node (node (lf 12550643867) (lf 66526426882133) (lf 15369175064) (lf 12550643867)) (node (lf 129205167055019) (lf 1908841) (lf 15369715802) (lf 129205167055019)) (node (lf 103916399648939) (lf 1693419988130267192) (lf 103916399648939) (lf 103916399648939)) (node (lf 1504246261309063238) (lf 3539291) (lf 1504246261309063238) (lf 1504246261309063238))) (node (node (lf 1261718) (lf 1558296054712582170) (lf 14362722390) (lf 1261718)) (node (lf 1450033) (lf 129758144512202) (lf 133056342933606) (lf 1450033)) (node (lf 1441184869865881632) (lf 3227907) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 123709085573321) (lf 3391851) (lf 123709085573321) (lf 123709085573321))))) (node (node (node (node (lf 188423) (lf 123709085556881) (lf 3309933) (lf 188423)) (node (lf 6509830169) (lf 120960977617050) (lf 15436464230) (lf 6509830169)) (node (lf 97318524493969) (lf 1941613) (lf 97318524493969) (lf 97318524493969)) (node (lf 696397) (lf 3482023) (lf 696397) (lf 696397))) (node (node (lf 936845489248239752) (lf 1744981) (lf 3424633) (lf 936845489248239752)) (node (lf 1876149) (lf 1585320401323098144) (lf 1876154) (lf 1876149)) (node (lf 12416622771) (lf 16175177905) (lf 12416622771) (lf 12416622771)) (node (lf 126457663258823) (lf 3375425) (lf 126457663258823) (lf 126457663258823))) (node (node (lf 84628054252200188107210772) (lf 1540279456911474710) (lf 119856431841296) (lf 84628054252200188107210772)) (node (lf 15637815465) (lf 1908965) (lf 133054732320846) (lf 15637815465)) (node (lf 3825639449) (lf 133605831098546) (lf 3825639449) (lf 3825639449)) (node (lf 14698537163) (lf 3359063) (lf 14698537163) (lf 14698537163))) (node (node (lf 14698373275) (lf 66526426882073) (lf 10469531676) (lf 14698373275)) (node (lf 7315365933) (lf 136905372803303) (lf 15369764960) (lf 7315365933)) (node (lf 102816283967642) (lf 1121530463204868280) (lf 102816283967642) (lf 102816283967642)) (node (lf 1712209) (lf 3473761) (lf 1712209) (lf 1712209)))) (node (node (node (lf 1400973) (lf 63228026216531) (lf 3441009) (lf 1400973)) (node (lf 15100813469) (lf 6510321755) (lf 16644423800) (lf 15100813469)) (node (lf 1080961228892078224) (lf 110016382146554406048989228) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1745101) (lf 3277079) (lf 1745101) (lf 1745101))) (node (node (lf 15944596496403) (lf 14564368595) (lf 3375485) (lf 15944596496403)) (node (lf 100617059377319) (lf 15101272225) (lf 16241868914) (lf 100617059377319)) (node (lf 12685090997) (lf 1085497268139327664) (lf 12685090997) (lf 12685090997)) (node (lf 14564270279) (lf 3506497) (lf 14564270279) (lf 14564270279))) (node (node (lf 7969822186296669536392) (lf 118211661586583) (lf 11678187544) (lf 7969822186296669536392)) (node (lf 1400875) (lf 1612345848116297766) (lf 15369683030) (lf 1400875)) (node (lf 101717107974297) (lf 7852433461) (lf 101717107974297) (lf 101717107974297)) (node (lf 7315497035) (lf 3490135) (lf 7315497035) (lf 7315497035))) (node (node (lf 121508719763613) (lf 119311441764505) (lf 15369207836) (lf 121508719763613)) (node (lf 12685025453) (lf 9150666052578913616040) (lf 133055940280416) (lf 12685025453)) (node (lf 103916399665309) (lf 208914457788476) (lf 103916399665309) (lf 103916399665309)) (node (lf 62127843434569) (lf 3162467) (lf 62127843434569) (lf 62127843434569)))) (node (node (node (lf 111062084173964) (lf 120410953392339) (lf 3539313) (lf 111062084173964)) (node (lf 123705863905425) (lf 6510321693) (lf 1876150) (lf 123705863905425)) (node (lf 133603213615283) (lf 1080994218402152652) (lf 133603213615283) (lf 133603213615283)) (node (lf 56630687899719) (lf 3490077) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 47830433718279) (lf 14832836821) (lf 3473789) (lf 47830433718279)) (node (lf 126455515512999) (lf 63229100089443) (lf 14630469699) (lf 126455515512999)) (node (lf 101717107957911) (lf 1666395090623021106) (lf 101717107957911) (lf 101717107957911)) (node (lf 15638012041) (lf 3293509) (lf 15638012041) (lf 15638012041))) (node (node (lf 1286299) (lf 118211594469526) (lf 117657945423896) (lf 1286299)) (node (lf 12550774955) (lf 127558852821158) (lf 133055269191766) (lf 12550774955)) (node (lf 136901614297241) (lf 1117027413064843444) (lf 136901614297241) (lf 136901614297241)) (node (lf 15906611405) (lf 3440987) (lf 15906611405) (lf 15906611405))) (node (node (lf 10738679958) (lf 1794139) (lf 1523886) (lf 10738679958)) (node (lf 11812593834) (lf 1630361895557480490) (lf 16108003440) (lf 11812593834)) (node (lf 499761) (lf 1974497) (lf 499761) (lf 499761)) (node (lf 62128917192721) (lf 3457383) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 18119524358) (lf 119861130461395) (lf 3506547) (lf 18119524358)) (node (lf 1482921) (lf 123709890928797) (lf 14362820694) (lf 1482921)) (node (lf 133053390684339) (lf 1657386792527921200) (lf 133053390684339) (lf 133053390684339)) (node (lf 118211393167559) (lf 3309861) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 118209782161559) (lf 16443416725) (lf 83572547584016) (lf 118209782161559)) (node (lf 12416524455) (lf 133056343867619) (lf 16107044931) (lf 12416524455)) (node (lf 101167352135830) (lf 134156727894226) (lf 101167352135830) (lf 101167352135830)) (node (lf 12175328519691929477186) (lf 3408207) (lf 12175328519691929477186) (lf 12175328519691929477186))) (node (node (lf 120409073885339) (lf 53332287348809) (lf 133051108442136) (lf 120409073885339)) (node (lf 15772016811) (lf 66528037642343) (lf 126458467762266) (lf 15772016811)) (node (lf 846779546229620890) (lf 1693419988130136120) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 114912858300615) (lf 3318163) (lf 114912858300615) (lf 114912858300615))) (node (node (lf 1318945) (lf 1558295504352788506) (lf 14631157850) (lf 1318945)) (node (lf 7583703081) (lf 129758144512170) (lf 133057014022256) (lf 7583703081)) (node (lf 581699) (lf 3260675) (lf 581699) (lf 581699)) (node (lf 132505178595529) (lf 3441003) (lf 132505178595529) (lf 132505178595529))))) (node (node (node (node (lf 2617434119) (lf 8855378520966094717072) (lf 3285391) (lf 2617434119)) (node (lf 6509830161) (lf 120960977551514) (lf 15704899690) (lf 6509830161)) (node (lf 132503030849705) (lf 7584194667) (lf 132503030849705) (lf 132503030849705)) (node (lf 11953940565911115726914) (lf 3547567) (lf 11953940565911115726914) (lf 11953940565911115726914))) (node (node (lf 936845490254913676) (lf 7852433491) (lf 3449251) (lf 936845490254913676)) (node (lf 125356406571176) (lf 1585320401323032608) (lf 15436562534) (lf 125356406571176)) (node (lf 12685058227) (lf 16175145137) (lf 12685058227) (lf 12685058227)) (node (lf 126458200129735) (lf 3408193) (lf 126458200129735) (lf 126458200129735))) (node (node (lf 84628054252200188107210760) (lf 1540279456911376406) (lf 123154966773776) (lf 84628054252200188107210760)) (node (lf 12416524425) (lf 1941733) (lf 136353267253326) (lf 12416524425)) (node (lf 3825541145) (lf 2007157) (lf 3825541145) (lf 3825541145)) (node (lf 15772278987) (lf 3408215) (lf 15772278987) (lf 15772278987))) (node (node (lf 1286173) (lf 66526963769369) (lf 117658213859356) (lf 1286173)) (node (lf 11879686315) (lf 132506789404841) (lf 126458870415456) (lf 11879686315)) (node (lf 1548349) (lf 208914994790492) (lf 1548349) (lf 1548349)) (node (lf 53331750412365) (lf 3490145) (lf 53331750412365) (lf 53331750412365)))) (node (node (node (lf 1400987) (lf 50033618214931) (lf 3457393) (lf 1400987)) (node (lf 10805780625) (lf 53332555816989) (lf 1523894) (lf 10805780625)) (node (lf 1466419) (lf 132507057873101) (lf 1466419) (lf 1466419)) (node (lf 1876181) (lf 3522841) (lf 1876181) (lf 1876181))) (node (node (lf 116560313417877) (lf 14832804051) (lf 3391869) (lf 116560313417877)) (node (lf 127005875314855) (lf 15101206689) (lf 16644522104) (lf 127005875314855)) (node (lf 16443187381) (lf 1990771) (lf 16443187381) (lf 16443187381)) (node (lf 15638012103) (lf 3522881) (lf 15638012103) (lf 15638012103))) (node (node (lf 1269787) (lf 118761685926086) (lf 12483493912) (lf 1269787)) (node (lf 102816082665643) (lf 1612345848116068390) (lf 126458199326806) (lf 102816082665643)) (node (lf 136901614297269) (lf 136905641320661) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832738507) (lf 3539287) (lf 14832738507) (lf 14832738507))) (node (node (lf 8117288054694580748428) (lf 119311441666201) (lf 1425443) (lf 8117288054694580748428)) (node (lf 15906250925) (lf 1925227) (lf 136354475212896) (lf 15906250925)) (node (lf 103916399599773) (lf 1711431637323710524) (lf 103916399599773) (lf 103916399599773)) (node (lf 62128917192783) (lf 3309923) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 11611021453) (lf 133605092925651) (lf 3359091) (lf 11611021453)) (node (lf 1008894837687255184) (lf 123709890978005) (lf 16241836146) (lf 1008894837687255184)) (node (lf 133603213631667) (lf 1080994217999302828) (lf 133603213631667) (lf 133603213631667)) (node (lf 56630687948871) (lf 3522845) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1252013892092182534) (lf 16443449557) (lf 3506557) (lf 1252013892092182534)) (node (lf 1384489) (lf 106994141370980030466244642) (lf 15033172035) (lf 1384489)) (node (lf 101717107859607) (lf 134706483716307) (lf 101717107859607) (lf 101717107859607)) (node (lf 1663051) (lf 3342661) (lf 1663051) (lf 1663051))) (node (node (lf 12550643867) (lf 1777753) (lf 119856968712216) (lf 12550643867)) (node (lf 129205167038635) (lf 127558852591782) (lf 136353804124246) (lf 129205167038635)) (node (lf 833265998702641304) (lf 2039929) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 15906480269) (lf 3473755) (lf 15906480269) (lf 15906480269))) (node (node (lf 1310874) (lf 1558296054712647754) (lf 1425475) (lf 1310874)) (node (lf 11812593830) (lf 130307900334283) (lf 16242221170) (lf 11812593830)) (node (lf 466993) (lf 16644964576) (lf 466993) (lf 466993)) (node (lf 123709085573325) (lf 3506535) (lf 123709085573325) (lf 123709085573325)))) (node (node (node (lf 1187857) (lf 133055269994707) (lf 3252619) (lf 1187857)) (node (lf 1876137) (lf 123709890863261) (lf 14631256154) (lf 1876137)) (node (lf 1482805) (lf 1657386792527724592) (lf 1482805) (lf 1482805)) (node (lf 127007486189767) (lf 3309863) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 14429905047) (lf 1761367) (lf 11678122000) (lf 14429905047)) (node (lf 11342766217) (lf 133056612303075) (lf 16643981379) (lf 11342766217)) (node (lf 101167352037526) (lf 134156727894194) (lf 101167352037526) (lf 101167352037526)) (node (lf 129206509478091) (lf 3440975) (lf 129206509478091) (lf 129206509478091))) (node (node (lf 1532059) (lf 66526963769431) (lf 136349643374616) (lf 1532059)) (node (lf 15772115115) (lf 62129454243913) (lf 128657491050586) (lf 15772115115)) (node (lf 103366643826858) (lf 1693419987324829752) (lf 103366643826858) (lf 103366643826858)) (node (lf 13960339658) (lf 3375457) (lf 13960339658) (lf 13960339658))) (node (node (lf 2214830105) (lf 121510733439179) (lf 15033811040) (lf 2214830105)) (node (lf 7583703057) (lf 129758144315562) (lf 136355683172466) (lf 7583703057)) (node (lf 614467) (lf 3293443) (lf 614467) (lf 614467)) (node (lf 132506252353743) (lf 3457387) (lf 132506252353743) (lf 132506252353743))))) (node (node (node (node (lf 109962438312073) (lf 1728595) (lf 3375473) (lf 109962438312073)) (node (lf 10805813401) (lf 120410617757850) (lf 16107552880) (lf 10805813401)) (node (lf 132503030849681) (lf 7584194637) (lf 132503030849681) (lf 132503030849681)) (node (lf 1745097) (lf 3383707) (lf 1745097) (lf 1745097))) (node (node (lf 7674638256168252833928) (lf 7852466261) (lf 3187075) (lf 7674638256168252833928)) (node (lf 1368103) (lf 1585320401054597152) (lf 15704997994) (lf 1368103)) (node (lf 12148170901) (lf 132506789224625) (lf 12148170901) (lf 12148170901)) (node (lf 7047028745) (lf 3440961) (lf 7047028745) (lf 7047028745))) (node (node (lf 101715631349911) (lf 1540278906820018198) (lf 136349106503696) (lf 101715631349911)) (node (lf 15637881001) (lf 2007269) (lf 119861129461846) (lf 15637881001)) (node (lf 8120639513) (lf 8121131123) (lf 8120639513) (lf 8120639513)) (node (lf 15772377291) (lf 3424599) (lf 15772377291) (lf 15772377291))) (node (node (lf 33537319477275) (lf 123709622509781) (lf 119857237147676) (lf 33537319477275)) (node (lf 12684992683) (lf 136904835915945) (lf 128657893703776) (lf 12684992683)) (node (lf 499757) (lf 208914994790460) (lf 499757) (lf 499757)) (node (lf 62127843434573) (lf 3514795) (lf 62127843434573) (lf 62127843434573)))) (node (node (node (lf 1663131) (lf 63227757748243) (lf 3482023) (lf 1663131)) (node (lf 15100813465) (lf 6241869853) (lf 1491011) (lf 15100813465)) (node (lf 102816619602099) (lf 132507057873069) (lf 102816619602099) (lf 102816619602099)) (node (lf 125358554317000) (lf 3244315) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 1237015) (lf 16443416787) (lf 3416479) (lf 1237015)) (node (lf 127005875364007) (lf 1013430876934635680) (lf 13825065027) (lf 127005875364007)) (node (lf 16443220149) (lf 1666395641519816786) (lf 16443220149) (lf 16443220149)) (node (lf 13490512009) (lf 3547567) (lf 13490512009) (lf 13490512009))) (node (node (lf 50029725442067) (lf 118761685926038) (lf 10201096216) (lf 50029725442067)) (node (lf 11745468587) (lf 1612345298024710182) (lf 128657222615126) (lf 11745468587)) (node (lf 101717107875993) (lf 136905641320629) (lf 101717107875993) (lf 101717107875993)) (node (lf 15906480331) (lf 3359067) (lf 15906480331) (lf 15906480331))) (node (node (lf 8117414157133615939732) (lf 136903762043033) (lf 1523747) (lf 8117414157133615939732)) (node (lf 15906349229) (lf 1630362445917470794) (lf 15436914790) (lf 15906349229)) (node (lf 103915929829532) (lf 2040049) (lf 103915929829532) (lf 103915929829532)) (node (lf 53331750412305) (lf 3359079) (lf 53331750412305) (lf 53331750412305)))) (node (node (node (lf 11611119757) (lf 133605361361107) (lf 3424627) (lf 11611119757)) (node (lf 10773348927599370633250) (lf 123709890977997) (lf 1523779) (lf 10773348927599370633250)) (node (lf 102266796671155) (lf 1974385) (lf 102266796671155) (lf 102266796671155)) (node (lf 47834057990151) (lf 3178789) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 12282175639) (lf 16443482325) (lf 3539325) (lf 12282175639)) (node (lf 7046766601) (lf 133606435250403) (lf 15435874371) (lf 7046766601)) (node (lf 100617327796375) (lf 134706483716275) (lf 100617327796375) (lf 100617327796375)) (node (lf 50033081294923) (lf 3342667) (lf 50033081294923) (lf 50033081294923))) (node (node (lf 14698127515) (lf 53332287348821) (lf 123155503644696) (lf 14698127515)) (node (lf 12550791339) (lf 127008761233574) (lf 123159932829786) (lf 12550791339)) (node (lf 1116994424494424216) (lf 1693419988130267224) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1695823) (lf 3490139) (lf 1695823) (lf 1695823))) (node (node (lf 1310870) (lf 1558296054712647706) (lf 13825851470) (lf 1310870)) (node (lf 11745444006) (lf 130307900334251) (lf 16644874360) (lf 11745444006)) (node (lf 466977) (lf 3162371) (lf 466977) (lf 466977)) (node (lf 132505178595533) (lf 3359083) (lf 132505178595533) (lf 132505178595533)))) (node (node (node (lf 3288604689) (lf 133055538430163) (lf 3375481) (lf 3288604689)) (node (lf 1482925) (lf 1843297) (lf 15033909344) (lf 1482925)) (node (lf 7852204085) (lf 1657386792259289136) (lf 7852204085) (lf 7852204085)) (node (lf 127008023109831) (lf 3211577) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1253401) (lf 1540279456911474758) (lf 12483428368) (lf 1253401)) (node (lf 15637749927) (lf 893029) (lf 117661569302606) (lf 15637749927)) (node (lf 100617260679318) (lf 134156727763122) (lf 100617260679318) (lf 100617260679318)) (node (lf 129207314784459) (lf 3490127) (lf 129207314784459) (lf 129207314784459))) (node (node (lf 1794203) (lf 53332287348761) (lf 11678220316) (lf 1794203)) (node (lf 1053944579064430763) (lf 62129454243881) (lf 133055537627226) (lf 1053944579064430763)) (node (lf 103366643826842) (lf 16712114361) (lf 103366643826842) (lf 103366643826842)) (node (lf 13960339654) (lf 3408225) (lf 13960339654) (lf 13960339654))) (node (node (lf 6509830173) (lf 120960977617098) (lf 1425509) (lf 6509830173)) (node (lf 97318524526737) (lf 1062978719843958954) (lf 97318524526737) (lf 97318524526737)) (node (lf 680003) (lf 3326211) (lf 680003) (lf 680003)) (node (lf 123709085573265) (lf 3506539) (lf 123709085573265) (lf 123709085573265))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x76227fc0fd0879 0x6a40ee450183da 0x13fc18f450383c2 0x141e21c83ee8a0b) (w 0x142627282db09d9 0x108a1c2c3850759 0x109420543ad884a 0x9b40c7450b8846)) (q (w 0x143621283e084db 0x1446153850f8846 0xd6a289c2db06ad 0x107a28ac3810846) (w 0x144c16485178a0e 0xf6c1cd451985b6 0x146e0c280970766 0xbaa1f9c38307e5))) (q (q (w 0x10e420340bf817e 0x78428181a48a3b 0x147e06c80f68a07 0x4fa290c11502b9) (w 0x31c09c4523814e 0x1412292c0ad05aa 0xf403c450585b6 0x14a609683528a4f)) (q (w 0x14ae18c851d07dd 0x344296c10101e5 0x14c605782d28a5f 0x14ce216842f07bd) (w 0xf9229ac3870855 0xf9c1df453787ce 0x10b421783a4877f 0x14ee21c83ce8a73)))) (q (q (q (w 0x9ac136453d87ba 0x14fe0fa818e84db 0xf0a2a0c425078d 0x151620f85438872) (w 0x4fa2a3c5410779 0x150c1ee4549815e 0x1536217842c8a97 0x25c1cf84290731)) (q (w 0xe7e02e80748733 0x3da214c4cb0149 0x70c142454f81ae 0x154e163833c8aa3) (w 0x15560af800d02b9 0x1e22abc06100f1 0xf403b455980ba 0x157615b82fa8ab7))) (q (q (w 0xee22afc0af01e9 0x158e1ee85618872 0xf141e8c42f07a1 0x159e0cf81de8acb) (w 0x91416683f30791 0x15a605780f687e7 0x77c0ee81a50022 0x13e410584da8ad7)) (q (w 0x15b60b4845e89b7 0x522166c2db0599 0xacc27341498732 0xb6093802c8733) (w 0x49e16082c70675 0x1032273c0d701e5 0x974245456f8706 0xa3c26b457188f2))))) (q (q (q (q (w 0x3bc17e446988d2 0x10e41fb457381ce 0x105e212841687ef 0x1ca2bac4390829) (w 0xfdc2154577810e 0x105629a84148af3 0x10c229ac41f06b9 0xe0621183690702)) (q (w 0x15ee091812b02bd 0xdda2bec54d0841 0x41cb8377884e 0x15d420f4397812e) (w 0x16062a684088aff 0xaea2c1c02f00f1 0x14741dc42bb8582 0x10341c183a88a3b))) (q (q (w 0xea602f82868707 0x3ca206c40f07f9 0x3ca2c2c0e701d6 0x10bc1fc45878172) (w 0x162616c835c87f3 0xdaa2c5c4ff090d 0x150c203458d860a 0x66c133818e8b1f)) (q (w 0xa1a0cdc253049e 0xc1418e45918432 0xfc621283f08b27 0x3ca2cac233031d) (w 0xab403b4597801a 0x15fe2bf835a8b33 0xf122cdc09902ad 0x98c1ad459d885e)))) (q (q (q (w 0x168600781dc8b3f 0x14fa2d1c0db01ed 0x2ec05941f983f2 0xdaa29fc13f0276) (w 0xec21c3c3870856 0xdde0c2800106ee 0x1d22d2c12f06a5 0x45409f45a780be)) (q (w 0x16ae08a81628b53 0x5ba2d6c09100e9 0xb0415c45af825e 0x10461f384108573) (w 0xa0c2d8c2370675 0x73414145b3842e 0x4541a141cd850e 0x6de0db83768b6b))) (q (q (w 0x16de0d881a905a9 0xa0c2dcc00f04fd 0x9d41c383ce8b77 0xf3e18282ee870f) (w 0x16f606281af000d 0x16fe122854b054d 0xdde106820906ed 0x9d41fe840f07a9)) (q (w 0xff60dc83d585e6 0x103e094812f02b9 0xb6c132851106b9 0x170614582788a23) (w 0x7722c3c58701ed 0x14f415145c3836a 0x10441f245c584ee 0x171e00785028823)))))) (q (q (q (q (q (w 0x25c16f80fb0635 0x6141d983db0736 0xdac113812102ce 0x3ee203842b06ca) (w 0x772090c1150679 0x15403a41678386 0x29418782ea844f 0x7622e4c351069a)) (q (w 0xa8a2b1c2a70ac6 0x16aa286c3c70a1a 0xb9416945cb81ba 0x99415145cd815a) (w 0xfb415a82c88b9f 0xed61da81848ba3 0x10403d80490895 0xd6c15182450282))) (q (q (w 0x10bc21083df078a 0x8ec1458365085a 0xa8a020c345046a 0x167412245d38516) (w 0x1041b2802f085a 0xba2020c3450516 0xd8c1b783150132 0x9a419f824f0266)) (q (w 0xc02134c18b069a 0x51c288459d8562 0xc8413584870896 0x774127807b03c6) (w 0x9ae241803d00ee 0x66e240803d0335 0x11f201dc03b0895 0x9a4245819b04d6)))) (q (q (q (w 0x112a0cdc18b0902 0x3a42ce40398072 0x120424383150a32 0xb2428b835c84d3) (w 0x9ae241848705b6 0x11c201cc2650071 0x14ac164419b8336 0xd640b883668a23)) (q (w 0x6940f04517868a 0xf4238419b8336 0x11ca2cec2530a57 0x175e23885d5822a) (w 0xcfa2ecc37108f9 0x17761a685db8bae 0x176a2efc3e70795 0x15c418181950082))) (q (q (w 0x9a22f0c48b08f2 0x9a60c5834506e6 0x10e420381750635 0x9ac16d82c907de) (w 0xac41b98483090e 0x65418182690676 0x17742f0847d0916 0x11dc0d1859d08f2)) (q (w 0x5d6241847b0336 0x10e420f842b0a2d 0xc0415882c907de 0x121c18a82db01d2) (w 0xdcc0c583030902 0xabc14480fa84d3 0x7c40f3843d0126 0x10e4203831903c6))))) (q (q (q (q (w 0x11d416d82c907de 0x3ee12a847f08da 0xac407d8373090d 0x98c22582690676) (w 0x654181817504c2 0x17742f0847d0916 0x11dc0d1859d08f2 0xea4241847b0336)) (q (w 0x5d62eb834281f7 0x1d207dc0fb05ea 0x54c1b1419b80f6 0x122a135c44b04d3) (w 0x5dc15143a986e2 0x10bc21083df06b6 0xd141458365085a 0xd9a0bbc34d0916))) (q (q (w 0x102c218831b02e6 0xb6c2898423084a 0x5dc23e8373090e 0xd3424583450906) (w 0xf9c21a836a82e7 0x11da18dc2a307ca 0x574239440b83ba 0x2942e681168a2f)) (q (w 0xadc07480dd062a 0xb4c05684708b3b 0x121c18780a505ca 0x10b421783bb0a02) (w 0xc0c240828b06ca 0xb4c09b80b08bc3 0xc522f1c2b70b92 0x11f42f1809906e6)))) (q (q (q (w 0x167418081b50bc2 0x93c0c8819f08ee 0xd14240818b049a 0xcec1a1823506a2) (w 0x6820cfc0fb056e 0x167618082d1038a 0xadc04c80e90b92 0x11f42b880408b93)) (q (w 0xb94168819106e6 0x11e42e48315014a 0x62c181847b033e 0xd3424583510902) (w 0x10607d82b70676 0x8dc02085b90b65 0x10607d82b70676 0x10f207dc1a30499))) (q (q (w 0x7c03d80f9004a 0x2f4013401f863a 0x2940a8813909fe 0xb6c07c848b069e) (w 0xa9418c831d00f6 0x11c40ee847703da 0x10b421783df0812 0x175c19f834506ca)) (q (w 0xc440e881cf0606 0xc34241848703aa 0x1204020818f0516 0x9e0598138804b) (w 0x14a41a9809b08e2 0x1042eb833f06e2 0x96012847d0902 0x2f609c809b0165))))))) (q (q (q (q (q (q (w 0x73c012827f08f5 0x1204020818f03a6 0x2b406e8116804b 0x2941a982e705a6) (w 0xcec1a183010252 0x73c1888025056e 0x962408041031e 0x86a020c53d0549)) (q (w 0x9cc1af813b007a 0x67e0b28516822f 0x95404182d904d5 0x102415082a50632) (w 0xdac216842f07be 0x45c19e82f7033e 0x77423b81ed0baa 0x62c0e8828b08e2))) (q (q (w 0x45e24380250606 0x3bc18083390a2d 0x120408b831501d2 0x45e23e8375004a) (w 0x65418c858f047d 0x1bc22f424d83da 0x1ec0b2804d00ce 0x174c1b5827700cf)) (q (w 0x10941ee842b07a6 0x8fc1e183c70872 0xc840ee8477032a 0x8b423c836f0ae2) (w 0x63c14582150462 0xc0c2408117061a 0x11f42418025040e 0x45e2eb833c80df)))) (q (q (q (w 0x63c17a826b845e 0x1bc0128481039e 0x101c00f82a680df 0x8fc1e1843907ba) (w 0x34180401f83da 0x73c0e98285066a 0x11ec2408217031e 0x11c213fc02500de)) (q (w 0x112c12a827f04d2 0xad428882d904be 0x6141d983db07da 0x81c00f825b04ae) (w 0x11b419682ed08ea 0x11dc0f6819508fe 0x7440e481d503ba 0xc34243847d039e))) (q (q (w 0x11e42408217031e 0x94037847b0432 0x102a00fc3030906 0x122c2b882db049a) (w 0xc340e88487003e 0x85c23c818f039e 0x11f4037847b0432 0x9410383030902)) (q (w 0x1be1b8801f8906 0x75612482ab00ed 0xf4124c1a304a1 0x7560ee81d508e2) (w 0x6141f584270761 0xb240f58349056a 0x107c1fa83190a26 0xf2c21c83e7080e))))) (q (q (q (q (w 0x65416d823f0786 0xfb415a8510849b 0xecc21e83db03e2 0xabc0c2844b0126) (w 0x954130825904c6 0x77423b8195049a 0x74c0e881d508f2 0x11b423a81c9039e)) (q (w 0xc0c176832d08fe 0xb6c00f8025040e 0x120c037848b090e 0x11c4290847280df) (w 0x120418a80e901de 0x7e00f837300de 0x90a037c2db0591 0xc02049c3e10a82))) (q (q (w 0xc4405241d1836a 0x756117834f031e 0x93617380ad05a5 0x95e1a781110679) (w 0x74c180800d0509 0x74e10b818f039e 0xadc0ea824d08e1 0x45c2408025003e)) (q (w 0x11ea08bc01f056e 0xbac2ce41d383a6 0xb420eac09901d2 0x2fc16b42598342) (w 0x3403c40bf85a2 0x92c0c781cf0602 0xadc0128481042a 0x96e097815e8497)))) (q (q (q (w 0x92c139821b0049 0x7c24082b7017e 0x75418a4261822e 0x2fc12582610316) (w 0x45c00f8481056e 0xadc012848103a6 0x7140ee4117803e 0x68405882d683a7)) (q (w 0x96417280a50222 0xc840e940b1856e 0x854117833d0162 0x45c187830d031e) (w 0x7c15b80250902 0x960f185c2803f 0xbf4006852708e1 0x14ac12740b1837a))) (q (q (w 0x2c600f80b0822f 0x11c40d1803d04a5 0x2c6240818f0162 0x6f417e80dd08e5) (w 0xf6c2e841bd803e 0x41bb837d05ba 0x8fc122820d0006 0xf9c21c83f50786)) (q (w 0x65415083e507ba 0x175409d41d583da 0x97c2258153006e 0x11d40de847703aa) (w 0xbb4196847f08da 0x11e424184870392 0x18423941bd8516 0x12040c781cd0393)))))) (q (q (q (q (q (w 0x12040c781bd08f6 0xcfa058c4710162 0x17620dec34f0222 0x152c15040b18162) (w 0x4a41a9424b848a 0xd4a094c33b0686 0x45419f8529017a 0x2c405ec47108e6)) (q (w 0x120405e836f0902 0x83410481b68163 0x76411f82e1000a 0xee41e182c9059e) (w 0xf741f3843907ea 0x654150824b07ca 0x2f61f383d6800b 0xa1a0dbc5dd0161))) (q (q (w 0xc1c0ea424b80c6 0x4417c41d58516 0x1da134c2fb04c3 0xad601b827f811e) (w 0x11c2164c03700ed 0x2d40ab42b5856a 0xe7405380a90272 0xecc1f783db0596)) (q (w 0x64c0cc81850872 0xd5c28c8307083e 0xad4225826302e6 0x175c1a182b108e2) (w 0x11d41b9848705b6 0x122c111847f08da 0xd441a28483036e 0x10841ab40a98162)))) (q (q (q (w 0x10b4195842f05b2 0x38c05283690212 0xf6c201830b01c2 0x7bc0c2843d0766) (w 0x140f181e903ca 0x9a40ea82b1090e 0x11fc236847508ee 0x2d614582ed0902)) (q (w 0xa8c2e0806706d1 0xa2c1f083d30862 0x38619b826880cf 0xf8403380250541) (w 0x112a033c28b004b 0x11c40a3813b006e 0x1094211835b0282 0x5dc05a80e100ce))) (q (q (w 0x8dc054847d0ae2 0x176c1a283510476 0x2c4111801f065a 0x11e424181b70916) (w 0x2c4133811680cf 0x11c40a3803a8153 0x108c21280248077 0x93c01c803b06b6)) (q (w 0x8d411d823701f6 0x11f414585db068a 0x6dc24580b10152 0x724141402580ce) (w 0x11ec05885db046e 0x6540ec4025804a 0x157415b82608073 0x9600f80250077))))) (q (q (q (q (w 0x90c165802f0a45 0x107c21c83c307de 0x112c131814706ba 0x121c16d8471056a) (w 0xac41b883730916 0x120c10385d7067a 0x94240818f045e 0xb1c294406788f2)) (q (w 0x2c616383528153 0xbaa05ac2c305d1 0xb1418a40e18586 0x426162831281f7) (w 0x6ea0b9c2370b49 0x5fc108417782fa 0x1612e8004830b 0x20c9c37d0001))) (q (q (w 0xde4000419986fe 0x61bd8000836f 0xe4a04bc39b012d 0xebc1c641bb87ce) (w 0x7961d7839483ab 0x20dbc41d036d 0xf6c0c94001880a 0x7a61d083908327)) (q (w 0xaf20ccc3a10331 0xb1c0b942118582 0x63c10a806682e7 0x14fa033c481004a) (w 0x175c238821b0a56 0x6fc0e482848447 0x940c58223052e 0x7c01d402580ce)))) (q (q (q (w 0x23c225401f804a 0xe60dc8038804b 0x5d201dc3050631 0xae4135801f0572) (w 0x19e240818f003e 0x4a20b9c1730aa9 0xae424083710446 0x4a6033818b003e)) (q (w 0xa5c0e481c10509 0x19e033812902eb 0xd0a094c22d0b61 0xf3a0dfc33d045e) (w 0xac40dc836b0af2 0xa6c094847b0ada 0x4a61828289052a 0x5942b6805502bd))) (q (q (w 0x10cc19f834506ce 0xf3c20685d708e6 0x7062438485060a 0x70415885d7037d) (w 0x4a42dd847b0372 0x63c1b9848708ee 0x88e00f84850902 0x117c045800b00d9)) (q (w 0x9d4026828f02c6 0xffc23980bd04f6 0x121c1588339079e 0x2fa036c207090a) (w 0x11ec0dc806d0342 0x120410b82150462 0x121c23b812906e2 0x7c242806706e6)))))))) (q (q (q (q (q (q (q (w 0x4a6240818f0446 0xbc41b380cb033d 0x101c20483f70a9a 0x7fc27f831c833f) (w 0x6d40cf81dd03c6 0xcfc15883450382 0x121418285d70686 0x7061b9819f890e)) (q (w 0x6d40ee82ad073d 0x175c23981bf00da 0x11ec118822d06e6 0x63c09481c1042e) (w 0x1d2036c01f0902 0x81c1c3412980a6 0xa740b9856d067e 0x2fa0b9c06d0512))) (q (q (w 0x76417781910562 0xc74203856107ee 0x7060f1820309fe 0x7c418e838302f1) (w 0x10f427f856d028e 0x23c048808b0896 0x5cc0e082af00f6 0x122c2eb84810372)) (q (w 0x121c182847306e2 0x1214033806d06e6 0x159c10d4173803e 0x5cc23b81f5033e) (w 0x62c033801f06e6 0x1da00fc27300da 0xaac10d80678a56 0x2c4097855482e7)))) (q (q (q (w 0x11cc2eb8173067e 0x9cc036818b06e2 0xfe4177401f803e 0x7c0ba847a82e7) (w 0xdc024401f80da 0xd640a081470896 0xda421883ad08e2 0x8cc14482a90ada)) (q (w 0x12241a3829b0472 0xb6c00f8481031e 0x122c1b98483090e 0x64401782468093) (w 0x13415880bf00e6 0x12041058277065e 0x1b408b847880db 0x10ac2a1853b0aea))) (q (q (w 0xa24154856d06d2 0x7c244848b068e 0x11ec14d822d0466 0x124240818f052a) (w 0x5cc1dd404986e6 0xacc18280390372 0x11ec23b8269090a 0xc140dc83868073)) (q (w 0x1261b88048817f 0x150c29d857500d9 0x14740ec406d8856 0x3ec07481d10632) (w 0xb6c0ca82690606 0x11dc24384830576 0x5a40368368822f 0x1b62458347051e))))) (q (q (q (q (w 0x5ce23980550b59 0x81408b806d08be 0x78c245801f0912 0x10cc2b78504822f) (w 0x5a403683690906 0x122c1a38487051e 0x67e113847282eb 0x6d4158830305f1)) (q (w 0x153413a832f06ca 0xe8c1d2853b0aea 0x5d40cf845e8383 0x78c08b817583fe) (w 0x7c2448049055e 0x5e40a38024822f 0xa3c04881c109fe 0x1ec045845f0ada))) (q (q (w 0x122c1058347022e 0x96243801f0912 0x45e012806708f1 0x81c14781c102f1) (w 0x117c2b684ff028e 0x22c048844b049e 0x1ec1a3808f0a56 0x122c0128479022e)) (q (w 0x96243801f0912 0x5cc241806d08bd 0x7c24482050072 0x5d40f1848704e6) (w 0x11e40f1801f0912 0x84402482af00ce 0xe6012801f0212 0x5e4147853906d9)))) (q (q (q (w 0x51c22f856d09fe 0x23c225808b0122 0xd1c182803900f6 0x12242458025090a) (w 0x1da012c487003e 0x150c1218039805e 0x51c1a3835b083e 0x9c422582550916)) (q (w 0x9413384790416 0x7c2448481031e 0x1b61c0835a80cf 0x4261a3828f02d2) (w 0xdcc01282ab00cd 0x19e0e48074804b 0x11e41d382630a29 0xa0c2b6821302f2))) (q (q (w 0x7240a3808b068e 0x23c225807b09fe 0x7c24480670122 0x121c0248481031e) (w 0xdcc012847b0916 0x9601b813a803f 0x12618483070a35 0x29200fc371003d)) (q (w 0xc141b240678902 0xf040018198822f 0x8fc1228029030a 0x5d60e3828482e7) (w 0xda40c2c5330545 0xb5c0d682d2831f 0x24e04982a2833f 0x58c0b081250231)))))) (q (q (q (q (q (w 0x37402c81608233 0x7260ca823e8383 0x16ea0e8c1150aa9 0x45409c41f5843a) (w 0x80e044807483ff 0x7a102c2d905a1 0x722109c1870316 0x104415242158416)) (q (w 0x88e08a815e842f 0x9a01dc1ed0075 0x14cc1b44027822a 0x8c62a1823e845f) (w 0xa8a119c34706d1 0x18c2e542358a1e 0x8e62ef841a846f 0x90a11dc411063d))) (q (q (w 0x82c11f42618416 0x9d42b2824684cf 0x9ae131848a84d3 0x63a138c2930635) (w 0x97c23c427b8526 0xa5e02e848c852b 0x161409280b90149 0x5840b180f701e6)) (q (w 0x11c424680d70173 0x3ca14dc2970926 0x58214ec2fd0646 0x3640b142a181ae) (w 0xad615b8300855f 0x29215ec0dd02c5 0xd1c19742cb8926 0xb8614685c485b3)))) (q (q (q (w 0x3ca102c2b10409 0xca407942e5820e 0x8be1a3822e85cf 0x1d2174c10701e9) (w 0xbd602a82eb8116 0x158a17bc5430a69 0xd3c19e430b83de 0xc9c07941138226)) (q (w 0x496092816e861b 0x4dc0b1430f81d6 0x1e2189c0f70623 0x54c09d431580be) (w 0xc6e00680f68633 0x94c12781ab0345 0xc9e06b81188643 0x4f2194c5810b19))) (q (q (w 0xc0c17f4335815e 0xcde144858c85ff 0x92c10e822d0509 0x92e1948592845b) (w 0x1e2194c57d06cd 0x7ec0d2433b8266 0xd2601b807883f7 0x6920d6c1ad0349)) (q (w 0xac03441a58356 0x73c180402b809e 0x7c418f404f85f6 0xa34020827880d3) (w 0x73e25180a48083 0x5821a7c06102c5 0xca41ac435180ba 0x2a2194c30505b6))))) (q (q (q (q (w 0x3d2054c33d037e 0x1021a9c0c10176 0x3d2020c1b903de 0x8d41ad43578202) (w 0xd662c28160846b 0x5721b2c19f0341 0x2ec078436d8256 0xa3410b43778182)) (q (w 0x8c60ca8230842f 0x1d21acc0cd06b1 0xdb2023c079008e 0xa5c023436d8246) (w 0x1184020849c852f 0x17c2538499087e 0x127a020c04d00ba 0x85c24e437980ba))) (q (q (w 0x14c02f831f08c2 0x10fc16d81f3010a 0x57425684a9094a 0x4c4057827f06f2) (w 0x161407c810101fe 0x54c02380f301ee 0x11ca0aec297006e 0x11c0ae81f380ba)) (q (w 0x57402e81ce82bb 0xa5c0a7814b008e 0x73a023c047001a 0x8c25680ff029a) (w 0xa7c170809504ca 0x1184023844d00f6 0x3cc1b9810a8297 0x2441b88157013e)))) (q (q (q (w 0x68c0d4814b06f2 0x13402382510b7a 0x1dc0048053001a 0x2bc19082070176) (w 0x17c24e803d08e6 0xb8415583788013 0x118424e800904aa 0x14c0268321040e)) (q (w 0xf403b807b00be 0x252004c473015e 0x16840798021055a 0x3402384730012) (w 0x2601e807700a6 0x52e270826508a9 0x3400480f708e5 0xa3423040098a4e))) (q (q (w 0x6e40ec414f893e 0x26004848c82bb 0x554091812b02b5 0x35c004415586ee) (w 0x17429381548347 0x55602380090346 0x240d1c05d0a4d 0x582004c15508e2)) (q (w 0xa4c233415580c2 0x143413041a98516 0xa360d48468842f 0x76214bc1ed0549) (w 0x9e2155c23f0a8e 0x16c14142e18372 0xde61058268863f 0x11321bdc57108f9))))))) (q (q (q (q (q (q (w 0x115a1bec4ad04c6 0x13b21bfc25d04c6 0xdfe1bf845d04be 0xe06264826508a5) (w 0x2d60d8830d0169 0x6c61bf838109a9 0x4e2186c41506cd 0x36c079411b8236)) (q (w 0x98411c833286cf 0x2d40ef42398416 0x3417340b5835a 0x6542df41ad8b42) (w 0xa24141828c85cf 0x12615f8048851b 0xcf205ac5870169 0x782058c1bf0162))) (q (q (w 0x16220fdc1dd03f6 0x67c07042bf875a 0xbdc12240e185a6 0xb9a0cfc19505b6) (w 0xdc039433d83da 0xbec02780fa86ff 0x3ee1b282d6809f 0x134a0e2c1c50a05)) (q (w 0x6e41794365868e 0xe0e0f782e68703 0x8d21c3c0090275 0x6cc003438d84ca) (w 0x2a608a80a8800f 0x2920d9c2c10149 0x5a42c64391821e 0x5840b683908727)))) (q (q (q (w 0x43c0ad439582c6 0x6ac2ca439b82d6 0x982129c24f04a6 0x1641cd439d84c6) (w 0x13c07682fa8737 0x30e06180e0809f 0x4e2070c0ab01e9 0x440ee40ed815e)) (q (w 0x4f40568390873f 0x8bc15143a18276 0x5ce0ca8172845f 0xcc21d1c03d0669) (w 0xddc0d9430d861a 0x5440d9436d86da 0x96c0904377829a 0x34008859084b7))) (q (q (w 0xe9e27780a4874b 0x8640e682530505 0x2a41af8120839b 0xbec191804e8153) (w 0x94e08a833e809f 0x12fa191c09f0b35 0xb221afc1e303ba 0x13c27343af80f6)) (q (w 0x126c23c804f81b2 0x11921d8c2b1099e 0x89e03d807f044e 0x6fc1d9c0630435) (w 0x4542da80b104b6 0xece1d9815e8773 0xee624d83b90921 0xac41d882b309a6))))) (q (q (q (q (w 0x2ac07584288763 0xd3409c84e70766 0x48408a85b50152 0x133c15984d30226) (w 0x124424d8479009e 0x3d2054c2b10762 0x44e29880af064a 0x157c29880af0185)) (q (w 0xe4402e83588187 0x14c405783610272 0x132c248824d08f2 0x126c05484cd0562) (w 0x12440618478864b 0xc9405484cd0562 0x44c23c4317862e 0x133418b84d10922))) (q (q (w 0x114a054c2b10152 0x5040a3813b006e 0x17415741138922 0x11e4248849b022a) (w 0x3642b48490855f 0x13a18bc4790936 0x126c15783170576 0x35c1b6404f88f2)) (q (w 0x16a40ff80370646 0x126c1dc82b9015e 0x92157c4790922 0x4340d88025808e) (w 0x15d429b83310546 0xa7c119842b086a 0xe5408280f2862f 0x106420682f30196)))) (q (q (q (w 0xa1410381b5065e 0x131c232805b063e 0xc5c144828b0526 0x135415784d306ca) (w 0x124405484cb06de 0x89c02784cf08f2 0x6d41af43178936 0x14dc1e782a5052e)) (q (w 0x1634215843507ee 0x89c02784cf0152 0x89e18b84d10936 0x454191c0d702c5) (w 0x16c23c8491064b 0x119424d828b098e 0x43419143318526 0xcc420b84d30666))) (q (q (w 0x81c0da83cf07f6 0x119402d831f050a 0xa241458293098e 0x2a418b84d1044e) (w 0x13c26784790936 0x4340898328844f 0xd94061830d099a 0xabc18284d30422)) (q (w 0xdcc1b884d109aa 0x13c26782270992 0x13e054849108f2 0x5a423280550541) (w 0x11e402781650936 0x2a607e8068809f 0x30e1a181bf0435 0xe52089c0ab0235)))))) (q (q (q (q (q (w 0x39c0b7405980b2 0x91a0afc15f02c6 0xda20dfc17b02fe 0x3fc07942278516) (w 0xc360ac80f2855f 0xa9c14581ef0981 0x30407a43178546 0x5160a280968653)) (q (w 0x120a081c10301c1 0x11ec23b8489042a 0x7b411d8296842b 0xcc614584428477) (w 0x14208dc0ad0235 0x5ca1a6c1b7071e 0x3bc17d41738a86 0x39607280a481df))) (q (q (w 0x2921afc0370279 0x994262436189e6 0x1364052436588a2 0x111c132843a86db) (w 0xa8c152836503de 0xae21b2c28b04cb 0x52c18b438f8b96 0x52e13283650662)) (q (w 0x127208dc09b0235 0x97c24d414f829e 0x49c0e64265889a 0x1a093c21900be) (w 0xf41c340078192 0x22604481288193 0x2920e6c10f04b5 0xacc11c40e981d2)))) (q (q (q (w 0xc5e1be849a84b7 0xcc624e828f08c1 0x85a0dfc1bf0961 0x97424f43658516) (w 0x26c089437d8936 0x44e1be84ac8137 0xae2066c0cd0149 0x20c226437d838e)) (q (w 0xae40e680b0870f 0xec608a85cb039b 0x89a1d9c245009d 0xdd20c2c28b030a) (w 0xdc2ac4227853e 0x68c14f81b106eb 0x81c14480928773 0xc4a1e0c287050a))) (q (q (w 0x20c22443c381ae 0xebe1d7805300fe 0x77c2a181910765 0x254151820107ba) (w 0x1e401780370362 0x852100c29f00ea 0xdec23c82a30a96 0x252100c201053e)) (q (w 0x156403a82e5006e 0x6a410043b381ae 0x6a614f83b30762 0x6c4244836508f1) (w 0x4a403c8087005e 0x6e41854201853e 0x11e423b843d032a 0xa7c241837b090a))))) (q (q (q (q (w 0x21e043837e8617 0xdee03c80110625 0xec40d485030402 0xc4c2ac4201844e) (w 0x224100830b01ae 0x130a100c2270352 0x91413084db032a 0xf7402785430486)) (q (w 0x71403c814b005e 0x21c0d880890402 0xa7c11383b10352 0xe6c080836c8297) (w 0x11ec06b84e70b0e 0x52e11381a90296 0x87c0c3822b0491 0x52e293814a8353))) (q (q (w 0x4540b180d90399 0xbc1458092839b 0x13c08980790416 0x80614f84ab0a4e) (w 0x8020d4c1a90641 0x52c23942018296 0xd5c08280a4843f 0xd04088813701ea)) (q (w 0x51c1c68207068a 0x44c017844d0126 0x149c03c8037009e 0xa2c049c4a3053e) (w 0x52c113821f0572 0xac4049422b8402 0x71424c81ef000a 0x11bc24b84a1009e)))) (q (q (q (w 0x36c172843f094a 0x382002c5270516 0x149c0274249820a 0x1410f430b84ba) (w 0x52c11382010456 0x5c60b88234800b 0x12ac1a3828b030a 0x52c002849c830b)) (q (w 0x554008822c800b 0x8060e3822c8297 0xcbc10fc1470afd 0xc7c04382070896) (w 0x9ec0c7845f0512 0x121424182b3068e 0xdec116418f8912 0x52c0b2818f0457))) (q (q (w 0x149c0028201000a 0x5c4117418f8772 0x87c2264171868e 0x11841038087065e) (w 0x5c414482930506 0x12ac25383470566 0xa240ba421f894a 0x63c10f84ab02e2)) (q (w 0x12620b8c30b000a 0xa8c0fd83dd0462 0x81c252828904fa 0x6ac0d7804a82eb) (w 0x10fc01783828097 0xb9403c8499031f 0x13c25280110386 0x97423982270762))))))))) (q (q (q (q (q (q (q (q (w 0xa1410c83b1009e 0x6ae00281710506 0x6be0b883b108e5 0xa24143837d0125) (w 0x5d402740938762 0xa7c04982190226 0x6bc00283b1044e 0x174002c1710356)) (q (w 0x12720b8c4730127 0x6a2049c093030a 0x97402781ad007a 0x89c0b880050126) (w 0x2c2049c00500be 0x454090800d081e 0x2c615c8093000a 0x3417285c70081))) (q (q (w 0x14113847300a6 0x2c423941758162 0x73c08880c8830b 0x1400682490a5a) (w 0x89c049818502ea 0x3414e40938162 0x89c0028171001e 0x20c21d40058126)) (q (w 0x66c0024085810a 0x24c1d780048127 0x12b2049c48b000b 0xd9427e80b1839a) (w 0x135401780370362 0xa7c049852700f2 0x5c600284e10336 0x12b20bac5270295)))) (q (q (q (w 0x24c05885270456 0x1492049c171000a 0x30406640b1822a 0x1182066c0f501ee) (w 0xf4190417182d2 0x66e031822c830b 0x4220d5c05f0aa1 0x70c0cd4109828e)) (q (w 0x5a407e824a835b 0x113403e846082d3 0x115c0408444835f 0x6441024085810a) (w 0x15bc0ae82ef0076 0x10ac219856107ee 0x6e42c6830503da 0x5760f881688077))) (q (q (w 0x16320e6c36f0959 0x81c12341fb8af2 0x87e0da8274840b 0xe52115c0db0ad1) (w 0x50c0a2405b80b6 0x1261128048828b 0x12aa116c05d0579 0x7bc152422f80ba)) (q (w 0x8d610382528463 0x3c609b830f01e1 0x167a125c165066d 0xa640b7427b8a8a) (w 0x9ee1a3827a82df 0xd1c2cf427d873a 0xa4e29780a48507 0x66e06f80110335))))) (q (q (q (q (w 0xa7625583790939 0xc7214fc20b048d 0x34415742bd81fa 0xabe0f682a681a3) (w 0x79e0f581e70769 0xe441b0812b0275 0xa842c280ab09e6 0xbbe09e81eb80ba)) (q (w 0xbbc08781eb0199 0x7ae0f5813f09e6 0x7ac09b805d0645 0xd420f5c0d701ee) (w 0x6442df42ef81ba 0x404052430b83c6 0xc4e1cc84e48203 0x13ac264823909ad))) (q (q (w 0xa7e0ca829e863b 0x11ea06ac0d505f9 0x11e4242848304b6 0xa5423e425b8912) (w 0xc4c18e42958896 0xf412d431389d6 0x45401781370a9e 0x97c2ec431d821a)) (q (w 0xf418e844b08f2 0xc7609b854f006e 0x5600b80150129 0x254011830f02c1) (w 0x1e02e800700ea 0x34c02e82c30729 0x5400981db000e 0xb0c05280d306e2)))) (q (q (q (w 0xc7416b82d3049a 0xdc09b810f00ea 0x1e08a821100ba 0x84407d829504b5) (w 0x1c01b803d005e 0x153c0868115026e 0xd92003c371026e 0x11e423e82950106)) (q (w 0x122423d83710896 0xbc08a80070b46 0x1e01b803d026e 0x11dc241825f0679) (w 0x3ec23e84870896 0x1ec1b8804f01ee 0x8440ac8075035a 0x17400382010296))) (q (q (w 0xbc08a803d006e 0xbea003c36f026e 0x15ec052401381b2 0xdc424f40158176) (w 0x52e1b784a8802f 0x76e23e829506c9 0xf141e885c304e9 0x7e4105802f04c2)) (q (w 0x7e614784810426 0x117c0fc82630751 0x6b423d81db0116 0xbc2258473065a) (w 0x1d403d803d08f2 0xa542df41ad88e2 0x78c156819108fa 0x4403d839f03c2)))))) (q (q (q (q (q (w 0x1d40d684890b56 0x11cc017803d08f2 0x7cc1a4807908e2 0x42a0d6c47108ee) (w 0x12aa0adc15b0b0a 0x13c1a1835906f2 0xae41b981370216 0x3cc2c380f70436)) (q (w 0x15ac1cf8187033a 0x6d4017803d001e 0x9cc0ef819103ba 0x6761b984a88217) (w 0xe4c0ce837303d5 0x13413c853b0856 0x7740da810b00f2 0x168403c41db85da))) (q (q (w 0x3dc188849c83e7 0x7cc007839f02ce 0x1372007c1dd03b6 0x15620edc1d302ce) (w 0x76c0e984a70216 0x8ac0e2400f801e 0x7162cc810b807a 0x10fc25381690951)) (q (w 0x161c09b815a82d3 0x139c02e80d70a9e 0x7140b4815b8ab2 0xa6c00781e303fa) (w 0x644102400f835a 0xa040178543009e 0xc54203852703c2 0x3f42c9805f0386)))) (q (q (q (w 0x10fc25384a90662 0x6b40f181fd02b6 0x56a0b4c2890536 0x59c24e815b86e6) (w 0x59e0d6829b02d2 0xbb4085859903b5 0xa6c007828f02ce 0x1182007c065035a)) (q (w 0x59e03a812900ba 0x59c045815b08c1 0x3e0d6829b001e 0x6b414d805d0785) (w 0x78418581dc82b7 0x30c1b284aa82cf 0x15a424e81370572 0x59c00881c301ee))) (q (q (w 0x56c24f804f04ca 0xf401b810b010a 0x3c0d6829b005e 0x56e0298078810b) (w 0x25402383350b8d 0x56e03b807902b6 0x9b413781f7044d 0x14ec13b8207049e)) (q (w 0x2540f182a507ba 0x14c2d0849d029e 0x128c24f815b00be 0x1dc03d8079009a) (w 0x6b414d80850ab2 0x15a42e3400f801e 0x8407a400d801a 0x2162b480af073e))))) (q (q (q (q (w 0x13c146840f0539 0xfca0a7c25706c6 0x132427284e90a12 0x2940a781b10126) (w 0x6940c381890436 0x4d40ef856b0322 0xb9407f8021014e 0x70c07980f7016a)) (q (w 0xae428181b50022 0x3403a85ad010a 0xf401b810b0112 0x1682006c103005e) (w 0x1e403b85970042 0xa6c0d6800f001a 0x342ac8498801b 0x6b42a78498801f))) (q (q (w 0x17406b8311001a 0xa6c0068499001e 0x1c09e400d835a 0x860d98552801f) (w 0x4542d580e7002a 0x4fc111812b0176 0xa8a00ac1150276 0x3c09c407784ba)) (q (w 0x21616280e8801f 0x14b2010c0210149 0x18410040b5819e 0x33e173800c8177) (w 0x32073c19f0019 0x1740ba40e9867a 0x161aa800481e7 0xf0201dc28b0075)))) (q (q (q (w 0x15c2bb40f7805e 0x18e031832281ff 0x12b2085c387093d 0x4020a7c44d028e) (w 0x2141804101820a 0x152c0e4408585f2 0x7c415e415b855e 0x5a612e823e82cf)) (q (w 0x2e2061c1150185 0x118422f80d700ba 0x5940e881708173 0x2e623580b882eb) (w 0x117c22581090915 0x626119848a8213 0x121c29d82e30856 0x6e414780bf04ea))) (q (q (w 0x67e242845f0ada 0x5e41c9814b029d 0x10041fb83850856 0x118419881af0702) (w 0x15a406580d7094e 0xdc07a817501f2 0x844158800d04e6 0xec24f41a5815e)) (q (w 0x55c1ab83710952 0x4442538171014a 0x15242d4804706a6 0x3410881a5066a) (w 0x12aa01dc0af0582 0x2bc01d82b70a3e 0x8d41ea403b8536 0x16ac0af80cb025e))))))) (q (q (q (q (q (q (w 0x6e408a81d100ba 0xa3c15b8485001a 0xec22f84730912 0x30a01dc29b0562) (w 0x11cc24481150192 0x340eb80fa8187 0xe8a0d9c0af034b 0x2bc07d81c58012)) (q (w 0xa6c01d80c303a7 0xee00681d704e6 0x74e00681d703a5 0xdbc1b981b10211) (w 0x82c24280bf090e 0x15b422f828f08f2 0x694098822d017f 0xec0e98473008e))) (q (q (w 0x3bc1c84109801a 0x2b411682ef01ba 0xb402540ef8902 0xb4401b8025030e) (w 0x3bc0cf80bf04b2 0x11e41058109034a 0x74c239800d03ae 0x74c23981a30076)) (q (w 0x15cc05e821e805b 0x43419982ef0836 0x8b2025c13b0742 0xdda05fc4730262) (w 0x6d4245830301aa 0x10ac13a828306d6 0x106c2ba80bd083e 0x2fc09f810d0666)))) (q (q (q (w 0x12c0a080470896 0xa3c2b682c10562 0x11e4105821108be 0xcb401684730346) (w 0x9ac11c404b8076 0x112c116810d000e 0x11e4025802f006e 0x84415884730346)) (q (w 0x8ac01d832d005a 0xec196802d0422 0x8440e9402d8536 0x15428f83250077) (w 0xba421f404b815e 0x7640f380190952 0x1441a681e9032e 0xffc1df80bd05c2))) (q (q (w 0xff41c08209041a 0x6cc15885690196 0x2bc00684a70372 0x13c24b84a108de) (w 0x2bc02585a3038a 0xcc1a6405180ca 0x82c10b85c50062 0x14dc04182a28063)) (q (w 0xbd41ff847d052a 0x32406582b10702 0xcb42eb85ab0186 0x21c225800d04e6) (w 0xce242847300aa 0xe8404c80d300b1 0xc202cc009007a 0x22c018c47d052a))))) (q (q (q (q (w 0x54039848900f6 0x112c236847500ca 0x11e42398055010e 0x11b423a803080e7) (w 0x9f2018c4790896 0xc41b8848b028e 0xca018c4790896 0x20401884890b96)) (q (w 0x1cc0178089087a 0x154043844b00b2 0x194028848108e6 0x11f2018c29b005a) (w 0x4a2019c47305ea 0xcc025849f0116 0xb414d80310516 0x1ec132818e805b))) (q (q (w 0x1d404380790112 0x127c293804f001a 0x1294246805305d6 0x24c1894031805a) (w 0x4dc003851f0362 0x1e40b1802f021a 0x35c17a85ab010e 0xc414d81a300aa)) (q (w 0x9a2018c02d04e6 0x23c1bf404b8b06 0x1660ca837880a3 0x17415080f102c5) (w 0xa6c2ac803101ae 0xd041a2806c80cb 0x81c18b84ad029e 0x12c14e82570222)))) (q (q (q (w 0x92405a8195014a 0xf401b8071009e 0x12340068273005e 0xdc40a7406d8946) (w 0x127c0bc827f00e3 0x41c1ec8041070a 0x1342cb82e101f2 0x5c400681d700f2)) (q (w 0xcc4252806d05da 0xc4032817104e6 0xae400681b900f6 0x127a020c02d05da) (w 0x10fc29b8091052e 0x12a42c6815d086a 0xcc4230800d0082 0xc4032817104e6))) (q (q (w 0x50c1cb404180f6 0x640bc82df0612 0x3f403481670056 0x244047843f089a) (w 0x15bc29b8297093e 0x10cc21a838503ca 0x1284237800d086e 0x25a026c07b092e)) (q (w 0xb7416f83b50696 0xe140a2817880db 0x66403680a90826 0x6407e800d0326) (w 0x6600681bb0056 0x641d5807102f1 0x23c21f844d01fa 0x125c250846f0122)))))) (q (q (q (q (q (w 0xdac184830700f6 0x52200cc04d06d2 0x5e416d82df023e 0x25407e8069007e) (w 0x1284237800d087e 0x12413a402b80f6 0x8ec0da82dd05be 0xd9c06d80f905fa)) (q (w 0x34408181cf023a 0xe1429d856f0056 0xa5c1f483dd07c6 0xc0c1848019093e) (w 0x34026836b06d2 0x11bc246802d094a 0x9cc1988461092e 0x129c03d803102e2))) (q (q (w 0xb9200cc0650082 0x640ce402b81b6 0x444149404980ca 0xdbc25683470956) (w 0x128c012813d0156 0x12404a8037008e 0x129c018848d0056 0x19400c84a90082)) (q (w 0x10604783168057 0x23424f8231087d 0x127a024c07b011e 0xcc425685cf06e6) (w 0x14dc024836f089a 0x12a40158369086a 0xcc4006807b0032 0xc4032817104e6)))) (q (q (q (w 0x150c01c82448033 0xcc40d782a307ba 0x13c0ca82730062 0x994006802d094a) (w 0x19424680190ab6 0x12a401c80e68057 0x12b418b814f06e6 0x123400c855b009e)) (q (w 0xac24f802d094a 0xac24f837100ca 0xb24246402b80ca 0x6603280190056) (w 0x153406e82ff06d5 0x6d40dc83c5090a 0x654105804b048e 0x34017852b08f2))) (q (q (w 0xa3c2b684730906 0xcb415d801908be 0x30a015c079005a 0x11cc2388489071e) (w 0xb4139802b0063 0x64239805d0032 0x11c429384788057 0x6414580328073)) (q (w 0x1c0c440338056 0x12140e0822d02ca 0x1641e281b90a9a 0x654238802f048e) (w 0xe4105800d0906 0x11cc01580550062 0xcc139802d0032 0xe411e803300e6))))) (q (q (q (q (w 0x11c4239802b00aa 0x98c07340198032 0x18c244402b828e 0xb600c84df0956) (w 0xce25582a10911 0x13e427e802b08b5 0x15a40178037000e 0x12540d184d300f2)) (q (w 0x12ac019848902b2 0xa82019c22f005a 0x13d40878101061a 0x13ec117802d0956) (w 0xb624484950066 0x402019c0af0009 0xe6076855f0222 0x32c142824b02c1))) (q (q (w 0xc141e782f1036a 0x12e10c802c8093 0xb2026c1110059 0xadc0164059867e) (w 0x196196821080c7 0x872034c3390059 0xcb4110406d865a 0x1ce08a802c80e3)) (q (w 0xb2043c5910059 0x6f401640898b96 0x24e19681f4811b 0xc9a013c0270059) (w 0x4840164097865a 0x2f60ff802c816b 0xb205fc2530059 0xad401640c3874a)))) (q (q (q (w 0x34619682148193 0x46a06ac1270059 0xcb404d40d7865a 0x36e19681a88137) (w 0xb2077c32d01e5 0xcb405d40f183a2 0x3ce2d5802c8177 0xb207ec32d0335)) (q (w 0x8401641018446 0x5600a802c8043 0xb2081c32d0231 0x5d401640b18162) (w 0xee196803a820f 0xb2084c2370059 0x6423d402d8072 0x43600c849c8073))) (q (q (w 0x722087c1ed0ac5 0x4462a18173044a 0x11ea04bc05d012d 0x150c03c826700c2) (w 0xabc2df83dd005e 0x4560d6808303da 0x6441f082bf05a9 0x6b40418115055e)) (q (w 0x153a08ac14704c6 0x11f204bc097015e 0x122c22582f5022a 0x93401b8125090e) (w 0xe4403c80ad0b9a 0x3f40aa834f0206 0x18423c848100ca 0xe405d80970072)))))))) (q (q (q (q (q (q (q (w 0x5bc1504097812e 0x6426c41038126 0xfdc2a68048822b 0xdbc1ee83df09e6) (w 0x13dc041825f0546 0xdd4002828908b2 0x138c08a80610126 0xacc0d18429031a)) (q (w 0x2d4162801309e2 0x14c41d384a3058e 0x27405082c10586 0x18408140138146) (w 0x68c16380b5031a 0x19c00984a30582 0x284051809d0596 0x75c0064013822a))) (q (q (w 0x19e17b82428093 0x24e153854b0481 0xe8204ec0130149 0x4c06640a18026) (w 0x16e009805a8147 0xb2052c01301c9 0x60416c40138026 0xdbc25e402d82fe)) (q (w 0x5fc0bd8168819b 0x40e1e784b881cb 0x4262478109092d 0x41c25d81fb079d) (w 0x5f4144829906e6 0x41e25c848f0302 0xa1400880f3092d 0x424247810700be)))) (q (q (q (w 0x12f40178318820f 0x97c12e81bf089e 0x7b41de82ab0a82 0x5fc0be817b0a02) (w 0x1cc00684b1091e 0x125c08384b5091e 0x71c04241098976 0x12c0468063049a)) (q (w 0x12c0c24063891e 0x12e0eb8109091e 0x60402580630205 0x14041dd83f90212) (w 0x12ec0be8107096a 0xfe4081404b82f6 0x41c25a85010776 0x60425d817b02fa))) (q (q (w 0x30c0e380c880c7 0x12f403784b700c6 0x14041de83f10096 0x12d40c0817d02f6) (w 0x12e08484bb020e 0x12bc0e1805f010d 0x352025c1090096 0x1be2478063807a)) (q (w 0x123c24b80610029 0x7bc1728440810b 0xa1404984750022 0x17c12f8083095e) (w 0xbc01b844f0356 0x12d40bf817b010a 0x1bc258848f020e 0xdc07f40858096))))) (q (q (q (q (w 0x1fc0418463089e 0x152c03b4083891e 0xa2404180cd01ca 0x12c08384b5010a) (w 0x12ca025c06f0962 0x282025c04b0032 0x152406f80f10256 0x149a037c04d013e)) (q (w 0x113a029c48f00a6 0x123c24b825f06ea 0x7bc101844080ef 0x125c02a80770556) (w 0x14c2588049095e 0x12d40bf817d02f6 0x36417984b88093 0x110420682e50196))) (q (q (w 0x43c0f783c90976 0x12c403b82ab047e 0x3424b84750346 0x5fc0c0817d02f6) (w 0x124231807f091e 0x98c2274049896a 0x1842ef8051047e 0x6401684b30836)) (q (w 0x124025817f02f6 0x123c24b81a30962 0x660248371097a 0xb624381eb0951) (w 0x432024c5a70219 0xcc0e6404b84e6 0xa9c0f7843f05d2 0x1234006854307ba)))) (q (q (q (w 0xbc18a403388e6 0x1ec24f8033048a 0xce00684a5032a 0xf341c2817102f1) (w 0x12741b9803280a3 0xd7428580a88067 0x34256814f05b6 0x23c21f837100a7)) (q (w 0xcc01684a50122 0x15624680490096 0xd400e803f0129 0xe241c580570036) (w 0xc0db800100f2 0x56c074820f005e 0xcc0168055093e 0x1234006804b093a))) (q (q (w 0x1294024807b08de 0xc5406d40018032 0x123400681d7007a 0x7602081128037) (w 0xc5401b8265002d 0x6c0278001003a 0x6086848d0092 0xa441db811702ed)) (q (w 0x5cc2a681990306 0xf7c01480030222 0xabc08780cf07ba 0x340ca81ed02b6) (w 0x54c1af40038032 0x13c13280028037 0xe086827308de 0x18c08640298296)))))) (q (q (q (q (q (w 0x432019c48d0002 0xdc0144035862a 0x1294024807b006a 0x127c24680330002) (w 0xcc00284ac8067 0x912002c48d093e 0x3d401780f900a2 0x13c00e813f032a)) (q (w 0x3400481570246 0x22c252807b08e6 0x124002808f029e 0xd5c2544033891a) (w 0x13402781cf0056 0x4f409c802f007a 0x425284730066 0x14047844d091a))) (q (q (w 0xb32000c4ad0092 0xf428382510322 0x2a412a801d080e 0x405382db00a6) (w 0x23c252800d095a 0xb40248091087e 0xdc4246800506e6 0x4407b4001800a)) (q (w 0x15a403c804f04ca 0xdc424f805f00c6 0x2bc00d804900f6 0x434246800108e6) (w 0x142d1803a800b 0x11cc2468001015e 0x8a40e5851a800b 0xd6c07181a7016e)))) (q (q (q (w 0x11402182f105e6 0x754206841f02f2 0xf341e48543070a 0x1284237824300ce) (w 0x3e425384ad00f6 0x74027811d0196 0xac4037802f0092 0x75c18d852701f6)) (q (w 0x940a7844d001a 0x3d42b480a5009a 0x11cc05785a30076 0x64002848d0002) (w 0x141038058800b 0x29402680ed025a 0x168c07a85690076 0x11cc2468001015e))) (q (q (w 0x44143810c8003 0x123405585690636 0x5a002c00108e6 0x4342d3807b0052) (w 0x54404d813d007a 0x123400080ab0036 0xb200bc4a508e6 0x53c027831701ce)) (q (w 0xbc01b803d0492 0x123400080ab027a 0x200cc4ad08e6 0x76239848d01c2) (w 0x11cc00080ab0651 0x5c00c4029891a 0x160148005094a 0x11cc00081050039))))) (q (q (q (q (w 0x660148018802f 0xdc424f810b0005 0x6c04d813d007a 0x405584a50032) (w 0xa4246802d08e6 0x1a40d24003802e 0xc07683a301ae 0x405580050052)) (q (w 0xf02000c48d08e6 0xaa403e847d052a 0xe405c85a7050a 0x44225847902d6) (w 0x2b401780d30042 0x5407980ed004a 0x1740808073017a 0x15c413840038002))) (q (q (w 0x11f4003807b060a 0x12142ab807508be 0x5940af855f003e 0x3ac0c3818b0176) (w 0x1c4077809f02da 0x174001809700da 0x51c14140058002 0x10c4225848b075a)) (q (w 0x155c1c98037000e 0x16c242828908be 0x34c01c80bb0b76 0x404b8099000a) (w 0xd3c01c400788f2 0x404b800701a6 0x5e28f803a800f 0x1e0008007015e)))) (q (q (q (w 0x4bc18880d30139 0x4ec05680f100ba 0x1c05f8073017a 0x155a002c001000a) (w 0xc04b80d30622 0xe000805d0072 0x69403280bb0071 0xe0008003017a)) (q (w 0xc05780170025 0x68c0008005005a 0x68c00040038002 0x1e2ac8000800b) (w 0xa7c23d80fd069d 0xacc16783f50bbe 0xbc09b822d090a 0x40598099000e))) (q (q (w 0x120c0028479032a 0x4e053800d0006 0x51c131827b0489 0x122c01780370896) (w 0x4009800f027a 0x120c0028479032a 0x16ba002c00d0006 0x2d403a828500d6)) (q (w 0xc407982b90022 0x3c404c805d0112 0xe0018001004e 0xf2423d840d0701) (w 0xe0028002801f 0x4dc00183230001 0x153c000805d000e 0x2001c0030002))))))) (q (q (q (w 0x4cc191400580ba 0x11e40028001000e 0x2003c0030012 0x28c00280030af6) (w 0x162a008c0030002 0x20418181790656 0xe14206843d05e2 0x16dc1e683c90046)) (q (w 0x2c40c881a1048a 0x27406080c7018a 0xac42bd802f02ca 0x25c07d80150202) (w 0x240a0800d03ae 0x112c0658007000a 0x2c0698003008e 0x4400080dd090a))) (w 0x13 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,186),(1,1507511),(2,155),(3,1499222),(4,1040432130713501784),(6,78),(7,103673432596055754707427370),(8,12282355878),(10,842273745968218226),(35,1515673),(78,12081004712),(90,1099002566443196530),(104,846820508149536202534379257943),(333,182),(348,15705358563),(394,1794198),(413,101717107957914),(673,3383639),(684,1532054),(719,13872496542762007986201)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s1872407,get4 s1872407 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s1872407 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (w 0xc5406882b3001d 0x400681d7002a 0x2e2418007000a 0x167c1a283470169) (w 0xbc1228543083e 0x120c15c81950016 0x50400682630012 0x11c22580cb000e)) (q (w 0x406e84850006 0x53404e40078022 0x34c003848b02a2 0x1e00880030002) (w 0x1c001833b02c5 0x1562002c0050002 0x40018005026a 0x536)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h31 h32 h55 h59 h61 h62 h69 h79 h95 h96 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u71 := (R u7 Z300 7)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872407 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z2047,Z3809,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u32 Z794 32),(R Z2324 u111 111),(R Z4027 u23 23),(R u32 Z794 32)⟩,⟨Z1212,(R (R Z2752 u119 119) u125 125),Z1212,Z1212⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3333,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z399,(R (R Z2116 u73 73) u97 97),Z3859,Z399⟩,⟨(R u82 Z912 82),(R (R Z2456 u47 47) u64 64),(R Z4057 u29 29),(R u82 Z912 82)⟩,⟨(R u18 Z1306 18),(R u128 Z2899 128),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R (R Z1794 u67 67) u97 97),Z3613,(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩⟩,⟨⟨Z571,(R Z2192 u47 47),Z3904,Z571⟩,⟨(R u82 Z1007 82),(R u98 (R u82 Z2577 82) 98),Z4104,(R u82 Z1007 82)⟩,⟨Z1394,(R Z2962 u123 123),Z1394,Z1394⟩,⟨(R u69 Z1887 69),Z3706,(R u69 Z1887 69),(R u69 Z1887 69)⟩⟩,⟨⟨(R u79 Z660 79),Z2231,(R Z3945 u29 29),(R u79 Z660 79)⟩,⟨Z1076,Z2655,Z4131,Z1076⟩,⟨(R (R Z1497 u95 95) u125 125),(R u128 Z3115 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,⟨(R (R (R Z2010 u71 71) u111 111) u119 119),Z3760,(R (R (R Z2010 u71 71) u111 111) u119 119),(R (R (R Z2010 u71 71) u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z2065,Z3827,(R u69 (R u65 Z225 65) 69)⟩,⟨(R u79 Z805 79),Z2329,(R Z4031 u23 23),(R u79 Z805 79)⟩,⟨Z1227,(R u62 Z2768 62),Z1227,Z1227⟩,⟨(R u98 Z1737 98),Z3385,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R u1 Z421 1),(R u34 Z2137 34),Z3868,(R u1 Z421 1)⟩,⟨(R (R Z938 u23 23) u27 27),(R u128 Z2477 128),(R Z4061 u29 29),(R (R Z938 u23 23) u27 27)⟩,⟨(R u82 Z1323 82),(R u128 Z2905 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u98 Z1826 98),Z3617,(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩,⟨⟨Z614,Z2200,Z3918,Z614⟩,⟨(R u82 Z1012 82),(R (R Z2615 u55 55) u59 59),Z4115,(R u82 Z1012 82)⟩,⟨(R Z1418 u27 27),(R u62 Z2977 62),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z1905,Z3721,Z1905,Z1905⟩⟩,⟨⟨Z694,Z2252,Z3952,Z694⟩,⟨(R u82 Z1109 82),Z2696,Z4137,(R u82 Z1109 82)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2016,Z3764,Z2016,Z2016⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z2089,Z3831,(R u69 (R u65 Z239 65) 69)⟩,⟨(R u79 Z812 79),(R u62 Z2341 62),(R Z4039 u27 27),(R u79 Z812 79)⟩,⟨Z1265,Z2789,Z1265,Z1265⟩,⟨Z1746,Z3449,Z1746,Z1746⟩⟩,⟨⟨Z516,(R u98 Z2152 98),Z3876,Z516⟩,⟨(R (R Z964 u67 67) u81 81),Z2488,Z4081,(R (R Z964 u67 67) u81 81)⟩,⟨Z1369,(R (R Z2934 u59 59) u61 61),Z1369,Z1369⟩,⟨(R u98 Z1837 98),Z3632,(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u15 15) u29 29),(R (R Z2221 u111 111) u123 123),Z3928,(R (R (R Z639 u5 5) u15 15) u29 29)⟩,⟨Z1053,(R (R Z2641 u119 119) u123 123),Z4120,Z1053⟩,⟨Z1429,Z3001,Z1429,Z1429⟩,⟨(R u98 Z1943 98),Z3735,(R u98 Z1943 98),(R u98 Z1943 98)⟩⟩,⟨⟨(R u79 Z751 79),Z2262,(R (R Z4017 u23 23) u27 27),(R u79 Z751 79)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2722 u55 55) u61 61),Z4144,(R (R Z1177 u95 95) u119 119)⟩,⟨(R u32 (R u31 Z1607 31) 32),(R u128 (R u127 Z3296 127) 128),(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,⟨Z2021,Z3787,Z2021,Z2021⟩⟩⟩,⟨⟨⟨(R u7 Z307 7),Z2102,Z3839,(R u7 Z307 7)⟩,⟨(R u82 Z906 82),Z2359,(R Z4053 u29 29),(R u82 Z906 82)⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2880 u55 55) u64 64),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨Z1766,Z3489,Z1766,Z1766⟩⟩,⟨⟨(R u79 Z545 79),(R u98 Z2161 98),Z3881,(R u79 Z545 79)⟩,⟨(R u82 Z997 82),(R (R Z2537 u81 81) u97 97),Z4093,(R u82 Z997 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2958,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1866,Z3680,Z1866,Z1866⟩⟩,⟨⟨(R u69 Z652 69),Z2226,Z3933,(R u69 Z652 69)⟩,⟨Z1064,Z2647,Z4126,Z1064⟩,⟨Z1478,(R (R Z3093 u59 59) u64 64),Z1478,Z1478⟩,⟨(R (R Z1979 u47 47) u55 55),Z3741,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩⟩,⟨⟨(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111),(R (R Z2300 u47 47) u61 61),(R Z4023 u23 23),(R (R (R u79 (R Z776 u71 71) 79) u95 95) u111 111)⟩,⟨Z1182,(R (R Z2747 u119 119) u125 125),Z4155,Z1182⟩,⟨(R (R u32 Z1632 32) u64 64),Z3321,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2042,Z3803,Z2042,Z2042⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2052,Z3816,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u32 Z796 32),(R (R Z2325 u111 111) u125 125),(R Z4028 u23 23),(R u32 Z796 32)⟩,⟨Z1214,Z2753,Z1214,Z1214⟩,⟨(R u34 Z1723 34),Z3335,(R u34 Z1723 34),(R u34 Z1723 34)⟩⟩,⟨⟨(R Z402 u71 71),Z2117,Z3860,(R Z402 u71 71)⟩,⟨(R u82 Z914 82),(R (R Z2458 u47 47) u64 64),(R Z4058 u29 29),(R u82 Z914 82)⟩,⟨(R u82 Z1316 82),(R u128 Z2900 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R Z1795 u67 67) u97 97),Z3614,(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩⟩,⟨⟨Z588,(R (R Z2193 u47 47) u59 59),Z3908,Z588⟩,⟨(R u82 Z1009 82),(R u98 (R u82 Z2583 82) 98),Z4111,(R u82 Z1009 82)⟩,⟨(R u32 Z1406 32),(R (R Z2964 u123 123) u125 125),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u69 Z1893 69),Z3716,(R u69 Z1893 69),(R u69 Z1893 69)⟩⟩,⟨⟨(R u69 Z664 69),Z2233,Z3947,(R u69 Z664 69)⟩,⟨(R u18 Z1094 18),Z2678,Z4134,(R u18 Z1094 18)⟩,⟨(R (R Z1499 u95 95) u125 125),(R Z3121 u123 123),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2011,Z3761,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z2076,Z3828,(R u69 (R u65 Z226 65) 69)⟩,⟨(R u79 Z807 79),(R u62 Z2332 62),(R Z4032 u23 23),(R u79 Z807 79)⟩,⟨(R Z1234 u96 96),Z2776,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R u98 Z1739 98),Z3427,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨Z460,(R u98 Z2145 98),Z3873,Z460⟩,⟨Z948,(R u128 Z2480 128),(R Z4062 u29 29),Z948⟩,⟨(R u82 Z1325 82),(R Z2908 u119 119),(R u82 Z1325 82),(R u82 Z1325 82)⟩,⟨(R u98 Z1827 98),Z3618,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z615,Z2211,(R Z3922 u23 23),Z615⟩,⟨Z1023,(R (R Z2616 u55 55) u59 59),Z4117,Z1023⟩,⟨Z1423,(R u62 Z2984 62),Z1423,Z1423⟩,⟨(R u34 Z1911 34),Z3722,(R u34 Z1911 34),(R u34 Z1911 34)⟩⟩,⟨⟨Z713,Z2253,Z3954,Z713⟩,⟨(R u82 Z1113 82),Z2699,Z4138,(R u82 Z1113 82)⟩,⟨Z1532,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z1532,Z1532⟩,⟨Z2017,Z3765,Z2017,Z2017⟩⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u71 71),Z2091,Z3832,(R (R u69 Z244 69) u71 71)⟩,⟨Z821,(R u62 Z2345 62),(R Z4043 u27 27),Z821⟩,⟨Z1268,(R Z2800 u126 126),Z1268,Z1268⟩,⟨Z1754,Z3456,Z1754,Z1754⟩⟩,⟨⟨Z521,(R u98 Z2154 98),Z3877,Z521⟩,⟨(R (R Z966 u67 67) u81 81),Z2499,Z4083,(R (R Z966 u67 67) u81 81)⟩,⟨Z1370,(R (R Z2938 u59 59) u61 61),Z1370,Z1370⟩,⟨(R u98 Z1841 98),Z3639,(R u98 Z1841 98),(R u98 Z1841 98)⟩⟩,⟨⟨(R u79 (R u69 Z646 69) 79),(R (R Z2222 u111 111) u123 123),Z3929,(R u79 (R u69 Z646 69) 79)⟩,⟨(R u69 Z1057 69),(R (R Z2642 u119 119) u123 123),Z4121,(R u69 Z1057 69)⟩,⟨Z1430,(R Z3017 u126 126),Z1430,Z1430⟩,⟨(R u98 Z1948 98),Z3737,(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩,⟨⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z2276,(R (R Z4018 u23 23) u29 29),(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2726 u55 55) u61 61),Z4146,(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨(R u32 (R u31 Z1608 31) 32),(R u128 (R u127 Z3298 127) 128),(R u32 (R u31 Z1608 31) 32),(R u32 (R u31 Z1608 31) 32)⟩,⟨Z2031,Z3789,Z2031,Z2031⟩⟩⟩,⟨⟨⟨(R (R (R u7 (R Z321 u5 5) 7) u15 15) u23 23),(R (R Z2112 u73 73) u97 97),Z3840,(R (R (R u7 (R Z321 u5 5) 7) u15 15) u23 23)⟩,⟨(R u82 Z907 82),Z2368,(R Z4054 u29 29),(R u82 Z907 82)⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2881 u55 55) u64 64),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨Z1777,Z3495,Z1777,Z1777⟩⟩,⟨⟨Z548,(R u98 Z2163 98),Z3895,Z548⟩,⟨(R u82 Z998 82),(R (R Z2538 u81 81) u97 97),Z4095,(R u82 Z998 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2959 u123 123) u125 125),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨(R Z1877 u5 5),Z3682,(R Z1877 u5 5),(R Z1877 u5 5)⟩⟩,⟨⟨Z654,Z2228,Z3937,Z654⟩,⟨(R u69 Z1065 69),Z2652,Z4127,(R u69 Z1065 69)⟩,⟨(R Z1494 u95 95),(R (R Z3094 u59 59) u64 64),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z1985,Z3756,Z1985,Z1985⟩⟩,⟨⟨Z777,(R (R Z2302 u47 47) u61 61),(R Z4024 u23 23),Z777⟩,⟨(R u32 Z1200 32),(R (R Z2748 u119 119) u125 125),Z4162,(R u32 Z1200 32)⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3323,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩,⟨Z2043,Z3805,Z2043,Z2043⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z2060,Z3823,(R u1 Z102 1)⟩,⟨(R u32 Z797 32),(R (R Z2326 u111 111) u125 125),(R Z4029 u23 23),(R u32 Z797 32)⟩,⟨Z1215,(R u62 Z2755 62),Z1215,Z1215⟩,⟨(R u34 (R Z1729 u2 2) 34),Z3339,(R u34 (R Z1729 u2 2) 34),(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨(R Z403 u71 71),(R u34 Z2125 34),Z3861,(R Z403 u71 71)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2459 u47 47) u64 64),(R Z4059 u29 29),(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R u82 Z1319 82),(R u128 Z2903 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R (R Z1796 u67 67) u97 97),Z3615,(R (R Z1796 u67 67) u97 97),(R (R Z1796 u67 67) u97 97)⟩⟩,⟨⟨Z590,(R (R Z2195 u47 47) u59 59),Z3909,Z590⟩,⟨(R u82 Z1010 82),(R u98 (R u82 Z2586 82) 98),Z4112,(R u82 Z1010 82)⟩,⟨(R u32 Z1411 32),Z2965,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u69 Z1894 69),Z3718,(R u69 Z1894 69),(R u69 Z1894 69)⟩⟩,⟨⟨Z671,Z2242,Z3950,Z671⟩,⟨(R u82 Z1103 82),Z2680,Z4135,(R u82 Z1103 82)⟩,⟨Z1500,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z1500,Z1500⟩,⟨Z2013,Z3762,Z2013,Z2013⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z2077,Z3829,(R u69 (R u65 Z237 65) 69)⟩,⟨(R u79 Z808 79),Z2333,(R (R Z4034 u27 27) u29 29),(R u79 Z808 79)⟩,⟨Z1235,Z2782,Z1235,Z1235⟩,⟨(R u98 Z1742 98),Z3439,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R u98 Z2148 98),Z3874,(R (R Z510 u66 66) u73 73)⟩,⟨Z952,(R u128 Z2481 128),(R Z4063 u29 29),Z952⟩,⟨(R u82 Z1329 82),Z2912,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u98 Z1828 98),Z3619,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩,⟨⟨Z618,(R (R Z2217 u111 111) u123 123),(R Z3924 u29 29),Z618⟩,⟨Z1051,(R (R Z2619 u55 55) u59 59),Z4118,Z1051⟩,⟨Z1424,Z2994,Z1424,Z1424⟩,⟨(R u98 Z1936 98),Z3724,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩,⟨⟨Z719,Z2258,(R Z3981 u23 23),Z719⟩,⟨(R u82 Z1115 82),Z2700,Z4139,(R u82 Z1115 82)⟩,⟨Z1534,(R (R u62 Z3203 62) u64 64),Z1534,Z1534⟩,⟨Z2019,Z3773,Z2019,Z2019⟩⟩⟩,⟨⟨⟨(R u69 Z276 69),Z2093,Z3833,(R u69 Z276 69)⟩,⟨(R Z829 u96 96),Z2356,(R Z4047 u27 27),(R Z829 u96 96)⟩,⟨Z1274,(R Z2805 u126 126),Z1274,Z1274⟩,⟨Z1763,Z3458,Z1763,Z1763⟩⟩,⟨⟨(R (R Z533 u15 15) u27 27),(R u98 Z2157 98),Z3878,(R (R Z533 u15 15) u27 27)⟩,⟨Z970,Z2513,Z4085,Z970⟩,⟨Z1375,Z2946,Z1375,Z1375⟩,⟨Z1852,Z3641,Z1852,Z1852⟩⟩,⟨⟨(R u79 Z647 79),Z2223,Z3930,(R u79 Z647 79)⟩,⟨Z1058,(R (R Z2645 u119 119) u123 123),Z4122,Z1058⟩,⟨(R Z1441 u96 96),Z3071,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u98 Z1950 98),Z3738,(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩,⟨⟨(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111),(R (R Z2297 u47 47) u61 61),(R Z4020 u23 23),(R (R (R u79 (R Z774 u71 71) 79) u95 95) u111 111)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2732,Z4148,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R u32 (R u31 Z1611 31) 32),(R u128 (R (R Z3316 u96 96) u126 126) 128),(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨Z2039,Z3791,Z2039,Z2039⟩⟩⟩,⟨⟨⟨Z353,(R (R Z2114 u73 73) u97 97),Z3854,Z353⟩,⟨(R u82 Z909 82),Z2370,(R Z4055 u29 29),(R u82 Z909 82)⟩,⟨Z1288,(R (R Z2883 u55 55) u64 64),Z1288,Z1288⟩,⟨Z1778,Z3505,Z1778,Z1778⟩⟩,⟨⟨(R u79 Z557 79),Z2170,(R Z3900 u23 23),(R u79 Z557 79)⟩,⟨(R u82 Z999 82),(R (R Z2539 u81 81) u97 97),Z4099,(R u82 Z999 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2960 u123 123) u125 125),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1881,Z3683,Z1881,Z1881⟩⟩,⟨⟨(R u79 (R u69 Z658 69) 79),Z2229,Z3938,(R u79 (R u69 Z658 69) 79)⟩,⟨(R u69 Z1069 69),Z2653,Z4128,(R u69 Z1069 69)⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3096 u59 59) u64 64),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R (R (R Z2008 u71 71) u111 111) u119 119),Z3758,(R (R (R Z2008 u71 71) u111 111) u119 119),(R (R (R Z2008 u71 71) u111 111) u119 119)⟩⟩,⟨⟨(R u32 Z789 32),Z2307,(R Z4025 u23 23),(R u32 Z789 32)⟩,⟨(R u32 Z1202 32),(R (R Z2750 u119 119) u125 125),Z4165,(R u32 Z1202 32)⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3325,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩,⟨Z2045,Z3806,Z2045,Z2045⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z2064,Z3826,(R (R Z191 u66 66) u67 67)⟩,⟨(R u79 Z804 79),(R (R Z2328 u111 111) u125 125),(R Z4030 u23 23),(R u79 Z804 79)⟩,⟨Z1218,(R u62 Z2767 62),Z1218,Z1218⟩,⟨(R u98 Z1736 98),Z3341,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨Z405,(R u34 Z2131 34),Z3866,Z405⟩,⟨Z917,(R (R Z2460 u47 47) u64 64),(R Z4060 u29 29),Z917⟩,⟨(R u82 Z1322 82),Z2904,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u34 Z1815 34),Z3616,(R u34 Z1815 34),(R u34 Z1815 34)⟩⟩,⟨⟨Z597,(R (R Z2196 u47 47) u59 59),Z3916,Z597⟩,⟨(R u82 Z1011 82),(R u98 (R u82 Z2587 82) 98),Z4114,(R u82 Z1011 82)⟩,⟨(R u32 Z1413 32),(R u62 Z2966 62),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u69 Z1898 69),Z3719,(R u69 Z1898 69),(R u69 Z1898 69)⟩⟩,⟨⟨Z674,Z2250,Z3951,Z674⟩,⟨(R u82 Z1107 82),Z2682,Z4136,(R u82 Z1107 82)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2014,Z3763,Z2014,Z2014⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z2080,Z3830,(R u69 (R u65 Z238 65) 69)⟩,⟨(R u79 Z810 79),(R u62 Z2339 62),(R Z4036 u27 27),(R u79 Z810 79)⟩,⟨Z1262,Z2783,Z1262,Z1262⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3445,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z512,(R u98 Z2151 98),Z3875,Z512⟩,⟨Z961,(R Z2483 u111 111),Z4079,Z961⟩,⟨(R u82 Z1332 82),(R (R Z2933 u59 59) u61 61),(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u98 Z1829 98),Z3620,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩,⟨⟨Z625,(R (R Z2219 u111 111) u123 123),Z3926,Z625⟩,⟨(R u69 Z1052 69),(R (R Z2620 u55 55) u59 59),Z4119,(R u69 Z1052 69)⟩,⟨Z1428,Z2995,Z1428,Z1428⟩,⟨(R u98 Z1937 98),Z3733,(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩,⟨⟨Z720,Z2259,(R Z3985 u29 29),Z720⟩,⟨(R u82 Z1120 82),(R (R Z2721 u55 55) u61 61),Z4142,(R u82 Z1120 82)⟩,⟨(R (R Z1552 u96 96) u126 126),(R u128 (R u127 Z3295 127) 128),(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,⟨Z2020,Z3784,Z2020,Z2020⟩⟩⟩,⟨⟨⟨(R u69 Z281 69),Z2096,Z3837,(R u69 Z281 69)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2357,(R Z4051 u29 29),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2859,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z1764,Z3488,Z1764,Z1764⟩⟩,⟨⟨(R u79 Z544 79),(R u98 Z2160 98),Z3879,(R u79 Z544 79)⟩,⟨(R u18 Z986 18),Z2525,Z4091,(R u18 Z986 18)⟩,⟨Z1381,Z2947,Z1381,Z1381⟩,⟨Z1854,Z3670,Z1854,Z1854⟩⟩,⟨⟨(R u79 Z648 79),Z2224,Z3931,(R u79 Z648 79)⟩,⟨(R u69 Z1063 69),(R (R Z2646 u119 119) u123 123),Z4124,(R u69 Z1063 69)⟩,⟨(R Z1446 u96 96),(R (R Z3092 u59 59) u64 64),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z1958,Z3739,Z1958,Z1958⟩⟩,⟨⟨(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111),(R (R Z2299 u47 47) u61 61),(R Z4022 u23 23),(R (R (R u79 (R Z775 u71 71) 79) u95 95) u111 111)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2733,Z4150,(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R u32 (R u31 Z1612 31) 32),Z3317,(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨Z2040,Z3801,Z2040,Z2040⟩⟩⟩,⟨⟨⟨(R u7 Z361 7),(R (R Z2115 u73 73) u97 97),Z3858,(R u7 Z361 7)⟩,⟨(R u82 Z910 82),Z2435,(R Z4056 u29 29),(R u82 Z910 82)⟩,⟨(R u18 Z1303 18),(R (R Z2884 u55 55) u64 64),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1789,Z3582,Z1789,Z1789⟩⟩,⟨⟨Z565,(R (R Z2191 u47 47) u59 59),(R Z3902 u29 29),Z565⟩,⟨(R u82 Z1000 82),(R u34 (R u18 Z2560 18) 34),Z4103,(R u82 Z1000 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2961 u123 123) u125 125),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1886,Z3686,Z1886,Z1886⟩⟩,⟨⟨(R u79 (R u69 Z659 69) 79),Z2230,(R Z3943 u23 23),(R u79 (R u69 Z659 69) 79)⟩,⟨(R Z1071 u81 81),Z2654,Z4130,(R Z1071 u81 81)⟩,⟨(R (R Z1496 u95 95) u125 125),(R u128 Z3110 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R (R (R Z2009 u71 71) u111 111) u119 119),Z3759,(R (R (R Z2009 u71 71) u111 111) u119 119),(R (R (R Z2009 u71 71) u111 111) u119 119)⟩⟩,⟨⟨(R u32 Z793 32),(R (R Z2323 u111 111) u125 125),(R Z4026 u23 23),(R u32 Z793 32)⟩,⟨Z1211,(R Z2751 u125 125),Z1211,Z1211⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3327,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩,⟨Z2046,Z3808,Z2046,Z2046⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
