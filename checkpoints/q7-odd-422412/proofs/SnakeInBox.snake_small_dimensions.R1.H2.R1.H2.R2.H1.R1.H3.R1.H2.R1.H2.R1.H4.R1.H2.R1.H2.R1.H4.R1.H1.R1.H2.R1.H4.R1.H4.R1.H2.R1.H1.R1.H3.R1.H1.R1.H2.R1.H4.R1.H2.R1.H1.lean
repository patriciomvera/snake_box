import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2565792 : Store4 := (node (node (node (node (node (lf 155655) (lf 102816485367955) (lf 778271) (lf 155655)) (node (lf 117108257235091) (lf 4094074909) (lf 134156727763122) (lf 117108257235091)) (node (lf 2214846493) (lf 12175256455500821782538) (lf 3375425) (lf 2214846493)) (node (lf 102816082665643) (lf 5973385299) (lf 3441023) (lf 102816082665643))) (node (node (lf 92919001325703) (lf 12685058227) (lf 16242262243) (lf 92919001325703)) (node (lf 828750302635262088) (lf 1441185969646010416) (lf 3285391) (lf 828750302635262088)) (node (lf 368681) (lf 6241755211) (lf 3342667) (lf 368681)) (node (lf 4094042157) (lf 12617996333166656897094) (lf 113259898847256) (lf 4094042157))) (node (node (lf 918828892453707914) (lf 12349530278) (lf 58830516477995) (lf 918828892453707914)) (node (lf 120407194837147) (lf 118211393167559) (lf 3440927) (lf 120407194837147)) (node (lf 127004935774343) (lf 114912858300615) (lf 3473761) (lf 127004935774343)) (node (lf 11142112670088899674150) (lf 119311374647496) (lf 126454441230366) (lf 11142112670088899674150))) (node (node (lf 936836693155217544) (lf 11584834534455804051498) (lf 15906726061) (lf 936836693155217544)) (node (lf 85837127663781805736280084) (lf 7047159881) (lf 3457327) (lf 85837127663781805736280084)) (node (lf 15637749927) (lf 63228026216531) (lf 3375473) (lf 15637749927)) (node (lf 97318524493969) (lf 6241869901) (lf 128655343566906) (lf 97318524493969)))) (node (node (node (lf 1204363) (lf 133603213631667) (lf 6376054815) (lf 1204363)) (node (lf 17044108140563) (lf 12685107373) (lf 16443662517) (lf 17044108140563)) (node (lf 2214846481) (lf 129206509478091) (lf 3547567) (lf 2214846481)) (node (lf 129205167038635) (lf 5973385237) (lf 85771570872336) (lf 129205167038635))) (node (node (lf 1138699) (lf 16443187381) (lf 1612345848116297766) (lf 1138699)) (node (lf 1269787) (lf 178126521466952) (lf 3416479) (lf 1269787)) (node (lf 1482925) (lf 5436448781) (lf 3162451) (lf 1482925)) (node (lf 12684992683) (lf 119311441748167) (lf 100066027552796) (lf 12684992683))) (node (node (lf 5301985297) (lf 3825655849) (lf 1630361895557480490) (lf 5301985297)) (node (lf 120407060603019) (lf 127008023109831) (lf 3178789) (lf 120407060603019)) (node (lf 127005875298439) (lf 13960339654) (lf 3162467) (lf 127005875298439)) (node (lf 11812593830) (lf 51133398278171) (lf 117659421818926) (lf 11812593830))) (node (node (lf 1204243) (lf 103916399648939) (lf 202317388120112) (lf 1204243)) (node (lf 8117414157133615939724) (lf 13490512009) (lf 3277107) (lf 8117414157133615939724)) (node (lf 12416524425) (lf 12470512453668838203410) (lf 3424627) (lf 12416524425)) (node (lf 97318323159184) (lf 12839352759550854397980) (lf 1687630) (lf 97318323159184)))) (node (node (node (lf 319495) (lf 1089971177462849682) (lf 1585318751787155488) (lf 319495)) (node (lf 47832447000599) (lf 516155) (lf 2007229) (lf 47832447000599)) (node (lf 270361) (lf 129207314800843) (lf 3293509) (lf 270361)) (node (lf 129205167022219) (lf 14295916693) (lf 119856431841296) (lf 129205167022219))) (node (node (lf 2885902347) (lf 30239992635415) (lf 127558852821158) (lf 2885902347)) (node (lf 32437673615379) (lf 14228750536) (lf 3547567) (lf 32437673615379)) (node (lf 56628540203047) (lf 15906480331) (lf 3211609) (lf 56628540203047)) (node (lf 11879686285) (lf 1777753) (lf 128653330300956) (lf 11879686285))) (node (node (lf 5301854215) (lf 11511025036863824265240) (lf 129758144512170) (lf 5301854215)) (node (lf 102815008776331) (lf 1035941177416278150) (lf 3309861) (lf 102815008776331)) (node (lf 1384489) (lf 663631) (lf 3309929) (lf 1384489)) (node (lf 3288719401) (lf 12765570287405265141786) (lf 117659958689846) (lf 3288719401))) (node (node (lf 5570256915) (lf 103366643826858) (lf 63228563054643) (lf 5570256915)) (node (lf 2214846487) (lf 15638012041) (lf 3506487) (lf 2214846487)) (node (lf 58827026571307) (lf 133604958691475) (lf 3252619) (lf 58827026571307)) (node (lf 32439284424723) (lf 121510733389981) (lf 133055269191766) (lf 32439284424723)))) (node (node (node (lf 13355786375) (lf 4094074931) (lf 194621209395299) (lf 13355786375)) (node (lf 47830836371463) (lf 4228341791) (lf 25636356158) (lf 47830836371463)) (node (lf 88521357598865) (lf 981897982156300426) (lf 3293511) (lf 88521357598865)) (node (lf 1417261) (lf 16443416725) (lf 1179664) (lf 1417261))) (node (node (lf 13624500363) (lf 11437260579116744491030) (lf 7047274537) (lf 13624500363)) (node (lf 50031738740763) (lf 56630151012359) (lf 3490065) (lf 50031738740763)) (node (lf 96218610196615) (lf 15906480269) (lf 3244381) (lf 96218610196615)) (node (lf 1433647) (lf 5973286937) (lf 102265185058846) (lf 1433647))) (node (node (lf 114910844559501) (lf 101716906541208) (lf 7315742797) (lf 114910844559501)) (node (lf 120409073868939) (lf 5973286983) (lf 3162411) (lf 120409073868939)) (node (lf 3825541129) (lf 114912858316945) (lf 3178861) (lf 3825541129)) (node (lf 3288670225) (lf 120960977551514) (lf 1490998) (lf 3288670225))) (node (node (lf 14161240211) (lf 1548349) (lf 134706483716275) (lf 14161240211)) (node (lf 10738720922) (lf 58829979639883) (lf 3391803) (lf 10738720922)) (node (lf 58827831861259) (lf 133605361344659) (lf 3416479) (lf 58827831861259)) (node (lf 11289920813158069854226) (lf 6376087631) (lf 1917034) (lf 11289920813158069854226))))) (node (node (node (node (lf 141838208024582) (lf 133603213615283) (lf 6376087639) (lf 141838208024582)) (node (lf 99516339658901) (lf 4094009373) (lf 133605831098546) (lf 99516339658901)) (node (lf 2214846493) (lf 12175328513094859710474) (lf 3473729) (lf 2214846493)) (node (lf 96218878664843) (lf 6241820755) (lf 3473791) (lf 96218878664843))) (node (node (lf 92919001391241) (lf 12148170901) (lf 1892455) (lf 92919001391241)) (node (lf 972865490711117960) (lf 1441185969646010400) (lf 3293443) (lf 972865490711117960)) (node (lf 160532187676712) (lf 7315497035) (lf 3408207) (lf 160532187676712)) (node (lf 3288702989) (lf 12617996333166656897046) (lf 117657945423896) (lf 3288702989))) (node (node (lf 2080514059) (lf 12282380454) (lf 1630362445917470794) (lf 2080514059)) (node (lf 102814874558611) (lf 127007486189767) (lf 3473695) (lf 102814874558611)) (node (lf 100617059360903) (lf 114363102478534) (lf 3490145) (lf 100617059360903)) (node (lf 97318524510375) (lf 119311240331416) (lf 128653464518686) (lf 97318524510375))) (node (node (lf 936845489248239752) (lf 11584834534455804051482) (lf 130307833036972) (lf 936845489248239752)) (node (lf 85837127663781805736280076) (lf 14027399367) (lf 3506479) (lf 85837127663781805736280076)) (node (lf 12416589993) (lf 63227757748243) (lf 3457393) (lf 12416589993)) (node (lf 97318457409704) (lf 6241869853) (lf 1523770) (lf 97318457409704)))) (node (node (node (lf 9799024774) (lf 133602945163411) (lf 6241853521) (lf 9799024774)) (node (lf 17044108140551) (lf 12685107357) (lf 134706416484532) (lf 17044108140551)) (node (lf 270367) (lf 129207314784459) (lf 3178821) (lf 270367)) (node (lf 102816082649227) (lf 14564368595) (lf 86871082516496) (lf 102816082649227))) (node (node (lf 221195) (lf 1499191) (lf 1612345298024710182) (lf 221195)) (node (lf 32437673631771) (lf 1679561) (lf 3449251) (lf 32437673631771)) (node (lf 12081004712) (lf 7315628109) (lf 3342675) (lf 12081004712)) (node (lf 11611234445) (lf 14497276114) (lf 113260167282716) (lf 11611234445))) (node (node (lf 3154370571) (lf 3825655833) (lf 130307900137643) (lf 3154370571)) (node (lf 120409073885339) (lf 118211393151111) (lf 3195173) (lf 120409073885339)) (node (lf 819750800968704134) (lf 13893189830) (lf 3309923) (lf 819750800968704134)) (node (lf 11745444006) (lf 51133398212635) (lf 1425454) (lf 11745444006))) (node (node (lf 3422740499) (lf 103916399648923) (lf 202317387923504) (lf 3422740499)) (node (lf 8117414155484147122316) (lf 14564335817) (lf 3309875) (lf 8117414155484147122316)) (node (lf 15637881001) (lf 120410953392339) (lf 3277173) (lf 15637881001)) (node (lf 1466419) (lf 14832853205) (lf 119861129461846) (lf 1466419)))) (node (node (node (lf 581639) (lf 1089973376486105234) (lf 1859683) (lf 581639)) (node (lf 30238650327059) (lf 516151) (lf 1810621) (lf 30238650327059)) (node (lf 270353) (lf 120410416439435) (lf 3342661) (lf 270353)) (node (lf 837765199746654346) (lf 14832836821) (lf 126453501706256) (lf 837765199746654346))) (node (node (lf 13624254603) (lf 11437260579666835947558) (lf 127558852591782) (lf 13624254603)) (node (lf 50029859659795) (lf 1630279) (lf 3383707) (lf 50029859659795)) (node (lf 56628003266567) (lf 13758980237) (lf 3359067) (lf 56628003266567)) (node (lf 15906250925) (lf 5973401685) (lf 1277980) (lf 15906250925))) (node (node (lf 5301985311) (lf 101717107974297) (lf 129758144315562) (lf 5301985311)) (node (lf 120407194820747) (lf 1035945575462789254) (lf 3326245) (lf 120407194820747)) (node (lf 3825541159) (lf 663629) (lf 3342697) (lf 3825541159)) (node (lf 3288719401) (lf 120410684874907) (lf 119858981978166) (lf 3288719401))) (node (node (lf 5570453523) (lf 103366643826842) (lf 1666395641519816754) (lf 5570453523)) (node (lf 2080595991) (lf 1663051) (lf 3522871) (lf 2080595991)) (node (lf 58827831877675) (lf 133605361377491) (lf 3449251) (lf 58827831877675)) (node (lf 63225878470707) (lf 14832853149) (lf 1753174) (lf 63225878470707)))) (node (node (node (lf 13356032135) (lf 4094107701) (lf 133606435250403) (lf 13356032135)) (node (lf 47832447049751) (lf 4228309039) (lf 3162371) (lf 47832447049751)) (node (lf 88521223381137) (lf 1053955576194228362) (lf 3342663) (lf 88521223381137)) (node (lf 3288703019) (lf 9003002018649834406036) (lf 85772107743256) (lf 3288703019))) (node (node (lf 909820593553113227) (lf 101167352135846) (lf 1621353597059530792) (lf 909820593553113227)) (node (lf 87421711769747) (lf 56630687883271) (lf 3490077) (lf 87421711769747)) (node (lf 127005338443943) (lf 1695823) (lf 3342685) (lf 127005338443943)) (node (lf 3288719403) (lf 12691760790363645214744) (lf 113260301500446) (lf 3288719403))) (node (node (lf 114910844559497) (lf 1531963) (lf 7315742765) (lf 114910844559497)) (node (lf 8043492070650799079562) (lf 7047028807) (lf 3244331) (lf 8043492070650799079562)) (node (lf 7046897705) (lf 114912858284177) (lf 3244397) (lf 7046897705)) (node (lf 401449) (lf 120410617757850) (lf 117660227125306) (lf 401449))) (node (node (lf 14161436819) (lf 4094124085) (lf 134706483585203) (lf 14161436819)) (node (lf 1310879) (lf 50033081278475) (lf 3473723) (lf 1310879)) (node (lf 10994520702001000833034) (lf 981902380739747986) (lf 3359103) (lf 10994520702001000833034)) (node (lf 11289920815357093109778) (lf 778331) (lf 1982578) (lf 11289920815357093109778))))) (node (node (node (node (lf 1138823) (lf 133602810945683) (lf 6376087631) (lf 1138823)) (node (lf 117108525703317) (lf 103916399665309) (lf 204517015191604) (lf 117108525703317)) (node (lf 2214846489) (lf 12175328519691929477130) (lf 3506497) (lf 2214846489)) (node (lf 129204361732267) (lf 7852433491) (lf 3506559) (lf 129204361732267))) (node (node (lf 110511187435657) (lf 16443154611) (lf 56631493189671) (lf 110511187435657)) (node (lf 972878684850651272) (lf 1441185969645944864) (lf 3326211) (lf 972878684850651272)) (node (lf 1417385) (lf 5167996941) (lf 3457359) (lf 1417385)) (node (lf 7315365933) (lf 12617996333166656798742) (lf 1245208) (lf 7315365933))) (node (node (lf 3154370577) (lf 1515577) (lf 1630362445917470762) (lf 3154370577)) (node (lf 120407060603027) (lf 113812943986823) (lf 3490079) (lf 120407060603027)) (node (lf 127005875364007) (lf 114363102478534) (lf 3514795) (lf 127005875364007)) (node (lf 96768768688294) (lf 1794139) (lf 133051511095326) (lf 96768768688294))) (node (node (lf 936845490254913676) (lf 11584834534455803985946) (lf 7315726385) (lf 936845490254913676)) (node (lf 8117288054694580748428) (lf 14564270279) (lf 3522863) (lf 8117288054694580748428)) (node (lf 11879653513) (lf 63228026183699) (lf 3482023) (lf 11879653513)) (node (lf 97318457409680) (lf 6241820701) (lf 117661569302606) (lf 97318457409680)))) (node (node (node (lf 1105927) (lf 133603213598867) (lf 1585318752055656480) (lf 1105927)) (node (lf 30238650343447) (lf 12685058205) (lf 2007277) (lf 30238650343447)) (node (lf 2214830097) (lf 120410282221707) (lf 3195205) (lf 2214830097)) (node (lf 129205167055019) (lf 14832804051) (lf 113259361976336) (lf 129205167055019))) (node (node (lf 352267) (lf 31339772796951) (lf 127008828350631) (lf 352267)) (node (lf 50029859676187) (lf 1745097) (lf 3482023) (lf 50029859676187)) (node (lf 1368103) (lf 14027432139) (lf 3424599) (lf 1368103)) (node (lf 15906218155) (lf 14497276102) (lf 117658213859356) (lf 15906218155))) (node (node (lf 5301854219) (lf 3825639449) (lf 129207851638955) (lf 5301854219)) (node (lf 102815008776339) (lf 127007486173319) (lf 3227941) (lf 102815008776339)) (node (lf 1035923583082487942) (lf 1712209) (lf 3424615) (lf 1035923583082487942)) (node (lf 1450033) (lf 12765570287955625000986) (lf 102266795671606) (lf 1450033))) (node (node (lf 5570224147) (lf 103916399583387) (lf 202317119488048) (lf 5570224147)) (node (lf 8117414157133615890572) (lf 15638077641) (lf 3359031) (lf 8117414157133615890572)) (node (lf 15637749897) (lf 133605092925651) (lf 3309941) (lf 15637749897)) (node (lf 32439284441139) (lf 121510733455517) (lf 126458199326806) (lf 32439284441139)))) (node (node (node (lf 4764917767) (lf 1482805) (lf 63229100089443) (lf 4764917767)) (node (lf 47830836371475) (lf 516143) (lf 134156258083004) (lf 47830836371475)) (node (lf 88521357631641) (lf 129206509461643) (lf 3162439) (lf 88521357631641)) (node (lf 1053937981860438154) (lf 16443449557) (lf 128652524994576) (lf 1053937981860438154))) (node (node (lf 11476885643) (lf 11437260579666835947542) (lf 127008761233574) (lf 11476885643)) (node (lf 32437673615371) (lf 47834058006599) (lf 3162383) (lf 32437673615371)) (node (lf 10847144912192706764806) (lf 14832771277) (lf 3391835) (lf 10847144912192706764806)) (node (lf 12684992653) (lf 5973401673) (lf 95668115193886) (lf 12684992653))) (node (node (lf 9961593105863934033926) (lf 101717107875993) (lf 129207784521898) (lf 9961593105863934033926)) (node (lf 120409073901723) (lf 1646665) (lf 3162407) (lf 120409073901723)) (node (lf 3825606697) (lf 663625) (lf 3391851) (lf 3825606697)) (node (lf 401455) (lf 120960977617098) (lf 126456051843126) (lf 401455))) (node (node (lf 12013707411) (lf 103366643761306) (lf 1666395090623021106) (lf 12013707411)) (node (lf 86441664369572614550798358) (lf 50033081294923) (lf 3211577) (lf 86441664369572614550798358)) (node (lf 58827831894059) (lf 120410953375891) (lf 3187075) (lf 58827831894059)) (node (lf 63225610002451) (lf 14832803997) (lf 1785946) (lf 63225610002451)))) (node (node (node (lf 108862792335495) (lf 3825639445) (lf 15705358563) (lf 108862792335495)) (node (lf 1253401) (lf 4228309023) (lf 3187075) (lf 1253401)) (node (lf 88521290514584) (lf 1053962173263995018) (lf 3162443) (lf 88521290514584)) (node (lf 4094009387) (lf 1761367) (lf 86871619387416) (lf 4094009387))) (node (node (lf 86321394720907) (lf 101167352135846) (lf 15638003880) (lf 86321394720907)) (node (lf 87421711769739) (lf 12027664488512367419398) (lf 3359007) (lf 87421711769739)) (node (lf 100616656707719) (lf 5302214727) (lf 3318163) (lf 100616656707719)) (node (lf 3288719399) (lf 119311441764505) (lf 117658348077086) (lf 3288719399))) (node (node (lf 114910844690577) (lf 33539064487979) (lf 1639370194860736556) (lf 114910844690577)) (node (lf 8043618171440365453450) (lf 5973352521) (lf 3309867) (lf 8043618171440365453450)) (node (lf 11879653543) (lf 114912656949392) (lf 3309933) (lf 11879653543)) (node (lf 401425) (lf 1810525) (lf 119859250413626) (lf 401425))) (node (node (lf 945853788618653843) (lf 4094124077) (lf 134156727894226) (lf 945853788618653843)) (node (lf 1302682) (lf 58829174300683) (lf 3522875) (lf 1302682)) (node (lf 10994736874783114616842) (lf 1089988771796639890) (lf 3383707) (lf 10994736874783114616842)) (node (lf 102816619602099) (lf 778327) (lf 102816619602099) (lf 102816619602099))))) (node (node (node (node (lf 1204359) (lf 102816619585683) (lf 6376087583) (lf 1204359)) (node (lf 954862087519248530) (lf 12685107381) (lf 16443662549) (lf 954862087519248530)) (node (lf 2214846481) (lf 120410416455883) (lf 3522881) (lf 2214846481)) (node (lf 102815948431499) (lf 6241853525) (lf 3539327) (lf 102815948431499))) (node (node (lf 900812294115631238) (lf 12685090997) (lf 1612345848116297798) (lf 900812294115631238)) (node (lf 972878685320454280) (lf 1441185969377509408) (lf 3350935) (lf 972878685320454280)) (node (lf 1482921) (lf 6241787981) (lf 3490127) (lf 1482921)) (node (lf 11879686315) (lf 12617996332616565440534) (lf 86871887822876) (lf 11879686315))) (node (node (lf 5301854225) (lf 3825655861) (lf 1630362445917274154) (lf 5301854225)) (node (lf 102814874558603) (lf 127008023060679) (lf 3522847) (lf 102814874558603)) (node (lf 127005338427527) (lf 13960339658) (lf 3539297) (lf 127005338427527)) (node (lf 11812593834) (lf 51133398278219) (lf 1294366) (lf 11812593834))) (node (node (lf 936845490254913672) (lf 11584834533905444192282) (lf 202317388120144) (lf 936845490254913672)) (node (lf 8117414157133615939732) (lf 15638012103) (lf 3162419) (lf 8117414157133615939732)) (node (lf 15637815465) (lf 12470512451469814947858) (lf 3391859) (lf 15637815465)) (node (lf 97318457376912) (lf 6241755165) (lf 119860592590926) (lf 97318457376912)))) (node (node (node (lf 188423) (lf 837769598330101906) (lf 1585318752055590944) (lf 188423)) (node (lf 47830836387863) (lf 12684992669) (lf 2007261) (lf 47830836387863)) (node (lf 270365) (lf 129206375243915) (lf 3227973) (lf 270365)) (node (lf 129204361715851) (lf 16443416787) (lf 117657408552976) (lf 129204361715851))) (node (node (lf 614411) (lf 31339772698647) (lf 127558852821190) (lf 614411)) (node (lf 50031738724379) (lf 1745101) (lf 3514795) (lf 50031738724379)) (node (lf 56628003282983) (lf 14832738507) (lf 3490135) (lf 56628003282983)) (node (lf 12685025453) (lf 14430126278) (lf 126454307012636) (lf 12685025453))) (node (node (lf 3154370567) (lf 3825541145) (lf 129758144512202) (lf 3154370567)) (node (lf 120407194820755) (lf 127008023044231) (lf 3260709) (lf 120407194820755)) (node (lf 1035927981128999046) (lf 5436465225) (lf 3457383) (lf 1035927981128999046)) (node (lf 3288719405) (lf 12765570287955624935450) (lf 113261912113206) (lf 3288719405))) (node (node (lf 3422773267) (lf 102816351084699) (lf 1990771) (lf 3422773267)) (node (lf 1302559) (lf 15638143177) (lf 3424567) (lf 1302559)) (node (lf 1400875) (lf 133605361361107) (lf 3342709) (lf 1400875)) (node (lf 63225610018867) (lf 14832853197) (lf 128657222615126) (lf 63225610018867)))) (node (node (node (lf 11208302727) (lf 3825639475) (lf 194620672491619) (lf 11208302727)) (node (lf 30238650327047) (lf 516127) (lf 778303) (lf 30238650327047)) (node (lf 88521357631633) (lf 129207314768011) (lf 3211591) (lf 88521357631633)) (node (lf 1053944578930204810) (lf 14564368533) (lf 133050571571216) (lf 1053944578930204810))) (node (node (lf 13624369291) (lf 11437260579666835849238) (lf 7047274569) (lf 13624369291)) (node (lf 50029859659787) (lf 56630687948871) (lf 3244303) (lf 50029859659787)) (node (lf 100617059377319) (lf 15906513101) (lf 3490139) (lf 100617059377319)) (node (lf 15906349229) (lf 5973401625) (lf 100066161770526) (lf 15906349229))) (node (node (lf 82209907429036952849055752) (lf 101717040857256) (lf 1941613) (lf 82209907429036952849055752)) (node (lf 120409073868947) (lf 5436416071) (lf 3211559) (lf 120409073868947)) (node (lf 7046832169) (lf 663569) (lf 3457387) (lf 7046832169)) (node (lf 401453) (lf 120960977617050) (lf 128655075131446) (lf 401453))) (node (node (lf 12013756563) (lf 102816283967642) (lf 134706483716307) (lf 12013756563)) (node (lf 10738720922) (lf 58829174317131) (lf 3359035) (lf 10738720922)) (node (lf 58827026554891) (lf 133605092909203) (lf 3219847) (lf 58827026554891)) (node (lf 11289668611578937106450) (lf 14832738461) (lf 1884262) (lf 11289668611578937106450)))) (node (node (node (lf 84122371432583) (lf 12416622771) (lf 16242229475) (lf 84122371432583)) (node (lf 48932092846103) (lf 4094107697) (lf 3227907) (lf 48932092846103)) (node (lf 88521290514576) (lf 5436448843) (lf 3244363) (lf 88521290514576)) (node (lf 7315234859) (lf 48934106587159) (lf 100065759117336) (lf 7315234859))) (node (node (lf 95118293082253) (lf 12349530290) (lf 1925227) (lf 95118293082253)) (node (lf 102815008792731) (lf 12027736546106405347334) (lf 3408159) (lf 102815008792731)) (node (lf 127005875314855) (lf 12322848423588720623686) (lf 3375457) (lf 127005875314855)) (node (lf 3154468903) (lf 119311441666201) (lf 119857371365406) (lf 3154468903))) (node (node (lf 792721505079361672) (lf 94902964506261946789871642) (lf 15906726093) (lf 792721505079361672)) (node (lf 1286173) (lf 7047094345) (lf 3440943) (lf 1286173)) (node (lf 12416524455) (lf 1728595) (lf 3285391) (lf 12416524455)) (node (lf 97318524526737) (lf 6241869909) (lf 126456320278586) (lf 97318524526737))) (node (node (lf 86321931657363) (lf 4094124061) (lf 134156727894194) (lf 86321931657363)) (node (lf 1318945) (lf 58829979607051) (lf 3350935) (lf 1318945)) (node (lf 10994736881380184383498) (lf 1089990970819895442) (lf 3408255) (lf 10994736881380184383498)) (node (lf 133602945179827) (lf 778319) (lf 133602945179827) (lf 133602945179827))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a41fc8351067d 0xffc19f43f98bea 0xeaa2ffc3510bfb 0xac2300c23f08f6) (w 0xd24184860385d6 0xb8c1a346058696 0xb041d646078696 0x12f62be84bc8c13)) (q (w 0x7042a6857309bd 0x172c14981310856 0x1402305c5f70bb2 0x2e407a460d8afa) (w 0xfec085860f852e 0x18462fa85c70bc6 0x141a309c359068d 0x11dc1d545078962))) (q (q (w 0xb041588309089e 0xeb41d88487091a 0x106c21746158762 0x186617683488c2f) (w 0x10421dfc3bf0561 0xeb230dc10b0802 0x14fa302c4870c0a 0x15ec24c461d897a)) (q (w 0xf0c1d5461f8966 0x186e30e861a8787 0x15ea30ec5c70c22 0x188624c853f0afa) (w 0xfec14986238822 0x13da312c5f50bb2 0x3fc31244f78afa 0xd1c1a6861d01f6)))) (q (q (q (w 0x1f403f85b28c3b 0x63c05480af0016 0x4c411885cb04ce 0x12ac27c854d0856) (w 0x12642bf85810952 0x17642f183fb0526 0x1342118c16f0bea 0x189e09185110a7a)) (q (w 0x8c42fb46298552 0xb2415983c30c3a 0x113c20984530596 0xc2424783d5091a) (w 0x153a118c2c10562 0x153e21583c3895a 0x182e2e581d50c15 0xb241598231031a))) (q (q (w 0x113c209845302de 0x123416082b10612 0x4ac0c2814c8463 0x1876121823f02be) (w 0x8c230dc61b01e9 0x114c16582c90c3a 0xb041588309091a 0xc24227847708f2)) (q (w 0x185430282c10562 0x8c62448487091a 0x18161618619085d 0xf5230ac245047d) (w 0x8c42f946198622 0x18ae0b0843c8463 0xf52316c3b10755 0xcb4301462f86e6))))) (q (q (q (q (w 0xd22319c3490c63 0x8c42fc4635865a 0x18de1ad82b08463 0x82c11f463986b2) (w 0x42c07d85c28c77 0x181c169463d81fe 0x113c20d863f8696 0x1842320c005062a)) (q (w 0x454153842b045e 0x21c280854d098a 0x29425984ab095e 0x15ec2c08585014e) (w 0x58c1db84990b4a 0x44c0ee812b0c4a 0xa4c0c681c9030a 0x17dc2ec860b0b32))) (q (q (w 0xd6430c824307fa 0x104c23b8479069a 0x114c227834702de 0x6415883c10612) (w 0xacc16682c50036 0x2c2448487091e 0x182e246839d0c82 0x18da263c4b1098d)) (q (w 0x18961a583490612 0x13342adc5710ab5 0xf8421c812308ba 0x11b4235827b04fa) (w 0x14fc2b082a5081e 0x12642bd84b30a02 0x156c28744b38522 0xf840d282a908ba)))) (q (q (q (w 0x1044207846b0766 0x140429f8561054a 0x151425c455b87fa 0xd5c30f855a8973) (w 0x156e1fe811303ba 0x50c31bc18d0395 0xa5414985cb0bb2 0x191609881c08c87)) (q (w 0x12cc2f186430ab5 0xff408981dd06ae 0xc242fa82b105aa 0xe74320800b0622) (w 0x18942fb85990696 0x17e424682310c16 0x82411f44b3890e 0xf5423b844e8c4b))) (q (q (w 0x11de247848d0622 0x9c2320c34d0691 0x181421e46438412 0x106c217843502c2) (w 0x8c42fc860b0966 0x182e0ea82a68967 0x113c18486050561 0x181624684870836)) (q (w 0x17da30ec20b0c39 0x161424c46478c0a 0x192e26284af0c93 0x1842326c0070c39) (w 0x16ca327c5c70136 0x2a405d826504fe 0x13e4262864f01fa 0x15fc2c284a9095e)))))) (q (q (q (q (q (w 0x12a61fe825b0932 0x3d427085650985 0x171c0e0810f0136 0x3340ea81310b66) (w 0x9cc2e580a90186 0x5bc25485e3031a 0x12a42f1464f87fa 0x19342ec864f041a)) (q (w 0x5bc23b84890922 0x9ca254c6470c0a 0x16e2323c20d019a 0x17322dac5b5031a) (w 0xa4c2da86470c3a 0x12a414a82970522 0x1c24484910c0a 0x156c0ef85988953))) (q (q (w 0x57c095814d038e 0x16622dac23f0486 0xacc1a4855b06b6 0x156e16a81310856) (w 0x71c0e5815d029d 0x17642ad85cb029f 0x12ac2a685b50bee 0x1c2fa84990b02)) (q (w 0x178c1fe829105aa 0x9c424684510826 0x4b4121455b8922 0x156c15845b58856) (w 0x114c20d84790612 0x121c25984a908a2 0x11dc24682310912 0xff42f542318bf2)))) (q (q (q (w 0x18cc1a5447787f6 0x12a60a38432891b 0x139a259c20d0015 0x48c0fc84c90aea) (w 0xb8c17583ac89cf 0x181627b85008ab7 0x9ca30ec1450861 0x95405046338516)) (q (w 0x193614882a48c8f 0x14142a1c5450a85 0x14962b285248a0b 0x13ba293c5450a4d) (w 0x15f429944ab8956 0x15e427c44ef8a7e 0xb241a144bf897e 0x16062c084988a67))) (q (q (w 0x193e1f7830707b1 0x13821dfc3bd077d 0xff42e444e1895a 0x13b62be84ec8b93) (w 0x12bc278457d8a02 0x14b2278c4c5046e 0x1946260852d8ae6 0x12c42724653874a)) (q (w 0x19560a2824289cb 0x131232bc3ef0561 0x15dc26544af895e 0x13a2262c12309ea) (w 0x128626781fb0942 0x134a274c50b0551 0x189a253c123094e 0x9c210ec2a9043a))))) (q (q (q (q (w 0x3f2269c273006a 0xff42ed44f581aa 0x344066800a8bb7 0x19660c681c48c4f) (w 0x2a32dc41b08a1 0x5140e4465d819e 0x14d62bc85348cbf 0xf52330c2c10691)) (q (w 0x5140e546638626 0xa94306857a8ccb 0x1314128457b8932 0x131620a85c284a3) (w 0x8fa2c2c5450b09 0x12b42b1460d840e 0xab4157835c8ccf 0x19ae16683488cd3))) (q (q (w 0x3da2b4c5730ad1 0x2ec07b466d822a 0x87c113827281ef 0x19c60c081c68cdf) (w 0x126a339c60504c5 0xc26486758aea 0x5c40bb86778246 0x159e2bc85668cf3)) (q (w 0x8ea043c397010d 0x126c001467b83d6 0x69c0cb449b893a 0x19f612585a4893b) (w 0x172a302c60504c9 0x17a233fc5e302ea 0x7cc133468187fe 0x12c427e4683892e)))) (q (q (q (w 0xd401b84548963 0x1a16188834a89fb 0xc44343c3fd0bc9 0x140a344c3ff08ee) (w 0x6340e344ad895a 0x12b625685628d17 0xf542b1c3eb0cad 0x1a1e1ff86868caf)) (q (w 0x155a346c3950915 0x112427d85578aca 0x6bc0e345658d06 0x71a347c1a90d07) (w 0x15e42aa469182ba 0x1a4e1c7837c8aab 0x1472294c5750a51 0xc441ed451d8aea))) (q (q (w 0x15362b9854c8d2b 0xeba2b9c2c90695 0xe4c15846978036 0x1a6e01a81c68d33) (w 0x3f234ec01b0759 0x4a40f4469f819e 0x159620a856483d3 0x90a350c2cb075d)) (q (w 0x49412c46a383d6 0x79c09281e48d4b 0x79e01b834683cb 0x8fc353c15f0299) (w 0x142a355c2430d53 0x142e15480030cea 0x7b60f681f10ced 0x9da33ac2090485))))))) (q (q (q (q (q (q (w 0xd5c20846ad8412 0x1ac601b834a8d5f 0xeb2359c3730755 0x19cc32646b5877e) (w 0xc441a1467384fe 0xebc17283aa8d6f 0x128625081228d73 0x1aee1ed832f07ad)) (q (w 0x1af6204808f01e9 0x107a35fc2090905 0x188420646c1885a 0x1b1629a857e8d87) (w 0xbd617a82fb0a15 0xf5c1ea80370635 0x89423d848a85f7 0xbe405683ce8d8f))) (q (q (w 0xa6405580f48d93 0x1b2e08b80fa8533 0x72a366c2c9075d 0x15fc24c46918d22) (w 0x129427f85208aff 0x113a181c0030606 0x1b4618486cf88be 0x11fa08cc11901f5)) (q (w 0x2fc07c46d38412 0x119e1a884668dab 0x14ba329c65301e9 0x16161d284990b0a) (w 0x902307c64b0c1d 0xaa2325c13d04aa 0x160c24c45138a26 0x14be2a2852e8b07)))) (q (q (q (w 0x161604d829d0b09 0x126413384b10b0d 0x13ce28484f28daf 0x142624c82350b0e) (w 0x8e236cc2b3075d 0x6c12046db89e6 0x1b7e04d80f48dbb 0xaa2370c1630481)) (q (w 0xb3421a450f8a1e 0x10bc31584348dc7 0x13e42bc857e8c57 0xd1a2bcc26509f3) (w 0x2e413346e5862a 0x144628882a884cf 0xf6a29bc5450a6d 0x26c11a46e781b2))) (q (q (w 0xe6e042839a846b 0xf3227cc4f904c5 0x17fa362c4990d8a 0xa7436f46e9856e) (w 0x186e200861a8dbf 0xa251c4a30005 0x127c00144a5894a 0x127e26481228007)) (q (w 0x48a264c4cb0245 0x133c09144cb899a 0x48e2688122899b 0x1262154c50d0551) (w 0x151425d44998b0e 0x133e2ba85488977 0x12d2268c5750a29 0x15d426a44b58aea))))) (q (q (q (q (w 0x13662ba84d889ab 0xaa2264c5770991 0x15c400142a98aee 0x132e2b884ca8007) (w 0x1332286c5710a1d 0x14f428c44cd8abe 0x128e29e84a28a1f 0x1292288c53d0a21)) (q (w 0xe3c36344a589fe 0x145619b846289ff 0x161228cc4090dbd 0x14d4291453d8812) (w 0x151613f82a28a47 0x9dc13981a90329 0x157e00480790a93 0x13aa2b8c61f0a01))) (q (q (w 0xe3c24145758946 0x2f407c457788fe 0x161e03d837a8b0b 0x14aa363c1490481) (w 0x7ac30a46df894a 0x1bb61af83d68dd7 0x3d2377c2cf075d 0xa8a378c649095e)) (q (w 0x15c415146f38a0e 0x1bd628885508ae3 0x197237bc09505e9 0x146c15f465d81a6) (w 0xd7c1d546f9894a 0xa9c256846c8df7 0xfd41fb82b0895b 0x121c1b6839a87ef)))) (q (q (q (w 0x1bf616783ac8737 0xeb237fc41b089d 0xdb423e4701858e 0x122423f4487890e) (w 0xcfa382c1ff0e07 0xc6a383c3270642 0x8b40fb47098662 0x143429c83e883ef)) (q (w 0xcfc01783048a73 0x1c2e1998060860b 0x110a386c2b30759 0x154a387c32b0642) (w 0x14142064553894e 0x89424545058546 0x10d417384308e23 0x124e249827285cf))) (q (q (w 0x842389c0cb04e5 0x1c5613b82750442 0x1226244820308fd 0xdf238bc0c704e9) (w 0x8fa38cc3d900f2 0x1ec2af471b80ee 0x134e10484d28abf 0x4aa11ec2090479)) (q (w 0x129c2b7471d8512 0xfc41f682b08e3f 0x132c26d817c87db 0x1886310840e87e3) (w 0xc16182851d09d1 0x3e228ec6f50875 0x6c0a546f5822e 0x84a390c431085e)))))) (q (q (q (q (q (w 0x1c8e1218241043e 0x91415347258292 0x18c61c586308e4f 0x1ca61b18095074d) (w 0x180e1c983350c05 0xf5a38cc71907a9 0xc2c367472b818a 0x9d403b82108d9f)) (q (w 0x81c121472d84e2 0x1cc607f80fa8e5f 0xe9a399c023014d 0x6241384735801e) (w 0xde424147378412 0x1cee19a82b08e73 0x17a39ec20904e5 0x161c23f405f807e))) (q (q (w 0xc441a3458788fa 0x1d061c586188e7f 0xac2183c3070e31 0x6b40c947198612) (w 0xc1e15783068e87 0x6616980190149 0xe8c1d08015057d 0x1d061c98740802b)) (q (w 0xeb23a2c4ff0929 0xaa428b47478762 0x75c0ed84a68a2f 0x1d2e1bb83aa8e93) (w 0xf023a6c3090c25 0x9da157c2ab055e 0x7ac23a474f841a 0x1d4e16f84268ea3)))) (q (q (q (w 0x11223aac2cd0695 0x524371475782f2 0x1cae1bc872a8eb3 0x10ce0a482cd0865) (w 0xeb23adc38b06fd 0x1e4366475d8592 0x10bc177862a8ebf 0xcde19b82b08ec3)) (q (w 0xe823b1c3610745 0x12cc139476586c2 0xbbc0b3843c8ecf 0x1dae05783cc8ed3) (w 0x1072315c41b0c55 0x1db60c681c9028e 0x16da3b7c3110ea9 0xb2c1d6477181f6))) (q (q (w 0x8840ae812a8ee7 0x9dc0e581c70d1e 0xd44311477584ea 0x1de606980fc8eef) (w 0x68c19483890439 0x38607180e102aa 0x38e07f810b0ee1 0x1a8416583d30695)) (q (w 0xeb41c5848c8347 0x129210ec6a10596 0x128a194c0b1016a 0xa8a1c4c0b3016e) (w 0x9da126c27b049a 0x9d2110c2750442 0xe2c23e47718196 0x53a3bdc41b072a))))) (q (q (q (q (w 0xbc181477d831e 0x1b0623786c08607 0x12760e4849d0395 0x1dfe1ec807907a9) (w 0xc723c0c13b0861 0xcc418c4783865a 0x9ca3c2c45508a2 0xa5c3244787841a)) (q (w 0x71609d81c48f13 0x1e2e13a807704e1 0x2a3c6c12d0395 0x10042e3478f8d42) (w 0x43608685a68f23 0xf5a1a2c2cb0689 0xea424647938ac6 0x147e265851e8753))) (q (q (w 0x5bc13f86050c99 0x125c0e481cb039a 0x734339460581fe 0x1e4a339c0ff092e) (w 0x1d6c1d6436b86d6 0xf641c6873a8f2b 0xd2c1a382e307b6 0xd2c3c183488e77)) (q (w 0x18c631883ac8f07 0xb423cbc0fb0f21 0x1e661d783ab05ca 0x120a3cdc3730905) (w 0x8961b9847d044a 0x120a3cec19d0ced 0x8961b98225041e 0x71a38ac18b0e29)))) (q (q (q (w 0x1e86153879f839a 0x9023d1c1430939 0xc4c39d47a5828a 0x1ea607e87908f4f) (w 0x83c24185650be1 0x17440b781970252 0x120c2f8420f8bde 0x71c33981eb03e6)) (q (w 0xc441e9841d041e 0x17441a585ed05e6 0x18140a1801b028e 0x2a41fe85db0b5a) (w 0x33c00580fb0182 0x1a043d480d501a6 0x33c00581a30f22 0x1e4434087a901a6))) (q (q (w 0x52a0d1c3fb0bea 0x52e217843502c2 0xb2c350838b0759 0x11543a1844e841f) (w 0x15961af8474885f 0x49c0af8213047d 0x7022f6c723029a 0xfec2fa45f183aa)) (q (w 0x19da302c7910cba 0x1812097c133025e 0x136424f4133843a 0x145e28b82bc89b3) (w 0x1ea2302c4e50381 0x18c436641338266 0x18c616485730692 0x1a021d4c38b0751)))))))) (q (q (q (q (q (q (q (w 0x68c2e441338266 0xfcc1ec41a38266 0xd3423545c98182 0xe341ec467388ae) (w 0x1e4233bc6e706fa 0x1a06099847709ea 0x1a242298673068d 0x9940b781750bde)) (q (w 0x140428184f70cce 0x3042d6827f0c9a 0x1a1c07f84970152 0x75434085db08ee) (w 0x1e443cb81a307fa 0x3063c880fd0266 0x1e4a099c38d06f9 0x1a8a0d1c2b106de))) (q (q (w 0x9bc121436f825a 0x11521c6c1cb06fb 0xe8a1fec4510662 0x128c26e44778136) (w 0x6a40cb449782f6 0x140e0a18242832f 0xf6a2edc0cd01f9 0xb3400e464d80f6)) (q (w 0x1a0620d84348ce7 0x1cb2343c22704e1 0x61424e46898512 0x118422846a38396) (w 0x1a1e10f86868dcf 0x178a396c2930bb1 0xa542e547438522 0x1e5e0a181c88f23)))) (q (q (q (w 0x1e623d4c2f9067d 0x6c3ca47ab86ee 0x50c1c647958d2e 0x3f4068872d0016) (w 0x1aec18d472d8e86 0x176c396431b87b6 0x2fc07e45db8e86 0x176e2ed87908e5b)) (q (w 0x2822eac4150ba9 0x722043c0a7010e 0x51c0e540a78272 0x1e160c687848e87) (w 0x7223c8c18d08a9 0x1a0c13847ad828e 0x1ec61a8840e8f5f 0x7da3b8c28b0ee1))) (q (q (w 0xf3a0fbc21700d6 0x32c1eb47b385f2 0x1ede0ba84448f6b 0xbbe17782e50c2d) (w 0x4940c2843d0e41 0x10542a78582830b 0xbb6176843c8a9f 0x17cc30bc3b70b49)) (q (w 0x59c0b081c88e43 0x1ee631380fc82c3 0x1eee155831d0c0d 0x162a15ac2b50a39) (w 0x10228ec10b0226 0x6cc28a40338066 0x11de20484768a2b 0x1b223b1c4030ec5))))) (q (q (q (q (w 0xef41cd46c9880a 0x102620487288737 0x1e22126c2910499 0x1c39247298802) (w 0xad615b82b48e4b 0x1d921cdc3f50735 0xffc3d843f58806 0x100e004871487ff)) (q (w 0x118a38ac27f0af5 0x12dc02a41ad835a 0x50c39147658006 0x1ec61ee83d68f13) (w 0x18a23dec4150851 0x4b40e447bf88b2 0x1e0c3dd82d28f83 0x10c4173843c8f87))) (q (q (w 0x113c01c81928f8b 0x154c21d419388a2 0x9040a1800a8aa7 0x1f2618886068f8f) (w 0x1f2e00283150c7d 0x2923e6c2f90891 0x206040807d0716 0x4aa3e7c38f0755)) (q (w 0xdc06d47d183fa 0x9ca3e9c78b04ea 0x11f2326c0d70c9a 0x22c25247d586e6) (w 0x32c1ec408b8a26 0x4f43e8823e8faf 0x1f6e3a485128fb3 0xeac1d782e50d31)))) (q (q (q (w 0x1c76143871c8d33 0x7223eec1670f89 0xbcc1ed47df826e 0x1ec61af87b08fc3) (w 0x1f423f1c039068d 0x4fe11f8241027e 0xac23f2c28704e5 0x6043c546618cc2)) (q (w 0x26c04685a28fcf 0x17340ba85d68b47 0x167c04785d08fd3 0x1142e1459f8b46) (w 0x181424c45958b2a 0x176409885f68b47 0x165c02285c48ba3 0x1aec34c83d68b2f))) (q (q (w 0x26c11b460586e6 0x704016879c8d33 0x13e614884f88d77 0x1a423cec45d08d1) (w 0x62437347eb831a 0x1fb60ea82a48dcf 0x171a3ecc7d90481 0x5940f147ef852e)) (q (w 0x12020b2c06500c2 0x1ec1d544818412 0x1a9609486a48fe3 0x163e2c780450b79) (w 0x14043f9c0c10c3d 0x704016817e8feb 0x1fde18b845482ff 0x1f72371c1470dc5)))))) (q (q (q (q (q (w 0x187632f861d028a 0x1f760e080110269 0x1f123fac7f5054d 0x1eba0b0c43102c2) (w 0x13543ee44318316 0xc4c30344d5893e 0x1f161f186208f5f 0x1dfa3eec5570889)) (q (w 0x73434547f98622 0x1ff605a849a8ff7 0x15c6200810b0ae1 0x1e0a184c30908a5) (w 0x53c00287ff8036 0x15dc1bd48018396 0x25c24d437b8906 0x1dae1f1876a9007))) (q (q (w 0x1f12242c3850909 0x2c43fe47c58522 0x200e04988028ffb 0x11d2150c5010541) (w 0x105c242c473090a 0x127c25384cf0ade 0x13c02584a2882f 0x11a416f843a899f)) (q (w 0x15be0d081a508d6 0x1cea2dec59f0b79 0xeea402c455006a 0x114a154c2a90a62) (w 0x11221ddc1a70366 0x14c620a857f0aaa 0x7ea39cc20b0e71 0x62c38b41fb8aea)))) (q (q (q (w 0x19c60ef86708aeb 0x6f438bc1c90b95 0x7ea0dec1cd025a 0x764153406f80de) (w 0x91c24f41d98492 0xd5c1a8858c83f7 0x201e02985e88b1b 0x1672404c67d0bb1)) (q (w 0x2461ce859f0122 0x15ea3efc1e10fbd 0x117c184480b83aa 0x14dc1cf83cc8613) (w 0x1c6638c844e873f 0x1b0c324839f0de1 0x14bc1e483a2873f 0x203632486c30de2))) (q (q (w 0x171a407c3530a15 0x112c384481180a6 0xf9428940398072 0x2e41cf444b87ce) (w 0x204e12282408e13 0x20562f5809b0ba5 0x203a2bec57d0d31 0xed41cf86210166)) (q (w 0xb6415f480f8766 0xa5c2be82a6902f 0xc7c1e7457d8216 0xf842bf86210a6a) (w 0x7c0a486728a6b 0x3a601f80e88ce7 0x36e002800701b5 0x206609587d10fc9))))) (q (q (q (q (w 0x36440dc0d70015 0x207e05c85cc903b 0x392074c28f01d1 0x20c05040e5810a) (w 0x20861f086288107 0x1cda411c67f0bf1 0x95439948258512 0x94c0ff823e84ab)) (q (w 0x209e10b82508e67 0x1622414c1f309f1 0x2a415c10f0226 0x129a416c41d0292) (w 0xd3c311482f848e 0x43c38a4831876a 0xac422f87189067 0x203e40786c28e33))) (q (q (w 0x1b22133c17504cd 0xbfc1e846c987c6 0x69c09540b7816e 0x20d609887bc85ff) (w 0x20de2f181750bf1 0x20e608181090b11 0x43641c810d0b15 0x1672081c1030531)) (q (w 0x203214cc10b0222 0xd222c5c3b7011e 0x1d841d6480d85da 0x64422a47618592) (w 0x1a343e7848a9073 0x1a36062800a8917 0x10ba0a6c01b0299 0x11c2cc47cf8622)))) (q (q (q (w 0x1b1c00540478bd2 0x20ee01b863e8d8f 0x1262cc80490bd1 0x98a048c22b0121) (w 0xa4413242638522 0x97e148825e84cb 0x1ea2130c29104c1 0xfec3b547a9880a)) (q (w 0x40e200810287f7 0x161205bc407016d 0xa4c0ec4401822e 0x101e14886d683b3) (w 0x15e2090c1210add 0xa4438a456f8522 0x11f620d847c8af3 0x182a2c2c29d0d31))) (q (q (w 0xa7411a460b852a 0x101620287b2846b 0x15c2133c29104cd 0x1e543dc4571852e) (w 0xf8c2c4469981aa 0x4b411d45898b22 0x11602285c08b23 0x2a32cc1370cb1)) (q (w 0x146c15e46d7840e 0x10e421b8628857b 0x1c5605582628c53 0x17a43b5c0530b95) (w 0x1ece40385c68f2b 0x4d237dc3b10df5 0x132427384d70002 0x4d61f185f48003))))))) (q (q (q (q (q (q (w 0xacc23a836f0855 0xdbe1d583ad06be 0x1aba023c0470b8d 0x60409541098212) (w 0x82435486748993 0x90c03d872289af 0x9d4144881889cf 0x1aa40c388188d53)) (q (w 0xb0432782b0830f 0x1ee636b82728d53 0x204e09688130c15 0x59401283f701d1) (w 0x394158416580c2 0x5941ad835907ee 0xa3409540e5807a 0x941fb80e901ce))) (q (q (w 0x1aaa012c07f0046 0x46c07240e980ee 0x15425a84e881cb 0x63c3fb416586aa) (w 0x6341038276851b 0x43c08585a6840f 0x12d608585ba86b3 0x17022d3c3f307ad)) (q (w 0x4442cd47f78216 0x30c0054819821e 0x1c7a41fc359107b 0x1054222848508b6) (w 0x5bc0c885fb0bf2 0x9d410d81eb0412 0x159c13c860b04e6 0x15fc40585010aaa)))) (q (q (q (w 0x61c0a882950c3e 0x1ee20a8c5cb0bee 0xa540a8880b04f2 0x10dc41041518b96) (w 0x11b431083870872 0x158429f83570d5e 0x4bc35d471f8c3e 0x3942d28089049e)) (q (w 0x1844029804f0bd2 0x172c0ea82950b8e 0x178c13d827d0052 0x17d438f85990dea) (w 0x12642728649095e 0x16cc405827b04fa 0x182c0ea85e31066 0x172c14a861f0a02))) (q (q (w 0x112421285a281cb 0x17a42fc88230bfe 0xf641798313062e 0x15542d980e507e6) (w 0x19242bf88330a4e 0x178c2e581d5052a 0x1e72072c1510bee 0x48c0e084390cfe)) (q (w 0x12c267812f0aba 0x1bd42e380b90a6a 0x1584034871f0b32 0x9f424c84e50c3e) (w 0x20cc2d9880b04f6 0x172c0ea82950bc6 0x17e44118530862f 0x17cc37485e90622))))) (q (q (q (q (w 0x1cac17983750bf6 0x17d41f9877f07ae 0x20cc29385b3062e 0x172c0ea82950c92) (w 0x544072800b0bc6 0x1a440c340e58bee 0x171a0a8c0e50316 0x18320c3c29701fa)) (q (w 0x1ee413c82a3048a 0x61c005861f0a02 0x85c3ed415182a2 0x14d427c83550702) (w 0x1f141fd82a30d86 0x9fc1f18833015e 0x192429b861f0a02 0x10e412840af8522))) (q (q (w 0x1abc236809f030f 0xc5e2b0853f06ae 0xc179806d07a1 0x15401e84b70076) (w 0x101c0b783170b32 0x2e4007823f03d6 0xcec07e85c70c22 0xa407281b90456)) (q (w 0x16cc3248537095e 0x9ec13e85f5015e 0x140415382450af6 0x178c14885f70c3e) (w 0xf7c314400382a2 0xd441ff846d07c2 0x9f413d80030bd2 0x187c2b0853f0af6)))) (q (q (q (w 0x5442f182910bee 0x85409540038bea 0x71c25b81830996 0x6e419d80550fbe) (w 0x1ba201dc5990052 0x192429388310dee 0x187c29f83ff07be 0x156c174806280ab)) (q (w 0x1542f983ad05a2 0xec2f487770762 0xf42e38611001e 0x75c0ed85990802) (w 0x16cc00181cd03ba 0x12bc07285f5015e 0x5442f182910c92 0xee3d380038bee))) (q (q (w 0x1ba419f870d0be5 0xf741a883d905e6 0xadc383853880ab 0xe1c32485271062) (w 0x1ddc30f853f07fe 0x10dc29c41838522 0x856235846d0656 0x1ddc1ff83b100a9)) (q (w 0x149c001803b0bd2 0x17dc30f86490a7e 0xe0a885e30522 0x18a201dc35702c9) (w 0xa94236827d04f6 0x1504283866700ab 0x59614884110a8e 0x130c333829100a9)))))) (q (q (q (q (q (w 0x1f6a02ac4bd0a02 0xb42126c3b9049a 0x46c1d6806505c6 0x166401e824d0b4a) (w 0x140402a81cd03ba 0x17a41a885f7097a 0xfcc2d9403d8762 0x93610585fa80ab)) (q (w 0xf441af836100fa 0x169403f863f05e6 0x3f42e3858b0172 0x14dc2f980030016) (w 0x2bc2d982910c92 0x1f60a885e30bea 0xecc1e3873505e9 0x20c415b86e907fe))) (q (q (w 0x17d403e85e90eee 0x17cc001800b00d2 0x14bc293861f0a7e 0x5442f182910c92) (w 0x1ce42fd407d8bee 0xacc096854f05c7 0xd2420e85f9093a 0x17dc310834d0e7e)) (q (w 0xe82174c5e30522 0x102c1a482b30dda 0x1d2218bc3dd069a 0x112c2b884f9042e) (w 0xa4413f88330156 0x39c1888196867f 0x166408d863f038e 0x85403f81cd03ba)))) (q (q (q (w 0xecc1da833f0b66 0xf7418b86230e42 0x39407e85c705d2 0x15842f980030016) (w 0xa44324852f0c3e 0xf142fb81510bc6 0x1a7c2e3407f80fa 0x20c40c183ff067e)) (q (w 0x1f41e2807f0bd2 0x17dc2f9861f0a7e 0x2c0a885e30522 0x1bec1e6407d8006) (w 0x1fe32485370d86 0x11c42538439084d 0x101c1b3827d04f6 0xb429483d10ade))) (q (q (w 0x144c2748517005e 0x192429b83550076 0xee14885810a9a 0xdbc1e884150605) (w 0x1d2c1d585fb06be 0xf7c01d86230762 0x159c2a6800f00fe 0x160430785350a6e)) (q (w 0x1a414886490afe 0x1e4a01dc0b9073a 0x17d41ba83af0582 0xcec07e85c70076) (w 0x14417a41838372 0xb442e383f905aa 0x17d41d680fd0566 0xffc1ba83b1070e))))) (q (q (q (q (w 0x60c2f487990eee 0x187c324853f0a4e 0xc005806900fa 0x3940a885e30522) (w 0x26440740038bee 0xf8c03f85f30de2 0x171c2d985f5052e 0x2a406880c701b2)) (q (w 0x188a03ec0030052 0x142a072c355076a 0x1c2404c809507be 0x16cc05e85c70c22) (w 0x2a42fa80af0a6a 0x39432484af0052 0x209a0a8c5e30522 0x13e42b881d703b6))) (q (q (w 0x16cc35e827f1066 0x54406980c90b8e 0x2a42f98649095e 0x1fa0a8c5e30522) (w 0x5442f182910152 0x17d4115800300fa 0x188c16b85168307 0x4b41d8842b0eee)) (q (w 0x17e420a872306de 0x15fc2b385fb073a 0x183c00785810a9a 0x107c22a85e30522) (w 0xd401b80090bee 0xf7c115807d02a2 0x16cc05e85c707c2 0xc2fa818307c6)))) (q (q (q (w 0x140440981c0832f 0x99c27d84f709c2 0x75414886ab03d6 0x171c2f185cb1046) (w 0x17e41f185b3017a 0xc03e85f50306 0x27421b82a8842b 0x180412286a5095a)) (q (w 0xa3c24a81650762 0x4ac0e68515069a 0xd434881c703ce 0xa3e1ce85e30522) (w 0xacc1e885230f51 0xec41d583ad06be 0xbe41a885e302ca 0xf430d42d18bea))) (q (q (w 0x171c2f182910c22 0xb4201ec5e906a2 0x85414785e90f3e 0x17dc20e85f90e0a) (w 0x1f40a880350152 0xf841ef83dd0456 0x65c00183e30b66 0x18b210ac5f50306)) (q (w 0xd34158816506da 0x114c0f3860708be 0xa3e2f18035006e 0xb462e381d5100e) (w 0x5941dc80890115 0xf439983510b4a 0x4dc147812b0bd2 0x71c0e581cd0776))))))))) (q (q (q (q (q (q (q (q (w 0x65c10a82d10b96 0xf842d980bd0b8e 0x17d40c183df07c6 0xdc01480a90bee) (w 0x1f40a885e3006a 0x13e201ec22b0006 0x9fc2e385710dd6 0x324044c5e30b66)) (q (w 0x2a403e803d01a6 0xe7c2f9403d8006 0xa5c1f1807f00fb 0x35c2e385b30bea) (w 0x2c05480cd0186 0x7e203fc003007a 0x101c1b0808b84f6 0xbc01683d10ade))) (q (q (w 0x144428984eb094a 0x184403e809907be 0x14dc2d980bb0b8e 0x2bc29a80e5095e) (w 0x1a405485f30c92 0x1a62fa85e30522 0x16cc13f83e30a09 0xa4438d80bb048a)) (q (w 0xf4074800a80fb 0x6e401d40af8006 0xcec03e85c7015e 0x1a41d587990762) (w 0x1e42fb822b0bea 0x178c001803d0016 0x314044403b80fe 0x2c03f803b019e)))) (q (q (q (w 0xe00180a9007a 0x171c07b84010015 0x44c08585b30b32 0xe00180ff021e) (w 0x99201dc2070015 0x1e4241403d84fe 0x31c41f406980ee 0x10543e6407d86b2)) (q (w 0x226122859080ff 0x1a1421782cd083d 0x1322057c0050622 0x33e0e481cb02c6) (w 0x1c107837f0d41 0x82c1bb848281cb 0x2406c867681d3 0xbec18683d481ef))) (q (q (w 0x3de18980f68227 0x53a048c0910b79 0x42c2df41518316 0x60e08a80fa82cb) (w 0x3d20cbc3510bcd 0x171a0fcc0c109e2 0x202415342078216 0x85614a87ec8417)) (q (w 0x1d9a147c2030991 0xa3c13942978aea 0x12cc2a4428f84ea 0xb5616784a885a3) (w 0xba616781470869 0xa5e2ba883d052d 0x2a17ac0c71079 0x30436242fb8316))))) (q (q (q (q (w 0x3d606080f4861b 0x104218bc0c10741 0x304206433f8182 0xd9e06083ce86ab) (w 0xe921b7c0c1081d 0x3041d343758182 0xe7e06083a286ff 0x1b0a1d0c0c107a1)) (q (w 0x30435743a38182 0xe9e0608508874b 0x16021dcc0c10931 0x3042bf43c78182) (w 0xf3e0608648879b 0x101a1e8c0c10b05 0x30437843f98182 0xc16060830487f7))) (q (q (w 0x188a00ac0c10029 0x3042a744018182 0x10360608578880f 0x13e2207c0c10c41) (w 0x3042bd44118182 0x109e0608530884b 0x1c22217c0c10b45 0x30429a44358182)) (q (w 0x11c6060856e8897 0x162a24cc0c11065 0x304405449d8182 0x12b60608828894f) (w 0x1dda001c0c10005 0x30432944b78182 0x1326060860e8987 0x172a060c0c10211)))) (q (q (q (w 0x14bc1ba4109838e 0x167c04885b68997 0x13c6328837e8123 0x13e60c687d308a9) (w 0x8540e6865f0b95 0xcac23544fb854a 0xd4c29f856106de 0xe0c038850a86a7)) (q (w 0x14160a981c08707 0x154a22ec17508b9 0x141426a450982b6 0x16602c80ec89ab) (w 0x1252076c7f30541 0xa5425342a18e22 0x14160ba83f8894f 0xb9617582e50d6d))) (q (q (w 0x53a175c4ef06cd 0x1a641204367831a 0xc32277c0cd0c4a 0xd841d0430d86c2) (w 0x145620a85f88a17 0x1e8218cc32f0631 0x199c1e8432f831a 0x148e0ee846a8a2f)) (q (w 0xee2298c09b07f5 0x8432345358de6 0x15062ab83d08043 0xcfa2a7c35706dd) (w 0xacc203433f86a2 0x157629383ce8aa7 0x15be1b082f90741 0x15e62e985cf0bae)))))) (q (q (q (q (q (w 0x16fc2e1856f0b89 0xc7c180456f8b76 0xecc1da8512863f 0x132e26583ce8a27) (w 0xa44200457b856e 0x1fbc08085448aff 0x50c001458181de 0x162e3d282410b07)) (q (w 0xf322c1c1450b05 0x14bc1e745918fde 0x11262a084488b47 0xfd41ba88150b7d) (w 0x16f608085b28a83 0xfe22dfc6db0771 0xe041b445c583e6 0x127a1bac37506fe))) (q (q (w 0x3cc401826304f6 0xe9c3fe81fa8c03 0x12c40f6860107f6 0x13402881fb8772) (w 0xa94153827d0492 0x20121d3c7f30a02 0xcb438546018622 0xa4404684c8865b)) (q (w 0x186e1f987d68c1f 0x1ed4150838f0929 0x1621c7c28b07e6 0x7f411f405980ba) (w 0x75438b461f84a6 0x1ec41cf4621839a 0x188e1e3852d0746 0xf3a019c3330065)))) (q (q (q (w 0x6342284629852a 0xb7e16f850888a3 0x18b60af866f0255 0x171a323c0051075) (w 0x199441d45db8bb6 0x1740f34649806a 0x3bc3f7405d8d36 0x18d41a541e78bb6)) (q (w 0x18d60a683488bb7 0x82431d862d0485 0x1e439e86ad0352 0x6c33a463b8902) (w 0xf4c248873c8ca3 0xc7420e86bf08fe 0x4aa1e9c0050412 0x18942268687104a))) (q (q (w 0x11361048243027a 0x10fc226823108fd 0x5242ed834b07a6 0x17a432882090486) (w 0x3b21e9c0030293 0x157c00584d304f2 0x91436984810836 0x82432a85cb03aa)) (q (w 0x124426940ed83ce 0x16ec08087f4889b 0xb4417a80cd0b56 0x82432a85cb03aa) (w 0x4060a4800b03ce 0x62439b81b70cb5 0x8a4095844d0202 0x9140af83d301da))))) (q (q (q (q (w 0x19d4104823f0292 0x1ab40d4862c81db 0x824248847e8203 0x4ac21886a68313) (w 0xdc1a58189085a 0x8fc0af82270202 0x40610484d30486 0x40400584910c75)) (q (w 0x135c21687828353 0x1cf43f3873701ae 0x18ec114812b0352 0x8fc0af81010016) (w 0x2a0afc2090486 0x57c0c4873d00d2 0x3b60a480ed0202 0x1a22080c3ef060d))) (q (q (w 0x6b423181298252 0x57e156836a8293 0x194031801f0239 0x47630585ca80cb) (w 0x1c4a0c4c13d0c69 0xa6c32241a98516 0x44e3318112836f 0x17c2104c2910a89)) (q (w 0xa4424c4227852a 0xa5614884c88453 0x10d20fcc29d03f1 0x41424e42918522) (w 0xa761ce8540820b 0x1922156c19f08b9 0xb1415842d1800a 0x1eb40b3880c860f)))) (q (q (q (w 0x1ba1b5c2cd0952 0x8d4140802b0022 0x13cc15185190b0a 0xd1a11ac507098e) (w 0xa5a140c607066e 0x59c0e243378516 0x83424141678f02 0x57437041c586ee)) (q (w 0xbae175836e87a7 0x4dc32c81630479 0x21e08f8086826f 0x47e1ec813307b5) (w 0x4ce2fe83210609 0x984018819b07e1 0xb74070403184c6 0x10dc3df85f881c3))) (q (q (w 0x8f6236846b0872 0x174a130c17508e1 0x26c2ec42dd903e 0xc860ea846a860b) (w 0x6c60d8806103c9 0x1eaa0f2c4b70bd1 0x45c2cc436f800e 0x54c21441178b66)) (q (w 0x106c03443db82b6 0xdb41de83aa87df 0xb1c17783ac877b 0x43e087859a858f) (w 0xac21f8c5d50bad 0xac2172c74105ca 0xa62177c77b05de 0x622214c0ff01f6))))))) (q (q (q (q (q (q (w 0x145c23641898286 0x32c08687f48863 0x73412280cf0cde 0x13d40f387d90392) (w 0x10d60a181cb0302 0xc8c0d2851f0601 0x135414185ae8647 0x54c1918445082a)) (q (w 0xee4272842f005e 0x86c0f383d10aae 0x164c19280568873 0xf6c0ac831f0602) (w 0xd8c25286790a42 0x5dc13881eb08ea 0xf0c21c816f0882 0x86c1e6856707a2))) (q (q (w 0x79c21282790fea 0x1d4202bc10d0b2e 0x5bc33c827106c6 0xf0c20a842707b6) (w 0x5661e6856707a2 0x9e43fa821b008a 0x5642c94045884a 0x86c2c78597008a)) (q (w 0x15c21282790fea 0x32c06a858f021a 0x165a022c1e7078a 0x6642c784d502b2) (w 0x9e413a816f032a 0x8ac3fa84250436 0x14741dc84e50b96 0x11408f80fd05e6)))) (q (q (q (w 0x18a425c800d0456 0x10d42e584210eb2 0x75419d80ed03ce 0x13d42ca84350b96) (w 0xd72022c4350b96 0x1dbc20f86cf0f92 0x3b40228311068e 0xdf422a40458676)) (q (w 0x1a1408f841f0036 0xcec07683110ede 0x914067811c80af 0xd64121824103fa) (w 0x13d41a587d70036 0x158c0f383b90a0e 0x5a40fe825882b3 0x741218241003e))) (q (q (w 0x10a430b840082d3 0x115c190417783ce 0x50c14485cb092a 0x192c30f81690256) (w 0x15841a685f302ee 0x4720b4c1e70fe6 0x29400e82450286 0xd642008721003e)) (q (w 0x1a4c1ca83990f6a 0x141c1a684f502d2 0xcec0f380ed0772 0x2961ad85630c72) (w 0xd6c052834102b1 0x5661c580a2814b 0x2941a482450db9 0x5a60028007008a))))) (q (q (q (q (w 0x1040d581cb0239 0xd643fa81cd00ca 0x14052816909ea 0x79c1dc85070202) (w 0x19619d80ed000e 0x6a43b881ad071d 0x404003805700ca 0x2940c4833b01da)) (q (w 0x1c02b84210eb2 0x14022833b01da 0x5ac09f4045800e 0x10cc33582ed024a) (w 0x8fc37387d080af 0xcec0768057083e 0xd2c02285db063a 0x1f6202bc0050dba))) (q (q (w 0x90a02bc057024a 0x1960a180cf03fa 0x29607f80fb0a39 0x172c0f381d50fea) (w 0x15e02b824500ca 0xf8c2e386cb0b65 0x15c2f985f5020a 0x16940f380450746)) (q (w 0xc1a032c7210852 0x95400e82af072e 0x6c40f1815d0042 0x1f62033c01f00ce) (w 0x141c0e682a7048a 0x19c07f81e70772 0x1f4a067c06500ae 0x9e41a380cf034e)))) (q (q (q (w 0x79c02281cd084a 0x19c08d80ff0232 0xd1a067c06500ae 0x6ac13a40338066) (w 0x33c0318033036a 0x114033811b01b6 0x19402b801f0232 0x10c410d81868067)) (q (w 0x17dc0ea84a70c16 0x1161dc85070456 0x129c033c1a50641 0xcc1a68207008a) (w 0x2743f985610232 0x79c2e5805700ca 0x10a439084008067 0xcc33981e7069a))) (q (q (w 0xce019866b00ae 0xbfc3e882530475 0x1f7c0e4867100ca 0x15c01981430396) (w 0x11600387888067 0x1ad431c832d0689 0x83c07f801f0596 0x196129808280af)) (q (w 0x214051839300b1 0xfc0d780610c72 0xb141e0403f80be 0x8412a801d010a) (w 0x19401f812b027a 0x7c02b80fb06b2 0x56200fc0ff014a 0x143d140218722)))))) (q (q (q (q (q (w 0x7e00f8428807f 0x1fd202bc00502a1 0x464087405f83aa 0x168c1bf40618222) (w 0x7340ea810880cb 0x21609381e88107 0x582051c3590fe9 0x5b421e40a5828e)) (q (w 0xe3407e40cf85e2 0x2ec00540db8286 0x87c17f40bb817a 0x70c3e3824307a6) (w 0x9e43fd8424817b 0x41630087ce8203 0x43e0e8824f0fe9 0x2cc1fd806d0741))) (q (q (w 0x1952088c3cf0a6e 0x1194217411d843e 0x4961e883c30f7a 0x17ea09ec55d0f51) (w 0xf84274413f8d02 0x18e4330415187be 0x5763cd85fa82b3 0x5a61d2858906a9)) (q (w 0x2a0b5c4830bf5 0x5b63af82c90d62 0x5de39782fb0395 0x2c20380790db1) (w 0x61e0c6818b0bf2 0x183406182450145 0x154c2fc40a3839a 0x2c01b88390696)))) (q (q (q (w 0x4b40c381c70146 0x3b42fd841f02ee 0x17dc313833b03ce 0x4043c540a382da) (w 0x28c169410183ce 0x4040a787830f76 0x108c06b8009000e 0x30c06685c70b7a)) (q (w 0x40629885d88147 0x17dc3af86550be6 0x30c2e385bd0146 0x79c0548077019a) (w 0x1cc14184a08147 0xa94124824706c2 0x14b4280823906fe 0x7e426084bd0956))) (q (q (w 0x4b4159809b0a32 0x16cc0e5834b0bb2 0xb442f985bd0bea 0x171c06c80c7006e) (w 0x1d0c313800b02da 0x7340f3825b0152 0xcc0804073838e 0x2a41ce86470016)) (q (w 0x17e2080c07303ce 0x17ec20f84070f22 0xd2c076812d0566 0x79c01b80570396) (w 0x17ca0b6c5f70676 0x5b4005821d0202 0x1a3c095407380e6 0x884341812a8203))))) (q (q (q (q (w 0x28e34880a30f16 0x406110810104e9 0x4ac14285bd00e5 0x28c0e38691035e) (w 0x5de051807282db 0x2c00b80a10531 0x5dc07f85bd0aea 0x1a44095821f0446)) (q (w 0x5b413881cb01de 0x1ca00bc0a30eea 0x5c0ef8599020e 0x5e0518775038e) (w 0xd3407f83e305d5 0xd242fa80fb05e6 0x72c00d85b30696 0x171c31380bf01aa))) (q (q (w 0x5e3ba80a9002e 0xae428687530279 0x11240bd849709b6 0x1ce1e3854d05f2) (w 0x17ea050c74f0bf5 0x91c01840a386de 0x16fa018c15503e6 0xa6c2e281f3037e)) (q (w 0x5de1b985fa82db 0x17ea0bdc46f0425 0x80c2fd418783fe 0x65610285fa8313) (w 0x17ea0ccc41b0bf5 0x11bc21041a78966 0x6be23c85fa8357 0x17ea0d8c46f0421)))) (q (q (q (w 0xdb42fd41b58462 0x7461b885fa837f 0x17ea0f1c3790bf5 0x11ec2fd41e986ee) (w 0x7f610685fa83f3 0x17ea0ffc46f083d 0x121c2fd42038cea 0x8361cd85fa840b)) (q (w 0x17ea107c5770bf5 0x11bc39242118dfe 0x87e2c385fa8427 0x17ea118c62b0bf5) (w 0x8942fd423b8e56 0x93e23785ec844b 0x17ea129c46f0e45 0x11bc20141a38346))) (q (q (w 0x9663c385fa84ab 0x17ea142c6b30bf5 0x18942fd429b8faa 0xae632185fa855f) (w 0x17ea162c7030bf5 0x12242fd42d38c0a 0xbb61bd85fa85d7 0x17ea178c46f0915)) (q (w 0x3a42fd430788fa 0xc7623784e681d3 0x2ba072c46f01c9 0x11bc07b40af88de) (w 0x1a603485fa81ef 0x17ea14bc2970bf5 0xa3c2fd431f8c5e 0xa8623782a0851f)))))))) (q (q (q (q (q (q (q (w 0x522192c46f0add 0x3b42fd414988de 0xd06237875a81db 0x47a094c46f0251) (w 0xcdc2fd411f88de 0x7160e285fa866f 0x17ea09bc1370bf5 0xfbc2fd42c7858e)) (q (w 0xbbe17785fa868b 0x17ea022c46f0089 0x67c0db4349877a 0x14442a881230876) (w 0xc84236832b05c2 0xcae0ea866709c2 0x9f412f819b0549 0x924123822d093e))) (q (q (w 0x4aa0cdc4b10a0e 0x71c20e818105d6 0x1c7413841c78d16 0x3fc14983a284bf) (w 0x3ec1d880db0bb2 0x12521aac01b075a 0x62427f812b0366 0x71c0e1825f04d6)) (q (w 0x1a5c1a0835507ba 0x51c00d8139075a 0x6ce07e80d5000e 0x17a209ac1350b65) (w 0x17d410e85f9080a 0x4d405483cf0a6e 0x17640d986370526 0x36c07e80d50e5a)))) (q (q (q (w 0x96417d827481b7 0x34406d800a8367 0x5dc18d40db819a 0x36e06d80fc8387) (w 0x1fd20e3c0050ef9 0x10543ee42599012 0x101c2ef425f87a2 0xb7c234426b8bc2)) (q (w 0x20d42e6429388d6 0x121216fc5e10bbe 0x7cc28243558ad6 0xd762d1876286b7) (w 0x103a017c02f0a15 0x1a41694135826a 0xd8400a4225844a 0x6c200ac15109a2))) (q (q (w 0x9cc073822300ea 0xdb639387a481cf 0xa1b7c1d5036d 0xd5c2914045808a) (w 0xdce31885f286e3 0xe0403886df06d1 0x14415b857b00ca 0x1fd2038c3fb0056)) (q (w 0x1e342154369845e 0x4fe0a0813e86ef 0x12321bcc1990209 0x78c34a437b8596) (w 0x66430e41e3868a 0x6c1a083ac868b 0x9fc38a437d8d2e 0x1d7430185328703))))) (q (q (q (q (w 0xa3440d803a8717 0x41c3fa403b8286 0x18841b6410783ba 0x51419f85470a0e) (w 0x76067801c86db 0x33e0c687eb0201 0x18a080c383073d 0x14f42f943338666)) (q (w 0x1c02164c2b30592 0x8c2177c2b105de 0x4aa118c2cf058e 0xb1e0c281930276) (w 0xe8c20083e3032d 0x6161558184832f 0xb1c0c281610325 0x714074816b032a))) (q (q (w 0x844187800b03d2 0xbbc15583fd08be 0x3a61188199040a 0xd441ff83870655) (w 0x86c2ec824903ca 0xf3c2a183d100be 0x1be20b5c5e9094e 0xed401580b30026)) (q (w 0xd841ae83fb00ca 0x6160f3840080cb 0xd3c026880302a1 0x64e0f384010746) (w 0x102c0a882d90279 0x2a4067413d83ce 0xcd439f41958a32 0x28c20e82e50c32)))) (q (q (q (w 0x1e403b815d050a 0x40c25f83808147 0x7a60f383a28207 0xa9a0e0c1e70381) (w 0x79c152421183ce 0x3d60f380f48463 0xa8a11bc1e7046d 0x79c11942a383ce)) (q (w 0x8e60f382388467 0xee2152c1e70fe5 0x79c1e342a783ce 0xb1e0f383cc8557) (w 0xf42167c1e7079d 0x79c1fd42e583ce 0xc3e0f3840685df 0x5fa195c1e7081d))) (q (q (w 0x79c35d417f83ce 0xd3e0f38424866b 0x10ba1aec1e7084d 0x79c225438383ce) (w 0xe3e0f384b6871b 0x82a1c9c1e70985 0x79c3d0420b83ce 0xc360f3830c872b)) (q (w 0x13ea1cbc1e709a9 0x79c3fa439983ce 0x7ee0f381fa8737 0x11221cfc1e7074d) (w 0x79c19743a183ce 0xe8e0f38622865f 0x8d21d2c1e70995 0x79c0f2423583ce)))))) (q (q (q (q (q (w 0xe9e0f3853483cb 0x17a087c1e7021d 0x79c218405f83ce 0x4460f381108773) (w 0x66a092c1e70249 0x79c039419b83ce 0x4d60f3813480e7 0x97a12cc1e704b1)) (q (w 0x79c135425f83ce 0x1c60f3807084d7 0x41a1b4c1e706d1 0x79c1b6410783ce) (w 0x65e0f3819686db 0x1920b5c1e702d5 0x74219406583ce 0x694128401d859a))) (q (q (w 0x129c10d809f02b6 0xc5c1dc846b00be 0xacc1a681d506fe 0x8ac189834b068e) (w 0xa942b085f306be 0x3241ac82ab0a5a 0x5dc16885cb0ef2 0x3c04a84a4813f)) (q (w 0x27c3d7865683cf 0x11c204fc3130f4e 0x1431f42d18156 0x156c1a143bd8626) (w 0xf641c580028687 0xc4c00280f701b2 0x1aa41a140f7813e 0x47c1ec815f0ac6)))) (q (q (q (w 0xd0e04f83130012 0x93e0048005049d 0x41404188230705 0x172c18e812d085a) (w 0xf54127834b006a 0xd0c189809f01ee 0x93c3038562849f 0x10342d9424f8626)) (q (w 0x7fc096860104d6 0xd6433281cb039a 0xacc01a80c90d36 0x3dc127834b0e76) (w 0x27e189809f0ef2 0x15cc0028035029d 0x166207bc09f0626 0x1cea0a7c34f03ba))) (q (q (w 0xe4a07bc31301ee 0x171c043859f0c2e 0x434013808504ae 0xd1c15986070c72) (w 0x34c06480a90be6 0x1a6c348809f0012 0x1407b834b006a 0x185c1d240098626)) (q (w 0x17cc32b80210122 0x24334805d00b6 0x34c1a382b30c0e 0x3dc1a5869b013e) (w 0x13c428c40098626 0x2439d40218136 0xfac18f40098626 0x114c3e581ff0502))))) (q (q (q (q (w 0x1e9c01a83130c02 0x10741128646804f 0x27c3d380d9004e 0x148422c8300806b) (w 0x173425287b70742 0x2541f885d70fd2 0x16e16385550136 0x1fa42d4803d0b99)) (q (w 0xa9c25880c90152 0x9c04f87a701b2 0xc3a01ec0090b96 0x4c42528437057a) (w 0x1761ad85df05be 0x17842d8827f0959 0x16c01e809300ba 0xaac177854d001e))) (q (q (w 0xa41e2833b006a 0x242e580c90152 0x27c3d380d9004e 0xaec0078374807b) (w 0x17cc24f81ed0a52 0x7c40d0852f03a6 0xb3c1c182250432 0x4c41ad83f904c2)) (q (w 0x170c2e085b902ea 0x16e20e83c50b6e 0x4c402e81f50471 0x5b42ef85e1009e) (w 0xaac2a682a709e6 0xd41de839d01e2 0x9c02d803d01c6 0x172c04f80290676)))) (q (q (q (w 0x34c06c80a90012 0x3241ac40098f4e 0x171a013c7a701a6 0x176201ac7a701a6) (w 0x2a432b835f0042 0x9c1a582b30c0e 0x242b985f3006a 0x263d3809f0626)) (q (w 0x2a010c09b05dd 0xf5a013c0090ff2 0x67c24b403582ee 0xf617c87cd0886) (w 0x19ea02dc7970b95 0x1761518263048a 0xb8c12684130b69 0x63c2098376810f))) (q (q (w 0x21e043800b051a 0xbba048c2fd0ead 0x97a04fc411045a 0x149c37440c9824a) (w 0x1422069c2cf05f2 0x84419f821b05c2 0x366280853f0462 0x382071c11d0f49)) (q (w 0xcac2b8834f0976 0xda2070c72903d2 0x69406c40f1837a 0x54206cc46d08d6) (w 0x4c16c80f78936 0x13405983cb0bfa 0x4361b585ca8167 0x4761d68341075d))))))) (q (q (q (q (q (q (w 0x7240e5816305fd 0x58e3988206824b 0xac20b6c639068d 0xb04158418f8d72) (w 0xe0c015812e833f 0xeb41d483ae8343 0x6f605483a2834b 0xc3a0e4c0510651)) (q (w 0x8e20e9c0110026 0x54c0e041ed83e6 0x1fac2e5415382aa 0x6060c085ca82ab) (w 0x172a0e0c27d072d 0x6542e540a5814a 0x7c61ca85ca832b 0x402067c0cf0b95))) (q (q (w 0xb5c009802b064e 0xe9417781e90a5e 0x172a009c185059e 0xb5c00a4101865e) (w 0x7a40c2852f07ea 0x2dc24d4015859e 0x1e940718124816f 0xc0c28540e3828a)) (q (w 0x8661678537071a 0x7b2018c29f0061 0x79c28941ed8136 0x5600a8065071a) (w 0x54404a8099016d 0x171c2fc83610522 0xed42f185f50c22 0xbc00a40998be6)))) (q (q (q (w 0xbe167853705ba 0x17cc017809b00c9 0x2de28c8578805f 0x17e20a8c1cd0461) (w 0x17a42fa85f701a6 0x17dc03885e881a7 0x4f6401813c80e3 0x1342ec85f90326)) (q (w 0x26c07485f28327 0x8c607185ca83cf 0x17a4126c0e30ed5 0x95e401849e849f) (w 0x9f413d802d03b6 0x10441fc839f052a 0x17a405c85d903e6 0x17d412785e304bf))) (q (q (w 0x108c032837284c7 0x17ca032c0f30676 0x172c0258631002a 0x108c03280f381c6) (w 0x19613185dd0676 0x2e419d842301e5 0x1962fa806504c6 0xcec2118631005d)) (q (w 0x42c2fa806504c6 0x14c1a285ca805f 0x17640f3819280cb 0xa9429f829507fe) (w 0x17a4017824f0bc6 0x38c41140f38bea 0x1564156419384ca 0xa4c1cb849b071a))))) (q (q (q (q (w 0x9f402f821b03aa 0x158415384e5094e 0x3a42f98095054a 0x172c14a804f0096) (w 0x108c2f180b9068a 0x9ec00040e98456 0x7541c1815304fa 0x208c1cc860b04ce)) (q (w 0x141c27284b10b96 0x108c2fc82a701c6 0xbc07485e30456 0x26c1b940018bea) (w 0x407985d9052a 0x608585f50bc6 0xc420b827b074d 0x75c0ed84b10ace))) (q (q (w 0xe7c153859103aa 0x93407785d903e6 0x17a42f1843f0846 0xc630e85ca805f) (w 0x7ea017c02f00c9 0x75c0ed804d00a2 0x1962ec8051873e 0xbe2f485e3005e)) (q (w 0xc7412980770d29 0x1a3203bc1450caa 0x8a42d9873b015e 0x2418885cb03aa) (w 0xbc00080770bc6 0x16cc3e483ec80ef 0xe2c2f9809b0206 0x17640f98755004e)))) (q (q (q (w 0xbc03b83110bc6 0x78c00540278002 0x9c0cc81050dc6 0x9e000802f0012) (w 0x9a017c2450735 0x1a341eb40278216 0x7cc1c040778dde 0x2be2f185d90b66)) (q (w 0xe6428084f70325 0x38e2f180ab04fe 0x9c0d5861d0f29 0x17a403285e281d3) (w 0x702074c10b01d2 0x86c2e585e31046 0x172c02f81d5094e 0x1394211822b0c3a))) (q (q (w 0x3ce01381ab054e 0xd7c1da82bf06fd 0xca42d383a30a36 0x7b428c80110152) (w 0x12bc2ec80af0136 0xaac25582cf0a5e 0x3cc2f182a70962 0x421187610be6)) (q (w 0x3a419d80270356 0x44c03b40118216 0x1c3c29c407782ee 0xecc2c8832b0aaa) (w 0x1dc2f9836d076a 0x16cc30e83f30826 0x17a43ca80e306a2 0x81c0088001078a)))))) (q (q (q (q (q (w 0x1de01385f901de 0x2a074c1770d99 0x3ce00482e30eb2 0x8ec005882d0039) (w 0x3cc07185b307e6 0x4400080770012 0x7601380ef040e 0x2ac13f809f0b01)) (q (w 0x17a2013c2a50a02 0x178c077820700a2 0x1762028c01d0bb2 0xafc1ba4077804e) (w 0xe8c28d852b076a 0x3405480b10652 0x17cc005809b0a32 0x3a4257852f0476))) (q (q (w 0x1dc2d982cf07e6 0x1764028833b0012 0x3bc10385e3003a 0x400883c50846) (w 0x461d882848003 0xbba00ec1bd05dd 0x24c25240518392 0x172a028c051012e)) (q (w 0xb5c07b407782c2 0xb3c29783f50096 0xb4204fc18503d2 0x1541ec40e384fe) (w 0xa02ac0a90156 0x1142e540f3843a 0x40e40385d901ef 0x97c2fa41138002)))) (q (q (q (w 0x44e089822b02a7 0x5f20b0c0950431 0x126c26e819b0c16 0x24c016827d0946) (w 0x3cc2ec85c5095a 0x2e400781610be6 0xa9c07785f50c22 0xb3c25782a50a02)) (q (w 0x10fc08980010676 0x11403240f38bc6 0x178c2f488070b96 0xe4402c8796808b) (w 0xa041f980030cae 0x176413c87c90e7e 0x171423885990b66 0x115c0b7837101c6))) (q (q (w 0xc44227845500aa 0xa942b08045020a 0x407981ff0bc6 0x41158102808b) (w 0x1640a985e280b3 0x25404f85f480cb 0x172c2f980990026 0xc006803f01ca)) (q (w 0x3bc1678537095e 0x4e0328001008a 0x5e43b281d903f5 0x24c1ad85c502e6) (w 0x18442ec80b9012e 0x140407785f50bf2 0x178c16784af054a 0x114032833b0026))))) (q (q (q (q (w 0xfa4028853a8027 0xe1c01380910e1e 0x7942ec841507fe 0x14fc2fb85f90bd2) (w 0x155402c85e3054a 0x402280ef0b22 0xc8a028c013078a 0x1114025827b07b6)) (q (w 0x1054253805f0742 0x15342fb85f91046 0xfc2f185cb0556 0x3bc2c885550006) (w 0x16619d83c50002 0x1464005821d0be5 0xd7c1eb80a9018a 0x10540f983f308ea))) (q (q (w 0x17dc2fc85d9015e 0xaac2b482cf095e 0x178c00482a70962 0x4022805100b2) (w 0x2cc1ff40138026 0x2e42fa404586a2 0x9f40d040518bc6 0x208c25381d504f6)) (q (w 0x7741a940598b96 0x176423b85130eca 0xca402c81b9007e 0xc44004800b001a) (w 0x2c405a86e90bd2 0x14bc29382a505e6 0x8ec1af85f3059e 0x16cc1f985a7006a)))) (q (q (q (w 0x2ac05485f700aa 0x400980510bc6 0x9040c3812480a3 0x172c02ac1430a06) (w 0x196001880700b3 0x1a843b981bf06f5 0x4aa048c0650006 0x140c32586a3030e)) (q (w 0xf6a04cc0050286 0x152c09783350832 0x12c267827b04fa 0x172c0ea84a700be) (w 0xaac2a6843f0132 0xfe204fc2a709ca 0xfc176867f03d6 0x1c04f841d0bf2))) (q (q (w 0x169404a800f0bee 0xc2f982ef011e 0x75c0fd40918122 0x2ae1cf804d03b6) (w 0x16641fc822d020d 0xac4184874d02de 0x66a057c1a50582 0xa9c08380431006)) (q (w 0x1a4012404385de 0x5b4014832d0016 0x6e410e876502b2 0x166408d85e9041a) (w 0x4b 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15503671327),(1,15436537990),(4,14698537099),(8,120410952581209),(9,102262299164703),(10,2332729671694228797330017707311114),(11,113812004266154),(12,569517707961641409315949715604),(14,8080070268882895757334),(15,113811735502881),(16,391843406298734618),(18,37555052032315128252193808316551528454),(19,265742616732360733),(23,12415533088),(24,127008761110574),(25,963884132261617799),(26,990912328974418034),(28,130305953980587),(29,71032730817071915745009831),(30,60149737269758787654810196241998233606),(31,1053944579668435079),(33,2176963516271499100177),(34,871610736320553820279902822427),(35,13825720464),(36,13825605679),(40,102256729120795),(42,100617059098738),(43,1035930730847658123),(44,100614374572078),(45,100617126207534),(46,792376532571739085830801850394),(47,3758481440),(48,87421644578849),(50,1035941176274731039),(51,1657368647431479341),(55,34456525915544701768908806),(56,569514681957248100459239170070),(57,1193230080741448620356065272052773300587347978),(59,127008760971310),(62,842260002139848737),(63,109412029908202684592807978),(64,64382089098023535004246152),(65,1392689),(66,12148154512),(67,7261684536121203060937853279985734),(68,100617259786279),(69,92487031332919954129707026),(72,4665494006918815257161753394667546),(76,6863013050369298194546),(79,2620590761317531343874841739200262456553390086),(80,842266599142613106),(81,8486488680432690946162),(82,127008760717358),(83,96768768680071),(85,2914851306262841516038),(87,4766898635155740920510289354637335),(91,470998320466051795553780915749505871372314),(93,87421711769734),(94,6752305564330484711562),(96,193519952322577),(100,4243233078741328805926),(103,129205166882862),(105,1053968771273310295),(108,1020173817310054014842692829216),(109,118210050777247),(112,3394471143134466383898),(114,981902930159394931),(115,544750443698991235197847158899),(116,1040451924875927666),(118,102816619053134),(120,30239187271703),(122,1288047087694594070),(123,1035930181158461486),(128,11806974655894640771104),(132,11812552750),(134,127007485648942),(135,25841274978329),(136,409868250168680467),(139,88521356574736),(140,10671562897),(142,981902929555505267),(143,8080637785666051260531),(144,1657522581810946093),(145,222104838832168),(146,101716906598566),(148,842273197487636595),(153,6774587279018832520536411041497158),(154,119857237065760),(155,8670811988390866919538),(158,2170448111944382088586030362058762),(159,8671010155020405497970),(164,8744810645413869043827),(165,8523413684433464967302),(166,1035937327380496551),(167,9664167968),(168,175933739204640),(170,129205167005742),(172,968390482010407057),(174,1017933926738837618),(175,120410953392282),(177,33),(178,119857371365409),(179,1040455770481967273),(180,12987489698381862469664),(181,113261911859232),(182,116562125734033),(187,120410953375858),(189,837768498751094899),(191,747805852612901954708832616486),(192,102815948431406),(193,10671595673),(194,5906235424),(195,100617462112370),(196,102816485367922),(199,118211728785612),(202,708172733762614003680923615263),(203,981897974370271261),(204,129208120270962),(207,968390482010407111),(209,986400482003206258),(210,14430101702),(211,842271545871089778),(212,120409074057373),(213,15705333875),(214,130307833036971),(215,134705409581170),(216,819754100241612915),(217,6936818041062712983666),(218,134704066871402),(219,11142297321521979711530),(224,50180425797706665224329715836525076522),(225,70730241089747271422132338),(226,1017931725836279922),(227,1058472368484507787),(232,117112149532786),(233,63229100089351),(242,13825146912),(244,6174736416),(248,1441245343005392928),(251,1378133375638200343),(252,134704335839346),(254,102816350888050),(255,15436898419),(257,102816619479154),(258,124259244089458),(259,1294369),(260,1441184320109936669),(261,1441251946517626912),(262,968391028410359922),(263,124259109585010),(264,175925618933792),(265,1040433780785995891),(266,175925887361056),(270,14430101639),(271,9003029041347177382002),(272,102816485294234),(274,8338914727845095194738),(275,166029410254886),(276,3959816221),(280,15503646766),(281,1396146674501828646),(282,8782565635006407011434389515264029),(283,1396146674501730326),(284,1396146124410372118),(286,911194594874894963669297659948),(296,2103172047373022330904),(298,6899902034917157068915),(299,16624648679265192862998538),(300,100065759068192),(304,481918149437284378),(322,120411020517490),(327,6936818041063652671602),(331,6936818041062914310258),(332,10604445729),(333,1099002568590942322),(334,846816880043695580120248672326),(336,8707854111269780349043),(337,175925887434784),(338,413),(339,432),(340,3283907800872843280408),(341,420),(343,102816686727282),(346,31737512876698645807292456),(348,846779546565165170),(354,124256962101362),(355,416),(356,8523328116583991533599),(359,428),(361,120410952908914),(362,1044962121572802695),(369,1017933924591100018),(370,424),(371,127008761258150),(372,1040455773166362759),(373,124257364779122),(374,8338910223695174844530),(375,17594266632214),(376,134704604282995),(378,102814874558598),(381,842269349062525062),(383,98967926169768),(386,100061396852759),(387,1099007517198532722),(388,129206509478058),(390,517964540790104090),(391,517972787932479526),(395,1540279456911474758),(396,995415378242396298),(397,8634062630277010899082),(399,990912328974811250),(400,202317387923503),(402,7018293144695921463842028973703194),(409,7674768884199026991240),(410,6125438744705404038538038238920710),(411,842269348122902642),(415,193519952715808),(420,118211795427442),(423,4026925088),(425,226504563097632),(426,14759061654058264068146),(428,10604478497),(430,517972787932512298),(435,8671005645374336917638),(439,1360143716006092842),(444,71032915284523648158122098),(446,8043748781876269080691),(447,1540278906820018198),(452,1824007878944710662),(455,5906227232),(459,6125540257300004097690147737665578),(461,3758489632),(464,58830449360938),(467,4026990624),(476,6979977264),(477,129206173704365),(479,119311441690777),(504,8634112154473641828406),(507,14832697501),(511,193520221151264),(514,12765628834750780792858),(516,12618090908207934595091),(523,916110389599664463393199587368),(552,1062978719843836079),(563,202317388120143),(571,12617969311018801094687),(578,13726043985930529177650),(585,121508585685146),(594,224851335921670),(595,4026916896),(597,3449143),(599,3514655),(600,3547451),(602,113260301500449),(606,3383583),(610,8633787858466026315806),(611,3547423),(614,220455571390504),(615,222654258995218),(620,164380478373928),(624,3481903),(626,3547439),(630,3383607),(631,7932942225992777457819),(633,3547447),(634,14698373279),(636,581900130816564151434351984796),(638,129207784136843),(639,16443400371),(641,100617260753031),(642,481917599077490714),(643,3547457),(647,3318087),(648,222656742391880),(649,224306345467980),(650,128650578813027),(652,10551929453568162258970),(654,10604380193),(658,3481935),(659,3514703),(663,3514711),(667,3514715),(676,8633918497494601515146),(678,3449191),(679,193520220766225),(682,3416427),(683,3481963),(690,1666447868322136114),(691,3416435),(692,3449203),(702,3209985700644386029599),(703,48383880814624),(705,12282355879),(709,12349530287),(710,13825605713),(712,3408030),(723,120410617389210),(740,120410080534685),(744,126456051392551),(749,13893214406),(767,183623744045126),(771,13893189833),(772,118761685901513),(773,175925618925600),(775,3357573164031870754841),(777,113813212446865),(778,12282380345),(779,10201276503),(781,120410080764061),(792,15503909071),(793,102816283861146),(795,129205167055014),(796,116562259992721),(798,15704342561),(799,1035945575932575878),(800,13893156945),(806,986399381686542483),(807,120410416455834),(811,120410617757896),(814,120407194820742),(822,87421711761561),(828,32340684347767820887670790),(830,10201014327),(834,129207314800838),(840,11745444009),(846,118761685573767),(852,8080642294766793973914),(860,14430126281),(864,124807925784691),(867,1040432681274458250),(868,12765628834200219279389),(872,129207784562893),(874,102815075917981),(875,842273747645841542),(878,109413756493959),(882,129206576603275),(883,129207784399021),(884,1504258906229694538),(894,127008090284167),(907,11812519982),(908,1058470171474780360),(909,101167351947411),(910,12685107368),(912,14362542169),(920,1302561),(929,127005338452103),(930,1062970472500002995),(931,14430027865),(940,1040455772629557383),(943,1040449725315375251),(944,127008761372879),(948,15638143153),(950,8375664079363223412871),(952,120409073991837),(954,102816082641050),(961,1053962173465280650),(962,71032730812578761746538634),(965,103366643761299),(967,968389382498304138),(972,1035946125889749126),(985,13825720367),(989,1053962173465305226),(992,11812593703),(993,70730646931632093517660294),(996,129207314800841),(1001,65893947393870761792094364),(1008,120410617364555),(1009,114363102224523),(1010,102816485359770),(1016,118761685672083),(1019,126454441230369),(1023,8634058125025498710151),(1024,70730646931628243549544618),(1027,13824811039),(1028,12215058489),(1032,10603847727),(1035,12027736552154121953286),(1036,10470228001),(1038,120409073868934),(1041,128655344123947),(1045,10470162465),(1047,1842003587367272488),(1050,108203104088588605979025455),(1051,128655343083563),(1052,1058470170803527819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2565792,get4 s2565792 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2565792 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x942e5882306dd 0x17a4057841d0086 0x16942f9820d0156 0x26c04980970b66) (w 0xbbc013860f09ca 0x17d404885d9054e 0x14400980010bee 0x15400140258bc6)) (q (w 0x160c09240298b96 0x61c12140438b16 0x10e2e585830086 0x141413084eb0115) (w 0x19202ac5f9099e 0x28c32b80370f1e 0x1960bb82d30d72 0x172c15b8099010d))) (q (q (w 0x17dc40385e90b4a 0xbbc04782ab0a9a 0x144c17b86e880d3 0x17e402684a503ca) (w 0x149c03485f70bd2 0x17cc04a82cf001e 0x185a034c2ef00ca 0xd7c18b85f7013e)) (q (w 0x1a1431f86570566 0xb3c29783110f92 0xfc2e540878be6 0xb8c11580550016) (w 0x1a40048087083a 0x3c03285f3012a 0x4c00085e305de 0x107201fc02500a2)))) (q (q (q (w 0x89418f818f0616 0x16941f9820d02ee 0x26c04685b30be6 0x942f185d9004e) (w 0x401f82ef0026 0x4419f400180a2 0x6941a4819e8027 0xefc30482b0804b)) (q (w 0x60858000804f 0xfe12481db0421 0xd3a008c011071d 0x146152856101b2) (w 0x61202ac1410255 0x8e2032c2c90c82 0x1a615584ab0f82 0x8e411b821700dd))) (q (q (w 0xae0158131009e 0x1be3688205004d 0x131c279802b01e9 0xffc15b8132810f) (w 0x17cc1da83b306a2 0x1f841d040138026 0xaac2b4847506be 0x2360c685ca8117)) (q (w 0x172a047c1430b95 0x4e42e54091828e 0x25e0e585ca812b 0x172a04cc18b0b95) (w 0x4ec2e5409f828a 0x2ae0f085ca8147 0x172a057c1df0b95 0x1db42e540b18d22))))) (q (q (q (q (w 0x2d612a85ca8167 0x52a05cc1b90a91 0x1e142e540c58372 0x38e28185ca81b3) (w 0x172a077c6370b95 0xa5c2e540a7814e 0x3d614785ca81e7 0x172a081c2e90b95)) (q (w 0x6e40a6410585aa 0x42e27c85ca820f 0x172a089c4510b95 0x59c2e5411b8e86) (w 0x4be09b85ca824b 0x172a099c8010b95 0x15c2e540bd817a 0x4de3ba85ca80af))) (q (q (w 0x172a00bc0170b95 0xbec2e54139866e 0x5060d985ca8277 0x172a0a1c1c70b95) (w 0xec2e540db81b6 0x5161b385ca8077 0x172a0a3c1b906f1 0x42e3406980d2)) (q (w 0x77408b80fa8003 0xa94280839b0412 0x9fc08c814e8297 0x52c33e81830b66) (w 0x52e2f180010e62 0x1c5a0a6c279069d 0x41604881050ed2 0x13f407e41538dfa)))) (q (q (q (w 0xb403941618016 0x11d4239838506ca 0x116c03f82ab0ad2 0x155417c844308b2) (w 0x7d41aa402d858e 0x302039c679099a 0x73c0db40c18762 0x2f404b416782e2)) (q (w 0x14003808f00b6 0x16e0a585d90006 0x8c405ec14b0bb1 0x7c001405b80b6) (w 0x5ce00180bc803f 0x178c00d827f00b9 0xc442e486850b66 0xa9428080fd0152))) (q (q (w 0x5cc00082a70962 0xd5c08b401b817a 0x37c08a8721030a 0x14003801b01ba) (w 0x5cc10e80fd01f6 0x6e05e801f0002 0x7ac02f8089044d 0x13942f181750a0a)) (q (w 0x3f405485f9054e 0x2f400d805b0002 0x70200dc0bd003e 0x129c02f84e504f6) (w 0x58200fc1d5054e 0x6d4183821f03a2 0x6640a387590ec2 0x400d843f00b6)))))) (q (q (q (q (q (w 0x19b408785a480bb 0x15a412e80bb082e 0x7c13d827d0b66 0x75425382290556) (w 0x108c02d814b0bc6 0x6c02e8213087e 0x7a02ec0bd0002 0x16c0a585e3106e)) (q (w 0x1cc402e801b0846 0x8c407b401b8002 0xec40f2401f817a 0x904083805b875a) (w 0x20da02ec05f048a 0xdc08e842d08aa 0x17410986c70cba 0x1c6c0b7817b024e))) (q (q (w 0x90409680fd044e 0xa9c122861509ca 0x405e801b00be 0x6c2f44037803e) (w 0xedc13e825080bb 0xee40ad821b0bc6 0xd4402f84a7071e 0xdc2f9814b00ba)) (q (w 0x14200fc01f03aa 0xde02e835103aa 0x7e00f80430179 0x16a021c01b02d5) (w 0x6c02f82450dba 0x7c0218003003e 0x1c8408c80488087 0x17a42f183510afe)))) (q (q (q (w 0x4021801b003e 0x108c01b801e8037 0xd34190401b8036 0x1cc4000401f88ae) (w 0x6e12d80018036 0xaa201bc1450001 0x11ac16d8157056a 0xffc04e83e707ca)) (q (w 0xd4423385ff071e 0x4042f488090b66 0x140429f85610a4a 0xd6400082a505ca) (w 0x115c3b882f30622 0x2340ff811308aa 0x23400b40438002 0x4c1c740498002))) (q (q (w 0x1dc41ac80490bd2 0x14fc046843f078a 0x41728525054a 0x3ba009c0430bee) (w 0x400981ff0076 0xae4097871c8077 0x404680130076 0xee06780008027)) (q (w 0x193c27f81490929 0xa2c0d483f30b4e 0x7a2021c0010196 0x9cc15083dd0e8e) (w 0x9c40483a704f2 0x4327815f0d52 0x20431c8062804f 0x202405380230276))))) (q (q (q (q (w 0x53c09581cd048a 0xa1c134834f074e 0x146000818104f2 0x16e179835d0bf1) (w 0x47a02ec0010c9a 0x1442fb805d00b6 0x193c0a48041004e 0x10c04c818102de)) (q (w 0x14642ec40278002 0x8742f985c70083 0x9c05480d70016 0x4c15384c70132) (w 0xe43a240278002 0x186c0d483f30b4e 0xe600080cb0516 0xbcc0f5849307b1))) (q (q (w 0x14600083a10116 0x14402dc4150bed 0xcf4078830e80a3 0x17a42e385d905de) (w 0x2a42fb84150742 0x9c2fc816f00a2 0x10c01c40278026 0x9e009802706b2)) (q (w 0x17da00bc0170001 0x91c1a78283047a 0xd441c385d90106 0x7c42f4838f07fe) (w 0x1dc41ac80170b66 0x158429f8501004e 0x9e0008013054a 0x201cc2010001)))) (q (q (q (w 0xa1c00040438312 0x1760c8800080a3 0x2031c08d0001 0x35c0004083834e) (w 0x22e06580008113 0x2046c0d50001 0x9bc00040bb81a2 0x31e0638000817b)) (q (w 0x205fc0bf0001 0x30c00040cb819a 0x33613880008187 0x2067c2750001) (w 0xa2c00040d184e6 0x35e13b800081ab 0x206ec1810001 0x7f400040998132))) (q (q (w 0x3de134800081bf 0x2080c2890001 0x80c000410784da 0x2ce0598000821f) (w 0x2050c0a10001 0x2d400041138f16 0x2e605c8000816b 0x7da06cc0d90001)) (q (w 0x3bc00041158036 0x45e3e9800081df 0x5fa08ec2b90001 0x1f94000411f8036) (w 0x4b61758000824f 0x20a2c81d0001 0xbd4000407d80fa 0x3ce0798000828f))))))) (q (q (q (q (q (q (w 0x207ac0f50001 0x20e4000414b8daa 0x42e085800082af 0x20afc4ef0001) (w 0x524000415582aa 0x3b607680008293 0x20b0c1a90001 0x1b9c00041738e3a)) (q (w 0x5de27a800082eb 0x20bcc01b0469 0x71400041298252 0x4be097800082f7) (w 0x202bc0570001 0x4dc00040338066 0x5f61108000826f 0x209cc1390001))) (q (q (w 0x4ec000417f855e 0x39e07380008277 0x20a0c1410001 0x1b5c00040db81b6) (w 0x6160ca80008303 0x201ec01b0079 0x6c01540018c66 0x21e00d80868057)) (q (w 0x4aa00dc01b0059 0xfc423a402d8162 0x1ae049806b00da 0x169c0d681f90929) (w 0x3540b083f30c9e 0x123c01a406d8116 0x20bc0bc40358536 0x742d98513007e)))) (q (q (q (w 0xa9428082a70136 0x111c22c845b0bb2 0xd42f9860705e6 0xb942ab864f0346) (w 0x57402085f2803b 0x17e400e80a9017a 0x131c036816f083a 0x4c01385c7054e)) (q (w 0x57405e81c2803b 0x171c04d8070806b 0x1062f983c50bb2 0x102036c0ab014d) (w 0x9c04c801d006a 0x7600b8013083a 0x9c02080110bd1 0xca008c163003a))) (q (q (w 0x9e001801d843a 0xd7c0f5805b08e9 0xc04c831b01c6 0x90a01ac2ab0ad2) (w 0x23c2fc8035017a 0x9c00180590006 0x25a009c0110026 0x440098003011e)) (q (w 0x4e04d80688023 0xcca01ac5150bed 0x2040b681590c72 0x53c12288090046) (w 0x49c13c812b0546 0x374153850701a2 0x184c07581688047 0x12540a483310672))))) (q (q (q (q (w 0xa9429f81e907ba 0x1d43f882f10762 0xec01180f70072 0x2d43e1813b0022) (w 0x1c5a011c0110076 0x58c01140418ffe 0x4401d80b50082 0x1fc406085988047)) (q (w 0x1f0c01c82ff0156 0x106152853f0276 0x88c14e83b10031 0x1c16581b10be6) (w 0x171c13c80d10082 0x964108834f048a 0xa9c167852f0a0e 0x1e0c15987bb039a))) (q (q (w 0x2d4008803b0046 0x3541fb80e68033 0x1eec00c80ff06b2 0x5c008803b016a) (w 0x17a436485f48033 0x3542e385b30047 0x1062fc82cf0a6e 0x17cc2ec80130b8d)) (q (w 0x4ec03d87990027 0x36402080d103d6 0x4400c80b503fe 0x1c1be871680b3) (w 0x3440f580590026 0x2d40ff80d90082 0xaa2009c0110032 0xee41c382e101a6)))) (q (q (q (w 0xd4c1a8838f07fe 0x73412c809d0bd2 0x364152853f0026 0x4405a81ff0032) (w 0x1fdc03f81648027 0x5bc009863d096a 0x6406c82e50aae 0x4e00880b503fe)) (q (w 0x3640098041019d 0x7fc00880b50032 0x6613c80ce8027 0x16cc1f180ad01c1) (w 0xdfa020c27901aa 0x153c04d85190792 0x1b416585990be6 0xacc020814101ea))) (q (q (w 0x1e0c263853f0a5e 0x17d415382a5059e 0x18c02b85c70bb2 0x35403680f48083) (w 0x1661ac851d0272 0x4c02c80110081 0x40404a812a8083 0x5f4067800b012e)) (q (w 0x4c02b80410142 0xffc09e82ee8027 0x17a42fa804d008a 0x149c2e385d903ca) (w 0xa9416785f90a7e 0x58c03180130022 0xacc1874013826e 0x17e4177878301e2)))))) (q (q (q (q (q (w 0x442e385f70bb2 0x18c00980570152 0x5ec10e813a8083 0x11418285f2808b) (w 0x107405485c705de 0x58c02080630026 0x13f406c4041802e 0xec434e85f2808b)) (q (w 0x7940c280ef006e 0xa9c26385c70bb2 0x13409e40378082 0x17a42fa82ef07fe) (w 0x14fc2e385d903ca 0xdc02082a50bf2 0x58c00880130152 0x65c1c785aa8027))) (q (q (w 0xf6088803c806f 0xa016c0510059 0x7fc01380d9000a 0x472002c0130022) (w 0x18c002812f02e6 0x9c00940058026 0xbe4026803c8083 0xb942ab85e9006a)) (q (w 0x362fa8003001a 0x131400d81eb01c5 0x17d400685c10b76 0x440b180030bf2) (w 0xa402080050026 0x360bb80058026 0x17d4008c3e30619 0x2fc2d980a90be6)))) (q (q (q (w 0x1406d800d01fa 0xeec18c84948027 0x10c0d7812b08c2 0x1140aa8173019a) (w 0x50c01d81090092 0x6e006801300c6 0x1c20e80bd05d9 0x4cc06d87c301fa)) (q (w 0x4c006801b00ae 0x3f40024013800a 0xd61f184048053 0x17d42fc85e90b66) (w 0x14dc01480a9017e 0x6c009800d059e 0xd42d64013800a 0x6e2f785eb0bca))) (q (q (w 0xd442f380110b55 0xb3c29b801b026a 0xc047810f01de 0x36c07e80a9017e) (w 0x4c002800d004e 0x4aa002c0050e62 0x3606e813b00da 0x1c5a007c00f05dd)) (q (w 0x4aa008c0a302a2 0xa9c2838011024e 0x34413c800501ba 0x4ac05180768023) (w 0x6e052813a8027 0xd62013c1ab000a 0x606b80110002 0x4a008c063004d))))) (q (q (q (q (w 0x37400280110072 0x4600080630356 0x37c086800d008d 0x26400880830086) (w 0x609b8001000a 0x462f980210bb1 0x4e2e381ab0ec2 0x1400080630152)) (q (w 0x4600885c68043 0x6ac00280890035 0x65a00dc0630002 0x1e42d983ab0762) (w 0x40c09d80c3004f 0x840d58001000a 0xc92014c01b00c6 0x6c01485f3016e))) (q (q (w 0x8416784af0a6e 0x58c03180010152 0x4ec3af80108037 0x1400080a9021a) (w 0x4408282848043 0x405480890276 0x9a014c01b000a 0x41c0a9813b01e6)) (q (w 0x6c00280210002 0x405480110052 0x1b041a5401182c6 0x6e0858117012e) (w 0x51c00d81290059 0x4002811b028a 0x514000401b8022 0x8600880050236)))) (q (q (q (w 0x16442b38565075d 0x17cc0c285d8804f 0xb3c25785c7004e 0x3340f580ef0d82) (w 0x84022841302e6 0x4008801b02aa 0x405480130037 0x14dc0114013800a)) (q (w 0x2c06385b3059e 0x4ac02885f90226 0x2dc2f98103024a 0x14dc25781ab0152) (w 0x171c0948005059e 0x4c01080110002 0x4408440138036 0x8608d807c8037))) (q (q (w 0x4c0088001000a 0x5e00880168027 0x4ac021814d0199 0x6c0e680ab015e) (w 0x5c02380130022 0x4400280010042 0x27c07781aa8003 0x43c00280010062)) (q (w 0x60028001013e 0x1c048800d012d 0x3f40004007800a 0x462c68134801b) (w 0x23400380fb01fe 0x32c005810d017e 0x4002800d0176 0x734398820a800f)))))))) (q (q (q (q (q (q (w 0x21408c82a50a02 0x1c08d80a50166 0x2ec06580050016 0x141188001001a) (w 0x13842e882268003 0x16000816f05ca 0x140008019094d 0x136408f4005840e)) (q (w 0x91c1194007833a 0x1c113400d83de 0x754253860b0492 0x91c1178334800f) (w 0x182c10a81d5007e 0xa94280800f0027 0xbbc04982e509c2 0x140548001002f))) (q (q (w 0x12ac00680068033 0xb94155850109c2 0x1704098843f054a 0x662ec80010032) (w 0x3c03580130001 0xa9428080a905de 0xaac2b482a709ca 0xe6c0ad8072801f)) (q (w 0x20d42b481d30376 0x3240b882ab0a9a 0xa9c2798131001a 0x3c2e085c3098a) (w 0x3600c8001000a 0x129c08a821b0909 0x15a415285010c16 0x15b427583f10556)))) (q (q (q (w 0x15a4177806b099e 0x400280a90556 0x1600685b70032 0x362a881210245) (w 0x1ecc000400f8712 0x102440b84768027 0x3428784cf06c6 0x924123852f0ac2)) (q (w 0x17c25382cf054a 0x18c40024019809e 0x64000401b8026 0xcec2e380050846) (w 0x176400d85f30026 0x660298000800b 0x114a00dc181047d 0xc5402e86e5003e))) (q (q (w 0x402f82450036 0x18c401982a50ac2 0x2e200fc013000a 0x8600080090302) (w 0x2401080890015 0xe5c1a680668013 0x86c0ea816f0fc6 0x33c05480148043)) (q (w 0x9e42fa801b0042 0x17cc02f84a7048a 0xa942b0833b0456 0x2402582a709ca) (w 0x6ac3b087590002 0x14009801f0846 0x5618a81568013 0x7400280090005))))) (q (q (q (q (w 0x58c2e380050026 0x2fc030882a8007 0x2607e8002800b 0x166200dc16b0001) (w 0x96408c801d86ae 0x23405f813503aa 0x7e00180010012 0x42010c02f02bd)) (q (w 0x8401b87210232 0x2fc00f800103aa 0x460018009011a 0x2c00880e50065) (w 0x2405d808d0196 0x3e2004c003003e 0x2407f8003000a 0xc40880ec8007))) (q (q (w 0x6407640058002 0x92c2e740098006 0x21c153400b8b42 0x7e02f80008023) (w 0x400c800b00bd 0x92c02f400b8532 0xa64005859d0b6e 0x2062005c0050002)) (q (w 0x17c00cc0ff0296 0x8600580011012 0x402f824502fd 0x2c00c80030042) (w 0xb9c02a80c48017 0x83c0ba87190586 0x3b40008199058a 0x4fa010c0030676)))) (q (q (q (w 0x5d4041812b059a 0x664010812d002a 0x202400f40158006 0xc005833b01da) (w 0x2a00fc2990017 0x2005c01f0032 0x1a008c0030022 0x1462003c501048e)) (q (w 0x12f427680198056 0x7e04d80030002 0xed41d985110019 0x924123856106a6) (w 0x17c25382a500ca 0x62006c42303aa 0x137c27184ab095e 0x6604d80030002))) (q (q (w 0x176a009c0150025 0x137c2a6842b0566 0x5bc2fb85d1036e 0x1bc01284130612) (w 0x4c00580030036 0x1a00ac00103aa 0x17442be801f0032 0x17cc00081d50bee)) (q (w 0x1764009843f002a 0x160b180050b8e 0xc00080e902d5 0x14c00685e88007) (w 0xe00080030be6 0x91c027800f002d 0x108c02f803f0bea 0xa942b08501094e)))))) (q (q (w 0xe2ec80030002 0x12c008816704ad 0x17c01f85f7048e 0x138415285010bf2) (w 0xc002800105ca 0x171c00485c70bb2 0x464005400182c6 0x60c00540038002)) (w 0x5dc00e8134800b 0x1cc400080050006 0x2 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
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
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h32 h48 h55 h56 h59 h60 h61 h75 h95 h96 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u112 := (R u48 Z2435 48)
  have u120 := (R u56 Z2859 56)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2565792 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1267,(R u63 (R u48 Z2392 48) 63),(R u1 Z9 1)⟩,⟨Z489,(R u32 Z1512 32),(R (R Z2961 u123 123) u125 125),Z489⟩,⟨(R u32 Z780 32),(R Z1874 u33 33),Z3614,(R u32 Z780 32)⟩,⟨Z1051,(R u34 Z2119 34),Z3883,Z1051⟩⟩,⟨⟨Z175,(R u82 Z1319 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z175⟩,⟨(R Z612 u75 75),(R (R u32 Z1628 32) u64 64),Z3324,(R Z612 u75 75)⟩,⟨(R u18 Z890 18),(R u34 Z1910 34),Z3670,(R u18 Z890 18)⟩,⟨(R u18 Z1087 18),(R Z2191 u59 59),Z3928,(R u18 Z1087 18)⟩⟩,⟨⟨(R Z298 u66 66),(R (R (R Z1392 u75 75) u95 95) u123 123),Z2719,(R Z298 u66 66)⟩,⟨Z648,Z1777,Z3463,Z648⟩,⟨Z953,Z1985,Z3761,Z953⟩,⟨(R Z1151 u55 55),(R (R Z2270 u112 112) u124 124),Z3975,(R Z1151 u55 55)⟩⟩,⟨⟨(R Z401 u71 71),(R Z1469 u61 61),(R u126 Z2788 126),(R Z401 u71 71)⟩,⟨Z694,(R u34 Z1813 34),Z3540,Z694⟩,⟨(R u82 Z1000 82),Z2076,Z3826,(R u82 Z1000 82)⟩,⟨Z1214,(R u48 Z2331 48),Z4060,Z1214⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1274,(R u63 Z2401 63),(R u65 Z28 65)⟩,⟨Z513,(R u126 Z1535 126),(R u126 Z2998 126),Z513⟩,⟨(R u48 Z786 48),Z1881,Z3620,(R u48 Z786 48)⟩,⟨Z1058,(R u34 Z2132 34),Z3896,Z1058⟩⟩,⟨⟨Z194,(R u82 Z1329 82),(R (R Z2616 u55 55) u59 59),Z194⟩,⟨Z618,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3331,Z618⟩,⟨(R u82 Z910 82),(R u34 Z1918 34),Z3697,(R u82 Z910 82)⟩,⟨(R u82 Z1107 82),Z2198,Z3944,(R u82 Z1107 82)⟩⟩,⟨⟨(R u7 Z310 7),(R u32 Z1399 32),(R (R Z2726 u55 55) u61 61),(R u7 Z310 7)⟩,⟨Z653,Z1789,Z3488,Z653⟩,⟨Z963,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3765,Z963⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2283,Z4023,(R (R (R Z1180 u71 71) u95 95) u119 119)⟩⟩,⟨⟨Z406,Z1478,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z406⟩,⟨Z721,(R u98 Z1829 98),Z3559,Z721⟩,⟨(R u82 Z1010 82),(R Z2089 u33 33),Z3837,(R u82 Z1010 82)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z2354 u62 62),(R (R Z4112 u60 60) u124 124),(R (R Z1234 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1285 u81 81),(R (R u48 Z2460 48) u64 64),(R u7 (R u1 Z100 1) 7)⟩,⟨Z522,(R u63 (R u32 Z1557 32) 63),(R u128 (R u126 Z3216 126) 128),Z522⟩,⟨(R u48 (R u32 Z796 32) 48),Z1892,Z3639,(R u48 (R u32 Z796 32) 48)⟩,⟨Z1069,(R u98 Z2152 98),Z3908,Z1069⟩⟩,⟨⟨(R u1 Z211 1),Z1355,(R (R Z2642 u119 119) u123 123),(R u1 Z211 1)⟩,⟨Z630,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3339,Z630⟩,⟨Z935,(R u98 Z1937 98),Z3726,Z935⟩,⟨(R u82 Z1114 82),Z2223,Z3956,(R u82 Z1114 82)⟩⟩,⟨⟨(R u7 Z318 7),(R Z1418 u60 60),(R (R Z2748 u119 119) u125 125),(R u7 Z318 7)⟩,⟨Z658,(R Z1795 u97 97),Z3495,Z658⟩,⟨Z970,(R u56 (R u48 Z2019 48) 56),Z3799,Z970⟩,⟨(R u32 Z1187 32),(R Z2302 u61 61),Z4039,(R u32 Z1187 32)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1495 u95 95) u125 125),Z2932,(R u1 Z424 1)⟩,⟨(R u7 Z729 7),(R u98 Z1841 98),Z3578,(R u7 Z729 7)⟩,⟨Z1027,Z2100,Z3854,Z1027⟩,⟨Z1247,Z2364,Z4121,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1293 18),(R (R (R Z2513 u17 17) u33 33) u50 50),(R u65 Z118 65)⟩,⟨Z530,(R u63 Z1569 63),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z530⟩,⟨Z808,(R Z1900 u97 97),Z3649,Z808⟩,⟨Z1076,(R u98 Z2163 98),(R (R Z3916 u60 60) u124 124),Z1076⟩⟩,⟨⟨(R u65 Z239 65),(R Z1367 u59 59),(R u56 Z2654 56),(R u65 Z239 65)⟩,⟨Z634,Z1765,Z3397,Z634⟩,⟨Z949,(R u98 Z1950 98),Z3745,Z949⟩,⟨Z1129,(R u48 Z2241 48),Z3965,Z1129⟩⟩,⟨⟨Z395,(R (R Z1446 u96 96) u124 124),(R u56 Z2756 56),Z395⟩,⟨Z664,(R u34 Z1801 34),Z3517,Z664⟩,⟨(R u18 Z984 18),Z2041,Z3810,(R u18 Z984 18)⟩,⟨(R u32 Z1199 32),(R (R Z2326 u111 111) u125 125),(R (R Z4048 u60 60) u124 124),(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z450 65),Z1500,Z2947,(R u65 Z450 65)⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),Z1866,Z3591,(R (R (R Z774 u71 71) u95 95) u111 111)⟩,⟨Z1043,Z2109,Z3875,Z1043⟩,⟨(R Z1259 u17 17),(R u48 Z2384 48),(R (R Z4160 u60 60) u124 124),(R Z1259 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1268,(R u63 Z2394 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z497,(R u32 Z1514 32),(R (R Z2964 u123 123) u125 125),Z497⟩,⟨(R u48 Z781 48),(R Z1875 u33 33),Z3617,(R u48 Z781 48)⟩,⟨Z1052,(R u34 Z2122 34),Z3884,Z1052⟩⟩,⟨⟨Z184,(R u82 Z1322 82),Z2594,Z184⟩,⟨(R Z613 u75 75),(R (R u32 Z1629 32) u64 64),Z3325,(R Z613 u75 75)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1911 34),Z3682,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u18 Z1088 18),(R Z2193 u59 59),Z3929,(R u18 Z1088 18)⟩⟩,⟨⟨(R u7 Z302 7),(R (R (R Z1393 u75 75) u95 95) u123 123),(R (R Z2721 u55 55) u61 61),(R u7 Z302 7)⟩,⟨Z650,Z1778,Z3464,Z650⟩,⟨Z960,(R (R Z2005 u111 111) u119 119),Z3762,Z960⟩,⟨Z1156,(R (R Z2275 u112 112) u124 124),Z3976,Z1156⟩⟩,⟨⟨(R Z402 u71 71),(R Z1470 u61 61),(R (R Z2802 u114 114) u120 120),(R Z402 u71 71)⟩,⟨Z695,(R u98 Z1826 98),Z3542,Z695⟩,⟨(R u82 Z1007 82),Z2080,Z3829,(R u82 Z1007 82)⟩,⟨(R (R Z1230 u96 96) u120 120),(R u48 Z2333 48),(R (R Z4063 u60 60) u124 124),(R (R Z1230 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1277,(R u48 Z2446 48),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z517,(R u126 Z1536 126),(R (R Z3015 u114 114) u124 124),Z517⟩,⟨(R u48 (R u32 Z787 32) 48),Z1886,Z3632,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1063,(R u98 Z2145 98),Z3897,Z1063⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1341,(R (R Z2620 u55 55) u59 59),(R u7 (R u1 Z205 1) 7)⟩,⟨Z621,(R u98 Z1735 98),Z3333,Z621⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z1922 34),Z3706,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u82 Z1108 82),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3949,(R u82 Z1108 82)⟩⟩,⟨⟨(R u7 Z314 7),(R u32 Z1400 32),Z2736,(R u7 Z314 7)⟩,⟨Z654,Z1790,Z3489,Z654⟩,⟨(R Z964 u81 81),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3773,(R Z964 u81 81)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2285,(R (R Z4032 u60 60) u124 124),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z420 1),Z1479,(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u1 Z420 1)⟩,⟨Z722,(R u98 Z1836 98),Z3560,Z722⟩,⟨(R u82 Z1011 82),Z2091,Z3847,(R u82 Z1011 82)⟩,⟨Z1235,(R u126 Z2361 126),Z4114,Z1235⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1286 u81 81),Z2488,(R u7 (R u1 Z101 1) 7)⟩,⟨Z524,(R u63 (R u32 Z1560 32) 63),(R u128 (R u126 Z3219 126) 128),Z524⟩,⟨(R u48 (R u32 Z797 32) 48),Z1893,Z3641,(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1070 u81 81),(R u98 Z2154 98),Z3912,(R Z1070 u81 81)⟩⟩,⟨⟨(R u65 Z227 65),(R Z1363 u59 59),(R (R Z2645 u119 119) u123 123),(R u65 Z227 65)⟩,⟨Z631,Z1746,Z3341,Z631⟩,⟨Z936,(R u98 Z1938 98),Z3733,Z936⟩,⟨(R u82 Z1115 82),(R u48 Z2224 48),(R (R Z3959 u60 60) u124 124),(R u82 Z1115 82)⟩⟩,⟨⟨(R u7 Z320 7),Z1423,(R (R Z2750 u119 119) u125 125),(R u7 Z320 7)⟩,⟨Z659,(R Z1796 u97 97),Z3496,Z659⟩,⟨(R u18 Z972 18),(R u56 (R u48 Z2025 48) 56),Z3800,(R u18 Z972 18)⟩,⟨(R u56 Z1189 56),Z2320,Z4040,(R u56 Z1189 56)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1496 u95 95) u125 125),(R (R Z2934 u59 59) u61 61),(R u1 Z426 1)⟩,⟨(R u7 Z735 7),Z1852,Z3579,(R u7 Z735 7)⟩,⟨Z1032,Z2102,Z3861,Z1032⟩,⟨Z1248,(R u126 Z2365 126),(R (R Z4122 u60 60) u124 124),Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u18 Z1299 18),Z2525,(R u65 Z130 65)⟩,⟨Z531,(R u63 Z1571 63),Z3317,Z531⟩,⟨Z814,(R Z1901 u97 97),Z3651,Z814⟩,⟨(R u18 Z1077 18),Z2166,Z3918,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z244 u71 71),(R (R Z1388 u75 75) u95 95),(R (R Z2671 u50 50) u60 60),(R Z244 u71 71)⟩,⟨Z645,Z1766,Z3456,Z645⟩,⟨Z950,Z1958,Z3749,Z950⟩,⟨(R u7 Z1132 7),(R Z2247 u60 60),Z3969,(R u7 Z1132 7)⟩⟩,⟨⟨Z398,Z1447,(R u56 Z2757 56),Z398⟩,⟨Z666,(R u34 Z1802 34),Z3521,Z666⟩,⟨(R u18 Z985 18),Z2044,Z3813,(R u18 Z985 18)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R (R Z2328 u111 111) u125 125),Z4054,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R u65 Z452 65),(R u32 Z1501 32),Z2948,(R u65 Z452 65)⟩,⟨(R (R (R (R Z775 u71 71) u75 75) u95 95) u111 111),Z1867,Z3594,(R (R (R (R Z775 u71 71) u75 75) u95 95) u111 111)⟩,⟨(R Z1044 u17 17),(R Z2112 u97 97),Z3880,(R Z1044 u17 17)⟩,⟨(R Z1260 u17 17),(R u63 (R u48 Z2385 48) 63),(R (R Z4165 u60 60) u124 124),(R Z1260 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1271,(R u63 Z2396 63),(R u65 Z24 65)⟩,⟨Z498,Z1532,(R (R (R Z2991 u50 50) u60 60) u62 62),Z498⟩,⟨(R u48 Z784 48),(R Z1877 u33 33),Z3618,(R u48 Z784 48)⟩,⟨Z1053,(R u34 Z2125 34),Z3885,Z1053⟩⟩,⟨⟨Z185,(R u82 Z1323 82),Z2610,Z185⟩,⟨(R Z615 u75 75),(R (R u32 Z1630 32) u64 64),Z3327,(R Z615 u75 75)⟩,⟨(R u82 Z906 82),(R u34 Z1912 34),Z3684,(R u82 Z906 82)⟩,⟨(R u18 Z1094 18),(R Z2195 u59 59),(R (R Z3938 u60 60) u124 124),(R u18 Z1094 18)⟩⟩,⟨⟨(R u7 Z308 7),Z1394,(R (R Z2722 u55 55) u61 61),(R u7 Z308 7)⟩,⟨Z651,Z1779,Z3465,Z651⟩,⟨Z961,(R (R Z2006 u71 71) u111 111),Z3763,Z961⟩,⟨(R (R Z1177 u95 95) u119 119),Z2276,Z3978,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R Z403 u71 71),(R Z1471 u61 61),(R u56 Z2872 56),(R Z403 u71 71)⟩,⟨Z719,(R u98 Z1827 98),Z3543,Z719⟩,⟨(R u82 Z1008 82),Z2083,Z3830,(R u82 Z1008 82)⟩,⟨(R (R Z1232 u96 96) u120 120),(R u48 Z2342 48),Z4103,(R (R Z1232 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z88,Z1280,(R (R u48 Z2458 48) u64 64),Z88⟩,⟨Z518,(R u126 Z1545 126),(R u128 (R u126 Z3214 126) 128),Z518⟩,⟨(R u48 Z792 48),Z1887,Z3633,(R u48 Z792 48)⟩,⟨Z1064,(R u98 Z2148 98),Z3906,Z1064⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1344,Z2636,(R u7 (R u1 Z206 1) 7)⟩,⟨Z622,(R u98 Z1736 98),Z3335,Z622⟩,⟨Z917,(R u98 Z1932 98),Z3719,Z917⟩,⟨(R u82 Z1109 82),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3950,(R u82 Z1109 82)⟩⟩,⟨⟨(R u7 Z315 7),(R u32 Z1406 32),Z2745,(R u7 Z315 7)⟩,⟨Z656,Z1791,Z3491,Z656⟩,⟨(R Z966 u81 81),Z2011,Z3787,(R Z966 u81 81)⟩,⟨Z1182,(R Z2299 u61 61),Z4034,Z1182⟩⟩,⟨⟨(R u1 Z421 1),Z1481,(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u1 Z421 1)⟩,⟨Z723,(R u98 Z1837 98),Z3572,Z723⟩,⟨(R u82 Z1012 82),Z2093,Z3848,(R u82 Z1012 82)⟩,⟨Z1236,Z2362,Z4118,Z1236⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1288,Z2499,(R u1 Z103 1)⟩,⟨Z525,(R u63 (R u32 Z1562 32) 63),(R u126 (R Z3228 u125 125) 126),Z525⟩,⟨Z804,Z1894,Z3642,Z804⟩,⟨(R Z1072 u81 81),(R u98 Z2157 98),Z3913,(R Z1072 u81 81)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1364 u59 59),(R (R Z2646 u119 119) u123 123),(R u65 Z237 65)⟩,⟨Z632,Z1751,Z3382,Z632⟩,⟨(R Z941 u17 17),(R u98 Z1942 98),Z3735,(R Z941 u17 17)⟩,⟨(R u82 Z1119 82),(R u48 Z2228 48),Z3963,(R u82 Z1119 82)⟩⟩,⟨⟨(R u7 Z323 7),Z1428,(R (R Z2752 u119 119) u125 125),(R u7 Z323 7)⟩,⟨Z660,Z1799,Z3498,Z660⟩,⟨(R u18 Z981 18),(R u56 (R u48 Z2028 48) 56),Z3803,(R u18 Z981 18)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R (R Z2323 u111 111) u125 125),Z4044,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1497 u95 95) u125 125),(R (R Z2938 u59 59) u61 61),(R u65 Z440 65)⟩,⟨Z747,Z1854,Z3582,Z747⟩,⟨Z1038,Z2103,Z3866,Z1038⟩,⟨Z1251,(R u126 Z2374 126),(R (R Z4131 u60 60) u124 124),Z1251⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u75 75),(R u18 Z1302 18),(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z139 u71 71) u75 75)⟩,⟨Z565,(R u63 Z1572 63),Z3318,Z565⟩,⟨(R (R Z826 u96 96) u112 112),(R Z1903 u97 97),Z3661,(R (R Z826 u96 96) u112 112)⟩,⟨(R u18 Z1081 18),Z2170,Z3919,(R u18 Z1081 18)⟩⟩,⟨⟨Z275,(R (R Z1389 u95 95) u123 123),(R (R (R Z2699 u114 114) u120 120) u124 124),Z275⟩,⟨Z646,(R Z1768 u33 33),Z3460,Z646⟩,⟨Z951,(R u7 Z1971 7),Z3756,Z951⟩,⟨(R u7 Z1135 7),Z2253,Z3970,(R u7 Z1135 7)⟩⟩,⟨⟨Z399,Z1452,(R (R Z2778 u50 50) u62 62),Z399⟩,⟨Z669,(R u34 Z1810 34),Z3524,Z669⟩,⟨(R u82 Z997 82),(R (R Z2063 u112 112) u120 120),Z3816,(R u82 Z997 82)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2329,Z4055,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨(R Z455 u75 75),(R u32 Z1502 32),(R (R Z2959 u123 123) u125 125),(R Z455 u75 75)⟩,⟨(R (R (R (R Z776 u71 71) u75 75) u95 95) u111 111),Z1868,Z3596,(R (R (R (R Z776 u71 71) u75 75) u95 95) u111 111)⟩,⟨(R Z1046 u17 17),(R Z2114 u97 97),Z3881,(R Z1046 u17 17)⟩,⟨Z1262,(R u63 (R u48 Z2388 48) 63),Z1262,Z1262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1273,(R u63 Z2398 63),(R u65 Z25 65)⟩,⟨(R Z510 u66 66),(R u126 Z1533 126),(R u126 Z2997 126),(R Z510 u66 66)⟩,⟨(R u32 Z785 32),Z1880,Z3619,(R u32 Z785 32)⟩,⟨Z1057,(R u34 Z2128 34),Z3886,Z1057⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1325 82),(R (R Z2615 u55 55) u59 59),(R Z190 u66 66)⟩,⟨(R Z616 u75 75),(R (R u32 Z1631 32) u64 64),Z3328,(R Z616 u75 75)⟩,⟨(R u82 Z907 82),(R u34 Z1916 34),Z3686,(R u82 Z907 82)⟩,⟨(R u82 Z1103 82),(R Z2196 u59 59),Z3940,(R u82 Z1103 82)⟩⟩,⟨⟨(R u7 Z309 7),(R u32 Z1395 32),(R (R Z2724 u55 55) u61 61),(R u7 Z309 7)⟩,⟨Z652,Z1780,Z3467,Z652⟩,⟨Z962,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3764,Z962⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2281,(R (R Z3979 u60 60) u124 124),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩⟩,⟨⟨(R Z404 u71 71),(R Z1473 u61 61),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z404 u71 71)⟩,⟨Z720,(R u98 Z1828 98),Z3553,Z720⟩,⟨(R u82 Z1009 82),(R Z2088 u33 33),Z3835,(R u82 Z1009 82)⟩,⟨(R (R Z1233 u96 96) u120 120),(R u48 Z2344 48),Z4104,(R (R Z1233 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z1282 u81 81),(R (R u48 Z2459 48) u64 64),(R u7 (R u1 Z99 1) 7)⟩,⟨Z519,(R u126 Z1546 126),(R u128 (R u126 Z3215 126) 128),Z519⟩,⟨(R u48 (R u32 Z793 32) 48),Z1888,Z3635,(R u48 (R u32 Z793 32) 48)⟩,⟨Z1065,(R u98 Z2151 98),Z3907,Z1065⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1349,(R (R Z2641 u119 119) u123 123),(R u7 (R u1 Z207 1) 7)⟩,⟨Z628,(R u98 Z1739 98),Z3337,Z628⟩,⟨Z924,(R u98 Z1936 98),Z3722,Z924⟩,⟨(R u82 Z1113 82),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3955,(R u82 Z1113 82)⟩⟩,⟨⟨(R u7 Z317 7),(R u32 Z1411 32),(R (R Z2747 u119 119) u125 125),(R u7 Z317 7)⟩,⟨Z657,Z1792,Z3493,Z657⟩,⟨(R Z967 u81 81),(R u48 Z2016 48),Z3789,(R Z967 u81 81)⟩,⟨(R u32 Z1184 32),(R Z2300 u61 61),Z4038,(R u32 Z1184 32)⟩⟩,⟨⟨(R u1 Z423 1),Z1490,Z2912,(R u1 Z423 1)⟩,⟨Z724,(R u98 Z1839 98),Z3575,Z724⟩,⟨Z1023,Z2096,Z3849,Z1023⟩,⟨Z1239,(R u126 Z2363 126),Z4119,Z1239⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1290 18),(R (R (R Z2511 u17 17) u33 33) u50 50),(R u65 Z117 65)⟩,⟨Z529,(R u63 (R u32 Z1563 32) 63),(R u63 Z3246 63),Z529⟩,⟨Z805,Z1898,Z3644,Z805⟩,⟨(R Z1074 u81 81),(R u98 Z2158 98),Z3915,(R Z1074 u81 81)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1366 u59 59),(R u56 Z2653 56),(R u65 Z238 65)⟩,⟨Z633,Z1763,Z3385,Z633⟩,⟨Z948,(R u98 Z1943 98),Z3739,Z948⟩,⟨(R u82 Z1120 82),(R u48 Z2230 48),Z3964,(R u82 Z1120 82)⟩⟩,⟨⟨Z379,(R (R Z1442 u96 96) u124 124),Z2753,Z379⟩,⟨Z663,(R u34 Z1800 34),Z3500,Z663⟩,⟨(R u18 Z983 18),(R u56 (R u48 Z2031 48) 56),Z3806,(R u18 Z983 18)⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z2325 u111 111) u125 125),Z4045,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1499 u95 95) u125 125),Z2946,(R u65 Z449 65)⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z1855,Z3589,(R (R (R Z773 u75 75) u95 95) u111 111)⟩,⟨Z1039,Z2106,Z3868,Z1039⟩,⟨(R Z1256 u17 17),(R u126 Z2375 126),(R (R Z4156 u60 60) u124 124),(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨Z172,(R u82 Z1316 82),(R (R (R Z2538 u81 81) u97 97) u114 114),Z172⟩,⟨Z575,(R u32 Z1617 32),Z3321,Z575⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1906 34),Z3665,(R (R Z827 u96 96) u112 112)⟩,⟨(R u18 Z1083 18),Z2174,Z3923,(R u18 Z1083 18)⟩⟩,⟨⟨Z287,(R (R (R Z1390 u75 75) u95 95) u123 123),Z2700,Z287⟩,⟨Z647,(R Z1769 u33 33),Z3462,Z647⟩,⟨Z952,(R Z1979 u55 55),Z3758,Z952⟩,⟨(R u7 Z1141 7),Z2258,Z3971,(R u7 Z1141 7)⟩⟩,⟨⟨(R Z400 u71 71),Z1468,(R u126 Z2787 126),(R Z400 u71 71)⟩,⟨Z671,(R u34 Z1811 34),Z3539,Z671⟩,⟨(R u82 Z998 82),Z2064,Z3823,(R u82 Z998 82)⟩,⟨Z1211,(R u48 Z2330 48),Z4059,Z1211⟩⟩,⟨⟨Z486,(R u32 Z1503 32),(R (R Z2960 u123 123) u125 125),Z486⟩,⟨Z777,Z1872,Z3613,Z777⟩,⟨(R Z1048 u17 17),(R Z2115 u97 97),Z3882,(R Z1048 u17 17)⟩,⟨Z1265,(R u63 (R u48 Z2390 48) 63),Z1265,Z1265⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
