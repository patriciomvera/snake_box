import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2576232 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 123157516910646) (lf 155655) (lf 155655)) (lf 129204361715851) (lf 123709085524113) (lf 16443662517)) (node (node (lf 1140973579) (lf 133055940280416) (lf 1140973579) (lf 1140973579)) (lf 7084346957107568115856) (lf 1794139) (lf 3244331)) (node (lf 963853893275631750) (lf 16980123835) (lf 23623114844) (lf 3391851)) (node (lf 1008911880453062800) (lf 7047028807) (lf 68727060930667) (lf 138548666662936))) (node (node (node (lf 2617368583) (lf 131953878499386) (lf 2617368583) (lf 2617368583)) (lf 1450157) (lf 133605361377491) (lf 208915598770268)) (node (lf 44533509398541) (lf 133602945163411) (lf 8191345281055680184474) (lf 3522875)) (node (lf 3959660571) (lf 1135012671697289372) (lf 827491) (lf 3252619)) (node (lf 1417385) (lf 6107521035) (lf 8855504637150434525356) (lf 138548935098396))) (node (node (node (lf 84122371432583) (lf 14631329882) (lf 84122371432583) (lf 84122371432583)) (lf 1071953480082866318) (lf 16443482325) (lf 3514795)) (node (lf 5570453523) (lf 31339772698647) (lf 68725987057741) (lf 3359055)) (node (lf 120409073868947) (lf 1663171) (lf 16040648871) (lf 10939924496)) (node (lf 11342766215) (lf 14832738507) (lf 132507057856721) (lf 15033172003))) (node (node (node (lf 13624270987) (lf 15369683030) (lf 13624270987) (lf 13624270987)) (lf 106114751783085) (lf 15101255893) (lf 3408159)) (node (lf 1677910023) (lf 35737953558553) (lf 139103322218701) (lf 3318163)) (node (lf 19193348110) (lf 1876169) (lf 15638012073) (lf 85772107743256)) (node (lf 1400875) (lf 1712209) (lf 7718199347) (lf 13087653934)))) (node (node (node (node (lf 1204359) (lf 131953610063926) (lf 1204359) (lf 1204359)) (lf 8633859947400709554314) (lf 1008921229187940496) (lf 16980549813)) (node (node (lf 3154255887) (lf 16108003440) (lf 3154255887) (lf 3154255887)) (lf 1466419) (lf 1558296054712647706) (lf 3457327)) (node (lf 31337759301641) (lf 16980074669) (lf 123710025212065) (lf 3244397)) (node (lf 811043) (lf 1646791) (lf 110016824881924623227781164) (lf 102265050841116))) (node (node (node (lf 9597689991) (lf 13087801408) (lf 9597689991) (lf 9597689991)) (lf 15906218125) (lf 8043744303020015894674) (lf 139104597410012)) (node (lf 7674566190327676371080) (lf 8929061900174174208146) (lf 999919527894007962) (lf 3473729)) (node (lf 50031738724379) (lf 175926222979120) (lf 1876195) (lf 3187075)) (node (lf 1876141) (lf 129207314784459) (lf 1974511) (lf 12215148598))) (node (node (node (lf 900812294115631238) (lf 1876163) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416622125) (lf 5839052823) (lf 3490065)) (node (lf 14161207443) (lf 3691405335) (lf 105180088500219139439820828) (lf 3539279)) (node (lf 1286173) (lf 630851) (lf 127558517047462) (lf 105562780467216)) (node (lf 12282290311) (lf 15906513101) (lf 1085498367919587504) (lf 15704342563))) (node (node (node (lf 7453250302387237781643) (lf 138552827412566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524493969) (lf 1843415) (lf 3522847)) (node (lf 5838659603) (lf 11511025036863824265240) (lf 139103053652125) (lf 3490145)) (node (lf 106113677893785) (lf 1026937276964864194) (lf 1630362445917470762) (lf 100065759117336)) (node (lf 32438747488267) (lf 6510223433) (lf 133605898215603) (lf 11677769774)))) (node (node (node (node (lf 1335435) (lf 12482797626) (lf 1335435) (lf 1335435)) (lf 3288703019) (lf 50033618231379) (lf 712759)) (node (node (lf 96216999387275) (lf 16913309820) (lf 96216999387275) (lf 96216999387275)) (lf 63225878437907) (lf 122610379350219) (lf 3326259)) (node (lf 88520954929289) (lf 12953428125) (lf 15101304993) (lf 3408241)) (node (lf 1859747) (lf 14027399305) (lf 139104127639757) (lf 117658213859356))) (node (node (node (lf 10134610055) (lf 15369502784) (lf 10134610055) (lf 10134610055)) (lf 1360113478899417102) (lf 6241820693) (lf 3187075)) (node (lf 7674638256168252833928) (lf 7852204085) (lf 68725987057755) (lf 3178821)) (node (lf 6107127819) (lf 12953460897) (lf 16040927459) (lf 3416479)) (node (lf 30239724216359) (lf 1053962173263995074) (lf 1958063) (lf 12886237248))) (node (node (node (lf 1812062219) (lf 16107724912) (lf 1812062219) (lf 1812062219)) (lf 35737416622097) (lf 14430134423) (lf 3490073)) (node (lf 15944596496403) (lf 100617260679318) (lf 123709890977949) (lf 3424599)) (node (lf 1279072873654468620) (lf 827469) (lf 1621353596925313064) (lf 119856431841296)) (node (lf 3825606697) (lf 15906480269) (lf 1990771) (lf 16241279011))) (node (node (node (lf 112710479093899) (lf 128657491050586) (lf 112710479093899) (lf 112710479093899)) (lf 132503030849681) (lf 1843413) (lf 3260709)) (node (lf 84023517546404981246148614) (lf 172627285327898) (lf 9298167940976811278492) (lf 3260771)) (node (lf 123708011454621) (lf 12027664485213765386246) (lf 130307900137643) (lf 13087473688)) (node (lf 90067113590792198824411146) (lf 6510223377) (lf 1099011914909499570) (lf 133052584837166)))) (node (node (node (node (lf 873787397950750854) (lf 123157785346106) (lf 873787397950750854) (lf 873787397950750854)) (lf 7315234829) (lf 102158438002440724053245970) (lf 2072701)) (node (node (lf 95667176464518) (lf 133057014022256) (lf 95667176464518) (lf 95667176464518)) (lf 133602945179827) (lf 122610245066907) (lf 3359035)) (node (lf 10805780617) (lf 16979959965) (lf 13060808269526108487714) (lf 3539313)) (node (lf 10773348927599370633250) (lf 1663051) (lf 139104396091565) (lf 15369207836))) (node (node (node (lf 13355901063) (lf 138551351017536) (lf 13355901063) (lf 13355901063)) (lf 97318524510351) (lf 16443416787) (lf 3293443)) (node (lf 3422740499) (lf 1482901) (lf 51133398229021) (lf 3342661)) (node (lf 120407060603027) (lf 614467) (lf 15637995687) (lf 3383707)) (node (lf 96218610196615) (lf 1679437) (lf 13577312604388730732592) (lf 14362001443))) (node (node (node (lf 9597722763) (lf 16913031292) (lf 9597722763) (lf 9597722763)) (lf 62126769446957) (lf 122609976631495) (lf 3391773)) (node (lf 117108525703317) (lf 12282282134) (lf 121510733389981) (lf 3473755)) (node (lf 14832345229) (lf 1679555) (lf 1908937) (lf 128652524994576)) (node (lf 11879653513) (lf 183623811153990) (lf 64329148555315) (lf 100067235512366))) (node (node (node (lf 112711552966797) (lf 15033213024) (lf 112711552966797) (lf 112711552966797)) (lf 106114751733905) (lf 15101141145) (lf 3211559)) (node (lf 118209782161559) (lf 102816283967642) (lf 14967070935) (lf 3211625)) (node (lf 123708011454609) (lf 14430036103) (lf 1071986469458493610) (lf 15369175064)) (node (lf 129204361732267) (lf 132506252353741) (lf 68727329415221) (lf 12214362166))))) (node (node (node (node (node (lf 548871) (lf 12214640694) (lf 548871) (lf 548871)) (lf 129205167022219) (lf 132505178546321) (lf 139104664576213)) (node (node (lf 1140973575) (lf 138553498501216) (lf 1140973575) (lf 1140973575)) (lf 8855301943827497320616) (lf 51133398278219) (lf 3309867)) (node (lf 963870385950048390) (lf 12550840477) (lf 193520556802128) (lf 3457387)) (node (lf 319523) (lf 7047094345) (lf 62129722712109) (lf 10940022812))) (node (node (node (lf 4764852231) (lf 133053390143546) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 120410953375891) (lf 16980549869)) (node (lf 10035389090457605750796) (lf 133603213598867) (lf 999920078253867162) (lf 3350935)) (node (lf 6107144219) (lf 1135009372759752860) (lf 860261) (lf 3277175)) (node (lf 1482921) (lf 7181262859) (lf 9298226494919463764140) (lf 11677319203))) (node (node (node (lf 92918464454791) (lf 15033172035) (lf 92918464454791) (lf 92918464454791)) (lf 1071953480082833550) (lf 1761367) (lf 3547567)) (node (lf 12013707411) (lf 3825655847) (lf 53332555702301) (lf 3408207)) (node (lf 120409073868939) (lf 1728707) (lf 130857454813382) (lf 95667175669776)) (node (lf 100617059360903) (lf 15906480331) (lf 132507057856689) (lf 15033720928))) (node (node (node (lf 11476885643) (lf 128657222615126) (lf 11476885643) (lf 11476885643)) (lf 97318524526737) (lf 1761493) (lf 3440927)) (node (lf 3691192343) (lf 35737953542169) (lf 123709890863261) (lf 3375457)) (node (lf 19193315342) (lf 1745101) (lf 1925227) (lf 10200834072)) (node (lf 32438747504683) (lf 6510223437) (lf 134706483716307) (lf 117659421818926)))) (node (node (node (node (lf 1335431) (lf 133053121708086) (lf 1335431) (lf 1335431)) (lf 8633913990596238000266) (lf 1080987069898653840) (lf 9298262528114529304756)) (node (node (lf 122891) (lf 16241279077) (lf 122891) (lf 122891)) (lf 32439284441139) (lf 1558296054712582170) (lf 3506479)) (node (lf 1261038683667218452) (lf 16980074653) (lf 15101321425) (lf 3260781)) (node (lf 1368227) (lf 15638012103) (lf 139104396091627) (lf 105563585773596))) (node (node (node (lf 10134560903) (lf 117660629778496) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 8929188018558074372242) (lf 1958111)) (node (lf 7674638247921714299016) (lf 1482805) (lf 1810525) (lf 3506497)) (node (lf 3959644179) (lf 21475369016) (lf 1908965) (lf 3219847)) (node (lf 1876149) (lf 120410282221707) (lf 16175194287) (lf 12482723875))) (node (node (node (lf 900812294652502150) (lf 15704342595) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688749) (lf 1540278906820018198) (lf 3522833)) (node (lf 12013756563) (lf 3691307031) (lf 123709890978005) (lf 3277139)) (node (lf 51129237069837) (lf 696387) (lf 130857454583974) (lf 9664225296)) (node (lf 6715398561535624495238) (lf 14027432077) (lf 1085498367919390896) (lf 15704809578))) (node (node (node (lf 9887797121270329483274) (lf 123159932829786) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 132503030849705) (lf 1761481) (lf 3178789)) (node (lf 3691175943) (lf 1531963) (lf 9298167940976811344076) (lf 3514795)) (node (lf 123705863938201) (lf 1630279) (lf 1630362445917274154) (lf 102264782405656)) (node (lf 58827831894059) (lf 7583965257) (lf 134156727894226) (lf 15369355310)))) (node (node (node (node (lf 1597579) (lf 13087752250) (lf 1597579) (lf 1597579)) (lf 7315234859) (lf 63228026200147) (lf 205616325509174)) (node (node (lf 96216999387271) (lf 131957099724906) (lf 96216999387271) (lf 96216999387271)) (lf 92487031301390908245950482) (lf 122610379350171) (lf 3359031)) (node (lf 10805780631) (lf 16980123821) (lf 15101206689) (lf 3457393)) (node (lf 827433) (lf 1908937) (lf 139104127639725) (lf 119857237147676))) (node (node (node (lf 11208351879) (lf 128655746220096) (lf 11208351879) (lf 11208351879)) (lf 1360113478899384334) (lf 7852433429) (lf 3195139)) (node (lf 1204243) (lf 1482931) (lf 53332555816989) (lf 3195205)) (node (lf 6107389979) (lf 12953452704) (lf 15638225095) (lf 3473789)) (node (lf 30239724199943) (lf 981896882577490058) (lf 1974385) (lf 1597475))) (node (node (node (lf 5033287691) (lf 16241279043) (lf 5033287691) (lf 5033287691)) (lf 62126769446959) (lf 14967038151) (lf 3244315)) (node (lf 46731190542357) (lf 12282380454) (lf 139103053766869) (lf 3539287)) (node (lf 10805813403) (lf 827477) (lf 1974505) (lf 123154966773776)) (node (lf 11879653543) (lf 8707854109071898132620) (lf 7852679267) (lf 16241680498))) (node (node (node (lf 95118293082253) (lf 131956025983066) (lf 95118293082253) (lf 95118293082253)) (lf 106114751766673) (lf 15101239449) (lf 3309861)) (node (lf 100615582834835) (lf 1414162721943142426) (lf 9298167940976408625308) (lf 3309923)) (node (lf 106113677861009) (lf 14430052551) (lf 131407411962027) (lf 117657945423896)) (node (lf 90068884478223274941366282) (lf 7583965201) (lf 133605831098546) (lf 138550143057966)))) (node (node (node (node (lf 1105927) (lf 12483076154) (lf 1105927) (lf 1105927)) (lf 11879686315) (lf 120410953392339) (lf 1711436585663037532)) (node (node (lf 95667109314694) (lf 138554572243056) (lf 95667109314694) (lf 95667109314694)) (lf 133603213615283) (lf 122610245001371) (lf 3391803)) (node (lf 720660063086346376) (lf 864793395117523100) (lf 16309379299) (lf 3277173)) (node (lf 1384611) (lf 6107537483) (lf 132507057627309) (lf 128653330300956))) (node (node (node (lf 13356032135) (lf 14362001475) (lf 13356032135) (lf 13356032135)) (lf 792729753094504590) (lf 1810645) (lf 3326211)) (node (lf 5570224147) (lf 2007221) (lf 68725718605853) (lf 3211591)) (node (lf 102814874558603) (lf 680003) (lf 16040878279) (lf 83572547584016)) (node (lf 11745435815) (lf 6241787981) (lf 1657386792527724592) (lf 14362632278))) (node (node (node (lf 10403029131) (lf 119861129461846) (lf 10403029131) (lf 10403029131)) (lf 35737416572945) (lf 118211661586583) (lf 3490077)) (node (lf 954862087519248530) (lf 100617260679318) (lf 139103053766813) (lf 3490139)) (node (lf 8117288054694580748428) (lf 1745091) (lf 1908905) (lf 131951059927056)) (node (lf 15637815465) (lf 183623811153934) (lf 64329148424243) (lf 102266258800686))) (node (node (node (lf 774704907479523466) (lf 15369764960) (lf 774704907479523466) (lf 774704907479523466)) (lf 132504104607913) (lf 1843353) (lf 3309863)) (node (lf 118209782145171) (lf 12953542837) (lf 123160269373654) (lf 3309929)) (node (lf 864779649611399312) (lf 963880284776317062) (lf 1062978719843958954) (lf 128653061865496)) (node (lf 129205167038635) (lf 123709085556881) (lf 13724904574675183108148) (lf 13087719478))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369420854) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 6862972516324592599178) (lf 132506252353681) (lf 139104664576181)) (node (node (lf 3154255887) (lf 15705350250) (lf 3154255887) (lf 3154255887)) (lf 8855234388183685070992) (lf 51133398212635) (lf 3359023)) (node (lf 1253401) (lf 16980074677) (lf 23623114832) (lf 3506539)) (node (lf 352291) (lf 5436416009) (lf 68726792478765) (lf 95667980976156))) (node (node (node (lf 2617434119) (lf 138550948364346) (lf 2617434119) (lf 2617434119)) (lf 1417357) (lf 133605092909203) (lf 16980549853)) (node (lf 10035389090457605750792) (lf 6863008549520194945170) (lf 999920078253801626) (lf 3375425)) (node (lf 32437539397651) (lf 1135012671294636188) (lf 893029) (lf 3342711)) (node (lf 1876137) (lf 58829979607051) (lf 9298240007367613317292) (lf 11678277678))) (node (node (node (lf 92919001391241) (lf 15033983072) (lf 92919001391241) (lf 92919001391241)) (lf 1071952929991475342) (lf 5839151175) (lf 3383707)) (node (lf 10403111059) (lf 3825655831) (lf 68725987057693) (lf 3457359)) (node (lf 837755303000948874) (lf 1859779) (lf 130857454813350) (lf 100065222246416)) (node (lf 12282355879) (lf 13758980237) (lf 132506789224625) (lf 1335397))) (node (node (node (lf 13624369291) (lf 131955757547606) (lf 13624369291) (lf 13624369291)) (lf 132503030849709) (lf 14430150809) (lf 3473695)) (node (lf 5838675991) (lf 35737953443865) (lf 139103322218653) (lf 3408225)) (node (lf 157231907782670) (lf 1876173) (lf 59930564976683) (lf 10939990040)) (node (lf 58827026571307) (lf 7583965261) (lf 134706483716275) (lf 119858445107246)))) (node (node (node (node (lf 1597575) (lf 138550679928886) (lf 1597575) (lf 1597575)) (lf 8633913991695749628042) (lf 1080987069898621072) (lf 942167)) (node (node (lf 122887) (lf 16242221170) (lf 122887) (lf 122887)) (lf 32439284424723) (lf 1558295504352788506) (lf 3522863)) (node (lf 1261038683667218440) (lf 12953493661) (lf 15101321377) (lf 3285391)) (node (lf 1400995) (lf 1712329) (lf 132507057873101) (lf 10469531676))) (node (node (node (lf 11208302727) (lf 119859653066816) (lf 11208302727) (lf 11208302727)) (lf 26941189349391) (lf 7852433491) (lf 1949918)) (node (lf 7674638256168252850316) (lf 3825639475) (lf 53332555817045) (lf 3522881)) (node (lf 6107127827) (lf 21475369008) (lf 1941733) (lf 3375485)) (node (lf 1026919682631073954) (lf 129206375243915) (lf 1958123) (lf 12483584058))) (node (node (node (lf 1138699) (lf 15705071722) (lf 1138699) (lf 1138699)) (lf 35737416622121) (lf 14967038163) (lf 3277079)) (node (lf 14161240211) (lf 11437233557518980268054) (lf 123709890977997) (lf 3342675)) (node (lf 1279038238836817932) (lf 696393) (lf 130857051930790) (lf 13087408144)) (node (lf 3288670247) (lf 15906611405) (lf 1085498367650955440) (lf 16107044899))) (node (node (node (lf 86321394720907) (lf 14630559834) (lf 86321394720907) (lf 86321394720907)) (lf 106114751783057) (lf 14430052505) (lf 3195173)) (node (lf 5838659591) (lf 172627285393450) (lf 8265136760400524181660) (lf 3539297)) (node (lf 106113677893777) (lf 5839069255) (lf 1630361895557480490) (lf 105563317338136)) (node (lf 58827026554891) (lf 5436416017) (lf 134156727894194) (lf 128654538260526)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (lf 3288702989) (lf 50033618214931) (lf 2007273)) (node (node (lf 79174434898054) (lf 133056611369066) (lf 79174434898054) (lf 79174434898054)) (lf 102816619602099) (lf 121510733439179) (lf 3178809)) (node (lf 10268893321) (lf 16980123805) (lf 1013431976714698912) (lf 3482023)) (node (lf 827437) (lf 1646729) (lf 130307900154029) (lf 123155772080156))) (node (node (node (lf 13355835527) (lf 131954281152576) (lf 13355835527) (lf 13355835527)) (lf 1360112928808026126) (lf 1745107) (lf 3227907)) (node (lf 1812111379) (lf 12148170901) (lf 68725718605909) (lf 3227973)) (node (lf 85232590957988797898440714) (lf 1597507) (lf 15638225063) (lf 3506557)) (node (lf 10846928731713944436742) (lf 1053954476615417994) (lf 1657386792527921232) (lf 1335363))) (node (node (node (lf 2885902347) (lf 16241942642) (lf 2885902347) (lf 2885902347)) (lf 62125695688721) (lf 14967038103) (lf 3277083)) (node (lf 86321931657363) (lf 12282380438) (lf 121510733455517) (lf 3359067)) (node (lf 14832345243) (lf 11953940565911115726914) (lf 16175145161) (lf 9664503824)) (node (lf 11342766217) (lf 5436432455) (lf 7852679251) (lf 16912449571))) (node (node (node (lf 112710479126669) (lf 133055537627226) (lf 112710479126669) (lf 112710479126669)) (lf 132504104607917) (lf 1745049) (lf 3326245)) (node (lf 100615582834823) (lf 12550824107) (lf 15101321435) (lf 3342691)) (node (lf 123705863905425) (lf 118210990497927) (lf 1071986469458690250) (lf 119856968712216)) (node (lf 102816082665643) (lf 62128917192777) (lf 2007157) (lf 102266795671606)))) (node (node (node (node (lf 1006706695) (lf 15369453626) (lf 1006706695) (lf 1006706695)) (lf 1417387) (lf 133605092925651) (lf 208915598835820)) (node (node (lf 1187857) (lf 138554706460786) (lf 1187857) (lf 1187857)) (lf 102816619585683) (lf 120410684874907) (lf 3473723)) (node (lf 1269787) (lf 1135012671697354924) (lf 8929278099347788546210) (lf 3309941)) (node (lf 1417379) (lf 7181279307) (lf 139104127393965) (lf 131951865233436))) (node (node (node (lf 13745036271623) (lf 14362894422) (lf 13745036271623) (lf 13745036271623)) (lf 1071953480082866342) (lf 2007253) (lf 3350935)) (node (lf 3422773267) (lf 1499191) (lf 68725987057749) (lf 3342663)) (node (lf 120407060603019) (lf 811075) (lf 16040878247) (lf 85771570872336)) (node (lf 100616656707719) (lf 7315496973) (lf 1657386792259289136) (lf 14630469667))) (node (node (node (lf 10403045515) (lf 123159664394326) (lf 10403045515) (lf 10403045515)) (lf 62126769446953) (lf 122609976533143) (lf 3522845)) (node (lf 1237015) (lf 35737953558581) (lf 139103322218709) (lf 3539291)) (node (lf 1812127759) (lf 1679561) (lf 16175145161) (lf 133050571571216)) (node (lf 15637749897) (lf 183623811121166) (lf 7718330451) (lf 105564793733166))) (node (node (node (lf 918828892453707914) (lf 128657893703776) (lf 918828892453707914) (lf 918828892453707914)) (lf 132503030800529) (lf 1646745) (lf 3326247)) (node (lf 118209782145159) (lf 12953542829) (lf 1843297) (lf 3342697)) (node (lf 1008894837687255184) (lf 1646665) (lf 1071985919098699946) (lf 131951596797976)) (node (lf 102816082649227) (lf 132505178579089) (lf 16980549875) (lf 117659958689846))))) (node (node (node (node (node (lf 1138823) (lf 128655075131446) (lf 1138823) (lf 1138823)) (lf 8633913991695816810658) (lf 1080987069898653896) (lf 16980549845)) (node (node (lf 139279) (lf 16107044965) (lf 139279) (lf 139279)) (lf 8855301943827363070096) (lf 1558296054712647754) (lf 3408175)) (node (lf 31337759301653) (lf 12550774941) (lf 15101321437) (lf 3539307)) (node (lf 417827) (lf 14027399367) (lf 110016382146554406048989228) (lf 100066027552796))) (node (node (node (lf 4764917767) (lf 12885450816) (lf 4764917767) (lf 4764917767)) (lf 1941677) (lf 133605361344659) (lf 16980484317)) (node (lf 6493974569610265067656) (lf 8929043885775664726162) (lf 990912328639266970) (lf 3408193)) (node (lf 32437539397643) (lf 1581121) (lf 958565) (lf 3449251)) (node (lf 1482925) (lf 99740291233316286277107722) (lf 16175194347) (lf 12214255651))) (node (node (node (lf 110511187435657) (lf 1597541) (lf 110511187435657) (lf 110511187435657)) (lf 1450033) (lf 5839151127) (lf 3293453)) (node (lf 12013723795) (lf 3691405351) (lf 68725718556701) (lf 3490127)) (node (lf 981870491076804746) (lf 598083) (lf 1071984269831225510) (lf 102264245534736)) (node (lf 11745419399) (lf 14832771277) (lf 1085498367919587536) (lf 1876131))) (node (node (node (lf 13624500363) (lf 133055269191766) (lf 13624500363) (lf 13624500363)) (lf 106114751783081) (lf 15101255881) (lf 3490079)) (node (lf 3691175955) (lf 11511056563710617616424) (lf 139103053717661) (lf 3473761)) (node (lf 88521223381137) (lf 1876181) (lf 1630362445917470794) (lf 95667712540696)) (node (lf 58827831877675) (lf 5436448785) (lf 134706483585203) (lf 123156980039726)))) (node (node (node (node (lf 1204363) (lf 105565599039546) (lf 1204363) (lf 1204363)) (lf 1417261) (lf 1728595) (lf 942135)) (node (node (lf 385039) (lf 16912449637) (lf 385039) (lf 385039)) (lf 63225878470707) (lf 122610379350227) (lf 3162419)) (node (lf 10268893333) (lf 16980123829) (lf 15101305041) (lf 3375473)) (node (lf 1466531) (lf 15638077641) (lf 132507057873069) (lf 13087506460))) (node (node (node (lf 13355786375) (lf 123158187999296) (lf 13355786375) (lf 13355786375)) (lf 1360113478899417126) (lf 7852499029) (lf 3162371)) (node (lf 7674638256168252850312) (lf 7852171315) (lf 53332555817037) (lf 3547567)) (node (lf 3959644171) (lf 175926222979120) (lf 2007269) (lf 3391869)) (node (lf 1368103) (lf 129207314768011) (lf 16040943791) (lf 12885426211))) (node (node (node (lf 1006739467) (lf 16107044931) (lf 1006739467) (lf 1006739467)) (lf 62125695688745) (lf 14430134471) (lf 3424537)) (node (lf 14161436819) (lf 100617327796375) (lf 139103322218715) (lf 3359063)) (node (lf 1279072873654468628) (lf 827465) (lf 1908841) (lf 117657408552976)) (node (lf 7046766631) (lf 14832738445) (lf 1085497268139327664) (lf 16107462768))) (node (node (node (lf 112709673787531) (lf 15369715802) (lf 112709673787531) (lf 112709673787531)) (lf 132504104607919) (lf 1761433) (lf 3227941)) (node (lf 5838921751) (lf 172627285393434) (lf 9298167940976811344028) (lf 3162467)) (node (lf 123705863938193) (lf 5839052807) (lf 131407546245323) (lf 10201096216)) (node (lf 58827831861259) (lf 7584096337) (lf 134156727763122) (lf 131953073193006)))) (node (node (node (node (lf 1597587) (lf 119859250413626) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 63228026183699) (lf 1999080)) (node (node (lf 95667176464522) (lf 138554169589866) (lf 95667176464522) (lf 95667176464522)) (lf 100617462112403) (lf 122610245066955) (lf 3211577)) (node (lf 10268876937) (lf 16980025501) (lf 1859683) (lf 3506545)) (node (lf 827445) (lf 15638012041) (lf 139104396091597) (lf 10469810204))) (node (node (node (lf 11208417415) (lf 133053792796736) (lf 11208417415) (lf 11208417415)) (lf 97318524510375) (lf 14832804051) (lf 3260675)) (node (lf 1812127763) (lf 16443154611) (lf 51133398294557) (lf 3293509)) (node (lf 102814874558611) (lf 581699) (lf 16040927399) (lf 3539325)) (node (lf 100617059377319) (lf 1053962173196812426) (lf 1657386792527921200) (lf 1597603))) (node (node (node (lf 5033385995) (lf 16912449603) (lf 5033385995) (lf 5033385995)) (lf 35737416605713) (lf 14430036119) (lf 3375389)) (node (lf 99516339658901) (lf 100617260679318) (lf 139103053766861) (lf 3391835)) (node (lf 14832378013) (lf 1646787) (lf 16175145129) (lf 15369109520)) (node (lf 15637749927) (lf 5436432399) (lf 7852679219) (lf 16912769148))) (node (node (node (lf 112711552868493) (lf 138553095848026) (lf 112711552868493) (lf 112711552868493)) (lf 132503030833297) (lf 1843401) (lf 3162407)) (node (lf 118207768879239) (lf 12550824091) (lf 15101321431) (lf 3178857)) (node (lf 123708011454617) (lf 13490512007) (lf 1071986469458690218) (lf 123155503644696)) (node (lf 96218878664843) (lf 62128917192721) (lf 68727329415253) (lf 105565330604086)))) (node (node (node (node (lf 1543626759) (lf 128655343566906) (lf 1543626759) (lf 1543626759)) (lf 15906218155) (lf 133605361361107) (lf 208915598835804)) (node (lf 44531361898509) (lf 133603213631667) (lf 999920078253867210) (lf 3506491)) (node (lf 1946378251) (lf 1135012671697354908) (lf 1876069) (lf 3342709)) (node (lf 1482915) (lf 7181393995) (lf 9298240007368016167084) (lf 133051376877596))) (node (node (node (lf 40133852274697) (lf 14630469699) (lf 40133852274697) (lf 40133852274697)) (lf 8781442908838841073806) (lf 1745045) (lf 3482023)) (node (lf 5570256915) (lf 3825655859) (lf 53332555767837) (lf 3342667)) (node (lf 120409073885339) (lf 1630403) (lf 15235342503) (lf 9663963152)) (node (lf 12282306727) (lf 14027432139) (lf 132507192107217) (lf 14631067738))) (node (node (node (lf 11476787339) (lf 14362124374) (lf 11476787339) (lf 11476787339)) (lf 62126769446929) (lf 999917328870719638) (lf 3359007)) (node (lf 1677910035) (lf 35737953558569) (lf 123709890928797) (lf 3244381)) (node (lf 19193348118) (lf 1745097) (lf 16175145129) (lf 138548129792016)) (node (lf 1044931881915957384) (lf 183623408467982) (lf 7718330419) (lf 11677491246))) (node (node (node (lf 1171471) (lf 131956428636256) (lf 1171471) (lf 1171471)) (lf 132504104607889) (lf 1008923978503880856) (lf 3162411)) (node (lf 819738705199775878) (lf 12953542813) (lf 193520556802128) (lf 3359083)) (node (lf 1008911880453062808) (lf 5436416071) (lf 1941613) (lf 133051108442136)) (node (lf 129205167055019) (lf 132506252353737) (lf 16443662549) (lf 119858981978166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x227e3a982550fcd 0x228612a825f0fb9 0x22843a182530e91 0x22961f783d89147) (w 0x197a453c38d06d1 0x22ae35288a98e72 0x57a456c7390d49 0x190c35648af8266)) (q (w 0xcbc32086aa8d5b 0x4cc40c48b18cce 0x22d628d85429167 0x1a12236c46d06d1) (w 0x22a437148b78e72 0x1a6245dc1631173 0x22b434246998e72 0x22f6210849e8d0b))) (q (q (w 0x1c3a45fc3bf114d 0xf4c1b448c18e72 0x19a632186689187 0x912324c6eb0c91) (w 0x70c16c48c583fe 0x1c3a464c0f5118f 0x94c19748cb916e 0x21cc259879c919b)) (q (w 0x1a2438a8664919f 0x234e06e82d491a3 0x23561a083450ae9 0x202246bc13302c1) (w 0x7ac11848d9837e 0x63c151801891b7 0x1a3e394868e91bb 0x237e0cc82930cd6)))) (q (q (q (w 0x21cc2d582650b91 0x15e2470c57f0b02 0x582471c24100c2 0x38c0b148e591a2) (w 0x23a634c86a491cf 0x20b441784cf1071 0x23b62c585c691d7 0x128c28a8435117d)) (q (w 0x1ad2477c4f5094a 0x13241aa86df0e42 0x1ad60e285448993 0x58a36fc5fd0bdd) (w 0x2092478c32d1156 0x203a479c83905fe 0x23ce47983150616 0x23d639787310dc9))) (q (q (w 0x23de41e87bb0031 0x1ba247cc6450e59 0x23f635588fb8dd6 0x240619688ff8a06) (w 0xcca362c7150d89 0x1bac363490384f6 0x197a482c68b0d8f 0x22e4281465f91f2)) (q (w 0x1cbc39886a691f3 0x242639c86d4920f 0x190434f490b8dc6 0x243e398869a921b) (w 0x243436d49118cc2 0x21043df8018921b 0x244e484872c8f7f 0x24563eb88590031))))) (q (q (q (q (w 0x1ec641487b10031 0x1f0e3e188450031 0x1eb640987ad0031 0x19d41aa863d0d71) (w 0x138426e8368922f 0x1196232846c89bb 0xcb2236c1c50479 0x18fc344491991fa)) (q (w 0x1aa448dc2330d13 0x6a40d5831a923b 0x4c00b8144923f 0xda43e380189243) (w 0xd041a1849e8f8f 0x1a4e39c86929247 0x18a2492c28905dd 0x1b42493c52d0a5e))) (q (q (w 0x1ce436746d18e4e 0x16f432187188d9f 0x24ae30887f69253 0x1ea400c492d9056) (w 0x190c34647a98ff6 0x24c6308880c925f 0xda2499c1c505b5 0x1b3c371493589ae)) (q (w 0x24de398872e8d9f 0x19b249cc6410ccd 0x1a5e0cc86970e56 0x1a2a49dc2610359) (w 0x190633382330c82 0x199e43087bb0359 0x6b23ddc6b106a9 0x19d23ebc8910fae)))) (q (q (q (w 0x24ea31ec1990c7a 0x165c2e3467584ce 0xcfc1a1845e9277 0x24fe0ff8578927b) (w 0x2506415860d106d 0x21744a1c6111001 0x251e2fe85ec928b 0xcb24a4c51b0aed)) (q (w 0x714121491d923a 0x253639c86c09297 0x25461ee894f8dc6 0x17ca4a9c7310dad) (w 0x154c44d49558a36 0x2566362866492af 0x154c432495b87ba 0x62c0c782d292bb))) (q (q (w 0x258615982d292bf 0x19d64af81c50cea 0x257e0e285b10a95 0x15324b1c1c50489) (w 0x58a4b2c33f068a 0x1a5c17448b19162 0x1e943f0801885d3 0x36e15a80da8d2f)) (q (w 0x21aa15ac4d902b5 0x17aa4b3c7950246 0x9024b4c5290a5e 0x23440b1496b83fa) (w 0x99c121496d8466 0x14bc30b496f836e 0xa7416a49718a56 0xe4c2e6497381e6)))))) (q (q (q (q (q (w 0x18fc3894975871a 0x220c25d886a92ef 0x89c2bc49798f2a 0x1ce437f497b843a) (w 0x25fe0f582f092fb 0x1cb24c0c251065d 0x172c44c498392fa 0x14b42d1498587c2)) (q (w 0x262647482ee930f 0x19ac4c5c7290c5d 0x7b44c6c199000a 0x7ac11a498f83ca) (w 0x264e1ca80489323 0x1a1611886850659 0x12168c28905a1 0x15a2317c6310c5e))) (q (q (w 0x1c42318c6450dfe 0x17d430e4645926e 0x265610d820a8dff 0x1a6e34d87310d0d) (w 0x1a82474c8e905e1 0x1a6439646438c86 0x18c032857c8d43 0x17c030857c932f)) (q (w 0x1b0646086c09333 0x18fe389863f0d51 0x24d2389c58b0c51 0x24d624f88c189a6) (w 0x1c0a4cdc1410945 0x1c5634e87038e2a 0x9024cec2bb0c51 0xbba4cfc21d0442)))) (q (q (q (w 0x7ac2b549a1851e 0x1c5638a82f09347 0x10aa380c7310e01 0x232c11849a58872) (w 0xd041a184a89197 0x26a62e68834934f 0x26ae3f782510eb5 0x26aa4d6c22b04a6)) (q (w 0x160431049ab9146 0x26c621084a8935f 0xda24d9c5810b75 0xec22f49b5899a) (w 0x10ec1b449b7806e 0x26ee0d382869373 0x26f6230846706d1 0xda24dfc2210635))) (q (q (w 0x7ac40749c188ee 0x2716159831a9387 0x1a324dac4cb1369 0x1d9400c468d9252) (w 0x262c35847658ee2 0xf4494c355000a 0x43406980d1007e 0xa344c6403d8216)) (q (w 0x66c00c403f8516 0xa361ff83688337 0xb6a4c5c5170bd9 0x153c30b49c7853e) (w 0x272e14f82f89393 0xcca48bc9170331 0x16b443149cd8442 0x274621e8628939f))))) (q (q (q (q (w 0x16fe1fc85bf06d2 0x185c4e681db0509 0xe241bd49d38666 0x275e48c850093ab) (w 0x13be277836309e1 0x1c5a278c3f70a09 0xa7c16a49d98dd6 0x277622085ea93b7)) (q (w 0x117a4efc41f0946 0x16b44a449e18712 0x278e13682409293 0x57c4f2c8b90a01) (w 0x127c08e84ab13cf 0x12a41e084a293d3 0x27b6072815e93d7 0x19824f7c29f0be5))) (q (q (w 0x24440b049f18e62 0x14524fac2ef13e7 0x24a24fbc17907f6 0x152a1cdc39b0742) (w 0x17aa1d0c38f070e 0x244417849f98a36 0x27f609089ed13f7 0xed24ffc2270c51)) (q (w 0x2806251849f00ca 0x17222d1c3cd0b45 0x253c27f4a0384f6 0xfbc503c3db140b) (w 0x282e2c085669413 0x18ac506c5530b99 0x1b5e4f886d6941f 0x27c6099848b115e)))) (q (q (q (w 0x104620a84111251 0x105623c847306d1 0xa324e0c4711381 0x48c245428d87f2) (w 0x88c2d14a11873e 0xda22d1c5cd0b8e 0x284e4ba85c90b36 0x58450ac8b90a09)) (q (w 0x286604383f1142f 0xeca50dc12102bd 0x28761a083690836 0x2c405680290095) (w 0x287e258848a8053 0x1224510c90b0a01 0x1ba64ec86e89447 0x16ea4ecc29f0bd9))) (q (q (w 0xfbc2814a2587de 0x14144a783d8944f 0xf6c4ac81629453 0x28b650a815e9457) (w 0x1512517c3ef0b69 0x1fba518c1bf0aae 0x17fc2f54a3387de 0x28de1858784946b)) (q (w 0xd5251cc1bd05b1 0xec2a246b98d72 0x28f628d8a349477 0x188251fc5e505a5) (w 0xf842814907920e 0x290e10188dc9483 0x2916152800f0409 0xcaa45cc8b902bd))))))) (q (q (q (q (q (q (w 0x29263768a478d5a 0x1ba427f4a4b8a02 0xfbc527c5b5149b 0x6fc5218a4494a3) (w 0x156c2a185450076 0x17cc2be82b7035a 0x165428d85ad0bd6 0x1e9451e83690786)) (q (w 0x140a51ec7e10fd6 0x3bc0af4a439216 0x1bbc39486b0948b 0x169c31646b186aa) (w 0x295606482d494a7 0x15f252bc5ad0c59 0x16540078a59840a 0x296e1b484290786))) (q (q (w 0x11642a1854f14a1 0x296c06489da88b3 0x10d42d6851b0852 0x296e3f186110fb2) (w 0x1e9424084b108b2 0x28f42bf87e10fd6 0x151222cc5ad0a36 0x17b252ec55b037e)) (q (w 0x6b452fc6010532 0x18442ca87d914ba 0x108420f87e306d2 0x28f43f087eb0f4a) (w 0xda22cac5ad0a36 0x298e2c88a61886a 0x28f42ca84f714b5 0x296e3d287eb0fc2)))) (q (q (q (w 0x1fcc52d84590fcd 0x295c2ca87e514c6 0x1fbc51e87e10fd6 0x16563718a2688b3) (w 0x289a39cc6d50e72 0x1cbe39787310dca 0x296e2da86450c35 0x150c2a2803b06f5)) (q (w 0x29661d98a5894c7 0x1c1bd81cb0a99 0x6b414c829b14b2 0x16b428d8a630aae) (w 0x107c20e84390bda 0x11642c7858d06d2 0x28f43f087eb0f4a 0x17f431444598a36))) (q (q (w 0x296609982f2947b 0x29961d484cd093d 0xfcc28a816f0e85 0xa642f74a6787c2) (w 0x4cc2454a698c02 0x1ade35b835494d7 0x29b61f88087140d 0x4cc0918a370fb5)) (q (w 0x29be4a88504946f 0x12a236dc6eb0db5 0x22b436a4a718286 0x134c31446d58656) (w 0x15d403383b2915b 0x18a43f94a738aee 0x81253ac4ab0962 0x17cc03382f5043a))))) (q (q (q (q (w 0x146c2ba87a51292 0x171a3d2c5ad08b2 0x21c0b04a778aa6 0xb5401b82d294f3) (w 0x21c4ad816094f7 0x29f6043874292b7 0xaa2061c0c301b5 0x62c0e540db831e)) (q (w 0xaa61a184288397 0x1472214c52f0c15 0xcfc1bd451d8322 0xa9e0c782a686f7) (w 0x81a102c18d0409 0x6341054207831a 0x8260c682088417 0x10aa1d9c3410765))) (q (q (w 0x63c152442b8686 0x8360c6820c854b 0xed22d0c52d0b41 0xd041d843b58682) (w 0xede1a083b68763 0x1692305c341117d 0x14b42cf45a58a5a 0x22fe27c89b08b3f)) (q (w 0x26924d5c3271355 0x6344ca49a58686 0x26c619f89d4932b 0xdc20f9c18503e5) (w 0xce41d34371866e 0x15462918550874f 0xa4a2fdc5270bf5 0x14942c44293830e)))) (q (q (q (w 0x161e29285868b13 0x7c220cc33b0831 0x60c0da41f1830a 0x6260c48518836b) (w 0x237a28cc0f51471 0x6144c748df830e 0xe6e19c839a931f 0x10422dfc50f0b7d)) (q (w 0x18e400244118676 0x18ee31d80048c73 0x12319c6330009 0x18dc00246358c6a) (w 0x18de3358198800b 0x662335c66d0331 0x19c40cc466d8cde 0x66633981988cdf))) (q (q (w 0x184a1aac6b306a9 0x1c9430946718e46 0x196639886588c27 0x1942327c7270c9d) (w 0x1bac32d46518dd6 0x192e357864a8cb7 0x1bba32ec6af0cb9 0x1ca433b46738e52)) (q (w 0x19fe394867e8cef 0x19aa319c72b0c65 0x1cac1aa466b8e56 0x18d6390863486ab) (w 0x1bc2336c7210cd9 0x1c3438546af8e1a 0x1638680048d67 0x191a337c70d0cdd)))))) (q (q (q (q (q (w 0x1b8431c46478dc2 0x1ade37086b68c73 0x1a4233ec6a30cf9 0x1a8c31d46918d46) (w 0x62e0c580188c77 0x620cfc19f0031 0x63400c41918322 0x63e0c78018831b)) (q (w 0x620cec19d0031 0x1f1400c46a38f6a 0x1bae3e980188dc3 0x62377c7cf0031) (w 0x1f2c00c46f18f06 0x663a080188e17 0x6b2005c00b0359 0x540d640118022))) (q (q (w 0x6b63db81ac802b 0x626290833d0311 0x64228ec5290a39 0xcd43514191868a) (w 0x1a8e42386e08a43 0x1baa0d6c8490359 0x214437746e190aa 0x1bbe3c786f08dd7)) (q (w 0x62378c84d0e15 0xffc2df40198e9a 0x75c16a81ca87ff 0x324067837b0a9a) (w 0xecc1b182a90012 0x295c27b84f514c6 0x25242d6857500ce 0x1f8422c87a50a36)))) (q (q (q (w 0x1c2e48782ee8b7f 0x1872386c669115d 0x63a390c2ef0d42 0x1232391c0110016) (w 0xe7c4f84725873e 0x1ca610e82088e4f 0x3c066872b85f2 0xcb431f85ba8e63)) (q (w 0x1e0e36b81608e83 0x286c3c2816f14f9 0x19823dac0e502c6 0x10dc4ee470b8e16) (w 0x17b421c85f28f6f 0x1f164ac81608873 0x16a431647cb87be 0x261a3e9c7ef0f9f))) (q (q (w 0x21262e385cd0446 0x16824eac6d70919 0x3a431d49dd844e 0x24a251cc16301da) (w 0xcb253ec36f06da 0x12ec5084a7f8c7e 0x1fac3f089c09503 0xfcc4bb85ba9507)) (q (w 0x241e483832c950b 0x2844484872d0c41 0x3241544a878976 0x168e2a985a29513) (w 0xb62545c0cf0551 0x18ec37a4a8d8392 0x22c06f8a8f8312 0x5840af8a0b011a))))) (q (q (q (q (w 0x1b7436c86690e06 0xe7c25d81231422 0xfec0b785149523 0x21c5154a9389c6) (w 0x138c5338a930e86 0x1f8c0728a910f0a 0x1f7c23d84690ece 0xe7c3f785d10f46)) (q (w 0x28ae2df8a830fda 0x22c04683eb0821 0x1c440b2848d0b76 0x1c1438086690db6) (w 0xaa42f544118e0e 0x297430a8a67802a 0x1044505851714c6 0x1f6c09986110fb2))) (q (q (w 0x91c11082ff061a 0x1fa43f587e10666 0x143424083b90f46 0x16045438785073e) (w 0x1d9c07287ed0fde 0x2a0c1b1862b08f6 0x28ac27b87e30b7e 0x2a46123832c8823)) (q (w 0x21c3a18075015a 0x1ab4334816300fe 0x18542f64a9581ca 0x1c1c505851714c6) (w 0x1f8c3f0829f152a 0x79c0e888de952b 0xcb419580c1055e 0xbbc178848d0c3a)))) (q (q (q (w 0x243c4a989370d4a 0x4cc45786611152 0x18443ec8a950fb6 0x1d9c07284110fba) (w 0xe7c543878508f6 0x13dc285850d0fc6 0x1fbc2c08a2b0c56 0x1fb454185d10fd2)) (q (w 0x27cc17840c18b7e 0x27ce3e780c08823 0x4400a800b0d2d 0x2a1e20785ee9457) (w 0x19a40b14a958512 0x159c0438707152f 0x15fc28b874301ca 0x171c531827f0ece))) (q (q (w 0x1f842a98a0f08f6 0x2a0c1fc839f0fc6 0x3042d489f309ee 0xcb254cc5bf0fda) (w 0x159c3838a9b8d5a 0x298c123857f0a2e 0x1f742a98a0f0b8e 0x27cc27b839f1532)) (q (w 0x1f8406085a907f2 0x3062df87ed1506 0x185c298855b14cd 0x27ce2fe830f0c5a) (w 0xbbc0a680d111bd 0x15a41d281f100d6 0x191c3c281890ace 0x6640b786730cfe)))))))) (q (q (q (q (q (q (q (w 0x228412c82e30c6e 0xcac30881d11146 0x243c38086a5065a 0x57c33088a90cb2) (w 0x1e8c3f480e5146e 0x11ec3b389f30fba 0xf242ce87ef0a2a 0x1f8c51e857f0b2e)) (q (w 0xee41b185d10fd6 0x13842df87ed0902 0x1ae54180c10fe6 0x21c068c7c507b5) (w 0x21c1f980d0874b 0x1ae234806a8c8f 0x262a33fc12313d9 0x1c0417785670512))) (q (q (w 0x1f6c4f68661121e 0x91c01447c58602 0x1a9430b832d0ab6 0x27b432388a90e86) (w 0x11ec3b387c50fba 0x1fb41cf84f70fc6 0xf241e8857f0b7e 0x1fbc03585fd146e)) (q (w 0x2a0c2708a3d0b2e 0x1ac28680c10fe6 0x185c29a82d280d7 0x138614482d48183) (w 0x17342bf8247120d 0x1a5a3e2c5530b8e 0xa7c0a182d30392 0x3ec07e86969143)))) (q (q (q (w 0x179c0e982d2920f 0xccc4e689d3050a 0x127c30887d90a26 0x13344fb83bf07f2) (w 0x1bfc30b451389ea 0x16042da898b8a9e 0x18b42d487ef07e6 0x1984332893712ee)) (q (w 0x1d9c072808702c6 0x1d0c289851502ee 0x1fb426684f513ee 0x274e08e89ec8a27) (w 0x19a44e9847b0ecd 0x26ac2c085bb0e32 0xefc1fc84a50fde 0x13d43f683e107f6))) (q (q (w 0x245a4e9c7f3099a 0x188430e81e7085e 0x22843ed836d05e2 0x4743d187df0fd2) (w 0x112c19582e305ca 0x243c49b86d10d4a 0x27b433086631152 0x103c213811d01ca)) (q (w 0x17aa450c49f094a 0x282c28b861d0bea 0x27b43308701126e 0x160427a89eb023a) (w 0x1ca44e549f38fe6 0x19cc21787ba8e53 0x6241b686210c3a 0x24dc3688a0b0896))))) (q (q (q (q (w 0x1ed433086630e02 0x16041dc87df0fd2 0x1ca43ed436d81ca 0x27cc207849d06da) (w 0x1f6445083990756 0x17443f785810c22 0x14543f983b90fda 0x1d9c3e784f5099a)) (q (w 0x144c3ee89d308f6 0x421b6c7f309ea 0xc0430b81450ab6 0x159a0a9c153061e) (w 0x19cc2da818907aa 0x96430b86370a9e 0xcac19682e305ca 0x1b444bb86a50896))) (q (q (w 0x198c33288a90e02 0x1f7407289ed0cc2 0x47423d876702a6 0x129428a840f084e) (w 0xf242ce87ef093e 0x17f42bf85970786 0x11a43f1836d147a 0x1ac3f284f5099a)) (q (w 0x17443d187e90fd6 0x1ae54185bf0fda 0x187a0a9c37908bd 0x105c1cd436d926e) (w 0xf561b583d88737 0x169224ec60d0fc5 0x144e2be84cd843e 0x1676314857f0b69)))) (q (q (q (w 0x234a2dfc0330315 0x48453c46738512 0xccc11082848da3 0x1d9e2c085b48e53) (w 0x181c3dac9dd0c51 0xe6408e84a49143 0x27761cc849e93a7 0x27ce09184bb0911)) (q (w 0x1622533c03508bd 0x28aa2c4c5670426 0x8c1b84a2b8fd6 0xfbc1ed88a51507) (w 0x2a7604689289533 0x144011863b0d79 0x22941ed8a99082e 0x2a661f784870916))) (q (q (w 0x139e27384e906d1 0x121a54fca370915 0x16b420785750732 0xf62550c7a50a36) (w 0xb62541c3db1506 0x2a9607c8aa3837e 0x2a7a4e8c43b13a1 0x2a7e27f86e31212)) (q (w 0x12222c3c7090b0d 0xe3c2e44709881e 0x7242a64aa78b96 0x16b445a4aa986f2) (w 0x2aae13f85cc916b 0x14401180bf151d 0xf6c24584870ace 0x2534484897d07b2)))))) (q (q (q (q (q (w 0x2a3e1cf84ff0dc6 0x1aec20c834d1505 0x2fc00286330d96 0x122c24380510046) (w 0x253448483d907b6 0x15d205fc4ff0dc6 0x2a0e2d6834d8a36 0x1076301841d0bd5)) (q (w 0xf64029801f0c75 0xea42ba401f87ba 0x4f434b4aad8b1a 0x13e424f84a50846) (w 0x2ac613f8332955f 0x54a476c5a711d9 0x18f437e4ab381fa 0x2ad647a85008dfb))) (q (q (w 0x13e43e74ab78c3e 0x2aee10e82049573 0x2af60a183af094d 0x151255fc5f50bd9) (w 0x822560c54d0716 0x57a561c2f90612 0x29ca562c0dd0cd2 0x29ce28d834d0782)) (q (w 0x23b2563c8f902bd 0x10aa564c38d0726 0x1452565c4a5019a 0xdac2a14acd851a) (w 0x33c3984acf8a9e 0x15d40fd85a48e63 0x11845664ad18afa 0x1554424446189ee)))) (q (q (q (w 0x12922aac35d0b52 0xa7c1694ad3876a 0x2afe28b8abe95ab 0x1c7a56bc95907b5) (w 0x13541b44ad98c7a 0xf342664adb89b2 0x185a266c5750afa 0x24dc30f8add8bea)) (q (w 0x1f141f085030dca 0x19b434081f28f8b 0x1a062a987c483e7 0x1f161ed86c10b75) (w 0x131428188f50c41 0x2b8601d81ca95bf 0x1f4a571c5970c51 0x2b842a14ae587de))) (q (q (w 0x16a42d14ae18a8a 0xfbc573c7ef0b47 0x26ba574c7eb07c2 0x2bae28186e5126e) (w 0x15741b44aed8956 0x11ac23183688abb 0x150c1c48a6295df 0x11f423a836895e3)) (q (w 0x295c27c849c95e7 0x2a7257ac7e50fe2 0xf1c4534a9d8116 0x16342e348a78876) (w 0x2b2e565849e95ef 0x108c57cc1390945 0x13e455783ab0d2e 0x154c55c8af0955f))))) (q (q (q (q (w 0x2ae63f0851d0b52 0xdac22789dd1451 0x2b7430d49dd89f2 0x7245578785098a) (w 0x2bbc2a789dd0a92 0x24dc3f187d90b6a 0x1b94306860f12ee 0x1fac3f085050dce)) (q (w 0x1fbc2c083ef0fe6 0x1f8428e87f11572 0x1f9c3f287f30fda 0xa444c64ab995ea) (w 0x58417782ad011a 0x1ab433486430656 0x165c30585c68523 0x13e45778463093e))) (q (q (w 0x154c2a18af1089e 0xfbc2824add8b52 0x153c30a859c95f7 0x2bf630486168b3b) (w 0xcb412e81ef0521 0x1f743ed812105e2 0x28ac10783130612 0x6fc557878515fa)) (q (w 0x27742ce85490392 0x183c3f187d915de 0x1ab432189770c1a 0xfbc57d86ed0dce) (w 0x1fac3f08add0fde 0x2ae43d187df0fd2 0x14743f387e50fe2 0xa4657a87ed0fc2)))) (q (q (q (w 0x1fb45748aed15cd 0x1f843f588a70fe6 0x183457787e28fd3 0x2bd414887e909ae) (w 0x1f943f887eb0fc2 0x153c2a142918fce 0x1276234849c8fd3 0x10a2148c7f10522)) (q (w 0x29fc2de4aaf8576 0x2b7627b8a569573 0x1c3c2e9897d1415 0xfbc2c085b514b6) (w 0x1fc42a785530fde 0xa4425887ed073e 0xc5c18c8a2a94b7 0x2ba609981f095cf))) (q (q (w 0x171c2a183e107a9 0x104c1cd43d58b52 0x104e2ea861e8737 0x24dc3718909090e) (w 0xfbc576c4ff0dca 0x14d416c4af58962 0x295c22a857515ff 0x293c2bf8af50732)) (q (w 0x154c2d687ef07de 0xa44258854f14b6 0x18343f1860f0fb2 0x12c45764a5b8fe2) (w 0x2bd612389d695db 0x16a455587dd0b9a 0xfbc1f887ef0e86 0x2bb43f84b0187c2))))))) (q (q (q (q (q (q (w 0xe7c52b87ec95db 0x6fc14a8a2a9607 0x7ec48382d905aa 0x15fc31049078406) (w 0x4cc3ed89070af2 0x104c24447db8b5a 0xe641cf87ed0fb6 0x1b94484893715da)) (q (w 0x296c58084ff0dc6 0x183430787e30fb2 0x104e3f882910962 0x18e42b6868315d1) (w 0x8c02884170bba 0x25f41ec848b090e 0x160c371894d1212 0x1f7c5048a4f09fe))) (q (q (w 0x1e12011c3ef0f46 0x8c20bc4b315ce 0x156c3f78a570fda 0x1fcc148854f0aa6) (w 0x160e3f887e70826 0x24241ec83811531 0x13fc01186e3129a 0x8e30687a30fbe)) (q (w 0x6fc2a4836b1451 0x1776259878515ce 0x1fbc4a6859707a9 0x177427f80230dc6) (w 0x1f8c577860f0fb2 0x8e3f087eb0c1a 0xfbc3f785a91275 0x1fb428e802307c2)))) (q (q (q (w 0x1fcc148858314ae 0x1f8c57787e70826 0x1f843f587f10c1a 0x16742558a9e8047) (w 0xfbc28286e712ee 0x1e121eac5530fde 0x122a2c1c4b30632 0x160c28085dd9216)) (q (w 0x152c0df8a2b146e 0x18ac22983d515fa 0x104c3f982910046 0x1f8c30787d90fce) (w 0x2c0c011c7f10c1a 0x25ec51543d58522 0x2bfc57e854b037e 0x15d41ea845308aa))) (q (q (w 0xe7c3f685ad0b22 0x1f6457780230732 0x1f84306860f0fc6 0x1fcc14887f10fd6) (w 0x26c2011c7e70826 0xa3457b42918072 0x1fc424e802287ab 0x2a8439c87ee8047)) (q (w 0x12c4209c4590aa6 0xea4541449d8726 0x10d41b4849d0fca 0x1f841c987a508b2) (w 0x113c3d2449d8fd6 0x146c2d6838915e2 0x12742c1c7e1116a 0xf842e5449d8046))))) (q (q (q (q (w 0x1e9621385f28e73 0x12763f3849d0fe5 0xe4c22c8a750825 0x104e3f385fd0b06) (w 0x11642c1c8c11479 0x22d222cc7eb0fc2 0x11643edc3890726 0x8c24e84130fca)) (q (w 0x2fc2a98a328827 0x293a22cc7a30fbe 0x1fba24ec3ef0b02 0x12762a7849d0aa6) (w 0x185a483c4b10fda 0x9f4515893b8c02 0x1d0c2d485cd04ee 0xf841f783f10fde))) (q (q (w 0x17443d187df017e 0x1fb41cf84430046 0x2a3a05fc9070962 0x1d0e25883ef0b02) (w 0x1f3a483c38d0aa9 0x1d0c3f7848109f6 0x1f7c3d185d10fda 0x104c3f980bf0046)) (q (w 0x156c20b40bf8fce 0x1744221861708b2 0x8c2fe87ed073e 0x2294222848688b3) (w 0x13fc371894d1212 0x156c3f7841707de 0x11643f186170aa6 0x1f9c01180bf0bfa)))) (q (q (q (w 0x2fe20987ed073e 0x57a20bc3ef15d5 0xf0c24f445981c6 0x105c3e94743879a) (w 0x28f23d1c4f90fda 0x1e8c3f987d389ae 0x108427c8aef0e86 0x1e8e01187eb0fc2)) (q (w 0x91c13a89d70fb9 0xb4c0df8a2b1426 0x185c2ff86010bca 0x105c3f785a915e2) (w 0x1f6401187eb0fc2 0x1f8c3f9849d0c22 0x1fb405f87e50f46 0x293a24ec7e70826))) (q (q (w 0x1fbc51e83ef0afe 0x153c1c985531182 0x17f430b87eb0fc2 0x2fc3f287e7093a) (w 0x37422f449d8046 0x128c08e89dd145a 0x108427c8ae509f2 0x1ac635881888f47)) (q (w 0x1a5c4eec0f51519 0x28de47d85049467 0x296e2da8a4f8e2e 0x1f9c53ac3ef0a9e) (w 0x1fb620987ed0b02 0x4f409c8a3308fd 0x1f8450084a306ba 0xed42534a338bfe)))))) (q (q (q (q (q (w 0x4041ae800f0272 0x4f40ad4a8f88fe 0x44c1b4869700f2 0x2a3c23e80f3021e) (w 0xb4c0df81c91456 0x18ac57885e505aa 0x29a430b85ff1466 0x18443ec87eb0fc2)) (q (w 0x13143c287a30fc6 0x2fc3f2849d0956 0x1fb43f380230826 0xda423e810080f3) (w 0x1a5c09e84a50756 0x18ac16a82d30392 0x185c2f185e715e2 0x1f8403c8435084e))) (q (q (w 0x1f8c30887d90fd6 0x12ac26287850f46 0x8c05f87e5093a 0x284a03cc7ed0fce) (w 0xb4c0df8a2b0442 0x29a430b85ff0bca 0x2bc430887d90fd6 0x1e43f785530b52)) (q (w 0x127425587a30fc6 0x8c3f380bf0fca 0x185a209c7f30fc2 0x16a457884130bc6) (w 0x1e8c03c87ef0aa6 0x1f9c01187e10fe6 0x127425580bf0fca 0x13e43a18aee80f3)))) (q (q (q (w 0x293c2ce40bf8842 0x185c2a987ef07de 0x127425580790bfa 0x1d9a03cc0230fce) (w 0xa6c2f7441387de 0x2fc3e9449d8c02 0x2a2c2f640bf95de 0x11dc035459d8bd6)) (q (w 0x3fa011c02300f2 0x16341b4406b800e 0x1d9e2cb8af280f3 0xda23c2c21f0409) (w 0x47c51c47a39142 0x1ba42dd411f82c2 0x1f8656d84a48fa7 0x58a3f3c13302c9))) (q (q (w 0x97431e47eb81ba 0x3bc0b147ed84b2 0x1fce15688de8fdf 0x1c7635b871d0bf5) (w 0x152a450c3c11371 0x2b642fd4a2b8a9e 0x109c0a084a89467 0x2a3e1e185c69517)) (q (w 0x162c56489d106d1 0x2a6615982a493a3 0x280a547ca8f1091 0x109c57c4a038aae) (w 0x2a860f7898c953f 0x16f2564c55b0c2d 0xfdc2788ad98dd2 0x243648682f095cb))))) (q (q (q (q (w 0xb4a573c0e502c5 0x38c4f84ae98512 0x2bae453862893e3 0x2bb628a847709b9) (w 0x171a57bc7831501 0x2be62cb86290c2a 0x185c57fc43d0851 0xfdc3e984f09603)) (q (w 0x1f4e2628ab687ef 0x16f256ccad90a09 0x7842b44b0387de 0xdc064818a960b) (w 0x2c2625889d6960f 0x292a585c6ed0a09 0x13144eb4a4b898a 0x1a944a683dc961b))) (q (q (w 0x12c44804b0f86d6 0x2c4e28d857c9623 0x122a58ac1e10481 0x18fc4d94b17873e) (w 0x4ac097863a9633 0xcac158861e9637 0x9241268636963b 0x23a6474832c963f)) (q (w 0x662590c2e30655 0xbe20ccc249049a 0x443d44b238566 0x1d12592c805002a) (w 0x12cc5114b2787e2 0x2c960058b249653 0x17aa3f4c5170fd1 0x90a595c43d086a)))) (q (q (q (w 0x9c41204b2d8126 0x2cc628d8b2a965f 0xaa2599c2650481 0x14cc2e34b35886a) (w 0x90c4ca82448a67 0x1294066849e966f 0x11c41ea89c09673 0x2cee138824287ab)) (q (w 0x23d628288f50c39 0x2a2259ec4ab0a01 0xe7c2b64a89886a 0x2d064858486967f) (w 0xf0c1d94b438a02 0xf6a5a2c57d0aee 0x2014592494f929e 0x2d1e13c8332964b))) (q (q (w 0x2d26188830d1649 0x2c40ee83970051 0x2d2e2628786872f 0xd361a6851b0a25) (w 0x2bc4289c39306d1 0x2d3628d85ad1662 0x1fec3d488dd0f49 0xa6c30085ec969f)) (q (w 0x2d4e0dd823c96a3 0x2d5617e82fb1649 0x1dda5abc12302c1 0x26ba5acc2e108de) (w 0x128a350c97f0d42 0x6bc1194b5b9182 0x15b25afc92f16bb 0x1a3411947158e2a))))))))) (q (q (q (q (q (q (q (q (w 0x26cc0f588ca8d1b 0x2d861df84089197 0x2d8e1b4843b0945 0x2d9611082b30649) (w 0xa925b3c0c7031d 0x2da62f985eb056e 0x17ca5b5c4210be5 0x2db621085eb056e)) (q (w 0x10845b682a50be5 0x2d8e4f58b6296df 0x2c6612f8b190659 0x9125b8c1c505b1) (w 0x17225b9c18d0316 0x75c0e54b75843e 0x20025bbc5430a9a 0x1a6c1764b5996b2))) (q (q (w 0x15f43c2857496f3 0x2dee1c9854a8f0b 0x1d1a5bec4c50d41 0x2241194b7f84aa) (w 0x2e0e3128aae9703 0x8d25c2c2270b49 0xd42a64b7996f2 0xdcc5b14b878066)) (q (w 0xda25b1c93d08be 0x10dc2524b8992ea 0x2ba25c5ca710856 0x8bc1768ae9835e) (w 0x2e3e4978643171b 0xbb25c8c5530a89 0x25d403c428b8516 0x2e4e0d782d080f3)))) (q (q (q (w 0x185a5cac5fd13b1 0xa940d585138a26 0x15ec17a82a4972f 0x164431483c10566) (w 0x15ec1a185128af7 0x17f42f685eb019e 0x15f2289c9711656 0x256a2bdc5770786)) (q (w 0xfcc2de4b9987e6 0x296e1f78a5a9737 0x2e760ad83330649 0x14125cfc3f30ea5) (w 0x2e861f7894f929e 0x2e8e41081210f39 0x14025d2c61110b9 0x18444ae4ba7898a))) (q (q (w 0x2ea62a78ba514b6 0x20245d5ca5b1001 0x2bc42bf854f1752 0x167424b84f51506) (w 0xd0c52b85ad089a 0x22c25d4cb2b0bd6 0x158430b4bad81c6 0x7ec296872306d2)) (q (w 0x2e5c2ba857d16a2 0x11342ce8aad092e 0x2cac5d48a530b4e 0x17b42f580cf0686) (w 0x169c2c785768ac3 0x1ffc308885a972f 0x2ebe1f783da9753 0x2e162bd8b850aed))))) (q (q (q (q (w 0x7c60f886390d05 0x1a0e3ae826d106d 0x2234008800b0dc1 0x99c130800a9763) (w 0x99c13087229767 0x4400587ac976b 0x16c41204bb7903a 0x6340c5823c9773)) (q (w 0x2eee0d680110016 0x90411e805d0b7d 0x2ede00a8bb68b7f 0xf6a5ddc0151775) (w 0x1b061cf89b30d82 0x2c00880150f61 0x3d416d4bbd9062 0xf244c34bbf8386))) (q (q (w 0x2f062e485cd130f 0xdea5e1c21d05f1 0x146c2a64bc59582 0x2f2628d8544978f) (w 0x2f2e25489eb0769 0x2f3612281f9166d 0x2f3e25884b30f41 0x1022526ca4d0b79)) (q (w 0xa342e64bd186c6 0x2f562d4897497a7 0x2f5e40c84b30f11 0x17225ecc94d07b5) (w 0xe7c1ec4bdb8b16 0x2f761cf83da87b3 0x14125efc1c305b5 0x16b42a54be187e2)))) (q (q (q (w 0x1e4c262887697c7 0x16bc4624be5979e 0x2f9e0ff857c918b 0x25e2543c5f5150d) (w 0x6e4596497997ca 0xfec20083688373 0xe3c2e0840687f7 0xdc121438f8792)) (q (w 0x2d9c31584078062 0x12922e0c2d905a6 0x2f425f2c3af027a 0xd742064bd186be) (w 0x88c11e440b8816 0x82a206c62b043e 0x15525f4c24300be 0x15561af8357051a))) (q (q (w 0x1722389c2bb0e25 0x8845f5c5530b52 0x2fbe032814497db 0x185a5f8c5a90b99) (w 0x115416c4bf38abe 0x2fde201836897eb 0xbc25fcc13f0945 0x22dc34c823100a2)) (q (w 0x7ac2b4405183d6 0x2ff62ad854497f7 0xaa25ffc4f916c5 0x8ca600c37b0012) (w 0x1c3c5cd4c03920a 0xc7c0d38320980b 0x179c06780da863f 0x25dc5cd4321856e)))))) (q (q (q (q (q (w 0x30261cf8896980f 0x258a605c2b705a5 0x17c11e4c0d8b62 0xb4c06380da80bf) (w 0x8742364c0f85b2 0x238e10088e29823 0x105202fc05f0485 0x10f403c441586ba)) (q (w 0x90a03ccbc10c2e 0x2f02609c1db03ae 0x6ec5dd4c158abe 0xd9c23f4c178a52) (w 0x16c43164c1986c2 0xd5400181b49837 0x154437b86f90cee 0x2c92001c523039e))) (q (q (w 0x20220e7c27b04ea 0x23c0b246f787de 0x9cc13c8b248df3 0x307e26888ee983b) (w 0x582610c08f02c5 0x119c4da4c23811e 0x309e03a831a984b 0xd74614c36308fd)) (q (w 0x14761a2851c9857 0x2a22583c343160d 0x11045c14a8988a2 0x2ab62d38aac8883) (w 0x29da49fc5af127d 0xd044504a778b52 0x280e2d48a029143 0x1c8a301c6031159)))) (q (q (q (w 0x16c45a94723802a 0x2d4e2d38bda915b 0x238a5c1c0fd17bd 0x248c50048e38b5e) (w 0x1c76293871c9403 0x7c21eac5a707a9 0x68460a41f1830a 0x2f7e0d58af297b7)) (q (w 0x309a509c1a91425 0x16a4340407780ee 0x25c00380988d03 0x15dc03383b2812f) (w 0x13d453240998aea 0x1c8e0d6872294cb 0x29ca1a6c5ad0699 0x20745db4a738b5a))) (q (q (w 0x299e0188a66976f 0x22d428d8a3b06f5 0x309e1e484089477 0x1314616c8fb0a01) (w 0x30c61f8875e985f 0x82a619c3f10e79 0x30d611e805f043e 0xeca61bc0310129)) (q (w 0x30a42044c39877e 0x30ee15982d49853 0xd9461ec52d0131 0x21a2620c529187f) (w 0x310e3c8885d15be 0x3116295852d0b91 0x15a2623c03105b1 0x6b40c54c498b02))))) (q (q (q (q (w 0xe645d74c4b8022 0x15d40338204989b 0x34c48b4c4f8aee 0x1bf637e855081a7) (w 0x17b2628c51d0a85 0xaec30b4c538a7a 0x185c15b82d498ab 0x316614c82d298af)) (q (w 0xa6462dc1c505a5 0x15dc2bd85a498bb 0x318600a8b7298bf 0x99c0d68bb30022) (w 0x2f142a64bb384c2 0x14742f484a8978b 0x2204306885c98c7 0x319e1bd895e98cb))) (q (q (w 0x30da634c0c5028d 0x2b5a61bc24300be 0x13d42524ad7873e 0x1f61e8807c98d7) (w 0x31b617e82fb1775 0xb52637c0170f59 0x6fc56a4c7181f2 0x31d627c862c98e7)) (q (w 0x64263bc3f31365 0x14a40058011002a 0x31ee14a872298f3 0x4463ec0150315) (w 0xfcc3ae4c7f835a 0x160449f88069903 0xd645684c838afe 0x17aa568c3450682)))) (q (q (q (w 0x38431d4c858842 0x322609f84a4990f 0x19164d786451365 0x26ca597c5ab165d) (w 0xc1c63d4c8b92ee 0x15e2647c2f9191b 0xdc16a4c918b5a 0xb52649c29f15aa)) (q (w 0xdc0de8c9598f6 0x326649f851c992f 0x117c49e83891371 0x326e47d8afa9373) (w 0x402623c033188d 0x327e2348c9d88f6 0x10a614f82950851 0x328617c805d133d))) (q (q (w 0x17a651c1c30489 0x16bc4cc4ca58442 0x88c2bb4999918a 0x3ec16a4ca798be) (w 0xb640df8c7a9953 0x1c3c4d94cab85aa 0x32be0df8bc4995b 0x2a1e2448a870c3d)) (q (w 0xb62658c6db0e5a 0x156c5804cb381fa 0x16fe0a085be996b 0xdea65bc1770665) (w 0x13dc1bd4cb989f2 0x18c03388be9977 0x4400a8764997b 0x1d963bc800b0ef2))))))) (q (q (q (q (q (q (w 0x1bc23bcc44902c5 0x221400a80110016 0x33060db82d8997f 0x330e00a800b0319) (w 0x17242e685970811 0x331e14b82d2998b 0x5f616c80f502f9 0x235c664c1210f25)) (q (w 0x154c5704ccb82c2 0x251c3078bb0999b 0x25c400a8c790e46 0x2c92667c30f0626) (w 0x2c0c58ccf05a6 0x25c40088723002a 0x333e1878313035a 0x157c30b86231405))) (q (q (w 0x17f430b4a03999e 0x33461cf886a999f 0x18a2664c1331991 0x181c146450f8a1e) (w 0x143e2e7850f0a5e 0x2b82669c60f0f51 0x335e2a98cd58b52 0x1ff266cc5ab0045)) (q (w 0x1dca66dc8670c1e 0x201a66ec0ef01c6 0x200266fc7f503d6 0x2c3e14ce18c1e) (w 0x902671c011002a 0x339600380330416 0x2052673c1230f11 0x1ff2674c76b01ca)))) (q (q (q (w 0x33ae66e876901ca 0x235a676cbdd100d 0x62677c23111a2 0x21ec6714cf18022) (w 0x2ec600a8bb099c7 0x2416118890507b5 0x2d8a679c5a90a89 0x22ea5b1c4f90842)) (q (w 0xf7a67aca27011e 0x94c1964cf7811e 0x33ee170832a99f3 0x169267ecc9705b1) (w 0x18044404cff87a2 0x115442e860d1a03 0x25b2681c2b705aa 0x183c6804d05811e))) (q (q (w 0x22c2680cd031002 0x2172681c251010a 0x1c7a683c4f901de 0xabc14985fb0d22) (w 0x183c3088866855f 0x26b445188348d23 0x26b62c08bfa9147 0x2b405481d90505)) (q (w 0x342614f85ee83b3 0x15ce2d885730411 0x1032486c90d0915 0x12f435b440d838a) (w 0x1c7e3f6871e8d6f 0x342e13182690ccd 0x1c72686c3ef1365 0xcac26084bd0562))))) (q (q (q (q (w 0x343e2c089af0c3a 0x344626084bd0d71 0x12f4158871f0bf5 0x23ec49b85030c3a) (w 0xac62da87170e22 0x1ada388c3af0af9 0x174460746b78982 0x1c7e3f686f48e2f)) (q (w 0x344e2a1838714c5 0x1ac268ac0d90855 0x130425e85d307ea 0x25dc4d7861d1366) (w 0xcb435386a9126e 0xfd61fa85048d63 0x343635489771a19 0x199a358c5810d61))) (q (q (w 0x1fc6264d17836e 0x153401c8bc4989b 0x32860fe8ca09a33 0x23da686cd0d0659) (w 0x3740af4d1b826e 0x347e28d86909a3b 0x25aa690c4271335 0x1af41b8496b8122)) (q (w 0x1e42691c63b0d7b 0xbfc4d78d25898a 0x34a6099885a9a4f 0x25f417889d30ad9) (w 0x347c2f649d38d32 0x18ba695c8630ffa 0x154c30b4d2d825e 0x34c62688c6a9a5f)))) (q (q (q (w 0x146c5fec1bb17f9 0x34d63338d338b5e 0x218c0fc8d2b0c02 0x161e33685869a57) (w 0x19b63fe8d2b0d21 0x2f02695c1210f21 0x257469bcbeb043e 0x34bc4324d3990ca)) (q (w 0x34f620285ca9a77 0x23ec39683f51a1d 0x1c1c382897d0d5a 0x20ec69d85810ad2) (w 0x32ec3164d0f83c2 0x265411b80070a96 0x21944ae8d390aaa 0x5ac477455590c2))) (q (q (w 0x484255885b0f22 0x26bc3b9811d0266 0x190c3968cfb05e2 0x15a4383897d0d5a) (w 0x343c42e85550b02 0x21842f685b10a2e 0x20ac30c87fd107a 0x2054336856303c2)) (q (w 0x99433345558ba2 0x219469c8cbb84d6 0x1c7c1944d0f8b62 0xa2c2b482bf0312) (w 0x1ab4321897d05da 0x160430e87370e5a 0x15542fa86011a1e 0x18643fe87b910be)))))) (q (q (q (q (q (w 0x19b42b181e11056 0x1ff434885d1102a 0x15563ed83688517 0x218468f857b0872) (w 0x218c2d787fd107a 0x9ac333466d99b6 0x2f843a7471f8b36 0x16c42e68d0f84e2)) (q (w 0xf842824d398aa6 0x219269ccd391a77 0x34e669c8d3f95f6 0xcac6a0c6ab11f6) (w 0xb244574d4390ba 0x4cc454869905de 0x351e352832a9a8b 0x11ec6754d459a8a))) (q (q (w 0x1a9404388a902c6 0x91c13883290e9e 0x21842a9847117a6 0x57a6a4c5b1107a) (w 0x31ac08e847b19d6 0x282c4d783990956 0x1a9c454897d126e 0x351442d832b0d4a)) (q (w 0x35162f685170ffa 0x33ec6a5c47b0ee5 0x17d430e87370d5a 0x352443285811a8a) (w 0x17326a1c7fd1a86 0x154c2d88a770e3e 0x28b408e84a68e3f 0x178c38f83e10c16)))) (q (q (q (w 0x1804579885b15e2 0x34bc25584b10bfe 0x20f443085530d02 0x29d430b471f8b62) (w 0x96437e8a2e9a8b 0x25dc47d832d07ea 0x1cdc39987350d5a 0x16046a285f50c3a)) (q (w 0x2174162871f10ca 0xb7416f87b910be 0x1dcc23d82e10ee6 0x20ac3fe8d4305c2) (w 0x1ff414586910cda 0x97c5cd428b902a 0x17cc21c82a88cdb 0x1bf60f089e28553))) (q (q (w 0x279238fc6e30a01 0x1a6465849e38962 0x22bc16482ef0d3e 0x32c609984b113c6) (w 0x199c5cd86011391 0x9b413088650e9e 0x350e123826f04ce 0x2a1a6a2c4710519)) (q (w 0x199a543c93712a6 0x5c41994d498622 0x350c54384bb0f22 0x350e330866512ee) (w 0x33ac3a7826d196d 0x32de09988af14f2 0x217465b81331a85 0x1402658c7fd1962))))) (q (q (q (q (w 0x32c442d4cb78962 0xbc403f8b149963 0x1fc1214b1582c2 0x13440b888ee9a87) (w 0x218408e81210f22 0x16ac31648ef907a 0x98418686669a9b 0x5a41994d4f84ce)) (q (w 0x354e0b683329aa3 0x2fa44564d558e9e 0x199c69981bb1aaf 0x3566315830d0622) (w 0x205409087911a9e 0x22a42ca4d5b8516 0x1d3c3c88a79098a 0x9bc1368d4f10ca))) (q (q (w 0x1d3c0b983328b2b 0x35760af8a7919d6 0x1b8c6ac8ba70f21 0x356c2ca8d5d1152) (w 0x32c460d84f510ba 0x2c52145c8150516 0x35422cac6690c86 0xc346a44b159a9e)) (q (w 0x1ff414586909963 0x59648881648517 0x23bc42d4d4985e2 0x95c4c648ef8266) (w 0xcb407382df05ba 0x24e4352815f0656 0x1a7c34c80830102 0x329a040c2ef13ea)))) (q (q (q (w 0x34e442e40839a3e 0x91c19686ab11f6 0x69c6978286931b 0x128c15283210346) (w 0x13d4268816f153e 0x48442d8791131a 0x1a64177811d0266 0xa24123832d0d4a)) (q (w 0x263640a882b0516 0x283c5f583c915e5 0x153c58788b493eb 0x97c55c8863065a) (w 0xfc44fa88651632 0x20f4430862d010e 0x218a4fac74f10ba 0x16bc43283f11632))) (q (q (w 0x21743a789f50b56 0x8fa587c16b02ce 0xbb403f81af03c2 0x1a642d88163059a) (w 0x33ec35288a90d26 0x1ff43b98ceb05c2 0x5d4040874e847f 0x1a7c47d8ba710ba)) (q (w 0x2c3c3c8812105de 0x217c41d898d047e 0xa2c14487fd0f72 0xcb2040c8151056) (w 0x1a4e12382cd9a82 0x1e443498c1f10b9 0x474099812110b6 0xcb4352869905de)))))))) (q (q (q (q (q (q (q (w 0xa2441e8861048e 0x2bca349c8150516 0x2c3e507898d87fa 0x34e645486e31a71) (w 0x4ac097808d0c5d 0x18dc69c815f02c6 0x350419582dd058a 0x2194166825904ba)) (q (w 0x20ec4fa862d161e 0x20f43dc886110be 0x1a4c2d884fd0ffa 0xb3641588150102) (w 0xb36166847b10b9 0x2041668693047d 0x20ac1458289102a 0x1a7a040c7fd0d22))) (q (q (w 0x131411fc2ef185a 0x22b465842cd8242 0x198448782ed03c2 0x1ff46a7808711ce) (w 0xb343c88b150ee6 0x205414582890102 0x27d61368d528d27 0x30b609984b1158d)) (q (w 0x1e444fa86930e9d 0x20541458289059a 0x1c2c0af46938102 0x205458a8ceb11de) (w 0x2174040828b0512 0x8745dc46938d26 0x1fc159832304c2 0x24e4040861902c2)))) (q (q (q (w 0x1e4409082ef0d3e 0xa2c14488150d26 0xc5c18c86668103 0x1a4e0ed8cce8517) (w 0x1c2e04088690516 0x21a2384c7090bdd 0x30d2477c081147a 0x333c57981d70b22)) (q (w 0x20f443088ef0b62 0x1c2c04088690516 0x27d6376850091df 0x16c442e81330b2a) (w 0x12ac26d84e510b6 0x204434881511de 0x254c38445958e16 0x90403f88d70cc2))) (q (q (w 0x16c40998667043a 0x18a42e18cce8e13 0x1424316470b8c0a 0x142613881810e16) (w 0x2174477cc9b0d55 0xa1c0ba8b15865a 0x68c2d8850910ca 0x91c41582210636)) (q (w 0x14262ca808110d2 0xae408d802d1325 0x54404f89009327 0x27e19686a70cb2) (w 0x91438980071329 0x264c25583950092 0x37403f809f0236 0x1a944548a1b02c2))))) (q (q (q (q (w 0x2054090885d065a 0x1d3c0d182b9048e 0x11e426e404984e2 0x20f443080490e16) (w 0x219423d8b148093 0x88418d85b10092 0x16543c88509048e 0x12604088691056)) (q (w 0x30d204fc6d71421 0x251c667851b0a6a 0x20443485b10c52 0x2042fe88688573) (w 0x1c2e1f789008a13 0x18bc0b0804f02a1 0x39c07586690cba 0xfbc2818ac70dda))) (q (q (w 0x1c2c12e82590c6e 0x4843dc885f1076 0x29e2385c7fd0556 0x97c19686a51152) (w 0x264e2a98cce9203 0x17ba4cac08110d2 0x216c60d8bb9891e 0x1c2c18d81a10e12)) (q (w 0x219428482b90956 0x1e44415885d132a 0x1242ca847b102a 0x16c46098cce8093) (w 0x1a94454816300fe 0x204434828b0656 0x1dcc1708ceb1056 0xae602487fd1056)))) (q (q (q (w 0x142645486a519f5 0x1e44090859588b2 0x205402487730572 0x333a024c82b0ffa) (w 0x182433342b994ea 0x1c262c58bea8c13 0xbba385c04919b5 0x156c66749958242)) (q (w 0x21a466d828b14eb 0x89c4e2428b8102 0x21a41458cdb147a 0x219a145c0810e16) (w 0x2054144828f0092 0x4cc11f40498ffa 0x136c272885b10ba 0x4844c4423f8956))) (q (q (w 0x3ac027862e851f 0x48450d816101ce 0x24e40a882150c6e 0xb74177869f0cb6) (w 0x20ec196832b05be 0x20ac3fe87b910be 0x1e4414781210956 0x2794457404f847e)) (q (w 0x124027828a842b 0x1260408869102a 0xfea027c4711599 0x2a8211fc51508e6) (w 0xafc17741e783ce 0xe64323428b8656 0x1bb43348a78851f 0x29d434842df8a06)))))) (q (q (q (q (q (w 0x1ff418783130cce 0x126024808110d2 0x2b1a040c3130ccd 0x1ac44d644e587de) (w 0xf8453b465b84a6 0x17d430e85050afe 0xbb2358c8651a5e 0x784385c22f058e)) (q (w 0x218c2d68d1f194e 0x23ec35885b30cb6 0x22dc34c897d126e 0xcb435286a70d56) (w 0x1ff442f883b048e 0x262641588690fc6 0x1e44e2c43d1425 0x25745f58d2f0b52))) (q (q (w 0x2a8641e886110ca 0x784609c08f0d09 0x17d430e857f1292 0x196c4318d1f0ac2) (w 0x1a9c348897d126e 0x2a84129832d0d4a 0x217c41d885d1312 0x21a441587e30ffa)) (q (w 0x18742fa8d2e8cb7 0x11c41468a770afe 0x262641e886110ca 0x7ac43185ad0105) (w 0x26242d9870b03c2 0x1a9c45b8699126e 0x1f8c3fe832d0d4a 0x196c415824710d2)))) (q (q (q (w 0x2f4a041c049102a 0x21944ae84710b52 0x1bfa4c4c83d10c2 0x347c4a485610afe) (w 0x1c2c0f081eb10c6 0x1a9c45b8699126e 0x2624129832d0d4a 0x20ac04187fd0d22)) (q (w 0x205432d87e310d2 0x1a6438540838092 0xf341b4465b916e 0x58a37fc5cb12ea) (w 0xb240b142c18582 0x1a2c487893905da 0xc443c842c98d0e 0x35242ad81210cce))) (q (q (w 0x8d40d782cb0a8a 0x23c2d68d1f0592 0x205468f85610c02 0x1ff404180490fc6) (w 0x2fec55f861c8107 0x6244d68aa08e17 0x2c6c34e86f50e06 0xb2c1638d4905da)) (q (w 0x8c411a82470366 0x21a43dc883b0592 0x20c431808f0ba2 0x1ff440a80490fc6) (w 0xb260958d2c8107 0x155237ac5810b6d 0x15842d685ff0af6 0x7840f588631a3e))))) (q (q (q (q (w 0x205441e88610106 0x20e02487e30ffa 0x1a424c4c2c90c6d 0xfa041c7fd0106) (w 0x78c0f481b30362 0x6c612a8644807f 0x27020d9c4b10c3d 0x7a628a81e389c6)) (q (w 0x2192271c2c705e5 0x15fc123825317d6 0x218c0f58569045e 0xca228ac5170a36) (w 0xda2194c65b0d4a 0x2fac4ba84350b2e 0x91c12988650b52 0x347c43181eb0652))) (q (q (w 0xa2415f89470bde 0xafe2fe883d10c2 0xca63fe8d1f0a25 0x21944ae85a915e1) (w 0x1c0c117851504a6 0x7ac176869d0d12 0x20f415f832910c6 0x1a646a345158ffa)) (q (w 0xb0c43181eb05da 0x205428a82bf0652 0x20c02487e30ffa 0x144a024c7fd0d22) (w 0x12441542bf8a36 0x20618780808093 0x202194c2470465 0x20c02485fd1592)))) (q (q (q (w 0xa92024c7fd0d22 0x10ec37f4083819e 0x2f8c28e85488a2b 0x196e46882308ad3) (w 0x1bfe2588133150d 0x1bfa55fc51b1789 0x1a6437fc133124a 0x1aaa492c6a50d4e)) (q (w 0x9c42e54a37946e 0xf841f8857f0e9e 0x289c281862110ca 0x1aac47d86a7126e) (w 0x199c155871c986b 0x17342bf855f0c3a 0x20ec1f083e90b96 0x90462685788e3b))) (q (q (w 0x329e4778864989b 0xf8438e82270b95 0x343c28284bd0982 0x23ec35389370ba2) (w 0x1c766538c350d56 0x18ac42e88690656 0x18ac38e4c359836 0x329e0fc85788e3b)) (q (w 0x91c658c5b31541 0x21a460d871d065a 0x217469f8cdb90ba 0x17040fc8d169a1f) (w 0x18ac41e88e3189a 0x15fc4c58a2e989b 0x25344bb8937189a 0x343c37186e70dca))))))) (q (q (q (q (q (q (w 0x306c38e832d048e 0x3174432885d10d2 0x23d2626c04919b6 0xac42a786170bea) (w 0xfbc62688630b02 0x1c741968cdb10ca 0x1ee442f8c1b186a 0xac642e85d110d2)) (q (w 0x157238ec2531a19 0x15762e585cd0b36 0x15742cdc3fd17ed 0x9458d86128abb) (w 0x22a445b81610466 0x91c19688f10d4a 0x1f8c04787b91076 0x12415e85d10562))) (q (q (w 0x2d7416c48f5902a 0x1a9406e88b71637 0x32c25fbc32d11e2 0x23bc19648f591ea) (w 0x31364328c3584a6 0x217415887e311ea 0x23d60f582ec8563 0x1d3c13e82770ccd)) (q (w 0x32c612386850112 0xbc417680bd0fe5 0x24dc47d86b099b7 0x91c19686a70d56) (w 0x3032358c86910ba 0xbb4686c07f03c2 0xb4c06e828911e2 0x1a9434c81c516e2)))) (q (q (q (w 0x343e0248815065a 0x17c663840711ed 0x91c0e28b71181e 0x1243f182b11a1e) (w 0x17c2038b668563 0x101e0e28b7105a6 0x2faa358c6b11055 0x1ac45504cc78b1e)) (q (w 0x343e2588a268d63 0x12468bc08f17ed 0x20ac15886b104a6 0x1ac61238aa08563) (w 0x273a696c5a910c9 0x16c43f18d2d0e3a 0x20ac434885d0562 0x343668682f08563))) (q (q (w 0xbba696c13311ae 0x22a434c88af0ce6 0x19ce099832d0d4a 0x2bf22e0c05f0b81) (w 0x34e64328cbb12ba 0x34e441e84070091 0x238c1d94d398562 0x28f411084910782)) (q (w 0x34d42c981f90af2 0x303a1d9c62d18ba 0x71462d83b30566 0x2b943a743b38092) (w 0x31746678d0b0a9e 0xe41bd4491848e 0x124428e8d188b27 0xecc0e28b71080e))))) (q (q (q (q (w 0x12441e87e31a72 0x77a1d9c2b110ba 0x152c1d0837b0086 0x10e2ab81bf0b9a) (w 0x32c40f0860b0af1 0x2d4c575860710c2 0x20f4430858b11da 0x184a1d0c55315fa)) (q (w 0x151431d851d0ba2 0xbb40d78021017a 0x1a64028822f05e2 0xcb434286a5116e) (w 0x10c333402183d6 0x9445f5874f0b32 0x1ee441d8021048e 0x154c57e82bd102a))) (q (q (w 0x861d088630092 0x3132021c4ab144d 0x217415883b30042 0x1a645c640219056) (w 0x94c19686a5116e 0x16c43f1405183d6 0x8be2d88020817b 0x8bc3f185a91899)) (q (w 0x86415885d0042 0x8be1968247080d 0x205427a8d2d10b5 0x13d469443a18092) (w 0x1a641d08a568767 0x20f411786a51152 0xe86024882b0042 0x19a4248c08f11ad)))) (q (q (q (w 0x21842a983d48c0f 0x2d4e01088e3907a 0x22a431683b31845 0x2194129832d0d4a) (w 0x84415881516a6 0x12421d0c3a10fc6 0xbc45a9c69f1272 0x34340b04b8d8266)) (q (w 0x12440a88a90d32 0x32c4352822e9963 0x1042117c049107a 0x8bc3f181eb011e) (w 0x2054010862d0766 0x8be1d088631056 0x27021d0c8a90921 0xece41e88610b2e))) (q (q (w 0x303a4d1c39f1345 0x4cc4744cb1836e 0x2e360f58b8c9a17 0x16ac2d387e310c6) (w 0x342c0f589ce9a1b 0x21942d887e304a6 0x2054117885b1a1a 0x37416c49cf9056)) (q (w 0x8ba685c163035e 0x175c1574d0d8b52 0x48450d82ef0172 0x10bc1dd83830992) (w 0x26bc30e89b30b6e 0x22a434c893712ee 0xcb435286a70d52 0x12415e885f1076)))))) (q (q (q (q (q (w 0x218c2c0848109fa 0x8411789cf0b5a 0x219443488151056 0x94c05e40b99a1a) (w 0x20ac05c822f017b 0x137205ccd0d10ca 0x16c411743838802 0x5d60ba823e8803)) (q (w 0x304a11fc5ad045d 0x1f8c11f886303d6 0x8fe41588150802 0xecc28786150c51) (w 0x2f443243b3907a 0x133c11f82470766 0x8bc010882b139e 0xa340f440218172))) (q (q (w 0x1a6c17840b989be 0xc7205ec1eb11b6 0x1e42e4422f81ae 0xc0c1838b2480f3) (w 0xece45d8504847f 0x70e00681c30b81 0x152a200c13b191d 0x13261ee842f86d6)) (q (w 0x2c008818b05b5 0x137e63d81ad002a 0xc92287c0910f51 0x4d234cc2f9043a) (w 0x8d231ac6350ca6 0x784329c16311a2 0xb5417c81af01ba 0x1a9e047869b85a6)))) (q (q (q (w 0x58245dc08512d9 0x157c40448d19156 0x157c2e6496d964a 0x140422388b8939f) (w 0x1de41ee4c139446 0x1bb43718669129a 0x21c68cc5051a1b 0x2c9e3088745164e)) (q (w 0x2dc40114d2982ce 0x1b8269ac0dd1a5b 0x27bc69cc60d13ba 0x75c6464d3f8322) (w 0x25c430b811305b2 0x350614f829515fe 0x35046a3c11305a9 0x2144784d299a52))) (q (q (w 0x354628d857a9a9f 0x3566308860d1015 0x94c404896d00f1 0x157c03c496d848e) (w 0xba26aec27d1ab7 0xcb458e81d104b2 0x1b9435689370656 0x1a044048a270dda)) (q (w 0x1e1c26287a71006 0x179c2f485609abf 0x4143088d5e8bcf 0x1f4a6b1cd291ac3) (w 0x2fb23e9c6170bea 0x358c4984bed844e 0x359614f8d469ac7 0x1e7a6b3c6811131))))) (q (q (q (q (w 0x7f44b14d698c1a 0x23c68649638122 0x258c1f78a270046 0x25cc3068d391ace) (w 0x34362628d6892c7 0x258e6b2818112c6 0xa7c6b2c60d1139 0x34a46b189631a8e)) (q (w 0x2502495c92b12c7 0x110c6a38d29853e 0x26c2495c9631256 0x9446a74963806a) (w 0x358e49589429a9f 0x359e14f860d1101 0x358c4958d6b9a8e 0x358e0b98b269257))) (q (q (w 0x356a6b6c5531011 0x91c03c4d6f84f6 0xfc41f7875a9ae3 0x35d60eb82d89ae7) (w 0x187c2fa86170226 0x24dc4b882fd18f6 0x5a468685010dca 0x351c14f8d65053e)) (q (w 0x279a495c92b1ac6 0x24ac4a149e78246 0x152a495c92b1ad6 0x359c4004d0d8ab6) (w 0x18444044d638c22 0x35ae30887689acf 0x185c21d839308fd 0x157c13e85cc9aef)))) (q (q (q (w 0x7d413182409af3 0x35f65d088929af7 0x10a2217c1af085d 0x3082214cd2f087a) (w 0x6dc1214d7f81ca 0x446614d8184d2 0x17f42ce4cc3835a 0x5400881469b07)) (q (w 0x361e12988089b0b 0x3626184830519c5 0x362e13b827d0e45 0x279a6c6c2511535) (w 0x15fc15c49e78966 0x1c8c30b855f1ace 0x14b42fe829b0612 0xf0c06784a68573))) (q (q (w 0xbdc31385a1054e 0x2dda153c309060a 0x2bcc2d0c00d067e 0xae428e82a70b2e) (w 0xa9e296862b1256 0x2bcc1a285131ab1 0x13ec29682a70b22 0xa9e315892b0886)) (q (w 0x25a42f5834515e5 0x17f451e848f09ae 0x110c27d82a71ab2 0x31e2153c62b1256) (w 0xc244a3830514ea 0xa9c315892b1ab2 0x17f45dc8a3c854f 0x157c13e85c88573)))))))))) (q (q (w 0x22345d84bb98c56 0x31e466185769763 0xa9c4a14d678c56 0x9440448684854f) (w 0x36463b38bb89b1f 0x29fc512c2531449 0x75c26f4d9384a6 0x188c30b811305b2)) (q (w 0x36564b88309060a 0x15e26cbc97115e5 0x29ec3754d99875e 0x36626cdc14305ee) (w 0x183444c4d998c56 0x366c34d829f1b3b 0x6cdc973011e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,3874194599633979097127),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,657604719695413264),(15,1012735900393173226457181380626),(16,117660630597718),(17,1425454),(20,515043509127709532471063355532),(30,381132867843024945416319464148066944294922),(31,2028404386284037923464322595741730),(33,193528878473313),(36,117660227911766),(39,72846193360510996046168224),(40,6752017296563823403055),(47,1071953480082833547),(53,819738705199775883),(59,7564029863616033464461),(60,623994626362158579513577308332),(62,1067447680156934282),(64,1139528366422294614),(65,950361788171845811),(75,11678122127),(76,8781713157805590659276),(79,1292591923102179357),(92,596756016009306080159965905053),(94,3947868970543292301326),(95,9335147001365508317378),(96,134155653800114),(97,116560246309013),(104,43985431379982),(105,136125575894832257351907518491613175422997),(109,1089973376486105234),(143,123623216985055448724119566),(169,999917328870326407),(178,173174826385422),(186,68917073752787108832157841),(190,67706598154436270779138183),(196,23757471843),(197,873790146729820294),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(204,122105197422654854925770786),(205,873791246241448070),(206,873793445264703622),(207,873797843311214726),(214,107214464712872),(216,37783101309053563100848145),(217,1711436585662947419),(218,1324087979945549830),(220,8781442908838773792903),(225,8781654582419776725127),(229,819750800968704134),(231,8892199938323725557814),(236,4868293345967603203088656224075916),(241,1026944424931246237),(243,17780452848009533727295386665674227718),(244,68917073752780511762448541),(248,163425616307353245215308726278),(249,2150183021712667094620374800023562),(258,837765199746654346),(259,1053944579064430763),(260,1053937981860438154),(261,1053944578930204810),(262,1053944579064422538),(266,436899747497205782),(279,76169411023210041702555797),(287,842273197151985718),(325,11807330373195195146266),(326,8892357587952331268290),(327,111608013733905),(328,14362927255),(329,11289920813158069854226),(338,837769598330101906),(339,554664542114195913099168653399),(340,8966135553199758000274),(343,4317051569788667977746),(344,9298167937126775603286),(346,66196252509633430609363084),(348,9335147005763823296690),(351,139104530292918),(352,1288060833200660494),(356,14351864159359312551942),(358,563003283695091741),(360,100616455241779),(367,436899746758737937),(372,247605237042488134778759692312),(399,138551351525532),(400,134704335896755),(404,1360184397399375886),(422,9298253519816232632522),(426,14499591248083033849922),(438,229256563949660),(440,1468220762355195910),(445,117661167575174),(449,76472970819354333076275345),(455,130307766091985),(459,70427603630808318149271692),(461,284756435538809090376894529542),(464,227055258525743),(466,43985431379985),(467,12175328519691929477130),(472,128657491853515),(473,53331682836494),(474,128656552321162),(475,128657491845258),(490,8892389116999087431874),(492,1504261105521393734),(506,193521630584905),(507,508966138030718993),(509,8412728724089973784721),(511,76473450497754493672366274),(512,68915671624569631903293579),(515,1071963376224436399),(517,131956429430928),(518,1067475719515660461),(520,32438411804686),(521,13577366650333239771233),(522,1026944423589068953),(523,563012083009724508),(524,12470512451469814947858),(526,1139544311555875029),(532,1135039609799368883),(533,1089988771796639890),(535,130857453543463),(540,133605831123122),(544,16443654365),(556,157233853972505),(560,72846193360509896198996128),(562,1026938926232256665),(566,1071957328440713386),(584,157236270161967),(590,133604757168309),(612,12323497025503784206350),(614,76171182144862937690120394),(622,9335079445721964413122),(623,68915671624575129729958038),(624,12282150963),(625,11584821020907001929754),(626,508960090381041686),(627,9335079443521531822237),(631,1135030266232520860),(632,193521630584849),(644,157784281112601),(647,55012581810496695578968118),(649,1139544312159944886),(650,72846562308902718558191792),(652,100616656593031),(654,16242262243),(656,80273610948675),(665,8892402629996925550791),(680,197919140020264),(682,8966176091093828468930),(686,596759038434490530334271447185),(688,1099011915513610422),(692,133056477839526),(697,1076485117055426698),(701,1071985919098724522),(705,76473524271219989225734338),(707,2271899778577775211286597128749090),(708,7383693401798483610300883088785451),(713,117661167575191),(714,35737819103257),(717,8892357580805304238225),(718,9003105606939157643476),(719,1135039063399415980),(720,1071980969215836334),(721,9298244509317973385424),(722,1135039063399170220),(735,589325654546643882297691291803),(736,71939314388726255191449766),(750,1589821252104175642),(755,1094503916228755635),(765,1675403390463148084),(769,1139544312226996437),(771,238050374803503),(772,9335156000865027162198),(773,125358554357963),(777,224308023181366),(791,14351864145614343323654),(792,1860046026913366058),(793,14499438098204019736582),(794,1825580289944514897476308764278790),(795,14315123789751604543522),(796,14942159955973048975366),(797,15089733908562725388294),(798,15089887040847405711394),(799,3023169),(800,1292559484488826894),(801,3547451),(802,4612194984015327526960),(803,62127373238289),(804,3514641),(805,3547409),(807,3449113),(808,3514649),(809,211692274780913678),(812,3416349),(813,1292559484488859662),(814,3547421),(815,3121439),(819,963869287847886934),(820,3547423),(821,14499591230488700059682),(822,1657386792259166225),(823,14794739135668052885538),(824,219909976670262),(825,824208763950424112),(826,1026926830194925743),(827,3186983),(830,3350823),(831,1288079527045734425),(832,1085436236183339073),(833,8929021365024385925136),(834,292760367212609550),(836,3481903),(838,34155991687194967395319822),(839,3186995),(840,16242098231),(841,139104529817769),(843,783706608773414958),(844,76169411027718040785748122),(845,6899906540166051127310),(848,37783101309053561691562010),(849,80273610948709),(851,842273747578863663),(854,3547457),(855,3285347),(856,1135024761358434353),(857,3285357),(858,1071984269831102639),(859,122408351372412926619615298),(860,15052993570294320398402),(862,1837515931799576582),(864,37783101309053013345042446),(866,3481935),(867,3514703),(871,2892119),(872,157234122432529),(874,23287308344),(875,2842911),(877,3514715),(879,139104530088114),(880,1089951383434608754),(884,3023201),(885,1080944184179867760),(887,702641815480746012),(888,1053922586415644778),(890,13577366650333239771184),(891,1080963972637270070),(892,157233317101590),(894,8781519470030828453931),(895,126042102344546816499605563),(896,3416427),(897,3481963),(900,139104396075184),(901,7708211991424888521907279648743471),(902,238050374803478),(904,8781708649257690808459),(905,1139543212648267957),(906,3948044625223216349210),(907,837770148085809267),(910,4612194984015662948399),(911,27649646684),(912,4612208495361750614042),(913,1026919683100868776),(914,1558304301049856026),(915,481935743770910742),(916,8855306445777454497936),(917,8633918497494601515146),(919,209464549187676),(920,1053958323832209555),(924,1085498367919128657),(928,508966136890007600),(929,1067475172176052429),(946,810742502202212376),(947,9335137999114659709081),(956,157236001824782),(961,23286988814),(962,71939757254709658328088714),(977,626470204061682465020520759490),(978,1094498968963268755),(980,819735405792378934),(982,837749804301860922),(984,864771402066083904),(986,9335151511563212128460),(987,133605831188693),(989,14315123807345938333762),(991,981864992377716826),(993,1008886590141939808),(994,4169450593403546238990),(995,64080595611984007657504902),(997,40686628061198),(999,1974494),(1001,127551738224669),(1003,1135006073687965820),(1005,16309379273),(1008,564567761377705758646892470426),(1011,1288079525166628878),(1012,130855172120675),(1013,19194372110),(1014,123616834470152191827386402),(1015,157236001693710),(1017,282280554205729115229634494482),(1060,76171219038350535755956428),(1103,8264925050529462878257),(1104,125359158288584),(1105,8855301942176215605295),(1106,1504264404458881094),(1107,125359158337730),(1108,3383583),(1109,2629919),(1110,96768768688297),(1111,157236270161942),(1112,292764765326065678),(1113,1008908577555570715),(1114,133606435258566),(1115,3383599),(1116,23689642006),(1117,216198623187353617),(1118,8966117539901095993546),(1119,1094495120404332698),(1120,9335079443522806939842),(1121,4787213233618450788608549353701516),(1122,1058448728514674830),(1123,100617059221639),(1124,100617059246215),(1125,309519165923712734181814820878),(1126,1441214007528063023),(1127,8855419025868775497821),(1128,21542158350),(1129,12282380311),(1130,130857723322563),(1131,157236270161934),(1132,1080956830509563958),(1133,11142315338119512449038),(1134,8965991420966902775942),(1135,282280554095039643588122443794),(1136,574470071142725062103885766746),(1137,1085496717913800790),(1138,20334198798),(1139,157233853964302),(1140,292766414593671194),(1141,8154325639884241059904),(1142,1139543212648366288),(1143,21542871137),(1144,35737349308430),(1145,86319984803898),(1146,1414189110826254383),(1147,963850593868234838),(1148,157786428899408),(1149,3514721),(1150,2892097),(1151,176478126571600),(1152,62126769258513),(1153,132504104542368),(1154,2951812344557387202574),(1155,138554640253129),(1156,3383643),(1157,2892123),(1158,3394610777814538207258),(1159,3416379),(1160,2580767),(1161,3121499),(1162,1134987379708313724),(1163,2028448957264014187371642338213922),(1164,23689961520),(1165,1914056233065955342),(1166,292760367212576782),(1167,125906967806108),(1168,107214867234971),(1169,122060556427459),(1170,11843904138756970209339),(1171,16980418780),(1172,2028448957264014187361744988487686),(1173,76171108294809855427027031),(1174,117660630564928),(1175,3547439),(1176,138550679928919),(1177,100617260753046),(1178,626466576841461225469628711106),(1179,3416445),(1180,3514655),(1181,16309354677),(1182,122060220686486),(1183,1062978718233223343),(1184,133055269830720),(1185,123157516910679),(1186,123159665098848),(1187,139104530219186),(1188,133606502391978),(1189,1071957328440713358),(1190,3383631),(1191,53331683262478),(1192,194069171585038),(1193,3416411),(1194,133606435078322),(1195,138554102481008),(1196,2744607),(1197,43985162944529),(1198,128107466850390),(1199,127556637876399),(1200,12282405030),(1201,14362927247),(1202,15973507238),(1203,1008926173768187931),(1204,16309330130),(1205,8781492448984833335435),(1206,343044175014050337798890471744936398430255),(1207,8781519474430888452238),(1208,229),(1209,102816619372691),(1210,132507124703408),(1211,3481969),(1212,1135030266030686301),(1213,130857655943341),(1214,3383659),(1215,1414189110826229786),(1216,1441187618644942865),(1217,3121515),(1218,73148793799810427550302289),(1219,1135037413930442924),(1220,2028404386283927211470834052063238),(1221,208915598770281),(1222,8892357579155029827729),(1223,2170465435547780508135207559380998),(1224,11142315338119445266446),(1225,16980533489),(1226,172627285393437),(1227,1071985919098314891),(1228,8670987630975357599883),(1229,8191345281055680061587),(1230,139104060407989),(1231,130853629173902),(1232,1414193508872806426),(1233,13355929156955450859567),(1234,1103514963975757970),(1235,122060489121946),(1236,71939646493174924548374592),(1237,1080959577744744497),(1238,109412398870107956040917039),(1239,1711436585461702748),(1240,14362927238),(1241,13577366650333239574576),(1242,8412728729038447247554),(1243,999917328870465671),(1244,68916963067816319242567830),(1245,8855301946026721869968),(1246,1026944424528675010),(1247,864793395117564060),(1248,125359426732226),(1249,7084387452663326171179),(1250,74055598854023832638193837),(1251,1094477526070509718),(1252,1998953),(1253,1094477526070542490),(1254,12953428128),(1255,1085498366040080553),(1256,9335137998015148163266),(1257,1022605575950266458566918889514),(1258,1292583126337929242),(1259,53332488495152),(1260,1099011914909311159),(1261,133603213631638),(1262,12282175623),(1263,8966135555399117086874),(1264,999917328870744214),(1265,157788307988571),(1266,19261038684),(1267,53332421091350),(1268,67103463608383186804678678),(1269,999919527894032538),(1270,157236001456153),(1271,1094498968359362743),(1272,3394610777814538313753),(1273,1558314196654506013),(1274,28991823964),(1275,8302034753246612430993),(1276,134156727967954),(1277,157783878352922),(1278,391845605993062425),(1279,139104597278893),(1280,8634076146574324023500),(1281,16980517057),(1282,184174707966032),(1283,436899746759131150),(1284,508960090381434894),(1285,13356005721448725102666),(1286,132507124760752),(1287,132506118127792),(1288,1558304301117038621),(1289,72846562326912168325677229),(1290,19261038672),(1291,53331682869262),(1292,6509772817),(1293,157234122432534),(1294,68916704768357243251392650),(1295,12765709902292852490266),(1296,23287570524),(1297,436899747497394202),(1298,13577312604388260847663),(1299,193521630584924),(1300,53331683262534),(1301,130855172620393),(1302,53331682869270),(1303,1657386792527921249),(1304,1085498367248097449),(1305,289712427268365146958739079202),(1306,133605831123154),(1307,21542740048),(1308,123623216985055448723996682),(1309,8966189605742343536840),(1310,139104530301148),(1311,1103515514603757734),(1312,193528073035868),(1313,190771777732688),(1314,157236001693722),(1315,29058670648),(1316,23689961528),(1317,563003284097794077),(1318,4169432588352093814832),(1319,24763965520),(1320,508966138500882524),(1321,16175161566),(1322,116010759110803),(1323,1925342),(1324,1414180314733232170),(1325,62129655578721),(1326,130857051807913),(1327,133605830877365),(1328,1026936727209050306),(1329,8781695138458473398466),(1330,1058469622188753101),(1331,999917328870269063),(1332,133604757135541),(1333,1558296054712582203),(1334,53332488568849),(1335,53331683229710),(1336,8191340772507713495179),(1337,8966180598542350631106),(1338,16980533417),(1339,16175169744),(1340,19193348113),(1341,12282380423),(1342,2028456387322249135360833805762570),(1343,24763703344),(1344,1558314197728321565),(1345,133606502392010),(1346,1914091971287580689),(1347,126039482614154373628649498),(1348,14631461015),(1349,8966117539350199099539),(1350,12282151047),(1351,76171219038350535755956427),(1352,21476286529),(1353,1013431975707648145),(1354,134156726722611),(1355,29058318350),(1356,102266796662930),(1357,29058670640),(1358,247613398103517356855681761295),(1359,8966117539901095518355),(1360,1135024765653614678),(1361,12282306710),(1362,118209782292633),(1363,1085498367919333552),(1364,1071980970558021767),(1365,8892402627796627103889),(1366,1085496717980950733),(1367,138554908754132),(1368,132504104468625),(1369,999917328870596743),(1370,25569271900),(1371,68727262158940),(1372,508963937866752048),(1373,102266259726474),(1374,8670960626972128403595),(1375,8966189605741135184006),(1376,130857051955366),(1377,76473192009122789901680778),(1378,29059375130),(1379,436899746758737942),(1380,1999017),(1381,73148203431966121018425546),(1382,596756016009306079611418329248),(1383,130857051168839),(1384,9298240007917838819515),(1385,70730351792736861997449354),(1386,133603213631654),(1387,1292591923034980366),(1388,508963939007725616),(1389,8412710713539151020189),(1390,15772426455),(1391,563009333559427101),(1392,8781695138456325701800),(1393,1139544862318362829),(1394,508963939007463441),(1395,157236001447950),(1396,12281339943),(1397,9335151509363786129602),(1398,76472970819354882764980384),(1399,125358755643586),(1400,1071984269831356610),(1401,125358017364121),(1402,97313289371713),(1403,4612167953617241980942),(1404,9335137999663878766797),(1405,23623245921),(1406,16980443317),(1407,138554908754100),(1408,138554707345588),(1409,1657386792259428400),(1410,1630397080600928354),(1411,116009685147786),(1412,563003285842698288),(1413,28991823952),(1414,563003284097728541),(1415,72846193351488400675512465),(1416,4612122917624391147568),(1417,1094505567106973866),(1418,8265105177470315274288),(1419,1558304301117038618),(1420,4612194984014522097681),(1421,11142657661718971670542),(1422,14020966716625669070901),(1423,117269494144196338226946082),(1424,175926222954521),(1425,102816485294234),(1426,819754099772031030),(1427,100065222598743),(1428,436899197137166362),(1429,16309305557),(1430,8781442908838572466311),(1431,1085463728873414798),(1432,16309379285),(1433,8892402596458196713614),(1434,119861130453138),(1435,71939720181062681064751242),(1436,999920078253801619),(1437,8892402596457726746766),(1438,23624130657),(1439,1630361895557619754),(1440,1589821252104241226),(1441,436899747497394250),(1442,8781708649257623699594),(1443,106114214789265),(1444,869294794916208694),(1445,6715317473098133643318),(1446,8966176091093962686658),(1447,601707171482019217629267410998),(1448,133605830910133),(1449,173179188764719),(1450,869297544634892342),(1451,157236269916174),(1452,8265109719003764891705),(1453,626466576841461225469494444186),(1454,1360178899908419598),(1455,1950150451093954574),(1456,1008921229120831632),(1457,8966144560948835467414),(1458,1135012671227568284),(1459,873796744135131270),(1460,8966135548799832473746),(1461,1094498968963571890),(1462,1094498968963571893),(1463,73450582456316567458594962),(1464,12282355862),(1465,71938244391981243870298246),(1466,8892402627794479456427),(1467,8781668101465398689926),(1468,2176941006520437751822),(1469,130855374209190),(1470,309519165923789295375412863002),(1471,6862837375892594237487),(1472,1360113478899384337),(1473,968374537145409671),(1474,9298240007917839073450),(1475,130857051480199),(1476,72846562308897770487431344),(1477,4908892835657731691631724427624587),(1478,58829979476015),(1479,15975704559003095130154),(1480,132507124908198),(1481,100615380688935),(1482,1139544311555645623),(1483,1085496717980573866),(1484,62127104802833),(1485,1657386792259026961),(1486,5111711968145662425435028736606348),(1487,1008885488952279121),(1488,62128917135374),(1489,1080966175620202523),(1490,123159664394295),(1491,193522435891229),(1492,119861130215514),(1493,8264961062283716132918),(1494,2398328961401165651982),(1495,1504264404458881038),(1496,1089970077414260850),(1497,71939498851661743459262606),(1498,564559297937638673671957897362),(1499,837768498281513018),(1500,1085497267535028369),(1501,71939498793112749145948328),(1502,864790096045736000),(1503,824256600088977543),(1504,76171219038350535755694252),(1505,102816283992218),(1506,1071980970490773638),(1507,1094505567106941094),(1508,1094505567107219622),(1509,8634076146023963771018),(1510,71937949244090909535092874),(1511,1134992874514653275),(1512,123159598211216),(1513,596759038582136557562832109744),(1514,16174882992),(1515,8264979100320718872634),(1516,227054520451086),(1517,9298244511517398925481),(1518,1504261105521393678),(1519,112163206635673),(1520,23623114769),(1521,129208187142310),(1522,8670969634721742692491),(1523,8781708649256550097071),(1524,589330187723269991831885406374),(1525,16175169712),(1526,1974445),(1527,914332989407846546),(1528,132506722107568),(1529,16376537257),(1530,122609976402086),(1531,824194469158313998),(1532,8191345281055680061597),(1533,13355929156955920621615),(1534,130857051742377),(1535,8412701704141543784598),(1536,8043744303020015943879),(1537,1508732266602610702),(1538,1855545175863328785),(1539,1914091971019145233),(1540,1135035757280059467),(1541,134702456807590),(1542,100617059385486),(1543,1089973376687440038),(1544,1071957328440713389),(1545,436899747497435162),(1546,76171219038350531997565097),(1547,71939461899624601726845095),(1548,125909115519128),(1549,1818799),(1550,7121262966551994310710),(1551,68917073739262014017216666),(1552,19193520150),(1553,19193520154),(1554,8412728729038447370434),(1555,1067476271016509584),(1556,8265105230254524530832),(1557,123159665287320),(1558,4612122917624391098390),(1559,235853633560605),(1560,1134986279256858705),(1561,702640713217220636),(1562,62128917061679),(1563,8781442908838572515472),(1564,119860794843274),(1565,12282405014),(1566,8781708650907428405452),(1567,1071985919300223194),(1568,130857656164570),(1569,76170591740922749298327632),(1570,132507124932784),(1571,12282093703),(1572,13356005721448725102634),(1573,68915413320611904489668742),(1574,8855400979032927903791),(1575,71939794188743396533059756),(1576,1090001967412740294),(1577,1099011915781652647),(1578,1900725),(1579,127555631227030),(1580,133602945179814),(1581,12282380463),(1582,133602945179823),(1583,76171182144862937689718954),(1584,39549157744366023161490262293113553030),(1585,70730536269184798213693594),(1586,133055941099616),(1587,8560253130484934369414),(1588,981870491076845706),(1589,1013430877135913114),(1590,71939498851665591682850984),(1591,878304191180750906),(1592,118209782366361),(1593,133603213631657),(1594,15973703895),(1595,13577366650333239312401),(1596,124806650757288),(1597,8412557571359201657000),(1598,564559297457987292910505246854),(1599,8412526040113757872262),(1600,1089950282312196177),(1601,500184299868763656465291255862),(1602,1099011914909573335),(1603,123615100178949695544115210),(1604,8191345281055143190685),(1605,15680295474736128458800),(1606,8412557571359201624221),(1607,68915671624569631903293594),(1608,129758144315562),(1609,133603213631623),(1610,8412557571358731862166),(1611,8412557571358731853959),(1612,8929287105995609694383),(1613,28790628449),(1614,1013427574037168262),(1615,123705192759430),(1616,8781492450084345192587),(1617,8781474434036232470663),(1618,1071952930192801931),(1619,8781713157803979694253),(1620,118209782366355),(1621,1026923531660001430),(1622,15200680128819680116784),(1623,8781668110261558780038),(1624,8929061901823508865193),(1625,118209782268039),(1626,138554706919593),(1627,193522435891291),(1628,1004423126850265222),(1629,8892294512816187367510),(1630,1094495120404078731),(1631,1053941280395296874),(1632,100617059377302),(1633,1026919682631098536),(1634,626470506440729337864754954384),(1635,132506923172013),(1636,119857236893723),(1637,1288149350664855566),(1638,8892402624496347234472),(1639,16980533480),(1640,1008926170479853643),(1641,819735405792378995),(1642,8892375602898583011496),(1643,1085491767225467048),(1644,16175194158),(1645,6368958896100904042723409526079528),(1646,117657945169943),(1647,8633913996085943459883),(1648,123157517066336),(1649,1008905284121591904),(1650,589330187723269991831885373575),(1651,837755298705260571),(1652,963872585039691799),(1653,117659959230487),(1654,100953939833753197487767566),(1655,3357573160184586780686),(1656,564555065922452710034360025104),(1657,132506722255014),(1658,508960090381213718),(1659,183623408468015),(1660,175929444278319),(1661,175926222970905),(1662,8412557571358731714695),(1663,1135039063398908045),(1664,1103505068974841952),(1665,292764765258956817),(1666,26391433494550),(1667,8265145768141748887575),(1668,1099011913835569335),(1669,157242444013582),(1670,130855172645030),(1671,1585335795895246939),(1672,123315045737123898500644930),(1673,8781695138458473472194),(1674,73147908243494456064647314),(1675,100609676410927),(1676,53332153073678),(1677,64684431138816591129526358),(1678,19194372122),(1679,129207851728951),(1680,8966117539901095764115),(1681,212947450041573385342862573574),(1682,7895909093815544946774),(1683,7707845546062019345559120375455830),(1684,7896071257492762812480),(1685,963856087936098331),(1686,12282150958),(1687,1999089),(1688,1013430326238879898),(1689,133606434791593),(1690,12281298967),(1691,76171219038350535755694251),(1692,8929048374529670332503),(1693,23624032353),(1694,8892402629996791070865),(1695,519991340534124161365844213847),(1696,76169226542262354284093593),(1697,1071953480082833423),(1698,1085492869623062722),(1699,100617260638361),(1700,265735469504053262),(1701,123709420126232),(1702,16175055023),(1703,35737282199569),(1704,1094505567106998442),(1705,106114684526737),(1706,7896075755043330637840),(1707,589330187723269991831885389990),(1708,16241836119),(1709,623994626362140546422162161833),(1710,623994626362140546421893701777),(1711,55011880739619908927012888),(1712,55011880865736093803929665),(1713,1008909132881461335),(1714,138554706460759),(1715,71335294353921087464898728),(1716,133051376656412),(1717,100065759387672),(1718,128105319366710),(1719,623994626362140546423303012521),(1720,623994626362158579513577275441),(1721,131951059804241),(1722,128105386942614),(1723,1099001469213524120),(1724,1085498366040023185),(1725,8781492448434943303822),(1726,8855491055974015909902),(1727,157236001628185),(1728,8781474434036165386382),(1729,9335147000265929572564),(1730,68916815309192502525001883),(1731,8855256846250518388783),(1732,1139533863577780320),(1733,8892357563211104788625),(1734,238048629874705),(1735,35737282363409),(1736,626470506071753907499162607761),(1737,508966138030858287),(1738,9335119957225339363481),(1739,13691797657),(1740,8707921671313585160331),(1741,594277414445512959318232326191),(1742,133057014005847)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576232,get4 s2576232 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576232 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x446cfc18b05a5 0x31ec0d68da18016 0xc2461a8d9b1772 0x25cc4b88d95060a) (w 0x3d467e4d958046 0xfbc41a4cfd92e2 0x50c694869a9b47 0x23c1848cfd0f62)) (q (w 0x8c4b984431b2a 0x34a626b8d968d37 0x21fc6cac25317ed 0x20bc0478d891b22) (w 0x6044b8869b108a 0x110c27d82a70616 0xa9e315892b0046 0x249a34dc7670b91))) (q (q (w 0xd9e1b2836709da 0x289a3b3c46f09f5 0x2932374ca250dd2 0xe7c50f4a2587de) (w 0x36964f28160949b 0x369e3af84b10ea1 0x1a9445b82cb0465 0x1e7409188729b53)) (q (w 0x289c47e88cc9b57 0x89c13b8bea9b5b 0x1c8c66182f89b5f 0x260416082329b63) (w 0x944356892f0cd2 0x1ff43a783f11616 0x1d9c27c882b0583 0x2606011808f054e)))) (q (q (q (w 0x26046d9c46f10b9 0x94c5504981854e 0x1e444348b0d048e 0x1d9c27c8aa19056) (w 0x26040b38db31b6b 0x199a6dbc023054e 0x20f41828d910612 0xdac5154db990c2)) (q (w 0x8cc1ee85bd035e 0x1aa445b894d12ee 0xfbc129832d0d4a 0x20ac0478db910ca) (w 0x12cc04f46a98c56 0x21cc449808f02c2 0x2d5a515c79d1b56 0x361417c409f813e))) (q (q (w 0x11bc3544d859986 0x12fc35c4db39b66 0x36cc4c044c38986 0x260615380231b6e) (w 0x1a9a6d9c4ab0a05 0x60427d813f1a82 0x2606011898108de 0x26064c0830b0301)) (q (w 0x2a8601181671541 0x20ac5508db91899 0x2604153802310ba 0x2d7c16c42a788de) (w 0x2d5a550c6ed1303 0x3bc6a74b5f8cd2 0x304a6a0c8010ea6 0x1a044104c138266))))) (q (q (q (q (w 0x2c9c6a04db7904a 0x18443fa4d418042 0x36ee59389429b73 0x20326dec2a70042) (w 0x224a6afc6111abe 0x22626dfc84d161e 0x7ac6df82bf0e12 0x91c12982f10c1a)) (q (w 0x22a448786a5065a 0x23c09081610cc2 0x36e430888050f0e 0x59c01181051abe) (w 0xa9c0108dbd1286 0x2a842824dbd925a 0x9441f880890226 0xa9c6de80230e8e))) (q (q (w 0x14041f484c29543 0x24e447d811f0a0a 0x3706355832c823f 0x20942628c351b6d) (w 0x94c4104db78f12 0x17f408f8d2f1b82 0x23c30688231b6e 0x206c55081670f12)) (q (w 0x8401187ab1022 0x234c50d4aa1854e 0x2faa6dbc9e50512 0x26ac23e8a0f184e) (w 0x3692613cd17048e 0x1e7444d8ba3098a 0x7ac51d884c9b87 0x336c23e8553161e)))) (q (q (q (w 0xaf431587970f3e 0xf8468c4dc592e2 0x91c6e18a0f1b8f 0x372668b8253011e) (w 0x309e0118c2702ce 0x1c8a6e5c3f11a31 0x157c30a89ff062e 0x44c23e82d5198a)) (q (w 0x136c68b82471356 0x13ec4b8862b0302 0x846de8c270046 0x146c4a34181854e) (w 0x7ac14488991126 0x243c17882ef0c1a 0x33165d181610cc2 0xbc40f587091b7d))) (q (q (w 0x1a941958dc50242 0x25c433088a9121e 0x4844c9879e9b7f 0x33143068dbf02c2) (w 0x924126808f0046 0x264e68b824704a6 0x8c613818102ce 0x2a846de82a70042)) (q (w 0x2a862a78ae48303 0xbbc19582ad05d1 0x1984454890f0d4a 0x59c3ca812102c2) (w 0x924128824d0ea6 0x21e415e810517ee 0x9445fb42e98f82 0x8c04782e895cb)))))) (q (q (q (q (q (w 0xa9c0c088191b7a 0xba60ed82808303 0x1d22613c1bf181d 0xb62662c82f1b96) (w 0x1a2411981af0226 0x36fe09081610cca 0x34641f78b0f1069 0x36fc12388291062)) (q (w 0x23c66281670f16 0x20bc6de80210046 0x6061538181101e 0x602153c90f0dfd) (w 0x91c507418188de 0xcb411682f0998b 0x2c6a116c6ab0d3e 0x2b9258dc6650d12))) (q (q (w 0xcfc2a14ae5810a 0x1d40544dbd868a 0x11f451d8afe9b7f 0x346e09d8d1a9b8b) (w 0x372e0038009028d 0x18ac11381fb0aed 0x46c21f80c29b9b 0x10fe18280108187)) (q (w 0x29a6c2c7231b09 0x2c64780730436 0xc0c0208519188e 0x2c9c04782c09b9f) (w 0x18443d442c18046 0x4fc1838db09ba3 0x18ac4b64dd392e2 0x15431a496d92e2)))) (q (q (q (w 0x18d635288a902c2 0x23c41968dd581d2 0x3400d896d0d0a 0x375e3fc87a705d6) (w 0x37526ecc0170f51 0x1a14478832d01da 0x25b40098dd881db 0x1e9c3fc8dd701da)) (q (w 0xc0c6e981a10c22 0x524240808f05d6 0xc0c183866692db 0x94c6ad88649ba7) (w 0x20f44b8862b048e 0x3ac31a4d5b8342 0x1a14478832d01ce 0x1ee43fe8dd31ab6))) (q (q (w 0x23c175896d1076 0xc2c0a484810046 0x157c6b840e789f6 0x643ad80ed0026) (w 0x33f463d874b0e7e 0x18ac1838ae5186a 0x524240808f05d6 0x4fc353897312e2)) (q (w 0x363458540ed8046 0x8c076874f07e2 0x25c464640ed8616 0x58c06e8caa8293) (w 0xd042be8bda8c6b 0x18ac0cd81910dd6 0x2e7468a84a692db 0x2c4030838d15b6))))) (q (q (q (q (w 0x25b4009806d014e 0xbd461a8d17048e 0xa7c4b9830b0606 0x25c409f8dcf0d4e) (w 0x3b40a480450342 0x39c09f80230d4e 0x33c2036c4fb0302 0x3562073c00b002a)) (q (w 0xfbc6b640ed8dbe 0x356468c880d199e 0xc246d841498c22 0x35840a4496d860a) (w 0x2c2e0368023011e 0xb0458586a91b69 0x1c8a160c06d0046 0x9446e046a9856e))) (q (q (w 0xb40614b0b8032 0x30e07a8a7b05b2 0x50c0b089391615 0x2b9400c4b9d823a) (w 0x2a9c5b085ca991b 0x8944d58069154f 0xbd468b82270442 0x25c3158c8d064a)) (q (w 0x13ec5ce86a7052a 0x1a6a646c023011e 0x91c4d5855f0026 0x31ec5728d170032) (w 0x2e743538c8d0612 0x13ec011808f0c56 0xb04061897112e6 0x34fa34dc18100da)))) (q (q (q (w 0x2e764b984990286 0x2612646c1db1601 0x89c1108d190c1a 0xa7c3158325186a) (w 0x30c5ce86a7052a 0x2ee2192c08f09f6 0x26c37580a700fa 0x4c6c88d9a930b)) (q (w 0x30d40228247130a 0xc94184896d1a2e 0x25c4061869b173a 0x13ec011818112e6) (w 0x1ac2022c2c100da 0x582192cd17186a 0x24e428180a30296 0x36346e086ed0c92))) (q (q (w 0x28e047825107e2 0x28c3a78d911899 0xa5419283090cce 0x30c47b81430d4e) (w 0x1e4441e886112e6 0x13ec03682c1008a 0x3332022c0230302 0x2f7a036c62b18f2)) (q (w 0x28e0cf80411b7e 0x2bca0a5c1330fe9 0x104058822307a6 0x1cc0ce808f1b8e) (w 0xc960068dd08583 0x3462324c07515e5 0x23c01086110dee 0x46a34dc0450046))))))) (q (q (q (q (q (q (w 0x28c0cf80410062 0x1a6c4c6831d01ae 0x124c24d83250582 0x350427d813d0272) (w 0x60401180450042 0x67e30888048147 0x19a419687ef1b0d 0x34ec05842c18d5a)) (q (w 0x18446143258082 0x11e05880ad008e 0x1bb4192819d1a76 0x89c11080d90582) (w 0x2bca160c07302b6 0x3642ae432589b2 0xc940ad82c10442 0xb0603984fb0c56))) (q (q (w 0xb0406a82b515e5 0x67c047807309f6 0xd142d042c18046 0x8bc0ad44938c56) (w 0xb041928649045f 0x6046a0819f0146 0x8424984fb0046 0xa9407640a3808a)) (q (w 0x3b618b81390932 0x45c63c81db0161 0x333c4a382b9071e 0x2bcc03a82b51ab2) (w 0xc644938317054a 0x56a08bc4fb09b6 0x249c08b80d50c92 0x36ec07684fb09b6)))) (q (q (q (w 0x60427d84930146 0x303a051c0450042 0x68c52e82d30bca 0x34bc507828103a6) (w 0xba42e340ed8c56 0x56a08bc62b0b96 0x46a06cc4d501b2 0x1c8c6d0419f81ae)) (q (w 0x36c0eb8cce8503 0x56c08782d505b2 0xa0428c819b00e2 0x46a038c4e912e2) (w 0x3cc00a82d903aa 0x2c6a038c07101aa 0x4e40b0819d01ea 0x26aa087c11d027a))) (q (q (w 0x89c1108d1717d6 0x311c053411b8046 0x43c0ce82470082 0x43e039813d0272) (w 0xf844ee80470339 0x35411382211a32 0x3646cb82b509b2 0x8c0478971021e)) (q (w 0x3314375404780e6 0x346438e8d1707c2 0xd043c28915109a 0xd140068013002e) (w 0x366011808f0c56 0x11e06c80470235 0xb64005802d033d 0x365a016c0f50a32))))) (q (q (q (q (w 0x63c6cf410f81b2 0x67e09e81390237 0xf2c08b88a31a2d 0x43c26c822f07a2) (w 0x11c016819f0046 0x8ba087c0d912e2 0x43c6cb807509b2 0x364023802d033e)) (q (w 0x25c4038404792e2 0x365c016819f062e 0x251a016c9710632 0x243c1798d390512) (w 0x7ac08e81610cc2 0x1e143d686f1094e 0xd0c00980170682 0x136c0168345001a))) (q (q (w 0x28c04784fb008e 0x8401181810c56 0x357c010402d808a 0x18640478148808f) (w 0x840118105008e 0x1d1a023c02d008a 0x3724011407195ca 0x3662598c128147)) (q (w 0xc6a087c59917d5 0x135c2cb86290576 0x2c2a087c10f1b2e 0x24e40878013002e) (w 0x26ac39e812102c2 0x1c468b824704a2 0x31ba038c023011e 0x94c410810f0026)))) (q (q (q (w 0x23c08f8dc1048e 0x1eac408881b0f12 0x13ec03889930046 0xb402380c30146) (w 0x11401080230302 0x1162588c12805b 0x11e16182c51a09 0xcbc038cda91161)) (q (w 0x11bc01640a3808e 0x30e1bc8be2805b 0x43e0c281830469 0x22a448786a50515) (w 0x2c3c3a941178cc2 0x91c129825110fe 0x23c5fb884510f6 0x8c016885d1286))) (q (q (w 0xbb45748234805b 0x18ac28d8cae823f 0xb6237802c8293 0x2d120c0c93110d1) (w 0xe6c24441838c56 0x184443241d58916 0x201a145c809045f 0x20244a483ef0c8a)) (q (w 0x1bba152cd590c22 0xae6008800b002a 0x2c4057805900f9 0xc5c5db40598b96) (w 0x35a43c8407d8632 0x25c43158d5c8583 0x2c00a86ea8587 0x213c48b42e98022)))))) (q (q (q (q (q (w 0x21c2192c7cd110e 0x313a1c7c8970962 0xe6e3158577043a 0xf2e2f580830bd9) (w 0x454579806f014d 0x124e3008d2e822b 0x126e2a9862b15e1 0x154c2c58aeb11d9)) (q (w 0x172c13b874889ab 0x168631583e107e2 0x24b22e3c4810ecd 0xb42e3882d09f2) (w 0xe6425584a68b8f 0x126e237849a8c93 0x1a6e41584f91059 0x2962358c5e50c2d))) (q (q (w 0x91c68246ef83d6 0xb5450980dd0f5b 0x17940d781bf177a 0x126c2a585ff0c02) (w 0x1f7431585531a5e 0x126e01685c71052 0x23c27c8d191055 0x126c41a83ef0fba)) (q (w 0x1d9c27c8cb91282 0x171c4ee847d105e 0x12cc3c5402d805a 0x171e1f78d188937) (w 0x1682461c59714ed 0x245e1f788350b32 0x330a498c4b31421 0x183c37049858436)))) (q (q (q (w 0x264e27c885c931b 0x296630b8475155d 0x2eda557c12102c1 0xc34199822104f2) (w 0x11bc3fe4ae582d2 0x1a42574cd590c1e 0x2ba44058aeb88de 0x2c2e5af86dc95d3)) (q (w 0x48c3234b0f9262 0x541544b1b873e 0x23c5574b458e46 0x2e7640f879b16bf) (w 0x2ee640b808f1995 0x31e25efc27518f1 0x9ec5fbc313061e 0x17f41e54c4d8666))) (q (q (w 0x31be574802d061e 0x32be25988f916ad 0x11bc662cb270091 0x2fda678c173199b) (w 0x31bc6678cfd8ab6 0x1512637cae9005a 0x18ac19981db03a6 0xb41808c6e9a2b)) (q (w 0x345e39182a898df 0x34e630082b30bd9 0x1b613a827b00da 0x9d4036849318f1) (w 0x2ba4016833304f6 0xcc42a98bc080db 0x1b46378bed0c56 0x2d5c5dc406d805a))))) (q (q (q (q (w 0xccc3088c1c8663 0xb41868049164e 0x2d2c1524d3b88de 0x11bc02481810c22) (w 0x167c10382471a76 0x1b401683330442 0x114c2a5420798de 0x7ac44942a583a6)) (q (w 0x235c4124b4b9042 0xb467882069a77 0x14ac2048848840f 0x199a204c36106ca) (w 0xbf4424cd8509f2 0x33c63158c4517b6 0x1c8c2f9849905f1 0x1ff269fcc791986))) (q (q (w 0x8cc0b182cb164e 0x1414376892f0cd2 0x34fc13c8d73011e 0xccc12382fb09f6) (w 0xb423782fd12e2 0x1b41038ae90046 0x218c26281b09a7f 0x60443287910e9e)) (q (w 0x6c66b9876709f2 0x6c26a0c7191365 0x34fc0b481731256 0x18ac637820700da) (w 0x2f2036c023005a 0xc3404487950242 0x9d413f8ce30ea6 0x2064199824704f6)))) (q (q (q (w 0x23c09084108363 0x81e0f581690f2a 0x206410386930665 0xc4c671441190fa) (w 0x2e92208c30f0822 0x340415985ef089a 0x2e7c04488ca8d27 0x9cc6714ba58ea6)) (q (w 0x91c3498ba5168e 0x21fc20888830666 0xb440c82070362 0x200443e8ae90046) (w 0x240c67141b180da 0x25e2103c2fb05fa 0x227c32286111326 0x220c5a382ff173e))) (q (q (w 0x338a208c02d0602 0x81c43f841105fa 0x200443e802d05f6 0x6c2103c1b100da) (w 0x2a02208c02d0602 0x13e443586939616 0x1044441892b10ba 0x81c0b48795011e)) (q (w 0x18ac036887d0362 0x1e62036c023005a 0xb5407982810242 0x6b417882ed0512) (w 0x1a2404782308363 0x2edc0f581b10d3a 0xc4c1878315197e 0x303a0d8c333048e)))))))) (q (q (q (q (q (q (q (w 0x76c0e98207999e 0x1046199830f0362 0xa060d680150501 0x2a8c2ab811103bd) (w 0x44c5514111837e 0xc4c18789710502 0x1b401680230822 0x68c0d382848823)) (q (w 0x264e0b98ab08d3b 0x1e6c5ce84c513c9 0x154c2e44ab1912e 0x2f6c1598281044e) (w 0xccc3158c451a8e 0x2ba6208802d00da 0x34ba204c62b0811 0x10241408b0b8576))) (q (q (w 0x9ec13a84111326 0x2ba6016806d15d2 0x3502637c2b71a5d 0x7ac4448b8f07de) (w 0x2b941408cbf0fae 0x91c1108b47061a 0x3412572c1730666 0x34fe0d78c3b01ba)) (q (w 0x2b946a0c32312c2 0x5cc1998221048e 0x1044016806d0046 0x23c1d94ae595d2) (w 0x1ca40e982d901ba 0x35cc01181690666 0x243c0f5811e9ab7 0x47e33286890cc2)))) (q (q (q (w 0x58c08f8d191029 0x2de26aec0dd01f2 0x2dfc4104b7983d6 0xa240d78b7916ff) (w 0x35cc6ae82d505b2 0x32b44104d5f811e 0x8cc5bc88b7104a 0xb5416c8289035e)) (q (w 0x23c6b98d5f1aba 0x2ba45728d5b1562 0xb403680230822 0x24ac17d8cf08823) (w 0x2ac617f862b0666 0x9ec572c2fb0501 0xc042048ab104ea 0x1044016806d1326))) (q (q (w 0x1044180802c8813 0x2ba61f786449563 0x32fc3cc8889098a 0xbf412382810fae) (w 0x5cc5a382fb0666 0x131467a4cad85fe 0x2194434879119e3 0x32aa6adc0dd01f2)) (q (w 0x13e45154885910a 0x1d5c6554a2b90ca 0x21a2515ca2b04aa 0x25e427c88651a4e) (w 0x1a2c49b88fb0a06 0x221451582330d0e 0x24ac6ad82d9035e 0x35cc315833305fa))))) (q (q (q (q (w 0x221617f8cad011e 0x76c0e98ad514b1 0x221465682fd050a 0x1b420884091562) (w 0x1e52142c02d0046 0x1e52204c1690da2 0x2f4671830d0242 0xccc110824704f6)) (q (w 0x1d4c044811f0812 0x3e46ba44119326 0x2f0417d885d19c6 0x18ac19982fd1256) (w 0x221617d8ce28da3 0xc04368827504f6 0xb401184111032 0x47c204441190fa))) (q (q (w 0xccc0b98753011e 0x18742e98880823f 0x1c1c39b8bfb0e16 0xacc4418b8f0b02) (w 0x2d1c1398ce30362 0x47c12381eb02e6 0xbc20d8c87d1032 0x1a1c3ca890f0242)) (q (w 0x22444188db062a 0x91c0d88753174a 0xb440c81eb023e 0x1b4208887f10fa) (w 0x25e208fc2850046 0x2e7c44f864509f2 0x220c495817310ba 0xbfc31583010666)))) (q (q (q (w 0x9cc44241b1805a 0xb4a2e9c173168e 0x174c39481d31ac6 0xc0449546d1805a) (w 0x21ac27c885d0da2 0x6c42e987531636 0x21fc08f82ff0f2a 0x1b4142887d0822)) (q (w 0xe6a036c02d0c56 0x31341cd411f8a5a 0x170c66a41b18b16 0x8841868c790736) (w 0x2c2c191428584f6 0xccc14283330442 0x6c6016806d0362 0x5400883cb1319))) (q (q (w 0xe6c29686230016 0x8845a38c1d17ee 0xa16016830f0666 0x3332208c36b17c5) (w 0x256a142c06d050a 0x2e7c3a981210822 0x1e545a381db03a6 0xa1440c8ce310fe)) (q (w 0x8840368315061e 0xa1601681b10666 0x3564208c51b1a71 0x14b466145d38092) (w 0x18ac63c839b18be 0x1c2e0778cf08da3 0x174c3688b47164d 0xccc110806d0092)))))) (q (q (q (q (q (w 0x11bc14281b1005a 0x34e468a86d08ba7 0x200430788810a36 0x8840d882850ba6) (w 0x6c6016806d0666 0x18ac2c78aa712f5 0x6c40b98cc4850b 0xcc43c445d3805a)) (q (w 0x174e23785d28663 0xbc2147c121051d 0x1044191472983c2 0x22041198247050a) (w 0xbc417789a1007e 0x210c3e088791406 0x16e201fc8191002 0x15e42bf8be30a9e))) (q (q (w 0xe640f081af06d6 0x191c118823312b6 0xfc43f889f173e 0x199448789770d12) (w 0x1d4c20481210cc2 0x23c2e988190f2a 0x18ac0d8816902e6 0xfe016802300da)) (q (w 0x15f4375828f0031 0x2c00a80110572 0x31e4627852d1986 0x20f200cc62b176e) (w 0x21243158d6f08de 0xccc17e892b05f6 0xc0417f862b188a 0x1f5c2e187d28363)))) (q (q (q (w 0xbec6b38ce30572 0x9d4501897105fe 0x36120d8c1b104f6 0xa3e63c862b187e) (w 0xb403681b1007d 0x60c61f8cc28363 0x1e6215ccc790c56 0x330c33388890e16)) (q (w 0x1f5c1478c5f09f2 0xbf45aa8c7919c6 0xbfc315830105f6 0xfc016802300da) (w 0x5cc5a345b98362 0x76c6e286168b87 0x77a2e9c1a30c56 0x24bc1198119035e))) (q (q (w 0x140c51286ed0a9e 0x21a43a784c504aa 0xccc49588650f22 0x35cc047862b0ba6) (w 0x251418085c305fe 0x8c036876709f2 0xb42dc803f0362 0x31141428280807f)) (q (w 0x47c39141198c56 0xacc08c822118f2 0x4646a383328233 0xb4036803f1326) (w 0xb4c06e81af0f5a 0x8c4c9811905aa 0x466016806d007e 0x2fdc1cd852d0501))))) (q (q (q (q (w 0x3414011411f861e 0x6bc16a80dd048e 0x47c36889610566 0x464016806d007e) (w 0xc4c08f41b18442 0xa161598d46823f 0xb4c53d80f30315 0x5f45b345b985aa)) (q (w 0x48439e417d85b2 0x174e5d182550e8e 0xf6a385c08f01a1 0x6bc38585d31806) (w 0xe641a085b902fa 0x89c10e897b1b32 0x18ac6b982850da2 0x5cc04781690232))) (q (q (w 0x47c01181b10666 0xb4036803f09f6 0x153c0d78be2823f 0x1a241b585bd0466) (w 0x484332895b12ee 0x1e5444f8b9f0812 0x47c40c887f0ea6 0x5cc04781690232)) (q (w 0xb403681b10666 0x35cc503411f8046 0x191a0bec173011e 0x5f443f875312ce) (w 0x25ec189839912f2 0x13e463882b30032 0xccc0b48173023e 0x8c31581190362)))) (q (q (q (w 0x66016806d007e 0x298a08ccd2b1029 0xa3c1b0852b18ea 0xbf41408c79035a) (w 0x6417f862b05f6 0x66016803f00da 0xfc00c8aa509f5 0x5260a48c0e823f)) (q (w 0x5a61a083af0335 0x5220bec1bf05a5 0x13e40df85190346 0x64036803f023e) (w 0x9ec0888332823f 0x366467f80688223 0x2b440cd81430406 0x68431583010222))) (q (q (w 0x25cc55284fb02d2 0x170c04b811f0a32 0xb4036803f0032 0xc4c18782808033) (w 0xfe6db82cc805b 0x1b644d879d1042 0x25e00a8c791a2d 0x54008800b0f7d)) (q (w 0x6fc2ad82068223 0xb4180830f023f 0x52644482e8805b 0x35fc0cdc3ef1429) (w 0xfbc0908a168363 0x1d843be876b011e 0x46608c8c22840f 0x8ac00c8c190059))))))) (q (q (q (q (q (q (w 0xfbc467428589fa 0x13e41b3802c851f 0x35ca016c4fd050a 0x21bc088428582da) (w 0x19a468582328223 0x35cc28242e9925e 0xb618a802c8813 0x20b446b8309101d)) (q (w 0x19a46bf882b09f2 0xfbc4d445198dda 0x203a295c62b07c2 0x146428245b991ae) (w 0x23c28cc76d122e 0x13f41158019005a 0xc0c2dc882c8b87 0x16e66bf882b09f2))) (q (q (w 0x13e441688d711e5 0x1b463348d7f1056 0x1d2413e85570a55 0x14141f783f1106a) (w 0xc5c5de86d10dda 0x23c3b686190b86 0x13f41158019005a 0x8ac00c85188b87)) (q (w 0x2d5c34d451989fa 0x4844bf469b9afe 0x20d4389880f1066 0x14041f784ab060a) (w 0x1b8c330890f0a0a 0x170c3c5869b1152 0x8ac00c876d011e 0x162368c02d09fa)))) (q (q (q (w 0x1d2413e852b03ba 0xf841f783f1106a 0x1b445de85050c56 0x146434d88a90dc6) (w 0x23c2e1878b02fe 0x8ac00c802d0eda 0x1d5c073402d89fa 0x2c4c10f8a8280b3)) (q (w 0x776047833081cf 0x4665dc84f90231 0x25e427c8d2510d1 0x19a408c433189fa) (w 0x146619885010dda 0x30c2295cd7f0ec1 0x170e28285010962 0x1a6e44d84c50f39))) (q (q (w 0x1b4628082070362 0x2c02303c6070dd9 0x1c2e0e981db15aa 0x16942538c4f0769) (w 0xd8c21a800f018a 0x11fc27d81011aee 0x14d4697855908aa 0x258416a8a7b0c2e)) (q (w 0x18ac0d382b30576 0x141439c86d08eaf 0x8ac00c862b0a32 0x4843b5451989fa) (w 0x1d9e6118d7f0ec2 0x146437686690232 0xc4427e822b0032 0x1b208cc2270442))))) (q (q (q (q (w 0x140c1f085cb144e 0x2e72036cbcf0c56 0x122c0f5839912f6 0x24240ee813305e2) (w 0x1bb437186690c86 0x4642408bcf00da 0xa041888221044e 0x6431589710eae)) (q (w 0xa02036c4fd0456 0xbec17e811992e2 0x1242036c06d03bb 0x273a28cc4b113ca) (w 0x1eb6315875784f6 0x1d5a3dfc2791aa5 0x18ac282840907c2 0x25d45bc8d7c8813))) (q (q (w 0x33a423f839902d2 0x18ac27e84f9094e 0x7ac2bd887082d3 0x21041768aef03c2) (w 0x55c0b484fb102e 0x10f419085e50542 0xa2430b8b010666 0x6bc0eb81bd03a6)) (q (w 0x47406e82d905aa 0x643158c2302c6 0x6940d184fd0456 0x19a4321808f05fe) (w 0x1b43df84090dda 0x185c22a8d7482d3 0x24dc0d98d3a8813 0x170c37686e50cd2)))) (q (q (q (w 0x120427d84090bea 0x13f43df808f02d2 0x1c2a0b4c2ff00da 0x1eb434d44098346) (w 0x140428283ef07c2 0x1c2e14f8cb48b87 0x19a4611811d0d4e 0x5a419185c30dda)) (q (w 0x1b603681a10346 0x5a63d0808f16ad 0x25022e1c961181d 0x20b441a84f90926) (w 0x140428284b107de 0x23c2dc88a90dc6 0xb403688390eda 0x1a9e27e822b0032))) (q (q (w 0x16841f08223141d 0x23c0d888351a32 0x643b684f90562 0x20b2158c4fd0456) (w 0x203c41c82b10a32 0x2ef4353831e8563 0xac6016806d0562 0xe641cf80e71065)) (q (w 0x1314181878a863f 0x20ac4f28d7e8a33 0x8ac00c876d09f2 0x2d5c3c545a189fa) (w 0x20b404789e50b72 0x1db441c85190b42 0x8ac00c802d00da 0xc1c3c5451989fa)))))) (q (q (q (q (q (w 0x1a9e41c84c50b73 0x8c411a81cd0369 0x19a45ab85b8839b 0x1a9c41685010dda) (w 0x2c5a2dcc02d00da 0x16e23abc1610dae 0x2ef435385a1011e 0xac4016806d0a32)) (q (w 0xf8416180ec8563 0x23c0d88d19106a 0x1db415881a11052 0x8ac00c802d00da) (w 0xb0c3a440ed89fa 0x140c51383f1106a 0x12c424888a90dc6 0x3b441584f9105a))) (q (q (w 0xac40d088291072 0x3b6016806d101e 0x2974161ca3f1591 0x110c3158941037e) (w 0xb403682b10a33 0x1bb433486348b43 0x20b425888310a02 0x20ac27c808f1072)) (q (w 0x684016806d0b42 0x522016c0ed0562 0x18b42d486d1061a 0x16a414286d080db) (w 0xfbc036862d139a 0x724080406d8a0a 0x1b2076c2d305aa 0x19a46bf406d820a)))) (q (q (q (w 0x1c8a036c06d0dda 0x6c444d428592e2 0x442158c62d0b52 0x1f3a2d0c311061a) (w 0xeca2dcc327005a 0xc8a31ac08f1ae6 0x68c2dc86350f7e 0x186403680e50342)) (q (w 0x251a31ac327005a 0xc3c5fb86a78e46 0x2262368c5fd13fe 0x35dc36841b18362) (w 0x280c4b881b10bfa 0x1834221810509fa 0x1b6193802d00da 0xac6193802d0561))) (q (q (w 0x18345018a750361 0x18d403682b10f5b 0x14f452f801480db 0xa7c56a82fd01da) (w 0x1f3c0d840ed92e2 0xc9c016862d01da 0x1b43068443020a 0x3b6076862c8363)) (q (w 0x68c63987ad1969 0x271a036c06d0362 0x68c61341b18062 0xc9c0168a568563) (w 0xb4c29e85f28c6b 0x1f4e29886b08f5b 0x221616c854108bd 0xb3c479c4570a91))))) (q (q (q (q (w 0x1eb43e98c850c2a 0x24ae44289178842 0x310c12382551aa9 0x18d443185811196) (w 0x2054432808f07de 0x1b43e784fd10d2 0x18b24a2c327005a 0xc9c01684211256)) (q (w 0x294c432492b928a 0x1b8c58b8a2710c6 0x124433088a912a6 0x21a440a81330962) (w 0x2a2416a494590b6 0x114429b82d892b7 0x256c190861712e7 0x1854479498d8c5a))) (q (q (w 0x1eb416787d30bd6 0x2514316898d110a 0x24ac193802d00da 0x14fe29f845e91e7) (w 0x852190c3210c2d 0x4cc43b42158962 0xc34625492b904a 0x4cc3a349458622)) (q (w 0x245c4ad87ac931b 0x276c316829f01da 0x3ec07e819081db 0xa7c0be80ec922f) (w 0x414193802d11e6 0x14dc62a8b0081db 0xb4c193802d0c5a 0x23ce0478652820b)))) (q (q (q (w 0x1a824c9c11d1459 0x412350c4c50242 0xeac4f4410581da 0xacc06d49a193d6) (w 0x4160768105018e 0x1d724d4cc571601 0x14dc31649cd87e2 0xb416c89a9139f)) (q (w 0x23c5d049e9864e 0x3b408289e8944b 0x20940f58896820b 0x23c1f783b293d3) (w 0x31ea515c8650767 0x14dc5804a3f85fa 0x28fc169862d05f6 0x29664b88327005a))) (q (q (w 0xb5451fc971147d 0x3b452c8104954b 0x29660d18cb4820b 0x2f62076c0ed020a) (w 0x15f2082c6e307e2 0x23c5bc4aa78406 0x6b40058c7c9563 0x19ec0e64ad18022)) (q (w 0xe8c3768639125e 0x23c1f78a250a0a 0x218c06f80e103d6 0x20ec4328a2b102a) (w 0x26840a241cd8f72 0x11ac2288aef16b6 0x25c407d80dd1246 0x140428284ab051e))))))))) (q (q (q (q (q (q (q (q (w 0xc5461088a90dc6 0x28ac06e8327005a 0x3742dc80ed00da 0x221429b8320851f) (w 0xaf452b81cd0c5a 0x16e40368327005a 0x1b614782d905aa 0x1b20e6cbd7102d)) (q (w 0x1a7a036c0ed0602 0x9ec60a40ed985e 0x4cc177428f8342 0xc4418687648643) (w 0x1dec3be86a10ec2 0x1b433dc76b0f02 0x1d1c350873c910b 0x5221fbc58107ee))) (q (q (w 0x25fa350c30d0622 0x1a845d1879d01da 0x3b644d88211126 0x1a861868311197d) (w 0x1a843cd84c5007d 0xa0201fc81f112e 0x185a350c30d0622 0x26863008961139e)) (q (w 0x174c3a38b7d0e79 0x2f21fbc3f704aa 0x1d7c090808504aa 0x2f61fb88250f42) (w 0xc8c110833302e6 0x3b401f86a11342 0x1f3c52b8971110a 0x26c21fbc327005a)))) (q (q (q (w 0x15242e9c03908ae 0xb4c30b85e5110b 0x26860df855b05b2 0x23c2e343f787ee) (w 0x1e2409188168b8f 0x1a864b886a0939f 0xccc12382731a81 0xfc07680bd02e6)) (q (w 0x18d42dc867b0d42 0xfe1fb82b100da 0x2f61ee8acf0b79 0x3b6330890f12fd) (w 0x81a139c315007d 0x81e2dc827300da 0x16741a188c10da1 0x14c423a846f0bd6))) (q (q (w 0x333c2fe855b0ab2 0x25c4193802d0c5a 0x2262139c03f040e 0x2021fbc60d0b8e) (w 0x16e41fb846f0562 0x286c45787928103 0x81c13980808563 0xbf43b2403f807e)) (q (w 0xfa040c9a105f6 0x2964552420785fe 0x1f3c3be8cf501ba 0xc9c016803f0102) (w 0x1e041038761098a 0x44583406d80da 0x18b417e82fb0f5a 0x6fc14f82d512e2))))) (q (q (q (q (w 0xbf4655408195aa 0xfc17f83f71ab6 0x1b404089710f9e 0x1b6193802d007e) (w 0x2060df81db0a89 0xfa103c8e50461 0x30ca01fc06d0602 0x21ca036cc31098a)) (q (w 0x160456f4273935e 0x11d62108a6687ef 0x29c05683910095 0xe4611588a28097) (w 0x28c22a2c4f51a0d 0x16b458945b98b52 0x39e2d680e68b8f 0x1ad203ec30b00f9))) (q (q (w 0x18ac0e146358b62 0x19ee2d68a3a8387 0x101a1abc3570829 0x18ac2e044078b62) (w 0x17062d88c16882b 0x1f822c3c5250b0d 0x6a42ae46a1934e 0x1ad65018d6e8abb)) (q (w 0x1e208ac0130229 0xd841ab4079988a 0x47e0d1811e86af 0x15721b0cc450a29) (w 0x69435a451584ee 0x44e0898114834b 0x2b4a08acd9d10c9 0x2f2c215843706c6)))) (q (q (q (w 0x1d44259873c8857 0x157610f8cc2886f 0x21f235ac1291651 0x2e9443e46d18b02) (w 0x1f860728a1a8f5b 0x1d62451c3430bd5 0x23960f58b4b04aa 0x28ae17e82fb1761)) (q (w 0x3192239c4731599 0x10241404a31807e 0x1026110897105f6 0x232a51dc1a31919) (w 0x62c5e24aa587e6 0x6b40058011002a 0x16c4011418b98f2 0xa740c74acd8c5a))) (q (q (w 0x1df43f0879c959f 0x16c44b2840695a7 0x2b4c4104adf838a 0x29e43ad4ad390ca) (w 0x902589c1791746 0x68c6584b2783f2 0x2a9612a8aa49653 0x2e623d6c7ad1031)) (q (w 0x99c2034b7d8242 0x2e6602f8916971f 0x237c33c80010369 0x3b2000c1870cd6) (w 0x2fa411e40ed8266 0x19ae5cd874e830f 0x242e513890b162d 0x2c4a5cec1290966)))))) (q (q (q (q (q (w 0xa746544b1382e2 0xa7414a8bb4974b 0x2ee60e282d3080e 0x8d25e7c18d18bd) (w 0x2ad40d94bd7811e 0xfbc1ec4ab58962 0x10fe184843e97b3 0x2fa617c81e10d09)) (q (w 0x20b2388c2010e21 0x1c94416449b8936 0xa843d247259066 0x33e0678a548f4b) (w 0x2fde06580cd0be5 0x2d8a601c7b709d5 0x13841774c1581f6 0x7f417c44e18d3e))) (q (q (w 0x2b0e14e8ac2982f 0x2e2e00781431715 0xf4a60cc3ab093d 0x50c2524c278b3e) (w 0x108c4cd4c2f8756 0x306660c8a009337 0x127a61fc2530b6d 0x1282621ca01075e)) (q (w 0x1dea625cb3700c6 0x95448d4c4d81c6 0x313e06e81529237 0x2802552c0891549) (w 0x2f3a62fc363083e 0x7ac6c74bcf833a 0x2f3e0c88bce98fb 0x1fd201ec64f0079)))) (q (q (q (w 0x2022327c80712fe 0x2bc2336c7450cda 0x26bc4344c858aa6 0x2f6a646c86310ca) (w 0x335c2a98cf303a6 0x22244288368995b 0x331658c87449963 0xd141a1801716d1)) (q (w 0xec61e083b0999b 0x19ba139c27310e1 0x84429386cb03a2 0x10b420c832d163a) (w 0x21c266ac32b0c3e 0x23c0114cf18922 0x33fe099848899e7 0x21f43bb8cd113e1))) (q (q (w 0x38c39349f19002 0x29ac48989ae9a0f 0x21fc435887d19a2 0x1fc37e80229a17) (w 0x1d4c46b84910ad6 0x1b6432386690e06 0x160453581330dba 0x21fc435887d19a2)) (q (w 0x1bf6094890c8c8f 0x2ba65848ae91069 0x221c21685851465 0x6cc31081d10f9a) (w 0x161658e832b135e 0x2ba42c289af1069 0x1bb4356839f090e 0x1b9449b86e31212))))) (q (q (q (q (w 0x1cbc13945858a02 0x2ec66a472f90e6 0x4cc4578cff05e2 0x24dc2c287c91066) (w 0x1ab433486431212 0x140437686e30dca 0x10bc11940bb8e5e 0x161604388e6885f)) (q (w 0x18b23e4c4f70f9d 0x16a45e04a3399b2 0x2c262948c3c95d3 0x140a61ecc7d0ea1) (w 0x4161f88089020a 0x29cc28d83cd1805 0x8c1d086a49807 0xb7e1f882de8743))) (q (q (w 0x1fa263ecadd1805 0xf642b3841306d6 0x1ccc4a6897d12ee 0x26bc2c083ef0e5a) (w 0x244c58b43d9873e 0xa9c3304733935e 0x85607182148fd3 0x342a489c0e319e9)) (q (w 0x110c3e780bb8176 0x11a460185d10956 0x1b46368887e99ab 0x268a66cc2050af1) (w 0x306c2d180230da2 0x29ac36c870310fa 0x21ac43e839f0956 0x10ec27583c706ca)))) (q (q (q (w 0x34561b285a29a17 0x16044d14d17878e 0x1df410a88089347 0x1dec4898806842b) (w 0x13fc371897d1346 0x306c011821507de 0x85401f8acc842b 0x10ec27584ab1a2e)) (q (w 0x9ca10ac46f1a16 0x140437289370b46 0xd942558d0b042a 0x10ec23484eb078e) (w 0xfbc439421599aa 0x85663e821499ab 0x2ea685c9690b45 0x18ac32340bb8ba2))) (q (q (w 0x345e1cf8a0a8c8f 0x1df44498d071011 0x1b9432186fe9a4b 0x34941f784ff0dda) (w 0xb469644ff8c8e 0x13fe193864709fe 0x13fc255872f10d5 0x229c68580bb08aa)) (q (w 0x110c255844d12d2 0x2ee10a850708de 0x2ea27fc49110d5 0x2ee10a85071806) (w 0xe7c2558a2114d5 0x220c6018877112e 0x2cea05dc0bb08d2 0x10742764215838a))))))) (q (q (q (q (q (q (w 0x1076539851b079a 0x1372323ca2f10e5 0x2c244e8446788ce 0x247c23345a78b4e) (w 0x17bc2268c1a8dff 0x190c01182ef0512 0x2c5c48686dd03d6 0x21f43ca8cd10252)) (q (w 0x29da397c5fd08d2 0x10ec27683cd078e 0x2a54244490d88d2 0x1bb432181330642) (w 0x1cbc28086e31212 0x1cbe25580bb0bfa 0x94c48fc4070045 0xb843ff890d10e6))) (q (q (w 0x91c37686ad0656 0x12ac41689d70a02 0x1cbc435846f0eea 0x29d4088490d88d2) (w 0x1cbc486830f0626 0x25c4273472f8176 0x1cbe23580bb0e5e 0x1072486c25313ad)) (q (w 0x25a639780bb08d2 0xc54011890d1061 0x21ec5848cb10b5e 0x25a427484e70b4e) (w 0x10ec234846b0e5e 0x13aa05dc4ab0176 0x17f41ac835b08d2 0xd6e1a283430bd6)))) (q (q (q (w 0x284444b40bb8176 0x36ac57b44e78f42 0x11a427745a79126 0x4161cf81048e5f) (w 0x21ee21d8d1509d5 0x2cb24b4c5a917b5 0x4143a44a73838e 0x3f44e341059066)) (q (w 0xf1c43d4a958392 0x21ee3e4843b09d6 0x1c0e36c87031a2d 0x224a57bc4f71835) (w 0x23ec5134b0987de 0xf6440c4b2d8e0a 0x16c440f88251042 0x345c4c189ae97b7))) (q (q (w 0x260e441887d10fe 0x300e2d881bb1a19 0x1274601830718f1 0x2f6c60d844d08a6) (w 0x2ff2685c4ab08d2 0xc1c6d88bfd8b62 0x2d44275836502aa 0x12ac5ed8d0b0f6e)) (q (w 0x1cbc234887b0176 0x13ae5968d1686cb 0x207c41288211032 0xf741cf8b08965b) (w 0x19a46104b0987be 0x342e368888297b7 0x17d459f8ab7112d 0x25f417c85ef03c2))))) (q (q (q (q (w 0x2c22686c5010dc6 0x1a422f807f06d6 0xa8c46e82f501fe 0x1404371894d1a1a) (w 0x20cc67c889280d3 0x1a42078b43073e 0x145c28086ed0d5a 0x20e467c889a80d3)) (q (w 0x11343588d0c9a2b 0xec4237898300d2 0x8c2ad815902aa 0xc1c1818c7918e6) (w 0x1cbc2348517165a 0xd9425580bb10f6 0x23c478810480d3 0x229c0ec80dd0722))) (q (q (w 0x260c2f48a6708be 0x7042a5862b0e56 0x8c034800706f2 0xc1c0ab8c790ab6) (w 0x2cb40aa830302b2 0x2ec25585170a52 0xd94397846910f6 0x8c2c086e880d3)) (q (w 0x209440788211032 0xc1c0084105903e 0x94c0478bac82ab 0x200443f8b590eee) (w 0x38c6104157905e 0x766404877d02b3 0x76467c89af1065 0x1ab433489371a2a)))) (q (q (q (w 0x55c28086ed0dca 0x27ba0abc46f0046 0x4140ab829f12b6 0x12ac234836500d2) (w 0x2c12034c87b0176 0x2ff44be823d0a2e 0x44439682470376 0xc0c18382730c8a)) (q (w 0xfbc43885810b62 0x1ba43f2410590e6 0x1604234886b020a 0x205c416887110e6) (w 0x2ec255806910ee 0xf62034c87b0e5e 0x23c50441058b62 0x20641cf81050046))) (q (q (w 0xbfc40f88251042 0x205a082c4690956 0x2ec034810505fe 0x24fa034c87b0e5e) (w 0x1a2082c3cd0782 0xb846d6406998fa 0xd96100891682af 0x2ec034881d08cd)) (q (w 0x19160478b0e8763 0x1bb4358c2e1148d 0x11bc280876b0dd3 0x203c3fa88190956) (w 0x1f962748aee8e5f 0x1cbe05d83b10e5d 0x191660d86450045 0x12ac3c48a431261)))))) (q (q (q (q (q (w 0x20841f7881f102e 0x1f9405d80691406 0x206440e80690e5e 0x1a415f80bb0762) (w 0x1e2c04f88328763 0x1d9243dc82d0e5f 0x3624592814902ae 0x29d41848305177a)) (q (w 0x13b431383c714ee 0x11a41d884ab0876 0x55e60d802300d2 0x55a276cc790d4d) (w 0x29d4424415788de 0xd9c22183050612 0x1a41d8815709ee 0xc2c03483b10602))) (q (q (w 0x33e20abc0690762 0x191440b43678d5a 0x207c05d88190f12 0x1a43f280bb08d2) (w 0x28421d8c0bb103a 0x1f943c446279442 0xec427b88190c4e 0x207403484ab103e)) (q (w 0x10721d8c0bb102e 0xec603483b10dfe 0x2ec1d8881d0fc9 0x31cc63c43b180d2) (w 0x10765ca83050612 0xc4c0118b8f176d 0x119c40c803f061e 0x55c20e881d0762)))) (q (q (q (w 0x17aa034c0bb00d2 0xd6c03440bb8bfa 0x55e202875c80d3 0xb6c5c180fb0319) (w 0xec66608c9486b7 0xb3c0c780310489 0xc46514405853a 0x10763158ca48063)) (q (w 0x8a233c7c910cd 0xd1445146278482 0xa1614c82848c8b 0x1bf22f8c95b0be1) (w 0x18045a246a78976 0x27c3c446fd8b3a 0x269a04fc817103e 0x22bc67346ff9242))) (q (q (w 0x21c0b147c982be 0x212663a88748fcb 0x8c56385b10246 0x1dfc071891307de) (w 0x5b40b988810f3e 0x306a451c69102f2 0x2f8c44a493f89f2 0x16ec2a781af0aca)) (q (w 0x1c446645658462 0x23c129804704a6 0xb2c5ed871880e3 0x320412a868d0b7a) (w 0x2122466c08f0eba 0x19a43f248498966 0x260e57b869092b7 0x91c2e68d0302ad))))) (q (q (q (q (w 0x226445885a90aa6 0x260c3f88071011e 0x2bac3bf82e101c6 0x17341e48aee82af) (w 0x154c123898397d6 0x23c44c88b10b52 0x1a4442a888d00e2 0x2bac3bf82e101c6)) (q (w 0x154c13889829413 0x16c43488855111a 0x14124c1ca090046 0x2bac3bf86e98dd2) (w 0x1dfc4778cfa9413 0x22640ab888115d6 0x273450448ef9306 0x55e0ab888111de))) (q (q (w 0x1b8c5f084671101 0x184404381631152 0x119e575877f01c6 0x1d7455583fd15dd) (w 0x22342d4855308ce 0xcca233c69110aa 0x20dc04780230d06 0x228c424879e91df)) (q (w 0x8c2d888ef02da 0x1bb433488e71842 0x11a444083ef0a0a 0x1dfc07186910eba) (w 0x20dc233889915d6 0x1414440484982ae 0x1b8c3488af707e6 0x1dfc07181631152)))) (q (q (q (w 0x2264424808715d6 0x228e0ab883708ce 0x95446685651a09 0xf6c1b588a30fe2) (w 0x25dc34486c507ba 0x21c1f981630cca 0x119c44c8849013a 0x1dfc0718157106e)) (q (w 0x16c025415795d6 0x14746424467848e 0x2154446846907aa 0xcaa2b2c5530b52) (w 0xcb2424c8d71156 0x91c48f48a38d4a 0x91c12a891e9157 0x170c5ae87f0919b))) (q (q (w 0x202c42a84071456 0x33e445548ef82ae 0x11ec3bf48ab865a 0x23c07288f0923f) (w 0x226448f898384a6 0x247e23488670aca 0x8a504c0dd0fc9 0x2582510c91f15ee)) (q (w 0x202c48f8023038a 0x164c5b84a2b82ae 0x2f122c9cc0308ee 0xc420280611932) (w 0x303c10d8223181a 0x16c45b8840705a6 0x28ac2c98bb1038a 0x55c40588551442)))))))) (q (q (q (q (q (q (w 0x1992202c91f0046 0x185c0b1854f180e 0x91c34182b7010e 0x101c60782d301ba) (w 0x22345dc81c516e2 0x55c405883710aa 0x22dc2a78c04923f 0x1a7415d88ef0c2e)) (q (w 0x226442a809d119a 0x2760d181571016 0xccc4b082471a7d 0x23c04e875d02f2) (w 0x202c41b891f0fe2 0x159444c840502ae 0xccc1108bb0813b 0xb6234ec179168e))) (q (q (w 0x1c640d786691412 0x23be0478b9b0d1a 0x34140d783010b85 0x2c04234886701ca) (w 0x320446688ef0a9e 0x1fc404e869d0eba 0x20dc23d877f123e 0x55c4058855080a)) (q (w 0x153204ec5651132 0x234419644058a3a 0xf7234ec1210acb 0x2a8430b475d811e) (w 0x91c3418c0f056e 0x7142038bb905a6 0xfc0118855111a 0x202c41b809d1102)))) (q (q (q (w 0x9bc20342b782ae 0xfc01182b71132 0x55c4058855106e 0x285215bc09d1102) (w 0x1fc0488163139a 0x1dfe04e88810d07 0x101a433c959175d 0x23460ab880b10aa)) (q (w 0x300c10d89610015 0xb4c5b380390062 0x215444685b1038a 0x215646881571016) (w 0x147410086831819 0x202c2d881c5178a 0x1c04e888102ae 0x147422b854c8d07))) (q (q (w 0x7143bf8c0d0402 0x37442a86830b62 0x202c5b881571016 0x16ac599445782ae) (w 0x1dfe09f8c8e8d07 0x21432dc65b02c5 0x22366058d2e90ab 0x2346003800f0201)) (q (w 0x2d621880b51251 0x1ab4218c32d056d 0x27444085050dda 0x193459080f0923f) (w 0x15c3178005163e 0x58405b8779004e 0x23c610875d07b6 0x1ab4334894d123e))))) (q (q (q (q (w 0x222c28286ed0dc6 0x22040ab87d110a6 0x115c3f882b7013a 0x55e2d48a0c81e3) (w 0x193612380f107c2 0x1ae426184ad0269 0x154002863b0caa 0x8c446d80b7004a)) (q (w 0x22dc61081610466 0x225421886a51152 0x1f44429888b0b16 0x1fc4047809d1102) (w 0x15431d400588ae 0x8cc11880b7004a 0x22a445b8c2102c2 0x34444518025811e))) (q (q (w 0x214c4458005113a 0x115c3f882b70fa2 0x220407883e307d2 0xf8453b864d013a) (w 0x220432689d701e2 0x55a002c2b7013a 0x3c202aca770446 0x226404e888107de)) (q (w 0xf246484005800a 0x4d6108863c81e3 0x29ba118c08f0f95 0x246428242b787de) (w 0x1254266443184a6 0x121e258848688af 0xbe224ac0911af5 0xb54326c29d018a)))) (q (q (q (w 0x254c2464655853a 0x5040648bca8fa3 0x1c0e3818a808fe3 0x1532429c0fd0f61) (w 0xb44174881838a 0x88411280b0805b 0x22661828666912b 0x8cc011489d8042)) (q (w 0x440058c60923f 0x9945ba86829253 0x154c2d48dbc8d07 0x282606287b0939b) (w 0x298a4adc95b0d91 0x4743e54a0d9b7a 0x248c24f8b5b0732 0x4cc4ea88d69443))) (q (q (w 0xac43e4881693ab 0x1ddc4b385948563 0x10523e4c82f1002 0x6ec0084a2b836e) (w 0x1844cc899f1a72 0x18ac28d85c70306 0x90a2e3c1ff09ea 0x35424ccc62b1766)) (q (w 0x1ab44554a638c56 0x2a86223815e94cf 0x17ba575cd6510d1 0x25257bc2bb0566) (w 0x25be4b781b700be 0x2c163b080e50fc9 0x2c3e0bc81770e7a 0xb6222cc12308b1)))))) (q (q (q (q (q (w 0x14d411e42918522 0xe7c53645c58b8a 0x2fc2596c4b114db 0x73404f4b338aae) (w 0x218c3088806839b 0x1f6e3ed867a96b3 0x2d6e2c0830910d1 0x1ff4051c08f0145)) (q (w 0x37345a8866696eb 0x218c5cac51b1a66 0x2ec64eb885c9737 0xc242fe8bf31139) (w 0x2ece1818cba913b 0x2ecc5f582271781 0x154c5ca889d0662 0x21745d885b1064e))) (q (q (w 0x1245ba80231836 0x2e6a44ec7fd0d22 0x15fc51e81811366 0x306c1f784ab0b76) (w 0x293c3fe86910092 0x2ec444e886507de 0x22765ba802310ba 0x16045ad889910d1)) (q (w 0x2a6c38c85b71133 0x2d6e2a7855b12ba 0x22642b3851715e1 0x2ea41cf85b1107a) (w 0x171c5ac8b5b09ea 0x1a4460d889d10c2 0x1243fe8b750046 0x315465d48998e0e)))) (q (q (q (w 0x218441e847117a6 0x333c4344b958b62 0x22645fe85171416 0x21945d4839f0e0e) (w 0x171c5ac8b5b172a 0x227460d84f510c2 0x1ff43488b750046 0xb846a548998092)) (q (w 0xcbc356889896b7 0x22663fe889d16b6 0x266201ac03506f5 0x199c0dd8c0312c6) (w 0xdee4308c1b05fa 0x216c6108ba70a89 0x1cd4381866911f6 0xbfc30e87910e6e))) (q (q (w 0x8c41e8af10a2e 0x21942c0862b0bea 0xdec41e862b034a 0x6040d080491276) (w 0x185c3fe8691199e 0x145c1b585488a8b 0x1c04362856707be 0x34143308665035e)) (q (w 0x217423d8ceb1842 0x1f3c4328581144a 0x15140478ccf0302 0x20ac49d837b0046) (w 0x1243fe86911132 0x1e4401e8662913b 0x27dc6448c210e9e 0x11dc4da877319d6))))) (q (q (q (q (w 0x1ee442f89c108f6 0x124430883b107a 0xfbc52785ba807b 0xe7442d803d10ba) (w 0x22741cc839f0746 0x1f3c4328581008e 0x8c66781810a8a 0x2264415893b06f6)) (q (w 0xf602487fd0d22 0xf4023c2fd0ccd 0x1a4444c882b1276 0x11a01ec0490ffa) (w 0xf42ad804785f6 0xf644c882b0092 0x15640fd8a6306d1 0x218441e8ae10cce))) (q (q (w 0x2d441bd85ad14ae 0x17fc02488991056 0xf4431851b0ac2 0x11fa1bdc7fd0d22) (w 0x156c578439d8032 0x218c28d85ad06f6 0x1ff4348883d007a 0x146c2d68af0807b)) (q (w 0x156c3fe8691107a 0x2194038882a86f7 0x20f42868bd30666 0x198e315855b10c2) (w 0x219412985451055 0x91c331839d17aa 0x8c1bd8b590ab6 0x185a1bdc7fd007a)))) (q (q (q (w 0x1ff4348837b0bfe 0x33ac1d9437b8ab6 0xccc0bc817310ba 0x94c12a882b0e9e) (w 0x8c1bd87cf10ca 0x90a1bdc03d048e 0x2ff42e08c0312c6 0x68c0d0837b0b62)) (q (w 0x1cca1bdc03d048e 0x5045ac8ba90976 0x1a644a48181023a 0xc2447b88dd0f22) (w 0x35ec0488307044e 0x29cc62a866703ea 0x91c41e825f0e9e 0x11c41585b1007a))) (w 0x1243fe869106f6 0xa8b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282280554095039643588122443815),(1,3874194599633979097127),(2,1982578),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,123160269013145),(15,1012735900393173226457181380626),(16,117660630597718),(17,1425454),(18,15238852613418789494818),(20,515043509127709532471063355532),(22,8265145753304180457519),(24,8781474434036232544391),(26,117661167575183),(30,117659958689840),(31,106115153797167),(33,193528878473313),(34,563003285842878523),(35,963876435680100438),(36,117660227911766),(37,435805674616520401644369838214),(39,72846193360510996046168224),(40,6752017296563823403055),(42,16174940333),(44,810742502202146832),(47,1071953480082833547),(52,133605495619799),(53,819738705199775883),(54,9297861653862831333457),(56,62126769496111),(59,7564029863616033464461),(60,76171219038349433693929644),(62,139099496489018),(64,1071980968410489001),(65,950361788171845811),(75,73450656238788712510881960),(76,8781713157805590659276),(78,16242188402),(79,70730204065627242857185294),(81,35737819283503),(90,16617236399593237087901235419493253126),(92,596756016009306080159965905053),(93,139104530219218),(94,911224823001645758591151767566),(95,9335147001365508317378),(96,134155653800114),(97,1058473470210654343),(103,14161469587),(104,43985431379982),(105,136125575894832257351907518491613175422997),(108,436899197472956445),(109,1089973376486105234),(115,133606435012781),(118,1292591923034808367),(120,1058460825156141226),(130,1058467422225785007),(135,166029410197518),(136,981883686357368922),(137,68915265661081574567952523),(138,133057014841456),(139,1292568831143108634),(140,100617394946216),(141,873798942822842502),(143,139100704661673),(154,123616354638624696568184866),(164,1080962878159519856),(165,837769592356388891),(169,999917328870326407),(170,8412557569709195894923),(171,16174940336),(172,157233854144537),(178,173174826385422),(180,10552672603038190100527),(186,68917073752787108832157841),(190,12282380457),(192,138552827887740),(193,8670987650769452613770),(195,71939720181063231424790694),(196,23757471843),(197,8781677117460612219048),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(204,122105197422654854925770786),(205,19261169761),(206,873793445264703622),(207,8080547703228344787078),(210,8892402606904899371177),(214,107214464712872),(216,8965959893569615552647),(217,1711436585662947419),(218,1324087979945549830),(220,8781442908838773792903),(225,1004403334030155911),(229,819750800968704134),(230,70730425570687812417044494),(231,8892199938323725557814),(234,7017998479299053705291418459914246),(236,10552618574138192035887),(238,106115422937256),(241,1026944424931246237),(243,17780452848009533727295386665674227718),(244,68917073752780511762448541),(248,163425616307353245215308726278),(249,2150183021712667094620374800023562),(258,837765199746654346),(259,216198623455821838),(260,1053937981860438154),(261,1053944578930204810),(262,1053944579064422538),(266,8892402600856377237646),(278,15790705693509902614543),(279,131955757547575),(280,40686628233242),(287,842273197151985718),(313,114856808354507320143347802),(320,1026921332435419304),(322,1094475326778867880),(325,131955758121072),(326,8892357587952331268290),(327,9298244511517399064745),(328,117661100335270),(329,11289920813158069854226),(338,8781695136809272877225),(339,15385679000909204119611),(340,8966135553199758000274),(343,4317051569788667977746),(344,1288149352678916118),(346,66196252509633430609363084),(347,62128917102606),(348,71032620132100024831377546),(351,139104530292918),(352,133055269535772),(353,1094499516303089830),(356,14351864159359312551942),(358,563003283695091741),(360,100616455241779),(367,53332488175633),(372,1950159247186976782),(399,73451025056554050428428352),(400,172629432950834),(402,594245071879327059109264850984),(404,1360184397399375886),(408,9298163401634934923350),(422,9298253519816232632522),(426,14499591248083033849922),(427,15101141145),(429,532372856547274895651708911754),(432,8892402621749313159344),(434,71032767692543465094471831),(435,238051851247663),(438,229256563949660),(440,1468220762355195910),(445,117659959369814),(449,76472970819354333076275345),(455,9298212975316300472413),(456,1080969473349263407),(459,70427603630808318149271692),(461,8707921672963121168558),(462,8265145765400755634350),(464,176483293945915),(466,43985431379985),(467,12175328519691929477130),(472,8412557571358933221526),(473,62128916914198),(474,128656552321162),(475,128657491845258),(485,9003105606937009897652),(490,8892389116999087431874),(492,71935698462054451558187099),(506,193521630584905),(507,4612194984015663071261),(509,8412728724089973784721),(511,76473450497754493672366274),(512,68915671624569631903293579),(514,1090001967412461734),(515,106664910258351),(516,1135013221520302257),(517,131956429430928),(518,1067475719515660461),(520,16309379253),(521,13577366650333239771233),(522,8228121655819296432294),(523,563012083009724508),(524,12470512451469814947858),(526,1004398935782244491),(532,1135039609799368883),(533,599233709365912283561411625098),(535,91282681075957737871237134),(536,508960089576054831),(539,8043483056850581823504),(540,133605831123122),(543,1139536062601035915),(544,16443654365),(555,623994324130717185557466407123),(556,1288079524898250777),(560,72846193360509896198996128),(562,1026938926232256665),(563,3407841001077535926276414782881841),(566,1071957328440713386),(569,596756016009306079610210091161),(570,8966117539351071154311),(579,12765709902292852555850),(584,157236270161967),(585,16309428405),(586,8781492448434943303819),(589,8043645193034236928064),(590,133604757168309),(609,123314123386407213708361757),(612,12323497025503784206350),(614,76171182144862937690120394),(618,9335151512113035116738),(622,9335079445721964413122),(623,68915671624575129729958038),(624,1927641255895326746),(625,11584821020907001929754),(626,508960090381041686),(627,104581381609606656260014171),(629,37783101309056862776950875),(630,9335147001362890719400),(631,1135030266232520860),(632,193521630584849),(639,10552546536331604877359),(644,157784281112601),(647,55012581810496695578968118),(649,1139544312159944886),(650,8892402616800571138193),(652,8228112648619571208256),(654,16242262243),(656,80273610948675),(661,10552240255272455888924),(665,8892402629996925550791),(671,8375821726793006899350),(674,8560253120588792340566),(680,197919140020264),(682,8966176091093828468930),(686,1067478468093370536),(688,1099011915513610422),(690,35737349341198),(692,133056477839526),(697,1076485117055426698),(701,1071985919098724522),(705,76473524271219989225734338),(706,157233853964305),(707,277331515939561726010775109666),(708,7383693401798483610300883088785451),(713,1013427576184889513),(714,35737819103257),(717,8892357580805304238225),(718,9003105606939157643476),(719,1135039063399415980),(720,981890832914423898),(721,9298244509317973385424),(722,1135039063399170220),(723,4868357726706999575875812679983118),(732,132506319249577),(735,589325654546643882297691291803),(736,8375632554165831827623),(737,133053390708902),(738,72846562331424015296880810),(739,73450914538247790918066351),(745,1630359),(750,1589821252104175642),(755,1094503916228755635),(760,9003105606939157389490),(765,1675403390463148084),(769,1139544312226996437),(771,194069909692463),(772,9335156000865027162198),(773,125358554357963),(777,224308023181366),(787,1071953479747092526),(791,14351864145614343323654),(792,1860046026913366058),(793,14499438098204019736582),(794,127558516924591),(795,14315123789751604543522),(796,14942159955973048975366),(797,15089733908562725388294),(798,15089887040847405711394),(799,3023169),(800,1292559484488826894),(801,3547451),(802,16376553667),(803,111230030823545364032528474),(804,986403777450582091),(805,3547409),(806,842273747041968275),(807,94909310753744476157894682),(808,3514649),(809,211692274780913678),(810,102816619511955),(812,3416349),(813,216198623455789070),(814,3547421),(815,3121439),(819,963869287847886934),(820,3547423),(821,111229071259589907489407024),(822,111230030661435568656228406),(823,14794739135668052885538),(824,219909976670262),(825,824208763950424112),(826,1026926830194925743),(827,3186983),(829,1094503917638303944),(830,3350823),(831,1288079527045734425),(832,1085436236183339073),(833,8892402627794412347534),(834,292760367212609550),(836,3481903),(838,34155991687194967395319822),(839,3186995),(840,16242098231),(841,563008783400542222),(843,783706608773414958),(844,76169411027718040785748122),(845,9298239962829606887517),(846,292766414593564686),(848,68916963058801972490772634),(849,80273610948709),(851,4612095886679368613917),(852,1103507265045233832),(854,3547457),(855,3285347),(856,238048629940249),(857,3285357),(858,436899197137412125),(859,122408351372412926619615298),(860,15052993570294320398402),(862,1837515931799576582),(864,37783101309053013345042446),(866,3481935),(867,3514703),(871,2892119),(872,8855491120847081283680),(874,23287308344),(875,2842911),(877,3514715),(879,139104530088114),(880,1089951383434608754),(884,436893148682575897),(885,1080944184179867760),(887,11585037213481465954351),(888,1053922586415644778),(890,13577366650333239771184),(891,1080963972637270070),(892,157233317101590),(894,601707776203323071161389383848),(895,999919526887243932),(896,3416427),(897,4612194984015730270237),(900,139104396075184),(901,9298001286897327300777),(902,238050374803478),(904,8781708649257690849419),(905,1139543212648267957),(906,3948044625223216349210),(907,837770148085809267),(910,4612194984015662948399),(911,27649646684),(912,4612208495361750614042),(913,1026919683100868776),(914,104580717454782197068726298),(915,481935743770910742),(916,172634801659930),(917,8633918497494601515146),(919,70729244699792236700237838),(920,1053958323832209555),(921,4612194984015327617050),(924,1085498367919128657),(928,508966136890007600),(929,1067475172176052429),(939,481935743770640398),(942,183623811121199),(946,810742502202212376),(947,10552375365464662663215),(956,157236001824782),(959,68916852234211894783967389),(961,23286988814),(962,71939757254709658328088714),(977,626470204061682465020520759490),(978,1094498968963309715),(980,819735405792378934),(982,4746638500612454566952378854408239),(984,864771402066083904),(986,9335151511563212128460),(987,133605831188693),(989,14315123807345938333762),(991,106114214764689),(993,1008886590141939808),(994,4169450593403546238990),(995,64080595611984007657504902),(996,67707889543626565631541344),(997,40686628061198),(999,1974494),(1000,1878051077896093722),(1001,133606703653043),(1003,1135006073687965820),(1005,133606435258582),(1008,1288077326143430681),(1010,19193315345),(1011,1288079525166628878),(1012,10589525541744720699451),(1013,19194372110),(1014,123616834470152191827386402),(1015,157236001693710),(1016,70730351788215666627207306),(1017,282280554205729115229634494482),(1060,409863304178499598),(1065,64986847178252377344000064),(1066,216198623455789073),(1075,1292595221972467726),(1085,70730204092648840621457422),(1088,1071980969417171119),(1090,127558516785303),(1094,132503433552038),(1098,936843840987472008),(1103,8264925050529462878257),(1104,125359158288584),(1105,27649384496),(1106,1504264404458881094),(1107,125359158337730),(1108,3383583),(1109,1441258545668300865),(1110,96768768688297),(1111,157236270161942),(1112,292764765326065678),(1113,1008908577555570715),(1114,133606435258566),(1115,3383599),(1116,23689642006),(1117,216198623187353617),(1118,8966117539901095993546),(1119,1094495120404332698),(1120,9335079443522806939842),(1121,139104395854029),(1122,1058448728514674830),(1123,100617059221639),(1124,100617059246215),(1125,309519165923712734181814820878),(1126,873798940607520785),(1127,8855419025868775497821),(1128,117657945956491),(1129,12282380311),(1130,130857723322563),(1131,157236270161934),(1132,1080956830509563958),(1133,11142315338119512449038),(1134,8965991420966902775942),(1135,282280554095039643588122443794),(1136,574470071142725062103885766746),(1137,1085496717913800790),(1138,594281947880267333963476230187),(1139,157233853964302),(1140,292766414593671194),(1141,8154325639884241059904),(1142,1139543212648366288),(1143,55312525679948288034725905),(1144,35737349308430),(1145,25841342136342),(1146,1414189110826254383),(1147,963850593868234838),(1148,157786428899408),(1149,3514721),(1150,2892097),(1151,176478126571600),(1152,62126769258513),(1153,132504104542368),(1154,2951812344557387202574),(1155,138554640253129),(1156,3383643),(1157,4169446099150976016410),(1158,508960090381361199),(1159,3416379),(1160,2580767),(1161,4169401060403439853593),(1162,1134987379708313724),(1163,1022435325195247754),(1164,23689961520),(1165,15680241395252085268494),(1166,292760367212576782),(1167,1360182748199043086),(1168,107214867234971),(1169,122060556427459),(1170,11843904138756970209339),(1171,16980418780),(1172,589328374629706489465985630350),(1173,1135026965348057115),(1174,117660630564928),(1175,3547439),(1176,1558304301452582941),(1177,100617260753046),(1178,626466576841461225469628711106),(1179,3416445),(1180,3514655),(1181,16309354677),(1182,122060220686486),(1183,14698602671),(1184,133055269830720),(1185,123157516910679),(1186,68915892917942872001626246),(1187,139104530219186),(1188,133606502391978),(1189,1071957328440713358),(1190,3383631),(1191,53331683262478),(1192,194069171585038),(1193,3416411),(1194,133606435078322),(1195,138554102481008),(1196,2744607),(1197,22481649681),(1198,128107466850390),(1199,127556637876399),(1200,12282405030),(1202,15973507238),(1203,1008926173768187931),(1204,1135039612953428137),(1205,8781492448984833335435),(1206,1139536062601035930),(1207,589317796122938477440385810566),(1208,229),(1209,1076488418476318903),(1210,132507124703408),(1211,3481969),(1212,1135030266030686301),(1213,130857655943341),(1214,3383659),(1215,1414189110826229786),(1216,15975704609030874193934),(1217,508954591011135513),(1218,1026919682966642856),(1219,1135037413930442924),(1220,2028404386283927211470834052063238),(1221,208915598770281),(1222,837748701635239952),(1223,2170465435547780508135207559380998),(1224,11142315338119445266446),(1225,85218661367830),(1226,172627285393437),(1227,1071985919098314891),(1229,8191345281056015605907),(1230,139104060407989),(1231,130853629173902),(1232,16308953257),(1233,109412398870107955571154991),(1234,1103514963975757970),(1235,122060489121946),(1236,1135040162575081622),(1237,1080959577744744497),(1238,109412398870107956040917039),(1239,1711436585461702748),(1240,14362927238),(1241,13577366650333239574576),(1242,8412728729038447247554),(1243,999917328870465671),(1244,68916963067816319242567830),(1245,8855301946026721869968),(1246,1026944424528675010),(1247,864793395117564060),(1248,125359426732226),(1249,7084387452663326171179),(1250,74055598854023832638193837),(1251,1094477526070509718),(1252,1998953),(1253,1094477526070542490),(1254,1974467),(1255,981886983817609243),(1256,9335137998015148163266),(1257,1022605575950266458566918889514),(1258,409872651033993230),(1259,53332488495152),(1260,1099011914909311159),(1261,133603213631638),(1262,12282175623),(1263,8966135555399117086874),(1264,999917328870744214),(1265,157788307988571),(1266,19261038684),(1267,53332421091350),(1268,9298212957725321977899),(1269,999919527894032538),(1270,157236001456153),(1271,1094498968359362743),(1272,4746638510285263198006858000064571),(1273,1558314196654506013),(1274,28991823964),(1275,8302034753246612430993),(1276,134156727967954),(1277,157783878352922),(1278,391845605993062425),(1279,139104597278893),(1280,8634076146574324023500),(1281,16980517057),(1282,184174707966032),(1283,436899746759131150),(1284,7084247865269100265536),(1285,13356005721448725102666),(1286,1071984269831356616),(1287,132506118127792),(1288,1558304301117038621),(1289,72846562326912168325677229),(1290,19261038672),(1291,53331682869262),(1292,6509772817),(1293,157234122432534),(1294,68916704768357243251392650),(1295,12765709902292852490266),(1296,5132014197485287293072140512313358),(1297,436899747497394202),(1298,62128917135407),(1299,193521630584924),(1300,53331683262534),(1301,8228121655819296432297),(1302,53331682869270),(1303,1657386792527921249),(1304,8929233055652651655215),(1305,16175054894),(1306,133605831123154),(1307,21542740048),(1308,123623216985055448723996682),(1309,138554706895017),(1310,139104530301148),(1311,869297544702091432),(1312,193528073035868),(1313,190771777732688),(1314,157236001693722),(1315,29058670648),(1316,23689961528),(1317,563003284097794077),(1318,12765709907790813421594),(1319,24763965520),(1320,508966138500882524),(1321,16175161566),(1322,116010759110803),(1323,1925342),(1324,16913416361),(1325,62129655578721),(1326,130857051807913),(1327,133605830877365),(1328,1026936727209050306),(1329,1094503917034250410),(1330,1058469622188753101),(1331,1950165303561166913),(1332,133604757135541),(1333,1558296054712582203),(1334,481938492617351185),(1335,53331683229710),(1336,8191340772507713495179),(1337,1071953480082661511),(1338,16980533417),(1339,16175169744),(1340,19193348113),(1341,12282380423),(1342,2028456387322249135360833805762570),(1343,24763703344),(1344,1558314197728321565),(1345,133606502392010),(1346,1914091971287580689),(1347,126039482614154373628649498),(1348,14631461015),(1349,8966117539350199099539),(1350,12282151047),(1351,76171219038350535755956427),(1352,21476286529),(1353,1013431975707648145),(1354,1094492919501873287),(1355,29058318350),(1356,102266796662930),(1357,29058670640),(1358,247613398103517356855681761295),(1359,8966117539901095518355),(1360,157236001923098),(1361,12282306710),(1362,4612194984013112664081),(1363,8781708649256550097035),(1364,1071980970558021767),(1365,8892402627796627103889),(1366,1085496717980950733),(1367,157234122432526),(1368,481917599077490726),(1369,999917328870596743),(1370,68727262158939),(1371,68727262158940),(1372,508963937866752048),(1373,102266259726474),(1374,8670960626972128403595),(1375,8966189605741135184006),(1376,130857051955366),(1377,626468388938756412872705859722),(1378,29059375130),(1379,436899746758737942),(1380,1999017),(1381,73148203431966121018425546),(1382,1818670),(1383,7158178974346951868550),(1384,1026919682631073959),(1385,86447051503473951885164656),(1386,133603213631654),(1387,1292591923034980366),(1388,508963939007725616),(1389,8412710713539151020189),(1390,15772426455),(1391,12282364079),(1392,8781695138456325701800),(1393,1139544862318362829),(1394,8412584595156257570984),(1395,157236001447950),(1396,9298244509318241452204),(1397,138554707198076),(1398,76472970819354882764980384),(1399,125358755643586),(1400,1071984269831356610),(1401,125358017364121),(1402,97313289371713),(1403,16309174453),(1404,9335137999663878766797),(1405,23623245921),(1406,16980443317),(1407,138554908754100),(1408,138554707345588),(1409,1657386792259428400),(1410,10552240255272455733265),(1411,116009685147786),(1412,100954161428872561898864654),(1413,1974453),(1414,563003284097728541),(1415,86446498006562404527955996),(1416,4612122917624391147568),(1417,86447051553017398090276976),(1418,8265105177470315274288),(1419,1558304301117038618),(1420,4612194984014522097681),(1421,508965587872096273),(1422,14020966716625669070901),(1423,117269494144196338226946082),(1424,175926222954521),(1425,102816485294234),(1426,819754099772031030),(1427,8781708621766947348622),(1428,1089973376687399081),(1429,16309305557),(1430,563008783803703313),(1431,1085463728873414798),(1432,16309379285),(1433,132505111232681),(1434,119861130453138),(1435,71939720181062681064751242),(1436,999920078253801619),(1437,8892402596457726746766),(1438,23624130657),(1439,1630361895557619754),(1440,1589821252104241226),(1441,436899747497394250),(1442,601707776203323071159241900200),(1443,106114214789265),(1444,869294794916208694),(1445,8855491099955487432747),(1446,8966176091093962686658),(1447,601707171482019217629267410998),(1448,133605830910133),(1449,173179188764719),(1450,869297544634892342),(1451,157236269916174),(1452,128657223237738),(1454,1360178899908419598),(1455,157234122579997),(1456,1008921229120831632),(1457,8966144560948835467414),(1458,1135012671227568284),(1459,873796744135131270),(1460,8966135548799832473746),(1461,1094498968963571890),(1462,1094498968963571893),(1463,73450582456316567458594962),(1464,12282355862),(1465,71938244391981243870298246),(1467,8781668101465398689926),(1468,3947868971642804027406),(1469,130855374209190),(1470,508945244759498769),(1471,8855274904080005603375),(1472,1360113478899384337),(1473,968374537145409671),(1474,9298240007917839073450),(1475,130857051480199),(1476,72846562308897770487431344),(1477,73148203427459771806474379),(1478,58829979476015),(1479,873804442864312489),(1480,132507124908198),(1481,100615380688935),(1483,1085496717980573866),(1484,589328073173028348253332357271),(1486,4169446099150908645405),(1487,1008885488952279121),(1488,62128917135374),(1489,1080966175620202523),(1490,118210050842771),(1491,193522435891229),(1492,119861130215514),(1493,8264961062283716132918),(1494,2398328961401165651982),(1495,1504264404458881038),(1498,564559297937638673671957897362),(1499,837768498281513018),(1501,71939498793112749145948328),(1502,864790096045736000),(1503,824256600088977543),(1504,76171219038350535755694252),(1505,102816283992218),(1506,1071980970490773638),(1507,1094505567106941094),(1508,1094505567107219622),(1509,8634076146023963771018),(1510,71937949244090909535092874),(1511,623994324130717167960246534278),(1512,123159598211216),(1513,596759038582136557562832109744),(1514,16174882992),(1515,166029410254886),(1516,12322934006826255736902),(1518,1504261105521393678),(1519,8892353066758370107560),(1520,23623114769),(1521,129208187142310),(1522,8670969634721742692491),(1523,8781708649256550097071),(1524,56523849801464234482458638),(1525,16175169712),(1526,1974445),(1527,914332989407846546),(1529,16376537257),(1530,122609976402086),(1531,133605830647955),(1532,8191345281055680061597),(1533,13355929156955920621615),(1534,15168037033),(1535,8412701704141543784598),(1536,8043744303020015943879),(1537,13288988841),(1540,1135035757280059467),(1542,100617059385486),(1544,1071957328440713389),(1545,436899747497435195),(1546,73450656243292862095245459),(1547,842270998598467723),(1548,8634076146574324023435),(1549,1818799),(1550,7121262966551994310710),(1551,68917073739262014017216666),(1552,19193520150),(1553,19193520154),(1554,8412728729038447370434),(1555,5111761502069355881076333819035788),(1556,8265105230254524530832),(1557,123159665287320),(1558,4612122917624391098390),(1559,8191345281055344517259),(1560,1134986279256858705),(1561,702640713217220636),(1562,62128917061679),(1563,8781442908838572515472),(1564,119860794843274),(1565,12282405014),(1566,65891770313225160886804527),(1567,13577312604388730609711),(1568,130857656164570),(1569,8191345281055680200843),(1570,132507124932784),(1571,12282093703),(1572,13356005721448725102634),(1573,2654107219811121707669984299500325437902733454),(1574,1053925882802397207),(1575,999917328870203415),(1576,1090001967412740294),(1577,1099011915781652647),(1578,1900725),(1579,127555631227030),(1580,133602945179814),(1581,12282380463),(1582,133602945179823),(1583,8966171584196203208917),(1585,70730536269184798213693594),(1586,133055941099616),(1587,8560253130484934369414),(1588,981870491076845706),(1589,1013430877135913114),(1590,71939498851665591682850984),(1591,16174719155),(1592,118209782366361),(1593,133603213631657),(1594,15973703895),(1595,13577366650333239312401),(1596,124806650757288),(1597,8412557571359201657000),(1599,8412526040113757872262),(1601,500184299868763656465291255862),(1602,1085498367248351426),(1603,123615100178949695544115210),(1604,8191345281055143190685),(1605,15680295474736128458800),(1606,114857251103395489002520662),(1607,68915671624569631903293594),(1608,129758144315562),(1609,133603213631623),(1611,8412557571358731853959),(1613,28790628449),(1614,1013427574037168262),(1615,123705192759430),(1616,8781492450084345192587),(1619,8781713157803979694253),(1620,118209782366355),(1621,1026923531660001430),(1622,76171219038350535353090222),(1623,436899197002948622),(1624,1080980472493310064),(1625,118209782268039),(1626,138554706919593),(1627,193522435891291),(1628,1004423126850265222),(1630,1094495120404078731),(1631,1053941280395296874),(1632,100617059377302),(1633,1026919682631098536),(1634,450653700241579530728092737590),(1635,132506923172013),(1636,119857236893723),(1637,1288149350664855566),(1638,133603750527158),(1639,16980533480),(1640,1008926170479853643),(1641,819735405792378995),(1642,1080983763846643793),(1643,1085491767225467048),(1644,589330793994077818007768629386),(1645,6368958896100904042723409526079528),(1646,117657945169943),(1647,8633913996085943459883),(1648,123157517066336),(1649,1008905284121591904),(1650,589330187723269991831885373575),(1652,963872585039691799),(1653,117659959230487),(1654,100953939833753197487767566),(1655,3357573160184586780686),(1656,10552591572328549670959),(1657,1425423),(1658,508960090381213718),(1659,183623408468015),(1660,175929444278319),(1661,175926222970905),(1662,139103859138753),(1663,1558296054712647739),(1664,1103505068974841952),(1666,26391433494550),(1667,3948017612971301068825),(1668,1099011913835569335),(1669,9298240005718076661856),(1671,1585335795895246939),(1672,123315045737123898500644930),(1673,8781695138458473472194),(1675,13356005721448725102683),(1676,53332153073678),(1677,7896048723000072126550),(1678,19194372122),(1679,129207851728951),(1680,8966117539901095764115),(1681,212947450041573385342862573574),(1684,1139532216458035353),(1686,12282150958),(1687,1999089),(1688,1013430326238879898),(1690,12281298967),(1691,76171219038350535755694251),(1692,16309305525),(1694,8892402629996791070865),(1697,1071953480082833423),(1698,1085492869623062722),(1700,265735469504053262),(1702,16175055023),(1703,35737282199569),(1707,589330187723269991831885389990),(1717,100065759387672),(1718,128105319366710),(1721,131951059804241),(1723,1099001469213524120),(1724,1085498366040023185),(1725,8781492448434943303822),(1727,157236001628185),(1728,8781474434036165386382),(1729,9335147000265929572564),(1730,68916815340722098231640220),(1732,1139533863577780320),(1733,8892357563211104788625),(1735,35737282363409),(1737,508966138030858287),(1738,824220858578231310),(1739,13691797657),(1745,1080969470195408960),(1746,53332488175630),(1747,9298140877039728304144),(1749,1080983767806246939),(1751,16174653585),(1753,193528878342224),(1756,102266795909178),(1758,15973810371),(1761,76171181910632318706130958),(1765,119857237680263)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576232 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199c24e84351711 0x2fac50783c917da 0x198e2d88861107a 0x6045d487030f21) (w 0x63418284270606 0x14d45ac805f047a 0x12745a885171a3e 0x1d3c5398545107a)) (q (w 0x306c331886504be 0x1a441bd80471056 0xf412380490ffa 0x2fdc34c449d8b62) (w 0xc2429a88f711ba 0x35ec11e8091060e 0x29cc24e866703ea 0x219412f85450e9e))) (q (q (w 0x306c023882b0cc6 0x1ff4348883d0b62 0xdec01e82470092 0xcc61988cf4893b) (w 0x12412982fd1055 0x151624e8023007a 0x199c2a28bed10c9 0x257462a454586f6)) (q (w 0x94c023882a8cc7 0x127401185450cc6 0xf6024803d06f6 0x1322023c1bb0485) (w 0x22b412281db00fe 0x122a024c1bb0b62 0x1314646437b8966 0xd2245c79110d2)))) (q (q (q (w 0x2ccc1218547070e 0xd62d585570376 0x333a1c3caff1a5d 0xc0c5dd449d8abe) (w 0x19b43fb44c9860e 0x8d44728b7e8a8b 0x4a41bd45478466 0x198e28d818286f7)) (q (w 0x199e24f8bef0945 0x19b618283090291 0x4ee09b813b0dd5 0x17c1228091050d) (w 0x2b523dcc1fd0d23 0x3f437547fd838a 0x1834432485f81f6 0x22662e98c0290c3))) (q (q (w 0x884203489d96e2 0x2224428889d18f6 0x1e22444c1c505a6 0x208244ec79314d6) (w 0xcca456c8730266 0x24444ca44098812 0x2654090816491cb 0xcf42b3884a82cb)) (q (w 0x1bb451349638672 0x283e3528cf89333 0x3c0a087311795 0x2d6e1708bac8e63) (w 0xd825bacbaf1105 0xc0452c4361914e 0x1ee251fc29f147e 0x16c420383870442))))) (q (q (q (q (w 0xa5414f88990026 0x1c8a3dcca3f059e 0x16bc5f34b7f84ca 0x115464e839c9713) (w 0x1f0c1d98696972b 0x259423486eb0b62 0x37430688f7139a 0x63c14f86e1059e)) (q (w 0x2044c24697853a 0x23140e180310a3a 0x311c1678295053e 0x1b864b8862b0d2e) (w 0xc24391855b0ad1 0x25c401c82cf052a 0xa543854b9b853e 0x1834335895c8e17))) (q (q (w 0x58c3328977013a 0x2762a78391011e 0x29c61c82291921 0xe1c04e850d015e) (w 0xac385800b03f6 0x2e6c5808023188e 0x25c427a82950dc2 0xa7c06e869701fa)) (q (w 0x25c4385800b0442 0x27614a86971736 0x29e17e855b0e45 0x2e6c5808971013a) (w 0x27614a829f0d2e 0x2be3ce85a710e5 0xb3c14f809d0809 0x27631586970072)))) (q (q (q (w 0x13ea114c8a902bd 0xcc44ae440581fa 0x1dfc63280050c1a 0x7ec0118309080a) (w 0x15a42ad851d18f2 0x25c4370809d0a9a 0x37414a829f0c56 0x1a5c01c80fd059e)) (q (w 0x14306848a813b 0x47409f82290e5a 0x18b406e85ad0856 0x1a5c07e829f053a) (w 0x8a604e87cf013a 0x12944d2856f0c51 0x18946bb43318946 0x10aa198c2f70662))) (q (q (w 0x18b4114833105ee 0x3f407a829d053e 0x26ca114c697013a 0x1834002433184a6) (w 0xa7c1148c64880b 0x20aa114c69701fa 0xe7c5d7442b8c1a 0x19944ae88630d8a)) (q (w 0x122e0478c21080a 0x216c43989831059 0x15a42d6848b0eea 0x8a407a862d0f9e) (w 0x1a5c07e8039013a 0x319414f80dd059e 0x2b3434b829f01fa 0xbd411d4229813a)))))) (q (q (q (q (q (w 0x28c4011423b976a 0x25c411d80fd053e 0x1a5c0068c470452 0x8a614e8295059e) (w 0x2a11dca931381 0x1a5c4b881db0442 0x122e14a829f1602 0x15be2c0840510c5)) (q (w 0x10142038c210fc5 0x16da2d3c7190cd2 0x101c3f1456f8ade 0x15bc4a0840504a6) (w 0xa7c08a456f8b4e 0x2baa08ac69701fa 0x3406e81150ade 0x153c34b80fd147e))) (q (q (w 0x122c14a829f1602 0x156c184800a822b 0xa5414f81150ad2 0x1a5c4b88039059e) (w 0x3c61df80f0822b 0x45604e8a570229 0x9f40bd448b8852 0x1854391830b0b9e)) (q (w 0x165c571830915da 0x11dc4e083ff09ba 0x45424589710c5a 0x3d404e8229147e) (w 0x27614a8697001a 0x147408ac5a91721 0x27420bdc2cf053e 0x80c2c58c91075a)))) (q (q (q (w 0x25c404e801302f6 0x2bbc579810082f7 0xa540bd83868453 0x342c61f417b853e) (w 0x11fa1c3c82f10fe 0x185c0ef843d072a 0xe56148856883bf 0x10fa1d6c7b90139)) (q (w 0xeb404e89711132 0x1d5c43943ad8046 0x114453843ff9126 0x2f1422e854c88a3) (w 0xcb441a448b8c56 0x226c129883889bb 0x1c14e8c9e8adf 0x11445c5458b813a))) (q (q (w 0x156c21f840109de 0x10ec1c983c1172a 0x110430b8229193e 0x10064b88013000e) (w 0x10ee00c84f90201 0x1c21d8c2f0451 0x21ca21dc9710026 0x110643f879d13ce)) (q (w 0x94c228c08f11e1 0x169c047887a8b4f 0x2e5406e8a570882 0x25c4114836306ba) (w 0x10ec4bc80070026 0xeb411582f50802 0xa7c14e809d02f6 0xa544b88b01014e))))) (q (q (q (q (w 0x283c41740a7853e 0x110461083b31152 0x10ec06e80a70602 0xeb411582f50802) (w 0xa7c14e809d02f6 0xc2c65a8c8e813b 0xbdc4b88295013a 0x2762c5829f05ea)) (q (w 0x29e610895919ed 0x5ee6b98b9f10fd 0x219443182530de9 0x80c5c2422990d2) (w 0x71420e42f78c56 0xeb44b883b0875b 0x27416c43ad813a 0x10064b88caa8763))) (q (q (w 0x13dc016443b813a 0xfbc1c344419056 0x94c4c0868d0e32 0x23c1ff4387811e) (w 0x13e44bc83871b56 0x18fc67c438789ee 0x10142a7895d0452 0x153c2028441070e)) (q (w 0xa7c580809d0046 0x14d417b82fd052a 0xa5414f81af1602 0x10a41d6843b060e) (w 0x2c02114c09d05b2 0x27465542958a6a 0xbec0db828085ef 0x6fc4b88ae4870f)))) (q (q (q (w 0x28fc16983ad85fa 0x18ac63a806887ff 0x17ac247859c8853 0x2354105448f8f6e) (w 0x6dc02f823d082a 0x1052105c62b04ce 0x99c0db8b290c8a 0xc4c311830f0502)) (q (w 0x172c6b9458b8a5a 0xfbc44d45cf87c2 0x18fe30f86258a06 0x19ae130862b1821) (w 0x1a5e3308701167d 0x21f4370c39f01a1 0x101c0d586748deb 0x6ae0e2862b12ca))) (q (q (w 0xc8c0e187bf12dd 0xa04133820b0b16 0x19ac1ff862b12e2 0xd8c1ce41ab8356) (w 0x5c0d285a506ba 0x6ac00c862b0202 0xd744ba85a48387 0x185c58085ff08fe)) (q (w 0x18ac0e182d903ae 0x25c414081ab0032 0x1d4c0428b788387 0xe6c01f887d1032) (w 0x75c30b8b010bca 0xb5416c8289035e 0x82e1ff81ab0046 0x82c08080c702f9))))))) (q (q (q (q (q (q (w 0xa043df80190386 0x6ac1ff832312e2 0x6f42ad81de82fb 0xa040d5801902fa) (w 0x1794040417d92e2 0x76c51d82d30c2e 0xa04315817d03a6 0xa04551845512e2)) (q (w 0xffc140811f12e2 0x5943ca408192e2 0x217404780e50622 0x643bb802309f2) (w 0x5f61ff88190356 0x21ac0998b5305dd 0x6ac011881902fa 0x227c45d417d87fe))) (q (q (w 0x252414a41bd8ea6 0x243c4bf887d0736 0x89c0908a1b0cc2 0xc443ca8313043a) (w 0x6ac1ff88190046 0xa2416a80dd05a6 0x8c01f808102fa 0xfc01140818356)) (q (w 0x3404697417d8356 0x27ca0bec08102fa 0x242445481231542 0x77e67c879c8387) (w 0x91c69789c500f1 0x16a42a989cd065a 0x1a920efc61903be 0x22ac3d3420b8386)))) (q (q (q (w 0x1c6c33787b30f9a 0x149c2fa85fb1a5e 0x2c7431082190866 0x1cb40a8814f0c3e) (w 0x184409181c30cae 0xcb40e884bb0c1a 0x1a9c40742198656 0x146c0f0839913b2)) (q (w 0x20d2140c9491506 0xa0441985811a5e 0x188430f857f0bea 0x1fdc0e1872d0976) (w 0x1014308820b0432 0x1d24596882e8387 0x20a4418859b051a 0x3424609880e8417))) (q (q (w 0x17fc41784350962 0x20d453b820b08e2 0x2752105c57f0b02 0x8661cc840f011e) (w 0x1b6c0af84470919 0xbcc34f89390503 0x4cc10c85f30512 0x7e40fd8023101e)) (q (w 0x297452f8b450433 0x2a0c28d81e10732 0x82c41985ad1292 0x120420284430afe) (w 0x82e41886110fee 0x39c1cc81e10431 0x29744188443168a 0x1fdc28d8a5f0b5a))))) (q (q (q (q (w 0x86620284810c22 0x15da118c2310045 0x297c5a28219044e 0x110c2d6851b14ba) (w 0x18443fb8481080a 0x19a414042199062 0xe7c2b587070e0a 0x1fdc4198c0d03c2)) (q (w 0x11141ef42818c22 0x254c3628725073e 0x1fc0b086610cca 0x4cc5c687dd0502) (w 0x2ef2140c8330902 0x203c63983070606 0x1fdc10582190502 0x70c20286110f16))) (q (q (w 0x24cc6508c688417 0x22a468e42198b62 0x8c0ef86a505aa 0xc1c34c811d0432) (w 0x82c0e186190902 0x77e202829f034e 0x16a428a85ff1a5d 0xa0625889988433)) (q (w 0x6a60d48d4500a9 0x283a14ac3f307b9 0xe760b183239152 0x18440ef83070f0d) (w 0x2ff45a241df8386 0x1de41ef443396a2 0x1c1c38286690d8e 0x171c403839f1a2e)))) (q (q (q (w 0x184440284051836 0x19a43bc82b6888f 0x184422388010502 0x2f04135823e888f) (w 0x146c22388091ada 0x10142d884330a2e 0x201422186190902 0x33ac22544338c22)) (q (w 0x159c30d848308f6 0x20041fc8a770afe 0x241c1b58cb706d2 0x34bc2a585f50bfe) (w 0x1cdc249809703a6 0x2a6c36986ed0e0e 0x16a42a98bc1048e 0x1fec40286190902))) (q (q (w 0x101428d88070a2e 0x345a1fcc6110886 0x94c223ca9b0e0e 0x201c1fc88090907) (w 0x184420285170a36 0x11ec675839c87f3 0x94c54d82811002 0x32b2140c6110886)) (q (w 0xa0440485a90fb6 0xfe45a880970ab6 0x186424084330046 0x18444028443080a) (w 0xfe604387448503 0x16c40dd824304d2 0x8fc679861100fe 0x8fe30887870502)))))) (q (q (q (q (q (w 0xa7c4f78a550551 0x10ce5448a688503 0x2b540df80971876 0xa0429484050886) (w 0x77c11f8443080a 0x77e10581c30902 0x6fc29a893b18f1 0x15ae2e9854a847f)) (q (w 0x207462c82c3012d 0xb4c3fa42c3847e 0x1fc54b45778c22 0x86c2db8c0d0e32) (w 0x8a2c5c407048e 0x1fd42a7858b0b4e 0x3742b588130c22 0x16da2b5cd2f1042))) (q (q (w 0xb622c5c25314fe 0x34bc41085810ad6 0x1fd42bb87d30bca 0x101428d881f0c22) (w 0x18443fa82c30416 0x110c202848103be 0x207c28b84828ad7 0x120e01184050a36)) (q (w 0x284c28282471231 0x34bc1f088190bfe 0x120c41080550352 0x15ac0e285350a7a) (w 0x120420284430586 0x204c30887f50416 0x204c64242c383be 0x18042f844838b52)))) (q (q (q (w 0x343c40c456b8532 0x2a6c3b586ed08f6 0x18d401182531306 0x1fd422184831042) (w 0x2e1c5e645778c22 0x7142d88bc5000e 0x33dc1cc80e68b4b 0x16043648449103e)) (q (w 0x23c2c58a9b073a 0x2edc2d2802304a6 0x15ac2bb854f0ab6 0x1fd416184831042) (w 0x1014308844303be 0x2142105c20b0902 0x333c03c42c3939a 0xb0c20388091ada))) (q (q (w 0x96412480230b62 0x166a1cec247041e 0x221c69781570bfe 0x8c6a782530eaa) (w 0x147c4238803080e 0x1a54173839d11be 0x101430682930d1e 0x74412380e50c22)) (q (w 0xa3423f4293855a 0x34bc0ab843d12ea 0x2024173c5a9188a 0xdfc1c085b4880f) (w 0x1026180840886ff 0xb5417e81b718f5 0x88414241b785b2 0xb4c5a383330b86))))) (q (q (q (q (w 0x147e4728a1a8907 0x15ae4f488550ebd 0x1d843c8808515cd 0x37428f45778e7a) (w 0x147e16982d90512 0xb5401b8bed18fd 0x15de5578576806f 0x162e119868b1272)) (q (w 0x15de0b1857719d1 0xbbc67f85db0365 0x19844878953126e 0x169e25888d70266) (w 0x6dc04e838705a5 0xb4a04ec97105fa 0xe44e341b78762 0xcc0d840398076))) (q (q (w 0x6c610e864c8077 0x6340c8834313dd 0x6c42b989ee870f 0x276c007864d0192) (w 0xd613580348363 0x71e2d881c71581 0x17321d8c5ab0b99 0x157c1d8457384e2)) (q (w 0x14b6296855c8763 0x14fe5b584210a7d 0x157627a8c5b0031 0x22f22afc5af0e21) (w 0x16b45e445b589f2 0x173627c899a8b87 0xa3a247c429091d 0x16c4539428f8b52)))) (q (q (q (w 0x6a64e681a88bb7 0x2b0a2f8c00f0fe1 0x31141b045fb801e 0x120e204848286c3) (w 0x135232bcdbd15e1 0x36f468944d5939a 0x19d60d689288cd7 0x17120f9c18503e5)) (q (w 0x273410c45c58b52 0x1a3e4f8886a8433 0x156c0df888505b1 0x6960d081a48d2b) (w 0x3212353c5a91959 0x12c41ec46d3939a 0x214128856487b3 0x1e62a98078810b))) (q (q (w 0x2fac0ab8219130d 0x1c2e27a8c1a8db7 0x1c46184830518f1 0x1c4238dc143182d) (w 0x219c0b147258ab6 0x23c59380228eab 0x7ac32947b380fe 0x1f2c22287d08f73)) (q (w 0x310400847d18cc2 0x46215cc62b0572 0x1f6e18787d3823e 0x4644b081c519e5) (w 0x20523f1c3330442 0x1a2c49c84051436 0x297c16087e30466 0x37423480230a6a)))))))) (q (q (q (q (q (q (q (w 0x31540e282b305aa 0x4641868961035e 0x102419982470442 0x185c2f286948813) (w 0x74c51d81db05a6 0x2552204c3330812 0x21940808405019e 0xa245a58add05aa)) (q (w 0x243c011899505e2 0x147c33081c9038a 0x1e744108b131746 0x1f8e204817108f6) (w 0x714332891b0045 0x21c28f8aaf035e 0x20761238ade8fe3 0x2a944bb80231366))) (q (q (w 0x1e44587879b0cca 0x1fc61f981710fe2 0x15ac43b870b0045 0x225c46680e51636) (w 0x21643d0878110d2 0x5c40bc847b0fe2 0xa1428f82c08ad7 0x316c2c98adf04c2)) (q (w 0x170c1ca42c1838a 0x23bc2c5854f035e 0x15ac160802304aa 0x5e423d8469010e) (w 0x1f8c1f9840902e2 0x1994645881e8583 0x11a4286857714ae 0x5c40bc847b0046)))) (q (q (q (w 0x204c466882507e6 0xe5620480870fc6 0xa1420284691029 0x316c5c78adf04c2) (w 0x9861608813072a 0x1d3c46886630809 0xb5452b84f709ea 0xbc42a3828903c2)) (q (w 0x19944878689132a 0x8c0478aaf0cc2 0x48428f81af038a 0x11ec130873d0e8e) (w 0xffc204817102f2 0x1f6a142c30104c3 0x98613082850626 0xc3c18083130fa5))) (q (q (w 0x1d4c44f8b80850b 0x1d4c0b684828583 0x20452b887d154a 0x23c0b28795061a) (w 0xb64144881901ba 0x220c43f82d3036e 0xa141308023007e 0x14e422f8c64861b)) (q (w 0xa8414b89a90102 0x984011803f059e 0x202167c0cf050a 0x21f446f8a570556) (w 0x20643ca81eb132a 0xccc0ee890f02da 0x92c12786610ba2 0x58c6328653048e))))) (q (q (q (q (w 0x37404781bd1a0a 0x2cc16782d51952 0x6bc0df81c90f86 0xfc43f8879061a) (w 0x20613082bd0046 0x2040d5c1ab1835 0x6f61f783f68103 0x21ac66881330749)) (q (w 0x6ae0d5830c83bb 0xdac15d88b515fd 0x1b1c2a783dd0c2e 0xb04044868b0d1a) (w 0x227c3a98b9f0f5a 0xfc441887f035e 0xa140d581c50046 0x1904557424b84c2))) (q (q (w 0x6fc4a28795011e 0x25c4040800f000e 0x714011803f1032 0xaae13081ab035e) (w 0xb54468845514ad 0x198448789950512 0xccc0b9808f155e 0x1e5440c82ab048e)) (q (w 0x1c0df824b128a 0xfc4b88081001e 0x9840d581c50046 0x131c2ec82ae8497) (w 0x26b44d7861d024a 0x1c0449b897f11ea 0x1a1c5eb4125921e 0x1b4443e81eb024a)))) (q (q (q (w 0x20644a287950496 0x3c0038971057a 0x21fc0df81af0102 0x714011803f1106) (w 0x20614282610356 0x20604083ad0355 0x154c682824715d1 0x6dc0d7817d14a6)) (q (w 0xbf417b82d501ba 0x8c4b880811406 0x2fb403c409d813a 0x496529808080f3) (w 0x154c62a8969006d 0xde0408a0312e2 0xa2443e8ab11031 0x2740d7803f006e))) (q (q (w 0xde040817d024a 0x496040817d14a5 0x16a424985d318a1 0x9ec08c82d50aa6) (w 0x31bc0d5c08104ea 0x9d413d8119024a 0x308201bc0370102 0xa2447a869f1272)) (q (w 0x206416c80dd05a6 0xde01f8037013a 0xfc01b8a5310f9 0x5f4519808102fa) (w 0x27341ea40378102 0xdc4b885530356 0x9ec08c8c6f0102 0x1e201bc08104ea)))))) (q (q (q (q (q (w 0xdc01fc9cd0b52 0x1d4a01bc0811406 0x30f4416407983ba 0x3ec0ce408190e2) (w 0x126c397409d81fa 0x1a3a092c82d105e 0x332c01b88a90e3e 0x27c092c979024a)) (q (w 0x279c6268806813f 0x6ec636417d9422 0x8c416826d0486 0x23c35882b10ea2) (w 0x239c071858500fe 0x5f443787750ffe 0x1b8c48486ed0cd2 0x1a0413941ab8a02))) (q (q (w 0x13e43728937105a 0x41e083814e83bb 0x279c3bd88331496 0xdc0ee8a110246) (w 0x197427c862b0356 0x140437189090dda 0x89c57b8cbe829f 0x28f40118d81081e)) (q (w 0x23c04387590912 0x284409184e700fe 0x1bb4334862b16ae 0x191a0d5c6e31212) (w 0x333c577854f15c6 0x21bc43b8a3d0afe 0x191421484f90356 0x20b20d5c6e712ee)))) (q (q (q (w 0x38c1588cfb0602 0x5f443b87750ffe 0x1ab427c814f0356 0x1b8c48486ed0cd2) (w 0x2340f8414f8a02 0x159c4738213011e 0x342428b8787167e 0x4b4098840f0bd6)) (q (w 0x2c5c44e8a6b1686 0x1e6c3b08793073e 0x19a427c814f0f1a 0x1b8c4be89090dda) (w 0xacc391414f8a02 0x6ae3c1848882fb 0x235a0eec9250659 0x38c3ff41f18fd2))) (q (q (w 0x2e3441242138eea 0x27a125c89710ee 0x27e19384f909ee 0x150c22686150bd5) (w 0x1d42130c4530c56 0x9d63a4875f1622 0x21c440b82130f71 0x224c5c6882084f7)) (q (w 0x25e404f428590e6 0x18ac4cf831100fe 0x198a04fc4f709f2 0x7c441042ab83f2) (w 0x220a160c89b10e6 0x24dc371861b0c4a 0x582167c6611152 0x17ca17bcccb139e))))) (q (q (q (q (w 0xb62186c4250546 0xb0443f439583a6 0x2cdc0fb82448583 0x225c1cf89d483ef) (w 0x207a122c877104a 0x24721d6c87103e2 0x18ac34143d584a6 0x21f403c881887ff)) (q (w 0x7de31581f680f3 0x342a204c061076d 0xb3c49b86e30c7e 0x252167c6611152) (w 0x21da241c009001e 0x226c5ba84899812 0x28f411387228937 0xfbc06844e7928e))) (q (q (w 0x14e637a886a8a3f 0x21fc3a98b9f0749 0x150e435887d073e 0x140a2a3c3a51b4d) (w 0x151e1cf85470bba 0x1f222b5c51b04c1 0x13e427b8979029e 0x102c1e984648aef)) (q (w 0x10240198191092a 0x15dc00c899f047a 0xa8c29483450c56 0x8945b282f5053e) (w 0x179438884f9044e 0x31e417e83070852 0x2d945f5826109ee 0xbf41838711044e)))) (q (q (q (w 0x98428d826118f2 0xa8e1678c228067 0xbd60478391040d 0x17d4151404b8096) (w 0x47400c8023029e 0x13dc18489790ad6 0x31e40198bc309f2 0xb3c0b0414f84c2)) (q (w 0x109403f85ef0bea 0x53c6508191133e 0x25e42b5811d0c56 0x13e46e584f70612) (w 0x98463c80331786 0x98463c8bed060e 0xc1c4bc8732829f 0x2f0c08e8bed10fe))) (q (q (w 0xc2444184f910d6 0x31e40a784f710fa 0xce2b5803304c2 0x11bc1308c79013e) (w 0x1d646838746813f 0x207a0a7c7450e76 0x53c16f8a6d0266 0x30c449583a4829f)) (q (w 0xe3c2588da7073e 0x146c04f414f829e 0x7ac34b409f84c2 0x21ac40c887d09fe) (w 0x23c18881cc8547 0x23c1888124839b 0x8c28d8327039a 0x13dc27c809f0032))))))) (q (q (q (q (q (q (w 0xc4c019826118f2 0x28f204fc26118f2 0x2c641d64125844e 0x35cc13a80870582) (w 0x20640998542839b 0x4cc2a3427590d6 0xc4e407882d1066 0x21dc4958547112d)) (q (w 0x35cc18981cd074b 0x91c132826304ea 0x2c645f58872839b 0xc4e438882d0ea2) (w 0x102e536898d0a8d 0x1b9420582a7103d 0xe9418984b10a06 0x1ce413a42a78b9e))) (q (q (w 0x1fb203cc2a700f2 0x1ae4196832b05ba 0x1ccc38384b50d5a 0x21fc2b383eb07ca) (w 0x21e41f085cb1a16 0x21f41cf87c11086 0x78438a42759106 0x9d429c807f0482)) (q (w 0x21f4417839f0266 0x9d643588011032 0x732153c2c50655 0x1e2189cc790a36) (w 0xc4c28d8079844e 0x20b2189cc790c56 0x53c3ff877516b6 0x146c04785170546)))) (q (q (q (w 0x98427c83130046 0x13dc04f846f0066 0x13e43158078829f 0x13dc019826118f2) (w 0x146c04f814f048e 0x2d6c3bb407984c2 0x9841138c78829f 0x172c10e85c48627)) (q (w 0x147a1d2c2630b92 0x58a205c92b0912 0x84c3ba882d0a12 0x12c427544b58ffe) (w 0x102c1d684b509d7 0xe941608275096b 0x145c27b862b0626 0x146c237809f0066))) (q (q (w 0x98403c8c7904c6 0x2384318431389f2 0xcac61686a510e2 0x1dd21d2c2e101c6) (w 0x201a28fc77b07b2 0x147c1d287ff07b2 0x13ac40f43a587de 0x38c61643d9902e)) (q (w 0xe943fb882d0eda 0x1c1a1d2c3ef07b2 0x1e0459f80e30e1a 0x21dc4068825112e) (w 0x38c258872689d7 0x20243be88731126 0x9d427583a51042 0x14d40f0821f07fe))))) (q (q (q (q (w 0xc4c03f82430482 0x27c28b84f70c56 0x98c28d803308de 0x98427c807918f2) (w 0x145c28d82a28483 0xc4e4f484ea84eb 0x23c25a82190581 0x8c13a85170a36)) (q (w 0x31e427c80790482 0x27c237803304c2 0x31e4214812509ee 0x10a4092407984c2) (w 0x23c4a580228433 0x7c4123824180fe 0x299c39b41dd83ba 0x1a040ee827310e6))) (q (q (w 0x350c3ab41dd8c56 0x8c09981c5039a 0x774220882d1066 0x73420a41dd8c56) (w 0x9ce27b84f9038a 0xa1413ac4630a29 0x9cc011871d0102 0x7741c784b1105a)) (q (w 0x13dc27c862b0886 0x208413a87468103 0x205c40f83d9165a 0xd1427c862b0102) (w 0x226a040c51b0a2e 0x90c5f5807f0816 0x8c20681c5039a 0x13e431580810496)))) (q (q (q (w 0xf62040c51b09ee 0xb0412983ef1196 0x2e620eec08f075a 0x8c5b881c5039a) (w 0x86428d80810546 0x145c27b84f90c56 0x13dc5b880188103 0x20403c40f981f2)) (q (w 0x98463c8033013e 0x9a431581b88067 0x2060a7880080f3 0x27e417887f04a6) (w 0x92a0a7c0dd13b5 0xca0dcc2a303ba 0x364c14241cd9546 0xb40dc86290afe))) (q (q (w 0x2b5401185e50546 0x155c0ed805f05a6 0x73422e89170a96 0x13dc27c862b037e) (w 0x15ac01985170852 0x2e343fa41b984c2 0x1d520e6c7ff100e 0x20d43b680e3073e)) (q (w 0x8662298c0283bb 0x864019424b8032 0x20b40ee883284e7 0x2a6c36441dd8fee) (w 0x94c03887ff19da 0x13dc04f81dd07de 0x14240ec427589f2 0x77413a877d1012)))))) (q (q (q (q (q (w 0x8c04f856b09f2 0x13dc0dc82730032 0x27e1398023011e 0x155c31582a512d1) (w 0xcc24e809e8373 0xcc2b5809f0372 0xd140d28032813f 0x69604f862b04c2)) (q (w 0x6e601984f70495 0x68431585c11aad 0xca125c26703bb 0x23c13d426794ea) (w 0x17d42a581af156a 0xc4c2ad861708a6 0x8c15180370c56 0x6e428b84f909ee))) (q (q (w 0x27c13080330496 0xbfc3ca41b984ce 0x21f443f88830e06 0x21da139c51710d6) (w 0x25e455b82cf02d2 0x8642fa802305fe 0x6e4139855b0c2e 0xcc04f81a504ce)) (q (w 0x146c27c84f704c2 0x11342f7403384c2 0x20ba04fc0330c02 0xacc04f41698b2a) (w 0x9ac5bf40338066 0x15d4296857c813f 0x32442c88aee834b 0x129421a80631596)))) (q (q (q (w 0x3242031c3af093e 0x18c1d485911576 0xdc01e406389ae 0x94c01140218042) (w 0x98622b85ea8373 0xec2133c3ef1041 0x297c2b0427384d6 0x17ba13ac1a50c02)) (q (w 0x1814159864514c2 0x6b421c87c684f7 0x1c8c0058c79002a 0x1bb20d6c27b0022) (w 0x804348427b86ce 0x14141f48d10850b 0x85c31b42a38a02 0xcac0e88621163a))) (q (q (w 0x4fc60f42a5865a 0xb3e54989bc8583 0x82189c6d70cfd 0x273a1c7c4f7080a) (w 0x14ac3c843a59992 0x237a1d6c08f16ae 0x2c1c05986df1116 0xa2453d82d30202)) (q (w 0xcb4190821111a2 0x243c49c89fd09c2 0x27b445486a50cc2 0x14d44b043b18042) (w 0x4946678d830636 0x13d427b882307b3 0x1e7a205c4710a0e 0x141c20583b107b2))))) (q (q (q (q (w 0xb9417182e1074a 0xec627b84f508e2 0xf4412383970a89 0x27042a7832d15f2) (w 0x28f4667850b0a1a 0x249c315880b0ff6 0x1a9433289770a0e 0x10cc18d43d19152)) (q (w 0xec443a812509c2 0x141c17083d10816 0x13dc01089ed1272 0x1a9419584f5074a) (w 0x13dc01089ed1152 0x8430684f5074a 0x183401043b189ee 0x25821ecc4f707a3))) (q (q (w 0x102e2768d39047e 0x20dc4968519024a 0x141c49383b107b2 0x102a1d8c4f70042) (w 0x18443b48125023e 0xec42028021124e 0x11ec27b80210a0e 0x1fc04786268763)) (q (w 0x18440e643d98c56 0x8428d824b0046 0xdc1e584f509ee 0x13d42fe89ff012e) (w 0xec4187892709ee 0x13dc01084050a0e 0xc6453a8096839b 0x249c1c781cd062e)))) (q (q (q (w 0x73627b84f50a0e 0x36120a5c14b0ffd 0x1f6175892700fa 0x13dc6c18725199d) (w 0x6da125c1cd09ea 0x101401e838f837e 0x11c412581cd09ee 0x141c27a830500fa)) (q (w 0x1f60e68309039a 0x92e20281b70041 0x20d43a4839118ed 0xf2e45f80688763) (w 0x55a202c0330f9d 0x20621e4cbeb0792 0x102e3ca882f0d3a 0x22aa206c51b17ed))) (q (q (w 0xa3c5ef442991fa 0x2d61c280b4851f 0x11d21c2c5ad178d 0x11e44da443389f2) (w 0x2fac0e98cd6886b 0x27046bb4439822a 0x1552220c5fd15e6 0x4cc246444d9662)) (q (w 0x5f6493817c88af 0x1e1a22ec25315b1 0x68c4dd44758c22 0x127667e861688f3) (w 0x1430884050079 0x306a202c2bd0c1e 0xf2457744b58066 0x13ae4e685a9188a))))))))) (q (q (q (q (q (q (q (q (w 0x14265688c790229 0x2a6228ac0e31459 0x17f405d85ed084a 0x1bc438e87b08a33) (w 0x1228fc9150dd6 0xf430784b5896a 0x16c444045298c22 0x14b614c82a88a57)) (q (w 0x1a241798b930469 0x5843308665121e 0x151659089888a87 0x151e0ff85af1709) (w 0x27022aac4f50031 0x26d4239455793ee 0xd821abc4f506ae 0x12ac5034361848e))) (q (q (w 0x11ce25484a30732 0xe643718db3093d 0x4740b080d11152 0x154c69b447388e6) (w 0x154c3358156893f 0x15d62ed8c668ad7 0x28222bbc1c5036d 0x98c04a457d80ba)) (q (w 0x161601b8940812b 0x26145de82231291 0x170c14c8adf03b6 0x316c0e280371062) (w 0x2d9c44682848447 0x20a439182d9188e 0x316c2d881c51062 0x120c06d458b806e)))) (q (q (q (w 0x30342c581a704c6 0x15dc1118b2918b6 0xa5c42982d881b7 0x2ca406d8201130a) (w 0x15dc0e280371062 0x161456f822318b6 0x36e01b87dd0446 0x36c28e85d30a55)) (q (w 0x71416c80370fba 0x27a111c0370fba 0x27e62d8adf0532 0xdc11187dd1062) (w 0xfcc4ad8048852f 0x2dc406e8297106a 0x1f743a48adf0472 0x73460d4049806e))) (q (q (w 0xc7c698882c839b 0x16040b287c50f16 0x20cc2d881cd1072 0x13c20b2c80f106a) (w 0x20bc3f288a90dc6 0x1840248bbd02ca 0xa2414c80dd0afa 0x2b54623811b119a)) (q (w 0x20d41f98c5b16e2 0x7144148483052e 0x1d2411180db0fba 0x174c4af4049806e) (w 0x86c143839503b6 0x7140248243181a 0x36e01b87dd0b62 0x36c13584931779))))) (q (q (q (q (w 0x12460682430436 0x88c3ee85b1038a 0x21c3a44049806e 0x2ef2024c0370092) (w 0x1f74131826918ba 0x2b7c0248223006e 0x1f9a024c0370fba 0x16b455f40db81da)) (q (w 0x5960f58d4881db 0x19e4097812b0c65 0x194c12781b502ca 0x316a0b2c1eb0cb6) (w 0x2ab45a641cd8512 0xe1400242238a36 0x12b425787ba8473 0xa5e2898004850f))) (q (q (w 0x1218fc4d915dd 0xd045c4438596d6 0x7ac3fa4483868a 0x12be01e861116b2) (w 0xcca278c52f0d51 0x24ec28e45138a1a 0x14be01b85530d4e 0x333a2bec5f30009)) (q (w 0x161600289470a62 0x21522c5c07d0c59 0xe0c2ab45c184aa 0x5e603e817915da) (w 0x294a1c1c6df0009 0x1a451e45c589f2 0x173e2348cdc8b93 0x7be0f783a30ad9)))) (q (q (q (w 0x20e21d1c6110079 0x13d403e882d0386 0x1222ecc0331056 0x1776496802d805a) (w 0x1766019878b0bb2 0x219401182150e9d 0x1ccc03f808f010e 0x12ec01e88630eae)) (q (w 0x261210ac1230386 0x714606824318b2 0x1fc04780230b26 0x2d5a2c9c0330c56) (w 0x122443485930fa2 0x48c10a88910302 0x1f427a80330c56 0x2bc23d82e6842b))) (q (q (w 0x2be19688ab048e 0x22a417b814f02c5 0x21dc2c980af0d4a 0x8544378ba91082) (w 0xcc27a807d0bb2 0x275422287ca815f 0xe7c3c38cc90b26 0x1e843cd86110416)) (q (w 0x2bc3cc87910f26 0x2be03e84f50066 0x1e720a7c59302c1 0x15ac2b788730386) (w 0x91c56f802319f2 0x53c45486a5065a 0x1764010862b1882 0x146c14083a500fa)))))) (q (q (q (q (q (w 0x2be27a8033015e 0x6045d481c30f0d 0x1f4057803d0c22 0xcca057c03309ea) (w 0x98c33a414f84da 0x11b20e1c62b04d2 0x21c56b42158c56 0x18ac0c542f78fca)) (q (w 0x183401e418b89ee 0x1f922b5c03708db 0x122f2c3f111f2 0x108400245f39292) (w 0xa6614c80048843 0x1214dc29b0009 0x17b400246018c02 0x17ae2f580048bdb))) (q (q (w 0x122f7c5ef0009 0x2374002451b8a36 0x14762e8851c8c0b 0x122f4c5e90009) (w 0x17f400245e38bc6 0x107e20f80048bfb 0x12213c4270009 0xa7c0024425884a)) (q (w 0x17fe2ff8004853f 0x12150c2a10009 0x27bc0024625917e 0x18c64ef80048c4f) (w 0x1231fca3d0009 0x29a40024641938e 0x198e45a80048c8f 0x12335c7b70009)))) (q (q (q (w 0x2fc00246038c06 0x16762ce8004817f 0x1233aca8b0009 0x2cc4002467f9656) (w 0x1a1e54f80048d07 0x12346cb6f0009 0x1584002468f96da 0xd361a680048ac3)) (q (w 0x12348cb4f0009 0x19ec0024697928e 0x1aa664980048cf7 0x12358cad50009) (w 0x174452c46b998e6 0x1b7e66780048daf 0x12378cb690009 0x160c00246f5997a))) (q (q (w 0x1c0e5b180048b07 0x12386ca5f0009 0x2a1c00242a98552 0xafe15f80048e2b) (w 0x1238ecd210009 0x27e400240e781ce 0x1c8e62980048e3f 0x12393c7a50009)) (q (w 0x2fdc002472f982a 0x1a603480048e73 0x123a7ca950009 0x16d4002475598be) (w 0x1d5e66680048b6b 0x15a22f3c5e70009 0x272c00245698ba2 0x25e04b80048f07))))) (q (q (q (q (w 0x1237ec6fd0009 0x191400240bb8176 0x1e4e69c80048c8b 0x122e3c5c70009) (w 0x170c00247998ffa 0x1e6e49d80048b87 0x123cfca630009 0x124c00247a195ee)) (q (w 0x1b6e36d80048927 0x1211fc23f0009 0x1744580448f891e 0xe1e1c380048f4b) (w 0x123d6c9db0009 0x14fc002439d873a 0x6c60d880048a7f 0x1201dc03b0009))) (q (q (w 0x28d400240398072 0x92e2e8824a8f6f 0x12092c1250009 0x13b400242ab8556) (w 0xf2e1e5800489db 0x12273c4e70009 0xc3400240338066 0x9861308004861b)) (q (w 0x12031c5d100c5 0x7c400241ad835a 0x9d613a800483e3 0x1228cc5190009) (w 0x14b400244418882 0x103620680048a5b 0x12226c44d0009 0x10cc00242818502)))) (q (q (q (w 0x27e04f80048867 0x12076c0ed0009 0x88c00245d19342 0x1ee653a80048447) (w 0x122e4c5c90009 0x164c00245d98bb2 0x2be05780048b27 0x5d2002c4110009)) (q (w 0x59c15a4175886a 0x280c137803e856b 0x10462108bca807f 0x806100851d1789) (w 0x35b221ac72d0c39 0xfbc514472d9756 0x201c5ec88088f77 0x295c4d788068f8b))) (q (q (w 0x203427c8a771012 0x2bbc1e688a709de 0x1b9449b88050ff6 0x11a440084ab0a02) (w 0x2424508880689df 0x1fda3e3c5010dc6 0x4140118cf90602 0x1ffc53b88090f8e)) (q (w 0x1bb435684ef09ae 0x11a41e688010a02 0x1fec45384ab15de 0x2c92082c787100a) (w 0x18b42298c030612 0x1ffa1e6c5b1060a 0x176c4f987a90b9a 0x1d142ea890912d6))))))) (q (q (q (q (q (q (w 0x91c12f8ab70dc6 0x203458684c5174e 0x4143c385b1079a 0x1a02277c4691002) (w 0xf3440647c7898a 0x13bc40487c7079b 0x13be23488010f0e 0xc043e4c6d716a9)) (q (w 0x2022277c4ef0fee 0x1f4e2cb87d1986a 0x18541bc81c10ad1 0xc2459287d30c52) (w 0x30bc3d483010fee 0x200401184f90b9a 0x1fec577830508d2 0xf2440441c1900a))) (q (q (w 0x275c67c82470ad3 0x1bb435683010fee 0x7043ff84b30a02 0x2bbc2778023020a) (w 0x11a440088050ff6 0x31540e741058f0e 0x35b43e383c90fee 0x20143fd8aef1012)) (q (w 0x11a44008105101a 0x1f243fb41c18f0e 0x1bb435681c119f2 0x2004082880d174e) (w 0x13bc011878708d2 0x7062cb8438820b 0x8c3e8880d0a3a 0x13be23488008873)))) (q (q (q (w 0x4a411644398872 0x2bec5d087ff11f6 0x23b41cc83a91012 0x87430a8c9101e2) (w 0xc9c4ce86290636 0x3c63fa87870b22 0x275c12382530ad1 0x11a440080f10956)) (q (w 0x203408280230872 0x12cc49f87fe81e3 0x41c50d422d8f0e 0x19a432e832b0242) (w 0x8b428086ed0d5a 0x1fd43c3846f0ed2 0x3c607884ef020a 0x41e3fd880515dd))) (q (q (w 0x9644d7812703e5 0x24dc17682ef04a6 0x17e42eb88090c86 0x7443e386ed0dca) (w 0x292c5868ba7156e 0x1fd43c38803098a 0x13bc08380f1020a 0x274c2ef82ec81e3)) (q (w 0x2bec37686e30c86 0x230460d802319be 0x201c3fa87fb100a 0x6f4406410789f2) (w 0x11a44008105020e 0x41e403846b0f0e 0x280c1e4826f0d4d 0x41c5ce87fe824f))))) (q (q (q (q (w 0x201c28e81271012 0x11a440081050fea 0x20143fd8aef0f0e 0x2eea083c0f10fee) (w 0x32bc136830f0f66 0x300c50c83ef0e8a 0x13e42298cc90ffe 0x16b43c388051836)) (q (w 0x3242093ca031012 0xdec116c1e10732 0x1b8c321890905e6 0x12cc2f085010dda) (w 0x18a094c1290d6a 0x49c09487ff09f2 0x1fdc08287f50b22 0x1e1c234880101e2))) (q (q (w 0x41c40287fb15de 0x190c2eb899480c7 0x2e9c26286ed156e 0x1fd43c38063101a) (w 0x11b42348801020a 0x3c6234846c80c7 0x11b2082cafb1011 0x320c011410788de)) (q (w 0x2d0c404839919f2 0x18843fb85d50d02 0x1ab425882ff156a 0x32dc37289370dda) (w 0x4a650a8d7e824f 0x201a137c2890bdd 0x20240028517088e 0x9c43fb8b250dfa)))) (q (q (q (w 0x91c136826904c6 0x300a136c7ff100a 0x9b401485db1362 0x11dc4e0847100ea) (w 0x5bc3fd880508f6 0x203427a84f70a16 0x1024613426d80fa 0x2b40d08b330cf6)) (q (w 0x141c03a8029072e 0x5bc23d84771382 0x13dc27a850b00fa 0x3072176c8050ff6) (w 0x12bc5c6820b05f6 0x196c0f0879f100e 0x91c23d89c119d6 0x9b43ec808f05da))) (q (q (w 0x13dc01e87fb100a 0x1f440684f50ffe 0x8ec27b803d0c1a 0x31aa136c8050ff6) (w 0x1ffc1ed84d10732 0x1a9408e8133129a 0x97c1f9832d1202 0x201a176c26d0e8a)) (q (w 0x300c33d87d902ca 0x2d243fc87a70ab6 0x1b1414a836b06de 0xf467587e50cca) (w 0x3c423d847708d2 0xfe417687f70e8a 0x5963fa880904da 0x22a41e486a51521)))))) (q (q (q (q (q (w 0x11ec4e08ceb0fca 0x9b43a287fb100a 0x73a176c1650fee 0x11c42a98bd30f36) (w 0x1fec40282ed0b52 0x11820b2c16501e2 0x59205cc4f70172 0x156c13a416588d2)) (q (w 0xe6433185ad0a36 0x201c14a83db06d6 0xfcc33282f70d8a 0x11a467587e5010e) (w 0x1ffc13687451012 0x59440287fb0582 0x73a176c47b01e2 0x2034105815705f6))) (q (q (w 0x2014027807d0a16 0x13e01e82eb0ff6 0xb043ff80b903c6 0xbb40b288050ff6) (w 0x35346a787d88173 0x33ac3a281710fee 0x9b423480b902d6 0x256a0e7c0b90a1a)) (q (w 0xe6421083db19d6 0x78e27a8c8917f2 0x2032160c30b02c9 0x78c3ff82c10416) (w 0x5c40b282eb01e2 0x73c40483f307f2 0x11a401e826d0e8a 0x2e428880b902d6)))) (q (q (q (w 0x73e28d85468173 0x1c0a0f1c38916f5 0x1a341c28739018e 0x1d146c580aa84db) (w 0x20141f783f11012 0xbb621080ba8583 0xbb440688b9174d 0x2fe42518787023a)) (q (w 0x1084019845f01ba 0x201413684691002 0xbce4f58aee85db 0x201421080330ff6) (w 0x2ac60e817e85ef 0x117c01783f90152 0x57c0b080dd00fe 0x11bc28086e31152))) (q (q (w 0x13cc34883c7079e 0xbdc08e813f0286 0x9b434784210066 0x19ac25584fd100a) (w 0x1bb456289b88153 0x2004054850109ae 0x2014210803308d2 0x2a617b811d0956)) (q (w 0x20041e282c11451 0x19fc234860b06d2 0x1a442198375005e 0xbb41cc814306d6) (w 0x9b405485b50946 0x20143fd83850d1e 0x1392017c4210066 0x29dc4068809098a))))) (q (q (q (q (w 0x117c06e84ef0c7e 0x16d43a183bf06f2 0x2fe43c384a3023a 0x2802054c4210066) (w 0xcc01782c18a36 0x54a054c0a90842 0x412176c4210066 0xf84160874314ee)) (q (w 0x22a440086e3145a 0x374333815f0172 0xbc00480a905da 0xcc21084a3023a) (w 0x23c59b87d88153 0x14fc3e5853b00fe 0xe2421e83690752 0x32c22f85ef06d6))) (q (q (w 0x2a43d4871d018a 0x128c1cc811d00ca 0xcc40287fb0b6a 0x9ba032c02f0842) (w 0x1fd455b82ef0bea 0x313c56340a9901a 0x2a433a81430322 0x230445083cb023a)) (q (w 0x12ac01784210066 0x2bec376864307de 0x20140328c251002 0x416404846b0ff6) (w 0x3744dc84d70151 0x1084019811d02be 0x140437686430cd2 0x1fec4028c251002)))) (q (q (q (w 0xcc17980650956 0x2a63fd88050842 0x1fec40283c115dd 0x2cec3ec426f80ca) (w 0x10cc4db8745011e 0x4740c882df02c2 0x9bc1e5867514e2 0xcc08285a90152)) (q (w 0x1bb4334802f0842 0x201461288010a02 0xbe03284ab0ff6 0x5d43c38b7d0e89) (w 0x19640287fb0172 0xe9c1dc82970699 0x7c1cc80530d7e 0x1fe43d388a507ba))) (q (q (w 0xfbc2d985630902 0x1b8c57d401f8a36 0x88a00fc01f129a 0x202401788050ff6) (w 0xbc01e80e9003e 0xcac3f98994803f 0x95c12d890f0d4a 0x29e434e86611152)) (q (w 0x5dc3a283f90fee 0x1fec401835702ea 0xf40748ceb100a 0x1e1c09084f5005e) (w 0x2022029c7f50172 0x200427a805300ca 0xbc67587f5003e 0xbc224803c803f)))))))) (q (q (q (q (q (q (w 0x1864353401f803e 0xf2029c51d1012 0x20143fd860d15de 0x2a62d486d280cb) (w 0x2f9418c85ad19b1 0x41627483a90b22 0x1a84047811d142d 0x9ec3fb4177900a)) (q (w 0x29dc404831515f6 0x2022137c3bf0786 0x9bc0bb83ef0382 0x200403181050a3a) (w 0x1f64032835d01e2 0x41623684f9101a 0x5de1f788c31011 0xf8403280f11002))) (q (q (w 0x181c28241c1901a 0x1fd408287ff0382 0xc2c3ec80f11002 0xf72082c063101a) (w 0x224497894d085e 0x14143a286ed0dc6 0x91c53b83e107fa 0x14c2d483c90b1a)) (q (w 0x3c440088091ada 0x14e08287d900ca 0x156c22e8b490fed 0x1b5c5a440898a9e) (w 0x8cc12981c18fee 0x1f64047854b035e 0x2bec376892f0b5a 0x9bc1b5875c84df)))) (q (q (q (w 0x18643ec80630112 0x1b8c4a683ef020a 0x14c078880115f6 0x25dc19881c08113) (w 0x2bec04486e7100e 0x2004031805307de 0x41430c87d901e2 0xf3409387fe80a7)) (q (w 0x3c4400806309f2 0x9c41e4406380a6 0x11fc0318c1a8113 0x1941b1835d01e2) (w 0x1ea2031c10700a6 0xbba082c139027a 0x190c24681078bc2 0x2bec37189090dda))) (q (q (w 0x16443948578824f 0x49c1cc839f100e 0x190c3fa84b1101a 0x33fa093cafb0dda) (w 0x190c4848127020e 0x202457d86ed0dc6 0x16c409983f90112 0x200403280630fea)) (q (w 0x2032083c05301e2 0xf843718cb702ee 0x41c46b8a171152 0x19407888010266) (w 0x262a031c0630fea 0x1b9c4bb84130b02 0x11b2032c6e5126e 0x18c3ff8053127e))))) (q (q (q (q (w 0x18e138815680a7 0x15fc6718a5b0291 0x18a44ff854f0ab6 0x1dca083cd770c2e) (w 0x15cc44d41278c1a 0x5de1f08c3112ae 0x7064b2820116e5 0x8064e683c906d1)) (q (w 0x9be1f0815702f5 0x2f540ab8bd10401 0x273413b82e68403 0xa5e07e88c684f7) (w 0xb0649084d11245 0x20e2179cb410a05 0x20bc419883507ee 0x1b3c22542f78f16))) (q (q (w 0x11bc081431b8a0a 0x40e01b800701fe 0x2bba167c971059d 0x25c41b4435792e2) (w 0xdbe4b8846486d3 0x28721bac9711181 0x25c4146437b92e2 0xe164b889c0851b)) (q (w 0x521c4c9710b45 0x25c4008401592e2 0x2e4b8800a8023 0x2fa1d3c9710f45) (w 0x25c456d40bf92e2 0xf164b889348783 0xfea1e3c97117fd 0x25c45e943c992e2)))) (q (q (q (w 0xf364b88c7a8797 0x325a1e7c971191d 0x25c42c143db92e2 0xff64b8870287f7) (w 0x137a0f4c97103d1 0x25c44b6440992e2 0x10ce4b88cc2885f 0x1352089c9710225)) (q (w 0x25c4350443992e2 0x10fe4b8843e887b 0x552223c9710e5d 0x25c44da415592e2) (w 0x114e4b8859a8897 0x25a230c9711441 0x25c43bf409792e2 0x12be4b884c888cb))) (q (q (w 0x2612264c9710b8d 0x25c456844d192e2 0x137e4b884ec89ab 0x8ea272c97109cd) (w 0x25c40d6423b92e2 0x11064b88440835b 0x1422226c9710899 0x25c42ab44e792e2)) (q (w 0x5e64b8817889d3 0xc7a0bac97102e9 0x25c40c5431f92e2 0x70e4b881c28317) (w 0x27a276c9710b25 0x25c4111409f92e2 0x9b64b8826c8447 0x2002100c9710401)))))) (q (q (q (q (q (w 0x432277c0370a52 0x2d61dd810b016a 0x33da085c3db036d 0xce419b868b0d8e) (w 0xb2c16c87f88777 0x209c47881af01ba 0x236c40882330602 0xb2c00145098776)) (q (w 0x19a438781630b6e 0x1604505870712fa 0xeec119850910ae 0xd1c1a4833d0672) (w 0x14bc14742cb8696 0x20ea147c6a717d6 0xd1e30780330c22 0xce422b43498f9e))) (q (q (w 0x2ab4226434b8676 0xce424343bb8a36 0xd1c31644578676 0xce419b8cf6868f) (w 0x15fc05f85c8890f 0x121c36187010ace 0x121e19e83350672 0x1b1c45284691085)) (q (w 0x121c42b8a0b0e0a 0x184441d85ad1096 0xce419b83470c1e 0xd2442787df067a) (w 0x22941f78a048693 0xcdc25584cf1086 0xafc0e744878672 0xd242d88346839f)))) (q (q (q (w 0x2b042ff8368868f 0x299462185210392 0x16b427a83350e3e 0xd1c3fc851b0e4e) (w 0xda41d487848693 0x72411c8ac10072 0x1c9c2d683350a42 0xe61a387f90a36)) (q (w 0xe41d7899718d5 0x146c2d68349083e 0xebc38681a48693 0x132c5608039037e) (w 0x16b428d83490896 0xe61a387f9066a 0x94c425808f0595 0xd1c3fc8037104e))) (q (q (w 0x178c30b43498fbe 0x29dc27387430b72 0x6a414685530926 0xe142388349109e) (w 0xd1c3fc83350072 0xe627a8c1b09ea 0x18fa1a4c4d3074d 0x159c42b857f090e)) (q (w 0x1b0c380833d1416 0xce401c8843114a 0x107c3db4487866e 0x14840e48ac106d2) (w 0x1c340d283a9075e 0x16b428d87270d2a 0x1fe419a84871096 0x1f7a243c84f068e))))) (q (q (q (q (w 0x1f2c04784cb965e 0x47402e82df0e96 0x210c2438339066e 0x29c26542df8072) (w 0x37403085e50e96 0xcdc16f83fd0c4a 0x121c01c88430672 0x2af433342df8dea)) (q (w 0xb7c2558c1917ca 0xb7e2108033001e 0xeee24383350775 0x10841a38ab30ff1) (w 0xefc29944cb8066 0x16a41da845f0e86 0x132c29080fb0e4e 0xd1c3fc85b50776))) (q (q (w 0xb7c2108033090e 0x16a41b089d681f7 0x1fe401b8827066a 0x121c01c8843068e) (w 0x121a01cc0fb0956 0x163c65340fb8f9e 0x1dbc07280a685bf 0xce419b87df0aaa)) (q (w 0xe441d80fb013e 0xe61a387f9090e 0x27e19d833905e5 0x5400580110a41) (w 0x215c3c683170632 0x210c04f84b10966 0xe441f8335051a 0x16e42c68a7707c2)))) (w 0xcd428d844d0d06 0x4fc3470ff2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,282280554095039643588122443815),(1,3874194599633979097127),(2,15772065906),(5,98967590600839),(8,98967590600843),(10,98967590600851),(12,123160269013145),(15,71032472414033342697488407),(16,14362820694),(17,1425454),(18,15238852613418789494818),(20,515043509127709532471063355532),(22,1008928924963889216),(23,986406528108871734),(24,8781474434036232544391),(25,14967038066),(26,1085491769372958889),(27,1581239),(28,14697775171),(29,842273745229897842),(30,14362787926),(31,16174817455),(33,193528878473313),(34,563003285842878523),(35,1071953480082858126),(36,12281446446),(37,2676350789927893805992545740904227871224315930),(39,4888617853996547120836341077336118),(40,6752017296563823403055),(41,12214755382),(42,16174940333),(44,810742502202146832),(47,1071953480082833547),(49,132505111224465),(50,1589839395522699361),(52,121510666362994),(53,819738705199775883),(54,9297861653862831333457),(56,62126769496111),(59,7564029863616033464461),(60,1004398935513636999),(62,16980386015),(64,67706561197861988341252110),(65,950361788171845811),(66,35737282232337),(68,132504909897873),(74,6530935627145324609670),(75,8043744285425212391538),(76,8781713157805590659276),(78,7932973750639742083210),(79,132506922664003),(81,35737819283503),(83,40686628233238),(84,16175087830),(87,1013432524591038578),(90,3122240456194974104802940117469849163925635078),(92,123707273224246),(93,139103389237362),(94,911224823001645758591151767566),(95,1139531116677972082),(96,134155653800114),(97,1058473470210654343),(103,14161469587),(104,43985431379982),(105,136125575894832257351907518491613175422997),(108,436899197472956445),(109,3948013091778682077198),(115,129206173671538),(118,1058463571317407858),(120,15100985459),(124,122609976402073),(129,106113006715019),(130,8080493645739030790198),(131,76473561182720335795355800),(133,102816619528327),(135,166029410197518),(136,981883686357368922),(137,6493943047711609700491),(138,16175087782),(139,1292568831143108634),(140,100617394946216),(141,873798942822842502),(143,139100704661673),(146,139102986281074),(147,117657945661464),(148,436896997979840537),(154,123616354638624696568184866),(157,8855279414832968810608),(164,1080962878159519856),(165,981886985562406939),(167,106114617442449),(169,999917328870326407),(170,842272097640358027),(171,16174940336),(172,157233854144537),(178,1013412182954844214),(180,8265006088930583592985),(186,8302034752696118091921),(187,76171108074098835780804689),(188,1139534413803561105),(189,131956428898385),(190,1139531664017686696),(192,138552827887740),(193,8670987650769452613770),(195,71939720181063231424790694),(196,23757471843),(197,1013432523785863336),(198,873792345753075846),(199,873796743799586950),(200,124804368777350),(204,122105197422654854925770786),(205,19261169761),(206,873793445264703622),(207,8080547703228344787078),(210,8781708649256550039720),(212,16175079597),(213,414381199000289294),(214,9334971345583723577458),(216,1076463127560872050),(217,1711436585662947419),(218,1324087979945549830),(219,12550856870),(220,95665095450673),(222,563012083009724445),(224,4827743376902725845948149714174067),(225,8228058602125911007374),(227,124258304254087),(229,819750800968704134),(230,12282355763),(231,8855495604109569286258),(234,7017998479299053705291418459914246),(236,10552618574138192035887),(238,579424553153906724231464738985),(239,864793941181685847),(241,15973556390),(243,17780452848009533727295386665674227718),(244,8302034746648804196509),(247,1630361895557357579),(248,4612199482117329477646),(249,262473513392659557448776220682),(251,70730388533078430749868174),(256,132506184974480),(258,837765199746654346),(259,216198623455821838),(260,1053937981860438154),(261,864759854039490618),(262,1053944579064422538),(265,981884784526180375),(266,1004403334030155946),(268,122609976336553),(273,8892389109851322073202),(276,9298163418683137220747),(278,129758143275051),(279,131955757547575),(280,95662478245914),(284,129205905178738),(285,1013431974969450641),(287,1022417732271136882),(288,130854166069263),(290,76170960693835115746967566),(293,117660026454131),(304,5111771407403723097935866404495474),(307,1080966171660525626),(310,8338914727845095194738),(311,123157114650705),(313,132505111224489),(314,8781708649256549941362),(317,1085485169551540369),(320,8338910223695779127410),(322,4868367635366576983066464839057547),(323,117269494288334069109948482),(325,131955758121072),(326,1085491219483205826),(327,76171219029343333883756718),(328,117661100335270),(329,3209990202045057146898),(330,1504264402646474766),(331,118209782341767),(332,100617462112370),(333,102816485367922),(335,102816619585650),(336,100617327632498),(337,15054128499942016950338),(338,960756330244797695202607767586),(339,175926222970903),(340,8338910223695174844530),(341,71032620132097276119171186),(343,4317051569788667977746),(344,1288149352678916118),(346,542279700448223087761007190156),(347,62128917102606),(348,8670974137219241312424),(351,139103992987762),(352,8302034752696185471131),(353,1597552),(356,14351864159359312551942),(357,4169446082655348449294),(358,563003283695091741),(359,8302034750497094869137),(360,100616455241779),(367,8892402629445491744941),(371,1085485170961023128),(372,1950159247186976782),(374,986406525961560178),(378,8855301925677031571482),(379,623994323983093674675828031552),(390,1017931725836279922),(393,1562799104315334681),(397,3579060208552580268054),(399,995415928602116253),(400,172629432950834),(401,157787502420015),(402,594245071879327059109264850984),(404,1360184397399375886),(408,111225787599529898595065903),(419,548919),(420,626470204061641928775583727810),(421,190221619060795),(422,9298240006266491060338),(426,14499591248083033849922),(427,14430077122),(429,532372856547274895651708911754),(434,71032767692543465094471831),(435,238051851247663),(436,116561924391106),(438,229256563949660),(439,118211191783577),(440,1468220762355195910),(442,1139532216458084546),(445,7933050323380293140618),(447,1657386792527667271),(449,139102315233394),(450,15101165762),(451,56524034345510701504708722),(452,1135039612953796816),(455,12550856873),(456,1080969473349263407),(458,100617193595030),(459,70427603630808318149271692),(461,8707921672963121168558),(462,513446095272419373),(464,176483293945915),(465,14362787895),(466,119859250954267),(467,76473413581743948660539586),(470,10552501466254229069871),(472,911196411547415071453704880175),(473,62128916914198),(474,128656552321162),(475,128657491845258),(480,995415927595483293),(482,76472749431397803013767362),(483,986406529988247702),(484,1013426478418247825),(485,72846562326919316359364784),(486,842273747646120104),(487,6899906535768945041562),(488,14362820723),(490,508942495175196686),(492,122607359049743),(493,842273747176317063),(506,193521630584905),(507,4612194984015663071261),(508,100065222246415),(509,9335115471219039158386),(510,986406526230118514),(511,8892375601248845799566),(512,102816619528342),(514,1974327),(515,64684689505835159558946870),(516,6899906541266771706006),(517,67706930285898837292089358),(518,129203019341938),(520,70730351788231059991249010),(521,13577366650333239771233),(522,8228121655819296432294),(523,563012083009724508),(524,12470512451469814947858),(526,1004398935782244491),(527,120410819158130),(528,120410953375858),(530,118211661160562),(531,120410684416114),(532,1589877333371527233),(533,117660630016064),(535,139100771647642),(536,508960089576054831),(537,98967590625448),(538,226507784880236),(539,8043483056850581823504),(540,139104597450987),(541,102816619585708),(542,8191340768109532520602),(543,139100771647627),(544,9335047914476117966962),(547,8080642278820318175346),(549,1013431426891710658),(550,129206308061298),(552,35737349513238),(553,1085484072456175761),(555,1558314197057232963),(556,1288079524898250777),(558,4169432588351288385583),(560,626464763378944827230893162510),(562,8080516178031825715357),(563,3407841001077535926276414782881841),(566,14362787955),(569,8191340772500666187790),(570,100066027823132),(572,1080969475833340048),(577,129205704024239),(580,1135035763588563019),(581,1017936122473537670),(583,1099002568859426930),(584,157236270161967),(585,16174719090),(586,8781492448434943303819),(589,827020117424760866123944001550),(590,139104597336257),(591,9298244511517398925483),(599,8781492448984833523869),(602,14429839474),(609,123314123386407213708361757),(612,8670983147167744909426),(614,76171182144862937690120394),(616,98967926169768),(618,98967590600871),(622,1441283835039711280),(623,1139509673315336306),(624,1927641255895326746),(625,11584821020907001929754),(626,9335070435771178877042),(627,132503232151720),(628,8302034753245874233489),(629,16174997680),(630,1013432523986714639),(631,123158255755360),(632,134702188298408),(639,10552546536331604877359),(647,55012581810496695578968118),(649,123710024982704),(650,436893148011249689),(652,9335070433022802575474),(653,15772442738),(654,15705333875),(655,5111761502068322584148190983626799),(661,124258102993071),(662,68312352552513623454531698),(668,70730425570638329293258766),(673,55313890536329616965189646),(674,435578046347548528560927475474117658091526),(680,197919140020264),(682,122610244763801),(686,1004423125709242521),(687,1058470171944280203),(688,1099007516862759026),(690,35737349341198),(693,14362878067),(695,9298239982621621100591),(698,70125593644932582421684369),(699,12550856879),(701,1071985919098724522),(702,124258908258418),(706,139104261390450),(707,277331515939561726010775109666),(708,7383693401798483610300883088785451),(709,16980492513),(714,35737819103257),(718,9003029041347177382002),(719,1135039063399415980),(720,981890832914423898),(722,8338892193903838355629),(723,4612203985716956848142),(730,990912328974811250),(735,589325654546643882297691291803),(736,508932599234871313),(737,129208186880114),(738,132506923524311),(740,1139540462728306802),(743,123705259122711),(744,12282306674),(745,1630359),(748,1004408280489803840),(749,96768768483463),(750,1008928926440357952),(754,53332488142865),(755,1058461923124076658),(756,124808731189362),(757,134155586912370),(758,134155586650226),(759,134154512908402),(760,8634076146022420242579),(761,129758144053362),(765,76473192009125538680750227),(766,16980549746),(767,16443416690),(768,16443154546),(769,1139540462795399282),(770,7158178972145177116786),(772,9335156000865027162198),(777,224308023181366),(786,986406529451376754),(787,1017928977057505394),(791,14351864145614343323654),(792,8338928240844812271730),(793,14499438098204019736582),(794,127558516924591),(795,14315123789751604543522),(796,14942159955973048975366),(797,15089733908562725388294),(798,15089887040847405711394),(799,139104060407922),(800,842273746773524594),(801,3547451),(802,16376160370),(803,115461003321458),(804,986403777450582091),(805,3547409),(806,842273747041968275),(807,94909310753744476157894682),(808,3514649),(809,211692274780913678),(810,102816619511955),(811,130857454813398),(812,3416349),(813,216198623455789070),(815,3121439),(817,129208187142258),(819,67103500542408130997485714),(820,3547423),(822,1139542659670802544),(823,14794739135668052885538),(824,219909976670262),(825,824208763950424112),(827,3186983),(829,1058473470143823986),(830,3350823),(833,15772328050),(834,292760367212609550),(835,8191345281052122964082),(836,3481903),(841,563008783400542222),(842,15168102569),(843,139103388975218),(844,76169411027718040785748122),(845,9298239962829606887517),(846,292766414593564686),(849,80273610948709),(852,102816619225202),(854,3547457),(855,3285347),(856,102816619479154),(857,3285357),(859,122408351372412926619615298),(860,102816619503730),(862,1837515931799576582),(864,37783101309053013345042446),(866,3481935),(867,3514703),(872,8855491120847081283680),(873,132507124908246),(874,23287308344),(877,9298244509314483101810),(879,16980443250),(880,481935193276629006),(884,436893148682575897),(885,1080944184179867760),(887,11585037213481465954351),(888,8338874179505261527154),(890,986406527370879090),(891,1080963972637270070),(892,157233317101590),(895,999919526887243932),(896,3416427),(900,139104396075184),(901,15101288623),(902,124257096343666),(904,139103456157864),(905,1139543212648267957),(906,126037084298727963822350362),(907,837770148085809267),(909,986391134678147211),(912,4612208495361750614042),(913,1099009712664666226),(914,139103859138747),(915,1017933924591100018),(916,172634801659930),(917,8633918497494601515146),(918,8597191644727988781110),(920,8634076146022420430995),(921,4612194984015327617050),(928,508966136890007600),(929,1067475172176052429),(935,968376736503881842),(938,8634076146574324047986),(939,107214867447922),(946,810742502202212376),(947,10552375365464662663215),(956,157236001824782),(961,842273747041992818),(962,71939757254709658328088714),(969,15168086130),(972,102816619552882),(973,15570739314),(976,14094344306),(978,138554035830899),(980,819735405792378934),(982,102816619348082),(984,864771402066083904),(986,9335151511563212128460),(988,16979927154),(989,62128917135430),(991,106114214764689),(993,1008886590141939808),(994,827016490425706836343770366006),(997,40686628061198),(999,1974494),(1003,1135006073687965820),(1008,1288077326143430681),(1010,19193315345),(1013,19194372110),(1015,157236001693710),(1038,12282355761),(1060,409863304178499598),(1071,8855405529915917942896),(1072,131955757572208),(1092,1080966727188471920),(1094,132503433552038),(1098,936843840987472008),(1105,27649384496),(1106,1504264404458881094),(1108,3383583),(1109,1441258545668300865),(1110,1080983769819512859),(1111,157236270161942),(1112,292764765326065678),(1113,1008908577555570715),(1115,3383599),(1122,1058448728514674830),(1124,100617059246215),(1127,8855419025868775497821),(1128,117657945956491),(1129,12282380311),(1131,157236270161934),(1132,1080956830509563958),(1137,1085496717913800790),(1139,157233853964302),(1140,292766414593671194),(1141,8154325639884241059904),(1144,35737349308430),(1145,25841342136342),(1146,1414189110826254383),(1147,963850593868234838),(1148,157786428899408),(1149,3514721),(1151,176478126571600),(1153,132504104542368),(1154,2951812344557387202574),(1155,138554640253129),(1156,3383643),(1157,4169446099150976016410),(1158,508960090381361199),(1159,3416379),(1160,2580767),(1161,4169401060403439853593),(1162,1134987379708313724),(1163,1022435325195247754),(1166,292760367212576782),(1167,1360182748199043086),(1169,122060556427459),(1173,1135026965348057115),(1174,117660630564928),(1175,3547439),(1176,1558304301452582941),(1177,100617260753046),(1179,3416445),(1180,3514655),(1182,122060220686486),(1185,123157516910679),(1190,3383631),(1191,53331683262478),(1192,194069171585038),(1193,3416411),(1195,138554102481008),(1199,127556637876399),(1200,12282405030),(1201,199027308986435),(1202,15973507238),(1203,1008926173768187931),(1209,1076488418476318903),(1211,3481969),(1213,130857655943341),(1214,3383659),(1216,15975704609030874193934),(1223,2170465435547780508135207559380998),(1224,11142315338119445266446),(1225,85218661367830),(1226,172627285393437),(1227,1071985919098314891),(1231,130853629173902),(1233,109412398870107955571154991),(1235,122060489121946),(1237,1080959577744744497),(1239,1711436585461702748),(1240,14362927238),(1243,999917328870465671),(1247,864793395117564060),(1249,7084387452663326171179),(1252,1998953),(1254,1974467),(1257,1022605575950266458566918889514),(1258,409872651033993230),(1259,53332488495152),(1262,12282175623),(1264,999917328870744214),(1265,157788307988571),(1266,19261038684),(1267,53332421091350),(1269,999919527894032538),(1270,157236001456153),(1274,28991823964),(1277,157783878352922),(1278,391845605993062425),(1280,8634076146574324023500),(1281,16980517057),(1285,13356005721448725102666),(1286,1071984269831356616),(1288,1558304301117038621),(1290,19261038672),(1291,53331682869262),(1292,6509772817),(1293,157234122432534),(1295,12765709902292852490266),(1297,436899747497394202),(1298,62128917135407),(1299,193521630584924),(1301,8228121655819296432297),(1302,53331682869270),(1303,1657386792527921249),(1307,21542740048),(1308,123623216985055448723996682),(1312,193528073035868),(1313,190771777732688),(1314,157236001693722),(1315,29058670648),(1316,23689961528),(1318,12765709907790813421594),(1319,24763965520),(1320,508966138500882524),(1323,1925342),(1325,62129655578721),(1335,53331683229710),(1339,16175169744),(1340,19193348113),(1342,2028456387322249135360833805762570),(1344,1558314197728321565),(1346,1914091971287580689),(1350,12282151047),(1351,76171219038350535755956427),(1352,21476286529),(1357,29058670640),(1358,247613398103517356855681761295),(1362,4612194984013112664081),(1363,8781708649256550097035),(1364,1071980970558021767),(1365,8892402627796627103889),(1367,157234122432526),(1369,999917328870596743),(1370,68727262158939),(1371,68727262158940),(1372,508963937866752048),(1376,130857051955366),(1379,436899746758737942),(1380,1999017),(1382,1818670),(1383,7158178974346951868550),(1385,86447051503473951885164656),(1391,12282364079),(1392,8781695138456325701800),(1393,1139544862318362829),(1402,97313289371713),(1405,23623245921),(1406,16980443317),(1409,1657386792259428400),(1410,10552240255272455733265),(1412,100954161428872561898864654),(1413,1974453),(1414,563003284097728541),(1418,8265105177470315274288),(1419,1558304301117038618),(1422,14020966716625669070901),(1423,117269494144196338226946082),(1424,175926222954521),(1425,102816485294234),(1426,819754099772031030),(1430,563008783803703313),(1434,119861130453138),(1435,71939720181062681064751242),(1436,999920078253801619),(1437,8892402596457726746766),(1438,23624130657),(1439,1630361895557619754),(1441,436899747497394250),(1445,8855491099955487432747),(1451,157236269916174),(1452,128657223237738),(1454,1360178899908419598),(1455,157234122579997),(1456,1008921229120831632),(1464,12282355862),(1467,8781668101465398689926),(1473,968374537145409671),(1474,9298240007917839073450),(1478,58829979476015),(1483,1085496717980573866),(1488,62128917135374),(1489,1080966175620202523),(1490,118210050842771),(1491,193522435891229),(1492,119861130215514),(1502,864790096045736000),(1503,824256600088977543),(1505,102816283992218),(1506,1071980970490773638),(1510,71937949244090909535092874),(1511,623994324130717167960246534278),(1518,1504261105521393678),(1520,23623114769),(1521,129208187142310),(1522,8670969634721742692491),(1524,56523849801464234482458638),(1525,16175169712),(1526,1974445),(1529,16376537257),(1530,122609976402086),(1533,13355929156955920621615),(1534,15168037033),(1536,8043744303020015943879),(1542,100617059385486),(1545,436899747497435195),(1548,8634076146574324023435),(1549,1818799),(1550,7121262966551994310710),(1552,19193520150),(1556,8265105230254524530832),(1557,123159665287320),(1558,4612122917624391098390),(1561,702640713217220636),(1562,62128917061679),(1563,8781442908838572515472),(1565,12282405014),(1567,13577312604388730609711),(1571,12282093703),(1572,13356005721448725102634),(1573,2654107219811121707669984299500325437902733454),(1579,127555631227030),(1581,12282380463),(1585,70730536269184798213693594),(1592,118209782366361),(1596,124806650757288),(1603,123615100178949695544115210),(1613,28790628449),(1623,436899197002948622),(1624,1080980472493310064),(1625,118209782268039),(1627,193522435891291),(1628,1004423126850265222),(1632,100617059377302),(1634,450653700241579530728092737590),(1635,132506923172013),(1636,119857236893723),(1641,819735405792378995),(1642,1080983763846643793),(1645,6368958896100904042723409526079528),(1647,8633913996085943459883),(1648,123157517066336),(1649,1008905284121591904),(1650,589330187723269991831885373575),(1652,963872585039691799),(1653,117659959230487),(1655,3357573160184586780686),(1656,10552591572328549670959),(1657,1425423),(1658,508960090381213718),(1659,183623408468015),(1660,175929444278319),(1661,175926222970905),(1666,26391433494550),(1669,9298240005718076661856),(1672,123315045737123898500644930),(1676,53332153073678),(1677,7896048723000072126550),(1681,212947450041573385342862573574),(1684,1139532216458035353),(1686,12282150958),(1687,1999089),(1690,12281298967),(1694,8892402629996791070865),(1717,100065759387672),(1718,128105319366710),(1723,1099001469213524120),(1724,1085498366040023185),(1725,8781492448434943303822),(1727,157236001628185),(1728,8781474434036165386382),(1732,1139533863577780320),(1735,35737282363409),(1737,508966138030858287),(1738,824220858578231310),(1739,13691797657),(1745,1080969470195408960),(1746,53332488175630),(1747,9298140877039728304144),(1749,1080983767806246939),(1751,16174653585),(1756,102266795909178),(1758,15973810371),(1761,76171181910632318706130958)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576232 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fec2fa897d0869 0x9cc4088d2f0fbe 0x1542bf84e70d72 0x1fe419e849314ee) (w 0x27c4258857068e 0x115c2588a42813f 0x210c238828c81f7 0x215c04f83e101f6)) (q (w 0x27e01c883f066a 0x27e04f85530dbd 0x1a42fe8ae306ad 0x11a43dd884281f7) (w 0x27c4278339066e 0xa0429e86b084e7 0xd1c3fc803904e6 0x210a179c62d051b))) (q (q (w 0x1b1c45283df09da 0x146c4258a0b0e0a 0x1fe419e8339066e 0x27e04f884f068e) (w 0x27c42b858b09f5 0x1fe41398281051a 0x27e1798039068e 0x190c09987291819)) (q (w 0x1b1467b87df0dba 0xe441f834b0db2 0xce419b809f1022 0xd2a139c3470ff2) (w 0x1fc1ef86c312a6 0x20fc04f881104e6 0xe619c83370072 0x128a04fc60d1075)))) (q (q (q (w 0x213a139c3a906f6 0x260441d82530b8a 0x33dc047860d0d92 0x209c01c8339066e) (w 0xa361a387f9006e 0x115c427870910ad 0x26044a9824704a6 0x33dc04786c90d86)) (q (w 0xdc4138339066e 0x20fc1a387f91086 0xcdc053428d851a 0x29e14680dd0672) (w 0xdc41382530595 0x2faa146c3470ff2 0x4542bf81af0652 0x24bc380884f12c6))) (q (q (w 0x23c36486c3051a 0x29c425851d19ee 0x29e01c8339066e 0x1fc4278b3b0e95) (w 0x1b241ef88a5010e 0x7144218339066e 0x1f7c2d883470ff2 0x2a441214115814e)) (q (w 0x454356882700fe 0x29c3ef81c50b62 0xa361a387f9006e 0x58c165c0dd16e1) (w 0x1f7c1a387f9051a 0x11a408a8669014e 0x158201cc039013e 0x198c28d809f8c2a))))) (q (q (q (q (w 0x295a053c2390392 0x306c5bb411580fa 0xa3605385ad0a36 0x179c15442f38066) (w 0xae2194c51b0de2 0xca400782ab000a 0x2ddc179828d0992 0x198c0eb851b0b5a)) (q (w 0xe6a053c0a70472 0xa043c281830ae2 0x2e5c5c241838066 0x14b40d284d500ce) (w 0xcc03e8183001e 0x198c0eb851b0b5a 0x295c11c80a7038a 0x16b42bd8384814f))) (q (q (w 0x60e053833f0a36 0x19ea146c44f1801 0xa342f584690c2a 0xd74146c0a70a36) (w 0xaae28d85ad0132 0x16b415583630131 0x1a0c14640998a36 0xa040078204851b)) (q (w 0x8dc2788ae10552 0xd341e5859d03a6 0xd74560838b06e6 0x29c19f851b0b5a) (w 0x26410f8571022a 0x26614686830306 0x29e30780330bb9 0x29e053802d0fed)))) (q (q (q (w 0x456045813102c1 0x60e01c80df190d 0x1fc1ec8b230385 0x8de22985ca843f) (w 0x348a146c55b0f49 0x2dc013838100ae 0x28941d982b7142e 0x9e01c83ef011e)) (q (w 0xa601482210505 0x208202bc03309f5 0x91c2b242ab9112 0x7fc462823d00fe) (w 0x16bc0e2822b0092 0x7ec1ed818c83ff 0x106c1b4423d8406 0x129459c81448573))) (q (q (w 0x8f442f82d8828b 0x57a101cba50406 0x17445d4423d93f6 0x156c2e142f38066) (w 0xcd628d86568653 0x18ac0df82910a95 0x184405c42918ab6 0x2bc148803d066f)) (q (w 0x1ea19cc5130066 0x1ee0d08279066e 0xf4c03d8337015d 0xf44d88007076e) (w 0x36f4148854b070a 0x142c03e81a10b3e 0x141c0e980330c56 0x13a03dc33903b6)))))) (q (q (q (q (q (w 0xc74358803d0c22 0x1434283807b1206 0x6840d1833903a6 0x264019807d05e6) (w 0x72404f404f80ae 0x146c1bc86630472 0x27e0198a5680f7 0x28ba0e9c46f0ef9)) (q (w 0x76e2bf86231392 0xcc1818307012d 0x1054123869c8473 0x184440081c50092) (w 0x8442280190456 0x1e5440c808709f2 0x1d6a13cc4f50ea6 0x1412179cba31432))) (q (q (w 0x141218ec4f502f6 0x2b8c6cb433780da 0xcdc30685fd0c8a 0x8413c831d0956) (w 0x9e613c850109f2 0xfe416a82891329 0x286c5578a4501ba 0xc763a3873d0242)) (q (w 0x2abc06e8b710fe9 0x6404387e50fde 0x1bb43348643063a 0x13e401084f504f2) (w 0x3745b88786866f 0xcdc04387e50fde 0x1bb43348643063a 0x13e4010801904f2)))) (q (q (q (w 0x2abc674427989ea 0x8458280870fca 0x250a18ec27909f2 0xb9c43f4337806e) (w 0x20bc205824704be 0x21c2828845066e 0x34c0a643398042 0x2c84050825704b6)) (q (w 0x1a943308659065a 0x20ba050c0391152 0x206409080a1066e 0xfb41f387c110f2) (w 0x1b8c010833907e2 0x2f843bb40a19152 0xc7445486e30142 0x28627a84f904f2))) (q (q (w 0x2843ca8c330a09 0x13d418e88a90dc6 0x1d24548826e8143 0x1b8c280806d1406) (w 0x28b4454817b0d4a 0x1cf409080e50fc2 0x2843a9873b0e8e 0x13e401084f504f2)) (q (w 0x9f457e84e680db 0x28602a81570aa6 0x27f419682e50269 0x20e2069c32b1642) (w 0x55c5558247065a 0x4d631580a112ae 0x202401b80d30059 0x4d43e688870986))))) (q (q (q (q (w 0xfbc1f0806d09ea 0x2e9c28086a507d2 0x8430888a90dc6 0x2092069c03909f2) (w 0x2e9c06988210142 0xf8403688a90dc6 0x18c01140d387de 0x2b4c031c0211afe)) (q (w 0xf8403684f901a6 0x114401140d387de 0x91c13f82710f16 0x34c3ce80e502ae) (w 0xf8403684f90042 0x1c4c3bd40d387de 0x23a40f587810956 0x8c3b28b0d13ae))) (q (q (w 0x9c413e82770eda 0x55c09ac24704fe 0x1dac3b0877d0242 0x1b41f083ef01a6) (w 0x4d439483d881a7 0x1dac3b08121155e 0x19a43f0413580da 0x36e20a6c5050dda)) (q (w 0x8c2a982710aea 0x8403181290806 0x190c09a806d09f2 0x34c28286ed0cd2) (w 0x2cec0e2847480c7 0x4a40b1802300fe 0x4d4031814d01ca 0x1b427c80210c56)))) (q (q (q (w 0x141437686430cd2 0x22ac024406381a6 0x843c787870252 0x141437686ad09f2) (w 0xdc455802c80db 0x1f8440987f5026b 0x184435684f500da 0x1bb433484f90042)) (q (w 0x4d43b4406d8a0a 0x2b4c308806d0ee2 0x1bb4356866900c6 0x8427a80d30a0a) (w 0x5cc0a7406389f2 0x35ec6c0843280db 0x1fc0478023043e 0xe453e40d38c56))) (q (q (w 0x536315897a826b 0xc2c41a8dab0b29 0x1df43a788090602 0x764011425781ee) (w 0x1d3c019862d0b62 0x11a465b887e83b3 0x226c0ec88a90dc6 0x76643980f704ae)) (q (w 0x2d0a12bc4b11685 0x226c439830b119e 0x76422f840f04ae 0x21cc1cf83790066) (w 0x21fa03dc07b1126 0x1ee03d81d988d2 0xca101c8510405 0x7240db42578c1e))))))) (q (q (q (q (q (q (w 0xcc307880904b7 0x58432f862084df 0x17541b642779136 0x4740b081ab0cc2) (w 0x8a4567427d9136 0x12c413e82f90453 0xbe213ec8511136 0x279213fc3090876)) (q (w 0x47409d8161119e 0x2024101827d04fe 0x95c047887310fe 0xcc27c84f704de) (w 0xef42c3413b8046 0x1f3413b8151163a 0x74433089370cb2 0x13743ce889b0656))) (q (q (w 0xc9c0b088a90d4a 0x5040a186ea82a3 0x9dc10b81508407 0x58445486a509ba) (w 0x24cc0114151864e 0x17d42eb85ee842f 0x12ac44d82cd156e 0xd5c1d48145078a)) (q (w 0x3c00b84f913c2 0x208406680cb018a 0x4e43ce887f0282 0x2194306840c84af) (w 0x7440f3425784ae 0xcac1968b2105e2 0x79e01c86ad0c86 0xf141cc89330461)))) (q (q (q (w 0x79c37685010d36 0x3844048037106a 0x1f34059801701c6 0x32c062811d110e) (w 0x4e40a08821019a 0x12fc54e846083cf 0x1b8c28084ab0d36 0x28b445483e907c6)) (q (w 0x27841b581e702be 0x1f34059889308be 0x334062811d110e 0xe409c879d09f2) (w 0x3360ec84fd04ae 0x20220ecc5951069 0x24e45af41e78c1e 0x10345a582f10d3e))) (q (q (w 0x5043ce8821023a 0x74a09cc0230272 0x1834066c865019a 0x13d40ba41398272) (w 0x202430880cc82eb 0x11bc43240cd806e 0x20240ec877d0c22 0x47406681391266)) (q (w 0x852062c0cb018a 0x2d2c0118c0d012a 0x256007800903c2 0x52404a88d30479) (w 0xa8439386470a36 0x21943068291084e 0xed2065c82109f2 0x27ac25480cd8a36))))) (q (q (q (q (w 0x31400784270e4e 0x108c42f83c68273 0x4e4306823190ca 0x31400788090196) (w 0x18944f580cc8197 0x219421384f904da 0x32c15e86110c1e 0x336a065c0c5001e)) (q (w 0x190c196832b03a2 0x192430f40cd8d5a 0x33438387370ada 0xa440a4820f012a) (w 0x1804449889b0272 0x145c28d85f50bfa 0x111c39388350bde 0x221c15e80370542))) (q (q (w 0x2562138821018a 0x219427c831f0d0d 0x5c04a88090c22 0x18341188808812b) (w 0x2e8c04a81398c1e 0x256062800f0196 0x32e062800f0271 0x104209cc8890e55)) (q (w 0x1844432823189f2 0x15f428d81391012 0x240658605084e 0x254062800f002e) (w 0x3165d18150812b 0x1402065cbdd1125 0x23fc1954139919e 0x11a443242578962)))) (q (q (q (w 0x18b213bc61104df 0xf8406541b18362 0x1b1443981e90132 0x1d6c0438a790cca) (w 0x5c0d888ad0476 0x7a613b8809012a 0x21413ecc5b0045 0x5c441a8095115a)) (q (w 0xa840f4816f0eb6 0x7846c7802284ff 0x9fc09b87831112 0x5bc3ad8171106a) (w 0x22a43f2413783d2 0x20d43be8cfb0d4a 0x173c0b7875b02e2 0x7a40b581371012))) (q (q (w 0x4dc27b828a826f 0x39406d827c82d7 0x264276877d1126 0x2194439882108f6) (w 0x77c43940db89ee 0xa8406d8037012a 0x1f4432889b02d6 0x36e04a813709ee)) (q (w 0x2dc43ad80850045 0x219442f84f7059e 0x36c00780170c1a 0x2544568037106a) (w 0x5ae30680da826f 0x4dc0b58ba510c9 0x9ba06dc0db03ce 0x9dc40441378c1a)))))) (q (q (q (q (q (w 0x162459f416b806e 0x4540c14171873e 0x1c1c33481df82be 0x1abc359818902e2) (w 0xe0a0b8c6cb0d9a 0x106430888090542 0x12dc25c840f02e2 0x2a04508848d1136)) (q (w 0x36ac3ce87cd0166 0x224c1cf80db0efa 0x25443981370132 0x374150821682e3) (w 0x2d5c0af8809011e 0x5c436e866908b2 0x2546d5879d10e6 0x11ec06d877d026e))) (q (q (w 0x1a5c29a86de81b7 0x3cc15082d482e3 0x190c15782ee83cf 0x2ad451186ed085a) (w 0xe0c44d84b1196e 0x21cc05981b11042 0x21fc15082bd012a 0x7a6019842501b6)) (q (w 0xe0c064817105ad 0x22a43718cb71136 0x1df40f4886513da 0x25443982a103ce) (w 0xa2c064c0db10fe 0x226c18a81d883cf 0x22a43ce86e3196e 0x74c071815f13ce)))) (q (q (q (w 0x32440481e703a7 0x36c43f809510e6 0x36e01c898e8193 0x18ea0ecc0390c71) (w 0xe451c41e78072 0x85e01c835483d3 0x18ca137c0390c5d 0xe435b42778072)) (q (w 0x9fe01c8d1084fb 0x92145c0390591 0xe415140258072 0xabe01c85448547) (w 0x2d2143c039050d 0x2b2433640398072 0x8fa05ac89b0bfa 0x47417c81b7043a))) (q (q (w 0x202414f82810e2a 0x12c424088650c22 0x8fe05a8cb70dca 0x18b4140c5310c2d) (w 0x12c4019861f0bea 0x224c2d68aa68593 0x6ca166c399073e 0x2d0c20785eb0bea)) (q (w 0xc3403d86eb059a 0x24dc25884810592 0x8fc05a8cb70dca 0x32417f8daa816b) (w 0x40a064c6eb012a 0xff2007c0c9001e 0x5ac43f40c98406 0x3c0648873016a))))) (q (q (q (q (w 0x226a081c2ed001f 0x11a443f8ba7017e 0x3740af88a90dc6 0x21443ce81470206) (w 0x4740078009000e 0x2409f807a8013 0x1ec0074009801e 0x1ee4f58356801f)) (q (w 0x2144004800f0842 0x214403d40098066 0xb6a007c4210066 0x54a03dc29f01fa) (w 0x4742ca877d01ee 0x20240048835001e 0xcc21089b700f6 0x1e0c1b780fe8013))) (q (q (w 0x32437589eb0dea 0xcc42880090406 0x21ca004c0950842 0x11a443f8009016a) (w 0x3e33786708013 0x82019c0371839 0xdc016407b9a36 0x2d62d582de805b)) (q (w 0x127a064c1a303b9 0x33940c340f78b52 0x51e2d782848207 0x21641c80850ebd) (w 0x2d640c08cc51011 0x54e01e8611125a 0x201c3fb8cc51019 0xfdc400416b9012)))) (q (q (q (w 0x7764038787101a 0x154273860d0925 0xf841f7889b0522 0x18341ce42038042) (w 0x23417282af065a 0x1ab433481630656 0x80c2828a2d0dda 0x223c15e878101ca)) (q (w 0x20e417580210faa 0x70414c4203806e 0x2b7c2ae80f309a2 0x71414889dd16e2) (w 0x155427c862b181a 0x2dc403f87ea8383 0x255a11fc5550382 0x257c4bb854f1606))) (q (q (w 0x8fc65c82470cca 0x220c464847d15be 0x60211fc55509ea 0x2c2c3eb428589f2) (w 0xf8444d829100aa 0x15dc01181290766 0x1e0410180e5104a 0x13e44348285047e)) (q (w 0x128a101c4f51106 0x11bc3c0423f8842 0x122449587ca850b 0x191c0678b34855f) (w 0xb260e2888c819f 0x1f3c2d48d3d00ad 0x50c352832d0ade 0x19340af89151152)))))))) (q (q (q (q (q (q (q (w 0x21435482d501ba 0x89c1108699023a 0xa7c0d38307043a 0x21601180371072) (w 0x18b410180af00ad 0x1f5c15d83030e46 0xa7c01b86b1037e 0x2252042c799010a)) (q (w 0x374478416f82de 0x89e6bf876a843b 0x23c0d489ab11e1 0x142c06e802b02de) (w 0x13dc010860d015e 0x1c5e68023006e 0x1e16c862b188e 0x1c0b7c9610315))) (q (q (w 0x13d4306804f0392 0x5ba003c4f70042 0x5be27b81c90522 0x268c30680991065) (w 0x20d437c86610e02 0x3940b780550092 0x203c416876d0266 0x844ee80071072)) (q (w 0x142c27a807d006e 0x13dc125400789ee 0x1c0e486b10392 0x5be27c8be4800f) (w 0x141400e81310071 0x4340af88e70a02 0x38c328893911f6 0xa1c045826e803b)))) (q (q (q (w 0x4364e188328073 0x632098c51b0de1 0x16b43c242878eae 0x183c3fd852b041a) (w 0x6341a0833f0322 0x8340738204859b 0x64416682870a56 0x8160c68341067e)) (q (w 0x11a41618c350f85 0xdc3d8860d11ee 0x64419f852b0046 0x8360c68205070e) (w 0x15340fa81d709a9 0x75e19f8b771b7a 0x15f2143c3ef08e5 0x183c1a181d70536))) (q (q (w 0x1ea40c8818d040a 0x18542f541d7841a 0x6840e5854919a6 0x75c2d685b10412) (w 0xcfc1a18191041a 0x23e446b418d831a 0xb044d341cb8962 0x136c37f41d789ea)) (q (w 0x5c0c642059246 0x315a0c6c35b1706 0x8262a987a508aa 0x8360e2848b16e1) (w 0x6320a3c147122d 0x7140fa81fd079a 0x8640a3418d842a 0x71428e803716e2))))) (q (q (q (q (w 0x51e27b84f900ae 0x27616c841d0139 0x139a0fec62b1af1 0x15422a81fd18ae) (w 0xe3c08f41fd8aa6 0x47c18b8148823f 0x13e409c889b0632 0x47c18b84e68273)) (q (w 0x7f421b8da70632 0x13e42808cb70272 0x315c1ca84e68273 0x55c2a9805508aa) (w 0x37c01c81d482af 0xe60b0815f011a 0x48c5ab808d03a9 0x3840c186bc8247))) (q (q (w 0x34c09d81631612 0x4cc45682ab0606 0x1f3408a8443023a 0xfa401c41d589f2) (w 0xe40ea8daa8073 0x24240ab87cd0eb6 0x1bb43718669129a 0x15c1f083e90272)) (q (w 0x32a01cc4f709f2 0xaac18180d30276 0x13e408e8133115a 0x57c0478d348197) (w 0x14143768669142e 0x34c0658daa81a7 0x1b8c4a684f90eb6 0x118c22940cb8a0a)))) (q (q (q (w 0xa3209cc157139a 0x7ec07b413b823e 0x139c1e782210612 0x4e43a383030276) (w 0x13e402b811d0266 0xffc27340f789ee 0x8c66085530592 0x57c03f808f01ba)) (q (w 0x1bb433480f7142e 0x36bc20440f78a0a 0x154c22a8c570276 0x13e402b80d3074a) (w 0x2d401141d589ee 0x1d6409d805916c2 0x24c462b837d011e 0x154c22a812316ae))) (q (q (w 0x1cfc21b873d02ae 0x242406580f703aa 0x141437686e30cd2 0x13dc27c80570072) (w 0x16642688aa8073 0x22aa05ac14d0801 0xe6402c80b51026 0x58c5d08bdd01ba)) (q (w 0xfbc27b8037014e 0x19a4371894d0d5a 0x1660998afb0dda 0x98c0a382970419) (w 0x23c01181c50486 0x18ac069805900fe 0x22aa02cc3ef0b66 0xdc05380590e9a)))))) (q (q (q (q (q (w 0x2bec37686ad09ee 0x42405240398072 0x154c4af4059865e 0x94412f80230556) (w 0x17941ee836b00b2 0x1214356864b129a 0x253c09986ed0dc6 0xfc40438a190a0a)) (q (w 0x13dc01b80a70072 0x16606f81d88073 0x15c307803900a5 0x2bea01cc4f709f2) (w 0x88410a40a58dda 0x2d661a802303f2 0x2f204ec1c50139 0x94c54d86c90e32))) (q (q (w 0x147404e8023011e 0xb4420862b016a 0x15c30780390ffe 0x2d61f784f909ee) (w 0x153c5b8845d0045 0x2d40888afd08aa 0x1ffc08f802d07de 0x13dc02b80390c1e)) (q (w 0x2fb408840b589f2 0x21cc22a855318ae 0xe43ff811f016a 0x13e427b80570c1e) (w 0x13dc3d28056816b 0x2d60d384f9016a 0x335405ec2531571 0x2d42a7855310e6)))) (q (q (q (w 0xe43ff802d0046 0x13e427b80570c1e 0x183c3ff8841013a 0xe427c84f700ae) (w 0x2d622a8b70813b 0x315c2a983d510e5 0xb45fa81af08aa 0x2d4011808f09ee)) (q (w 0x4ec08840cb89f2 0xe43ff809d0196 0x13dc27c80570c1e 0x4400586a28073) (w 0x30ea008c13b002a 0x183c01c880308aa 0x5627b84f900ae 0x1e5c0ab83e1195d))) (q (q (w 0x148c52d8319064a 0x64c0ca83510a4a 0x21b41a9834f032e 0x183c40180150022) (w 0x13dc27c80570072 0x200c05a8023011e 0x13e402b80390c1e 0x29040ab401189ee)) (q (w 0x294439a832511f6 0x4444784b10c36 0xd3c1a9880310da 0xd440ca8193032e) (w 0xe429385230a4a 0x13dc27c80570c1e 0x13e410480568023 0x24343be401589ee))))) (q (q (q (q (w 0xb430c84b1002a 0x3e427c877509ee 0x5605a80230022 0x1d8418b83190ec9) (w 0x13e43ba83ef195e 0x1352016c08f0022 0x154c16c8c5717da 0x47c016877d08aa)) (q (w 0x2d401180150f02 0x203a008c01101f2 0x14a00ac82d0266 0x15c008802d8c1e) (w 0x2002008c4f709f2 0x13e402b860f016a 0x2fd201cc01109ee 0x183c4008233035e))) (q (q (w 0x13fc3328689011e 0x15c40c80390046 0x27627b801109f2 0x91c12984eb10fd) (w 0x20bc01c8023013a 0x15c3078801006e 0xe627b84f90022 0x55c66383e10a71)) (q (w 0x338c011825310fe 0x20bc01c813b031a 0x13dc27c8057006e 0x6e443f409d8022) (w 0x2740d184eb031a 0x4401b882f0072 0x4e43a9409d89ee 0x20bc129825110fe)))) (q (q (q (w 0x32e27b8011006e 0x32c0118a2b095d 0x13dc4b388450c56 0xe404e84f90022) (w 0x338c0fa83ce813b 0x1f0c28e8aa88197 0x338c1e7815503f6 0x18ac5f4829d0276)) (q (w 0xc0c01b882f00ae 0x13e400884f712ce 0x32a069c039023a 0xc0c06980231456) (w 0x211427c811d12ce 0x27427b80110072 0x2b7c0d7891e8197 0x5843328689036e))) (q (q (w 0x90401c809d0196 0x13e402b8ce10c56 0x6da04ec01109ee 0x584332868916ba) (w 0x23c307880101a6 0x13e400880570046 0x274123803909ee 0x15c0088ce1016a)) (q (w 0x1dda008c4f709f2 0xeac21e403988d2 0x2762c8863e80af 0x2d6205ac08f0a71) (w 0x11bc5ac40cb806e 0x12d45ac40d3806e 0x3de01b88070c1e 0x3dc07cc3b30045))))))) (q (q (q (q (q (q (w 0x1dec01b880701c6 0x443e7889301a6 0x4427d40cb8196 0x3de008812681a7) (w 0x672084c0371ad5 0x8a45e181410286 0x44208fc25b0223 0x7140fb41118d52)) (q (w 0x22a41d680228247 0x22ac43186a503fe 0x8402a88650e66 0x20ac3c884bb107a) (w 0x47403d8011006e 0x8e4057407b9786 0xf40108037024f 0xa8a09cc4f50022))) (q (q (w 0x1b8c590813b8c7a 0x92412681478d4a 0x35fc47888a9029b 0x10ba0aac0e5011e) (w 0x71420a4157823a 0x2e343398023048e 0x64e00888e2831b 0x6bc01182531a09)) (q (w 0x65643281b718b6 0xf400382290326 0x44010883d00fa 0x147436981948327) (w 0x1f400382290326 0x8401e862b09f6 0x12040c9c011107a 0x182421c41958c1a)))) (q (q (q (w 0xf414880210612 0x55c51641978022 0x65c0abc86507de 0x217401e82910042) (w 0x2a20cbc01109ea 0x65c28e81570022 0x217401e82910042 0x18340ca885b09ea)) (q (w 0xaec3d240a98022 0x21920abc5531a5e 0x6dc0ab81c501f2 0x443068021007a) (w 0x216c27a885d0152 0x2a6008860d032a 0x55e01084010079 0x3740ab83090041))) (q (q (w 0x656008860d0152 0x142c003822900f5 0x20f4010803d09f6 0x47c008885b10d2) (w 0x2a406e8157032a 0x10ac01e8021107a 0x13ea03dc0110c1a 0x2a6008804f0272)) (q (w 0xc243d6810b0201 0x8414f8383084e 0x8a08fc011007a 0x19540f0879911e6) (w 0x6dc16a81af0202 0xf4010829f0216 0x2a408f81110022 0x4401e8021107a))))) (q (q (q (q (w 0x2a406e87ac8153 0x1ec008803d0042 0x44067818a8153 0x111415740cf809e) (w 0x2cc0804111848a 0xc84196829309c2 0x4410588490266 0x1a94330890f1272)) (q (w 0x2ce07281631152 0x2cc42088ab10e5 0x3940b188a90d4a 0x203c4d188348167) (w 0x2cc41688330092 0x58c33087010222 0x26406781a909da 0x1ec069807d000e))) (q (q (w 0x34a059c0a901ca 0x1ec02780b3024e 0x30ac1c981ac8167 0x13d400884df15fa) (w 0x4460088290819f 0x33c08fcd770249 0x13d400885fd0222 0x1c3414c80c0819f)) (q (w 0x1132060c1190c02 0x39e07381198752 0x49e008822105cd 0xecc3e6888702a9) (w 0x86c018413981ca 0x2b7c62d80c70202 0xc6008862b16e2 0x49c01881390045)))) (q (q (q (w 0x31e52485048063 0x8a018c0310151 0x16940d281578a3e 0x4c00b8341139a) (w 0x18ac0188345001a 0xc60d382030022 0x35fc03f81230045 0x22ac35288a902c6)) (q (w 0x2114073812710fe 0x2a4072807b0062 0x29c08880c109ea 0x2cc03d80cf09ea) (w 0x4414880c08063 0x15f43548190814f 0x2f0c0a084990286 0x2cc018829f014e))) (q (q (w 0x114105403180f6 0xc5c08f8096814f 0x1e1c05381810bfa 0x1ffc008880113ce) (w 0x2ba027c04f0c22 0x2fcc59240978172 0x18c26d83170f6a 0x2c92053c2bf0bfa)) (q (w 0x200405383050f72 0x44072804f1856 0x2a43088031012e 0x442fe811f00f6) (w 0x2a43088031012e 0x19457d40a780f6 0x20046978809015f 0x25c02780a70406)))))) (q (q (q (q (q (w 0x180405480e50c22 0x4403d800516b2 0x6ec07c40b38062 0x113448381e31012) (w 0x185c2ff8c2b08fe 0x20043fd80110c56 0x184407280cf8ab6 0xb9417181f281cf)) (q (w 0x28b406380cd025e 0x2bec1f786ed00ca 0x1fd409381551012 0x20043fd88030f4e) (w 0x80c0738b25041e 0x25c072804f014e 0x2cc03d8011125a 0x13e01880a90c22))) (q (q (w 0x15413d838d1851 0x8841ec40558022 0x8c33481f502c6 0x202457d83b30dda) (w 0x39c592804f00aa 0x25c40080a70166 0x39403d86110062 0x156c19a40318152)) (q (w 0x462027c0110c56 0x13c28d81a50682 0x44236404f8c56 0x41a032c031006e) (w 0xc450185fd061e 0x1604396407b8022 0x142a78d6d0196 0x18a04bc0370f36)))) (q (q (q (w 0x1f92031c03105fa 0x33a053c3f1142a 0xc4403140a9806e 0x184404b80a9164a) (w 0xdc0088ceb007a 0x19403d82030062 0x4401e894301a6 0x2a02031c031006e)) (q (w 0x2d6405c87870626 0xf45d486110302 0xdc008807d0132 0x18c27a80650062) (w 0x18e065887c8063 0x302032c03101ed 0x194008829100aa 0x1df42148afa80ab))) (q (q (w 0x1db43bb877100aa 0x443b98d6b0062 0xc43b981090062 0x6343b440558022) (w 0x1dcc3b886110416 0x1f43c087750022 0x15427a80990ef6 0x424018876d00ca)) (q (w 0xc600880310ee6 0x6400881c50495 0x156008846d0062 0x1baa032c8b310d5) (w 0x8a416a407b812a 0x64c010883d01ba 0x13d4008860d0856 0x11b402a800700fa))))) (q (q (q (q (w 0x13545e240078022 0x2e008862b0016 0x1e008856b000d 0x1c0e2829905a5) (w 0x1fd406c878680ab 0x843088ba91002 0x25e003849280fb 0x4413580c90069)) (q (w 0x2a60bd8152806b 0x2ce3158271046d 0x3062a786110e59 0x2022063cb0d08e9) (w 0xf4c1f0861103ba 0x125c213818f00de 0x14d42f585ed091e 0x31c12381870206))) (q (q (w 0x3042bf83fb0406 0x25c23e8d970c2e 0x1543ab80050c02 0x8400c862b034e) (w 0x176401882790022 0x2ca060c0d3000e 0x6400385990c06 0x2a059c0d30062)) (q (w 0x2cc36d400b98f2 0xc400c8263000e 0xc469481248167 0x6f440440c7800e) (w 0x80c3088787100e 0x2b7c3ab80b3018e 0x3040058263009e 0x9e400880210032)))) (q (q (q (w 0x2ce06980070062 0x9a403c80ed030d 0x4431581a10376 0x1e60188019000e) (w 0x8400c80551285 0x9e403c80b30022 0x250a060c0d30062 0x304671826315be)) (q (w 0x6413c80790166 0x4401080d30062 0xad424c87a08167 0x365c18b80a900ea) (w 0x34c0088005012e 0x1543ab80b301ae 0x1600380310032 0x17a40cf8061094d))) (q (q (w 0x25941e082a1031e 0x11f42d281c10aba 0x4431589dd038a 0x34c0188019000e) (w 0x64132820080ab 0x13c00880a90062 0x2cc00380550632 0x13e06980050016)) (q (w 0x18601884d91b2d 0x56c4cf80d50a1d 0x18ac308810500c2 0x1cc01881670032) (w 0x13c13185db01a6 0xc400c80110042 0x2cc00380550eae 0x5aa002c0050016))))))))) (q (q (q (q (q (q (q (q (w 0xd436f817b0c22 0x1e419482910ab6 0x6400380050376 0x1600880210062) (w 0x1e0a005c0ef003d 0x6441c386270932 0x3cc3d6401f800e 0xa7c38d8bbf003e)) (q (w 0x34c0188019000e 0x120c11181ce803f 0xc400c80070022 0x1d1201ac01f01a6) (w 0xf4027c611014e 0x1560028011003e 0x24c2df86051785 0x7d424a8d7b04c6))) (q (q (w 0xc400c80070c56 0x3124101406181a6 0x1c3c983050a2e 0x2c940e1804680e7) (w 0x87c0f08073008f 0x19a44be816300fe 0x28b437686e3023a 0x22440483ef15f6)) (q (w 0x2d643fd80611b2e 0xc400c862b0c22 0x4400f803d01a6 0x1560028055006a) (w 0xfc4039c44914dd 0x1e6077874507f2 0x153c39284130405 0x1c3c986010c2e)))) (q (q (q (w 0x1b9c03f8977008e 0x20241f78afb00e6 0x1e40308d970112 0x15407787fb100e) (w 0x34c01880190c56 0xd4008801f007a 0x7c01e8943000a 0x13a002c011000a)) (q (w 0x1e30883f900e6 0x1b401f817b09de 0xdc01e80310032 0xc2002c011000a) (w 0x1f3c002c00508f6 0x6604f80208023 0x7e40c8a4d103d 0x198448781cd0641))) (q (q (w 0x62018c2cb115e 0xd94606401981de 0x1460d403596e2 0x28b2023c023007f) (w 0x1861f780558266 0x295a03ccb8d1a59 0x15fc2f94089800a 0x22a435288aa8127)) (q (w 0x29e171813a812f 0xb8c0da81991239 0x23ec15140a985ca 0x19e4054832b0d56) (w 0x3840c1827703b2 0x2f94139843c8153 0x1431640b3800a 0x107c20681308183))))) (q (q (q (q (w 0x31e002851b0c62 0xae2064c52b0045 0x1409e84a300ae 0x33e22d82d88197) (w 0x19e6068067166d 0x34e2918525145d 0x2dc44f280dd1435 0x45c0af40d5898a)) (q (w 0x3661b3802281af 0x199c55784ab13c9 0x11cc1f780950f3a 0x58a073c005011e) (w 0x21b431b40eb81d6 0x52076c1330516 0x3de002811d094a 0xa1a02cc0e100b1))) (q (q (w 0x11e438b40f9800a 0x16b40e28b71186e 0x40c28e86348207 0xc9425681aa8207) (w 0xcb417781d10bc2 0x243c3528b210656 0x124410786611152 0x1df404783e307d2)) (q (w 0x335445688210292 0x243c2f086ee820b 0x12441cf866113aa 0x41e4108893011e) (w 0x16443718b3d0c51 0x32c40b081071152 0x33541f7808f115a 0x8c23186150ab2)))) (q (q (q (w 0xc8c46b4109807e 0x23c40c886b10fe 0xfc01181090223 0xbba084c3d10022) (w 0x243c2e9811f85a2 0x124446c866117c6 0x22b44108105020e 0xfbc66a8afd057a)) (q (w 0x4401f80230222 0xf44016846f0212 0x22b40478a16820b 0x41e28286ed06ce) (w 0x94c67785910459 0x23c1ab80b501a2 0x2114435806510fe 0xfc01181071032))) (q (q (w 0x2d6008810507a2 0x20840188cf30b4d 0x34666a83ef1136 0x21fc01883a11155) (w 0x41640c884510d6 0x4262a7881d0b79 0xdac01a807f056d 0x42431a895f0a3a)) (q (w 0x1bb4373897701b2 0x209441084b10a06 0xc467940d9902e 0x21cc44d81098396) (w 0x48e1658a2c8223 0x66c24841278266 0x22aa093c1270046 0x49c420812f946e)))))) (q (q (q (q (q (w 0x3441e880d90222 0xb7407640d1820a 0x2d4068802c81b3 0x27444940b58022) (w 0x306c0118357171a 0x142fe864500d2 0xc5c3dc84de80d3 0x304c25588cf024a)) (q (w 0x99c1f780690042 0x25c248406999aa 0x27640c886b10fe 0x8c04e8069020d) (w 0x1a62fe8645007e 0x8204ec1d3045d 0xfbc04e40d18c22 0x1bdc66a82670266))) (q (q (w 0x1ddc23780d0813b 0x19603288010b2a 0x159c170801d0e09 0x14642bf876b0a2e) (w 0x1eac40d85c908de 0x34440b839f0fea 0x3a00ec7f5103e 0x61410882ad1006)) (q (w 0xbc417781d1058a 0x1ab4321832d0656 0x110c2828a2d0dda 0x11244a687c4801f) (w 0x141451686110dc6 0x74099800f0042 0x11bc3748774801f 0x27400787ff1752)))) (q (q (q (w 0x3e03482bf00ca 0xc4011808f03e1 0x99c1f7801d9136 0x10a4281403199aa) (w 0x204c41288210962 0x4cc06e8a2c80d3 0x1e40848896813b 0x33ca03cc09d013e)) (q (w 0x18401080730246 0x1a400e813300f2 0x21040978872803b 0x3c0828031003a) (w 0x287a00ec011016a 0x22bc1eb82c50daa 0xfbc44d811711ae 0x1bdc66a82670266))) (q (q (w 0x4b413782a48063 0x1a604680ea80c3 0x18400f8019158d 0x242449b811500d2) (w 0x1b8c37286ad0cd2 0x1fd425885030dda 0x7e40d87ab104a 0x1ccc010809f100d)) (q (w 0x203440480450962 0xb1461640618266 0x38c142407984ae 0x1e40c0807900aa) (w 0x3c018801f00c2 0xcac03480d8803f 0x141437686ad0cd2 0x1d0412e825901ae))))) (q (q (q (q (w 0x1ef404f88710b02 0x84a02ac81710e6 0x2ea43ff805508de 0x3c018801f10ee) (w 0x19400e8011016a 0x724061400f803a 0x7e2188022803b 0x99c41080051836)) (q (w 0x5fc1cb40318022 0x196c065806f048e 0x14dc16c80dd10be 0x5ec1f78b4b0182) (w 0x8c047846f07c2 0x15641ba83a71836 0x12a02ac005040a 0x2e8c0bf805d00b6))) (q (q (w 0x1bac1d580cb094a 0x302025c0051696 0x23c02a847312e6 0x2240078c1b0046) (w 0x369202ac0050022 0x5fc014405b9746 0x5241d380770632 0xa61f0817b07de)) (q (w 0x2e8c02580fd0a85 0x2d2c0a48319137e 0xe9c57e86950046 0x81460d846b06ea) (w 0x1504067404b800a 0x15240d7891c80c3 0x12c12980c100c2 0xdd401484730846)))) (q (q (q (w 0x1a5402a8afd08d6 0x11bc04780890a3a 0x3c1028c1b0046 0xa600280110062) (w 0x12e25583c10189 0x1565d1869b02a1 0x584330890f023d 0x32c059885f023a)) (q (w 0x15642b1804b00aa 0x23c01a80228097 0x12e29a804b00fe 0xebc4cb84cd0949) (w 0x2540258aa9179e 0x289a025c0050b5a 0x11a030c4ab0852 0x153c02583ef017a))) (q (q (w 0x1bac04880348097 0x5ba032c2970c6a 0x8c0478055063e 0x254375806500ab) (w 0x742b1817b07de 0x154032810280d3 0x742b180950dd6 0x33c03f8472803b)) (q (w 0x71431a895f006a 0x1a400e801f000a 0xa400880310096 0x1334491401d801e) (w 0x16b400e83450682 0x140148011001e 0x128403f8066803b 0x91c09e83c111e2))))))) (q (q (q (q (q (q (w 0x35402f80dd0f3a 0x2544ab86eb05b2 0x140e285b10ab2 0x30340338c4a803f) (w 0x7c03082b700fe 0xa5c295836b019e 0x1428e85b1038a 0x12ac1e0805a803f)) (q (w 0x1ec42f8a8c806b 0x15606f80a88097 0xd46e180cb0095 0x7c011808f0ab2) (w 0xc40088029003a 0xfbc05e405b801e 0x153c00f802300b6 0xa40088031001e))) (q (q (w 0x22a40a3401f803a 0x15412682491842 0x12c3be804d0d0a 0x1f344438b4b1136) (w 0x11bc61a808f057a 0x12e28e86350046 0x5c02ac52b02ad 0x7c006833f0026)) (q (w 0xa400e851d0096 0x761e88011001e 0x7e0028205017d 0x39c44d80d50045) (w 0x108418f80610f3a 0x7140334029803e 0x1fc04780230b62 0x16d460c807b01f2)))) (q (q (q (w 0x108455980110052 0x152014c005013e 0xcfc0098017139a 0x27c00f8029068a) (w 0xa600284211566 0x1a5438681190349 0x44a025c5ad0a36 0x51417982d700ba)) (q (w 0xf0c18b8171094a 0x11fc26f828302fa 0x1d5409283a7186a 0x2b2402583fb06ea) (w 0x1401f80230bfa 0x1542ac86de80ab 0xd6030803480ab 0x26c002813d00ad))) (q (q (w 0x59c05880ad0082 0x14141f081390efa 0x92403a80cd0dda 0x363c342875b048e) (w 0x221c44d8b4b1b86 0xda461a8023011e 0x8c04780350eaa 0x12c01082bd007e)) (q (w 0x74014801100aa 0xd6002800f0062 0xfe03d8af500bd 0xfc1f78951144d) (w 0x4f46318c5a807f 0xfc03f8067166e 0x7142d884ab09e6 0x17a462d403f800a))))) (q (q (q (q (w 0xdac1bb803f1402 0xd7c1ae863512be 0x27d201fc0050ab2 0x2d2c3428249019a) (w 0x33d2020c08f110e 0x23c02083ef00e6 0x7a44888cda8083 0x1c1c35281ef0656)) (q (w 0x9240c480cd13a6 0x9f434286f3049a 0x224c44d8b4b04fe 0x12ac04787cd110e) (w 0x8c61a80050082 0x15401a837d007e 0x8415e804b0022 0x3c018801d0052))) (q (q (w 0x14ac1a681568053 0xd041ac89cd040a 0x3419f8013002e 0x740148005068a) (w 0x474390401d801e 0x17ac25182890bea 0xc6a014c0050afa 0x22c095815d026a)) (q (w 0x21f40f586848063 0x8c04782530112 0x2064002887f1836 0x3fa00ec01d0022) (w 0x3400b893d08de 0x740164035800a 0x27ac0718992807f 0x99c23783570ed6)))) (q (q (q (w 0x1401784210eae 0x27ac08e85948083 0x108423783570efa 0xa9c5164055800a) (w 0x27ac376811d0d5a 0x1541f7835715f6 0xbc00880050842 0xfc00e800f0eae)) (q (w 0x15e26b844080ab 0x25dc02b81db0c7d 0x1b9202bcafb0dce 0x98451385f506da) (w 0x1034251405b8956 0x9d202fc0050de2 0x2f3c0e383690752 0x31c02d805f084e))) (q (q (w 0x203440487570abe 0x283202dcbfd0b62 0x296c13f854f06fa 0xc451680e903ce) (w 0x12f42608029081e 0x2d642c084170956 0x20343d3880300b6 0x1fd43ab880900ae)) (q (w 0x8c2d8808b011a 0x1bdc0108d19011e 0x146c0578b588053 0x202402b880d0052) (w 0x8400886110eae 0xfc00e800f00aa 0x201c5c68acc8053 0x3c2018c7ff0fea)))))) (q (q (q (q (q (w 0x11a40104055806e 0x264018861100af 0xc6002803700aa 0x17d40f080930c39) (w 0x146c0058561047a 0x24dc48781210c9e 0x1e1c0478aaf0cc2 0x33ac2e0400b8fea)) (q (w 0x11ec3a2880919be 0x20340bc8a03057e 0x8430881650016 0x1c2c0eb802308d2) (w 0xdc0788031006e 0x243c16388f48017 0x23c0f586610ca6 0x32dc66a40319842))) (q (q (w 0x1b8c24d80558a0a 0x58c33288a90d8a 0x1d443df85a080b7 0x5da02fc8af0562) (w 0x1b8c2828afb00aa 0x16c043805f1152 0xc401185b109de 0x27c202800b00c6)) (q (w 0x17f424e85188063 0x12c44854055806e 0x1ddc3c0877d0266 0x18c01b846f0426) (w 0x1014018801901c6 0x8a018c0550016 0x5b43348c21029e 0x279c65b87890dda)))) (q (q (q (w 0x205c25885e50e8e 0x2c40c8055104a 0x38c237876a80b7 0xc6068803100b6) (w 0x77c3a2806d0ed1 0x2e344f18b2d0046 0x184c02a8807101a 0x52c3ff8443013e)) (q (w 0x15601b87a70fea 0x1f402283151019 0x1ffc40080550042 0x2c01880370fea) (w 0x1d12022c60f0063 0xfc42d485531556 0x15601b83e10dee 0xdc018804500a5))) (q (q (w 0x1ddc15b877c8063 0x1d0c237836b051e 0x108400f835708be 0x6407780e30042) (w 0xdc3ab800b01ba 0xc460d8023011e 0x2fea00cc0050c1e 0x11640c88830da2)) (q (w 0x1045a584e31321 0x474147804501f2 0x146c4f5874300c6 0x9b400f83570a2e) (w 0x243c38086890842 0x184433086650042 0x2c047801902c6 0x306c01180370eae))))) (q (q (q (q (w 0x66002860f0062 0x7e00c803700a5 0x306c011808f1a31 0x7c017802100aa) (w 0x2c01880191002 0x112a005c005006e 0x6600284e908ee 0x2ea00fc5fd0501)) (q (w 0x1292011c6970106 0x144f54031800a 0x11600287548083 0x1cc2029c0050be1) (w 0x1411d4055800a 0x17e00281b080b7 0x1caa002c005047d 0x8ac2fd40618456))) (q (q (w 0x156115805480cb 0x20f2033ca43162d 0x1c443f40698c22 0x1be1af834880db) (w 0xaf434b82b30045 0x11a41d140238c1e 0x18fa03ac2bd00e7 0x1aac2bf88fb0086)) (q (w 0xa2021ccf91b26 0x7c06040778016 0x1db200fc0230c1e 0x14237811d0a2a) (w 0x160058829063e 0x20b400a84b100cd 0x24b46d182f7000a 0x224419860f057a)))) (q (q (q (w 0x2c417801f1072 0x5a200fc077000b 0xd5c3bb8041023a 0xf4007842108de) (w 0x2c00f88451286 0x1d4002860f057a 0x3e05f80fa800b 0x1ba002c4050009)) (q (w 0x2c086401f86c6 0x2c01f87f68047 0xa4400403f800a 0xa6002800b0fee) (w 0x119a020c42101f1 0xc410382f500ba 0x32c1d5817f01ee 0x3e421180230f62))) (q (q (w 0xdd4417808f106a 0x20a4044801f06d2 0x724659401f8016 0x11bc34a801f00bb) (w 0xfc024842b08d6 0x7e044851d0016 0x2c00a86e11059 0x9e0138a5a802b)) (q (w 0x7c41c80678b02 0x1240478d19002a 0x20d441788331b46 0x22401f800b0f5e) (w 0x7e005803f003a 0x346400a80410041 0x20bc4198da3011e 0x224005801d106a)))))))) (q (q (q (q (q (w 0x56023801f0052 0x23c3c38323155d 0x2c3fb87f50172 0x22a4678401d800a) (w 0x33e447486a503d6 0x183402b401f84a6 0x11a400a4029802a 0x1060258098807f)) (q (w 0x1db401189fd0f15 0x1d9a024c00b101e 0x12467c86a51152 0xfc010805b02ea) (w 0x54023801d0082 0xe6401840498052 0x2a94482811d11d6 0x8c41983f305ea))) (q (q (w 0x5427e880f0e92 0x23c00583910902 0x2a6c36482948047 0x25c3bc8d7f0e76) (w 0x8c018c47b011e 0x8400580490722 0x740148041007e 0x20ca011c015008e)) (q (w 0x2c407882d171a 0x89c664801e8093 0x11ec67c86a51152 0x12401f802100b6) (w 0x5400e80410046 0x94c01880470052 0x8402080230092 0x11c00e8029007e)))) (q (q (q (w 0x447a401d802a 0x194c5908249049a 0x224c48786a50cb6 0x10433088a91696) (w 0x1df430680e51afe 0x54234847b0042 0x20d444380051012 0x11c04788210016)) (q (w 0x1444264001803a 0x204c42880c90112 0xd1419f87fb1052 0x44002800b0002) (w 0x2002c2eb0003 0xc0c000400b860a 0x760a18000802b 0x200fc13f0001))) (q (q (w 0xa7c000402185fe 0xa618080008047 0x2018c3090001 0x189c000403f860e) (w 0x12632080008083 0x2025c3cd0001 0x362400040518d62 0x16e21f800080af)) (q (w 0x2037cba50001 0x1e0c000406180c2 0x14e029800080ef 0x203cc4650001) (w 0x154000406580ca 0x16002820a80ab 0x203ec1b70001 0xec000407f8f5a))))) (q (q (q (q (w 0x20e38880008077 0x2043c2fb0001 0x42c000408b8d52 0x2463368000811b) (w 0x202fc05f0001 0x240004085810a 0x5401f84328003 0xcb43fb400980f2)) (q (w 0xfe2348cea802b 0x1e60c080051751 0xf430880071001 0x1e401e400782f6) (w 0x24e06d823480f3 0x1ec204ac1bf00f9 0x474032805b00ba 0xdc052866902c2))) (q (q (w 0x23c417842b012a 0x2bec02b405b806e 0xba428e86950dda 0x16c0238253011e) (w 0x15e0448047005a 0x16e129860d1629 0xb428e86950121 0x20ba02bc0570112)) (q (w 0x20e43d7883300ce 0x1a2a02ec443006e 0x1f40d782331936 0x172032c253011e) (w 0x10aa02ec08f1b2a 0xb401b805d00b6 0x16e02b8089008e 0x17643f88870545)))) (q (q (q (w 0x17e430f80090d35 0x1f34443805d0c7a 0x20d41268249012a 0x1bb439b8047006e) (w 0x21ca004c89b10fe 0x18f400485f90366 0x221c376873700ba 0x92443f889b0f9a)) (q (w 0x11c01b8835049a 0x2601b8835148e 0x1bb4334805902c5 0x1df417180a70332) (w 0x724375804d08de 0x934004807d00de 0x1f3444380470492 0x21fc01b88351136))) (w 0x13 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,131955824672880),(1,3874194599633979097127),(2,105561505620055),(3,1080987070234017936),(4,5111761499046856751959549038436366),(5,2072757),(7,1139543211305877618),(8,241),(10,1441257446089080880),(12,1013430325702303889),(14,14698111115),(15,14698127515),(16,1581213),(17,12282388594),(18,1860211499453505570),(19,4169450602750200373282),(20,2072769),(22,1491059),(23,986406528108871734),(24,2072749),(25,869293696008462390),(26,14430003382),(27,1581239),(28,118207701319704),(29,100614911615090),(30,14362787926),(31,123707273183255),(32,124258908299378),(33,9334565973783470415919),(34,1053963273782337650),(35,46),(36,100616455241842),(37,100617327837352),(39,819734303528902678),(40,12282282098),(41,128657558528147),(42,128657558495279),(43,139104328876147),(45,131956428660849),(46,15054128563172257276016),(47,12282126450),(48,1053940179675463727),(49,128657894416490),(50,824220860725862447),(52,14362894391),(53,819738705199775883),(54,8855446014478036426799),(56,62126769496111),(57,15100985399),(58,1843255),(59,100616723710066),(60,1135026967227662518),(61,1080984316354281584),(62,1499302),(63,12282151026),(64,67706561197861988341252110),(65,16980402344),(66,138550747037810),(67,1581237),(68,235),(69,12282028146),(70,12282331271),(72,139104328417392),(73,50180527306311890557759231846288310278),(74,1499305),(80,139104395853969),(81,35737819283503),(83,58488567363354081573105672748999655449),(92,123707273224246),(96,238),(100,124258102992942),(105,202317723639905),(124,986403774699151374),(135,166029410197518),(141,873798942822842502),(148,436896997979840537),(155,131956495769712),(166,8356662271941034011211938299920409),(172,157233854144537),(192,138552827887740),(193,1841990940970115082),(218,1324087979945549830),(267,1769969634775760968),(270,83017490366478),(280,8634062633022300176498),(318,14942425704640249831496),(337,1837662170403078241),(340,8338910223695174844530),(372,1950159247186976782),(408,111225787599529898595065903),(427,14430077122),(440,1468220762355195910),(447,1657386792527667271),(452,1135039612953796816),(465,14362787895),(472,911196411547415071453704880175),(484,1013426478418247825),(490,508942495175196686),(506,193521630584905),(510,986406526230118514),(515,64684689505835159558946870),(521,13577366650333239771233),(528,120410953375858),(533,117660630016064),(589,827020117424760866123944001550),(618,98967590600871),(623,1139509673315336306),(626,9335070435771178877042),(629,16174997680),(680,197919140020264),(706,139104261390450),(730,990912328974811250),(766,16980549746),(809,211692274780913678),(813,216198623455789070),(827,3186983),(830,3350823),(836,3481903),(841,563008783400542222),(854,3547457),(864,37783101309053013345042446),(866,3481935),(885,1080944184179867760),(891,1080963972637270070),(993,1008886590141939808),(997,40686628061198),(1072,131955757572208),(1105,27649384496),(1108,3383583),(1112,292764765326065678),(1115,3383599),(1128,117657945956491),(1161,4169401060403439853593),(1174,117660630564928),(1179,3416445),(1211,3481969),(1239,1711436585461702748),(1319,24763965520),(1346,1914091971287580689),(1351,76171219038350535755956427),(1357,29058670640),(1380,1999017),(1423,117269494144196338226946082),(1424,175926222954521),(1452,128657223237738),(1502,864790096045736000),(1552,19193520150),(1567,13577312604388730609711),(1592,118209782366361),(1627,193522435891291),(1653,117659959230487),(1660,175929444278319),(1669,9298240005718076661856),(1676,53332153073678),(1739,13691797657),(1745,1080969470195408960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576232 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x1bb402e80251145 0x1f3402380091536 0x218401b88351136 0xb402b805b011e) (w 0x87416d4009808e 0x2ef426a8253011e 0xdc018804b0016 0xdc234842a804b)) (q (w 0x1872025c02d0012 0xfac1f280030bee 0x160419883d5187e 0x1cdc234886310d2) (w 0x94c30682e90e32 0x9415e808f0096 0xb40448009012a 0x440048137008e))) (q (q (w 0x6d40f682348007 0x26070867d0306 0x2c7c33b81b50125 0x1bb43568b21049a) (w 0x38412680090546 0x22a40b08c21016e 0x53445b808f029a 0x308406e807e8013)) (q (w 0x4a2016c003008e 0x12e417876d1b46 0xc0078da30a09 0x1fdc0ac88a90dc6) (w 0x12a026c0470eda 0x20bc026803d0022 0x16d4416404b808e 0x154c1c48a8f196e)))) (q (q (q (w 0x14141f08da30b52 0xc0258839125a 0x22a43718089105e 0x11c3b687f702b2) (w 0x94c02180808097 0x23c001800f0002 0x20c272400f808e 0xf8405086f68087)) (q (w 0x23c400804f1a32 0x3c01e8ceb0c22 0x1ffa007c04b008e 0x200401786f70d82) (w 0x94c0388807101a 0x11c04780030002 0x1ffc3768cb6809b 0x2034400802f1536))) (q (q (w 0xc27582470146 0x1aa017c04d008e 0x1361fe823100a6 0x3c0258089005d) (w 0xb940f280a6805f 0x22a4458865b0dc6 0x1da440081630012 0x18443d38803011e)) (q (w 0xf4675818116b2 0x11c044800f005e 0x101a004c4690096 0x1a9400a8cf9048e) (w 0x184404781631152 0x2401e8ceb125a 0x446d14009808e 0xb445486e30a0a))))) (q (q (q (q (w 0x142007c009105e 0x11c1298233035e 0x161406040158006 0xbe00180090046) (w 0x221c0a6821d00fd 0xbc042877d10fe 0x22a40078015021e 0x23c01686650d12)) (q (w 0x4402380090006 0x52017c469001f 0xb404786650d12 0x40403f4015808e) (w 0x12ac02283c88097 0xc11086210156 0x23402482250056 0xec4025803b0392))) (q (q (w 0x1449b8977105a 0x20ac01686610cca 0x2142c0805f005e 0x11c0078095004a) (w 0x20cc41a80030012 0x182007c0110112 0x8c023807f11a2 0x22c03d40258006)) (q (w 0x2140028873003a 0xc43280950122 0xbc01280150022 0x16004800f0112) (w 0x3e2004ca4f0661 0xa4002400f811e 0x16d425589ae802b 0x23c00187cb0732)))) (q (q (q (w 0x131c4d74025808e 0xdfc1b886bb042e 0x220c685801b004a 0x1e543e183b910f2) (w 0x7c00e835701f2 0x13402a8421023a 0x25dc3308937006e 0x110c0318c210cca)) (q (w 0x23c06085a90002 0x1400a8089008e 0x93c2a8401b8006 0xfd413e85bb0df6) (w 0x244c06983ef0826 0x22a4371866512ee 0x7e2c080e31842 0x21ac34980210f29))) (q (q (w 0x400d849b003e 0xc06085a9002a 0x308433286c5011e 0x22403180e3008e) (w 0x1401b83a3000a 0x6e002803700e6 0x11c3b18443004d 0x7e00280370746)) (q (w 0x160400f80390745 0x6c3c0877b0efa 0x16a40448015006e 0x9a00dc0050182) (w 0x1e9c02383ef0252 0x199412a8a84803f 0xfc00c8c210e8a 0x2e43c386930ffe)))))) (q (q (q (q (w 0x20242c0801f1002 0x23c3b4880d100e 0x5401b85a90036 0x1406080470112) (w 0x2b2426b8042800b 0xc00585fd1b2e 0x11bc0024015800a 0x11a00dc92d0033)) (q (w 0xc2108001001e 0x44023806d0746 0x1bdc00440018036 0x201c4048015101a) (w 0x20043fb8011008e 0x137a000c0890002 0x2c2fe8ac90062 0x6403c40098006))) (q (q (w 0x1da000c0090002 0x194c08d81e1003a 0x1f406e80f5035e 0x23c011800505aa) (w 0x11c02a8003008e 0xaa429e80c08013 0xb5403e8c7101e6 0xc0048023000a)) (q (w 0x12000c0890002 0xca000c00108f6 0x5cc04383330c22 0x6401e80050002) (w 0x1a001c001006e 0xc00c8001006e 0x6002847b0022 0x340004003868a)))) (q (q (w 0x1e1a18000800b 0x2004c33f0001 0x5c000400b8026 0x40648034801b) (w 0x1fec03480090006 0xd441e400f8192 0x4e00082bd0c22 0x1fec01b80651051)) (q (w 0x437588450026 0x16002800b001a 0x183400084691079 0x1403a87fb0082) (w 0x3c00380030002 0x4400180090002 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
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
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h15 h16 h39 h59 h79 h92 h94 h95 h108 h115 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u44 := (R u108 Z2223 108)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576232 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4041,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1065,Z2055,(R u124 Z2995 124)⟩,⟨⟨(R u15 Z302 15),Z4138,(R u15 Z302 15),(R u15 Z302 15)⟩,Z1229,Z2276,Z3521⟩,⟨(R Z560 u79 79),(R u94 Z1530 94),(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3803⟩,⟨(R Z827 u79 79),(R u34 Z1802 34),Z2755,Z3939⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4061,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u94 (R u82 Z1113 82) 94),Z2102,(R (R (R Z3201 u30 30) u61 61) u64 64)⟩,⟨Z369,Z1277,Z2324,Z3596⟩,⟨(R u15 Z621 15),(R u94 Z1550 94),(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨(R u82 Z906 82),(R u39 Z1867 39),Z2802,Z3960⟩⟩,⟨⟨⟨Z172,Z4084,Z172,Z172⟩,(R Z1179 u95 95),(R u98 Z2160 98),Z3337⟩,⟨(R u1 Z426 1),Z1349,Z2343,Z3680⟩,⟨Z663,(R u98 (R u65 Z1692 65) 98),(R u115 Z2639 115),Z3899⟩,⟨(R u115 Z953 115),(R u98 Z1936 98),Z2897,Z3999⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4117,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1210,(R u108 Z2250 108),Z3462⟩,⟨(R u15 Z517 15),Z1400,Z2369,Z3756⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R u98 Z1737 98),(R u124 Z2693 124),Z3918⟩,⟨Z1023,Z2011,(R u59 Z2928 59),Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4046,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1072,(R Z2059 u103 103),(R u124 Z3004 124)⟩,⟨⟨(R u39 Z310 39),Z4146,(R u39 Z310 39),(R u39 Z310 39)⟩,Z1235,(R (R Z2299 u47 47) u61 61),Z3540⟩,⟨Z573,(R u94 Z1535 94),Z2465,Z3813⟩,⟨(R u18 (R u1 Z840 1) 18),(R u108 (R u98 Z1827 98) 108),Z2779,Z3945⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4066,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1121 82),Z2112,(R (R Z3224 u125 125) u128 128)⟩,⟨Z401,Z1286,(R Z2328 u125 125),Z3617⟩,⟨Z628,(R (R (R Z1628 u30 30) u31 31) u64 64),(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨(R u82 Z912 82),Z1886,(R u127 (R u115 Z2837 115) 127),Z3984⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4090,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1184,(R u59 Z2190 59),Z3397⟩,⟨(R u65 Z447 65),(R u59 Z1357 59),Z2351,Z3688⟩,⟨Z671,(R u34 Z1715 34),(R (R u115 Z2644 115) u123 123),Z3903⟩,⟨(R u115 Z963 115),(R u98 Z1943 98),(R Z2907 u128 128),Z4007⟩⟩,⟨⟨⟨Z244,Z4123,Z244,Z244⟩,Z1214,(R u124 (R u108 Z2255 108) 124),Z3467⟩,⟨(R u15 Z525 15),(R Z1418 u60 60),Z2375,Z3762⟩,⟨Z815,(R u98 (R Z1745 u66 66) 98),(R (R Z2722 u55 55) u61 61),Z3923⟩,⟨Z1037,(R u39 Z2016 39),Z2958,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4051,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1077 18),Z2065,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z329,Z4152,Z329,Z329⟩,Z1254,Z2304,Z3561⟩,⟨Z596,(R u94 Z1540 94),(R u108 Z2474 108),Z3827⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1838 98),Z2787,Z3950⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4072,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2135 34),Z3318⟩,⟨Z405,(R u18 Z1303 18),Z2332,Z3632⟩,⟨(R u15 Z633 15),(R u94 Z1646 94),(R u115 Z2621 115),Z3875⟩,⟨Z922,(R Z1899 u103 103),(R u127 (R u115 Z2850 115) 127),Z3988⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4096,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1190,(R u108 Z2200 108),Z3437⟩,⟨Z460,(R (R Z1388 u92 92) u95 95),Z2359,Z3719⟩,⟨(R (R Z695 u16 16) u30 30),(R u34 Z1724 34),(R (R Z2671 u51 51) u60 60),Z3908⟩,⟨(R u18 Z981 18),(R u98 Z1950 98),Z2912,Z4011⟩⟩,⟨⟨⟨Z282,Z4128,Z282,Z282⟩,Z1218,(R u124 (R u108 Z2261 108) 124),Z3493⟩,⟨Z536,(R (R (R Z1471 u30 30) u31 31) u61 61),Z2379,Z3771⟩,⟨Z819,(R Z1770 u51 51),Z2736,Z3927⟩,⟨Z1044,(R u39 Z2020 39),(R Z2962 u123 123),Z4031⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4056,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1095 18),Z2088,Z3177⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4162,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1265,Z2315,Z3589⟩,⟨(R u108 Z609 108),(R u94 Z1546 94),(R Z2512 u51 51),Z3832⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,Z2794,Z3954⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4078,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1158,(R u98 Z2151 98),Z3325⟩,⟨(R u1 Z420 1),(R u94 (R u82 Z1331 82) 94),Z2338,Z3641⟩,⟨Z651,(R u34 (R u1 Z1666 1) 34),(R u115 Z2630 115),Z3881⟩,⟨Z949,Z1905,(R Z2882 u55 55),Z3995⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4102,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1197,Z2207,Z3452⟩,⟨Z498,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2364,Z3738⟩,⟨(R u94 Z717 94),(R u98 Z1731 98),(R u124 (R u115 Z2681 115) 124),Z3913⟩,⟨(R u82 Z1008 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z2921,Z4017⟩⟩,⟨⟨⟨Z293,Z4133,Z293,Z293⟩,Z1225,(R u108 Z2267 108),Z3500⟩,⟨Z548,(R (R Z1499 u95 95) u125 125),(R u127 Z2420 127),Z3794⟩,⟨Z823,(R u115 Z1792 115),(R Z2750 u125 125),Z3933⟩,⟨Z1053,Z2051,Z2972,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4042,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1069,Z2056,Z2997⟩,⟨⟨(R u15 Z305 15),Z4140,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1230,Z2281,Z3524⟩,⟨(R Z564 u79 79),(R u94 Z1532 94),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3806⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1811 34),Z2757,Z3942⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4062,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1115 82),Z2103,(R u94 Z3221 94)⟩,⟨(R Z377 u16 16),Z1280,(R Z2325 u125 125),Z3613⟩,⟨(R u15 Z622 15),(R u94 Z1551 94),(R u34 (R u18 Z2557 18) 34),Z3855⟩,⟨(R u82 Z907 82),(R u39 Z1868 39),Z2804,Z3981⟩⟩,⟨⟨⟨Z173,Z4085,Z173,Z173⟩,(R Z1180 u95 95),Z2170,Z3339⟩,⟨(R u65 Z440 65),(R u59 Z1350 59),Z2344,Z3682⟩,⟨Z664,(R u98 (R u65 Z1694 65) 98),(R (R u115 Z2641 115) u123 123),Z3900⟩,⟨Z960,(R u98 Z1937 98),Z2898,Z4000⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4119,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1211,(R u124 (R u108 Z2252 108) 124),Z3463⟩,⟨(R u15 Z518 15),Z1406,Z2370,Z3758⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R u98 Z1739 98),Z2700,Z3920⟩,⟨Z1025,(R u39 Z2013 39),Z2946,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4047,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1074,(R Z2061 u103 103),Z3016⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z4147,(R u39 (R u15 Z315 15) 39),(R u39 (R u15 Z315 15) 39)⟩,Z1236,(R (R Z2300 u47 47) u61 61),Z3542⟩,⟨(R (R Z588 u16 16) u44 44),(R u94 Z1536 94),(R u108 Z2466 108),Z3814⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1828 98),Z2781,Z3946⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4068,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,Z2114,(R u127 Z3260 127)⟩,⟨Z402,Z1288,Z2329,Z3618⟩,⟨(R u15 Z630 15),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨(R u82 Z914 82),Z1887,(R u127 Z2841 127),Z3985⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4093,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1186,(R (R Z2192 u44 44) u47 47),Z3399⟩,⟨(R u65 Z449 65),(R u59 Z1361 59),Z2356,Z3703⟩,⟨Z680,(R u34 Z1716 34),(R (R u115 Z2645 115) u123 123),Z3904⟩,⟨Z964,(R u98 Z1944 98),(R Z2909 u128 128),Z4008⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4124,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1215,(R u124 (R u108 Z2257 108) 124),Z3488⟩,⟨(R u15 Z529 15),Z1447,Z2376,Z3763⟩,⟨Z816,Z1746,(R (R Z2724 u55 55) u61 61),Z3924⟩,⟨Z1038,(R u39 Z2017 39),(R (R Z2959 u123 123) u125 125),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4052,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z1083 18),Z2070,(R (R u59 (R Z3042 u51 51) 59) u60 60)⟩,⟨⟨Z332,Z4158,Z332,Z332⟩,Z1259,Z2306,Z3572⟩,⟨(R u108 Z598 108),(R u94 Z1541 94),(R u108 Z2479 108),Z3829⟩,⟨(R u18 Z893 18),(R u108 (R u98 Z1839 98) 108),Z2788,Z3951⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4074,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2137 34),Z3319⟩,⟨Z406,(R u94 (R u82 Z1319 82) 94),Z2333,Z3633⟩,⟨(R u15 Z634 15),(R (R (R Z1657 u92 92) u95 95) u128 128),(R u115 Z2623 115),Z3877⟩,⟨Z934,(R Z1900 u103 103),Z2859,Z3990⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4097,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1191,(R u108 Z2201 108),Z3445⟩,⟨Z472,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2361,Z3724⟩,⟨(R u94 Z700 94),(R u34 Z1726 34),(R u124 (R u115 Z2678 115) 124),Z3909⟩,⟨(R u82 Z997 82),Z1955,(R u59 Z2914 59),Z4012⟩⟩,⟨⟨⟨Z287,Z4129,Z287,Z287⟩,Z1222,(R u108 Z2262 108),Z3495⟩,⟨Z541,(R (R Z1473 u31 31) u61 61),Z2381,Z3773⟩,⟨Z820,(R u115 Z1780 115),Z2739,Z3929⟩,⟨Z1046,(R u39 Z2021 39),(R (R Z2964 u123 123) u125 125),Z4033⟩⟩⟩,⟨⟨⟨⟨Z88,Z4057,Z88,Z88⟩,(R u82 Z1103 82),Z2091,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4164,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1268,Z2317,Z3591⟩,⟨(R Z612 u92 92),(R u94 Z1547 94),(R u115 Z2525 115),Z3847⟩,⟨(R u82 Z901 82),(R u39 Z1854 39),Z2795,Z3956⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4081,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1176 u95 95),(R u108 (R u98 Z2154 98) 108),Z3327⟩,⟨(R u1 Z421 1),(R u94 (R u82 Z1332 82) 94),Z2339,Z3644⟩,⟨Z652,(R u34 (R u1 Z1668 1) 34),(R u115 Z2632 115),Z3895⟩,⟨(R u115 Z950 115),(R u34 Z1916 34),(R (R Z2883 u55 55) u64 64),Z3996⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4114,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1199,Z2211,Z3456⟩,⟨(R Z510 u66 66),(R (R Z1393 u95 95) u123 123),Z2365,Z3739⟩,⟨Z719,(R u98 Z1732 98),(R u124 (R u115 Z2682 115) 124),Z3914⟩,⟨(R u82 Z1009 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z2922,Z4018⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4134,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1226,(R u124 (R u108 Z2268 108) 124),Z3505⟩,⟨Z554,(R u94 Z1527 94),(R (R Z2430 u79 79) u103 103),Z3799⟩,⟨(R Z824 u79 79),(R Z1794 u103 103),(R Z2751 u125 125),Z3935⟩,⟨Z1058,Z2052,(R Z2989 u60 60),Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4043,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1070,Z2057,Z2998⟩,⟨⟨(R u15 Z308 15),Z4144,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1231,Z2285,Z3536⟩,⟨Z565,(R u94 Z1533 94),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),Z3808⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1812 34),Z2762,Z3943⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4064,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u94 (R u82 Z1119 82) 94),Z2106,(R u94 Z3222 94)⟩,⟨(R Z378 u16 16),Z1282,(R Z2326 u125 125),Z3614⟩,⟨Z624,(R u94 Z1552 94),(R u34 (R u18 Z2560 18) 34),Z3857⟩,⟨(R u82 Z909 82),Z1872,Z2805,Z3982⟩⟩,⟨⟨⟨Z184,Z4086,Z184,Z184⟩,(R Z1181 u95 95),(R u59 Z2184 59),Z3341⟩,⟨(R u65 Z443 65),(R u59 Z1351 59),Z2345,Z3684⟩,⟨(R Z665 u79 79),(R u98 (R u65 Z1695 65) 98),(R (R u115 Z2642 115) u123 123),Z3901⟩,⟨(R u115 Z961 115),(R u98 Z1938 98),Z2904,Z4003⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4120,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1212,(R u108 Z2253 108),Z3464⟩,⟨(R u15 Z519 15),Z1411,Z2371,Z3759⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u98 Z1740 98),Z2710,Z3921⟩,⟨Z1027,(R u39 Z2014 39),Z2947,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4049,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1075,(R Z2062 u103 103),(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z4148,(R u39 (R u15 Z318 15) 39),(R u39 (R u15 Z318 15) 39)⟩,Z1247,(R (R Z2302 u47 47) u61 61),Z3543⟩,⟨(R (R Z590 u16 16) u44 44),(R u94 Z1538 94),(R u108 Z2468 108),Z3823⟩,⟨(R u82 (R u65 Z862 65) 82),(R u108 (R u98 Z1836 98) 108),Z2782,Z3947⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4069,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1132,(R u34 Z2125 34),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z403,(R u18 Z1290 18),Z2330,Z3619⟩,⟨(R u15 Z631 15),(R (R (R (R Z1630 u16 16) u30 30) u31 31) u64 64),(R u98 (R u82 Z2586 82) 98),Z3873⟩,⟨(R u82 (R Z916 u66 66) 82),Z1888,(R u127 (R u115 Z2843 115) 127),Z3986⟩⟩,⟨⟨⟨Z194,Z4094,Z194,Z194⟩,Z1187,(R u108 Z2197 108),Z3427⟩,⟨(R u65 Z450 65),(R Z1362 u31 31),Z2357,Z3706⟩,⟨(R (R Z692 u16 16) u30 30),(R u34 Z1720 34),(R (R u115 Z2646 115) u123 123),Z3905⟩,⟨(R u18 Z971 18),(R u98 Z1948 98),(R Z2910 u128 128),Z4009⟩⟩,⟨⟨⟨Z275,Z4125,Z275,Z275⟩,Z1216,(R u108 Z2258 108),Z3489⟩,⟨(R u15 Z530 15),(R (R (R Z1469 u30 30) u31 31) u61 61),Z2377,Z3764⟩,⟨Z817,(R u39 Z1751 39),(R (R Z2726 u55 55) u61 61),Z3925⟩,⟨Z1039,(R u39 Z2018 39),(R (R Z2960 u123 123) u125 125),Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4054,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1088 18),Z2077,(R u124 (R u108 Z3111 108) 124)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4159,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1262,Z2307,Z3581⟩,⟨(R u108 Z600 108),(R u94 Z1542 94),(R Z2485 u128 128),Z3830⟩,⟨(R u18 Z896 18),(R u108 (R u98 Z1840 98) 108),Z2789,Z3952⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4075,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1155 u31 31) u55 55),(R u108 (R u98 Z2145 98) 108),Z3321⟩,⟨(R u1 Z411 1),(R u82 Z1322 82),Z2335,Z3635⟩,⟨Z643,Z1659,(R u115 Z2624 115),Z3878⟩,⟨(R Z941 u51 51),(R Z1901 u103 103),(R (R Z2880 u55 55) u64 64),Z3991⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4098,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1192,(R u108 Z2203 108),Z3446⟩,⟨Z486,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2362,Z3733⟩,⟨(R u94 Z707 94),(R u34 (R Z1729 u2 2) 34),(R u115 Z2679 115),Z3910⟩,⟨(R u82 Z999 82),(R u39 Z1959 39),(R u59 Z2915 59),Z4015⟩⟩,⟨⟨⟨Z288,Z4130,Z288,Z288⟩,Z1223,(R u124 (R u108 Z2265 108) 124),Z3496⟩,⟨Z546,(R u94 Z1478 94),(R u127 Z2411 127),Z3774⟩,⟨Z821,Z1781,(R Z2747 u125 125),Z3930⟩,⟨Z1051,Z2028,Z2965,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4058,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u94 (R u82 Z1107 82) 94),Z2093,(R (R (R Z3199 u30 30) u61 61) u64 64)⟩,⟨⟨Z353,Z4166,Z353,Z353⟩,Z1273,Z2320,Z3594⟩,⟨Z618,(R u94 Z1548 94),Z2539,Z3848⟩,⟨(R u82 Z902 82),(R u39 Z1855 39),Z2799,Z3957⟩⟩,⟨⟨⟨Z146,Z4082,Z146,Z146⟩,(R Z1177 u95 95),(R u108 (R u98 Z2157 98) 108),Z3328⟩,⟨(R u1 Z423 1),Z1341,Z2341,Z3651⟩,⟨Z653,(R u34 (R u1 Z1669 1) 34),(R u115 Z2633 115),Z3896⟩,⟨Z951,(R u34 Z1924 34),(R (R Z2884 u55 55) u64 64),Z3997⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4115,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1200,Z2214,Z3458⟩,⟨Z512,Z1395,Z2367,Z3741⟩,⟨(R u15 Z735 15),(R u98 Z1735 98),(R u124 Z2690 124),Z3915⟩,⟨(R u82 Z1012 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u59 Z2926 59),Z4019⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4136,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1227,(R u124 (R u108 Z2269 108) 124),Z3506⟩,⟨Z558,(R u94 Z1528 94),Z2435,Z3800⟩,⟨(R Z825 u79 79),Z1799,(R Z2752 u125 125),Z3936⟩,⟨Z1063,Z2053,(R u124 Z2992 124),Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4045,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1071,(R Z2058 u103 103),(R u124 Z3003 124)⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z4145,(R u39 (R u15 Z309 15) 39),(R u39 (R u15 Z309 15) 39)⟩,Z1234,(R (R Z2297 u47 47) u61 61),Z3538⟩,⟨Z568,(R u94 Z1534 94),(R u108 Z2462 108),Z3809⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1826 98),Z2776,Z3944⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4065,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u94 (R u82 Z1120 82) 94),Z2109,(R u94 Z3223 94)⟩,⟨Z400,Z1285,(R Z2327 u125 125),Z3615⟩,⟨Z626,Z1606,(R u34 (R u18 Z2561 18) 34),Z3861⟩,⟨(R u82 Z910 82),Z1877,(R u127 Z2834 127),Z3983⟩⟩,⟨⟨⟨Z185,Z4089,Z185,Z185⟩,Z1182,(R u59 Z2186 59),Z3378⟩,⟨(R u65 Z446 65),(R u59 Z1356 59),Z2348,Z3686⟩,⟨(R Z666 u79 79),(R u34 Z1714 34),(R u115 Z2643 115),Z3902⟩,⟨(R u115 Z962 115),(R u98 Z1942 98),(R Z2906 u128 128),Z4004⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4121,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1213,(R u108 Z2254 108),Z3465⟩,⟨(R u15 Z524 15),(R Z1416 u60 60),Z2374,Z3761⟩,⟨Z814,(R u98 Z1742 98),(R (R Z2721 u55 55) u61 61),Z3922⟩,⟨Z1032,(R u39 Z2015 39),Z2948,Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4050,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1076,Z2064,(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z4151,(R u39 (R u15 Z320 15) 39),(R u39 (R u15 Z320 15) 39)⟩,Z1248,Z2303,Z3553⟩,⟨(R u108 Z595 108),(R u94 Z1539 94),(R u108 Z2472 108),Z3826⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1837 98),Z2783,Z3948⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4070,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2134 34),Z3317⟩,⟨Z404,(R u18 Z1297 18),Z2331,Z3620⟩,⟨(R u15 Z632 15),(R (R (R Z1631 u16 16) u31 31) u64 64),(R u98 (R u82 Z2587 82) 98),Z3874⟩,⟨Z917,Z1898,(R u127 Z2847 127),Z3987⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4095,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1189,(R u108 Z2198 108),Z3434⟩,⟨(R u65 Z452 65),Z1381,Z2358,Z3716⟩,⟨(R (R Z694 u16 16) u30 30),(R u34 Z1721 34),Z2647,Z3907⟩,⟨(R u18 Z974 18),(R u98 Z1949 98),(R Z2911 u128 128),Z4010⟩⟩,⟨⟨⟨Z277,Z4126,Z277,Z277⟩,Z1217,(R u124 (R u108 Z2259 108) 124),Z3491⟩,⟨(R u15 Z531 15),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2378,Z3765⟩,⟨Z818,(R u39 Z1764 39),Z2729,Z3926⟩,⟨Z1043,(R u39 Z2019 39),(R (R Z2961 u123 123) u125 125),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4055,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1089 18),Z2083,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128)⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z4161,(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1264,Z2313,Z3582⟩,⟨(R u108 Z606 108),(R u94 Z1545 94),Z2488,Z3831⟩,⟨(R u18 Z898 18),(R u98 Z1841 98),Z2793,Z3953⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4076,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1156,(R u98 Z2148 98),Z3323⟩,⟨(R u1 Z417 1),(R u82 Z1323 82),Z2336,Z3639⟩,⟨Z650,(R u34 (R u1 Z1663 1) 34),(R u115 Z2627 115),Z3879⟩,⟨Z948,(R Z1904 u103 103),(R (R Z2881 u55 55) u64 64),Z3992⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4101,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1196,(R u108 Z2205 108),Z3451⟩,⟨Z497,(R (R Z1391 u92 92) u123 123),Z2363,Z3735⟩,⟨(R u94 Z713 94),(R u98 Z1730 98),(R u115 Z2680 115),Z3911⟩,⟨(R u82 Z1000 82),(R u39 Z1962 39),(R u59 Z2916 59),Z4016⟩⟩,⟨⟨⟨Z289,Z4132,Z289,Z289⟩,Z1224,(R u124 (R u108 Z2266 108) 124),Z3498⟩,⟨Z547,(R u94 Z1479 94),(R u127 Z2414 127),Z3793⟩,⟨Z822,(R u115 Z1782 115),(R Z2748 u125 125),Z3931⟩,⟨Z1052,Z2031,Z2971,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4060,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1109 82),Z2096,(R (R (R Z3200 u30 30) u61 61) u64 64)⟩,⟨Z357,Z1274,(R Z2323 u125 125),Z3595⟩,⟨(R u15 Z620 15),(R u94 Z1549 94),Z2541,Z3849⟩,⟨(R u82 Z903 82),(R u39 Z1866 39),Z2801,Z3958⟩⟩,⟨⟨⟨Z159,Z4083,Z159,Z159⟩,Z1178,(R u108 (R u98 Z2158 98) 108),Z3335⟩,⟨(R u1 Z424 1),(R u59 Z1345 59),Z2342,Z3670⟩,⟨Z654,(R u98 (R u65 Z1689 65) 98),(R u115 Z2636 115),Z3898⟩,⟨(R u115 Z952 115),(R u98 Z1932 98),Z2888,Z3998⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4116,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1202,(R Z2222 u123 123),Z3460⟩,⟨(R u15 Z513 15),Z1399,Z2368,Z3745⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u98 Z1736 98),(R u124 Z2691 124),Z3917⟩,⟨(R Z1021 u92 92),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u59 Z2927 59),Z4020⟩⟩,⟨⟨⟨Z300,Z4137,Z300,Z300⟩,Z1228,(R u108 Z2271 108),Z3517⟩,⟨(R Z559 u79 79),(R u94 Z1529 94),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3801⟩,⟨(R Z826 u79 79),(R u34 Z1800 34),Z2753,Z3937⟩,⟨Z1064,Z2054,(R u124 Z2994 124),Z4040⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
