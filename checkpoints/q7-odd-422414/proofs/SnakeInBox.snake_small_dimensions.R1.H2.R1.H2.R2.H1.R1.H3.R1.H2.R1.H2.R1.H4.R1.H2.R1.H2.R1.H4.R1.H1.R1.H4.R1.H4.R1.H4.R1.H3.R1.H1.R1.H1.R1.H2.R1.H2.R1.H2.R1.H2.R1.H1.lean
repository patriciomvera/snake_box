import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155655) (lf 1089973376486105234) (lf 12765570287405265141786) (lf 3514795)) (node (lf 7674638247921714299016) (lf 851282596235411612) (lf 136905372803303) (lf 86871619387416)) (node (lf 120409073901723) (lf 7315529805) (lf 1666395641519685682) (lf 136353267253326)) (node (lf 15637881001) (lf 133605361344659) (lf 3490079) (lf 15637881001))) (node (node (lf 11208351879) (lf 1396146674501828646) (lf 1843357) (lf 3391851)) (node (lf 17044108140563) (lf 12027664488512367419398) (lf 1630362445917470762) (lf 123155772080156)) (node (lf 10671579279) (lf 114912858267791) (lf 16443662517) (lf 128658296356966)) (node (lf 1417261) (lf 48934106587207) (lf 3359031) (lf 1417261))) (node (node (lf 11476787339) (lf 66524279136281) (lf 1585337444088922200) (lf 3473779)) (node (lf 100615582834823) (lf 5973352521) (lf 16175177963) (lf 136350046027806)) (node (lf 160532187676712) (lf 62128917192777) (lf 136905573990584) (lf 160532187676712)) (node (lf 2886000655) (lf 1777753) (lf 3178821) (lf 2886000655))) (node (node (lf 2080497671) (lf 12685107379) (lf 56631493189671) (lf 3506559)) (node (lf 1269787) (lf 12175328513094859710474) (lf 13577380161132188794928) (lf 126456320278586)) (node (lf 100066833784966) (lf 1728595) (lf 3260675) (lf 100066833784966)) (node (lf 63225878454323) (lf 123709622509721) (lf 3408215) (lf 63225878454323)))) (node (node (node (lf 1204363) (lf 7852171315) (lf 120410617757850) (lf 3309923)) (node (lf 3422773267) (lf 12483739806) (lf 136904835915945) (lf 113259898847256)) (node (lf 8043492070650799079562) (lf 1712333) (lf 134706483585203) (lf 136353804124246)) (node (lf 7181017131) (lf 1089990970819895442) (lf 3227941) (lf 7181017131))) (node (node (lf 13356032135) (lf 12416639155) (lf 6510338139) (lf 3178861)) (node (lf 47832447000599) (lf 113812943986823) (lf 130307900334251) (lf 133051376877596)) (node (lf 10671562897) (lf 114363102478478) (lf 1117027414004367540) (lf 136355146301546)) (node (lf 7315267629) (lf 12617996333166656897046) (lf 3506487) (lf 7315267629))) (node (node (lf 13624500363) (lf 136901614297241) (lf 1843409) (lf 3375481)) (node (lf 118209782145171) (lf 13490512009) (lf 15906726061) (lf 117659958689846)) (node (lf 12081004712) (lf 114912858316945) (lf 2007277) (lf 12081004712)) (node (lf 166029074677774) (lf 53332287348761) (lf 3342661) (lf 166029074677774))) (node (node (lf 81605370651179753903570950) (lf 12550824107) (lf 1612345298024710182) (lf 100065222246416)) (node (lf 32437539397643) (lf 113813212455051) (lf 132507057660081) (lf 1687630)) (node (lf 1384489) (lf 63228026216531) (lf 3449251) (lf 1384489)) (node (lf 63225610002451) (lf 136904298930389) (lf 3539287) (lf 63225610002451)))) (node (node (node (lf 4764852231) (lf 12416622771) (lf 15101288605) (lf 3424615)) (node (lf 12013723795) (lf 1745101) (lf 132506789159081) (lf 128653061865496)) (node (lf 17044242358287) (lf 1695823) (lf 134156727763122) (lf 131956025983066)) (node (lf 7181000715) (lf 14564368595) (lf 3309867) (lf 7181000715))) (node (node (lf 900812294652502150) (lf 12282388647) (lf 6376087639) (lf 3285391)) (node (lf 30238650327047) (lf 127007486173319) (lf 129758144315562) (lf 1294366)) (node (lf 15100780697) (lf 53331750412365) (lf 13872528070710125199416) (lf 15100780697)) (node (lf 15906218155) (lf 119311441748119) (lf 3391803) (lf 15906218155))) (node (node (lf 1171471) (lf 1116994424628740248) (lf 194620672491619) (lf 3187075)) (node (lf 6715326495144419672198) (lf 14564270217) (lf 1080994218401956012) (lf 128655075131446)) (node (lf 3691307015) (lf 132506252353743) (lf 1056863) (lf 3691307015)) (node (lf 7583703057) (lf 66526963769417) (lf 3342667) (lf 7583703057))) (node (node (lf 113809185431687) (lf 33539064504349) (lf 1044962122311188646) (lf 117657408552976)) (node (lf 32437673615371) (lf 120410416439435) (lf 132506990543024) (lf 1884262)) (node (lf 7046832169) (lf 120410953392339) (lf 3383707) (lf 7046832169)) (node (lf 133602945179827) (lf 136903761928345) (lf 3473755) (lf 133602945179827)))) (node (node (node (lf 10134560903) (lf 16443187381) (lf 14698520733) (lf 3178857)) (node (lf 14161436819) (lf 56630151028807) (lf 1117024664621220008) (lf 102265050841116)) (node (lf 1288081172555022350) (lf 12322848423588720590862) (lf 16712114419) (lf 128657893703776)) (node (lf 129205167022219) (lf 16443449557) (lf 3506479) (lf 129205167022219))) (node (node (lf 5033287691) (lf 1515577) (lf 6376054815) (lf 3506545)) (node (lf 84023517546404981246148614) (lf 1035945575462789254) (lf 62129722712141) (lf 123155906297886)) (node (lf 123155906789528) (lf 62128917192783) (lf 136905641238713) (lf 123155906789528)) (node (lf 15906349229) (lf 972895731106496662) (lf 3244349) (lf 15906349229))) (node (node (lf 5301739535) (lf 1414163272303001642) (lf 16242229475) (lf 3383707)) (node (lf 7896026205551422750854) (lf 58829979639883) (lf 70926084153425) (lf 113262180548666)) (node (lf 100616656707719) (lf 132505178579089) (lf 8657969249) (lf 100616656707719)) (node (lf 131953275011216) (lf 136903762043093) (lf 3457359) (lf 131953275011216))) (node (node (lf 711647915559436422) (lf 12685107381) (lf 66528037642343) (lf 128652524994576)) (node (lf 50031738707979) (lf 1053962173263995018) (lf 64329148555315) (lf 2031736)) (node (lf 15637749927) (lf 133604958691475) (lf 3359007) (lf 15637749927)) (node (lf 133602945163411) (lf 50033349713947) (lf 3375457) (lf 133602945163411))))) (node (node (node (node (lf 141838208024582) (lf 1482805) (lf 14698569931) (lf 3539297)) (node (lf 1204243) (lf 1532087) (lf 132506789404873) (lf 100065759117336)) (node (lf 120409073868947) (lf 14027432139) (lf 1666395090623021106) (lf 123159664394326)) (node (lf 15637749897) (lf 1089990970954121427) (lf 3522847) (lf 15637749897))) (node (node (lf 13355835527) (lf 1396146674501828630) (lf 1745053) (lf 3441003)) (node (lf 17044108140551) (lf 12027736546106405347334) (lf 1630362445917274154) (lf 126454307012636)) (node (lf 10671595673) (lf 113813078204559) (lf 16712114389) (lf 131956831289446)) (node (lf 3288703019) (lf 48934106587159) (lf 3408183) (lf 3288703019))) (node (node (lf 13624270987) (lf 11511308765289616048152) (lf 1585337444088922192) (lf 3506547)) (node (lf 118207768879239) (lf 14027399367) (lf 132507057873101) (lf 102266795671606)) (node (lf 1417385) (lf 62128917192721) (lf 1121530463204868280) (lf 1417385)) (node (lf 166029477363750) (lf 53332287348821) (lf 3195205) (lf 166029477363750))) (node (node (lf 43432789794823) (lf 12685107371) (lf 1612345848116297798) (lf 3539327)) (node (lf 32437673631771) (lf 12175328519691929477130) (lf 13577380161131920359472) (lf 128655343566906)) (node (lf 126456052383911) (lf 50033618231379) (lf 3293443) (lf 126456052383911)) (node (lf 63225475784723) (lf 136903762043081) (lf 3424599) (lf 63225475784723)))) (node (node (node (lf 9799024774) (lf 4094107701) (lf 15101288661) (lf 3342691)) (node (lf 5570256915) (lf 178126521466952) (lf 128108608430249) (lf 117657945423896)) (node (lf 1279055281468424204) (lf 15906513101) (lf 133605898215603) (lf 123159932829786)) (node (lf 58827831877675) (lf 5973385299) (lf 3309861) (lf 58827831877675))) (node (node (lf 7305658333200028598407) (lf 101717107957911) (lf 6510338135) (lf 3244397)) (node (lf 30238650327059) (lf 127008023060679) (lf 130307900137643) (lf 136349911810076)) (node (lf 15100797081) (lf 114363102445710) (lf 2039929) (lf 136355548954736)) (node (lf 7315365933) (lf 12617996333166656798742) (lf 3522871) (lf 7315365933))) (node (node (lf 7453250302387237781643) (lf 136901614280857) (lf 15101272273) (lf 3424633)) (node (lf 118208171532423) (lf 14564335817) (lf 16175177933) (lf 119858981978166)) (node (lf 1368103) (lf 123709085573321) (lf 2007229) (lf 1368103)) (node (lf 1450033) (lf 66526426882073) (lf 3211591) (lf 1450033))) (node (node (lf 87420906365067) (lf 12550758555) (lf 128108608643271) (lf 102264245534736)) (node (lf 50031738724379) (lf 129207314784459) (lf 132506789224625) (lf 1753174)) (node (lf 3288670247) (lf 50033618214931) (lf 3482023) (lf 3288670247)) (node (lf 63225878437907) (lf 136903762026649) (lf 3359067) (lf 63225878437907)))) (node (node (node (lf 2617434119) (lf 12685058227) (lf 1794261) (lf 3457383)) (node (lf 14161207443) (lf 14228750536) (lf 136904835670185) (lf 131951596797976)) (node (lf 10551960965571011592206) (lf 44535523106831) (lf 133605831098546) (lf 133055537627226)) (node (lf 58827831861259) (lf 1745107) (lf 3408175) (lf 58827831861259))) (node (node (lf 1138699) (lf 12282388631) (lf 6376087631) (lf 3375473)) (node (lf 47830836371463) (lf 127008023044231) (lf 1062978719843958954) (lf 113260301500446)) (node (lf 15100780689) (lf 62127843434573) (lf 13872528070710125068344) (lf 15100780689)) (node (lf 12685025453) (lf 119311441649815) (lf 3440955) (lf 12685025453))) (node (node (lf 1140973575) (lf 1116994424628641944) (lf 194621209395299) (lf 3219847)) (node (lf 7895918115861830975622) (lf 8560262142083443769480) (lf 1974385) (lf 131953610063926)) (node (lf 6912663591) (lf 123709085573265) (lf 25636634718) (lf 6912663591)) (node (lf 132503030833297) (lf 53332287234073) (lf 3359055) (lf 132503030833297))) (node (node (lf 113810124972175) (lf 33539064438813) (lf 127558852591782) (lf 119856431841296)) (node (lf 50029859659787) (lf 129206509461643) (lf 132506722107568) (lf 1917034)) (node (lf 7046897705) (lf 133605092925651) (lf 3211535) (lf 7046897705)) (node (lf 102816485367955) (lf 8265118743802991411352) (lf 3490139) (lf 102816485367955)))) (node (node (node (lf 11208302727) (lf 1499191) (lf 1794205) (lf 3309929)) (node (lf 7748434236364146507923) (lf 56630687948871) (lf 1925227) (lf 1277980)) (node (lf 1302683) (lf 12322848423038629232654) (lf 136905641320661) (lf 131956428636256)) (node (lf 102266125508746) (lf 2007253) (lf 3522863) (lf 102266125508746))) (node (node (lf 2885902347) (lf 31339772813337) (lf 6375989279) (lf 3539313)) (node (lf 100615582834835) (lf 1646665) (lf 62129722712109) (lf 126454441230366)) (node (lf 123155906789520) (lf 53331750412305) (lf 136904835801273) (lf 123155906789520)) (node (lf 15906218125) (lf 118761685926038) (lf 3309885) (lf 15906218125))) (node (node (lf 2080497675) (lf 1414163272303001626) (lf 16242262243) (lf 3408255)) (node (lf 12416393367) (lf 50033081278475) (lf 13577380161132188991568) (lf 117660227125306)) (node (lf 127005875314855) (lf 132506252353737) (lf 3162371) (lf 127005875314855)) (node (lf 131953274978448) (lf 119311441764505) (lf 3490127) (lf 131953274978448))) (node (node (lf 927820697673220230) (lf 12685107373) (lf 62129454243881) (lf 131951059927056)) (node (lf 102814874558603) (lf 1679437) (lf 63228563054643) (lf 119860592590926)) (node (lf 12416589993) (lf 133605361377491) (lf 3408159) (lf 12416589993)) (node (lf 133603213598867) (lf 1558297154224275530) (lf 3440993) (lf 133603213598867))))) (node (node (node (node (lf 1138823) (lf 3825639475) (lf 14698569883) (lf 3162467)) (node (lf 3422740499) (lf 1532063) (lf 132506789404841) (lf 102264782405656)) (node (lf 120409073868939) (lf 1679563) (lf 134706483716307) (lf 128657222615126)) (node (lf 8560118009301034123400) (lf 981902380739747986) (lf 3178789) (lf 8560118009301034123400))) (node (node (lf 11208417415) (lf 1396146674501730326) (lf 1679517) (lf 3457387)) (node (lf 30238650343447) (lf 118211393167559) (lf 1630361895557480490) (lf 128653330300956)) (node (lf 10671595665) (lf 114363102478534) (lf 16712114357) (lf 136354877866086)) (node (lf 7315234859) (lf 48934106488855) (lf 3424567) (lf 7315234859))) (node (node (lf 11476885643) (lf 136901614297269) (lf 12987084341976450662480) (lf 3539315)) (node (lf 118209782161559) (lf 14564270279) (lf 132507057873069) (lf 1490998)) (node (lf 1482921) (lf 123709085573325) (lf 136904768684216) (lf 1482921)) (node (lf 166029477363726) (lf 53332287348809) (lf 3227973) (lf 166029477363726))) (node (node (lf 5301723143) (lf 103916399648939) (lf 1612345848116297766) (lf 83572547584016)) (node (lf 50029859676187) (lf 120410416455883) (lf 132507057856721) (lf 131953878499386)) (node (lf 126455112851590) (lf 63228026200147) (lf 3326211) (lf 126455112851590)) (node (lf 32439284424723) (lf 119311441666201) (lf 3473751) (lf 32439284424723)))) (node (node (node (lf 1105927) (lf 7852204085) (lf 15101288653) (lf 3359079)) (node (lf 14161191059) (lf 1679561) (lf 136905372803273) (lf 119856968712216)) (node (lf 1286299) (lf 1941709) (lf 134156727894226) (lf 126458467762266)) (node (lf 3959775243) (lf 7852433491) (lf 3326245) (lf 3959775243))) (node (node (lf 84122371432583) (lf 12416639143) (lf 6510338127) (lf 3309933)) (node (lf 47830836371475) (lf 127008023109831) (lf 129758144512202) (lf 100066161770526)) (node (lf 15100797073) (lf 113813011087502) (lf 70926621024345) (lf 15100797073)) (node (lf 11879686315) (lf 12617996332616565440534) (lf 3309881) (lf 11879686315))) (node (node (lf 42333143965709) (lf 136901614182553) (lf 1859683) (lf 3449251)) (node (lf 118209782210711) (lf 15638077641) (lf 16175177901) (lf 123157516910646)) (node (lf 3691323431) (lf 132505178595529) (lf 1941693) (lf 3691323431)) (node (lf 7583703085) (lf 66526963769429) (lf 3342663) (lf 7583703085))) (node (node (lf 113809185431691) (lf 846779546229620890) (lf 127558852821190) (lf 1179664)) (node (lf 32437673615379) (lf 120410282221707) (lf 132506990739664) (lf 1785946)) (node (lf 3825541159) (lf 63227757748243) (lf 3514795) (lf 3825541159)) (node (lf 11289920813158069854226) (lf 136904298930377) (lf 3391835) (lf 11289920813158069854226)))) (node (node (node (lf 4765048839) (lf 16443154611) (lf 14698586269) (lf 3506535)) (node (lf 12013756563) (lf 1630279) (lf 1080992019110232232) (lf 136349643374616)) (node (lf 1288081172555055126) (lf 12322848423588720623686) (lf 2007157) (lf 136354072559706)) (node (lf 10994736881380184383498) (lf 16443416787) (lf 3440943) (lf 10994736881380184383498))) (node (node (lf 1812062219) (lf 12282290327) (lf 6376087583) (lf 3457393)) (node (lf 47832447049751) (lf 963883583378350214) (lf 129207784521898) (lf 117658348077086)) (node (lf 15100747921) (lf 53331750412361) (lf 13872528070709319761976) (lf 15100747921)) (node (lf 11879686285) (lf 118211661586583) (lf 3506491) (lf 11879686285))) (node (node (lf 2080514063) (lf 1531963) (lf 133606435250403) (lf 3416479)) (node (lf 7896026205551489900690) (lf 1663051) (lf 70926084186217) (lf 136351656640566)) (node (lf 6912532487) (lf 132505178595473) (lf 8658034801) (lf 6912532487)) (node (lf 132503030800529) (lf 66526963769369) (lf 3408207) (lf 132503030800529))) (node (node (lf 113810124955787) (lf 1423171021246464044) (lf 127008761233574) (lf 123154966773776)) (node (lf 50031738740763) (lf 129207314768011) (lf 1085497268139327664) (lf 1966192)) (node (lf 11879653543) (lf 118211795902611) (lf 3277079) (lf 11879653543)) (node (lf 133603213615283) (lf 9150593986187708924056) (lf 3539291) (lf 133603213615283)))) (node (node (node (lf 13355786375) (lf 31339772698647) (lf 1843413) (lf 3342697)) (node (lf 954862087519248530) (lf 47834057990151) (lf 59930564976683) (lf 113260167282716)) (node (lf 1302679) (lf 114912858300615) (lf 136905641320629) (lf 133055940280416)) (node (lf 128655344107691) (lf 16443416725) (lf 3162419) (lf 128655344107691))) (node (node (lf 13624254603) (lf 66524279136309) (lf 1843297) (lf 3391859)) (node (lf 118207768879251) (lf 5973286983) (lf 1639370194860736556) (lf 128653464518686)) (node (lf 123155906756752) (lf 62127843434513) (lf 136905574121688) (lf 123155906756752)) (node (lf 3288686607) (lf 118761685827734) (lf 3350935) (lf 3288686607))) (node (node (lf 43432789794827) (lf 1414163272302936090) (lf 1892455) (lf 3441023)) (node (lf 12416393353) (lf 58829979607051) (lf 13577380161132188991536) (lf 119859250413626)) (node (lf 127004935774343) (lf 132505178546321) (lf 3187075) (lf 127004935774343)) (node (lf 1466419) (lf 123709622509769) (lf 3539279) (lf 1466419))) (node (node (lf 9731956873) (lf 12685107357) (lf 66527500754985) (lf 136349106503696)) (node (lf 120407194820755) (lf 5436448843) (lf 1666395641519816786) (lf 123159127523406)) (node (lf 15637815465) (lf 120410953375891) (lf 3440927) (lf 15637815465)) (node (lf 837769598330101906) (lf 1558297154224275482) (lf 3473761) (lf 837769598330101906))))) (node (node (node (node (lf 1204359) (lf 4094074931) (lf 14698504347) (lf 3228003)) (node (lf 5570224147) (lf 1499295) (lf 136904835915977) (lf 1245208)) (node (lf 6862900449933387776138) (lf 15906480331) (lf 134706483716275) (lf 131955757547606)) (node (lf 1400875) (lf 1089988771796639890) (lf 3195173) (lf 1400875))) (node (node (lf 13355901063) (lf 1396146124410372118) (lf 1008926177527169180) (lf 3506539)) (node (lf 47830836387863) (lf 127007486189767) (lf 130307900334283) (lf 131951865233436)) (node (lf 15100797085) (lf 936862535504150670) (lf 16443416757) (lf 131957099724906)) (node (lf 4094042157) (lf 12617996333166656897094) (lf 3473719) (lf 4094042157))) (node (node (lf 13624369291) (lf 136901614297257) (lf 1843417) (lf 3252619)) (node (lf 118208171532435) (lf 15638012103) (lf 15906726093) (lf 113261912113206)) (node (lf 1482925) (lf 132505178595533) (lf 1121530463204868280) (lf 1482925)) (node (lf 166029477330958) (lf 66526963769431) (lf 3293509) (lf 166029477330958))) (node (node (lf 5301854223) (lf 103916399583387) (lf 1612345848116068390) (lf 86871082516496)) (node (lf 32437539397651) (lf 129206509478091) (lf 132507057856689) (lf 136351925076026)) (node (lf 126456052375686) (lf 63227623530515) (lf 3350935) (lf 126456052375686)) (node (lf 63225878470707) (lf 136903762043033) (lf 3490135) (lf 63225878470707)))) (node (node (node (lf 1543626759) (lf 7852236853) (lf 1843419) (lf 3408231)) (node (lf 10403111059) (lf 1745097) (lf 136905372803241) (lf 123155503644696)) (node (lf 1302559) (lf 15906480269) (lf 134156727894194) (lf 128657491050586)) (node (lf 7181131819) (lf 7852466261) (lf 3211559) (lf 7181131819))) (node (node (lf 756688309946753158) (lf 12416639127) (lf 6510338079) (lf 3342701)) (node (lf 47832446984211) (lf 118211393151111) (lf 129758144512170) (lf 102265185058846)) (node (lf 10537345169) (lf 1712209) (lf 13872528070710125199448) (lf 10537345169)) (node (lf 12684992683) (lf 119311441748167) (lf 3359035) (lf 12684992683))) (node (node (lf 918828892453707914) (lf 833265998702641304) (lf 63229100089443) (lf 3539321)) (node (lf 118209782145159) (lf 15638143177) (lf 132507057627309) (lf 126456051843126)) (node (lf 6912548903) (lf 114912858284177) (lf 16376496316) (lf 6912548903)) (node (lf 7583703081) (lf 53332287332377) (lf 3162443) (lf 7583703081))) (node (node (lf 87420906365063) (lf 1548349) (lf 127558852821158) (lf 113259361976336)) (node (lf 50029859659795) (lf 129207314800843) (lf 132506990739632) (lf 1835104)) (node (lf 7046766631) (lf 63228026183699) (lf 3547567) (lf 7046766631)) (node (lf 11289920815357093109778) (lf 136904298930329) (lf 3440987) (lf 11289920815357093109778)))) (node (node (node (lf 9597689991) (lf 12685090997) (lf 1794253) (lf 3539303)) (node (lf 14161240211) (lf 47834058006599) (lf 1117020816129196200) (lf 86871887822876)) (node (lf 1288081172555055118) (lf 12322848423588720623630) (lf 66528306159669) (lf 126458870415456)) (node (lf 129205167038635) (lf 1777877) (lf 3457327) (lf 129205167038635))) (node (node (lf 2885804043) (lf 828762948696850582) (lf 6376054863) (lf 3482023)) (node (lf 47832446984199) (lf 1035941177416278150) (lf 1941613) (lf 119857371365406)) (node (lf 86871888822416) (lf 62127843434569) (lf 136905641238745) (lf 86871888822416)) (node (lf 15906250925) (lf 118761685926086) (lf 3522875) (lf 15906250925))) (node (node (lf 43432789811215) (lf 33539064422427) (lf 15705358563) (lf 3359103)) (node (lf 7896026205551489900678) (lf 50033081294923) (lf 62129722695729) (lf 1523770)) (node (lf 10847144912192706764806) (lf 132506252353741) (lf 8658034785) (lf 10847144912192706764806)) (node (lf 97318323159184) (lf 123709622509781) (lf 3440975) (lf 97318323159184))) (node (node (lf 113810124955783) (lf 1423171020843745308) (lf 1908841) (lf 126453501706256)) (node (lf 50031738707987) (lf 981897982156300426) (lf 1990771) (lf 1982578)) (node (lf 12416524455) (lf 133605361361107) (lf 3522845) (lf 12416524455)) (node (lf 133603213631667) (lf 1794139) (lf 3318163) (lf 133603213631667)))) (node (node (node (lf 10134610055) (lf 30239992635415) (lf 1843405) (lf 3359083)) (node (lf 1237015) (lf 56630151012359) (lf 1630362445917470794) (lf 119857237147676)) (node (lf 1302671) (lf 114912858300559) (lf 16443662549) (lf 136354475212896)) (node (lf 128654404575370) (lf 1761367) (lf 3309875) (lf 128654404575370))) (node (node (lf 10403045515) (lf 66524279136297) (lf 1585320401457315920) (lf 3424627)) (node (lf 118208171548823) (lf 7047028807) (lf 1639371844329504812) (lf 131951999451166)) (node (lf 123155772539024) (lf 62128917192781) (lf 136905574121656) (lf 123155772539024)) (node (lf 3288653839) (lf 118211594469526) (lf 3547567) (lf 3288653839))) (node (node (lf 5301723147) (lf 1414162721943142426) (lf 57731273482279) (lf 3473791)) (node (lf 7969822186296669536392) (lf 12175256455500821782538) (lf 13577312604388730732592) (lf 123157785346106)) (node (lf 127005875298439) (lf 8855446076609772716176) (lf 3195139) (lf 127005875298439)) (node (lf 63225610018867) (lf 136904298930391) (lf 3359063) (lf 63225610018867))) (node (node (lf 11879456911) (lf 12684992669) (lf 13282196226605859799080) (lf 85772107743256)) (node (lf 120407194820747) (lf 7315497035) (lf 1666395641519816754) (lf 126457662455886)) (node (lf 12416524425) (lf 133605092909203) (lf 3473695) (lf 12416524425)) (node (lf 1089971177462849682) (lf 1558297154224209946) (lf 3490145) (lf 1089971177462849682))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19d2396c37b076d 0x744336472f83a2 0x1cce16582928e63 0x1cd619682c30651) (w 0xeda39bc29508c5 0x1540e24739852a 0x1cf632c860c8e77 0x16522bcc6590af1)) (q (w 0xf54349473f8c9a 0x452349c72b0e36 0x1b9c214872b81ea 0x1e23a0c7150d82) (w 0xd2419447438082 0x1d1e326864a8e8b 0xa4a3a4c45508d9 0x19342fd474b87ca))) (q (q (w 0x1d36222864b8c96 0x14ba3a7c42f0889 0x15e42fc475188f2 0x1d3c3aac1190ea7) (w 0x1d6633085528eaf 0x1d762c0875b8ada 0x195c2a9475f8232 0x1d8632485718ae2)) (q (w 0x1d3a3b1c6590c91 0x196432b474f8ea6 0x111432bc5530bf2 0x118c39e86488ecb) (w 0x16ba3b3c4790ea2 0xd0c33345af8cb2 0x1d8429947698d7e 0x1db62b586128ed7)))) (q (q (q (w 0x1d3c08a476f88d2 0x1dc63b087508e9f 0x12622d0c7630b41 0x7c195476382f2) (w 0x1dd618187328ee7 0xba400547778656 0x1de615282af0526 0xa4a3bdc6590c65)) (q (w 0xa4a3bec349069e 0x15bc2c1477f85d2 0x1e060a981c28b07 0x1e0e2cb86370afd) (w 0x45a3c2c3430889 0x1ddc196478781ea 0x1e260c781c48eef 0xcaa3c5c1fb0015))) (q (q (w 0x19442ce478d86a6 0x16760a081ed0b0a 0x1e3e16182cb0779 0xa4a306c77b0c19) (w 0x1dee16182b7068e 0x7f23c1c783022d 0x6c42a747918422 0x103c3774793835e)) (q (w 0x13b23cbc6ed0f2b 0x165c0e347998982 0x1e6e08c857f0ad6 0x15123cec3910ee9) (w 0x1464288479f87ce 0x1e8e26084ac8f43 0x17fa3d2c27d0dad 0x18dc2ec47a78c02))))) (q (q (q (q (w 0x176e30085da8bb3 0x15a42d247a98b32 0x17ae32c85ea8ad3 0x16c22dac56d0b69) (w 0x16d42f947ab8caa 0x1eb61a582928b6b 0x1eb23d7c2ad0649 0x19742a947b1881a)) (q (w 0x107c20e82928cbb 0x1ed617886e88f67 0x165a3a5c3db0e95 0x8e411247b78ad6) (w 0x1bbc21586ea8f73 0x1ef61a282928f77 0x10e437547bf8dd2 0x3fc00547c18d62))) (q (q (w 0x15b42d447c381fa 0x1f1e2c082250f8b 0x15f42f1c64d0bc5 0x177a3e5c3ab0f93) (w 0x15a42be45df8cb2 0x138c2b7863a8f9b 0x16043e282268c77 0x165c31b865e8f8b)) (q (w 0x1f3e0e385978aa6 0x175a3e8c56f0b35 0x105c14947d38bc6 0x1b241e386d48fab) (w 0x177c2fc47d78d9a 0x16022efc4430756 0x102c149456d8ada 0x1f662e0828a8b03)))) (q (q (q (w 0x159e0a085670b19 0x110a2c6c5190a81 0xdf41dd47db8cae 0x1f7e03a800a8fbb) (w 0x1ba23f0c4cb09d9 0x1eac2d147df8fbe 0x1f9628c850e8fc7 0x174a3f3c455095d)) (q (w 0x1fa62fc85d38cb2 0x17b23f5c35b0f65 0x17862f087ed8caa 0x15143f7c48d0f65) (w 0x1fce152832a8fe3 0x1be23fac5190a79 0x17642bf47f78aaa 0x13c23fdc3190ff3))) (q (q (w 0x155c37c47fd8996 0x1cfc2d247ff8dde 0xc9402180788b4b 0x1f2c08c473f8656) (w 0x200e32685d69003 0xeea402c47908cd 0x13ca403c3db06ea 0x125a404c17502f2)) (q (w 0x202e27884ef059a 0x13ca330c6010cc1 0x18d2406c2cb059e 0x6e425846358ad6) (w 0x196430f480f835e 0x1966158832a8c3f 0x946129814504a1 0x16cc129c64d0c7d)))))) (q (q (q (q (q (w 0x204625b84ee8b67 0x58a409c17b03ad 0xabc015416382ee 0x1b2c0a9870c902b) (w 0x18f432a85a2902f 0x32c063800a9033 0x2076197832a9037 0x63c0e485a50441)) (q (w 0x19442ad45a583ce 0x5040018585103f 0x208e0c481911043 0x722412c6550c79) (w 0x19543074827831e 0x156c00148298c7a 0xb0c15c455b8aba 0x20ae013832a8abb))) (q (q (w 0x20b611285a10a69 0x1576196855d0651 0x1b9a2c9c6550b25 0xd34149482f831e) (w 0x15be2b785b69063 0x169a2dbc15308d1 0x11c25a456b8ad6 0xbbc1964833808a)) (q (w 0x10402184b4906b 0xd0c0e884e2906f 0x20ee26084ae9073 0x1f523f1c7e30441) (w 0x1f0c204483d8826 0x18f62c9863c907f 0x184a420c6370c49 0x79c12d456b8ad6)))) (q (q (q (w 0x210e32a86208c27 0xd3419548458b46 0x212627484d0908f 0x127c31f864d0c45) (w 0x15bc12c463f89fa 0x213624184ec9097 0x1882238c14b08e1 0x12940e285938b26)) (q (w 0x173e32885ce8c43 0x10223d8c40b0f61 0xa1c0b3484f85de 0x102c2068293054e) (w 0x1ba43e087bb0052 0x1bac21886ed086e 0x214e3d8832490a3 0x1ba43dd82ef10a2))) (q (q (w 0x1bac21886ed086e 0x1ba442987ba90a3 0x1bac21886ed086e 0x215623b853c90a7) (w 0xca442bc11f0f81 0x102c20682930696 0x1ba421886ed0f76 0x1be242cc6eb086e)) (q (w 0xd2c2c0485b8482 0xb943dd80290656 0x1ba421886ed10b2 0xcaa42ec6eb086e) (w 0x102c149834b054e 0x2174172828702ce 0x1ba442c87c10f76 0x1bac21886ed086e))))) (q (q (q (q (w 0x1134398862090bb 0x20240c7846d0dea 0x59c0b086d702f2 0xc7c1918287050a) (w 0x2174028807700e6 0x1bac21b86e90f82 0x216416a88510de6 0xa941eb8292863f)) (q (w 0xdf4310c3bf0776 0x1bb417882e50016 0x1bb2428c6b1086a 0x1ac4005843505e2) (w 0x214242cc0cd0192 0x214618f8859050e 0x10ec42cc2870d61 0x214442fc6e910bb))) (q (q (w 0x2186217885890a3 0xf74431c2a50779 0x219e1c9829290cb 0x1bba434c8650c42) (w 0x1ba2428c86110a2 0xe443ba885d0656 0x9401483bd077e 0x1dd618f88510042)) (q (w 0x217c0148021065a 0x217e1bd840890a3 0x1842430c4470775 0xab4196464d8c9a) (w 0x1ba41a587be90d7 0x21b620682928f7f 0x21be1928371054a 0x21ba438c03f0651)))) (q (q (q (w 0x21be37483710f7e 0xc9c439c2a50525 0x21d6204803f081a 0x2c064840d0c41) (w 0x1efa43ac40b10ea 0x21bc43a88778816 0x10bc21a86ef0dda 0x217437482870d62)) (q (w 0x1dd618f877510a2 0xedc428c2ad02cd 0x1dd418887bf07ae 0xa41dc485d863e) (w 0x1efc1eb885d004a 0xefa42ec311063e 0xa4a437c0250052 0x1e3c1dd8875872e))) (q (q (w 0x21bc41f48798612 0x10a421786ed0d62 0x217618f885d0dde 0x59a436c40b10d9) (w 0xc7c42e87af0eea 0x84014832690f7 0x217642e887b10fb 0x9401484470771)) (q (w 0x1ac437786ed107e 0x1ba421d842d0866 0xc9241fc31f10ba 0x1ba43df885d854a) (w 0x1ba403b87de90f7 0x21fe428832c8fbf 0x21fc01280290779 0x10d437486b10fbe))))))) (q (q (q (q (q (q (w 0xdd41eb86ed0866 0x20fc3ba831f06e2 0x1ebc43e816690ff 0x1dd418f86e90f7e) (w 0x103c376487d90fe 0x21f643e843310ff 0xca4196830910e5 0x1ac41be83710fbe)) (q (w 0x10b421786ed0dd2 0x20fc43e86ef0852 0x214418f483f863e 0xa4a428c0290eea) (w 0xdf41b8800b05da 0xa40b382ab10c2 0x59c155858090e7 0x1bb4439881b05da))) (q (q (w 0x10b421986b10dde 0xc7c42886e90876 0x1606014883f0eea 0xa4a428c2c50775) (w 0x1bbc37483d705ca 0x31c358842f0876 0xc7c1be83bf076e 0x11b2439c581107e)) (q (w 0xdd414982e708b6 0x5841df817906fe 0x10d437486b11036 0x1dd443986ed0866) (w 0x20fc021800b0b02 0x206c432487d863e 0x10d417b86ef0d62 0x20fc18f83f70852)))) (q (q (q (w 0x10bc3774881851a 0xedc06383dd0d62 0x2204376837d077e 0x2c2c0831f10fa) (w 0x1dd40b3883f0086 0xdd41eb83b890fb 0x1ba4377832b0f7e 0x21cc37684330852)) (q (w 0x21f42c0831f1036 0x21dc19548738016 0x10ec37786ed0dd2 0x21cc358842f086a) (w 0xcaa439c87d0b02 0x10ec37786e90f7e 0x21de43e8581085e 0xee2440c78f0655))) (q (q (w 0x10b41be86ef07ba 0x206c44086e905ee 0xa3414788770d62 0x20fc18f800b10e6) (w 0xeda439c87d0b02 0x1bbc1ee85810806 0x10cc376831f085a 0x10a43774877907e)) (q (w 0xcac178834b0dda 0x160441f88770dd2 0x1bb243bc87310fa 0x1ed6214842d0f6a) (w 0x11b4440c17902c1 0x59c1db837308b6 0xcac17987bf07ae 0x16043ba831f0622))))) (q (q (q (q (w 0x21cc3da86ef10fa 0xf5c1db4167907e 0x1bb4176829306e2 0x21dc2c0831f0866) (w 0x20fc43987b50dde 0xbb40b386e885db 0xbb63ce83bc82cf 0x160441f831f10de)) (q (w 0x16041958167004a 0x16923cec1670042 0x19b436b86f300b2 0x4b4142824105d6) (w 0x1bdc34382930df2 0xdec1f083dd07be 0x52c43783bd06e2 0x20fc3ba86c5063e))) (q (q (w 0x1ac40b380250b02 0x1bb421686ef0876 0x59e3ce86e90866 0x13b4278817d092d) (w 0xf5c1ee8292863f 0x160615783be892f 0x100c43045a58016 0x10dc37786ed0dd6)) (q (w 0x20523bac42d0866 0xa4c00583bd05a2 0xbc41b8837d0ef2 0xb1443a42d185ca) (w 0xb443bcc3bf0776 0x1dd437482e502ce 0xb46215879482cf 0xa4a3cac3ed0525)))) (q (q (q (w 0xb44375479d858a 0xc14434416782ce 0x10c421486eb0dde 0x1dd437481670dda) (w 0xb4608f86b082cf 0x20563768167086a 0x100c42b84970771 0x59c191881505ca)) (q (w 0x1ac41be87de8773 0x2056214842f0dda 0xee43dd86ef077e 0x59e0b383110646) (w 0x59e0b387750dd1 0x1bca1dcc4970779 0x63c36b4775896a 0xefc3c78866907f))) (q (q (w 0x59c37483250612 0x1bb420683b890af 0x215c21684330dde 0x1b121dcc16710a6) (w 0x47c1944853850e 0x10cc374816710af 0x218643f84350d62 0x7660ed814303b1)) (q (w 0x21e20edc44910c1 0x2186152830910ce 0x218419488150811 0x10bc35882af0f86) (w 0x1ba421486ed02ce 0x1eec1dc86ef085a 0xed4196416783b6 0x1ac440d87b500ea)))))) (q (q (q (q (q (w 0x1bbc21686e9085e 0x1ed407f840902ce 0x1bbc21786b11036 0x100c43d41db82ce) (w 0xa4c18882a5076e 0x76c20684970816 0xee622786f283b7 0x474358440b8de2)) (q (w 0x76c374843b081b 0x4740b341db82ce 0x1eee0bd824e8f6b 0x59e0b384350819) (w 0x119c206c56b0449 0x76c0b386ec902b 0x76e28a853c82cf 0x844127486188ee))) (q (q (w 0x15040c0849490df 0x1ed43e048738a7a 0xd2c3de416782ce 0x1f063db81c48f6b) (w 0x166a43bc3510649 0x207c2e0459b8c76 0xa4a2e0c28b0006 0x180431c463b86b6)) (q (w 0x207e1bd83ba8c73 0xddc43cc39b0a19 0x21f6177832490f7 0x220e24983e30a79) (w 0x221629e81810a81 0x19a2428c851077d 0xc14204488780aa 0x10e405381149113)))) (q (q (q (w 0x22360fb85129117 0x1102447c6550af5 0x1fb432d46578cae 0x224e2a983fb1123) (w 0x225616b82db0b81 0x225e16682c308e5 0x46244cc3df0775 0xc244dc2230f9a)) (q (w 0x5fc00ec01d0592 0x227624084f28063 0x1cac2f6c88f0bd9 0x1702447c0f507fe) (w 0x154a1b1c36b06c6 0xfa43ca436b8cbe 0x18ee1ab863a8cbf 0x1e5616c80e507fd))) (q (q (w 0x17c23adc75b0be5 0x12941fd86250c6e 0x45231bc2d90c4b 0x1d3429a489f81c6) (w 0x1f2a3a6c47907aa 0x228644580a70792 0x1cfa451c2ad077d 0x21c2452c32b0042)) (q (w 0x18043214871808e 0x1742453c5f309fa 0xc17085650b7a 0xb9c26384ac9153) (w 0x17fe31c85fe9157 0x88a31cc75d0229 0xce426d475d8f9a 0x1f2e3e581148f9b))))) (q (q (q (q (w 0x121423748ad816a 0xcd422248af82b6 0x22c61ea8440866b 0x179a459c0f50c71) (w 0x19861d585530cc2 0xa2a32dc65b0aa5 0xf0432b45c98b92 0x22de272853c916b)) (q (w 0x179a45cc0b50231 0x2d433045e78c02 0x97c2b786628cc3 0x195432d48bb8aa6) (w 0x16ae2df85aa8cab 0x22f62a982230cc6 0x1e245fc0a90482 0x9c1dd48c1826a))) (q (q (w 0xcbc19248c3876e 0xc92463c295118b 0xd44464c3290046 0x23362d582269197) (w 0x233e46182b7076d 0xeda468c3390885 0xae2469c2950782 0x21ca46ac3251192)) (q (w 0x3d445d48d787be 0x236e05a811491b3 0x118a46ec30d0525 0x178c1d448df88f2) (w 0x5dc2a245fb8bf6 0x143a470c48908de 0x56c23748e38452 0x7c428748e58912)))) (q (q (q (w 0x171414548e78a3a 0x23a619c87648b8b 0x11b423780290569 0x23b6158847491d7) (w 0x1d8e236876308e9 0x9742d8c6550b61 0x23be240853c8cab 0x97a478c0210655)) (q (w 0xb9c46a48f381ea 0x23de07a83fe91eb 0x14d22e3c5c70515 0x192c29747618ec2) (w 0x11a40b7847e8a5f 0xd1c18f416f88c6 0x23e60d684f08c97 0x10222f9c6010be5))) (q (q (w 0x16c412d4105820a 0x12b402482f68b63 0x200c3084601895e 0x154c44883fc8c23) (w 0x224614d83149007 0x13b247dc2ad076d 0xa5418c48fd8902 0x15c3fd811691ff)) (q (w 0x1d462aa87508ff7 0x1caa403c0bd100d 0x15643c2472b886a 0x1d9e2aa87668f0b) (w 0x2282215c42b0bbd 0x10bc3a745df885e 0x1d3e21d87fa885f 0xa3a6c5570e99)))))))) (q (q (q (q (q (q (q (w 0x159400145638ac6 0x157e2af80028acb 0x502001c5610005 0x161c0a045618b0a) (w 0x161e2c481408b0b 0xa2a0a0c58b0281 0x198c2a9428b8b86 0x15de2df85768aa7)) (q (w 0x157a2c4c6510c09 0x194c2c2455f8ca6 0xa2e329828a8b0b 0x161a2c5c6470c0d) (w 0x191c2e245878c8e 0xe31880028b7f 0x171a2b1c5f70ac5 0x16f42b245c38bee))) (q (q (w 0x16f618588488acb 0x223a2e2c43911b5 0x10e433045c7886a 0x51c0af81fc8bef) (w 0xe14159819b08ea 0x181604c800b04d2 0x2242303c30510cd 0x1fb42ea463185b2)) (q (w 0x194611587908c8f 0x224a329c3050651 0x264287466185b2 0x132c18f4663870a) (w 0x21262b1859e8ff7 0x1432447c2e511a9 0x3942e248918a32 0x21e61c988789127)))) (q (q (q (w 0x228628783950a25 0x236e18d87f9022d 0xc94480c04305f1 0x2b42b249038656) (w 0x241e08c89058166 0x1382484c51b11dd 0x1d6c3ca490b8c6a 0x243622685128eb7)) (q (w 0x67a305c5650c15 0xd84288490f8082 0xd84486491183ba 0x394445490d83ba) (w 0x24261f489089227 0x175a48ac4810fc1 0x246627e891784a6 0x185244ac36f1129))) (q (q (w 0xa6c23183fb0be6 0x176418d491b85b2 0x1415c832a923b 0x235417c891f8086) (w 0x248e04f83bc9243 0x187230dc5c30c35 0x182c22849258aca 0x127c42085e4924f)) (q (w 0xb6414d844f074e 0x1734151492986d2 0xd841dd42a38aca 0x24b614d84629257) (w 0xfea497c2530bdd 0x8c1df48a7914e 0x24ce23b84ec9263 0xa4a49ac0bf0775))))) (q (q (q (q (w 0x140a49bc423084a 0x159c3174939889a 0xa541b083b68acf 0x24c1c4462f87f6) (w 0x11b249dc3bd076e 0x13fa49ec2ab0906 0x4741dd493f889a 0xb1c16184ec9283)) (q (w 0x13c416684ee9287 0x251e05f83bc928b 0x14324a4c4550959 0x143a4a5c51f06e6) (w 0xbac256494d8a42 0xa541de494f8986 0x254e15583b692a3 0x120c428823508e5))) (q (q (w 0x24f441e49558556 0x11d4163846e927b 0x17ee2fd844092af 0x18024acc93308c5) (w 0x11544a4895b860a 0x257e15983bc92bb 0x1e624b0c943076d 0x88a4b1c2cb059e)) (q (w 0x258c4b0496583ba 0x7d428749618982 0x14142a745218a42 0xa6c1d349678c02) (w 0xa3c161893a92d3 0xa3c155893a92d7 0x25be04f892a92db 0x11624b8c3610a01)))) (q (q (q (w 0x13043cc86010906 0x106420a829292e7 0x32e065895e882b 0x11bc236802902c1) (w 0x8e41e085408833 0x1514116841892eb 0xeb24bbc46f11c2 0x12b21b6c36d015a)) (q (w 0x123414949798986 0xf8c1ec829292f7 0x25fe243846c92fb 0x260623682c511d5) (w 0xfae1f883eb0525 0x1cce1cb83090e65 0x25da4c1c867119d 0x91429f49778902))) (q (q (w 0x94c27e49858a4a 0x91c2a249878cba 0x262e0bd85449313 0x2636260848f09de) (w 0x256e260895b0959 0x1eca4c7c1ad03ad 0x18ec3cc4991858e 0x22561b288949327)) (q (w 0x144a4b4c36912d1 0x29408a49958702 0x26663d38626932f 0x14424cdc3090525) (w 0x25f24cec51d03ea 0x9f4213499f882e 0x153a4d0c5190a9e 0x198c28649a3899a)))))) (q (q (q (q (q (w 0x2696156846c8cc7 0x269e19282c511a9 0x66a4d4c2e70525 0x1dcc1de49ab8362) (w 0x148c4394773855e 0x26b24d7c293135b 0x173c17049b1851e 0x148c14942e18fb2)) (q (w 0x26d6153883c9367 0x14f24dbc4871079 0xf2432b49b98a92 0x26f62ff84e09377) (w 0x26fe14782a51275 0x25e24e0c0410651 0xa2c2e5497985ce 0x270e14784268517))) (q (q (w 0x5824e2c2d50651 0xc1443a49c78042 0x1d642f983fe9393 0x273616383249397) (w 0x273e1bf80c90775 0x1d124e8c51b0a19 0xc1c276474585ce 0x274e1a384810f5e)) (q (w 0x20c24eac2e70649 0xd3442e4831868e 0x275e1bf83ba90bb 0x21d247ac28d11e9) (w 0x5ec27949d992c6 0x13c40d9854e93b7 0x1ebc480832a93bb 0xa944814901855a)))) (q (q (q (w 0x2786243853c93bf 0x23b24f1c2951039 0xac423948ed82be 0xe441c449e582be) (w 0xef404988fa93cf 0xb3c3b149e9855a 0x14bc22249eb88da 0x122412685448a5f)) (q (w 0x25fe153897e93db 0xa4a4f7c2490511 0x91c29f49f18616 0xa4426849f38912) (w 0x17fe2ff84e293eb 0xcaa4fbc3430f0a 0xda41d449f98552 0x27f63a5894693f7))) (q (q (w 0xeda4ffc47909c5 0xeb2500c2a506fe 0x9722f0c3fb0bc2 0xa941db45b58b6a) (w 0xfb43d94a0386f6 0xb144b18902940b 0x26e42764a07851a 0x1ecc505c48d1413)) (q (w 0x283e2928540941b 0xa4a508c30d0a9d 0x284e184854f0736 0x283250ac7330a79) (w 0x16ac1124a0d888e 0x1f863f08292942f 0x1eca2b5c56b08c5 0xd3441e4a198696))))) (q (q (q (q (w 0xd0c4de87849437 0x28762298462937b 0x1d8a50fc0eb07f9 0x24c0054a2188aa) (w 0xabc1de4a23804a 0x289e1f083bc944b 0x23fe2e988ff0779 0x28a61de83910eed)) (q (w 0x1592515c581055e 0x158a076c0ed01e2 0x12fa516c0ef01e6 0x60c2a24a2f8602) (w 0x143200ec01d0062 0x1154018c3990722 0x28c61c883848307 0x22a2185c30b0961))) (q (q (w 0x29c4004a338072 0x28d618182f89003 0x143a51bc2cf0525 0x13c251cc1f50a3a) (w 0x10d408b4a3b8366 0x1e41944a3d81ca 0x25663b68958947f 0x290615780710655)) (q (w 0x290e06480cf0015 0x150a414c82909f9 0x8540ff45438a2a 0x13f440c8224948b) (w 0x14f42a285150472 0xedc51183bc9033 0x292600f800a948f 0x21d22cdc59b038d)))) (q (q (q (w 0x279c1de4a4b9112 0x10241c9899a949b 0x7f2527c2c31337 0x144c2868a51842a) (w 0x28d651a832a94a7 0xada176c2ed0655 0xefc1dd8a55858a 0x29661bd851294af)) (q (w 0xdec28682150a25 0x296c0fe851294b7 0x220423a4a5b86f6 0x28a41df488188da) (w 0x16041c883bc9453 0xd5433a42af855e 0x297e155888094bb 0x12b23f1c7e304b5))) (q (q (w 0x128a4d5c4b51356 0xb3c2394a618b26 0xeec4288a4a94c7 0x299615684749497) (w 0x293e1968a4f0651 0x225a533c2ab0525 0xab44404a698296 0x5540a7882094d7)) (q (w 0x153c1868426829f 0x80410a853e82ab 0x29be0e8866a94db 0xa82538c1e70a01) (w 0x11dc232428b8516 0xd7e184835e94e7 0x70a53ac8250a01 0x79c1104a778fa2))))))) (q (q (q (q (q (q (w 0x21ac17688a294f3 0x218c14942ed855a 0xb3c16383bc90c7 0x221410b824e94f7) (w 0x8c52a4a7d8a82 0x254252ac3bf0776 0x8c23a49518782 0xaac1de4a7f8042)) (q (w 0xa343c789de9503 0xe1e1c9838693bf 0x211a541c1530e2d 0xb1c19548478552) (w 0x2a1e240846e950b 0x1eca531c2a714c5 0x113c2504a89890e 0xa9c3d94a8b831e))) (q (q (w 0x2a3e16382b8951b 0x112e3da844b1361 0x13b2548c2c50571 0x13240a44a93891a) (w 0x1e441088269095e 0x198a54ac541110a 0x9a425a840312fa 0x2a5e28c850d0a1e)) (q (w 0x2a5c3c88a370a7d 0x143c2868099152a 0x9940fe4a958a32 0x153c18282130966) (w 0x9ec2a74265898e 0x1e4410881490992 0x2a52259c541110a 0x26413284b30062)))) (q (q (q (w 0x99628c850f0a1a 0x12ce25783070969 0x199a3a7c33d0e9d 0x19ba54ac05900ce) (w 0x19be54a86b300aa 0x72254ac29b0631 0x19c3af4a978b2e 0x1f3e0a987ce9533)) (q (w 0x1f32541ca830d99 0x212c2a947cd8ab2 0x2a6e03386b09097 0x23fc2fc4a9d8dd2) (w 0x2a7e1c9838891ff 0xe6c2944aa1880a 0x1bb2552c54f1547 0xac40154aa785b2))) (q (q (w 0xad64ab82b49553 0x11d2555c1230d35 0xa6c3754aad88aa 0xe4c1c24aaf8de2) (w 0x2ace26484ae9563 0x19fe35583d50cfd 0x2ad638a83d50d19 0x1d3255bc63b09e5)) (q (w 0x1304277474d8686 0x2aee16c83149573 0x93a55ec37f14ad 0x24742f84abf910a) (w 0xa4a48ec3fb052a 0x14642a7437586ea 0x1b3e22786ce9583 0xd8a42fc04310bd))))) (q (q (q (q (w 0x134216bc2db05ae 0x34216dc54f061a 0x2a1b1c3bb1186 0x1372268c06d00e2) (w 0xb0c40444dd88f2 0x2b0e248846f08da 0x13ba562c50708b1 0x9e42a74ac78902)) (q (w 0x5ec2a34ac98a4a 0x123c27684f30a92 0x2b3624789da9597 0xffa567c4c10a9d) (w 0xd741494ad185b2 0x1846308846295a7 0xada414c82908c5 0x2b561c4893b000e))) (q (q (w 0x99256bc97d1461 0x1262471c45511c6 0x14ee29d8181059e 0x1d2256cc18f0941) (w 0x66a56dc2cf058a 0x1ea40e34add8092 0x2b860f8894c95bf 0x7c628781f104c9)) (q (w 0x2b8e26184830525 0xca211ac2350779 0x1d4c21f4ae585de 0x10fe1e485511226) (w 0x1546227876f06d5 0x272a2f0c3690bc1 0xda450f476f81d6 0x2b9e16684989397)))) (q (q (q (w 0x2ba61e383cb0d1d 0x2ba434a83c90e3d 0x1c0c1ea868a8e3f 0x142404c820095d3) (w 0x2ba43844aeb842a 0xb1c46747098e3e 0x8cc528471f876e 0xdcc1dd850d0122)) (q (w 0x1512119c8a10062 0x1b1a528c3b7058e 0x1b1a574c6d30672 0x16c2b24aed80ce) (w 0x6dc2de4aef8b92 0x2a8604b8aa08b7b 0x2a4a47bc43511ed 0x10c44fd4af1869a))) (q (q (w 0x1e56219879493f7 0x25aa318c4330c61 0x10d43c3496b8596 0x25a621989688f0f) (w 0x281a1b6c43906d9 0x10e445c4a078596 0x23462ac88d09173 0x1dc2528c3e314a1)) (q (w 0x10cc31b47718aaa 0x223e146888e8c6f 0x26f2474c55911d1 0x10e440049bd8ab2) (w 0x14be2ab852e9003 0x246a483c439120d 0x1c06b491b886e 0xf8c4df40d581aa)))))) (q (q (q (q (q (w 0x234621688d081af 0x1982474c42d11d1 0xa344b946618866 0x178621885e092e7) (w 0xbe2494c4371251 0x24c2579c047080e 0x1c0834931803e 0x113c2324107800a)) (q (w 0x2bde1778a4e95eb 0xbda57cc29b08cd 0xadc1de4afb8606 0x2bfe093869a95fb) (w 0x1262580c12d0cd9 0xc62581c46f12ae 0x2b742564b058672 0x6b40cd4add895e))) (q (q (w 0x2c1e3f389490092 0x11d24e5c9cb0f2d 0xbcc2ae42b5856a 0xbc45274b09800a) (w 0x1c2c4fd87029617 0xb6420047038e3a 0x2c3616c84a48e3b 0x13a587c08f0211)) (q (w 0x2a8c4d1404f861e 0x125416689cc861f 0x2c4623c8530939b 0x412589c37b1185) (w 0xf2c4fd410585ea 0x2a944fa852885eb 0xe5c2a0452985b6 0xb2c2a249f58a46)))) (q (q (q (w 0x7443334b15859a 0xf2c054882c962f 0x79c111482d8482 0x91412381489633) (w 0x2c7650984f09637 0x1e1c58fc0e30d3d 0x164c56c4b21822e 0x29843c445938386)) (q (w 0x120420c4a61831e 0x13fc31e81c29647 0x2c9628c853e8c7b 0x2c9e37e82d90e15) (w 0x153a58fc0f5163d 0x21141104b298a72 0x171a422c15315b2 0x113c4224b2b85b2))) (q (q (w 0xe3430d484583ce 0xafc0b8847f05fe 0x11a4252850309fe 0x63c42281c308ca) (w 0x21043b687b7089e 0x8842d188250b4e 0x268a1c6c15303ce 0x29434545a38a72)) (q (w 0x54c40a461b816a 0x20562ab87da8d17 0x1a5a422c5570ec9 0x1b2234bc0eb01ea) (w 0x186e30d8683014e 0x29402a81530f35 0x1a1433586e10d5e 0x7143d483168d07))))) (q (q (q (q (w 0x29de53b85528d93 0x1cb2525c37b1495 0x1cb2596c2c7059e 0x1d52597c2c30596) (w 0x236a3aac8d100ce 0x2d411248db8876 0x2ace0cb8ab29663 0x502599c1e5044d)) (q (w 0x3420b6c16d041a 0x24002824b048a 0x2cd629287fe841b 0x46259bc0670f35) (w 0xda45384b3980ce 0xa6c16c872094e3 0x1bd259dc319062e 0x54c3904b3d8e62))) (q (q (w 0x1c860e387890da2 0xeea59fc1f70a21 0x16d41ff4b418122 0x3d402a81169687) (w 0x2d1e02a86b4968b 0x119219ac3d10669 0x1441954b4982a6 0x2d3603886589697)) (q (w 0x12824e2c0511389 0xbc45114b4f9082 0x2d46240853e9447 0x12c2408c4771021) (w 0x2d562618b5385ce 0xbae26182eb0961 0x2d5e28988a10709 0x1e525acc0b10ab5)))) (q (q (q (w 0x251441e47958bda 0x25c628a897096b7 0x2d7620e848d156d 0x20522d8c1e70b61) (w 0x9cc2b04b5f8672 0x1cd41af832896c3 0x2c462aa8b1086bf 0x119423482bf08fd)) (q (w 0x2d8e243854488ff 0x2d96278880d11b9 0x2d9e11f814d0441 0x11925acc0ab16b1) (w 0x63c4254b6988a6 0x2dae26582929097 0x21325b6c45504c9 0x145c27f4b6f912e))) (q (q (w 0x2dc6304814108a2 0x2dce030805b0ac5 0x13c20fec09903f9 0x186c35a4b758982) (w 0x2dde3f58b748d6b 0x13ca5b2c39716c9 0x1145274b7986a2 0x12c25bdc4b5106e)) (q (w 0x25ea5bec1ad036e 0x133e27884f3099e 0x133c1acc35915a5 0x9660c78258899f) (w 0x25ee10c82170a9d 0x24da05dc0bb0015 0x2b4e2c68b25059e 0x149424a82cf0a81))))))))) (q (q (q (q (q (q (q (q (w 0x11545704b7f930a 0x2e0e1ae884c9703 0xb6a2b3c567097d 0x2e0c49b42db8a4a) (w 0x121c1f88544970b 0x210c2524b878492 0x11fa5c4c44f0cb6 0x19c3c34b8b8c3a)) (q (w 0x26560fc8994971b 0x7ba4e2c9c50945 0x17120f7c0891092 0x16da3aec0b50eba) (w 0x142c13248498536 0x2e462498544971f 0x6cc5634b938526 0x2a743af41b98372))) (q (q (w 0xb3c1f94b958d62 0x2e5e2a0853f072e 0xd5424781d509e5 0x2bb657686ac9733) (w 0x1a0242dc85b0d0d 0x2e6e1cf861b0152 0x15025cec0a71671 0x198a5cfc5250496)) (q (w 0x131c5a94ba18a32 0x17cc1d183fc96a7 0x2e964d484ac9747 0x2bba5d3c1750831) (w 0xdbc1c582fd00c2 0x160c1fe83ff147a 0x154c32b87ed0582 0x2bbe072865b0fb6)))) (q (q (q (w 0x195c3ac8ba30c71 0x242e485857e9747 0x2ea637480590cd9 0x17fc4684bab838e) (w 0x156c31445ff8672 0x2ebe25b890a975b 0x2e8a3cac7951479 0x2b7c54a4ba381ea)) (q (w 0x16cc5384adf82a6 0x3ac34e45b38c26 0x5d427746138df6 0x2ece24085449763) (w 0xffa5dac56d1479 0x196c3ed87ed05fa 0x1c40af8aa8976f 0x422016c02d0182))) (q (q (w 0x1ca2084c005000e 0x16245b4482f905e 0x132413f8ac09553 0x92c28e854096d3) (w 0x2be60a98af89773 0x2eee12684890a7d 0x2ef60f383690a05 0x2e923d2c7a50d35)) (q (w 0x2e4a5d2c293098e 0x9ec0a44b939362 0x15945db85c8977f 0x2f0602d80610222) (w 0x7dc36b818f11b1 0x63c47941f783ba 0x23ce0d6814891b3 0x54c57a417d82fa))))) (q (q (q (q (w 0x1af45a286789787 0x2c5c35f4b458dc6 0x1b6403386ae962f 0x1b9653786e4978b) (w 0x1a8a537cb450e1d 0x2e3434046a39516 0x2d16344868d0d0a 0x1a2634483d50e01)) (q (w 0x2e525e3c3d50dcd 0x2f1c3424bc9813e 0x1a2419c86928d0b 0x1a4e21e84410886) (w 0x2f1e08b85ed15a1 0xfca5e5c2ef1355 0x2c942c680310926 0x2b762608adc979b))) (q (q (w 0x19fa5e7c8371611 0xef233fc685113e 0x3d43354bd193d6 0x46408a80550ce6) (w 0x2f5614883f497a7 0x1eba5e8c2ad17a1 0x2b9c47d896d1446 0xab44d289eb0ec6)) (q (w 0xce43ab47639606 0x288e15683bc8eaf 0xfd2581c1990969 0x2f5e1dd83bf058a) (w 0x1dda5ecc4790ec1 0x7340a04bdb855a 0x1a6407286dc97bb 0x20e623c883897bf)))) (q (q (q (w 0x27da5f0c02902c9 0x1cac34f49f783a2 0x1e0c0e2469f913e 0x227e1828af28f07) (w 0x2e6a027c1bb009d 0x10dc54a41bb8436 0x2aee2198aba952b 0x2cda579c429143d)) (q (w 0x10b419a4b378876 0x13762aa84dc866b 0xc3a41cc5551071 0x10dc5ce430f828e) (w 0x10e621c88ac886f 0x1d52218c4311675 0x10ec54c442d885a 0x1d560b389ca8877))) (q (q (w 0xcd2214c42915dd 0x10cc56843358aae 0x17fe2ac85fe8867 0x7da267c1d3099d) (w 0x8c52641f7886a 0x6c40a444359262 0x1aa435186a4915b 0x19f41e586648d47)) (q (w 0x1aa62ec8a948ccb 0x1b7a4e5c0551479 0x248a36dc6db078e 0x244450f4923852a) (w 0x24462d785eb04b6 0x29945e881790ec5 0x254c1494763934a 0x24ae1e0892a92a7)))))) (q (q (q (q (q (w 0x1b7434c89cb0cd5 0x163c0008156949b 0x81c0b585850b3a 0x236412e81c9034e) (w 0x1edc000c18f0f12 0x3d42bd857f0f56 0x5ae36d86e682af 0x69e34b8b1f0d6d)) (q (w 0x1aba2c2c0eb0865 0x1643c4458f949a 0x14441cc8bd68b3b 0xdfc4e781f90192) (w 0x20f41a783268d5f 0x1b41788409076a 0x1f5615287d48db7 0x10f406687090cad))) (q (q (w 0x1ba454e875691b3 0x19b445986ed0db6 0x1ac423c83d513ee 0x27c37886d70d0e) (w 0x2414188d901a6 0x1d5e1e386568db7 0x17ee20483610bf5 0x3143abc7570dd5)) (q (w 0x70445d46db8db6 0xa2c5e08805010a 0x11041e383cd07a2 0x19343c38b8d00c2) (w 0x19745db85f90ada 0x3d445985710eb2 0x1bc436b86b10dda 0x2c1246cc283050e)))) (q (q (q (w 0x1d6454e86e90bb6 0xef41b882950faa 0xf041e386eb0776 0x1b6c14388d90cae) (w 0x15d45d180b88db7 0x18402d88b10006 0x1d642fc856d0f0e 0x1f72001c8b30ae2)) (q (w 0xf543758687018a 0x1bb432b83c1078e 0x86c14386b10006 0xa0c00580830dae) (w 0x113c3ba40038db6 0xff4376837b0dee 0xa541b08463089a 0x1a1c06283bd0776))) (q (q (w 0xf041e383d50dd6 0x19742f9864d0cae 0x11437884790eb2 0x1baa022c0e1008e) (w 0x11e1e083c70776 0x2c04780970cae 0xe37a8003008a 0x27c062867f0d01)) (q (w 0x1a143958ab4808b 0x2e604f80c50d02 0x15b4022c41b0089 0xdcc28845758eb2) (w 0x1bb438e86e88cff 0xc37c46db8de6 0x195c49583fc8007 0x27c38ec7590be6))))) (q (q (q (q (w 0xb1441e47758c72 0x2bf23eec3bb077e 0xe461c4828f0722 0x1bca46cc0491381) (w 0x270637886f70aa2 0x27de36b88b30d61 0x11a526c0cd0171 0x195c1ea8a4d153e)) (q (w 0x243ac856d0eae 0xe4452b4a998506 0xb645e2831a8723 0x2b463fd8292953f) (w 0x2b444ef8a9f0db1 0x1d642ed86e30ef6 0x277c56846e3852a 0x198419780f50d66))) (q (q (w 0x29ba4efc7db0e3a 0x277c3528691025e 0xef41b086e315e6 0xf041ea8a4d008e) (w 0x17cc14382330cae 0x1d5c22b87590ada 0x8ce00182831532 0xbcc258877b11b1)) (q (w 0xef41b98943056e 0xf543758a4d008e 0x195c2b683c1078e 0x8cc00184c10eb2) (w 0x2b42119c2831532 0xef24efc9430ef6 0x1a1405c88070dc6 0x195c1e083d502d6)))) (q (q (q (w 0xc21e800b050e 0x2b4205cc7590ada 0x3d40058681100e 0x5ae3ed871d065e) (w 0x1a8c06f812f1025 0x12dc26684f3011a 0x29ec1648389168a 0xa3c4b589bf1286)) (q (w 0x2bcc143816b077a 0x1bac526804706c2 0x195c1e083c707aa 0x15b42f988430172) (w 0x8cc00187590cb6 0x273c005408d8506 0x195c1e083c70dd6 0xc3a046c08d0466))) (q (q (w 0x2e656e883b035e 0xc046828308b2 0xf94261864a82d7 0x3243578a570e96) (w 0x2c3ab837f139e 0xc21e808d02d6 0xc1c18f408d8466 0x5ae4818325051a)) (q (w 0x2b42119c2d51189 0xb7a164c291068e 0x1f641c885cf0622 0xf541e683d1149a) (w 0x15b400580330cae 0x129425082ff0eb2 0x63c227865b1086 0x1c3438980b90e1e))))))) (q (q (q (q (q (q (w 0xb7e36e800308b2 0x2ad41de880713bd 0xb7c06486570782 0x63c22784a1096e) (w 0x196c42180b90e1e 0x116436e870d0006 0xa0c04687570e26 0xe46097867285bf)) (q (w 0x1c3c0e580670f11 0xa943cc84f30df6 0xa1c56886b714f6 0x11c1de83730ef6) (w 0x195c1e083d5149a 0x1d642a9856d0fa2 0xb7c00187570dba 0x2b72046c283011a))) (q (q (w 0x2d6a0d7c83b035e 0x12dc4a142df8a9a 0x2b641b887d5056e 0x15d42278047077a) (w 0x1bc436b86f70de6 0x116405c865b1086 0x1bac14383c10006 0xa0c32b83d5078e)) (q (w 0x1140234003811a 0x1161e386eb07aa 0x11215bcaaf0dd1 0x1bac1bd83bb019a) (w 0x195c2b683c1078e 0x23400182830eb2 0x11641883248007 0xf540238a4d0dd5)))) (q (q (q (w 0x2a2c37b4047878e 0x23637986f10dae 0x128604a80970a25 0x1e622bac4c10961) (w 0x2c322e7cad114f6 0x197a325c6e9089e 0x266c43e468585ca 0xac422c46a385de)) (q (w 0x1417788351356 0x12c45be819a8d5f 0x1c3643287b28dc7 0x1c15783890b01) (w 0x10d600384348e1f 0x8da389c28d0f65 0x299428584730a76 0x147e28f867e8a77))) (q (q (w 0x188233fc0430655 0x1c761a287b506e6 0xdd643283750c41 0x1ecc310c3dd137d) (w 0x1dee179800a8eaf 0x23ea3eac9e90015 0x6ec35a480786e6 0x1ebc17987d48377)) (q (w 0x6c0b046b58ee6 0x120c23982d31012 0x1ebc18289009013 0x240615287b2918b) (w 0x275a4dfc0db0b19 0x1417c49cf818e 0x184e309825c93af 0x143a4efc11d14f5))))) (q (q (q (q (w 0x27a62a0888510de 0xe4c1cd88fb11ad 0xac441a4a4d87be 0x2a6626086009517) (w 0xef254fc85b0d89 0x1af2577c023003e 0x2bce35b86b30cc2 0x2bf60b380f507f9)) (q (w 0xd84395c72b0bda 0xf543b04b05813e 0x2a7c37c86870dde 0x1a2432b4b3b82ce) (w 0x1d62344c1670dfa 0x2d6e3d38b4582ce 0x23da5cdc1670cad 0xfea5cec7870bda))) (q (q (w 0x63c12c84a5121a 0x187c2f585af05b2 0x147447745af82ce 0x187e2f684328bd7) (w 0x24360b38153152d 0x1ff254bc4c50291 0x59c3ba47fd8612 0xc243fd4bc181ea)) (q (w 0xc145be87fc8ff7 0x262624789888ffb 0x1c7a579cafd15e5 0x1caa582ca7b160a) (w 0x11ac2864bc5813e 0x2942164bd18a7a 0x2f8e0b387da97af 0x2e6a5e8cbd1076d)))) (q (q (q (w 0xaac3d94be58782 0x1a925f3c11d077a 0x1a960b38661143e 0x273c1dd80cd14a5) (w 0x196c3f686a497d3 0xd8437686a582ce 0x11cc11a880897d7 0x1a7a5f6c4830556)) (q (w 0xd8435e83bb013e 0x1fb434b86a50866 0x59c3ac856d0cb6 0x129423081c88d3f) (w 0x21040c782d90636 0x17c437987d10bb2 0x19b450f80590bea 0x11860b386f10d36))) (q (q (w 0x115c230836117d1 0x9542108be7025a 0x1fde3fb86f497cf 0x1a5c5c6861f0de5) (w 0x1ba43768be70d62 0x59c2b8461f8842 0x2cee3ff8b3a8ae3 0x11dc59d8beb1269)) (q (w 0x1ffc184830d09da 0x2a7c45e86c49677 0x77404f8be782ce 0xe4c28f83bb126a) (w 0x1ffc1438b3b084e 0x27f43444b3b8dd2 0x1a2621289370556 0x1c6439488b10d21)))))) (q (q (q (q (q (w 0x59c3ac86610f4e 0x1c2c55a86568d23 0x1ffc34888b182ce 0x24dc15589fd0d23) (w 0x1ffc4a983610d12 0x187c59d8423084a 0x1a4609186908d13 0x115c5f483610dd2)) (q (w 0x187c12a8b3b0d12 0x1c642c286a08d13 0x1d643f687a70d26 0x16163ff81670cb6) (w 0x161449a83610d49 0x1c422c2c6e90ffe 0x1a9638a870b16be 0x187c0b386e90b0a))) (q (q (w 0x234439345858d12 0x1d6433087a70e32 0x254c1b087ff02ce 0x1c5637484250846) (w 0x24dc15589fd1161 0x1a2430f87ff0e2a 0x1a4a38ac585084a 0x1d643d381670246)) (q (w 0x1a440b387ff0dfa 0xd842c286890c3e 0x95438a845717d2 0x1bf43ba86b28b0b) (w 0x1a7c0b386970ffe 0x161430f86ed0ffe 0x2c9c47b86b88d13 0x2fb449b46918e32)))) (q (q (q (w 0x294c04885128d3f 0x11c3a047158776 0xd841dd8715013e 0xcbc34f845715e6) (w 0x15b434887db0cae 0x95432d87590fda 0x1a242c2861f0ffe 0xcec1c8404782ce)) (q (w 0x59c32b87db156a 0x11c37d870b0723 0x11e344861f0ffe 0x254c06284570e29) (w 0x1a4c57983610776 0x1d643f687a70d22 0x10940b382550cb6 0x161430f87ff0846))) (q (q (w 0x1bea062c0470d12 0x187c02380c50d4a 0xa1c52f404782ce 0x32c186894b0526) (w 0x264a062c95d08aa 0x1ce440240cb93be 0x1b1450f815306c2 0x1bc437c869b0dea)) (q (w 0x193432d87ed02ce 0x32c14381670cba 0x31420f841d0526 0x1eca2c2c6ef008e) (w 0x1ffc3fb841d0196 0xef2065c0470b0a 0x254c1558361178a 0x27c4fb45858d62))))) (q (q (q (q (w 0x1fb41fe83610776 0x59c34b82550cb6 0x120c582461f8196 0x1ac420e89930f66) (w 0x32c30f87ff0fee 0x161414940cb808e 0x257422a830d1296 0x187e26089448b0b)) (q (w 0x32e06584210ddd 0x1154186894b084d 0x32c376468992ba 0x234456886a68197) (w 0x1fb43d386e9143e 0x109c184865b0eb2 0x1ffc46783610726 0x270a348c167087a))) (q (q (w 0x1a443764693851a 0x10f402386890d26 0x2fc2e746918196 0xce41ea86f50d0e) (w 0x1f6c19786e90df2 0x108c21e87ff0cae 0x32c0238167018a 0x233436540c58d22)) (q (w 0x52c11a8603013e 0x255c46881dd077a 0x24dc388850f0556 0x161426085490df6) (w 0x1ac22c2c95d08aa 0x1afa2e7c799160a 0x173c5e086b30672 0x173e0b387db065e)))) (q (q (q (w 0x24dc2e783910df5 0x3142c2843d0ffe 0x31602380cb0d22 0x26fc287822b13d1) (w 0x1ecc2438a7b08ae 0x32e28c853d0b1a 0xef410b80bf049d 0x1f9428f846b02aa)) (q (w 0x14f42c682870f22 0x8ae4e78519110a 0x115c14387910a1d 0x163428c89cf0456) (w 0x11ac06d83bc8457 0x4e412487910fca 0x14f42c68bd106fe 0x314065822b0a32))) (q (q (w 0x92409c439184aa 0x233c287837f0f22 0x14642c6839108ae 0x31406586930456) (w 0xdfc328422b84aa 0x29ec22b871f0a1e 0x9541158937090e 0x31428c853d0b1a)) (q (w 0xe4628c88e28457 0x474376872b0d61 0x14f43d98a7b013e 0x203c14045858a32) (w 0x1a4c0aa8607042e 0x163428c82550b0a 0x1bd22c2c39306c2 0x1cac35c46518ab2)))))))) (q (q (q (q (q (q (q (w 0x19442e746918e16 0x47404f86910dda 0x108449b848d14f6 0xe4438f83610b0a) (w 0x146429e858d0456 0x18ec5f640c5818a 0xef401288808457 0x161622a82ab12ae)) (q (w 0x13044b389610525 0x1a46509831e8b9f 0x22d21eec3dd0f65 0x3141ee86ef0ffe) (w 0x1a243fd469f82ce 0x63c5a146a58d26 0x1c643508b2701d6 0x2d92350c16707be))) (q (q (w 0x1f9410982810366 0x55412a88fd08ae 0x109c18683090a32 0x31434f83df072e) (w 0x15bc2d786128d4f 0x16be0c786030bf2 0x184e0b386510881 0x1a9c30985af0de5)) (q (w 0x55413786a10782 0x1a7c1ef8519072e 0x3ac48845af818a 0x11060b384408d43) (w 0xf8c49b85af0dd9 0x1bba2d7c0c50d3e 0x16d450f46a787be 0x14441b0869b01d6)))) (q (q (q (w 0x203c0a481870426 0x14643cc848f0962 0x1a822dac16704de 0x184c2fc869b02ce) (w 0x14641e086a70b6a 0xc1437685b584de 0x5542138309061a 0xf7c2d78519072e)) (q (w 0xf8c49b80c50d3e 0x1ac2062c0c50d3e 0x1ba4379869b0eb6 0x125c4c143e382ce) (w 0x3944cb45af8ff6 0x1a5435586c10daa 0x16418d461382ce 0x1ba4379866d05b2))) (q (q (w 0x54c334469582ce 0x2434362469f8cee 0x1a9e54e86f10d43 0x165a355cb4106c5) (w 0x59c5e3459782ce 0xef41b0891c8d67 0x9b237dc1670776 0xe5c4674715833e)) (q (w 0x54c36947398726 0x31436b47418e46 0x161656d85848eb3 0x10b4468809f11fd) (w 0x2052216c1670672 0xf74115475b82ce 0x1972115c41d0f66 0x1f1c59c465d82ce))))) (q (q (q (q (w 0xf8c376477582ce 0x18bc34a47c7850a 0x169c2d485d90be6 0x16437d809f044a) (w 0x1bc433682d902a6 0x4b442d81670de6 0x1e5437945a98256 0x1ac4033862f8d36)) (q (w 0xf7437486ed0b52 0x1f1a115c6c50456 0x8ae3ac822b0fee 0x144c2d5809f12c9) (w 0x19841b085530ef2 0x1ffc1f145a982ce 0x1bb41158759050a 0xf8e14287588457))) (q (q (w 0x252c20f85850525 0x522344c4550d12 0x9e413d89930922 0x107420f85af0b9e) (w 0xcf402c859a8b5f 0x166e37a866d167a 0x1a1c35880a50ee9 0x166c09a812d10b6)) (q (w 0x1be437a815308f2 0x16bc37487f70de2 0x1b1411586890eb2 0x12f42c5862a8b37) (w 0x18d423287cd08a6 0x17e42fe81cd0e7a 0x1bd423c88d10bfe 0x109c17d86a502a6)))) (q (q (q (w 0x1a4c24d84f70e72 0x1bbc37c86f10dd2 0x166c11586890d8a 0x195c1e089528457) (w 0x1ba4379866106c2 0x12f6376858502ce 0xd840918bc90ef1 0x1bcc2d4866110b6)) (q (w 0x16160b386e908ae 0x2f5c21683e50d0d 0xa1437a86b1153a 0x9f421184250b9e) (w 0x24dc21086ef0dd2 0x108c21284bd0b0a 0x1b1437687ff0eb2 0x8ac49b84210dde))) (q (q (w 0x10b60b388028457 0x32a25ec4c10d21 0xf8c09c40cb87be 0xf8e11580cb0273) (w 0x1ce42c2cbbf02a9 0x1a4c11585190eb2 0x2f441c985848b17 0x1634442824b0b16)) (q (w 0x1d6406583e307ce 0x9b2065c22b0a32 0x2b0406884a90212 0x2e3c4df8a7d023a) (w 0x14f438f8a7b06fe 0x14643ac83df0f66 0x8ac06582650d12 0x22141f3813887c7)))))) (q (q (q (q (q (w 0x55413c827b0292 0x1d641f186930e72 0x8ac06586890a32 0x27a406d8a7a8197) (w 0x14f42438ad308ae 0x9b209cc51912fa 0x12a40a481f5021a 0x220c09c82650992)) (q (w 0x9f449b8519084a 0x109421184211342 0x32e3ac822b0196 0x32e06582830eb1) (w 0x32c467873915a9 0x4560b38114821b 0xe9a08cc1670231 0x59c222413982ce))) (q (q (w 0x45e0b381168457 0x1e12089c1670225 0x59c1ff43a782ce 0xff60b383fc87c7) (w 0x110a1fdc16707f5 0x59c1d543ff82ce 0xeb60b383ac8757 0x10021d4c1670751)) (q (w 0x59c18b440182ce 0xc660b38318862f 0xc6a18ac1670629 0x59c3af431b82ce) (w 0x11160b3879a8887 0x22f22c2c1671135 0x59c45f458b82ce 0x16a60b3876a8b37)))) (q (q (q (w 0x196a2a9c1670aa5 0x59c1b545af82ce 0x173e0b388a686d7 0x18e22ffc1671175) (w 0x59c4de463982ce 0x18960b386248caf 0x1dba32dc1670ec9 0x59c50f466182ce)) (q (w 0x15460b385508d13 0x14ba348c167130d 0x59c3a6452f82ce 0x1bee0b387708d4b) (w 0x1b2239cc167132d 0x59c59046c982ce 0x1a0e0b386828e7b 0x21123a6c1671685))) (q (q (w 0x59c425475982ce 0x1d960b38b888ebf 0x2e8a3b5c16714ed 0x59c3e7476f82ce) (w 0x1e160b38ade8ee3 0x2eda3cac1671729 0x59c32a479b82ce 0x1f1e0b389ba8cab)) (q (w 0x29ba2d8c1670b61 0x59c3c147cd82ce 0x1f3e0b38bd88f07 0x1d823edc16717a5) (w 0x59c001476182ce 0x1fee0b389c08007 0x1f2a36dc1670db5 0x59c45947cb82ce))))) (q (q (q (q (w 0x20560b38b389007 0x2d120b3c1670bf5 0x29c3e545fb976a 0x21163f58a0c8f97) (w 0x6ee30d81bb0d59 0xf7c1a88685134d 0x1a1614281368c37 0x1b0a3c8c2290f21)) (q (w 0x5ec0a446838d06 0x6dc29e85450a3a 0x212e5ae8a93091a 0x220e2628b7d09e1) (w 0xe4c2a0886f0a21 0x1eec27a486f8a36 0x226e3e483ac8f77 0x229e011801705a5))) (q (q (w 0x18ec3d9865f1095 0x17a2425c41d083e 0x22c61d68153142e 0x18021b1c00906c5) (w 0xff2459c35709ca 0x1c1245ac57b0fda 0xbe2218c2d90862 0xcac19482b906c6)) (q (w 0xd8e16a83fa8573 0x462338cb470ce1 0xb943d7470580ae 0x1b44be87d49177) (w 0x22f643587af0692 0x205221ac01f0869 0x248c18c48bf8b06 0xf3c1e985c891c7)))) (q (q (q (w 0x86610c824e879f 0xcaa1e9c3571229 0x17e41ff48ff80da 0x24560678a249223) (w 0x2baa48ec0670631 0x248e2a082370506 0x12523fcc7f90631 0x38c08b449594f6)) (q (w 0x286050856492a7 0x2596002800901a5 0x259e2bc85f90455 0x228a4c1c8150672) (w 0x133451d437d86fa 0x265e29188ee930f 0x22724d0c7e907fd 0x2be24ddc8fd036e))) (q (q (w 0xf1c32d49bd88ee 0x160c2a949bf8aae 0x17fa4e1c1131383 0x1fa418c49cf831e) (w 0x1f1a3f4c3390456 0xb1443e49df8ab2 0x27a643a82cb8596 0x74439d49f7882e)) (q (w 0x27f609586868e77 0xc6a094c1290d0d 0x28d41964a0d8fa6 0x140c4978400943f) (w 0xe00186f8944b 0x25a251ac44d0c6d 0x26ea3e9ca950fa6 0xda42164a3b86a2))))))) (q (q (q (q (q (q (w 0x29be44d811294bf 0x19b245fc8bf0bd1 0x3943d24a778266 0xda420047a581ea) (w 0x2ad64bd854094fb 0x246a569c5ed0801 0x2eb425f491b889e 0x2bae18282f695bf)) (q (w 0x6940448209029d 0x13f428184650076 0x19342008b0d093e 0x175c3f68843104a) (w 0x82616c844f0baa 0x1fe602b87f90e09 0xca4040803d009d 0x9241438136807b))) (q (q (w 0xc1442b813a809f 0x20c42468293084a 0x240a040c7f10a8a 0x280442e82a50ef6) (w 0x103c20f87b30c42 0x18863ff83510ee6 0x1d5e207884b0ead 0x133429e8b350291)) (q (w 0x2806578848d10af 0x132c579c97b0291 0x1d5c0bd8a010526 0x14e44ee86210102) (w 0x280414984cb09da 0x204418875702f6 0x6cc0a440818c42 0x13c42468b6a8eaf)))) (q (q (q (w 0x1884418808109e6 0xc94021800a8103 0xef404987730656 0x194437749dd876e) (w 0x2be43da89dc95f3 0x20457c890113bb 0x1fdc5268af88103 0xc744074901851e)) (q (w 0x153c0a483b7130e 0x2214260897b0726 0x240431085230a82 0x93c49a8288863b) (w 0x9ec1c983bb045e 0x22142a082170292 0x293648086210a46 0x1bcc37b838d0d89))) (q (q (w 0x2934040438d8de2 0x113c2b58b18949b 0x1bc437986f70d8a 0x2e7c03c82b88ad7) (w 0xa1441e8149041a 0x1b5c2a789a309ca 0x14f423b88850ad6 0x8bc04f85410472)) (q (w 0xeec1db88c3052a 0x115c4a58a4d0726 0x148c4cb8541063a 0xa3c14889010c42) (w 0x109409f40818102 0x2041ef83e712fa 0x2b245df854e827f 0x4fc1ee87fe8573))))) (q (q (q (q (w 0x2e7436b40818102 0x261c2a78ac504da 0x263c0eb81091076 0x10c08f86b100f2) (w 0x5ac24882d500a2 0x251427688770656 0x1ecc2108943109a 0x1fdc20786ed06a2)) (q (w 0x198c37b41098ffe 0x14b4231844f027f 0x17bc3b685e30272 0x1bc434d86890be2) (w 0x107421086f30df2 0xa9c22b82950dda 0x1ecc20f840f1206 0x1bac3fb87ff06a2))) (q (q (w 0x1bac1b4813e863b 0x107418e86ed08ae 0x107c2078903054e 0x1fdc3ff83510f66) (w 0x54c05a8444863b 0x1ac414186c500aa 0x1bac33686f1050a 0x1524040831d0dae)) (q (w 0xb1c5bc81cb054e 0x103c08484c11206 0x1ffc1a887b3083e 0x23640cf41098fee) (w 0x107c3d6852d835a 0x5ec579456b883a 0x13a441885230a8e 0x14b40ec81ad09d6)))) (q (q (q (w 0x286457c44e98212 0x188629187928a5b 0x13bc3d6c48f0571 0x18840ce88b71187) (w 0x14b427488310a46 0xbe446a419d8212 0x13cc46c84cb091a 0x422296c89d09e2)) (q (w 0xda43cb46218a7a 0x1944526c6eb1203 0xeb40098924958b 0x1db42f3846902de) (w 0x1894320864305ba 0x1c9c391844f09fa 0x2d3a009c7070e22 0x13f4414864109aa))) (q (q (w 0x4c37986f1089e 0x1bdc3108515158a 0x2c15d80830fea 0xa5446488d5151e) (w 0x14ac46c890305f2 0x14b457c841f030e 0x20408484e9033a 0x20e10b81488027)) (q (w 0x2a34481416f8a82 0x2be420f80130c43 0x204274819d0a5a 0x14e43c940138212) (w 0x274249814901be 0x229c00f8017173e 0x47c39f8137000e 0x4da04ec1090656)))))) (q (q (q (q (q (w 0xa1c127419d93de 0x50c0cb819d0256 0x66c1268684833b 0x1514292819d0292) (w 0x1ecc04e82c70a7a 0x107421088d90212 0x5ba04ecaf90026 0x286404e416f910a)) (q (w 0x5bc2a7409d95f2 0x23f447a419d8f26 0x124e57888310526 0x42424985230339) (w 0x4c04e84c10102 0x25ec3ab8a128027 0x16f4275854702f6 0x1bbc21f869a813b))) (q (q (w 0x92414386870d62 0x21e411c852b071a 0x1bac269893713ea 0x1b5c22b86ed0102) (w 0x265c19785231186 0xd1c1498523013a 0x22dc1a88109069a 0xd341a382930a46)) (q (w 0x3ac3f1409d8212 0x1b5c362869b02a6 0x8e415c81dd0452 0x27d44c6851104de) (w 0x116450989370726 0x1bc404e883b0982 0x1bb41498523132e 0x4c084834d068e)))) (q (q (q (w 0x132c2468920813b 0x2dd4278889d09e6 0x20e4c38082833b 0x8a60ce84e71651) (w 0x20c114885709d9 0x42404e8acd0102 0xae624689b88453 0x8a43d9843f95e2)) (q (w 0x139c2a242298212 0x20ec18282f889d3 0x23f446a8459123e 0x8a42c684e915e2) (w 0x424040809d033a 0x2644481409d8026 0x2be420f81090a8a 0x2d8c22c4229813a))) (q (q (w 0x8a426484af0f66 0x163404e8af90026 0x2e443d940138212 0x2be408480130292) (w 0x4e0848a0f013a 0x1bdc3788ac51161 0x1fd40548295054e 0x5fc0c0868705a6)) (q (w 0x4c11c8109049a 0x2be43d980810dd6 0x1445424181813a 0x169c3db81c70a7a) (w 0x1bc43988153044a 0x1bd400982390212 0x1b1404e8af90f66 0x92c34380a913c2))))) (q (q (q (q (w 0x1b140c081490a4a 0x20437580130212 0x2c6c04e8af90f66 0x4220c0c0130212) (w 0x2be42108013009e 0x1e8437b404f813a 0xff41b08a4d0453 0x15ec3ae87ed03ba)) (q (w 0x4ac358889301ca 0x1a6c02786c5049e 0x42404086eb0dda 0x27457c84210ca2) (w 0x50c0a380130472 0xb5453e40138302 0x2be450c8012809f 0x10fc41e4013813a))) (q (q (w 0x6062078af8813b 0x4e0848013013a 0x10fe3fb83ed15f1 0x1ffc1f8811f0279) (w 0x103c162828f0eee 0x4c21f8a070026 0xb4640082d0823f 0x235447e84cb10e9)) (q (w 0x204009811f0212 0x13a63e483a88213 0x42600987330211 0xb42275c7bd15f1) (w 0xc94194829500a2 0xf0404086eb0d0e 0x4c1f484eb07de 0x42457c811f0fee)))) (q (q (q (w 0x4e08f80131392 0x20623184d5093d 0x3ac07a8aff0d61 0xd541a98af88213) (w 0x2743ff411f8026 0x139c29e42d195f2 0x6740e98149166a 0x4c5cc811f05a2)) (q (w 0x20ea1f4c7ff15f2 0xc1422c82f90336 0x2b2446a858d123e 0x23bc1f48af112f6) (w 0x6740e98149166a 0x2be45cc811f05a2 0x2ad2168c7ff0026 0x13c40e98149166a))) (q (q (w 0x4c57c8b99023e 0x9b414443e98ffe 0x1cc4878b0f09ab 0x84401e83bb00da) (w 0x741c984e7048a 0xa4c29e8541173e 0x15342a481491206 0xfa426684cb0982)) (q (w 0xb44500809d126e 0x4c57c8b99023e 0x7cc136401d8ffe 0x243c0058a610dae) (w 0xb54203805100e2 0x281c022877711fe 0x153414986f3058a 0x72c25b84cb0982)))))))))) (q (q (q (q (q (w 0x2e641cb84cf0292 0x47c00e8b650ffe 0xa2201ecaf90026 0x2f8403981f3846e) (w 0x269c19283290766 0x2b242a789c90426 0xf457888fd12f6 0xe5c2678149166a)) (q (w 0x1ffc57c8b99003a 0xcaa00ec11f0026 0xf6278894300fe 0xa942a4831d0dad) (w 0xf4260841f1206 0x7420780130f66 0xb4600e8845023e 0x1bb437b85e10dd5))) (q (q (w 0x9b414181f50376 0xb5444f814905a2 0x15ac0ea807f0652 0xa5415282c716f2) (w 0x1334260854d1206 0x1ecc09a812d007a 0x7420f840f0026 0x2cfc55f411f823e)) (q (w 0x1bdc28c858d133a 0x1fb41fe8361158a 0x1fdc375888b0af6 0x2772168c6870dda) (w 0x107c149843f054a 0xc7608f801d083a 0x1fd444284871399 0x2b1416a86f70a32)))) (q (q (q (w 0x29c36b872b0b8e 0x39418e86eb05a2 0x4d409686870d62 0xa4c34d86ed087e) (w 0x107c210811f0fee 0x4c00e840f083a 0x2a444eb89a68027 0x1ba200ec90312fa)) (q (w 0x25642f2411f8026 0xa6c4948969096e 0x63c586431d889e 0x47c231860f1086) (w 0x7ac51243e9889e 0x62c56f436f86de 0x17cc219418b8326 0xdbc0c58b0d0c4e))) (q (q (w 0xd9431b419385b2 0x3dc2ad818b0fb2 0xa6414f819301f2 0x47c57c84d307d2) (w 0x3e4219418b889e 0xa7e07b836e8327 0x15942e4836507f5 0x5414c8193053e)) (q (w 0x19342f9846508c6 0x62c24f86230c4e 0xbec26584ed08ee 0x113c18e86eb12fa) (w 0xb643ff8af90782 0x3143314015823e 0x5437b85190062 0x563ff80130dda))))) (q (q (w 0x2643c882cf0a7d 0x14643f2850d107a 0x5244c2838c818b 0x14fc266823902f6) (w 0x134c29584ed09e6 0x1bc43798015018a 0x1ffc57c825508ae 0x20f41678a930a92)) (w 0x1ffc3798457002a 0xac6f115f2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,427444833521999235499864098696167518584846),(1,9150620989088540393569),(9,1695873),(10,70730646958655340616359995),(14,616564870211051010642616639692),(22,8523328107792261324935),(24,133605831155925),(30,8892393607403165786257),(34,1085484072322023622),(35,614091710363148335048851832891),(39,12766061192959392145434),(64,7343118680582060154419973536170054),(65,1085481872090669224),(70,13356532709133836042348),(78,1121528813065011407),(80,15089576277628300640262),(92,9150675064176684843194),(93,824242854582894726),(101,133605294268622),(106,963870386419859607),(107,9187568539678377894089),(118,1842004685268148230),(130,1058466323049701515),(131,837756402579759239),(132,123701165514779),(134,8486484177386846404808),(137,1288046537603203086),(138,157232243359766),(139,157232243359758),(140,157232243326990),(143,1056846),(148,10671497240),(156,1540279456911474758),(159,9003029041347177382002),(160,222104838832168),(167,3800263490556664102922),(170,9003020034147788226716),(171,5821333838919515698717910599196686),(177,126456253825191),(179,542278793643060787966204633110),(181,614091105900292572028834799814),(182,1819518574713471015),(183,1121530462130905260),(190,128105185681579),(192,16107921537),(193,1094503917571219669),(206,75264524583556574600618160),(211,981871590654828571),(215,1085496717980704954),(220,1121528813870096557),(221,963870386419859479),(236,16107577488),(237,136904768684149),(247,34456525915544701768908806),(248,9187577560622870315189),(249,6863017555619065610390),(251,73448995856134409284182047),(254,950361788171845811),(260,829454586886590367537233018959),(262,9187311814154826997899),(268,1103483625746530456),(276,136903291977842),(277,1585337444088873040),(281,113812741693515),(282,972895730301067431),(296,136351858475160),(297,3449203),(300,1414189110893436978),(306,1121529913650462902),(325,25995004526041467670028294),(337,30830486416546749686562822),(343,968391031765778567),(346,8523413693231168536710),(347,126458200178759),(348,1121528814272970953),(356,9150670554527864299720),(357,1058466323519627465),(360,4868318112023419635457421308321818),(363,27506272503543844001349638),(365,9187559541273404022956),(367,132505849536688),(368,32039633624114613744893962),(373,1085496717511073962),(374,1040449725315334286),(378,103367622207080622914215958),(389,1058460825156141226),(391,1117025764669620397),(394,1504246261309063238),(395,1504246261309063182),(396,1504246261309030414),(397,1504245711217672206),(399,9150670557827942711496),(410,1585333595798102089),(428,132505379938449),(431,8855446075510126411918),(433,190229135450194),(437,3473536),(438,12618090908207934595091),(442,8302003220902327795859),(446,8523382168583599734931),(451,133055269986450),(456,1121529913650503865),(467,1585329197751664657),(468,1540279456911474710),(469,1540279456911376406),(470,1540278906820018198),(476,128650578813027),(487,1837521980254421017),(489,1121528813870391501),(494,15101272279),(497,190221619118106),(501,136903761952921),(509,190221619183690),(510,190221619183642),(511,193522637217872),(512,1558295504352788506),(517,128658296430691),(518,1616823056242884630),(522,14698479773),(524,1044962122311057576),(532,4722884450159213928477),(533,38689205292383034577305622),(534,70374851756058),(535,38689205292379182997913622),(536,6774904233079173723743311811403790),(537,1558304301049831450),(538,1089990971020664967),(539,1288077327485624345),(540,3247018808627060531226),(541,70374046031894),(544,193522637217880),(545,70370824732686),(546,216193674915266574),(549,9187559539076864024783),(560,579425457376218529207339835451),(568,1044962122311188519),(575,891425031574052344718489354278),(585,75264524664632913168072911),(586,8855486620552029077654),(587,123709622509772),(592,133605830647955),(601,129207784546474),(606,9150670557278186832060),(616,113809252556943),(618,6936795524714917511322),(622,13577348635934797389872),(628,1292581477406097430),(655,133605092925618),(656,133605830910133),(660,74962330121231250302075052),(663,4464634540575601393744),(669,330794342172799683370721218246018749218966),(673,1121523865061097589),(680,4722884455657577693222),(681,3539072),(685,213856219643910),(686,8486466158039661658246),(687,216055242899462),(688,213308745809960),(689,222652312666118),(690,224851335921670),(691,4132561606655254822952),(692,3449143),(694,3514655),(695,3547451),(696,3383424),(698,132506923385002),(699,3547421),(700,3383583),(704,968389382498336903),(705,3547423),(706,2066283061724846407694),(707,218256548134952),(708,3187043),(709,576491542320398358),(710,136905506881720),(711,86446239720618525935665210),(713,32644945174211963858010150),(715,2482304),(717,4722911466257004249113),(718,11142315349115366932497),(720,3088695),(721,9187564044323275612333),(722,7933045821426375999626),(724,576527280542253112),(725,3547447),(727,3408000),(728,4722884429816101527578),(729,287236849089221411937397956634),(730,2776773570894702512550524205689771895099711547),(731,1612345298024710199),(735,218258695880776),(736,3099395317538511470598),(737,222656742391880),(738,1288077325875011610),(740,224306009833544),(743,4280162592939940921418),(745,3383631),(748,3481935),(749,3514703),(751,3579060201952221806617),(753,3449175),(755,3514711),(757,9187573055923462799541),(758,2842911),(761,3514715),(763,4722762847470307696671),(765,576510782163099662),(767,576493191252230170),(768,8707921672962785788108),(770,571996610502389208820623958154),(771,14161633480),(773,195164521971718),(774,3023207),(776,1508763056686776390),(777,708176662587380121594640662619),(781,75264524637605818181296335),(783,132506923376816),(784,70730683856647637419286732),(791,8633778838071020871694),(792,100949254004974105169363023),(794,3481969),(796,70370824765462),(797,132506252378321),(798,35063091961341453757923366),(799,35063092006408789468790858),(803,2842959),(805,109415387251655096578826282),(806,3449191),(808,16107184225),(809,114363102503054),(810,576493741612023834),(811,4169450602750334599185),(812,1040445877024571527),(813,70375254458448),(814,3440768),(815,136904298930380),(816,576510785049026589),(817,9003105606939157643476),(818,9150269686874108518416),(823,113260302041103),(824,963857191340261391),(831,936862535571259531),(833,569508639837213501854170169392),(836,1558295504352665629),(837,3837386676579871416342),(840,576524531696156754),(841,123159933690012),(842,12323478996810147258438),(843,711654509138894875),(847,1035927979517337616),(848,819725507838165006),(849,8670956116774760267930),(850,36574175471427282584936465),(851,8486430115495794442282),(852,15680196381248863199246),(853,65289927304997659861041304),(855,73148683042801838890008711),(857,3948013102772724645902),(858,8671010164919097753807),(868,2951834876849242325006),(871,8486321992267675230262),(877,12766200861180406939674),(881,8707921659766498533514),(882,1080966174814453809),(893,544999334170386520),(897,846824135148410040490903928854),(898,1288072926217814033),(900,1117015867252736089),(902,123709488226454),(903,8929206034605582499975),(905,1843405),(906,70729097265498519908860042),(910,8966131047950527881366),(911,8597218685024632193230),(912,91282533493058972573630478),(918,1094495120471548102),(919,1008885488952279089),(920,9664602161),(921,1777873),(922,113813011112078),(923,1612398074985767010),(924,1288059732078313497),(925,1360149212691685393),(926,10552519480646496935950),(927,7674777888648294695046),(928,1080990366620844071),(929,770202407363797126),(930,1058459725644046478),(931,3449209),(932,1094503917638443206),(933,119311441690777),(934,3357640720776872411162),(935,4169319983513908494353),(936,13872496542763753201752),(937,2892063),(938,12765664865746554413085),(940,66526963761232),(941,8120967248),(943,576519580202524722),(944,576527279736946744),(945,74962330121229603585056975),(946,4722884455657577725994),(947,36574286196931022469922886),(948,8855148803293056737310),(949,70371965747238),(950,3481959),(951,4722803382067118170143),(952,576517380843634702),(953,972895730972352647),(954,2914837795464362057750),(955,977397681265098894),(956,118211594518678),(957,1058459725509836934),(958,116562259992721),(959,954876934080757899),(960,1360143716006101034),(961,216195873938554894),(962,31133049948876931300982798),(963,1288079525166702606),(964,1360145915297792014),(965,1094477525801844870),(966,1013423728900579470),(967,118211527385238),(968,102266997989522),(969,16375980203),(970,113260301910038),(971,786522),(972,132506923630800),(973,576514084724908058),(974,119311240364231),(975,1121523864993988761),(976,136905506832562),(977,132506923581642),(978,103909955985435),(979,3514721),(980,2744623),(981,3416379),(982,9187577559523425853627),(983,1040449725382910154),(984,123709756678351),(985,1843400),(986,123709286916303),(987,3481903),(988,1396217593001721878),(989,596758434119136656263451410584),(991,123709286916174),(992,233649442471950),(993,120407194820742),(994,1292563332980850710),(995,70375254450201),(997,3247018808625449877529),(998,86446830160559466014179434),(999,4722911480553876947000),(1000,3547439),(1001,284757342233196325944519417870),(1002,8523368657784717525126),(1003,9150593984536427307062),(1004,213310893555784),(1005,10552519497144875606038),(1006,120410953367702),(1007,87420973473870),(1008,1085495067773894856),(1010,136905506963634),(1011,1094504467595583658),(1012,38689795628726339617996814),(1013,16175079633),(1014,3416411),(1015,136905372803297),(1016,1121528813467664568),(1017,968388282987126926),(1018,136905507012824),(1019,16644964481),(1020,2951834874649078054929),(1021,8929278100440655380518),(1022,132506923409581),(1023,16644833409),(1025,576510784042164246),(1026,13208413754460270542886),(1027,8966158070098450620623),(1028,72846304000435343800713398),(1029,9150670557827942449320),(1030,132505715417264),(1031,129206173802669),(1032,132502963200105),(1033,101716705247376),(1034,157235464626198),(1035,1035947773277192231),(1036,5050894460773731803735194545209366),(1037,118208171532426),(1038,113812742193233),(1039,1094495120471548054),(1040,1918659564040838266886),(1041,3947837442596651810822),(1042,3416435),(1043,1360145915297710094),(1045,936862532081139847),(1046,38690090808156164995727385),(1047,1117021362931564587),(1048,132505379938511),(1049,129207784136843),(1050,1058466322848465038),(1051,129207784038539),(1052,13577348635934461796369),(1053,132506923581610),(1054,1794248),(1055,12483125291),(1056,3481963),(1057,3416427),(1058,16712081633),(1059,1085481323139809415),(1060,13208332681419566997559),(1061,136905507086561),(1062,1085497268072218825),(1063,1058466323049865370),(1064,118211594494102),(1065,1302582),(1066,136905573990505),(1068,1499166),(1069,136349642858551),(1070,1085485721589465289),(1071,8966104026349072146571),(1072,136903694131305),(1073,7969961830324536705174),(1074,1013428127551529110),(1075,14161641672),(1076,1013428127551553686),(1077,1040449725315760270),(1078,15101288648),(1079,75264598361525118683119768),(1080,114363102093451),(1081,9187577558973267247304),(1083,1085491219147604166),(1084,16309305557),(1085,133605831172309),(1086,1058466322915647686),(1087,1843290),(1088,1040455772025569414),(1089,1085496716772851885),(1090,136905573990569),(1091,819734300642762767),(1092,120410617782426),(1093,1288077324264357913),(1094,1094498968359362743),(1095,8486488679886492393677),(1096,136905506963666),(1097,10551947485560401289245),(1098,34759974995184208725999622),(1099,127007620407462),(1100,1121520016703504534),(1101,1292580927314640918),(1102,1121528813870252208),(1104,133605831123122),(1105,1040449725517127830),(1106,7674777888648898789520),(1108,32039412254177976394006534),(1109,129207784562893),(1110,130304208887976),(1111,1085494518957400233),(1113,596758131924656327539518218446),(1114,157786026164250),(1116,1288077325875011598),(1117,8523382168583667310797),(1118,75264155635160452833616006),(1119,188571546017814),(1120,8301746486032659988614),(1122,8634116677871190278351),(1123,113813010128967),(1124,114363102478471),(1125,1085491219147604103),(1126,1950088878576943126),(1127,8486475169637500305608),(1128,193521630584911),(1129,118211593576519),(1131,75264635363109005894017224),(1132,114363102224523),(1133,2914918868503522131982),(1134,15906537672),(1135,13208413754460270772294),(1136,1121523315976634537),(1137,100953275899579284265820174),(1138,1121523315976364201),(1139,1121529913046130869),(1140,62128917250127),(1141,8560329705974331457736),(1142,1040455772629557383),(1143,1121530463808970968),(1144,936862535235461255),(1145,98967926169768),(1146,8671005660219488985293),(1147,1558295503815794719),(1148,1085497266528428203),(1149,1040450275608510671),(1150,1121528814205984976),(1151,936862535235281035),(1152,63228361760851),(1153,8634058125577939419334),(1154,1842020078430904330),(1155,15090724729618677481482),(1156,9187573055923462873301),(1157,10589007621191241433136),(1158,576517380843585550),(1160,226507986051152),(1161,10551947485558790660121),(1162,972895730905047175),(1163,3039567),(1164,1508769654561849426),(1165,284758551638698842684046065743),(1166,1504246261309030431),(1167,69521130771167260804972683),(1169,75263602214811197378969750),(1171,3911169165215450349574),(1173,118207567044691),(1174,13208337187768711700559),(1175,3039579),(1176,118211594018951),(1177,132506990542953),(1178,972895731106177177),(1179,1638557),(1180,1666456664415027250),(1181,8929206035155875692742),(1182,1085494518957695191),(1183,1666456664482406450),(1184,118761685926047),(1185,132506990485703),(1186,132506990485680),(1187,972895730300870809),(1188,1094504467595583690),(1189,133605831139541),(1190,133605830860978),(1191,1085496717980950733),(1192,118207567044679),(1193,1288061931101593614),(1194,8892371093253520957623),(1195,127008761258150),(1197,1085496717980942542),(1198,8966180598543021719758),(1199,1040450275608019079),(1200,1085496717242679497),(1201,132506923507913),(1202,963857191877664907),(1203,1292603468309790800),(1205,1089990971021205705),(1206,8929264583050610270409),(1207,118761684885527),(1208,1666466566462398514),(1209,73148904475794366233428169),(1210,136905572950073),(1211,1121528813870399704),(1212,1085496717980852429),(1213,15839207605),(1214,136903762043084),(1215,1121523315976560841),(1216,8560329705974532849870),(1217,38689795628726339617677334),(1218,136904768413877),(1219,132505111339181),(1220,1121528812863414441),(1221,1121523865061040297),(1222,1121528814138753193),(1223,97318256050320),(1225,1085496718383653076),(1226,1094498968963309715),(1227,1121528813870317781),(1228,2974049),(1229,986403230916870298),(1230,1121529911972421813),(1231,136903896277207),(1232,184176788381776),(1233,134156593365165),(1234,1044962122311327951),(1236,1058462474557808840),(1237,1058470170803519626),(1238,9187559539076260077768),(1239,9187559539076260004040),(1240,1121528264047395029),(1241,136905641001160),(1242,127008291545287),(1243,136904835915995),(1244,136905104359640),(1245,1121528813870252205),(1246,13208918152119904231479),(1247,66526963753040),(1248,2351232),(1249,576477796478664718),(1250,109415461452963107158966287),(1251,100066833784975),(1252,14564286664),(1253,1288079523287638033),(1255,576519580135342106),(1256,1121529913046376658),(1257,9187564043225576104141),(1258,1058460275534569670),(1260,132506923507916),(1261,1085495067505270953),(1263,62128917241881),(1264,1121530463137759433),(1265,113808983597127),(1266,1044962121035997319),(1267,1089990971155439762),(1268,1058466323519627468),(1269,9150666051479267909830),(1270,1121523315305160857),(1272,130306356682952),(1273,1121530463137489065),(1274,16711852216),(1275,129207314882767),(1276,936862535436583047),(1277,12618090910408166268950),(1278,15100796952),(1279,111225898316026437949849648),(1281,8966104026902922125513),(1282,16711950553),(1283,1085487371528036553),(1284,1121528813937426640),(1285,1121528812863619273),(1286,1544778107864006670),(1287,136903694680245),(1288,16376242364),(1289,129756399468732),(1290,136905574121681),(1291,1950089428668301334),(1292,15101206735),(1293,132505849700559),(1294,108211921663782136115421254),(1295,8634058125027579117706),(1296,74962367014719950362837190),(1297,1040450275608486038),(1299,1013428126947156118),(1300,968387732626915470),(1301,968387729405624455),(1302,1824007878944710662),(1303,1639371844329545772),(1304,981904030141407378),(1305,32039412254177976394047494),(1306,8375303744657547714602),(1307,128107668996300),(1308,1121529913046163637),(1309,9187564043226247192749),(1310,1288079523287638030),(1311,62871780481821228651331718),(1312,968388282986668167),(1313,118209782145162),(1314,1103514961828012178),(1315,972895730300936330),(1316,83022926962826),(1317,1094495120403939478),(1319,986402131404865678),(1320,1121514518809747640),(1321,8966135548799832473746),(1322,8486470663288824971407),(1323,8486470663288824971398),(1324,1094498968963571890),(1325,73450582456316567458594962),(1326,8892339564757392293904),(1327,576523980329639962),(1329,1040450824827379878),(1330,1040455773166624934),(1331,1040449725651321031),(1332,127007620407335),(1333,8523413693780991590534),(1334,75264561540079722029277330),(1335,26297162157915291007500302),(1336,111829918476942290041921591),(1337,1612416766616289318),(1338,1878064824006098994),(1339,15100780560),(1340,11437499272096421175334),(1341,128107534688406),(1342,12765664862997775466522),(1343,127008760782983),(1344,1040450275608436886),(1345,1035951071812124711),(1347,1121528813870399654),(1348,136904835916001),(1349,8671010166567827783815),(1350,127008694198471),(1352,1035947225669755014),(1353,1121528814205796553),(1354,12322888959833724805134),(1355,1085497818096238760),(1356,8892389113699881304268),(1357,10603847695),(1358,13825720335),(1359,136351656902713),(1360,16242073755),(1361,136355885498548),(1362,1117025764334076084),(1363,119853948723275),(1364,117581244339748101895807014),(1365,10671562780),(1366,1094503917571063974),(1367,126458199138375),(1368,119861130453138),(1369,129207784399021),(1371,1085495068646342832),(1372,132506923630768),(1373,12322906976431257542726),(1374,73450730012249808406995078),(1376,136905507045564),(1377,1085494518957547689),(1379,1121528814205984944),(1380,136905036882101),(1381,1121528812863619241),(1382,1121528812326559913),(1383,134156593750204),(1384,9150670554528199868616),(1385,1292583126337929242),(1386,4908912642396202648349303235002568),(1387,9187460452737296728210),(1388,1630362445917470779),(1389,1094503917571219657),(1390,1085496717980680364),(1392,133605830877365),(1393,8892398125847945208020),(1394,1058466322915647630),(1395,1117024664621293736),(1396,8855364996965891448886),(1397,119860593516682),(1398,927841589400092687),(1399,118761685377159),(1402,13208386729564038815782),(1403,1058466322848104590),(1404,16107962497),(1405,981899631557959818),(1406,1558295504352665631),(1407,15100796956),(1408,15100796944),(1409,1058470170803527819),(1411,8966180598543021457585),(1412,8671005660219421343883),(1413,986402128183541899),(1415,8043492070650799120522),(1416,13872496542763753201720),(1417,1094495120471548039),(1418,136903225057464),(1419,1080950781651591198),(1420,11437499272096421175318),(1421,136901614297260),(1422,1085497265991680176),(1423,981870484633411611),(1425,9187564043226314096808),(1426,136905507012792),(1429,3948013102774603735062),(1430,1094502817254269129),(1431,1094495120404390089),(1432,11437373169657520111647),(1433,11437247068317056942099),(1434,134705208270977),(1435,355810761391726614),(1438,16107307057),(1442,3506304),(1444,1612345848116297783),(1445,114363102445583),(1446,1040445877024596103),(1447,1914089222441812010),(1448,1121530463808970936),(1449,129206509478058),(1450,1085496716705767594),(1451,8966135553199758000274),(1452,1751930493697449994),(1453,2891904),(1456,14314948153214964662301),(1458,132505715474608),(1459,1396182408629731369),(1460,1121529913650028701),(1462,1121529913650503862),(1463,1085497268072161446),(1464,8195009592078595304595239553302568),(1465,222653185146895),(1466,132506923434160),(1467,132506923573424),(1469,8670987648569691422859),(1470,129206173704365),(1471,75264487744095128357609640),(1472,1094503917570941109),(1473,1085497268072161425),(1474,1085497268071800977),(1475,1121523314298642585),(1477,1010267275345448851108805279782),(1478,1288079526509109279),(1481,75264487744112721952964777),(1483,9187577550176100221080),(1485,8590729304),(1487,136903694655641),(1488,9187573047676253159636),(1490,1058470171474780360),(1491,8560329705972183736487),(1492,13825605647),(1493,1360200346827620390),(1495,10589498521797297569840),(1496,1085497268139008167),(1497,1121528813870317752),(1500,1121529912375025817),(1501,1121530463137374361),(1502,111829881506892948957519927),(1505,13208386729564038815799),(1509,8670987648569691291786),(1510,616567590146598210915469172888),(1511,8671005666816961405067),(1514,9150593986187239162008),(1517,8523373161384681005198),(1518,1819516375354712104),(1519,8043618171433854951451),(1520,126457193234599),(1521,8590729296),(1522,14563672161),(1523,9150404799263593086998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x144400485b51461 0x1bb4109819b08b2 0x153c14084b1095a 0x1094182883d0ffa) (w 0x276426087990a6e 0x1ffc12a801512c6 0x14dc3d6401595f2 0x31657c87ff09da)) (q (w 0x1ac40dd88bf0755 0x1bac08f8283050a 0xfac4be86eb0536 0x5436b80c50996) (w 0x2be43ff83c10de2 0x63c2c94015823e 0x28c4202826d0dae 0x5840028007033e))) (q (q (w 0xa4c16284730296 0x52410883970a22 0x2c940bd8b1b0106 0x2604226845b0a32) (w 0x12dc26586f312fa 0x23f44dd87990396 0x4c00a8481113a 0x18f200acaf90ffe)) (q (w 0x2ea2062c15303ce 0x1ccc00a418b8026 0x1a1c05486c4802b 0x6ac0d2825c8327) (w 0x5622380148357 0x244c12ec1350d0d 0xa064fd85e90b06 0x121c34382b70f95)))) (q (q (q (w 0xe7c3fb8013026a 0x1bdc3fa87b315f2 0x4cc34d80e50502 0xa0657c87f7002a) (w 0x17641d482d7062d 0x15fc14e82970bc6 0x15c08c87f90afa 0x1bd4140866d067a)) (q (w 0x1bc45c387b28503 0x2be419e80570fa6 0x9242c686f70dea 0x1b1400a80a70d0e) (w 0xa5e3fb8281016a 0xa5c14cc1350cd9 0x2be414080a70d0e 0x113423186f08503))) (q (q (w 0x16345d084d90722 0x1bcc37b80630632 0x2cac3aa82d70742 0x19342ec88f715fa) (w 0x15f42bf86d70fda 0x29c48982d10af6 0x107415d81350d0e 0x1bd43fb86510f66)) (q (w 0x394140839f07ee 0x5457c81330d36 0x28f41d088b480c7 0x108434d80e50e9e) (w 0xa04031866d00ae 0x45a031c6f515f2 0xff42fa858300ce 0x1804379428181ca))))) (q (q (q (q (w 0x4542bd87ed0866 0xa041b083bb013e 0xb1c072853d0a92 0x25b449d869b08b2) (w 0x107420f84210196 0x2be400a80130f66 0x1fdc03186eb07ee 0x18c328879680c7)) (q (w 0xa060098baa80c7 0xa5e0098ba90631 0x1cc40c38ba90389 0x20214ec0130962) (w 0xa7437982d9089e 0x175c3e888430c9a 0x152414b85dd0baa 0xa54163833d0a7a))) (q (q (w 0x1bdc49d86f10cda 0x1074065896d025a 0x2be400a80130f66 0x1bb403186b10dea) (w 0x2462040c7f70302 0xa7e1b48631089e 0xcf414e87a9052d 0x2184104429d8cda)) (q (w 0xa743798631053e 0x5400986f1056e 0x1bd4336833d0fee 0x20437586f706d2) (w 0x2162104c1810dda 0x24bc538429d80c6 0x145414286d70eaa 0x1084243869b0a7a)))) (q (q (q (w 0x1fdc32880150f66 0x1bb403186b115f2 0xa7e37b86c50302 0x2043758209053a) (w 0x1ecc2a489e08413 0xa7657c87f7002a 0xa0427e845f09bd 0x1f4441286330e62)) (q (w 0xa5c2ee85d50ba6 0xda4336833d0a2a 0x1cc426f4281896e 0x11dc14b85d30c66) (w 0x1bc415b82810a7a 0x1bdc10484b7053a 0x1bb43fb80150026 0xcf404086eb0302))) (q (q (w 0x1842104c6f50cda 0xadc5d08297089a 0x60400989b10de2 0x11dc37a866d067a) (w 0xa063fb80150fea 0x5410487f51512 0x4b40408af90fee 0x20657c80630d62)) (q (w 0xda418a864707f5 0x285c2ee42098536 0x1b1411c831502a6 0xa1c5288295013e) (w 0x824375893b14ae 0x1bb43fb84f70712 0x1ac4096866d067a 0xb5437a801500c6)))))) (q (q (q (q (q (w 0x1457c841d0f66 0x4c0c08aeb0012 0xa02040c45d0102 0x117404086f70196) (w 0x1ac409681810026 0x1baa040caf900c6 0x1fd4143896d053e 0x1ecc04086f1090e)) (q (w 0x18c35881810fee 0x582031c01515f2 0x11cc58a828702ee 0x1fe2040c2cd0586) (w 0x113c2e74181814e 0x15243dd420985b2 0xa5e4a086ea8503 0xa761b48361002a))) (q (q (w 0x294423482390819 0x1bc44678153089e 0x4c379845b12ee 0x27c1db829509ee) (w 0x14f214fc0150776 0xb4647782cf8e3e 0x1fc431d85390501 0xa062918525002a)) (q (w 0x152c4678a1311f9 0x258414f42d785a2 0x33400986c505ae 0xbda066c0150776) (w 0x1e443fe84b10012 0x5242608793050a 0x120428884570422 0x1fd428c850d091e)))) (q (q (q (w 0x5400986f70b1a 0x2a7c0c9868a853f 0x264c14384770d8a 0x1a5216bc7ff0256) (w 0x4c08483e30c8e 0xc5637982d90ffe 0x88c2d385d90d29 0x22343628a9f0326)) (q (w 0x144c0ee83150dae 0x4ac09682d708ae 0x1ecc42686f10536 0x107406586eb0c76) (w 0x4c1fb87ff00c6 0xfdc14e829f0dee 0x1b5a111c06306c2 0x4b418a82d7850a))) (q (q (w 0xa7c11187ff0982 0x18c1b083f7053a 0x1bc41438808862b 0xa4c18a82950536) (w 0x1ffc00a841d0c76 0xd841fb829d053e 0xa5c03182230996 0x1ffa111c361002a)) (q (w 0xa1c140429d90fe 0x4ac3d9848d0a7a 0x18c111829d002a 0x2cd44bd85468503) (w 0x544c54315802a 0x31218ec063091a 0x25dc0c786f1089e 0x1bdc00a845b0de6))))) (q (q (q (q (w 0x13fc48b8316818b 0x12c422682d506df 0x62c28a80c51076 0x5240d981ad0a9e) (w 0xd740e581e7063a 0x2a4c4a286c5065e 0x1fd437b86d7050e 0x20f42468315002a)) (q (w 0x88c14e82810dda 0x12344dc828500c6 0x88c14e86ed107a 0xae2111c063002a) (w 0x312140c7ff002a 0x5240d9854f0a2a 0x251436281cb063a 0x1fd41408315050e))) (q (q (w 0x54031883d091a 0xa0608086d70ffe 0xa0426086e30c3d 0x20f4204810101fe) (w 0x11341b740ff80c6 0x20ec28a81e70316 0xa140d6854f0dae 0x1b1418e81490366)) (q (w 0xc54143832f06ba 0x1bdc26087990c3e 0x18c41e848d0fea 0x3fc16a87ff002a) (w 0x72c0c586c88203 0x2a4c4a2832f06ba 0x1ffc41e86d7031e 0x1bcc07f82d500c6)))) (q (q (q (w 0x12344dc82850202 0x1ffc0318015107a 0x40600a853c81ff 0x20f20c5c5490ffe) (w 0x18c0c58281891a 0xa043ff418b8ffe 0xa762a5853c8503 0x1b140e58b7d0189)) (q (w 0x153c28a8287128a 0x1fd441e8403053a 0x31636b87ff002a 0x52441e898b1289) (w 0x1ffc18a8015018a 0x18c07f818b0502 0x250c50940c5850a 0x24ec2a580ff89da))) (q (q (w 0x1fd41c983830a7a 0x31403187ff002a 0xa0656a83828317 0xa042c680831581) (w 0x12041c982930612 0x4c0c5848d091e 0x3143ff8063002a 0x18c24688668107)) (q (w 0x76c31f418b8ffe 0x1fd437b82d9089e 0xe0a0edc7ff002a 0x265c23682930556) (w 0x1fd422d81db0de2 0x132c26086f30316 0x18c00a8083096e 0x31437687ff0446))))))) (q (q (q (q (q (q (w 0x130422d89768107 0x116c14384188317 0x2b1c240854502f6 0x20c14f84f70316) (w 0x18c00a87ff018a 0x2bac00280808503 0x6cc14084b11426 0x2b1c0bd8149035a)) (q (w 0x14942a2818b11fa 0x5400988ef0902 0x1ffc041829f09ee 0x2a62040c063018a) (w 0x62e00984ad060a 0x1bac28a88551235 0xb6422780cd0b9e 0x88c00a818b0de6))) (q (q (w 0x20422c86f10dda 0x1ffc041829f09ee 0x1baa066c063018a 0x1934231829b05a2) (w 0x127c23b85150c46 0xb6422781db0c7e 0x33425b84c10de6 0x20c14f80810de2)) (q (w 0x4c3ff80c50dda 0x2061118063002a 0x5403187ef1371 0x18ec27640838102) (w 0x18c0408083083a 0x31631d88fc8107 0x18c04087ef0105 0x261c24881d68107)))) (q (q (q (w 0x12dc2a784ed128a 0x4b4031844f093e 0xfec2f888410102 0x11c2066c22305b2) (w 0x64c1d68225052a 0x1bac14386c5153e 0x334378848312da 0x17d42f785ab0bc6)) (q (w 0x1bcc22d82d907f6 0x4c3d9844912e6 0x54031812b0446 0x20c37684f70102) (w 0x4c1cf88ea819b 0x2a6410486f283b7 0x88c009845d08b2 0x18c04084f7083e))) (q (q (w 0x82606685150dda 0x426040810905ad 0x9bc08485b305ad 0xa1c36285151426) (w 0x204031835b0dda 0x13940ed4109819a 0x116c10486f10212 0x18c040835b09ee)) (q (w 0x5431d8395052e 0x426066808100c6 0x76e2a4884d0f65 0x1bac0c98b1905ad) (w 0x13f432285ab1282 0x4241ca8a99089a 0x1b1454f81db0c76 0x4c10486f1050e))))) (q (q (q (q (w 0x107c00a812b0446 0x145403180810106 0x336040840f019a 0x10743768a350cc5) (w 0x20411181db081e 0x1bdc14286d7031e 0x18c3f58063019a 0x2c1c5bb41098102)) (q (w 0x292c02341db8982 0x1b5c0ed86f30212 0x4c142811d0236 0x1bdc00a80630102) (w 0x1bb2023c083019a 0x49c111840f08c2 0x1b5c0238081025a 0xa1c0c94083850a))) (q (q (w 0x118c30a85e7075a 0x32c22686eb0536 0x103c20f84771532 0x1bc4041841d1326) (w 0x4c06686f7008e 0x204031812b0446 0x1ecc2248972808f 0x25cc3174081881e)) (q (w 0x1ecc22487970196 0x11c3588013081e 0x19c03187ff087a 0x1ffc02386b10842) (w 0x1a1c098869a8107 0x1ffc08c8a3d014e 0x113449686f0819b 0x264c54c895d08ee)))) (q (q (q (w 0x107400984c10102 0x3342be864d083e 0x20c375840f0dda 0x11c35880630ffe) (w 0x103c21086ed0c5e 0x19c3ff80470d62 0x2a4a040c0470d62 0x11c54d4083899a)) (q (w 0x42624684f2819b 0x105c2098a0b0525 0x46e040801500c6 0x27c05a878f0dd5) (w 0x11c35881530eea 0x4b60408b150472 0x13ba0c0c29b0301 0x76e0408063091a))) (q (q (w 0x8bc5508a4509a9 0x541de83b70126 0x29a459b42098a96 0x1ac409680b50de2) (w 0x604378412d808e 0x924116868708e6 0x824375812d0d8a 0x76c0e5817b131e)) (q (w 0x19b458a853d0a92 0x46c197835d0586 0x1ac4149848d0fea 0x18c00a84170826) (w 0x45a08dc081008e 0x263422d412d81c2 0x60624787f511c2 0x4342a2896b13b5)))))) (q (q (q (q (q (w 0x4360c0848f0fea 0x176418b84310dd9 0x6ec19781190afe 0x15240bd824d09ea) (w 0x3344c688850a8a 0x11c3588989091e 0x20408d810d0302 0x4e009801500c6)) (q (w 0x43637680e50d35 0x5ee1b4893b0dd5 0x5ba080c1010101 0xf8c2a782d5101e) (w 0x15ec37987ed0982 0x24dc08681170d66 0x18c00a8101091a 0x11c35880cd0102))) (q (q (w 0x1bca080c11b0dda 0xa4c08687fd0d66 0x1ac40668063126e 0x148c08d86ed008e) (w 0x20408085250292 0x5ec2e740478026 0x250c5be844d05aa 0x1bb400a8ab90316)) (q (w 0x152429185150236 0x1bdc00985250292 0x11c24681010a32 0x24ea009c0630102) (w 0x173c1b486eb01fe 0x544bb86f1089e 0x152c2a485230a2a 0x18c023848d0dee)))) (q (q (q (w 0x204080851908b6 0x1bb400986f305b2 0x2b4c3c340138236 0x265c062401581ea) (w 0x4e009811e808f 0x1ba441889bb0291 0x23bc4cb81810a4a 0x206266814880c7)) (q (w 0x522062ca09091e 0x24d2066ca09091e 0x148c2a0824f0726 0x247c17482870526) (w 0x1f3207fc0750652 0x15b43db858f0f12 0x1445a2836b04da 0x12e17484170096))) (q (q (w 0x148c149893710e2 0x4c0ff85a30a82 0x20ec0da81d30396 0x13c40d68ac108b2) (w 0x314066898701fe 0x406504848d091e 0x21c414182010095 0x4c2918293126e)) (q (w 0x15408b404b9582 0x12c2d18540821b 0x6d40e981cb0202 0x6b456084591076) (w 0x261c00580ff09e2 0x123424780c5019a 0xc1451f404b9412 0x148c149828701ff))))) (q (q (q (q (w 0x406004848d0a9e 0x1c8437087710d85 0x148c32982928237 0x1edc08d80510a9e) (w 0x72c246801306d6 0x28240e9804b0202 0x261c56084591076 0x31427880cd035a)) (q (w 0xa1407f82928203 0x24080854f0a46 0x74c504848d0096 0x314066898709e2) (w 0x3fe18288c88097 0x12342a785230526 0x3344c3804b1412 0x2c3c38a404b818a))) (q (q (w 0x6743bc8285041a 0x130427381550726 0x27449b87b30996 0x51c504848d1592) (w 0x14942a082170422 0x210c046409d8096 0x130425b80130b5e 0x14942a0897b013a)) (q (w 0x1ecc0aa408d8096 0x20f4046886f126e 0x2e7c2a08217048a 0x1234247804b0a4a) (w 0x4c221404b9412 0x12a04ec051011b 0x2f8c377404b80c6 0x316197801300c7)))) (q (q (q (w 0x2f8a025c04b06a2 0x130450940cd865e 0x12b418186008203 0x13fc129865c8237) (w 0x55602586e8823f 0x5be47582c308d9 0x2d120bdc63506d5 0x179c1d6418b8bce)) (q (w 0x2d142b68116836b 0x29d42d741db80ce 0x83607287388413 0x13ca10bc5d906d5) (w 0x11ac29e4223890a 0x14f410c8544845f 0x936420836a8433 0x20f2140c3eb0b19))) (q (q (w 0xd0c1ff42978e6a 0x2640ff429d8ab2 0x7fe27d84008133 0x2ada14fc14705b5) (w 0xae63d9841d0906 0x602161c39707e5 0x5142608aa50e66 0x116c22c84850f32)) (q (w 0xb5e039832a85a3 0xe4c20280970709 0xc563998b6485b7 0x170218ec3050649) (w 0x23dc043838b0072 0x3c2f9879b0d12 0x18e45a2856d022e 0x2f8c5cd82c101c6)))))))) (q (q (q (q (q (q (q (w 0xdbe46f86f086bb 0xe0e1e183c50b91 0xcce19b83330b91 0x272219bc5590fd1) (w 0xb16194832b058a 0x1f400b80dd005d 0xb4c239832b02ee 0xfb424382a70a8a)) (q (w 0x1f600985ae805f 0x154a06ec24d0949 0x1334405424d919a 0x79c2ff438d8286) (w 0xe864ec81548723 0x124a1d5c0130ed5 0x4c5f243c38986 0xfb64e0878687d3))) (q (q (w 0x1541a1890b022d 0x10c61778b7a881b 0x1cd221fc0a51005 0x30405d444785de) (w 0x112623c868a8177 0x14fc291879d0a89 0x1186033831a88bf 0x22e2238c0550889)) (q (w 0x47a248c0b51136 0x2a4c0ec411f889e 0xc0c18541b7836e 0x124e0bd84e28617) (w 0xe22267c0131689 0xe564f38541072a 0x254a26ac09f0885 0x2a7431744d99382)))) (q (q (q (w 0x45a26fc6e90d62 0xc620abc0f502ae 0x14745a844e3867a 0xfbc2a244e5848a) (w 0x18ec1f943ef8492 0x2ecc44e8399101a 0xc0c19544e796a2 0x111435c4303865a)) (q (w 0x23c2222c71b0e5e 0x19c20b2c16517c2 0x19b2275c0550cca 0x47c37b44f586a6) (w 0x47e00986f30de2 0x20f2296c3c70ea1 0xf1c2204537851e 0xc444be804a8a73))) (q (q (w 0x153603888468a8f 0xba2b5c8ff0e7d 0x4c001402f8696 0x13ae08784ea8007) (w 0x260a2b5c0050ad5 0xd5401e457b8ab2 0x14ee29d88a2807b 0x10322c7c01317cd)) (q (w 0x15543e7440d83a2 0x164e00987fa8aab 0x22ca122c24516fd 0x4c3ca45a386a2) (w 0x14ee156853a8b4f 0x7da2d9c0130d4d 0x156420641f78026 0x10a62ab8428881b))))) (q (q (q (q (w 0x522000c0f50001 0x2b022acc27b04f2 0x1df452045b5861a 0x145ed8a468b7b) (w 0x29ac5328a7f055a 0x1cd44f883288b83 0x1726354836a8b8f 0x173e01f80431335)) (q (w 0x45a2eac56d099d 0x13b21fec3fd0bda 0x130c08d84f102fa 0x294365411b8966) (w 0x2ec4237417d8d1a 0x2f7c08b4485890a 0x7ec28945d78e7a 0xcec5f145e186fe))) (q (q (w 0x89410281ee8bcb 0x90435241ef844e 0x1b0434086bf0cce 0x17b635c86bb0d5a) (w 0x1e0a2f7c967022d 0x2d6a2f8c4b1030e 0xa6c09c45f58026 0xe1e1c384088273)) (q (w 0x12c2307c7b110f9 0x1040e88119175e 0x1df400586b10cda 0x14457787df065e) (w 0x1bd4009832d064a 0x27c1db837f06e6 0x1e82308c6e9077a 0x1ac230ac37f03f2)))) (q (q (q (w 0x10fe3438013087e 0x113432e864d08d1 0x26ac311c15308d3 0x10fc06383bf052a) (w 0x10fe36b80090026 0x189625688ad0969 0x1f82313c35111b1 0xea2317c3970e66)) (q (w 0xce4374463786c2 0xe5c4d6463d8dea 0x7c628e81f0872f 0x2543d0463f8c4a) (w 0x183446f4641812e 0x19fc42e460d89ba 0x1e12321c2a51062 0x1be2322c05903a2))) (q (q (w 0x4c37a86f113fe 0xdac2ec831a8c8f 0x194e16c83168ca3 0x1b7407286970d31) (w 0x13344264663963e 0x19c628c88848ccb 0x1bc232ac18f0ca9 0x5222aac6f50aaa)) (q (w 0x10dc343467f8ce2 0x210424f44378dd2 0x1bb437982d906d6 0x122c3a446818026) (w 0x25b2245c295056e 0x10c3ea4685892e 0x1a263b987af0656 0xca44d882a51351)))))) (q (q (q (q (q (w 0xc440aa86b50656 0x1a360038abc8d17 0x1a560c6805f1219 0x127a057c0af1665) (w 0xf0a180c2fd0602 0x20c408443c38522 0x115425041098526 0xdcc1ed83ba8d2f)) (q (w 0x2b6c52389568d33 0x46a352c4550556 0x1b3c368411b929e 0x1aa60c787808d4f) (w 0x154a359c41713b1 0x4c22046b58026 0x1a1c2fa83d50d87 0x112364c6f90beb))) (q (q (w 0xab43a583db05ce 0xf9c16446cb9446 0x1ba4365874b07ca 0x2f4061800a8d97) (w 0x1b4622685b68d9f 0x144370c0131219 0xd443d786f10652 0x23e2371c575030e)) (q (w 0x3241ba819b0986 0x2c37186c50506 0xd4446585750c4e 0x193436886c486eb) (w 0x66c2ca8283095a 0x13c40e581ad038a 0x4c10b4575830e 0x19344de84f28c4f)))) (q (q (q (w 0xcbc3b8865d0396 0x189c27183190dea 0x213a271c29b0026 0x1ba43ef838101fa) (w 0x13ce40d8a4a81fb 0x1b460098aaf0ca1 0x271c149848b0ca1 0x115415a887b132a)) (q (w 0x102416a84f30da2 0x2c3e183811112 0x144009806f00d6 0x29fc03d406b8622) (w 0xc44028806b0da2 0x1a8203dc2d501fa 0x12d44d581870506 0x11d437880510026))) (q (q (w 0xe0400580210046 0x115441b807b0812 0xc6419d879680f7 0x1ec5578b450bb6) (w 0xfdc00980510242 0x1ae07e806b0cda 0x24c43e1885f09e5 0x19b2035c06b06f6)) (q (w 0x1ac065407b89c6 0x1ec42940fd80ee 0x1bc3ef80fd0dd6 0x2ab4378800700a2) (w 0x652037c0210046 0x28b407a807b8b22 0x1dc44e181a301e6 0xa0c36b40fd921a))))) (q (q (q (q (w 0x3f408986c501ea 0x44e00985530b06 0x1b1414183ed0dad 0x14408980b50243) (w 0x1ac400680130936 0x1bc437586ed00de 0x44e0108023155a 0x1bb400980a501f9)) (q (w 0x126c02881210d0e 0x1ac4378800d0026 0x7c51386ed00de 0x840118aad0226) (w 0x486065811281fb 0x3d400a82330bdd 0x27544ec86f48467 0x652245c32f0686))) (q (q (w 0x1f440e481c70346 0x3cc51686030b22 0x54c24585ef0456 0x8cc36b82830d8a) (w 0x1bbc09080710cda 0x24c41e0836101fa 0x1443768113077a 0x7c00680130936)) (q (w 0x2ab403786b10de2 0x21f207ec0210046 0x4c30786ef019a 0x44e2ea8116819b) (w 0x48607e80230199 0x44a119c37b1261 0x44e03786b100a2 0xe0c1718a0d0271)))) (q (q (q (w 0xcc42e4448b8ba2 0x1b5c07680f10916 0x4c24886c50506 0x4641d1844081db) (w 0x17742e985830bf2 0xd8420482d50636 0x14408980e101da 0x1ac400680130936)) (q (w 0x1bc437583f700de 0x3f411982b70dd2 0x4840108023155a 0x3b616a86d0801b) (w 0x44e11980510812 0x4e6009818b0271 0x1b141418411020d 0xd8408980e10872))) (q (q (w 0x1bac35886f10272 0x287209cc6ef0466 0xb4c3ec84770b12 0xcbc17e82c110da) (w 0x236c32685d9152a 0x464070857d0afe 0xd841d1838b0226 0x5c24d84f700a2)) (q (w 0x1bbc37886eb0d62 0xadc00681390782 0x3f409086e90466 0x840118aad00de) (w 0x104426c869a802f 0x124436282830dae 0xadc00686ef002e 0x1ac400980510242))))))) (q (q (q (q (q (q (w 0x3f411986eb00de 0x360108023155a 0x1b1414184d90dad 0x14406682950922) (w 0x1a6c03586b10026 0x10c20483610836 0x176417e8a94802f 0x254c46d857f05c6)) (q (w 0x2cc2b285d101c6 0xfdc0718a6f015a 0x1b12037c69b0d62 0x1b5c14180b38922) (w 0x5c37482b700de 0xcc021840906c2 0x1ac358849b00a2 0x5e20d845d073e))) (q (q (w 0x213c20480ed0dd1 0x14400b800b0702 0x5e22e839f001a 0x1b5c037c01309b1) (w 0x33634d86b100a2 0x5c01f800b0206 0x5e035800d0836 0x77405a814b0499)) (q (w 0x213c28986c5056a 0x2c1c08697132a 0x5c3788455106e 0x1ac40068013073e) (w 0x1a5c525401780d6 0x20dc52c800b0122 0x5c375800d08aa 0x14426a8a4a81db)))) (q (q (q (w 0x1bac03586b10026 0x27dc52a406b802e 0xfc005808f103e 0x1bac1bd800d00d6) (w 0x1ac200bc0ed002e 0x2c063806b813a 0xfd2076c09f001a 0x1bec37a40fd8c2a)) (q (w 0x3f444c83750df2 0x26c288839d0a2a 0x27405286c503f2 0xeec1e086f10d0e) (w 0x29541df8323054a 0x34005837f01da 0x8743b688048137 0x1bd42aa89c306d6))) (q (q (w 0x1bbc00186cb0d8a 0x26c1f383e10df2 0x1bb4009805101ea 0xa541dd83c10de2) (w 0x3b452a8311077e 0x1b5c006800b06fe 0x1db42db409b802e 0x4c001836b0d8a)) (q (w 0x3f436240038de2 0xc1f383d9087e 0xdfc37886ed0dde 0xa1c54f40038016) (w 0xf841ba86f90aaa 0x26ac22680031132 0xf0400b809b0d62 0xc8c15282950776))))) (q (q (q (q (w 0xdfc0768a55077e 0x1b12001c00d0016 0xc14185e10c46 0xdfc07683bf052a) (w 0x1bc400680130016 0x1bc400984688007 0x1b140018153106e 0x5ec26e409b8de2)) (q (w 0x1be41ba86f5167a 0x12dc378801307be 0x1be41cb88dc81db 0x2cf430882950c1a) (w 0xc4437883750dea 0x184207ec0ed096e 0x3b407e885d054a 0xa5404d40ed8622))) (q (q (w 0xf0436b86110506 0x2cf4206865701ea 0x19b400b86ed0dea 0x12dc07686ef0982) (w 0xfc41b84b1089a 0x3403c87430086 0x15d2021c3110d62 0xa543788b550986)) (q (w 0x14441dd83990526 0x23c1df82a5012a 0x1be204dc00b012e 0x26c37a87670c82) (w 0xf0414a83210646 0xeec1df844d0a2a 0x25c04784a10a22 0x1b40058003012a)))) (q (q (q (w 0x1bc400680510086 0x2b1c0ba8b228007 0xd4459e4043950e 0x11e45e1408f86a6) (w 0x163432f8b96812f 0xa4a04dc5190502 0x1e62076c18315b6 0xb643a640fd8202)) (q (w 0xf244cc822a8227 0xb540c786ef094a 0xcb436b832f06a6 0x11340098283169a) (w 0x1c4158815f08ea 0x1bba016c02d0d0e 0x7dc5ab412184ba 0xb9437984570dda))) (q (q (w 0x1964464829305ce 0x1ac4038877d13f2 0x21ec3764139850e 0xb422b88a103ee) (w 0x5d614386b10de6 0xa3c57b8415020d 0x177c4f1842e82f7 0x4c34383c9014e)) (q (w 0x4cc377812f0d62 0x1b5c37680f500e2 0xd74377418b8d62 0x1bb43588013026a) (w 0x29c40142338d36 0x62c119824d8d0e 0x4e40ba817b0dda 0x1ac403886eb0026)))))) (q (q (q (q (q (w 0x4e614186d7050e 0x8cc35880130499 0x1d9437841758dda 0x1bcc16a802d031e) (w 0x41c0ba8af7070e 0xa1c03886eb0026 0xa0c09c86f70dae 0xa3c20a818a805b)) (q (w 0xb414182870dd6 0x1bcc0c78764805b 0xa4c37882d505ce 0x1df44fc86591192) (w 0x1b5c09c86f7005a 0x2c00980710506 0xcb423b8736805b 0x2cf425b82d509de))) (q (q (w 0x1e2456c87650396 0x41e009818f089e 0x4e61b480f50801 0x26ac0bac6ed05aa) (w 0x1bac08386f30d5e 0x1bdc33680550dae 0x2d142f9845d08b2 0xdac420876d0f6e)) (q (w 0xbbc0ba41078026 0x110a0bac6d71356 0x1bbc231865b074a 0x13c443b8477065e) (w 0x2cf425b82d509de 0x1e2456c87650396 0x5d4379818f089e 0x1db442081070046)))) (q (q (q (w 0x2d141b585f30f6e 0x1bac00986f708b2 0x19b402a82830dae 0x8e22e82870d62) (w 0x2324465832f00c5 0x21ec17c40638026 0x12dc2788831068e 0x2cf403182d50946)) (q (w 0x1edc42087890396 0x1bcc22b818f06d6 0x15414186d70026 0x18e14386b10cda) (w 0x4c17783ed0dd9 0x19b402a82830dae 0x117403182870d62 0x2cf42f841078046))) (q (q (w 0x293c41885c701c2 0x23241f686ed02f6 0x8c031800d020e 0xa0c36b801308ba) (w 0xa1c358866d00aa 0x1bb40708386801b 0x15b400983ed022e 0x19b402a8013168a)) (q (w 0x115436b82870d62 0x1bc4158815f08ea 0xa0c005802d001a 0x1bb41b480148047) (w 0x1bdc01182d505de 0xa0c36b86eb08aa 0xa1c358866d00aa 0x1bc4158815f08ea))))) (q (q (q (q (w 0x56005802d001a 0x1bb4166812d1335 0x1eac16a80011192 0x16bc06e856d0f6e) (w 0x63c27b8b4506d6 0x113400a86f308b6 0x57c15889e508ea 0x1b5c02a800d0de2)) (q (w 0x86c14382830d62 0xb4336800b0026 0x19ec02a86be8003 0x84c50883ea801b) (w 0x3fa00acb9f042a 0x804140858d0e66 0x26aa00ac007002a 0xc2407f402385ce))) (q (q (w 0xa0c00a8236805b 0xa4a00ac2490182 0x37c58a8541073a 0x3040b2830307d6) (w 0x5640af80210492 0x5600a801b0052 0xa4a00dc48113c9 0x2794243802d0826)) (q (w 0x257c29d870e8043 0xa60af80051486 0xb600280070001 0x6e00d80210052) (w 0x8601683df1229 0x204c11b8bcd14d9 0x6dc452801f03ae 0xaa424688470a9a)))) (q (q (q (w 0xa0c00382930212 0x115c4478021002a 0x14dc00d88c905de 0xb600f882a8053) (w 0x72014c2870051 0x281c1f982910742 0x5401483110096 0x4f200ac0210036)) (q (w 0x28ac52083e700ee 0x8400a8915019e 0xd1c4be8914802b 0x1c0028001002a) (w 0x19b41a1865a802b 0x33c15783c10b7a 0x437a86ef122a 0x840098007000a))) (q (q (w 0x20c40b54015802a 0x19b41d386f48037 0x33c2c0401d8dde 0xbcc46c84b08043) (w 0x18e5f083bc8053 0x1b9c394882f0225 0x22041da8a528183 0x37e02c8652819f)) (q (w 0x272207fc3030525 0xc9434488c515b6 0x201a083c0cb055a 0x32c08388310e66) (w 0xb9c441819a820f 0x228a084c34716aa 0x1d4005837f018e 0x3fa03bcbdb00ee))))))))) (q (q (q (q (q (q (q (q (w 0x8bc1db40ff855a 0x4b62f983fa8227 0x271209ec4311795 0x5661b584431082) (w 0x102416a89a1062d 0x45c2bc891082cb 0x8920b2c16501c2 0x187c08041758482)) (q (w 0x66e4a28b1c8317 0x23a419c83a50631 0x28605083ce836f 0x27520c5c18b16e9) (w 0x3ac34d4201868a 0x78c1b38502845f 0x18a4315855b0b7e 0x5c426b84bf0ace))) (q (q (w 0xafc01c80110352 0x1f4457a81c90ed6 0x20941b5876d0aa6 0x113c06e82ff0b5e) (w 0x72614786428353 0x2aea0f1c2ad0d11 0x103c0834217842e 0x8de54487f48467)) (q (w 0x15e02b88e30e09 0x1bda120caad0ded 0x99437b424d8b6a 0x99652c86f684bb) (w 0x1882115c5570455 0x2a43814281881e 0x154222428f8d1e 0x1b345418675016a)))) (q (q (q (w 0x1cb40b580ca8523 0xabe1a8832882d7 0x2a9215ac5130ded 0x13ec15a42d389ee) (w 0x11ba171c361089a 0x1b9434142e5974e 0xbf64ae86f685f3 0x9d62c385b904e9)) (q (w 0x283a18bc97d1725 0xcf4322431992fa 0xc8634686f68637 0xa02191c0b50119) (w 0x17ac0a44281883e 0x4c0ed43459376 0xd9e009849283b7 0x1bda1b7c36f0de9))) (q (q (w 0x11540f843758fce 0xdee1bd86f683e3 0x1bda0fac1f50ded 0x143c37b43878a3a) (w 0xe5e28686f68717 0x1bda1ccc5110ded 0x1e2c37b439d88aa 0xe8e27b845a873f)) (q (w 0x1bda1d3c5070ded 0x141437b43cf8a16 0xe2627b838887c3 0x14ca1f9c5190ded) (w 0x4c29a43f58026 0x102600985308803 0x1bda1b9c3730ded 0xde437b437786ee))))) (q (q (q (q (w 0xe061c086f686f3 0x1bda1bfc37f0ded 0x4c270440d8a12 0x10fe00984da882b) (w 0x1bda1ffc01307fd 0x7ec37b44418a36 0x7e60fc86f683f7 0x10aa221c4f708b1)) (q (w 0x4c5cd442b8026 0x1166009858a88ab 0x10ba22dc0130b35 0x4c2fb442f8026) (w 0x11a627b893a88c7 0x1bda245c9090ded 0x1d2437b448d9296 0x124e00985708923))) (q (q (w 0x1972251c0130b51 0x4c1b544b58026 0x12fe00985fe86d7 0x1bda26ac8790ded) (w 0x4c31c44d99142 0x13864a486f689b7 0x1bda271c4f712d9 0xc437b44ef9442)) (q (w 0x13ce50186f68063 0x1bda06bc4f701ad 0x296c37b41838306 0x1416009865a89f7) (w 0x2a8a283ca390ded 0x4c330450989ee 0x143600985508a17 0x1bda287c0130d21)))) (q (q (q (w 0x2c4c37b45118fca 0x14660098be28a27 0x1bda187c4f7061d 0x253437b451b9582) (w 0x14c6009882c8a3b 0x1bda294c4f70a51 0x294c37b4533933a 0x14de59786f68a6b)) (q (w 0x1bda29dca4b0ded 0x2cb437b45218a42 0x1546009875e8a9b 0x1bda2a9c58d0ded) (w 0x2e0437b4555960e 0x159e57086f68aaf 0x1bda2b8c8e70ded 0x4c3b7457596da))) (q (q (w 0x15fe00987708af3 0x1e6a21dc0130875 0x4c3e345818026 0x7de0fb86f68b0f) (w 0x1d8a2c4c0130b61 0x4c3b0458b89ee 0x164e27b85928b1b 0x1bda2cdc9950ded)) (q (w 0x13dc05c451f8a3e 0x16a600988028173 0x10d20b3c01302cd 0x13dc387443589ee) (w 0x16c638e86f68b5f 0x1bda250c4a10ded 0x2da437b40cb8196 0x10b6009842c8b6b)))))) (q (q (q (q (q (w 0x1bda2dcc01314bd 0x1fd437b45bf9122 0x174642586f68b93 0xe422cbc0130b2d) (w 0x4c2fd43918026 0x37600980dc8ba7 0xb421aec01306b9 0x4c29c42d189ee)) (q (w 0x139627286f68a73 0x47a1cac4f70729 0x4c104411f89ee 0x17764e886f68413) (w 0x1bda2efc0130bdd 0x13dc34245eb8cfe 0x17c600989ce8bdf 0x1bda1f6c01307d9))) (q (q (w 0x178437b45f78ce2 0x17ee31f86f68bc3 0x1bda2ffc0130d29 0x1a9437b4107820e) (w 0x26e04d86f68c1b 0x1bda307c0130ca9 0x1dc37b40ed81da 0x5e00b86f680ef)) (q (w 0x1bda2f2c0130bc9 0x207c37b40cf819e 0x185634c86f68c23 0x1bda04cc4f70131) (w 0x4c0ac40038006 0x596009816482b3 0x85a0d4c0130351 0x8cc37b40138026)))) (q (q (q (w 0x8ce11b86f6842f 0x1bda11bc4f7051d 0xd1437b416b82d6 0xd165dc86f6851f) (w 0x1bb20f8c1f10ded 0x1f227bc6f10c96 0x1794374461f8fda 0x188619783fe8bcb)) (q (w 0x188e1b5844f169d 0x1afc35c87690829 0x96410782088c53 0x83e35a856f03c2) (w 0x91212cc47915e9 0x14440e4245828a 0x1b140f3811e8c57 0x1bcc5e186c48c73))) (q (q (w 0x79c2f8463f8de2 0x190e1468bd48c83 0x2a7a322c8e90da5 0x178c25a464b8256) (w 0xe62329c9fb0ca3 0x7741cc4095812a 0x19563d986ee8733 0x121624284190906)) (q (w 0x1bac22a83c70df1 0xfcc32dc1070caf 0x6cc16f4485890a 0x133432ec51b05bf) (w 0x153429b84ec8cc3 0x1ba419d866c8a9b 0x11dc37783c70a5e 0xf1c22a452f89da))))) (q (q (q (q (w 0x1be433dc6ef0ce3 0xdaa341c40f0cff 0x1a0c37546858eda 0x1974266883d0a9a) (w 0xb7c4d1454d899a 0x14641978a928cbb 0x72c02c857e8d07 0xd6433a819b00b3)) (q (w 0x55434187170106 0x197441e854b0826 0x1bba0cdc4cd081e 0x103c0cd83c10d86) (w 0x23f20cdc4930bf2 0x103c266819b018a 0x66c16f830e8337 0x9fc187419b8a9a))) (q (q (w 0x51c13d82d285bf 0x15360a18b228a97 0x1baa041c083126d 0x4c318829508d2) (w 0x176438587190e2e 0x110c4ad836b0a32 0x108c13f84cd0a36 0x2bea009c1550622)) (q (w 0x2dbc5be8161000a 0x2b1c2a689370746 0xc44041832f0026 0x66c0a1821b02aa) (w 0x108413f84cd0a36 0x11542f182368027 0x25f41f586eb096a 0x108421280130782)))) (q (q (q (w 0x9fc0cd84cd0a36 0x20e35486f08027 0x15fa0b0c01305bd 0xa940b5423780aa) (w 0xcbc1e086eb0196 0x24dc28c84550a72 0x108424985f90dde 0x1be4009819b02c2)) (q (w 0x31442640138026 0x13342108013126e 0x1bbc2f2866c8027 0x5ae5a486f0818b) (w 0x13b423b84b50c9a 0x11341ba80c51062 0xb7e3428464818b 0x74c47980c51075))) (q (q (w 0x50c0a380130316 0x9fc0b084210846 0xc441d04013899a 0x137a062c7fd1532) (w 0x13b20a3c311050a 0x11dc0a381550e66 0x31437686d70c7e 0x110c00984cd0436)) (q (w 0x3160cd84b50c9a 0x314266854b0dad 0x153c28a8638818b 0x16240c3826f1076) (w 0x86c37680eb0722 0x314221819b099a 0x1532062c0130d36 0x153c1878515127e))))))) (q (q (q (q (q (q (w 0x146432a40eb899a 0x58611786ec828f 0x25140a3c32f028d 0x79c07581b3130e) (w 0x94c06284cd0436 0xd6c34940eb896a 0x23f40dc83a301fa 0x3f6266854d0902)) (q (w 0x3f42a580eb0dad 0x66c266821b018a 0xcbc28c40c58026 0x1bbc075c4cd09e2) (w 0x1bb429780c081fb 0x112060c2550dd2 0x74c060848508d6 0x1bac27683050ffa))) (q (q (w 0x146c184831f020e 0xe6c21380c50d26 0x3f40d9819b0a9e 0x58410d8013099a) (w 0xc7a060c0130336 0x9ec3498a130cb6 0x66c26686d70dde 0x3f606080c50026)) (q (w 0x9ec0d980eb0dbd 0x133406080fd0a36 0x51c27840c1818a 0x4c0cd86930366) (w 0x30428a89a3099a 0x174415c838c8183 0x22a2075c0c50182 0x63402681e500a6)))) (q (q (q (w 0x96c1f1857f00b2 0x19b404187810216 0x1bb434d81610de2 0x1f442bb856f0fda) (w 0x4c0cd86b500fa 0x13607581d30396 0x30402686650f65 0x136060841d0c76)) (q (w 0x1d1c029c9330811 0x9ec2a78515096a 0x107431d804d0dae 0x432026c0c1099a) (w 0x19b435880e50baa 0x13442d81350256 0x4c0cd86ed0d36 0x1be406080c50ba2))) (q (q (w 0x13606280c10ba2 0x12d43a380530df1 0x153c1cd863b0a2a 0x1334026826f0a36) (w 0x8fc13a4053818a 0x15437686f907da 0x4d4095866d0d62 0x684029820b10b6)) (q (w 0x9bc062851b0336 0x195a029c4cd009a 0x109c37782c90196 0x14c349854f0736) (w 0x9bc28d80130336 0x196c06284cd009a 0x146c0cd80530dde 0x314266804d04de))))) (q (q (q (q (w 0x1453388808027 0x14e2748118809b 0x99425080910a75 0xcbc217405989f6) (w 0x24628a83988107 0x20f2060c09f0fb9 0x191436640c58556 0x60410c40e58d8e)) (q (w 0x3f60da84ce81d7 0x1b52085c3690411 0x1d1c2b48409044a 0x51e0d28194821b) (w 0x8da0c6c1dd0715 0x19441d4419583a2 0x7243bf80448337 0x1b43be83268343))) (q (q (w 0x6ce1978414834b 0x144358809f0119 0x6e602a808c836b 0x2b4a0dac1b50659) (w 0x19cc33587db01ea 0xb5400582f10506 0x24540da83610372 0x27c04986b10762)) (q (w 0xcac1c9877c8393 0x245400581c900da 0x1c220e4c0930762 0x178c1d484eb06a6) (w 0xb4375808d096a 0xd8404f80d3002a 0x2ec0e486b10126 0x24c0e48ab0805b)))) (q (q (q (w 0x34e2ea87da8177 0xb405d82f10369 0xa541b080fc805b 0xb41da809f0dd6) (w 0xcbc0478646805b 0x23e249863306a2 0x19a433b8bc30cf1 0x1bbc4df86f88177)) (q (w 0x9c201832c836b 0xb404980d9003e 0x3660e88470804f 0x9e04980271561) (w 0x1df42de88ff0015 0x9c1b983b50126 0x71c20a87408393 0x74c0468b1683a7))) (q (q (w 0x124c35a86330fa2 0x3620e9c4b1096e 0x1adc3398711102e 0xc9419781d281b3) (w 0x2c17981a10082 0x22020e9c05106e6 0x27c0e941e5873a 0x30c0f281c90126)) (q (w 0x74e0168027076a 0x30c0e9877b0659 0x74e01383b50126 0x17b417c85a901b1) (w 0x614559814881b3 0x36429081d904a2 0x15642a7420b84ba 0x129c0ec8251030a)))))) (q (q (q (q (q (w 0x172410580d907c2 0x90400c81c9013e 0xb34418832d004a 0xed400f83030526) (w 0x74c068877306e6 0x9c1d88093005a 0x3661c984688033 0x9c1d883b50032)) (q (w 0x46458b86288033 0x180c2fe85830c6a 0x12dc0a5844507fe 0x173c22184b1112e) (w 0x14417784310082 0x2c43e832f106a 0x21f400f80450efa 0xdec1b8883505de))) (q (q (w 0xed4049809f0032 0x24c5244019804e 0x10601383b5065a 0x54c36084771031) (w 0x1aec41c8367089e 0x1ae435f8769162e 0x61635686bd0cce 0x11dc28785430cf9)) (q (w 0x19e405d844f04b2 0x54c25a864d032a 0x3600681188177 0x16ac0a987b90175) (w 0x6e433b40bb8d6a 0x2ec443808c8373 0x15b40c2800d0372 0x29ac24984cf0c66)))) (q (q (q (w 0x1140208005034a 0xec40168361013e 0xdec1d18371076a 0x362018019004e) (w 0x1adc1b083630659 0x341da84cf0be6 0xb541964041804e 0x134458b857e808b)) (q (w 0x1aec049804100a2 0x2a020c02d0d5a 0xdcc0d088310ee6 0xec4049804101b2) (w 0x1060068027076a 0xb5405dc12d099d 0x4b635b836110d6 0x6160a58597038d))) (q (q (w 0x614239847706cd 0x1afc0968051162e 0x341b988310efa 0xed41d88689065e) (w 0xec406c80270082 0x1060068027076a 0x341da83b101b1 0x1a7c0f740d9804e)) (q (w 0xcc443805500c2 0x136c04685ab04aa 0xf3c13640338d6a 0xcc435804d0092) (w 0xdcc195830904fa 0x136097809d01f6 0xca04ec3f310e5 0xba418481a503c6))))) (q (q (q (q (w 0xec404f804d084e 0x3641b98041001a 0x140688027076a 0x34a019c093005a) (w 0xcc26d8663025e 0x344020800d013e 0xce049802d000a 0x27c0468051143d)) (q (w 0x10400c800d076a 0x342006c0270066 0x3400f802d1182 0xd2c30340198126) (w 0xed400c832b065a 0x23a00cc00d004e 0xcb200fc3a314d6 0xdcc00f82f300d6))) (q (q (w 0x27c2b580050f6a 0x340168019076a 0xed42b5401f804e 0xe52019c0270032) (w 0x1ed41b8837301b6 0x34013801f0066 0xb400c800501a2 0x2ac2006c11d0126)) (q (w 0xf6c3bb40198806 0xe24065401f8766 0xb6247879e804f 0x2d82019c9790235) (w 0x39c2a8855b04e2 0x54432081e701d2 0x2a40ba4041829a 0x1ae1d78a90809b)))) (q (q (q (w 0x23e47d800d1445 0x2a64e9809392fa 0x1702068c15d0481 0x34e1ce808f0062) (w 0x36641e82cb09e5 0x2dd206dc201092d 0x22bc2ab883b11e6 0xf5c3bb40e9873a)) (q (w 0x2b9a07dc2ad011e 0xbdc32c87b50882 0x18941ba84b3098a 0x14d410a82690292) (w 0x12440bc8397056a 0xe7453f8007000a 0x135208dc24102be 0x184c0be411d873a))) (q (q (w 0x1d1c086856d07ea 0x1ac40e185950b32 0x2a7c14281330a2a 0x72c2aa81d70716) (w 0x13c40c38605035a 0xf04259835715c6 0x18344af829309de 0x46c08e8385144e)) (q (w 0x12440bc84770296 0x140038025073a 0xe7412e824102be 0x794002c24102be) (w 0x46e1bc85dc821b 0xcac3da85a315ce 0x4760bc800b05ee 0x9041ce82310569)))))))) (q (q (q (q (q (q (w 0xe7411884d8825b 0xe12097c10d0482 0x3b4096812f046a 0x434120839d0966) (w 0x159c312412d8012 0x5e41ce812d0092 0x12608682410922 0x1ac433183fd0dd9)) (q (w 0x1441b082870842 0x26ac0fc811d056a 0x126414682830016 0x142488179073a) (w 0x160248241021a 0x17ec11886070569 0x1260bc839d090e 0x12400285a301d1))) (q (q (w 0x4342488241073a 0x1524065813e800b 0x141ce8a8d09aa 0xbf415389a88093) (w 0x14024841d09c2 0x1740798116800b 0x194c28a89748093 0xad202ec20908b2)) (q (w 0x1b6c1b0845703ee 0x1ac407a83f70936 0x126c20580dc81e7 0x16cc30f80f2821b) (w 0xb640c7810d0622 0x1a6a08ec28701e7 0x494079412d8a16 0x1b1437083111752)))) (q (q (q (w 0x4b40c786f1023a 0xb6409640f385b2 0xab423186ea823b 0x3241be4125852a) (w 0xa4c0768a808193 0xefc1bd8026825b 0xacc53f818317b6 0x1e1ce800712be)) (q (w 0x4b4263830509c1 0x156a013c39d091a 0xbb202fc06500be 0xa8a032c6eb013e) (w 0xf1401a80ef0022 0x194c04684db01fa 0xa54402401186d2 0x4b60cc883a81df))) (q (q (w 0x8aa097c4790801 0xacc1204151878e 0x27aa003c007004a 0x189c48e4025855a) (w 0x5d605a845882bf 0x9a0bec3310a31 0xd8449c40c7818e 0x54c026418394d6)) (q (w 0x61620b874a809b 0x246251809108b1 0x1a6a0ccc3510895 0x1ac4037c6d700de) (w 0x69617882968343 0x6e636b85890d89 0x4ea0e4c2910d71 0x2c2c03a806d0836))))) (q (q (q (q (w 0xfc0d2406d881e 0x7a4113403f80da 0x130c014810880db 0xbb43754029868e) (w 0x17242fb84948213 0x69641f86f28277 0x188a0e9c33902c9 0x190c4f441d98352)) (q (w 0x75411141e3811e 0x1bb407a86d683ab 0x1f641e6845483cb 0x133c2b6804916b2) (w 0x806052843a83ef 0x172a105c39d0831 0xf9c5cf42158abe 0xbb400f808e8433))) (q (q (w 0x2561bf8094803f 0xca2111c24d12f9 0x2144149422b8efa 0x8c61b983b6845f) (w 0xc8211ac00d076d 0x17c2b040bd817a 0x136c4b7842c80bf 0x8fe4db85c8846f)) (q (w 0x212411381dd05c5 0x1b24377424182a6 0x9661ce895a84a3 0x13f40f383690db9) (w 0x28cc08b425b89fe 0x17cc2b6858114fa 0x3842ef4269899e 0x10042d08a7884eb)))) (q (q (q (w 0x24141c1427f88ee 0xa4622a80110b02 0x141214bc5c302d9 0xfc441e42a38682) (w 0xace30584528557 0xad63768b8d0dd1 0x2e14284814503ad 0x1304187818b159e)) (q (w 0x7de19a81f68573 0x76a02bc3c100ad 0x24dc34e42c983ca 0x1bf2165c7010852) (w 0x19bc5c182cb0f66 0x130408786d907da 0xbb42dc86ea8597 0x16a41f6809f00a2))) (q (q (w 0xb2416586d701ea 0xb6616486e88597 0xb541488a5d0651 0x15417686eb14fa) (w 0x1fb404f805100b6 0x117403e85a907da 0xb6416486d701ea 0xb241a882808593)) (q (w 0x167a164c2cb05b2 0x4020f6c1ed16e6 0x3a41ce834d035e 0x40618e890281d3) (w 0x16a4103808503d9 0x1bcc2f8860f07da 0xb64164821b01d2 0xa22074c6d701ea)))))) (q (q (q (q (q (w 0x3a607482c9821e 0x209a165c0a70d0d 0x11d4195814b00a2 0x3a607486ec85c7) (w 0x26941e0814b04fd 0x158213fc08f14ca 0xa4437542e996b2 0x27c028805b05da)) (q (w 0xbc602885de8523 0xbb443582f31485 0xfb414885a885ef 0xa4607a831108ba) (w 0x36e04782ad01b5 0x3ec194804f0dd5 0x133c1f685f300a2 0xf04178404f81ea))) (q (q (w 0x1bba07ac08f003e 0x1b5c148c6ed0522 0x15427a42f185b2 0x13e36b83ed009e) (w 0xbc637682d905e2 0x422012c025011d 0x16a4028809f016a 0x27c041410987da)) (q (w 0x3ec176832b0dde 0xe74379815700a2 0x23c15680250782 0x1bba012c21b08ba) (w 0x19b434381350af2 0xfb42d48055014e 0x1bb417880250dd6 0xb6407486d703ca)))) (q (q (q (w 0x9408486c4804b 0x9637686d705b2 0x14142c185db00ad 0x9d202bc6b5099e) (w 0xf943518051065e 0xab417b87af0782 0x20e17781e3011e 0x1ba074c6710dd5)) (q (w 0x940878a9d0836 0x1be404180e881f7 0x20e01280fb0dde 0x1a8c19780e101e9) (w 0x23c15687af07ca 0x231c21c40f585de 0x2d40b380e1085e 0x94407a86eb078e))) (q (q (w 0x1bbc37c80830d8a 0x20e01280fb05de 0x20c07dc40f0049 0xa9c1a783248107) (w 0x15e19d80568213 0x9429c893d0dd5 0x1be424985f90746 0x234437a41e38106)) (q (w 0x17e437486ef03c6 0x26d417141e38926 0xfc064800a84eb 0xcbc13a40c991da) (w 0x1bac35a89bf0fa2 0x1bcc36b83a30192 0x1d2c19788ba8193 0x9fc1e08a9f0a0a))))) (q (q (q (q (w 0x4945a54275811e 0x6d41e388b9065e 0x1ad42c182750dd6 0x78c04183a3004a) (w 0x1b1437786f90dae 0x1be401281e30192 0x20f2064c6ef0106 0x228a0f1c37b12aa)) (q (w 0x9d601f837b1486 0x9213fc3e9011d 0x3a20f1c0c903c6 0x9fc074427584ea) (w 0x1be40f180e885c7 0xdec37541e38dde 0x78c31e81b502ca 0x1ba437780250192))) (q (q (w 0x32413a810f153a 0xb2437786f9004a 0x20c40288658804b 0xe041bb80530016) (w 0x92029c03f06c2 0x110c05c402581f6 0xcbc3ad40c9804a 0x596056826881f7)) (q (w 0x2bda0dac1bf022d 0xb9c43441e381c2 0x9d620781e484d3 0xb26071841b0d35) (w 0xbde36b82f183ca 0x28bc1e685c30c59 0x146422a83010582 0x210c56c86d68583)))) (q (q (q (w 0xbe6379840b00fa 0xb0436b82f10355 0x15bc26986f905f2 0x102c03e88430d6a) (w 0x6ae06486f3004a 0xabc20786810dd1 0xb5412b811700a2 0x15b4378849f0c46)) (q (w 0x102c03e8843099e 0xabc27b42578de6 0xfdc47b82d5093a 0xbdc08b80510f2e) (w 0x17cc2b686d704ae 0x9403e8843099e 0x6ac37780c90de6 0x95c13a860e84af))) (q (w 0x32437981ab0dde 0xfb437640c98dae 0x6ae195887d00a2 0x1be41b7829501f6) (w 0x1ba437784b50c9a 0x1f7 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,963884131992879242),(1,71032878373021100350234738),(2,1058472921126355058),(3,1058472920454586482),(6,14161666199),(8,284757040223115861970487861270),(9,16174653495),(10,136903090692231),(11,129207314276466),(12,117661905805458),(13,614091105900292572029103235270),(14,1585399025263312984),(15,1040449725315358862),(16,968389382498607239),(17,8670987641972487307402),(18,136354945515551),(19,1058472920454709362),(20,1085496716705767610),(22,9187564034427402395801),(23,1121523315909451977),(24,124259378307186),(25,1085496717980836020),(30,1085497266461548689),(31,14698537099),(32,4243233054552609841181),(33,9187564045975429071030),(34,113812742193227),(35,9187564045975429062872),(36,1288079526508879883),(37,1121528812863610958),(38,11437526317885521584153),(39,69823768049925389302849567),(41,40047679151920549888541856858399563798),(43,968327251500458001),(44,8338914727845095194738),(46,616528899539132577154924429334),(47,2914819775018672734223),(49,8486475169634681413782),(50,1040445322906222615),(53,1035947225468428422),(54,11437499269896189689875),(55,102265050619918),(59,69823472938063306794721394),(61,14905446625006609326090),(62,416),(64,132507057422504),(65,1117021915707818015),(70,2080555022),(71,127008090284239),(72,63473070155292609173970966),(73,1121523315238363340),(74,1098996516981465202),(75,108203325485551235583762487),(76,950359589014364275),(77,1121513968651141234),(78,9187559539076259971186),(80,240187269024894923367306575878),(84,1121528813870309583),(87,11437373171306787553299),(89,6715006701082532634638),(92,9150670557277918281843),(93,6107578442),(94,8486470661086244921458),(96,120410953367575),(98,127008291610823),(99,8671010164365583343730),(100,1117025211222220831),(101,119861197521010),(102,102265185861775),(103,4685796232327918672635962653196402),(104,8671010155020405497970),(105,8671010164368804855922),(106,963870386419859607),(107,9187460451637516640371),(108,1058466323385409650),(109,1058472921126330575),(110,58830449360938),(111,12322906976431257542673),(114,8855446074959027961910),(116,14362288225),(117,75264524646616315769307288),(118,1058472920589369458),(119,13208765039629923311654),(121,1035886744274853947),(122,581901642010853766051817857055),(125,5030631863957349661164438142017567),(126,47834259308566),(127,8523364152535823220878),(128,1053962173532463302),(130,1058466323049701515),(131,1085494518420791410),(132,1040445326933696657),(133,522480784801194034),(134,1035891143395065898),(137,75264635322574959376261330),(138,157232243359766),(139,157232243359758),(140,157232243326990),(141,1121520566324584562),(142,702620371849437243),(143,1053968764427460658),(144,9731571736),(146,8523328116583991533599),(148,10671497240),(150,1085496717980688523),(151,13872496541113814548536),(156,104576326557677776622018591),(157,75264487744112722690883698),(158,1058470171944542394),(159,9003029041347177382002),(160,222104838832168),(163,10994750418568285085706),(167,3800263490556664102922),(168,1585333595798167632),(170,136905372663886),(171,282282671486287045049480110094),(172,62871780058454819286016022),(175,43985767284767),(176,119857236893723),(177,126456253825191),(178,19109802615014026643901937684893065222),(179,66196141802114400809312278),(181,1612415117415956535),(182,1819518574713471015),(183,8560329705974331482318),(186,391843957598208031),(189,581898015011997952938223976583),(190,6510207053),(192,1121528813870317737),(193,7505063546636816165178097359806514),(194,120411087626393),(197,132506923270320),(198,134155586125875),(201,100065759387671),(202,508963386432938001),(204,1121522766153654479),(205,48384350765078),(206,75264524583556574600618160),(208,102265185861646),(210,15704997931),(211,981871590654828571),(212,34760639186070447197601830),(213,8670906577178723835935),(215,1085496717980704954),(217,1657439569421631536),(218,1288056434080342042),(219,100949475338879192359165966),(220,837769593967050778),(221,963870386419859479),(228,594280740356571460154268844119),(233,66196436765371994835509262),(234,1085494517749325969),(236,4243233078742939418662),(237,5301854234),(241,1058466322848006171),(242,119859249930267),(246,34456378341592112360996879),(247,6287829244992428595538186706436102),(248,1121525515335147634),(249,6863017555619065610390),(250,102816485367922),(251,7139707791294703840158286361124887),(252,100617327632498),(253,102816350888050),(254,950361788171845811),(255,104576326593708772664172570),(256,43434400538649),(260,63779392602162),(261,8671014676762847412338),(262,10551947467966604615705),(263,517972786523103285),(266,179771359182854),(267,1085494518890553458),(268,136903627546777),(273,1121515618656813170),(276,136903291977842),(277,954876934013198478),(279,968390482211733654),(280,972895731307823218),(281,1121523315909525618),(282,972895730905170071),(283,972895723119173658),(287,1121523315506872434),(288,886458763679773548575596142614),(290,1121528264047124661),(294,136902956515442),(296,16644833432),(297,3449203),(300,8892389116448660373618),(301,916141522391061676920597569591),(302,1121525514999611506),(306,1017933926738837618),(308,8670983142771040805014),(314,123707540627483),(319,127008023109729),(320,1053969321498902735),(325,25995004526041467670028294),(327,75264524642104469267742834),(328,69823731205988382656651295),(331,35364179619045444489150503),(332,15100747792),(334,193521630584849),(335,1121528264315601077),(337,62128917250121),(341,136903896277145),(345,4206335084793312657414),(346,1288149354020298783),(347,126458200178759),(348,74962293205223455478489203),(353,1008925627905540248),(354,119310971953294),(356,120400482918427),(357,83568722436119),(359,75264635318065312367788238),(360,1085492317383893107),(361,1117022462577901683),(363,936862535235395729),(364,119860593377311),(365,14363025563),(367,57181517660198),(368,32039633624114613744893962),(369,127007485534305),(370,1044962122311057585),(372,16624648679265192862998538),(373,1085496717511073962),(374,1040449725315334286),(378,103367622207080622914215958),(379,12482502683),(385,113813212414094),(389,129206643695786),(394,16175014064),(395,75264487744112172197150889),(396,1121514518406955189),(397,4169428079254035685393),(399,9150670557827942711496),(401,47832447049742),(409,1837530776011939919),(411,4169401058206027399182),(418,1121515066619011186),(428,132505379938449),(430,436899195593678877),(431,8855446075510126411918),(437,424),(438,12618090908207934595091),(439,13208949747138566045766),(445,120410953375858),(447,118211661160562),(448,120410684416114),(449,1837521980254511180),(451,136905640812658),(456,517946396431958042),(462,129208120270962),(463,842271545871089778),(464,1121528814138654798),(465,15705333875),(467,134705409581170),(468,1540279456911474710),(469,3221569574),(470,1540278906820018198),(476,128650578813027),(481,9187564045424532250829),(489,1121528813870391501),(494,15101272279),(500,1777761),(501,136903761952921),(502,50031738740750),(503,1121523865665069209),(505,16712114290),(506,1693419988130136120),(509,190221619183690),(512,1693419987324829752),(517,128658296430691),(518,134704335839346),(522,1657386792527724592),(524,1044962122311057576),(532,4464630033127280205853),(533,3579064714900986707990),(534,6107578394),(537,1558304301049831450),(538,981902925864427635),(539,1288142753326882847),(541,5301854230),(543,1657386792527921232),(545,15436898419),(547,1058466322848489614),(548,36574175471412439178207254),(554,794712),(556,30790016974870),(557,544983387359035417),(559,1121523864255914168),(560,1504245711217672223),(575,891425031574052344718489354278),(581,9187564043226247241842),(582,124259244089458),(584,1058473471284658290),(585,413),(586,8855486620552029077654),(602,420),(606,9150670557278186832060),(607,32438948806682),(615,428),(618,15168348274),(620,124259109585010),(621,2080587798),(622,13577348635934797389872),(625,8523377665534265466995),(626,9187564043223428407410),(627,75264524642103368145567896),(642,6510280784),(643,1121520564580032626),(646,517972787932479526),(648,136904365719666),(649,986407080079450226),(652,794704),(653,136905036890226),(654,124256962101362),(655,118211795632242),(656,124257364779122),(660,74962256307208068395270259),(662,113643491678320666228826199),(664,4464580488031405129753),(665,1121511768487010418),(667,986406529921523826),(668,193522167455831),(669,986406526230118514),(675,1121528812796502220),(680,58827899101234),(681,136903694680178),(684,12685107368),(686,8486466158039661658246),(687,216055242899462),(688,213308745809960),(689,222652312666118),(690,224851335921670),(692,3449143),(694,3514655),(695,3547451),(696,1121520564311597170),(698,1121525515335155826),(701,4169401058206027079702),(703,56628540211214),(705,3547423),(706,2066283061724846407694),(707,6510272537),(709,74962256293718162583183475),(710,66527433523256),(711,1116992773346967574),(713,1053968764359983142),(717,1017933924591100018),(718,11142315349115366932497),(722,7933045821426375999626),(723,13825720342),(724,50031738740758),(725,3547447),(727,8043748803866770071667),(728,8302003222002040750194),(729,1035941176207982634),(730,1121525511442636914),(731,1612345298024710199),(732,63228026216474),(735,136904365981810),(738,1288077325875011610),(739,1067469673812541582),(740,136904768684146),(745,50029859676174),(747,10552519497145680912398),(749,3514703),(751,3579064711049407315982),(752,1017931725836279922),(755,3514711),(757,1121515066552057970),(759,69823768099480934096117875),(760,58827831918618),(761,3514715),(762,10201538657),(763,136903694557298),(767,463914196288331787),(768,8707921672962785788108),(775,58827899101210),(776,986407080079573106),(778,968391028141899890),(781,75264524637605818181296335),(784,23624032353),(785,517973337956999210),(786,1058470170803470504),(789,113812741693455),(791,132506722181320),(795,1540347076943732758),(798,131955220553809),(799,13208922725544895602792),(800,517972784979566618),(805,1117016414861123641),(806,3449191),(812,1040445877024571527),(815,136904298930380),(816,1121528813064659058),(824,8120967255),(829,15033376855),(831,16644833367),(837,75264303213621040587071630),(847,1035927979517337616),(851,8634112154473641828406),(852,11142315362309506523184),(853,65289927304997659861041304),(857,132506923524313),(858,432),(871,118207768879242),(880,56628540162062),(900,1117015867252736089),(902,123709488226454),(905,1843405),(911,8597218685024632193230),(921,1777873),(925,1360149212691685393),(927,7674777888648294695046),(928,1080990366620844071),(929,770202407363797126),(930,1058459725644046478),(933,119311441690777),(937,2892063),(940,66526963761232),(941,8120967248),(950,3481959),(957,1058459725509836934),(958,116562259992721),(963,1288079525166702606),(966,1013423728900579470),(971,786522),(972,132506923630800),(977,132506923581642),(978,103909955985435),(979,3514721),(985,1843400),(987,3481903),(991,123709286916174),(992,233649442471950),(994,1292563332980850710),(1000,3547439),(1003,9150593984536427307062),(1004,213310893555784),(1017,968388282987126926),(1026,13208413754460270542886),(1032,132502963200105),(1033,101716705247376),(1034,157235464626198),(1040,1918659564040838266886),(1041,3947837442596651810822),(1043,1360145915297710094),(1048,132505379938511),(1049,129207784136843),(1052,13577348635934461796369),(1053,132506923581610),(1054,1794248),(1057,3416427),(1058,16712081633),(1060,13208332681419566997559),(1062,1085497268072218825),(1073,7969961830324536705174),(1074,1013428127551529110),(1076,1013428127551553686),(1086,1058466322915647686),(1088,1040455772025569414),(1093,1288077324264357913),(1097,10551947485560401289245),(1098,34759974995184208725999622),(1102,1121528813870252208),(1105,1040449725517127830),(1109,129207784562893),(1111,1085494518957400233),(1116,1288077325875011598),(1118,75264155635160452833616006),(1128,193521630584911),(1129,118211593576519),(1131,75264635363109005894017224),(1136,1121523315976634537),(1138,1121523315976364201),(1140,62128917250127),(1146,8671005660219488985293),(1147,1558295503815794719),(1150,1121528814205984976),(1152,63228361760851),(1155,15090724729618677481482),(1169,75263602214811197378969750),(1171,3911169165215450349574),(1173,118207567044691),(1179,1638557),(1185,132506990485703),(1187,972895730300870809),(1191,1085496717980950733),(1192,118207567044679),(1195,127008761258150),(1197,1085496717980942542),(1200,1085496717242679497),(1202,963857191877664907),(1208,1666466566462398514),(1214,136903762043084),(1215,1121523315976560841),(1218,136904768413877),(1220,1121528812863414441),(1225,1085496718383653076),(1227,1121528813870317781),(1231,136903896277207),(1237,1058470170803519626),(1239,9187559539076260004040),(1241,136905641001160),(1243,136904835915995),(1245,1121528813870252205),(1253,1288079523287638033),(1258,1058460275534569670),(1260,132506923507916),(1263,62128917241881),(1265,113808983597127),(1268,1058466323519627468),(1270,1121523315305160857),(1273,1121530463137489065),(1274,16711852216),(1278,15100796952),(1282,16711950553),(1283,1085487371528036553),(1290,136905574121681),(1292,15101206735),(1293,132505849700559),(1300,968387732626915470),(1301,968387729405624455),(1302,1824007878944710662),(1304,981904030141407378),(1307,128107668996300),(1309,9187564043226247192749),(1329,1040450824827379878),(1331,1040449725651321031),(1333,8523413693780991590534),(1337,1612416766616289318),(1339,15100780560),(1340,11437499272096421175334),(1341,128107534688406),(1343,127008760782983),(1347,1121528813870399654),(1348,136904835916001),(1349,8671010166567827783815),(1352,1035947225669755014),(1355,1085497818096238760),(1358,13825720335),(1359,136351656902713),(1363,119853948723275),(1364,117581244339748101895807014),(1365,10671562780),(1368,119861130453138),(1369,129207784399021),(1372,132506923630768),(1377,1085494518957547689),(1379,1121528814205984944),(1380,136905036882101),(1381,1121528812863619241),(1382,1121528812326559913),(1383,134156593750204),(1384,9150670554528199868616),(1387,9187460452737296728210),(1388,1630362445917470779),(1390,1085496717980680364),(1394,1058466322915647630),(1396,8855364996965891448886),(1397,119860593516682),(1398,927841589400092687),(1403,1058466322848104590),(1407,15100796956),(1408,15100796944),(1409,1058470170803527819),(1412,8671005660219421343883),(1416,13872496542763753201720),(1418,136903225057464),(1425,9187564043226314096808),(1432,11437373169657520111647),(1438,16107307057),(1448,1121530463808970936),(1449,129206509478058),(1450,1085496716705767594),(1452,1751930493697449994),(1459,1396182408629731369),(1464,8195009592078595304595239553302568),(1465,222653185146895),(1477,1010267275345448851108805279782),(1483,9187577550176100221080),(1490,1058470171474780360),(1492,13825605647),(1497,1121528813870317752),(1501,1121530463137374361),(1502,111829881506892948957519927),(1505,13208386729564038815799),(1511,8671005666816961405067),(1518,1819516375354712104)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568061 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bb212bc13d03c9 0xca457282d511ee 0xcbc12b811700a2 0x95e23c86d7087e) (w 0x1bb40f281ff097d 0x12bc16a82ef030e 0x133c2f986d7095a 0x7fc25b825683ff)) (q (w 0x1bbc46886e901f6 0x1be437a86d70886 0x124c31985f90de2 0x32426785f30ada) (w 0x4cc03740fb804a 0x1ba419e83130cda 0x1bd436b82950356 0x1be19780fb0192))) (q (q (w 0x9d4267856d0369 0x137421f806f100a 0x1bc437c86f508f2 0x12d432684930c66) (w 0x1be07d80250192 0xe417f889505c1 0x10b447b82bb06ca 0x133c2f987970f66)) (q (w 0x136c08b800f087a 0x126c07d806f04ea 0xe6267856d0dae 0x432037c8d10dd1) (w 0x63c022c051008a 0x124c2fc86d700de 0x193437a836f052a 0x1bcc17b8117096a)))) (q (q (q (w 0x3ee267856d0816 0x133c2f984330dd1 0x6ae37686f305ee 0xc0c0dac8690dd5) (w 0x6ac022849d0272 0x27c14a85f30dda 0x45c0288ad909b6 0x102c267856d05ee)) (q (w 0x1bcc36b807d1086 0xdbc07d86ef081e 0x12d432680390816 0xe601286f90192) (w 0x10aa022c8310655 0xf1c19c83370222 0x1df43f982928193 0x6c1528ad081f7))) (q (q (w 0x6e22b848d1062 0x4e62608961063d 0xfc1bd80210015 0x9a419440218b36) (w 0x7fa12bc5b103ff 0x218a0ffc5b100a2 0x14457b42698e96 0x454070816684eb)) (q (w 0x1bac1e08236855f 0x1bb437c867108aa 0xaee377823783ca 0x1d14343888b0369) (w 0x14402a866d026a 0x27c1f681e505b2 0x15b436b86ed0b52 0x1c320dac2bb099e))))) (q (q (q (q (w 0x15433642bb813e 0x1bac0538687026a 0x8dc37781ab0576 0x1bb40da85a907da) (w 0xb2436b40a78dae 0x1ba40d5c0a703b6 0x157404a800a836b 0xbbc01f817b0736)) (q (w 0xd7a04ac01715ee 0x2b9404a88310efa 0x5ee00b810f05de 0x29c0128039036a) (w 0x38c208869a836b 0x1ba40ed86d701c7 0xaee0da80a7046f 0xc4457280950f7d))) (q (q (w 0x43c0da82bb002e 0x5e0538039004a 0x2010c02100b1 0x3a2000c6c50b36) (w 0x1be40d586e90042 0x9422b8039014e 0x38c3774095802e 0x38c2e2800081c7)) (q (w 0x8dc01f80210dd6 0x133c2b680950dde 0x1b5c053801708ae 0xd62000c0250072) (w 0x5e3cc8a150a46 0x7540a489851645 0x265a010c4811376 0x841ac816f07b2)))) (q (q (q (w 0x238454b40218902 0xe7401980ed0c02 0x2b2c147402583e2 0xe1c125853e8067) (w 0x2561d381f28073 0x522053c9230775 0x13941f9866113e6 0x2b740d6818a81c7)) (q (w 0x1152076c1af1076 0x6dc046410f8706 0xb3a0b7c4cf0bb6 0x6ae1bd83f3133e) (w 0x120400b83a30041 0x3140c283bc8043 0xef41b88a66835b 0x5740a441af8776))) (q (q (w 0x234315850482bb 0xaba0dbc125036b 0xf6407f41d58ea6 0xf1c0ea40ff811e) (w 0x82a0eac2ef0a72 0x7c61ce84831586 0x14620f9c5630b75 0xf9c1de420b867e)) (q (w 0xa3e1e882a2846f 0x21410381ed022d 0x17c430784db0ada 0x110c07641ed899e) (w 0x2ac10a82a0840f 0x208a10ac0b50162 0x89c03081e903be 0x7a625a8569011a)))))) (q (q (q (q (q (w 0xd40a9806103dd 0x68c2b1807a806b 0x444370857f0076 0x9a201dc0ab0162) (w 0xa4c152874b046a 0x45401a811880f7 0x15ca01ac5830b56 0x1a600780690abe)) (q (w 0x45605b89271779 0x1bac45185af0305 0x79c22e809f022a 0x4660d485b6822b) (w 0x20f4260894310f9 0xfe412f41839436 0x1ad42b781e1041e 0x46608c8ad88347))) (q (q (w 0x9cc073805f104d 0x1544320804104e2 0x17e35a87d103ce 0x11541e6820b0fb1) (w 0x90407e40e7851e 0x17fc05782b3016e 0x126c0a9829b1092 0x12d432686b50b56)) (q (w 0x20f429b884c815f 0x113422b8ad9096e 0x16603e884300b2 0x16fa05bc0d701fd) (w 0x204207fc51103fa 0x1aa45e186230396 0x11e429841a9831e 0x24631b809083c3)))) (q (q (q (w 0x17203ac0751611 0x26cc2a0405d86d2 0x2ef41ce41ef890e 0x23c37541fd889a) (w 0xa02105c3c10792 0xcf406f420f9432 0x8d600086b081bf 0x3ba12fc4430279)) (q (w 0xd0c33682d702a6 0x12bc25b843f065e 0x1a4113426988f2 0x3dc0a988390dc2) (w 0x9a40c3839101f2 0x12d431985ab0c9a 0x1bb40f384930d6a 0x1b5c37886ef0dea))) (q (q (w 0xc4422182350002 0x1d6a034c6f904be 0x1be403486ef0c7a 0x2aa2034c4430172) (w 0x11e425a80e70c9a 0x1bd40a9849b0173 0x1a437886f90dde 0x54411886ea81cf)) (q (w 0x11dc3cc832f1062 0x19342db8465052a 0x276426784b50f4e 0x54c076844d0052) (w 0x8c41ac41518de2 0x15fc3ac8ba90782 0x2ae43cc81cb065e 0x119414a82b708ee))))) (q (q (q (q (w 0x54c25a864d0b6e 0x1be437781510de2 0x39c076844d00d2 0x39e094866c80d3) (w 0x63203dc61500f5 0x2c4453c82210a2a 0x1ad42d584930c92 0x11e40a98465089a)) (q (w 0x192c094c4b50c9a 0x54610d86f10dea 0x10740a98a731325 0x544076844d0de2) (w 0x1a425a864d0dae 0x54436b4069846a 0x1a603486f882a3 0x15142a089710e3d))) (q (q (w 0x6ae0d580ca831b 0xa22110c30911e9 0x25f44d742318436 0xda41fd425f81ae) (w 0xb5426785f30dda 0x97c37580751356 0x1a4221813d1156 0x141419782d680eb)) (q (w 0x11dc2e483c1003a 0x54c2db8465052a 0x124c2fc86f10dde 0x97422684b50c9a) (w 0x1a410d823100ea 0x1bbc03786f4803b 0x1ba2134c4930bf2 0x1bac36b86f1015e)))) (q (q (q (w 0x7413440af8356 0x6361ef818c803b 0x1bac18d82990325 0x29e41138239031a) (w 0x1bc437a86e902a6 0x94c35a85ab0436 0x1d436b81e7096a 0x1d6034801d0462)) (q (w 0x197c2e4847702d5 0x1d412e8713089a 0x86c00e84b50c9a 0x78c376401d80d2) (w 0x2342d484db00a2 0xc4445583a080eb 0xa601483a082d7 0x636188801d00d2))) (q (q (w 0x2ea014c3110051 0x7205dc6dd06d2 0x634057401d840e 0x27f200ec069003a) (w 0x18f2034c6eb08b6 0x1bbc057c51905c6 0x17ba0c6c01d0df2 0x6343d9828d081e)) (q (w 0x1ac437c8069003a 0x1b5c0f3801d0106 0x5840dc418d831a 0x2b3c49b883d04de) (w 0x13fc1b0851512c2 0x1b5c076844d0a06 0x79c10d84b504a6 0x14e437540ed8dae))))))) (q (q (q (q (q (q (w 0x124c2fc80ed0357 0x6e637786f9031a 0x1be40c680ed00d1 0x79c00e80830d62) (w 0x33a034c1b90dae 0xe740038027018e 0x9c33d86ea804f 0x7403480830d62)) (q (w 0x12013c6f90436 0x1a400e8027081e 0x27a447486e8804f 0x22ac04940698782) (w 0x148c1c981128107 0x31e4be84e30526 0x33e1f581ef0a89 0x124c2fc813d00dd))) (q (q (w 0x26dc29e40ed8dea 0x113427f851500d2 0x12d4129841701da 0x7436b86f503ce) (w 0x3e408a4069804e 0x1bac2dc805d01ee 0x94c46886e90106 0x79c24984b50bf2)) (q (w 0x86c36b86f50dda 0x176013801d0936 0x11bc236817708bd 0x1a402e40838912) (w 0x14541f4811280bb 0x140c27f86eb06c2 0x79c25a825303fa 0x9c00e86d70dda)))) (q (q (q (w 0x1bbc034805d089a 0xf0428286ee80bb 0x5c19788131766 0x12040098ab90f32) (w 0x5e00e802700ba 0x17625a825304b5 0x5242928a890a79 0x1a620f865f0106)) (q (w 0x1a40a18a890831 0x20e207801680d3 0x121c29e851500b9 0x197c06386eb0f66) (w 0x9c00b8069089a 0x107c041821b003a 0x92c0a44017802e 0x1761f58bb313da))) (q (q (w 0x86c00e8575004d 0x8c1494017802e 0x2b62004c0090236 0x102c31f86a909ae) (w 0x86c37886f50de6 0x193435a87d10dae 0x5c03e8843096a 0x1bac0c9858e803b)) (q (w 0x39a011c58b0256 0x17e422a829d0416 0x1bbc03786f50926 0x8c424985f9003a) (w 0x17c57f40278dea 0x1be40118b670dd2 0x1ad42d583a30436 0x582011c1e70de6))))) (q (q (q (q (w 0x1a64bf8127107a 0x1bb40b080df14ed 0x8c03486e9081e 0x1bd43798641004e) (w 0x133c2ed801d0746 0x7636b8231002e 0x144407f8213053d 0x8e00e80170436)) (q (w 0x9e15683030125 0x251a034c077011d 0x2a7c1e086eb052a 0x4a422a8671100a) (w 0x1bc437786f902a6 0x1b5c25a864d0436 0x1be37a80010d62 0x1ba03bc52d0ddd))) (q (q (w 0x1be37c86ef015e 0x19b2041c1d10b39 0x2852057c6ef053a 0xb54194832d08d6) (w 0x2bc0c78073094a 0x11341f986f50de6 0x1f43d3884308ae 0x86c36b8289099e)) (q (w 0x5c0378023003a 0x2814119406f84d2 0x66a011c02308ae 0x83a039c22906c2) (w 0x2c02063c06f002e 0x54406386e90106 0x1b5c37a86f30df2 0x1f4403780170462)))) (q (q (q (w 0x7401140838d6a 0x7600b808300de 0x1be40d482e30de1 0x12d432686b50fa2) (w 0x5c37986d7003a 0x1ba402f8aaa8047 0x2d9c00086b10046 0x79c37c86b50b56)) (q (w 0x8e00b86f30dae 0x1634378847708dd 0x29e41ea814b02a6 0xe8c0118a9f0d0e) (w 0x16ac37c86d70436 0x1ba2011c0170d6a 0x1bb437980f30036 0x409186b080bf))) (q (q (w 0x1a408e86e880df 0x2fc376805f0c2a 0x1b5c00e821b00b2 0x5c37980010d62) (w 0x1bc0d586ef0046 0x1bbc26787a70df2 0x8e37c86ef0bea 0x29e409380410d35)) (q (w 0x17a020c6b50b56 0x1bc402686eb00b2 0x1a1c35a85ab0df2 0x86c0958a9f0082) (w 0x1bcc00086b10046 0x16600e86d7002e 0x24202fc2170039 0x17c37581930796)))))) (q (q (q (q (q (w 0x2a7c343804100b2 0x133c2f380230256 0x1b5c37986f90d62 0x600080170436) (w 0x84c12683190135 0x8e28880ff0422 0x5dc067897d09cd 0x2c8c17284cb0302)) (q (w 0x106240846f0086 0x102c0c781530231 0x210c32686f30de2 0x1b5c00b84b500fa) (w 0x5c10d84570046 0x115437740238002 0xe8c2e480438782 0x86c01184810082))) (q (q (w 0x5e000801d002e 0xf4c32f805d01d5 0x86c00b80230902 0x6000801d0026) (w 0x4ea00bc2c50d15 0x25fc41e401d801a 0x1ac416580748047 0x17606b87b280b3)) (q (w 0x1b1202fc02f0f65 0xf0c1d040698002 0x1a4143823480df 0x97c0b286ea80eb) (w 0x136c1f6800f1156 0x1ac40f286ef0dda 0x4f424d80750622 0x1baa007c6d70886)))) (q (q (q (w 0x91c18b83eb00b2 0x1d142da81490bd6 0x2bc1ae80510d36 0x15b43d386ed0f0e) (w 0x1b5c00784cf02f6 0x1bd403a8289048a 0x1e2007c6ef0d62 0xbbc41e84470212)) (q (w 0x22f43a14059807e 0x24c05b82e716a6 0xa44358407d80b2 0x5402c80838dae) (w 0x24600780750512 0x15c4004877b0c49 0x2441ce88e512fe 0x1d41448015001e))) (q (q (w 0x69c2dc86ec8013 0x26ac16a84210176 0x2402e86eb179e 0x3e221813d00ea) (w 0xb1c21080cd0655 0x1c4c32f85c9013a 0x3c03a80090332 0x1ac402786ec801f)) (q (w 0x1d402f800e809f 0x14411540098012 0x1cec20981170cda 0x1ad416a87d105ee) (w 0x102c26780dd0ada 0x2435886f3034a 0x1840f9400f8dea 0xb7425d81eb04ee))))) (q (q (q (q (w 0x17c40d1835d07da 0x1bb406e86230c1e 0x694377840b03ca 0x1bd437886b10de6) (w 0x17e00780090dae 0x5401f859b0015 0x7b2048c45700ea 0x436b86f303ca)) (q (w 0x502048c091013b 0x209c0e18b73039e 0x24414440af829e 0x17e358805f0012) (w 0x17c1d180230105 0x272011c0750012 0x401181ed0592 0x8e00486f30dae))) (q (q (w 0x2c0fc83810451 0x1ac202fc015007e 0x2b405740238046 0x136c0d187d10976) (w 0xb7435a86230dd6 0x1bc402e81e50dda 0x1d4011800f021a 0x240d286f30dae)) (q (w 0xbc41e804e801f 0x1bd40118075001e 0x3443288d6801f 0x107422b85bf027e) (w 0x17c50c828107e6 0x241448075001e 0x12a004c6b10046 0xc4403a80090086)))) (q (q (q (w 0x11b4116845e801f 0x60c20b83a3150e 0xc4403740238902 0x10e503862e805f) (w 0x1204188804b0046 0x1d401480088047 0x1ac41881008053 0xa422b85bf0062)) (q (w 0x54188804b00be 0xa600480750512 0x8c188861b02a9 0xc0c03f873e8063) (w 0x1740ce865f1522 0xc41a883110096 0xa2400a8009001e 0x1d4144802300ea))) (q (q (w 0xa601480238012 0x27cc03c89650129 0x1fc457824702b6 0x197c18385c70292) (w 0x227424584e507de 0x2a451d803311fa 0x5401180290902 0x3c1a880750512)) (q (w 0xa1c03440098012 0x1baa004c009001f 0x27c1e08295077a 0x169c474815f02de) (w 0x2454e86e90d62 0x2437a86ef0c7a 0x103c00086c5050e 0x1b5c15a86b0802b)))))))) (q (q (q (q (q (q (q (w 0x54267856d0012 0x1bca00ac069050e 0x1ac454e86ed02ae 0x8e00480010dae) (w 0xf9c0168063014d 0x241c08740298492 0x160c07880290dd6 0x1ad40ed817d013e)) (q (w 0x1bbc54e80150876 0x436b86e90d8a 0x2a740d040298012 0x8d401481310012) (w 0xf7c0aa80148053 0x3c40508454805b 0x169c0ed817d0146 0x2437786e90dae))) (q (q (w 0x175a018c0290d0e 0x15b401680670842 0x103c11a8031099e 0x2421b402d8062) (w 0x1bac01484cf0ada 0x1baa014c6b1005a 0x15c282815f074a 0x24374833b0b4e)) (q (w 0x1bbc00a80210cda 0xb611a80290012 0x5400480250045 0xb436280e308ba) (w 0xa411a80150002 0x262404080468003 0x12044c283d30cbe 0xa400a800100d2)))) (q (q (q (w 0x108409b4001846a 0x600086b08013 0x5637682f50d0d 0x16fa000c00f0001) (w 0x954000400f9562 0x1bd426e86f88047 0xa60fa8000804b 0x2016c2790001)) (q (w 0xe7c0004031832e 0x11e08180008067 0x2027c26d0001 0xa0c000405784fa) (w 0x17e142800080bb 0x2031c26b0001 0x98c000406984c2 0x1be0fd800080d7))) (q (q (w 0x203ac27b0001 0x141c000407984ce 0x206564800080ff 0x2041c1050001) (w 0x148400040918a66 0x2765818000812b 0x2050c5590001 0x178400040a39566)) (q (w 0x2a60118146814f 0xea000c12d0001 0x8c01a403b8046 0x21c35385028047) (w 0x16fa01ac0ab010a 0x9d43704085880a 0x61c37886c50b66 0xadc05986b0810f))))) (q (q (q (q (w 0x482056c6eb153a 0x1bb434d8429041a 0x15c35886f90d8a 0xb4a02bc4cf0ada) (w 0x14414a832d0956 0x16cc0a986e1100a 0x61c37886f90d8a 0x21c02b836b0eda)) (q (w 0xfc2d940af8dea 0x2ce0c38075033e 0x2de16981b10a51 0x15c05b40b38166) (w 0x1ac202bc0af0166 0x1edc3a0869f0e76 0x15c59e836b0756 0xec08b4057830e))) (q (q (w 0x119c4f1843e8077 0x1b8423c815300a2 0x18cc37886f90d8a 0x1bd41b5876d0926) (w 0x16cc25780af896e 0xee01d808c8167 0x6f425784b70049 0x126c37886c50076)) (q (w 0x18cc267856d0d62 0x110c05980258926 0x25c379405780ae 0x1db437886f90d8a) (w 0x15e02b86f506d6 0x1a1c27c813500ed 0x134113866d05be 0x2d40ca815308f2)))) (q (q (q (w 0x192435886f10df2 0x13625a85690926 0x77c37785870485 0x89c0b481330b5a) (w 0x2cc40a4869b145a 0x28c44985c5016a 0x1d1412f86ed0dd6 0x14454e806115ee)) (q (w 0x14ac221849b0076 0x15a4267856d00ae 0x1bc40a986b1096a 0x8dc37540778d8a) (w 0x27c05280b50d0e 0x11ec14a81d903d2 0x1dc379863f0b26 0x1b140ca81530cda))) (q (q (w 0x1db402b86b10de2 0xb4a02bc6f506d6 0x110c41d84c100d6 0x145c08f407780ae) (w 0xd4058882303be 0x11f428681d903d2 0x1b14379863f02a6 0x1db435886f10df2)) (q (w 0x25e25a825306d6 0x21c4ad407780ee 0x1862043c16b1076 0x7a40c8847f16b2) (w 0x16dc0a481d902d2 0x1bcc20581530026 0x134c35886f10d8a 0x14ac043836b0eda)))))) (q (q (q (q (q (w 0x15e02b844300ee 0xee267856d0075 0x5c40c885651715 0x15fc37080350162) (w 0x119425a8253011a 0xd61b5876d02a6 0xafc15081731661 0x54c2db846508fe)) (q (w 0xec227803480ef 0x149c057854e806b 0x6f42d988ab01f6 0x21e028802d167a) (w 0x21c1d581870049 0xec0a980570886 0x13437a40258936 0x9637880250dd6))) (q (q (w 0x14f4112809f0929 0x51418c897d0472 0x28dc2a0404d8a4a 0x2cc411c89f50a7e) (w 0x15a40a9804d0dd6 0x131c3788525096a 0x9602b80250102 0x5341d581cf0de9)) (q (w 0x1b1401286b0809b 0x21e15f8214804b 0x94016829f012d 0x54c1d5402580ae) (w 0x2ce3e0836a815f 0x2ba036c0ab00d9 0x20ec0c581870396 0x15c22186f1005a)))) (q (q (q (w 0x250c02240b7804a 0x71425e805115da 0x61c04081cb0a4e 0x20ec260818b159e) (w 0x2dc1b587b7005a 0x11601280570886 0x6240c8814d05d1 0x1edc05981c7011a)) (q (w 0xee403b405786d6 0x19c2b285cd0c3a 0x54c269806d00c2 0x25c35880370a56) (w 0xdac3b680af0afe 0x55201bc4b50ad2 0x1ac401a8067062a 0x25c0e584d30a56))) (q (q (w 0x11401286f1006e 0x9041d640258d8a 0xcac02880b2806b 0x72c14988311286) (w 0x101c1828aeb0736 0x61c03c854f0316 0x20ec26080010f46 0x28ac00540018886)) (q (w 0x20cc455825f008e 0x3bc51440378886 0x54c01b86f50df2 0x27c1b5876d0de2) (w 0x14426d80b50dd6 0x4267856d022e 0x45c54e802501c2 0x9407084cf0ada))))) (q (q (q (q (w 0x1432000c6c50d62 0x1db43798bc3010e 0x16c378815306d6 0x38426d81db022e) (w 0x9435886b50b06 0x1ba2000c6c50002 0x171404f86eb05da 0x160c033805109b6)) (q (w 0x9c2c540258d6a 0x13c0b480a0806f 0x89c0ee818703d2 0x70a022c6b50b56) (w 0x814022804d17ba 0x1b4113822516e6 0x11635a87d10b56 0x124c31981b302b1))) (q (q (w 0x33c20b86ec808f 0x5b434386f90216 0x116411c823b047a 0x16c5b9882103be) (w 0x1360a6811100c2 0x8241c782bd052d 0x22c1b684590752 0x12ec25c804d0112)) (q (w 0x1140df81c1008e 0x44407084cf0bce 0xe8c01b86eb0dea 0x96000802500a2) (w 0x1bca022c0670dd1 0x2402012c045004a 0x49437580fd078e 0x19641958a6b052a)))) (q (q (q (w 0x14433686f906aa 0x4441d1804100aa 0x136c2e28064808f 0x14402386b50b06) (w 0x960008025008a 0xdc023ca7f14d5 0x4d446886ee806f 0x17e434386f5009b)) (q (w 0x23459e80a50926 0x1ad43e881c70dd2 0x52403a804e80b7 0xf9c1dd89ed0132) (w 0x140449583f480c3 0x80c03086f90a2e 0x19240e28057030e 0x3843e8809f0926))) (q (q (w 0x1bac35a8583022e 0x1a1c25a8253016a 0x2cf202bc08d014a 0x1a1c37a8057009a) (w 0x29424985f90dd2 0x23402d821f043a 0x23405a86eb006e 0x15a01bc6f30746)) (q (w 0x2340e3821f043a 0x1182026c6b50fa2 0x15e14a80c5154e 0x72c02b83150779) (w 0x176c01b86e9009a 0x2d4375809f099e 0x11c1764037811a 0x2d437586f3006e))))))) (q (q (q (q (q (q (w 0x941d1808d013e 0x9636286b10002 0x1ba201bca8b00b1 0x1acc0d740478876) (w 0x1e9415c404d882e 0x1ba42e981db0d36 0x2d4375804d0dda 0x1ac40008047013e)) (q (w 0xc2a023ca9d004a 0xb4458a829300d6 0x28540eb88130a46 0x2b1c47e84810042) (w 0x4c26080470082 0x1582010c001004a 0x73c0e68b7103be 0x140c1b283328083))) (q (q (w 0x71c054821f082a 0x164422880410166 0x28b45ac85650c12 0x1a1c0d686ed0092) (w 0x27c05580b104a6 0x80431987d10b06 0x1ad404684b503b6 0x1ac424d845d0926)) (q (w 0x1be401086f50dd2 0x1baa010c001004a 0x1ac401080418646 0x522010c6b1008a) (w 0x8644f680610062 0x27c070868707ce 0x10404681db0402 0x1ac400080250dd2)))) (q (q (q (w 0x10d2010ca9d0042 0x9c049807d082e 0x1bbc14a878c804f 0x1bb41b4801101fa) (w 0x14402a80370cda 0x2d4188845d011a 0x401280270dd6 0x1d0a008c0210d62)) (q (w 0x10d45a989d50692 0x1bbc00f874b01ea 0x36c00886b104a2 0x404782ad004a) (w 0x4d400a401f8042 0x19b4267867f0bce 0xc8c0288055006e 0x401286f9016a))) (q (q (w 0x7c37580110042 0x2542000c6c50d62 0x10ec474815f013e 0xb414f40118672) (w 0x7e179809c802b 0x602f805d0001 0x24425482db009d 0x284127854f0052)) (q (w 0x9741f985530bee 0x9601186b48043 0x18c1754027814a 0xa61bd853b045e) (w 0x1ba436282010d61 0xfcc5cb402d8d0e 0x17c02e802c8063 0x1bbc1e48504805b))))) (q (q (q (q (w 0x281401040378d0e 0x188400b40218002 0x1be41ea812e802f 0x180c3278017153e) (w 0x1bc437780a50046 0x1ac434380030d8a 0xb4000805d01a6 0xebc4ea8ad6802f)) (q (w 0x341bf813b0e66 0x406c805d01a6 0x1a411186aa8083 0x402e80410452) (w 0x5e00b86f48083 0x3432788d30801 0x95c01184790892 0x1b1437886f9014a))) (q (q (w 0x17406986b10006 0x2a7c00b86870002 0xb402e86f50082 0x1bd44ef86ee8007) (w 0x220200bc6eb0d0e 0x2e94153895702ba 0xe7428e84d90146 0x342020c00100ba)) (q (w 0x28c01981490562 0xe740208095003e 0xc00b401f8002 0x1be40a981e0802f) (w 0x1a1c36286f50de2 0x1bac00b80210083 0xb400f805d0006 0x146c0358b548007)))) (q (q (q (w 0x5e00084c10a8e 0x1e6409c800d14f5 0x147a006c4c1063e 0xd3441884bd00d2) (w 0x7c0008017001a 0x1a1c2c386ee801b 0xf400440178dd6 0xbc00b8351063e)) (q (w 0x7c00184c1001a 0x2940da4003805a 0x1ac434386c50dde 0x23c1e082ad00ba) (w 0xb404783dd005a 0x1b1401386f08013 0x402e86b10d0e 0x86034824c802f))) (q (q (w 0xb0a004c009002d 0x93c0bb85f714c6 0x54016805d0062 0x8403940278002) (w 0x9c119865f0782 0x17400481bb0dd6 0x1bba010c0030002 0x17435886c5036e)) (q (w 0x840dd8709004f 0x83c016805d0012 0x722010c003005a 0xac1e0807102ce) (w 0x58c127817f0bee 0xaa4207809b0032 0x2140198417107a 0x16fc0378ab1007e)))))) (q (q (q (q (q (w 0x6ec37580150a22 0x84001845701aa 0x24000802d00ba 0x2437580210082) (w 0xcbc566401980ba 0x14c04880370292 0xfcc5a888450dd6 0xf04000802d0cc2)) (q (w 0x12c24086b10086 0xc4402e80090376 0x9a00cc02d0032 0x1c24016805d0376) (w 0xc10780190012 0xe02f8017005a 0x1ad421d80230dfd 0x5f40fb40098002))) (q (q (w 0x8e40288584802f 0x10342018541064e 0x4012401983ba 0x402e85748043) (w 0x1c0418032804b 0x41ce837b04ca 0x2ba406485de800f 0x1f5c3698aed0d8e)) (q (w 0x169c05a86cd0daa 0x5240bc8491052a 0x28c04a883d12ae 0x41ce86b1003e) (w 0xa4a003c0070dd6 0xe74209894f03e2 0x17401280070002 0x284264851a800f)))) (q (q (q (w 0x41a285f70bd6 0xc15580258006 0x2b41b081d2804f 0xd2015ca9d0dd2) (w 0x15f42f486170ad2 0x1bc415b88b90046 0x2d40008a9d0dd2 0xc36786108047)) (q (w 0x614000837b0106 0xac377402d8006 0x1c01686f50d62 0xb600080d88057) (w 0x1bbc05a81d50df1 0x1ac4362802d0dd6 0xa2013c0270056 0x2c28980c307b6))) (q (q (w 0x41bd80bd0106 0x2d4004400b8006 0x1c013800b0dd6 0x9c0c186c50d62) (w 0x8438b400780ba 0x9e00085748017 0x1ac407280230dd5 0xf041f383eb0442)) (q (w 0x8e0138003004a 0x1bc4012c0b50041 0xf1c2bd40278d8a 0x1ba400886eb016a) (w 0x1be400f86c50d62 0xa601186ef0dea 0x1be437881530171 0x126c00086c50dde))))) (q (q (q (q (w 0x17437a80230052 0x400f82588047 0xa654e803a803f 0x7c37886c50936) (w 0x1baa015c0070046 0x1bc4015800d004a 0x8c003801f0d8a 0xa437840078d62)) (q (w 0x174003400d8d8a 0x1bac04f81fe800f 0x9c00680210076 0x3624d86c50de2) (w 0x3200fc40f000d 0x1c000801f000a 0x8fa002c05d0d62 0x1e00180010556))) (q (q (w 0x362e482cd0031 0x27c05a853b0dd5 0xfc4154800c8033 0xc01f883d0066) (w 0x21400c80090002 0x115c00085110b7e 0x1e3628005000e 0x8a437581dd02e9)) (q (w 0xa4c26a83930226 0x33c2e48239090e 0x1d428d830d07d6 0x541f98bbb0292) (w 0x2600280010006 0xfcc0098bbb0291 0xc00084810072 0x7406540098012)))) (q (q (q (w 0x16fc037800f07ce 0x115c00180010a22 0x3600280070012 0x17ac03783e71461) (w 0xc00985110b7e 0x115c006800100fe 0x1b140038009000a 0x4437440078d62)) (q (w 0x1be437a80e904fe 0x169a004c0070dde 0x41bd827f0182 0x1ba400b85a6801b) (w 0x41a007c4930bf2 0x1be40748001001a 0x2600480070dde 0xdec06087c51029))) (q (q (w 0x1692006c1dd0002 0x34374803f0d9e 0xdec00186f102a6 0x405382650002) (w 0x36004800508ae 0x2d433880210e49 0x3437580b50016 0x2e36280070012)) (q (w 0xa3c40283cd0515 0x1ec37a82fb08aa 0x2d405886eb0036 0x84188864d013e) (w 0x1bb40a9800f096a 0x437786f90de2 0x1c00480050006 0x17435886c50016))))))))) (q (w 0x1609880028003 0x19b434d89cb0dd9 0x4d4267856d081e 0x1ac400080050006) (w 0xbe 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h23 h32 h55 h59 h61 h80 h95 h96 h97 h110 h114 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u46 := (R u110 Z2329 110)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1286 u81 81),(R Z2302 u61 61),Z3763⟩,⟨Z402,(R Z1547 u96 96),Z2678,Z3919⟩,⟨Z660,(R u34 Z1917 34),(R (R Z2935 u59 59) u61 61),Z4112⟩,⟨(R u82 Z1011 82),Z2109,Z3465,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1363 u31 31) u59 59),(R u126 (R u110 Z2371 110) 126),Z3803⟩,⟨Z513,(R Z1768 u33 33),(R (R Z2722 u55 55) u61 61),Z3952⟩,⟨(R u95 Z764 95),Z1991,(R u126 Z2998 126),Z4153⟩,⟨Z1076,Z2172,Z3572,Z1076⟩⟩,⟨⟨(R u65 Z232 65),Z1404,(R (R Z2458 u16 16) u46 46),Z3839⟩,⟨Z546,(R u34 Z1810 34),(R u126 Z2781 126),Z3979⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2028,(R (R Z3120 u123 123) u128 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u23 Z1141 23),Z2223,Z3632,(R u23 Z1141 23)⟩⟩,⟨⟨(R u23 Z317 23),(R u95 Z1474 95),Z2610,Z3885⟩,⟨Z618,(R Z1875 u33 33),(R Z2883 u55 55),Z4059⟩,⟨(R (R Z964 u81 81) u87 87),Z2064,Z3323,(R (R Z964 u81 81) u87 87)⟩,⟨Z1242,Z2256,Z3718,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1297 18),(R (R Z2328 u111 111) u125 125),Z3773⟩,⟨(R u1 Z423 1),(R (R u95 (R Z1600 u87 87) 95) u96 96),Z2682,Z3928⟩,⟨Z666,(R u110 (R u98 Z1942 98) 110),Z2948,Z4122⟩,⟨(R u23 Z1027 23),(R Z2115 u97 97),Z3491,(R u23 Z1027 23)⟩⟩,⟨⟨(R u65 Z130 65),(R u95 Z1368 95),(R u63 Z2385 63),Z3810⟩,⟨Z522,Z1779,Z2733,Z3958⟩,⟨(R u80 Z808 80),(R (R Z2008 u111 111) u119 119),(R Z3015 u114 114),Z4160⟩,⟨(R u18 Z1089 18),(R Z2193 u59 59),Z3578,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1430,(R u110 (R u80 Z2476 80) 110),Z3858⟩,⟨Z554,(R u98 Z1829 98),(R u126 Z2788 126),Z4039⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2041,(R u126 (R u110 Z3220 110) 126),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2230,Z3641,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩,⟨⟨Z322,(R u95 Z1484 95),(R (R Z2620 u55 55) u59 59),Z3901⟩,⟨Z626,Z1882,Z2901,(R (R Z4067 u32 32) u96 96)⟩,⟨Z970,Z2076,Z3333,Z970⟩,⟨Z1251,Z2261,Z3724,Z1251⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1316 82),(R u110 Z2359 110),Z3787⟩,⟨(R u65 Z446 65),(R u98 Z1739 98),Z2692,Z3935⟩,⟨Z735,Z1958,(R (R Z2961 u123 123) u125 125),Z4129⟩,⟨(R u23 Z1039 23),(R u98 Z2145 98),Z3524,(R u23 Z1039 23)⟩⟩,⟨⟨(R Z191 u66 66),(R u95 Z1378 95),(R u63 Z2394 63),Z3823⟩,⟨Z529,Z1791,(R (R Z2750 u119 119) u125 125),(R (R Z3966 u32 32) u96 96)⟩,⟨(R u80 Z816 80),Z2013,(R Z3093 u59 59),(R u80 Z816 80)⟩,⟨(R u82 Z1109 82),Z2200,Z3591,(R u82 Z1109 82)⟩⟩,⟨⟨Z300,(R Z1443 u96 96),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3866⟩,⟨Z559,(R u98 Z1840 98),(R Z2802 u114 114),Z4045⟩,⟨(R u23 Z934 23),Z2045,(R u63 Z3235 63),(R u23 Z934 23)⟩,⟨(R u23 Z1192 23),Z2240,Z3670,(R u23 Z1192 23)⟩⟩,⟨⟨Z333,Z1506,(R Z2643 u119 119),Z3907⟩,⟨Z632,Z1893,(R (R Z2909 u119 119) u128 128),(R (R Z4073 u32 32) u96 96)⟩,⟨(R u18 Z983 18),Z2091,Z3341,(R u18 Z983 18)⟩,⟨Z1265,Z2269,Z3738,Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1329 82),(R u110 Z2364 110),Z3793⟩,⟨(R u65 Z452 65),Z1752,(R Z2699 u114 114),Z3945⟩,⟨(R (R Z749 u16 16) u31 31),(R Z1983 u55 55),(R u126 Z2992 126),Z4136⟩,⟨Z1069,(R u98 Z2157 98),Z3542,Z1069⟩⟩,⟨⟨(R u1 Z207 1),Z1394,(R u63 Z2401 63),Z3831⟩,⟨Z536,(R Z1796 u97 97),Z2756,Z3972⟩,⟨(R (R u80 Z826 80) u96 96),Z2019,Z3112,(R (R u80 Z826 80) u96 96)⟩,⟨(R u82 Z1120 82),(R Z2218 u111 111),Z3601,(R u82 Z1120 82)⟩⟩,⟨⟨(R u23 Z310 23),(R (R Z1469 u31 31) u61 61),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3881⟩,⟨Z564,Z1866,Z2876,Z4053⟩,⟨Z951,Z2053,(R u63 Z3272 63),Z951⟩,⟨(R (R Z1232 u87 87) u96 96),Z2252,Z3684,(R (R Z1232 u87 87) u96 96)⟩⟩,⟨⟨(R Z347 u87 87),(R u126 Z1533 126),Z2652,Z3913⟩,⟨Z638,(R Z1903 u97 97),Z2921,(R (R Z4077 u32 32) u96 96)⟩,⟨(R u82 Z1000 82),Z2100,Z3460,(R u82 Z1000 82)⟩,⟨Z1277,Z2294,Z3758,Z1277⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1288,(R u110 Z2307 110),Z3764⟩,⟨Z406,(R u127 (R u95 Z1592 95) 127),Z2679,Z3923⟩,⟨Z663,(R u98 Z1932 98),(R (R Z2938 u59 59) u61 61),Z4115⟩,⟨(R u82 Z1012 82),(R Z2111 u97 97),Z3467,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1364 u31 31) u59 59),(R u126 (R u110 Z2374 110) 126),Z3805⟩,⟨Z517,(R Z1769 u33 33),(R (R Z2724 u55 55) u61 61),Z3955⟩,⟨(R u80 Z804 80),Z1997,(R u126 Z3003 126),Z4154⟩,⟨(R u18 Z1077 18),Z2174,Z3574,(R u18 Z1077 18)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1420 u32 32),(R (R Z2459 u16 16) u46 46),Z3840⟩,⟨Z547,(R u98 Z1826 98),Z2782,Z4034⟩,⟨(R u82 Z906 82),Z2031,(R Z3121 u123 123),(R u82 Z906 82)⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2224,Z3633,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨Z318,(R u95 Z1475 95),(R (R Z2615 u55 55) u59 59),Z3886⟩,⟨Z621,(R Z1877 u33 33),(R Z2884 u55 55),Z4060⟩,⟨(R (R Z965 u81 81) u87 87),Z2065,Z3325,(R (R Z965 u81 81) u87 87)⟩,⟨Z1245,Z2257,Z3719,Z1245⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u18 Z1299 18),(R u110 Z2356 110),Z3774⟩,⟨(R u1 Z424 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2683,Z3929⟩,⟨(R (R Z695 u16 16) u46 46),(R u98 Z1943 98),Z2958,Z4124⟩,⟨Z1032,(R u34 Z2119 34),Z3495,Z1032⟩⟩,⟨⟨Z139,Z1370,(R u63 Z2388 63),Z3813⟩,⟨Z524,Z1780,Z2736,Z3959⟩,⟨(R u80 Z810 80),(R (R Z2009 u111 111) u119 119),Z3071,Z4163⟩,⟨(R u18 Z1094 18),(R Z2195 u59 59),Z3579,(R u18 Z1094 18)⟩⟩,⟨⟨Z244,Z1436,(R u80 Z2479 80),Z3860⟩,⟨Z556,(R u98 Z1836 98),(R u126 Z2793 126),Z4040⟩,⟨Z917,Z2042,(R u126 (R u110 Z3222 110) 126),Z917⟩,⟨Z1182,Z2233,Z3644,Z1182⟩⟩,⟨⟨Z328,(R u95 Z1487 95),Z2623,Z3902⟩,⟨Z628,Z1886,Z2904,(R (R Z4068 u32 32) u96 96)⟩,⟨(R u18 Z971 18),Z2077,Z3335,(R u18 Z971 18)⟩,⟨Z1254,Z2265,Z3733,Z1254⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1319 82),(R u126 (R u110 Z2361 110) 126),Z3789⟩,⟨(R u65 Z447 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2693,Z3936⟩,⟨(R Z746 u16 16),Z1965,(R (R Z2964 u123 123) u125 125),Z4130⟩,⟨Z1043,(R u110 (R u98 Z2148 98) 110),Z3538,Z1043⟩⟩,⟨⟨Z194,(R u95 Z1379 95),(R u63 Z2396 63),Z3826⟩,⟨Z530,Z1792,(R Z2751 u125 125),Z3969⟩,⟨(R u80 Z818 80),Z2014,(R Z3094 u59 59),(R u80 Z818 80)⟩,⟨(R u82 Z1113 82),Z2205,Z3593,(R u82 Z1113 82)⟩⟩,⟨⟨(R u23 Z306 23),(R Z1445 u96 96),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3868⟩,⟨Z560,Z1850,Z2859,Z4046⟩,⟨(R u23 Z935 23),Z2046,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u23 Z935 23)⟩,⟨Z1224,Z2241,Z3680,Z1224⟩⟩,⟨⟨Z335,Z1508,(R (R Z2645 u119 119) u123 123),Z3908⟩,⟨Z633,Z1894,(R (R Z2910 u119 119) u128 128),(R (R Z4074 u32 32) u96 96)⟩,⟨(R u18 Z985 18),Z2093,Z3384,(R u18 Z985 18)⟩,⟨Z1267,Z2271,Z3739,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1341,(R u126 (R u110 Z2365 110) 126),Z3799⟩,⟨Z455,Z1763,Z2700,(R (R Z3946 u32 32) u96 96)⟩,⟨(R u95 (R u80 Z753 80) 95),(R Z1984 u55 55),Z2994,Z4137⟩,⟨(R (R Z1070 u81 81) u87 87),(R u110 (R u98 Z2160 98) 110),Z3543,(R (R Z1070 u81 81) u87 87)⟩⟩,⟨⟨(R u1 Z211 1),Z1397,(R u63 Z2402 63),Z3832⟩,⟨Z541,Z1799,Z2757,Z3975⟩,⟨(R (R u80 Z827 80) u96 96),Z2020,Z3117,(R (R u80 Z827 80) u96 96)⟩,⟨(R u82 Z1121 82),(R (R Z2219 u111 111) u123 123),Z3603,(R u82 Z1121 82)⟩⟩,⟨⟨(R u23 Z314 23),(R (R Z1470 u31 31) u61 61),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3882⟩,⟨(R u80 Z597 80),Z1867,(R Z2880 u55 55),Z4054⟩,⟨Z952,Z2054,Z3317,Z952⟩,⟨(R (R Z1233 u87 87) u96 96),Z2253,Z3686,(R (R Z1233 u87 87) u96 96)⟩⟩,⟨⟨(R Z349 u87 87),(R u126 Z1535 126),Z2654,Z3914⟩,⟨Z652,Z1905,Z2932,Z4104⟩,⟨(R u82 Z1007 82),Z2102,Z3462,(R u82 Z1007 82)⟩,⟨Z1280,(R (R Z2297 u46 46) u61 61),Z3760,Z1280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1290 18),(R u110 Z2309 110),Z3765⟩,⟨(R u1 Z420 1),(R u127 (R u95 Z1595 95) 127),Z2680,Z3924⟩,⟨Z664,(R u110 (R u98 Z1936 98) 110),Z2946,Z4119⟩,⟨Z1021,(R Z2112 u97 97),Z3488,Z1021⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1366 u31 31) u59 59),(R u126 (R u110 Z2375 110) 126),Z3806⟩,⟨Z518,Z1777,(R (R Z2726 u55 55) u61 61),Z3956⟩,⟨(R u80 Z805 80),(R (R Z2005 u111 111) u119 119),(R u126 Z3004 126),Z4156⟩,⟨(R u18 Z1083 18),Z2179,Z3575,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1424,(R Z2460 u16 16),Z3841⟩,⟨Z548,(R u98 Z1827 98),Z2783,(R (R Z4035 u32 32) u96 96)⟩,⟨(R u82 Z907 82),Z2039,(R (R Z3122 u123 123) u128 128),(R u82 Z907 82)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2228,Z3635,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨(R u23 Z319 23),Z1478,(R (R Z2616 u55 55) u59 59),Z3895⟩,⟨Z622,Z1880,Z2897,Z4061⟩,⟨(R (R Z966 u81 81) u87 87),Z2070,Z3327,(R (R Z966 u81 81) u87 87)⟩,⟨Z1247,Z2258,Z3721,Z1247⟩⟩⟩,⟨⟨⟨Z88,(R u18 Z1303 18),(R u110 Z2357 110),Z3784⟩,⟨(R u65 Z441 65),(R u98 Z1735 98),Z2690,Z3930⟩,⟨(R u110 (R u80 Z701 80) 110),(R u110 (R u98 Z1948 98) 110),(R (R Z2959 u123 123) u125 125),Z4127⟩,⟨(R u23 Z1037 23),(R u34 Z2125 34),Z3496,(R u23 Z1037 23)⟩⟩,⟨⟨Z172,(R u95 Z1372 95),(R u63 Z2390 63),Z3816⟩,⟨Z525,Z1789,(R (R Z2747 u119 119) u125 125),Z3964⟩,⟨(R u80 Z812 80),(R (R Z2010 u111 111) u119 119),Z3088,(R u80 Z812 80)⟩,⟨(R u82 Z1103 82),(R Z2196 u59 59),Z3586,(R u82 Z1103 82)⟩⟩,⟨⟨Z262,Z1440,Z2488,Z3861⟩,⟨Z557,(R u98 Z1837 98),(R u126 Z2794 126),Z4041⟩,⟨(R u23 Z922 23),Z2043,(R u126 (R u110 Z3223 110) 126),(R u23 Z922 23)⟩,⟨(R u23 Z1186 23),Z2235,Z3651,(R u23 Z1186 23)⟩⟩,⟨⟨Z330,(R Z1498 u125 125),(R (R Z2641 u119 119) u123 123),(R (R Z3903 u32 32) u96 96)⟩,⟨Z630,Z1887,(R (R Z2906 u119 119) u128 128),(R (R Z4069 u32 32) u96 96)⟩,⟨(R u18 Z972 18),Z2080,Z3337,(R u18 Z972 18)⟩,⟨(R Z1259 u17 17),Z2266,Z3735,(R Z1259 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u82 Z1323 82),(R u110 Z2362 110),Z3791⟩,⟨(R u65 Z449 65),Z1746,(R Z2696 u114 114),Z3938⟩,⟨(R (R Z747 u16 16) u31 31),(R Z1979 u55 55),Z2965,Z4131⟩,⟨(R Z1048 u17 17),(R u98 Z2151 98),Z3539,(R Z1048 u17 17)⟩⟩,⟨⟨(R u1 Z205 1),(R u95 Z1384 95),(R u63 Z2398 63),Z3829⟩,⟨Z531,(R Z1794 u97 97),(R (R Z2752 u119 119) u125 125),Z3970⟩,⟨(R u80 Z821 80),Z2016,(R Z3096 u59 59),(R u80 Z821 80)⟩,⟨(R u82 Z1114 82),Z2211,Z3595,(R u82 Z1114 82)⟩⟩,⟨⟨(R u23 Z308 23),Z1447,Z2525,Z3875⟩,⟨Z561,Z1852,Z2870,Z4048⟩,⟨(R u23 Z936 23),Z2047,(R u63 Z3269 63),(R u23 Z936 23)⟩,⟨Z1227,Z2242,Z3682,Z1227⟩⟩,⟨⟨Z341,(R (R Z1522 u32 32) u62 62),(R (R Z2646 u119 119) u123 123),Z3909⟩,⟨Z634,Z1898,(R Z2911 u128 128),(R (R Z4075 u32 32) u96 96)⟩,⟨(R u82 Z997 82),Z2094,Z3427,(R u82 Z997 82)⟩,⟨Z1268,Z2275,Z3741,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1349,(R u126 (R u110 Z2367 110) 126),Z3800⟩,⟨(R Z510 u66 66),Z1764,Z2710,Z3949⟩,⟨(R u95 (R u80 Z756 80) 95),Z1985,Z2995,Z4138⟩,⟨(R (R Z1071 u81 81) u87 87),(R u98 Z2163 98),Z3553,(R (R Z1071 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z227 65),Z1398,Z2435,Z3835⟩,⟨Z542,(R u34 Z1801 34),(R (R Z2778 u50 50) u62 62),Z3976⟩,⟨(R (R u80 Z828 80) u96 96),Z2021,(R (R Z3118 u123 123) u128 128),(R (R u80 Z828 80) u96 96)⟩,⟨(R u23 Z1132 23),(R (R Z2221 u111 111) u123 123),Z3613,(R u23 Z1132 23)⟩⟩,⟨⟨Z315,(R (R Z1471 u31 31) u61 61),Z2594,Z3883⟩,⟨(R u80 Z608 80),Z1872,(R Z2881 u55 55),Z4055⟩,⟨Z953,Z2056,Z3318,Z953⟩,⟨Z1235,Z2254,Z3688,Z1235⟩⟩,⟨⟨(R u80 Z384 80),(R u126 Z1536 126),Z2656,Z3916⟩,⟨Z657,(R u34 Z1906 34),(R (R Z2933 u59 59) u61 61),Z4105⟩,⟨(R u82 Z1009 82),Z2103,Z3463,(R u82 Z1009 82)⟩,⟨(R Z1282 u81 81),(R (R Z2299 u46 46) u61 61),Z3761,(R Z1282 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u18 Z1293 18),(R u110 Z2311 110),Z3769⟩,⟨(R u1 Z421 1),(R u127 (R u95 Z1598 95) 127),Z2681,(R (R Z3925 u32 32) u96 96)⟩,⟨Z665,(R u98 Z1937 98),Z2947,Z4120⟩,⟨Z1023,(R Z2114 u97 97),Z3489,Z1023⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1367 u31 31) u59 59),(R u110 Z2377 110),Z3808⟩,⟨Z519,Z1778,Z2732,Z3957⟩,⟨(R u80 Z807 80),(R Z2006 u111 111),(R u126 Z3010 126),Z4158⟩,⟨(R u18 Z1087 18),(R Z2191 u59 59),Z3577,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1429,(R u110 (R u80 Z2474 80) 110),Z3854⟩,⟨Z551,(R u98 Z1828 98),(R u126 Z2787 126),Z4038⟩,⟨(R u82 Z910 82),Z2040,(R Z3123 u128 128),(R u82 Z910 82)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2229,Z3639,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩,⟨⟨(R u23 Z320 23),Z1481,(R (R Z2619 u55 55) u59 59),Z3897⟩,⟨Z624,Z1881,Z2898,Z4063⟩,⟨(R (R Z969 u81 81) u87 87),Z2074,Z3328,(R (R Z969 u81 81) u87 87)⟩,⟨Z1248,Z2259,Z3722,Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u18 Z1306 18),(R u126 (R u110 Z2358 110) 126),Z3786⟩,⟨(R u65 Z443 65),(R u98 Z1736 98),Z2691,Z3931⟩,⟨Z724,(R u98 Z1950 98),(R (R Z2960 u123 123) u125 125),Z4128⟩,⟨(R u23 Z1038 23),(R u34 Z2131 34),Z3500,(R u23 Z1038 23)⟩⟩,⟨⟨(R Z188 u66 66),(R u95 Z1373 95),(R u63 Z2392 63),Z3817⟩,⟨Z528,Z1790,(R (R Z2748 u119 119) u125 125),Z3965⟩,⟨(R u80 Z814 80),Z2011,(R Z3092 u59 59),(R u80 Z814 80)⟩,⟨(R u82 Z1107 82),Z2198,Z3589,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1441 u96 96),Z2499,Z3864⟩,⟨Z558,(R u98 Z1839 98),Z2795,Z4044⟩,⟨(R u23 Z924 23),Z2044,(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u23 Z924 23)⟩,⟨(R u23 Z1189 23),Z2236,Z3661,(R u23 Z1189 23)⟩⟩,⟨⟨Z331,Z1500,(R (R Z2642 u119 119) u123 123),Z3906⟩,⟨Z631,Z1892,(R (R Z2907 u119 119) u128 128),(R (R Z4070 u32 32) u96 96)⟩,⟨(R u18 Z974 18),Z2083,Z3339,(R u18 Z974 18)⟩,⟨(R Z1260 u17 17),Z2268,Z3737,(R Z1260 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1325 82),(R u126 (R u110 Z2363 110) 126),Z3792⟩,⟨(R u65 Z450 65),Z1751,(R Z2697 u114 114),Z3940⟩,⟨(R (R Z748 u16 16) u31 31),(R Z1982 u55 55),Z2969,Z4135⟩,⟨Z1058,(R u110 (R u98 Z2154 98) 110),Z3540,Z1058⟩⟩,⟨⟨(R u1 Z206 1),(R Z1391 u123 123),(R u63 Z2399 63),Z3830⟩,⟨Z532,(R Z1795 u97 97),Z2753,Z3971⟩,⟨(R (R u80 Z824 80) u96 96),Z2017,Z3111,(R (R u80 Z824 80) u96 96)⟩,⟨(R u82 Z1115 82),(R (R Z2217 u111 111) u123 123),Z3596,(R u82 Z1115 82)⟩⟩,⟨⟨Z309,Z1455,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3880⟩,⟨Z563,Z1854,Z2872,(R (R Z4050 u32 32) u96 96)⟩,⟨(R Z941 u17 17),Z2051,(R u63 Z3270 63),(R Z941 u17 17)⟩,⟨(R (R Z1229 u87 87) u96 96),Z2250,Z3683,(R (R Z1229 u87 87) u96 96)⟩⟩,⟨⟨Z344,(R (R Z1526 u32 32) u62 62),Z2647,Z3912⟩,⟨Z637,(R Z1900 u97 97),Z2912,(R (R Z4076 u32 32) u96 96)⟩,⟨(R u82 Z998 82),Z2096,Z3458,(R u82 Z998 82)⟩,⟨Z1274,Z2276,Z3756,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1355,(R u126 (R u110 Z2369 110) 126),Z3801⟩,⟨Z512,Z1765,(R (R Z2721 u55 55) u61 61),Z3951⟩,⟨(R u95 (R u80 Z758 80) 95),Z1988,(R u126 Z2997 126),Z4139⟩,⟨(R (R Z1072 u81 81) u87 87),Z2170,Z3560,(R (R Z1072 u81 81) u87 87)⟩⟩,⟨⟨(R u65 Z231 65),Z1403,(R (R Z2457 u16 16) u46 46),Z3837⟩,⟨Z545,(R u34 Z1802 34),(R (R Z2779 u50 50) u62 62),Z3977⟩,⟨(R (R u80 Z829 80) u96 96),Z2025,(R (R Z3119 u123 123) u128 128),(R (R u80 Z829 80) u96 96)⟩,⟨(R u23 Z1135 23),(R (R Z2222 u111 111) u123 123),Z3620,(R u23 Z1135 23)⟩⟩,⟨⟨(R u23 Z316 23),(R (R Z1473 u31 31) u61 61),Z2598,Z3884⟩,⟨Z615,(R Z1874 u33 33),(R Z2882 u55 55),Z4056⟩,⟨Z963,Z2063,Z3319,Z963⟩,⟨Z1239,Z2255,Z3716,Z1239⟩⟩,⟨⟨(R u80 Z387 80),(R u126 Z1546 126),(R Z2673 u50 50),Z3918⟩,⟨Z659,(R u34 Z1911 34),(R (R Z2934 u59 59) u61 61),Z4108⟩,⟨(R u82 Z1010 82),Z2106,Z3464,(R u82 Z1010 82)⟩,⟨(R Z1285 u81 81),(R (R Z2300 u46 46) u61 61),Z3762,(R Z1285 u81 81)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
