import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 11437260579666835849238) (lf 208914994790492) (lf 17314234374)) (node (lf 30238650327047) (lf 1630279) (lf 3408215) (lf 30238650327047)) (node (lf 18144022437905) (lf 7852499029) (lf 1277980) (lf 18144022437905)) (node (lf 15906218155) (lf 1810649) (lf 15906218155) (lf 15906218155))) (node (node (lf 1400987) (lf 11584834534455804051498) (lf 3514795) (lf 1400987)) (node (lf 7969822190145161576584) (lf 15638012103) (lf 3391851) (lf 7969822190145161576584)) (node (lf 160532187676712) (lf 119311441748167) (lf 1425454) (lf 160532187676712)) (node (lf 96218677297294) (lf 128108608643271) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 10671497359) (lf 499765) (lf 3162411) (lf 10671497359)) (node (lf 14698143899) (lf 630859) (lf 3539325) (lf 14698143899)) (node (lf 126456052383911) (lf 1794139) (lf 126457662455886) (lf 126456052383911)) (node (lf 32439284441139) (lf 1630362445917470794) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 1812127763) (lf 4228309023) (lf 3506491) (lf 1812127763)) (node (lf 18144022421519) (lf 647241) (lf 128652524994576) (lf 18144022421519)) (node (lf 58827831877675) (lf 6241869853) (lf 58827831877675) (lf 58827831877675)) (node (lf 12685058227) (lf 1666395641519816786) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 2617434119) (lf 101167352135846) (lf 778303) (lf 2617434119)) (node (lf 84023517546404981246148614) (lf 12027736546106405347334) (lf 3490139) (lf 84023517546404981246148614)) (node (lf 2214830105) (lf 14295916693) (lf 113260301500446) (lf 2214830105)) (node (lf 15906218125) (lf 63229100089443) (lf 15906218125) (lf 15906218125))) (node (node (lf 10537279629) (lf 846779546229620890) (lf 3211543) (lf 10537279629)) (node (lf 50029859676187) (lf 1663051) (lf 3482023) (lf 50029859676187)) (node (lf 12081004712) (lf 118761685926086) (lf 119858981978166) (lf 12081004712)) (node (lf 3288719377) (lf 127558852821158) (lf 3288719377) (lf 3288719377))) (node (node (lf 113810124972175) (lf 103916399599773) (lf 3408175) (lf 113810124972175)) (node (lf 121508719730843) (lf 7315628109) (lf 3441023) (lf 121508719730843)) (node (lf 11879653543) (lf 12765570287955624935450) (lf 128657222615126) (lf 11879653543)) (node (lf 11289920815357093109778) (lf 129758144512202) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 5570256915) (lf 4094042145) (lf 3408193) (lf 5570256915)) (node (lf 86441664369572614550765582) (lf 63227757764691) (lf 100065759117336) (lf 86441664369572614550765582)) (node (lf 102816082665643) (lf 14832853149) (lf 102816082665643) (lf 102816082665643)) (node (lf 12416622741) (lf 134706483585203) (lf 12416622741) (lf 12416622741)))) (node (node (node (lf 109962438312073) (lf 1515577) (lf 3195139) (lf 109962438312073)) (node (lf 118209782210711) (lf 127008023109831) (lf 3162467) (lf 118209782210711)) (node (lf 88521357631633) (lf 14832803989) (lf 128653464518686) (lf 88521357631633)) (node (lf 11142112670088899674150) (lf 133606435250403) (lf 11142112670088899674150) (lf 11142112670088899674150))) (node (node (lf 1171471) (lf 102816283967642) (lf 3490079) (lf 1171471)) (node (lf 50031738740763) (lf 129206509478091) (lf 3342709) (lf 50031738740763)) (node (lf 56628540203047) (lf 1777753) (lf 113262180548666) (lf 56628540203047)) (node (lf 3288670225) (lf 1908841) (lf 3288670225) (lf 3288670225))) (node (node (lf 13892968591) (lf 516155) (lf 3277107) (lf 13892968591)) (node (lf 8117288054694580748428) (lf 1695823) (lf 83572547584016) (lf 8117288054694580748428)) (node (lf 12416589993) (lf 120960977617098) (lf 1785946) (lf 12416589993)) (node (lf 102266796671155) (lf 1941613) (lf 102266796671155) (lf 102266796671155))) (node (node (lf 116560313417877) (lf 1441185969645944864) (lf 3547567) (lf 116560313417877)) (node (lf 87971601793174) (lf 12470512453668838203410) (lf 119856968712216) (lf 87971601793174)) (node (lf 15772016811) (lf 14832738461) (lf 15772016811) (lf 15772016811)) (node (lf 9002857885867424759956) (lf 134156727763122) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 1663117) (lf 101717107974297) (lf 3326211) (lf 1663117)) (node (lf 117659959279767) (lf 598087) (lf 3457383) (lf 117659959279767)) (node (lf 10805829777) (lf 12617996333166656897094) (lf 102266258800686) (lf 10805829777)) (node (lf 792729753094504590) (lf 1892455) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 25840603750407) (lf 4094124061) (lf 3260709) (lf 25840603750407)) (node (lf 12550643867) (lf 129207314800843) (lf 3219847) (lf 12550643867)) (node (lf 127005875314855) (lf 14564384921) (lf 133053390143546) (lf 127005875314855)) (node (lf 97318524493969) (lf 15638003880) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 792713258540826760) (lf 4228341815) (lf 3424567) (lf 792713258540826760)) (node (lf 8117414157133615890572) (lf 113813011087502) (lf 102264245534736) (lf 8117414157133615890572)) (node (lf 15637881001) (lf 120410617757850) (lf 1982578) (lf 15637881001)) (node (lf 7852171315) (lf 202317388120112) (lf 7852171315) (lf 7852171315))) (node (node (lf 47832447000599) (lf 1679561) (lf 3293511) (lf 47832447000599)) (node (lf 1318945) (lf 133055269994707) (lf 102265050841116) (lf 1318945)) (node (lf 4094042157) (lf 6376087583) (lf 4094042157) (lf 4094042157)) (node (lf 31339772698647) (lf 1675403390463148084) (lf 31339772698647) (lf 31339772698647))))) (node (node (node (node (lf 1543626759) (lf 11437260579116744491030) (lf 208914994790460) (lf 1543626759)) (node (lf 47830836371463) (lf 47834058006599) (lf 3490135) (lf 47830836371463)) (node (lf 2214846489) (lf 14564368595) (lf 95668115193886) (lf 2214846489)) (node (lf 12685025453) (lf 1810593) (lf 12685025453) (lf 12685025453))) (node (node (lf 1663131) (lf 11584834534455804051482) (lf 3547567) (lf 1663131)) (node (lf 7969822190145161560200) (lf 13490512009) (lf 3457387) (lf 7969822190145161560200)) (node (lf 1417385) (lf 119311441748119) (lf 102266795671606) (lf 1417385)) (node (lf 1450033) (lf 128108608413863) (lf 1450033) (lf 1450033))) (node (node (lf 11745239183) (lf 499757) (lf 3244331) (lf 11745239183)) (node (lf 120409073901723) (lf 6241755211) (lf 3359103) (lf 120409073901723)) (node (lf 3825541159) (lf 51133398278219) (lf 128656685744206) (lf 3825541159)) (node (lf 32439284424723) (lf 1630362445917470762) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 3422740499) (lf 4228243487) (lf 3522875) (lf 3422740499)) (node (lf 17044242358287) (lf 647185) (lf 1179664) (lf 17044242358287)) (node (lf 58827831894059) (lf 12839352759550854397980) (lf 58827831894059) (lf 58827831894059)) (node (lf 12148170901) (lf 1666395641519816754) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 110511187435657) (lf 101167352135830) (lf 25636356158) (lf 110511187435657)) (node (lf 100615985504407) (lf 118211393167559) (lf 3342685) (lf 100615985504407)) (node (lf 2214830097) (lf 14832836821) (lf 117658348077086) (lf 2214830097)) (node (lf 1433647) (lf 194620672491619) (lf 1433647) (lf 1433647))) (node (node (lf 13758505101) (lf 103366643826858) (lf 3359007) (lf 13758505101)) (node (lf 50031738724379) (lf 50033081294923) (lf 3391859) (lf 50031738724379)) (node (lf 1368103) (lf 118761685926038) (lf 126456051843126) (lf 1368103)) (node (lf 401455) (lf 1044962122311188646) (lf 401455) (lf 401455))) (node (node (lf 113811198713999) (lf 103916332548252) (lf 3457327) (lf 113811198713999)) (node (lf 121508719763613) (lf 14832738507) (lf 3473791) (lf 121508719763613)) (node (lf 12416524455) (lf 12765570287405265141786) (lf 1753174) (lf 12416524455)) (node (lf 102816619602099) (lf 129758144512170) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 5570453523) (lf 3825606689) (lf 3473729) (lf 5570453523)) (node (lf 86441664369572064459407374) (lf 63228026216531) (lf 102264782405656) (lf 86441664369572064459407374)) (node (lf 129204361732267) (lf 121510733455517) (lf 129204361732267) (lf 129204361732267)) (node (lf 16443187381) (lf 133605898215603) (lf 16443187381) (lf 16443187381)))) (node (node (node (lf 1171597) (lf 3825655861) (lf 3227907) (lf 1171597)) (node (lf 100066162573463) (lf 117661570236615) (lf 3309923) (lf 100066162573463)) (node (lf 10805829789) (lf 16443416725) (lf 133051511095326) (lf 10805829789)) (node (lf 11142112670088899674126) (lf 15705358563) (lf 11142112670088899674126) (lf 11142112670088899674126))) (node (node (lf 25840603766799) (lf 1548349) (lf 3522847) (lf 25840603766799)) (node (lf 10671595675) (lf 13893214411) (lf 3252619) (lf 10671595675)) (node (lf 10847144912192706764806) (lf 14564384981) (lf 119859250413626) (lf 10847144912192706764806)) (node (lf 401449) (lf 7047274569) (lf 401449) (lf 401449))) (node (node (lf 113811198828687) (lf 516151) (lf 3309875) (lf 113811198828687)) (node (lf 8117414157133615939732) (lf 43435743043599) (lf 85771570872336) (lf 8117414157133615939732)) (node (lf 11879653513) (lf 990912328639266970) (lf 128658296356966) (lf 11879653513)) (node (lf 133053122248883) (lf 893035) (lf 133053122248883) (lf 133053122248883))) (node (node (lf 1237015) (lf 1441185969377509408) (lf 3178821) (lf 1237015)) (node (lf 87971601793166) (lf 133605092925651) (lf 128653061865496) (lf 87971601793166)) (node (lf 15772115115) (lf 995415378645057692) (lf 15772115115) (lf 15772115115)) (node (lf 1499191) (lf 133605831098546) (lf 1499191) (lf 1499191)))) (node (node (node (lf 1269903) (lf 101717107875993) (lf 3350935) (lf 1269903)) (node (lf 1253401) (lf 5973286983) (lf 3309929) (lf 1253401)) (node (lf 10805813393) (lf 12617996333166656897046) (lf 113261375242286) (lf 10805813393)) (node (lf 96768768688294) (lf 1612345848116297798) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 43432789794823) (lf 499771) (lf 3309861) (lf 43432789794823)) (node (lf 14698127515) (lf 14698537163) (lf 3375485) (lf 14698127515)) (node (lf 127005875364007) (lf 119311441666201) (lf 1523770) (lf 127005875364007)) (node (lf 97318457409704) (lf 1925227) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 792721505079378060) (lf 4228341807) (lf 3522871) (lf 792721505079378060)) (node (lf 1302559) (lf 13893189774) (lf 113259361976336) (lf 1302559)) (node (lf 1400875) (lf 1810525) (lf 1400875) (lf 1400875)) (node (lf 4094107701) (lf 1990771) (lf 4094107701) (lf 4094107701))) (node (node (lf 30238650327059) (lf 1745097) (lf 3457359) (lf 30238650327059)) (node (lf 18144022470681) (lf 133055538430163) (lf 113260167282716) (lf 18144022470681)) (node (lf 7315365933) (lf 6376054863) (lf 7315365933) (lf 7315365933)) (node (lf 30239992635415) (lf 134706483601589) (lf 30239992635415) (lf 30239992635415))))) (node (node (node (node (lf 2617368583) (lf 101717107957911) (lf 208914994659388) (lf 2617368583)) (node (lf 47832447049751) (lf 56630687948871) (lf 3359067) (lf 47832447049751)) (node (lf 2214846481) (lf 14832804051) (lf 100066161770526) (lf 2214846481)) (node (lf 15906250925) (lf 14765719712) (lf 15906250925) (lf 15906250925))) (node (node (lf 1663147) (lf 11584834534455803985946) (lf 3383707) (lf 1663147)) (node (lf 1269787) (lf 15638143177) (lf 3375473) (lf 1269787)) (node (lf 1482921) (lf 119311441649815) (lf 113261912113206) (lf 1482921)) (node (lf 3288719405) (lf 127008828350631) (lf 3288719405) (lf 3288719405))) (node (node (lf 13892722831) (lf 499741) (lf 3309867) (lf 13892722831)) (node (lf 14698373275) (lf 761933) (lf 3383707) (lf 14698373275)) (node (lf 3825606697) (lf 12765570287955625001034) (lf 1687630) (lf 3825606697)) (node (lf 63225878470707) (lf 1630362445917274154) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 5570224147) (lf 4094107697) (lf 3350935) (lf 5570224147)) (node (lf 86441664369572614550798358) (lf 1728595) (lf 85772107743256) (lf 86441664369572614550798358)) (node (lf 1342130966160048171) (lf 14832853205) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 16443154611) (lf 1666395641519685682) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 110512261243017) (lf 101167352037526) (lf 3162371) (lf 110512261243017)) (node (lf 118208171548823) (lf 127007486189767) (lf 3318163) (lf 118208171548823)) (node (lf 2214797329) (lf 16443449557) (lf 119857371365406) (lf 2214797329)) (node (lf 26941189349391) (lf 194621209362531) (lf 26941189349391) (lf 26941189349391))) (node (node (lf 13758603405) (lf 103366643826842) (lf 3408159) (lf 13758603405)) (node (lf 32437673615379) (lf 58829979639883) (lf 3424627) (lf 32437673615379)) (node (lf 30239724216359) (lf 118761685827734) (lf 128655075131446) (lf 30239724216359)) (node (lf 3288719377) (lf 127558852591782) (lf 3288719377) (lf 3288719377))) (node (node (lf 11745353871) (lf 103916332482716) (lf 3522863) (lf 11745353871)) (node (lf 121508719730837) (lf 15906480331) (lf 3506559) (lf 121508719730837)) (node (lf 11342766217) (lf 121510733439179) (lf 126458467762266) (lf 11342766217)) (node (lf 133602945179827) (lf 129758144315562) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 99516339658901) (lf 1441185969646010416) (lf 3506497) (lf 99516339658901)) (node (lf 88521357615255) (lf 50033618214931) (lf 113259898847256) (lf 88521357615255)) (node (lf 12550791339) (lf 121510733389981) (lf 12550791339) (lf 12550791339)) (node (lf 12685058197) (lf 134156727894226) (lf 12685058197) (lf 12685058197)))) (node (node (node (lf 1269901) (lf 3825655849) (lf 3285391) (lf 1269901)) (node (lf 117658348617879) (lf 126457663258823) (lf 3342691) (lf 117658348617879)) (node (lf 88521357598865) (lf 1761367) (lf 1294366) (lf 88521357598865)) (node (lf 11142112670088899641358) (lf 16242229475) (lf 11142112670088899641358) (lf 11142112670088899641358))) (node (node (lf 43432789811215) (lf 4094124085) (lf 3178789) (lf 43432789811215)) (node (lf 102815008792731) (lf 129207314784459) (lf 3449251) (lf 102815008792731)) (node (lf 100617059377319) (lf 119311441764505) (lf 126456320278586) (lf 100617059377319)) (node (lf 401425) (lf 1621353597059530792) (lf 401425) (lf 401425))) (node (node (lf 6493974569610265067656) (lf 516143) (lf 3326259) (lf 6493974569610265067656)) (node (lf 8117414157133615939724) (lf 12322848423038629232654) (lf 86871082516496) (lf 8117414157133615939724)) (node (lf 15637815465) (lf 120960977617050) (lf 1884262) (lf 15637815465)) (node (lf 133053390684339) (lf 892973) (lf 133053390684339) (lf 133053390684339))) (node (node (lf 30238650343447) (lf 1441184869865881632) (lf 3293509) (lf 30238650343447)) (node (lf 87971601760398) (lf 133605361377491) (lf 1245208) (lf 87971601760398)) (node (lf 3288703019) (lf 6376087639) (lf 3288703019) (lf 3288703019)) (node (lf 31339772796967) (lf 2007157) (lf 31339772796967) (lf 31339772796967)))) (node (node (node (lf 1400975) (lf 101716906541208) (lf 3449251) (lf 1400975)) (node (lf 7969714099905612644488) (lf 860233) (lf 3342697) (lf 7969714099905612644488)) (node (lf 10805780625) (lf 12617996333166656798742) (lf 117659421818926) (lf 10805780625)) (node (lf 96768768688270) (lf 1612345848116297766) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 43433863667727) (lf 4094124085) (lf 3326245) (lf 43433863667727)) (node (lf 120409073885339) (lf 15772278987) (lf 3391869) (lf 120409073885339)) (node (lf 100067236446375) (lf 14564368537) (lf 117661569302606) (lf 100067236446375)) (node (lf 97318323159184) (lf 59930564976683) (lf 97318323159184) (lf 97318323159184))) (node (node (lf 792721505079378056) (lf 4228341791) (lf 3359035) (lf 792721505079378056)) (node (lf 18144022454295) (lf 13893157006) (lf 119856431841296) (lf 18144022454295)) (node (lf 32438747504683) (lf 6241869909) (lf 32438747504683) (lf 32438747504683)) (node (lf 7852204085) (lf 64329148555315) (lf 7852204085) (lf 7852204085))) (node (node (lf 47830836371475) (lf 1745101) (lf 3490127) (lf 47830836371475)) (node (lf 18144022470673) (lf 5973385299) (lf 119857237147676) (lf 18144022470673)) (node (lf 11879686315) (lf 6376054815) (lf 11879686315) (lf 11879686315)) (node (lf 11437260579666835947558) (lf 16443408564) (lf 11437260579666835947558) (lf 11437260579666835947558))))) (node (node (node (node (lf 4764852231) (lf 100617327796375) (lf 208914457788476) (lf 4764852231)) (node (lf 47832446984199) (lf 47834057990151) (lf 3391835) (lf 47832446984199)) (node (lf 18143888220177) (lf 16443416787) (lf 102265185058846) (lf 18143888220177)) (node (lf 15906349229) (lf 1859683) (lf 15906349229) (lf 15906349229))) (node (node (lf 909820593553129612) (lf 11584834533905444192282) (lf 3244303) (lf 909820593553129612)) (node (lf 32437673631771) (lf 15638012041) (lf 3457393) (lf 32437673631771)) (node (lf 1482925) (lf 118211661586583) (lf 117659958689846) (lf 1482925)) (node (lf 3288719401) (lf 127558852821190) (lf 3288719401) (lf 3288719401))) (node (node (lf 96217938927759) (lf 103916399665309) (lf 3359023) (lf 96217938927759)) (node (lf 981886983952629915) (lf 893005) (lf 3408255) (lf 981886983952629915)) (node (lf 7046897705) (lf 12765570287955625000986) (lf 119861129461846) (lf 7046897705)) (node (lf 11289920813158069854226) (lf 130307900137643) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 3422773267) (lf 4094107681) (lf 3375425) (lf 3422773267)) (node (lf 86441664369572614550798350) (lf 50033618231379) (lf 86871619387416) (lf 86441664369572614550798350)) (node (lf 1342130966965354539) (lf 14832853197) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 12685090997) (lf 1666395090623021106) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 109962438246537) (lf 100617260679318) (lf 3187075) (lf 109962438246537)) (node (lf 118209782161559) (lf 127008023060679) (lf 3514795) (lf 118209782161559)) (node (lf 88521357631641) (lf 16443482325) (lf 126454441230366) (lf 88521357631641)) (node (lf 25841409253391) (lf 194621209395299) (lf 25841409253391) (lf 25841409253391))) (node (node (lf 112710479126669) (lf 103366643761306) (lf 3473695) (lf 112710479126669)) (node (lf 50029859659795) (lf 120410416455883) (lf 3309941) (lf 50029859659795)) (node (lf 30239724199943) (lf 118211594469526) (lf 1490998) (lf 30239724199943)) (node (lf 401453) (lf 127008761233574) (lf 401453) (lf 401453))) (node (node (lf 13892837519) (lf 103915929829532) (lf 3162419) (lf 13892837519)) (node (lf 6936696433977169445004) (lf 15906611405) (lf 3539327) (lf 6936696433977169445004)) (node (lf 15637749927) (lf 121510733439131) (lf 128657491050586) (lf 15637749927)) (node (lf 133603213631667) (lf 129207784521898) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 116560313385109) (lf 1441185969646010400) (lf 3522881) (lf 116560313385109)) (node (lf 88521357582479) (lf 63227757748243) (lf 117657945423896) (lf 88521357582479)) (node (lf 129205167055019) (lf 14832803997) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443220149) (lf 134156727894194) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 1400973) (lf 3825655833) (lf 3293443) (lf 1400973)) (node (lf 117659959230615) (lf 126458200129735) (lf 3424615) (lf 117659959230615)) (node (lf 10805829785) (lf 47834326425623) (lf 100067235512366) (lf 10805829785)) (node (lf 11142112669538808283150) (lf 16242262243) (lf 11142112669538808283150) (lf 11142112669538808283150))) (node (node (lf 43433863553039) (lf 4094124077) (lf 3227941) (lf 43433863553039)) (node (lf 120407194837147) (lf 14698520779) (lf 3187075) (lf 120407194837147)) (node (lf 127005338443943) (lf 14564384969) (lf 128655343566906) (lf 127005338443943)) (node (lf 97318524526737) (lf 128108541313192) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 720655664502898824) (lf 516127) (lf 3359031) (lf 720655664502898824)) (node (lf 8117414155484147122316) (lf 13893189830) (lf 95667175669776) (lf 8117414155484147122316)) (node (lf 12416524425) (lf 120960977551514) (lf 1917034) (lf 12416524425)) (node (lf 3825639475) (lf 15906472108) (lf 3825639475) (lf 3825639475))) (node (node (lf 47830836387863) (lf 178126521466952) (lf 3342661) (lf 47830836387863)) (node (lf 87421510402190) (lf 119861130461395) (lf 86871887822876) (lf 87421510402190)) (node (lf 4094009387) (lf 6376087631) (lf 4094009387) (lf 4094009387)) (node (lf 31339772796951) (lf 7852679253) (lf 31339772796951) (lf 31339772796951)))) (node (node (node (lf 1663119) (lf 1531963) (lf 3482023) (lf 1663119)) (node (lf 7969822190145161576596) (lf 14564270279) (lf 3359083) (lf 7969822190145161576596)) (node (lf 368681) (lf 12617996332616565440534) (lf 119858445107246) (lf 368681)) (node (lf 96768768655502) (lf 1612345298024710182) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 9961593105863934074886) (lf 4094124061) (lf 3162407) (lf 9961593105863934074886)) (node (lf 12550660251) (lf 15772377291) (lf 3416479) (lf 12550660251)) (node (lf 126455515512999) (lf 14564270233) (lf 119860592590926) (lf 126455515512999)) (node (lf 1466419) (lf 58830516477995) (lf 1466419) (lf 1466419))) (node (node (lf 792721505079361672) (lf 4228309039) (lf 3391803) (lf 792721505079361672)) (node (lf 18144022454287) (lf 647245) (lf 126453501706256) (lf 18144022454287)) (node (lf 58827026571307) (lf 6241869901) (lf 58827026571307) (lf 58827026571307)) (node (lf 12416622771) (lf 64329148424243) (lf 12416622771) (lf 12416622771))) (node (node (lf 47832446984211) (lf 14228750536) (lf 3342675) (lf 47832446984211)) (node (lf 2214846493) (lf 6241853525) (lf 128653330300956) (lf 2214846493)) (node (lf 12684992683) (lf 6375989279) (lf 12684992683) (lf 12684992683)) (node (lf 11437260579666835947542) (lf 7852630077) (lf 11437260579666835947542) (lf 11437260579666835947542))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x135a2adc2f50651 0xcaa26bc1b50356 0x10aa1f4c20b07d2 0x1576233842b898a) (w 0x119a2afc01d05b5 0x2c40724561898a 0x12c16d456384ae 0x11be211846e8acb)) (q (w 0x10c4139842108d9 0x15a61c883a68acf 0x111a2b5c33b04fd 0x94c28b456d898a) (w 0x1334205451784aa 0x15be2188421099b 0x130c205457181d2 0x131422e4573884a))) (q (q (w 0x11d4246843a88bb 0x12622bac2770242 0x15de1cf8499883e 0xb5a223c561088d) (w 0xa0416b4579864e 0x15f6108820a8af7 0xee22bfc29105ad 0xbd41a84581829e)) (q (w 0xb5c00f82dc8b07 0x3ca2c3c2910b0b 0x6c16d45898046 0x163615d83570b17) (w 0x1292219c4230865 0x6ac139458f8ada 0x112c254842e8b23 0x164e14082dc885f)))) (q (q (q (w 0x1656137823909f9 0x83a2cbc0730415 0x39a2ccc39f0256 0x58c0c9459b8162) (w 0x167e08c80f48b3b 0x71c21a84b7089d 0x24407b444f8242 0x168e11d826c8b43)) (q (w 0x119a0f5c1eb07f9 0x4ec1d445a588ba 0x16a604680f48b4f 0x3ca2d5c08d01e1) (w 0x94413845ad80a6 0x11ee254847a8b5f 0x116223ec48f08f9 0x12fc234441d883a))) (q (q (w 0xdd42864459897a 0x16ce26284848b63 0x10b42dac4bf08bd 0x16e62d984ba8b6f) (w 0x15aa264c4c90815 0xdec2a3456b866a 0x107c22545bb86ee 0x16fe23581950b7b)) (q (w 0x14f22e0c56d0975 0x142a2e1c50906fa 0x170e2e1837f06f6 0x119c22bc4c508ad) (w 0x12a426545c58402 0x654225c40b0896 0x1136211844c8b8f 0x12f22e4c13b041d))))) (q (q (q (q (w 0x108421845cb897e 0x10c602780f28843 0x11422e6c0530339 0x105621c81c9082a) (w 0x106e090841b0879 0x141221cc2bb06ad 0x134079443d84a6 0x8b4010822a88a3)) (q (w 0x13c026851a8b9f 0x2fc02680f68a37 0x174e0b783cc8ba3 0xf2a2eac05301ed) (w 0x16fc13845d78722 0x121e25f84868bb3 0xa4416e44818902 0x140c1be851c8bb7))) (q (q (w 0x140c12e85188a3b 0x98c12d85068a33 0x16c428545198a32 0xdf41bc85468b63) (w 0x4ec0d045478b62 0xa5c2eec0250b63 0x177e02882dd05b6 0x102c13885610985)) (q (w 0x6822b0c2450987 0x95428145e182da 0xde42a845e384ae 0xdfc2a245e58a2a) (w 0xdf42a545e78a2a 0x159c07445e98a2a 0xe24288456784ae 0x78e0f180708bd7)))) (q (q (q (w 0x1442f6c16d0339 0x65421780e88bdf 0x107c253442f84c6 0x127e262849e883f) (w 0x129e11f81630449 0x10240d485bf04e5 0x163e2c783d8898b 0x152256c4b50959)) (q (w 0x3c22dfc017003a 0x1312087c08d021e 0x127c25d44c58262 0x8b22f9c3c10be3) (w 0x88a2fac1df03ce 0x10322d2c26f0b4a 0x421a85f7896e 0x57e0af85f98242))) (q (q (w 0x9c2255c4bf0955 0x2223c193088e 0xb6a206c40f081a 0x12fc224440f8576) (w 0x85c27a444988be 0x14ec0b185208bf7 0x108e21184628bfb 0x12ea1cfc131073d)) (q (w 0x8c1e7446388ba 0xae416d45ff8042 0x7400f83ce8c03 0x181614582d68c07) (w 0x672251c4a90945 0x672254c17f0306 0x71411146078292 0x128625f84a08c13)))))) (q (q (q (q (q (w 0x101a305c4230441 0xa2c196460d87a6 0xbd41ac460f866e 0x125e25a84968c23) (w 0x82a25ac58f0329 0x9fa2c7c13f0296 0xd9c1a8461386ce 0x185e185827e8c2b)) (q (w 0x6f230cc05305b5 0xcdc13f461b824e 0x87230fc3330c3b 0xc1413f421d8246) (w 0x188e1b286128c43 0x3ca312c1bf0461 0x8c16d46278706 0x101a315c6270c53))) (q (q (w 0x128c1e245f38be6 0x64c2e084068c5b 0x1706204816307a6 0x101a317c58f041d) (w 0x11ca212c4250976 0x11ce13b80010bee 0x17de0e081c30bf1 0x1542318c1ef07f9)) (q (w 0x3ca319c54506ee 0x73c10746358082 0x14fc1ba853c8c6f 0x73c118453d8b76) (w 0x10408c80f28b77 0x18ee02780f48c73 0xfb231ec2f50655 0xae416b463f861e)))) (q (q (q (w 0x105620a81208c83 0x190e0d1819d09ad 0x19161ac82cb06a9 0xd14323c487098d) (w 0xaac23946498816 0xd5401183508557 0xd1421284848c97 0x12161e983c0884b)) (q (w 0x193617682e708e5 0xcf619f833d04fd 0x193e0f281ef0455 0x194612e80a701c9) (w 0x3f626880fd09c9 0x682329c291065d 0x8c2c546078c0e 0x3e0ab800e8b17))) (q (q (w 0x3ca32ac11501e9 0x73c1f746298c52 0x196605b80f28caf 0x16ea16cc03105b1) (w 0xa402b465b82e6 0x15be2b785628cbb 0x131a32fc4c70815 0x102c25ec4bd097e)) (q (w 0x9da200c401098f 0x12ec201447788ee 0x198e02780f68cc3 0x102a22cc459080d) (w 0x11416d44cb8996 0x199e14b82d68ccb 0x120a334c0f901e1 0x12f42034483891e))))) (q (q (q (q (w 0x108c26744bd8816 0x116a113c40b044e 0x7fc267845b88e2 0x7c07944718816) (w 0x19b608e83848cd7 0xf5a337c23f0445 0xa5419446718246 0x19d60f283fc8ce7)) (q (w 0x4fa33bc13f0411 0xfca33cc209024a 0xe4433ac3ed0cea 0x19f604280e48cf7) (w 0xea233fc2950659 0x841ab46818272 0x16041d74683879e 0x12fc32f4581874e))) (q (q (w 0x12fe112845f88be 0xf3a0f7c1ef0459 0xe442afc2bd0abe 0x185615a86148d0b) (w 0xd221dbc14f076d 0x11d413b46878162 0x11d61c383ec84ef 0xd62244c48f0911)) (q (w 0x2140ff448f818a 0x1a2e19986728d13 0xf2c346c0250791 0x1a4605f80f08d1f) (w 0xd1a22fc45f0445 0x191c1a34693814a 0xe4434646478816 0x6c07a468d8bae)))) (q (q (q (w 0x1a5e01a80e68d2b 0x158a318c30f0c61 0x9442d1456386f2 0x19f6130867c8b47) (w 0x2315c04f0c55 0x10640004417882e 0x104620880008833 0x482000c4130001)) (q (w 0x10dc0904413886a 0x48621d8120886b 0x1242205c4cf0815 0x12dc21f4437896e) (w 0x10fe25b84408877 0x2208c4b90821 0x12cc21a40018966 0x11062468478886b))) (q (q (w 0x9da20bc48d082d 0x119422a4277891a 0x1066232841888ab 0x129a232c37d0cf9) (w 0x2ac337447984b6 0x124611c826e891b 0x114a253c57308cd 0xadc1ab4453882e)) (q (w 0x12ce1578666856f 0xfca25bc3050c7d 0x106a183c3ef060e 0x16e41a444b98486) (w 0x8fc1b080ab080e 0xa1c1418472899f 0x11d6172847488e7 0x16e606a81ed00dd))))))) (q (q (q (q (q (q (w 0x119c2d7463f81a2 0xb84326466f8856 0x106423f464d8076 0x1a6617283f08cfb) (w 0x12f22bac1610ae9 0x6fc2be44bd87a6 0x133421080e48afb 0x1a76237826e8d37)) (q (w 0x10961e982ad0849 0x9d234fc4a704dd 0xd1a13ac4c108de 0xf7e202848d07be) (w 0xf3c246c18107ad 0x165e0df85968d43 0xd5a351c2830555 0x45c2d4466b8cd6))) (q (q (w 0x1a96027840e8b53 0xf7a353c2e50655 0xd1a1efc3610156 0x1922354c0a906c2) (w 0x2341954649855a 0x1ab617d83288d57 0xf22357c08d0659 0xafc1ab46b18722)) (q (w 0xd5a35ac0bb0d67 0xb0c1e046b7803e 0x106c24e42c98592 0x1ae61478328893b) (w 0x1a0a35dc0bb0c21 0xa841d44683857e 0x7ac33c46bd875e 0x7840e9467987fa)))) (q (q (q (w 0x1afe11881d3845e 0x9ca360c0b9045d 0x129c2d746c388ce 0xe12362c23b094f) (w 0xa3c35646c78672 0x73c2e746c984f6 0x1b360e782088d97 0x1b3e1b6836b04fd)) (q (w 0xf241e782cf0919 0x10d42218164891b 0x10d609e83a882cb 0x83c10681df03a9) (w 0xbbc03e831e8887 0x1b4e17c83508da3 0x16ba36ac23b04dd 0x12b41f046d78476))) (q (q (w 0xe1c1e543e18992 0x1b6e0e7822c8db3 0x199a1efc23f07bd 0xb5a36ec2d7053e) (w 0x2cc07946df8576 0x1b8e15d857e8dc3 0x106e0d781b30835 0x113a372c08501d1)) (q (w 0x4fc106444f83ae 0x1ba615e82da8dcf 0x9de13b84af07f1 0x1ba2257c2cb0c2d) (w 0x2142b14617808a 0x1bb614585848dd7 0x1602310c2cb0c41 0xc6a377c3a7054a))))) (q (q (q (q (w 0x15ac35746f185d6 0xc6617583188d5f 0x12061a28481063d 0x3d2379c1bf0411) (w 0xe442c046f58116 0xff409383d68def 0x1bee0b6822e8df3 0x129a37ec0410dc1)) (q (w 0xe441e744a78472 0x25e04b80f68dff 0xb6a380c1730461 0x91c094470380a2) (w 0x69c20947058492 0x2bc20b4707834a 0xdc41b7827e8e13 0x8bc0f082308e17))) (q (q (w 0xc3418183ec8e1b 0xc0c17b430d8722 0x181c0a081a08e1f 0xc2e18586128283) (w 0x2d4309c11301e5 0x1c4e02982dc8e23 0x1a8635883910d41 0x183223ac4750909)) (q (w 0x118e11f847908c6 0x60c23cc1e1049d 0x1c5e10382308e2b 0x7422e2c5c504e5) (w 0x1c661f983ed03ca 0x3ca38dc0210341 0xa7c14a471d8182 0xfca197c32f0656)))) (q (q (q (w 0x7941f9471f85ea 0x17e20f2c2f507da 0x7441f9472182ee 0x16820f2c2f503ca) (w 0x4ec1064723809a 0xa4401281408e4b 0x4f2393c2dd05b6 0xe9e1d383af029e)) (q (w 0x882394c2cf07ad 0x9fa224c1930892 0xa441d3472b851e 0x52c0ea820a8e5b) (w 0x110e221813f024a 0x104a397c3d10799 0x12ac1f2443f887e 0x12ae226819087cb))) (q (q (w 0xb72398c1c503f9 0xa3c1d34325864a 0x1cd60c383d68e67 0xcb239bc3b107b1) (w 0x10242244739851e 0xbe418283568893 0x1bca39ec48f0e77 0x108c0c882210256)) (q (w 0x8f4110473f889a 0x154211ec2590382 0xa7c14b425986ea 0xf2c16683ce8e83) (w 0x14c417184d8859b 0xdc01e84d48e87 0x142401984da806f 0xf42b84037806e)))))) (q (q (q (q (q (w 0x1d1e042831a8e8b 0xb341e58735045d 0x8ec305840a8e6b 0x1d2600d819c8c17) (w 0x1d360b4874b845e 0xbea21ec2570879 0x18323a7c34f060a 0x914085836104ea)) (q (w 0xfbc18381ea84eb 0x1d4635e829283d7 0xea23a9c391075d 0x79c11547558722) (w 0x5440a5819a8eaf 0x1d6e18282f68eb3 0x5a60b484a9045d 0x8ba3abc1df0ead))) (q (q (w 0x7407b40c38186 0x74117475d8122 0x14aa3afc0bf01e6 0x7c30847618712) (w 0x1d96129852e8ec7 0x134a34cc3f50d31 0x14a23b3c4fb05c6 0x9ec1b9476984a6)) (q (w 0xf4c288476b84f2 0x1dbe049832a8edb 0x1d360c381850e99 0x8ac11881830e91) (w 0x1dc615683488457 0x1ab23b9c0bd06a9 0x58c1e14775852a 0xa9414f85688eef)))) (q (q (q (w 0x1dee09c81d08ef3 0x6240c380d709ed 0x35e1e883d7099e 0x832267c3b90869) (w 0xafc17b477d82b2 0xe4413d828f0cea 0x1d340e784348eff 0x4a41dc80d70a0e)) (q (w 0x9fc18384b70796 0xc4c3388391059a 0xa4c17983ed07f6 0xafc28683770046) (w 0xf2c166877f04fe 0x14241c882a9004a 0x9f435040d78d0a 0xfbc0f583e88627))) (q (q (w 0x4941dc8435039a 0x4e43be83a887d3 0xff409483ef03a2 0x19d4193832107d2) (w 0x5c40b982930626 0xf3c35881810d0a 0x162189c39101ae 0x65c0c880370346)) (q (w 0x5c28185190896 0x56c301817102e6 0x170c15180d7079e 0x1af4095828f0d0a) (w 0x74200bc3910626 0x9e435040d7841a 0xebc0a780250772 0xc4e00b85690722))))) (q (q (q (q (w 0x49c09d874d03a1 0xdc0d684b483a3 0x180c15e805909aa 0x4ac2b483b10a32) (w 0xf441e78017075e 0x140c1c883130796 0x1640e783a680b3 0xa9c1fe83ef03a2)) (q (w 0xebc0a783b904f6 0x61409380170ad2 0xf2c16683d70312 0x93200bc3910626) (w 0x132a02cc24b024e 0x12020e8c3890aee 0xa84339424b85d6 0x740cd424d8652))) (q (q (w 0x7560ea82088337 0x67a153c0510e4d 0x5c289419b8336 0xc4e05f85a0802f) (w 0x1492190c04d0bd9 0xcdc18543e9807a 0xc8e191870e8617 0x1d1a1f6c3790d0d)) (q (w 0xdd437843fb86fa 0x12d61bc86a88903 0x166a281c37f0d2d 0xdf4368437986f2) (w 0x14661be86e48a27 0x111a259c2790965 0x944362444784aa 0x166e128860a8aef)))) (q (q (q (w 0xde212dc25b0e7d 0xdd418c425d84ba 0xde613085188633 0x9d228cc3770c91) (w 0xdd41254275836a 0x4213803e8497 0xc1c1fe83ee8003 0xdd61498568807f)) (q (w 0xb6a02cc05903e1 0x843a441f1804a 0xea435e83b887fb 0x17b617184e2884f) (w 0x22c078460b8a8a 0x127624e83b48c93 0xf5a2cfc0470b3d 0xeba338c3cb059a))) (q (q (w 0x23c10543af8ea2 0x1a1e0e781ea8d0b 0x1b3401f81390725 0xdc430f4697839e) (w 0x1b16011822e8d53 0x123a368c0bd06ad 0x72c114448f857e 0xb7c23b46e5848e)) (q (w 0x1b9605c86e485bf 0x1bc633881850795 0x109a387c1ad09a9 0x740f8415582aa) (w 0xd1c34c840483e3 0x15cc24484bb0d33 0x1d640944727899a 0x7bc32b473f8eae)))))))) (q (q (q (q (q (q (q (w 0x84012861083df 0xf4c12284068e8f 0xca41a682d68e93 0xd9413f828b0c3e) (w 0x10242e2474d86ce 0x150409885248b8b 0x21403a84ee8a4b 0x1506128873089df)) (q (w 0x149a398c0a909f1 0x1de27784e900ee 0x102a1e2c2a90789 0x4c42aa44ab8956) (w 0xa942ad44e98a5e 0xaec12642a58542 0x12bc25b855b0742 0x191430882a504fe))) (q (q (w 0x132a126c2f506aa 0x21410042a584a2 0x13be39081908743 0x9c222fc25108bd) (w 0x70c10145278356 0x10be01e842e8387 0x12c2322c2570a29 0x7640e383f908aa)) (q (w 0x14b40988552838f 0x168a0ecc1950b3a 0x5440dd445588b2 0x1d461e9877688b3) (w 0x16c02b81530375 0x1d5e0e783f08377 0x16a093c1270439 0x12e20c2c189030a)))) (q (q (q (w 0x61c3a541898482 0x5bc1e586710de2 0xb6c0ad83c4843b 0x193a1e2c04b033a) (w 0x59c0c843cb8042 0xfc0b9864e8973 0x66a327c657039e 0x162c31a419b8276)) (q (w 0x169c09d81548ce3 0x1409941558336 0x8aa002c1910326 0x44c3af413382da) (w 0x104c21d80048457 0x49c0b6873e800b 0x169e02380f28877 0xf0a3a5c1710339))) (q (q (w 0x84437947598946 0xaec38146f38276 0x1df60b682308eef 0x1dfe1f9830705ed) (w 0xef620383bd0691 0x1a662e584870d31 0x18223c0c0810819 0x2b4206460984a2)) (q (w 0x1e023c1c413015b 0x119c136478180f6 0x1e1e01c84168f0b 0xed23c4c15d0321) (w 0x5e40bd83d9053a 0x5ee03b850a82f3 0x113a1dac1eb0415 0x944112822100ce))))) (q (q (q (q (w 0x158c2cb82228a17 0x16bc233842b08ba 0x1a023c5c0b104a2 0x79c104468182b2) (w 0x6ac2bb41e183c2 0x1e3e01e825c8f1b 0x1b020e4c4530391 0x19c0e4445382da)) (q (w 0x1b06142839e8393 0x6723c8c2130825 0xfa42824793836e 0x1e562fd852e87d3) (w 0xc5403b807909cd 0x1e5e01e80e880f3 0x4d60dc8135033d 0x171a3ccc1ab0985))) (q (q (w 0xa140e845c78262 0x6fc22f479b8262 0x4e609c81d48f3b 0x12fc210818d04b9) (w 0x2c411d84cd0aee 0x4ac108820c831b 0x13820eac19504e6 0x107c1ec420d855a)) (q (w 0xa2614d82888f3f 0x1e86014804500ad 0x3423d1c2450a01 0x17f42ab47a5805e) (w 0x22621480888bfb 0x63213bc29d04ed 0xf4c2a1418d84ae 0x176612a85d88853)))) (q (q (q (w 0x4a20a6c14d027d 0xf4283417d82fa 0x2c429d47a78a62 0x10a420347a98aa2) (w 0x354188806e8f57 0xe4432747ad819e 0xd4e05d83528c9f 0x1bbc2c086e30d91)) (q (w 0x49409c45818522 0x27c18481e28273 0x78e04786850656 0x1946328856309f9) (w 0x10c2200c3d30801 0x2cc07844318166 0x1b8e02786e88d0b 0x1622377c0410e39))) (q (q (w 0x1a5407845898082 0x7cc03c46958122 0x88e128822280f3 0x882112c2510449) (w 0x9442ce422184a2 0x44608886fc8b3b 0x7ba217c37f085d 0x97c2e341cb8396)) (q (w 0x89e128822683df 0x5e20ecc25103b1 0xdfc3a2411f823e 0xdfe12884be82f3) (w 0xf7a25fc37b0f35 0x94425343df84a2 0x171e0928696894f 0x16421d0c2610741)))))) (q (q (q (q (q (w 0x984344459184aa 0xdde1bb87708d13 0x5e222ac23b08a9 0x97c25f417984c6) (w 0x1a5e00f873c897f 0x8a20c0c1810251 0x40426946fd837e 0x8240a486768203)) (q (w 0x3f607e84e68293 0x3ee07e80fb0201 0x109a080c0ab08c5 0x14437444638276) (w 0x1d1602683128e3b 0x88a12dc16304b5 0x4023b8c23f014e 0x13dc286810186c2))) (q (q (w 0x9fa3cdc5070a22 0x12dc33a46b98d72 0x13523d7c2f50c96 0x3ec07e84f7020e) (w 0x3f6021874a81f7 0xfa083c1ab0321 0x73c32d83930396 0x73c2c786368397)) (q (w 0x18de05c81ca8b1f 0x111a3a5c0470ca9 0x8c4116815b0466 0x2fc05c84f6888f) (w 0x9ec181867e8f63 0x161233fc32f05f6 0x1bc40ce47b38502 0x1d1432246038c06)))) (q (q (q (w 0x180e0b886028de3 0x1cf23a2c03d0b39 0x19fa3dac0c3004a 0xddc28447b78122) (w 0x1d7406143778a22 0x15f411140c38f6a 0x11b6236846104de 0x15222bec2590a95)) (q (w 0x11222a4c51106fa 0x13b2224c1630476 0x8ec2e0475d8206 0xc40d5850706b6) (w 0x162c16d837d06ae 0x170636682bb0a96 0xfa0f5c20503d5 0x170409f8207024a))) (q (q (w 0x15243bb851d03d6 0x141a09fc6a50726 0xc402284d70892 0x14742a582db06fa) (w 0x163c31781bf0576 0x7ae09f85490eee 0x7ac102c0c10cc5 0xdec2a2413f827e)) (q (w 0x4fe09f81eb8a96 0x6ac1be84550a0d 0x147433b854b0422 0xf5c091804f06b6) (w 0xd5c1f583cd07a2 0x196c2af801d06b2 0xae430080510b16 0x4fe0f5813f0966))))) (q (q (q (q (w 0xd9413f828b0bcd 0x2442ad82bf06a2 0xe4c30a861f0656 0x4fe09f82f50f5e) (w 0xae619983230ce9 0x1792191c3270b09 0x162c2d0437b827e 0xdec09f857d009e)) (q (w 0x1cf209fc13f0c66 0x1cec1ac437b818a 0x151c15d858b0893 0xd4222ac5c3027e) (w 0x1c0c22144b38af2 0x4fc1ab80c50966 0xd62259c2bb08aa 0x11542c582d7064e))) (q (q (w 0x183c13f45798576 0x12cc1b383650af2 0x11562f285e708aa 0x3da259c0c10871) (w 0x24407bc0c10d6e 0x30415d84488af3 0x8122c7c13f08aa 0x7ac22a858f0122)) (q (w 0x48c09386e6840b 0x110c31780c308f2 0x3c408b81130e46 0x4fc10280910182) (w 0x8162be812788aa 0xc4c01186190885 0x814048804f0b42 0x14f2102c455027e)))) (q (q (q (w 0x115409382050f6e 0xc8c1944127827e 0x81606082b6827f 0xade2e1858d0a8d) (w 0x4ac189c1ab0329 0x55435e844d0a3a 0x17cc20383870982 0x152c1be84f7048a)) (q (w 0x1524154803107a6 0xa3432082d705ba 0xd9c1b2836904fe 0x151c20482b706b6) (w 0x12cc15bc1270b86 0xade2be82b70c56 0x7aa16bc0c10d65 0x161c09342b7856e))) (q (q (w 0xc8e2f38127856e 0xe0c1918579056d 0xc8c04880c101e2 0x49e0938633056e) (w 0x187a09cc6810271 0x16342f342af855e 0xc8e15d837a856f 0x5ea15bc2b70bc9)) (q (w 0x13a42ec407980f2 0x49c2808521048a 0xadc3a685e682f7 0x123215bc5e50bd2) (w 0xca625b86750c42 0x4fe145813f0c1d 0x18721bdc10b09a1 0x18cc15b8333040a))))))) (q (q (q (q (q (q (w 0x3b41aa42058702 0xd3e1a780f086fb 0xadc1c281190bd9 0xcaa22ac5450c46) (w 0x11521bec2b706fa 0x1d3c0784205840a 0x18ca22ac08d0d56 0x134a102c1eb040a)) (q (w 0x18ea23cc109021a 0xadc2bf83930572 0x147609382a68573 0x155c280827509c5) (w 0x4642fd82758aa2 0xadc2978113022e 0x18ac1c2453d824e 0xacc15c4547856e))) (q (q (w 0x14f410285470c3e 0x115622a82b68573 0x9d22a3c629056d 0x11542a385fb0092) (w 0xadc29783850e16 0xae4102853d024e 0xdee1bd84e484eb 0x3d615b832501e9)) (q (w 0x1554290810d0989 0xc402484f509c6 0xce428e85fb01ea 0xae41cb858104ea) (w 0x49c15b852f040a 0x1b8c15b40498a7a 0x12ca024c2050092 0x12407ac2b70c46)))) (q (q (q (w 0x3d41024049840a 0x126024854b04b2 0x96402486ed0a95 0x13a42e240f58c66) (w 0x684093852f0a42 0x190c2e2812b0d7a 0x3b40778357004a 0x1e5408c80f900e6)) (q (w 0x49c15b852f022e 0xadc07b83970706 0xcdc1c1837d05ea 0x3d415b838305ae) (w 0x30415b40ed8092 0xc9c1d3817a81df 0x1d9c26b83590212 0xe5c377804d003e))) (q (q (w 0x3bc31380310ec6 0xda4093808d09ea 0xd3c19540ef856e 0x1e7c23540f7856e) (w 0xeb41d8847904e6 0xf441eb8123027a 0x741938395079a 0x18441ac848d09ae)) (q (w 0x1bbc15f84510c4e 0x3bc3ca84f50182 0xe141b480f7011a 0x49c204833701da) (w 0x3d40248279056e 0x18ac15b404983d6 0x12cc15b40ed8092 0x12607680f50092))))) (q (q (q (q (w 0x14da076c72b0ab5 0x18e2077c4f90e92 0x7a403840f5817e 0xdea038c09d0142) (w 0x42427c40a188f2 0x18342a740f789d6 0x172c2438347024f 0x3fc269413d8092)) (q (w 0x1464288417b820a 0x7ba0f5c50d0a12 0x14442968553007a 0x94436a42058092) (w 0x1cc353813c84b3 0x13c408484fc827b 0x143407f84fc84eb 0xae608184e4856f))) (q (q (w 0x124128879d0e4d 0xb3c25b8372864b 0x15da1a7c68d0722 0x112c0cb43598092) (w 0x13821bdc0490262 0x124212437d836a 0x109608986848813 0x112e11f80ab0649)) (q (w 0x2c428a81110bd9 0x112c280823b064a 0xc962a8854506b6 0xae2225c01d01e5) (w 0xab424242b981fe 0x142408284da88ab 0x12ce0d5826c88d7 0x19e2262c3910e65)))) (q (q (q (w 0x115226dc657039e 0x127c33a851d870e 0x3bc20484bb05ca 0x14c429b84f9048a) (w 0x1243ca869e81df 0x1db401e84468813 0x1a643d58407014a 0x6ac13884690b96)) (q (w 0x3d426844478092 0x11e207ac1090216 0x3d427287b10c72 0x42427b40f581b6) (w 0x13fa15cc2b909ce 0xd1c05484fb0a32 0x10f40f5865f090e 0x8cc3af41eb8092))) (q (q (w 0xd1e34a87650812 0x10263b287a30811 0x4ec09981e1049d 0x178c22341338b9e) (w 0x173c11981330a42 0x3bc1a38409039e 0x4ce1c1835b064a 0x72c32b83cb007d)) (q (w 0x4cc1c98409039e 0x4ce1ad832501de 0x3bc09980f50571 0x1a42099c35b064a) (w 0x93e08b81cb811a 0xf2e02484c70f55 0x12432f813d0d35 0x2a425e84fe827b)))))) (q (q (q (q (q (w 0x1e8c0248515027a 0x10261ad8765027b 0x83c19683a50769 0xce420481cf011e) (w 0x1a1c0f14409849e 0xe4c33982e503d6 0xce43b583830812 0xc940778133049e)) (q (w 0x131c3a441e386b6 0x7ae02480ff0a22 0x146425083f508e9 0x13fc156865f0802) (w 0x1243b281eb09f6 0xed41d2829483d7 0x73c047820f065a 0xce412781e303d6))) (q (q (w 0xc941ad80ef0266 0x17c43a440ef8ed6 0x14c429b84f908aa 0x78e1a3876e8267) (w 0x1d940f1824f0279 0x7ac35580f4827b 0x4cc3ab8383027a 0xc3c25b8333070e)) (q (w 0xc941ad80ef060a 0x3d600d80f081df 0x14ea099c3050d15 0x5cc1e6413d864a) (w 0xdcc16782cb027a 0x3bc3b5834f0266 0x78e12a852681df 0x42428681cb09e1)))) (q (q (q (w 0x1bc43b2410981fe 0x4240f185210cbe 0x13042e5846f0706 0xc94299835b024e) (w 0x12407784fd048a 0x95407c87988397 0x4243cc41eb8092 0x174c290825503d6)) (q (w 0x4cc1b982cf0596 0x13f412281cb069e 0x1dac19280ef0a66 0x18940ff40ef8092) (w 0x72e05a84508213 0x83c366808f0875 0x43a0f5c1cf0276 0x1aa435c410f816a))) (q (q (w 0x1a4a127c36f06e2 0x8cc32f822d090e 0x155a14ac0490796 0xfac14a82cf8a32) (w 0x114a14ac2e506b6 0x1c2c35e81370e0a 0xe043b286b9052a 0x4de1b8836f03d6)) (q (w 0x1e120f5c5170529 0x6ac01b81930ada 0x84422c81570b7e 0x8c4094815b0b8e) (w 0x91c12480cb0a42 0x1b2c2f180b90466 0xfac19681eb0122 0x1aa4385824f051e))))) (q (q (q (q (w 0x1ccc3854037826e 0x1b2a065c037026e 0xdc06586570c62 0xde19280ef0a76) (w 0x1542065c0c90ef9 0x114c29d4037806e 0xf2a09bc32501de 0x18c432b8765059e)) (q (w 0x19d4172835b0466 0x8120abc393096e 0x14842a285190356 0xd6c09b85e309b6) (w 0xb9429d81570456 0xdc1c984b70cea 0x15ca09bc0ef064a 0x49c32b84bb0ed2))) (q (q (w 0x1241ad82330c62 0x6ac0f78528824f 0x143428f84db007a 0x12dc093822b08a6) (w 0x14cc024854d0726 0x3bc19281370a7e 0x32c3654037806e 0x3405140cb839e)) (q (w 0x1cfc06583eb0ede 0x92439a82310252 0x114c0648247019a 0x187c13f83830396) (w 0x5bc077836f06e2 0xca2006c13d006e 0xc4a051c391098a 0x151428a84e9007a)))) (q (q (q (w 0x112c03981088193 0x43c29780f10bf6 0x32429040b5816a 0x3405184cb0b7a) (w 0xe0c05a8049006e 0x3bc09e84c9083a 0x36024800d0a2e 0x3bc006864f0c6d)) (q (w 0x1352006c13d006e 0x195201bc4f70216 0x12432340a3811a 0xde0bd8036816b) (w 0x32600681330ee9 0x32e38586a90d91 0x83c10881bf0b49 0x392066c13b0e4a))) (q (q (w 0x12407440e58092 0x39e02480e681d3 0xd22075c04901d5 0x1241a240ef8092) (w 0x43e024831c8213 0xc6a093c049063d 0x1241a541378092 0x55e02482d4827b)) (q (w 0x159a0b7c0490ae1 0x1242b0417b8092 0x7ae02484708397 0x102a102c0490ae5) (w 0x124264422b8092 0x926024865e848f 0x132a127c0490999 0x12411342958092))))))))) (q (q (q (q (q (q (q (q (w 0xb3e024869a844f 0x166a16ac04907bd 0x1240e843138092 0xc6e02483e083a3) (w 0x117a18ec049094d 0x124393431f8092 0xa9602482a4864b 0x1e32194c0490779)) (q (w 0x12426143458092 0xd2602484aa868f 0xdfa0f7c04903dd 0x1240c6434b8092) (w 0xd3e0248798831b 0x15ba1bfc0490ca1 0x1243cb43a58092 0xef6244824e8093))) (q (q (w 0x1482064c6230191 0x120c087419d833a 0x1dc03c85048797 0x1e6172812680ef) (w 0xf7e07285630e61 0x1482065c3690195 0x9c40f181a30336 0xf8605380e68337)) (q (w 0x1c820c8c1430321 0x64c03080090286 0x113407480e7032a 0x1272004c1db0866) (w 0x6440024061828e 0x9cc0048270800b 0x11340ea400988de 0x8d4136419188de)))) (q (q (q (w 0x57420b81210426 0x6540c9812d025e 0x4b6129846f089a 0x3ac0eac421049d) (w 0x100605f870084db 0x1e12204c5cb0491 0x9541a7440b840a 0x10ee12281e2869f)) (q (w 0x66221ec4870279 0x5a409441998e2a 0x2d2223c16d0c0e 0xbac09e40b585d6) (w 0x11660ca852088a7 0x148a22fc2050d85 0x7660ec853503de 0x49a234c5b70449))) (q (q (w 0xf7c299447185d6 0x6fc344437f86fe 0x5ae0b5879287bf 0x55a23ac483024d) (w 0xc5e23e80eb062e 0x49a1f2c3e50491 0x11e609e80eb05a6 0xa5224ec69d0455)) (q (w 0xdc43d2449f8c5a 0xf4c1028660894f 0x105603184148957 0x101a24fc2ad093d) (w 0x5842fc44078812 0xb3c07382250006 0x9242da824f0842 0xb8416f416184a2))))) (q (q (q (q (w 0xa141e5824e85bf 0xf2e0da835885c3 0x5ea203c23b080d 0x12ba25bc79500ee) (w 0xa7e16d82dd053e 0x36c32280ff0921 0x12be32282488923 0xe14385800b0f41)) (q (w 0x4a403684a7067a 0x130615d876a897b 0x26202cc23100b1 0x27c02c8207054e) (w 0xbac1de810880b3 0xfc42a58559056e 0x16410c81df054e 0xc4409480250342))) (q (q (w 0x188c310827f061e 0xd6c165829f0982 0x191402585650552 0x93a10cc4bd0b5a) (w 0xacc19e429f8906 0x159410c8385054f 0xef619e83848433 0x159210cc58b0431)) (q (w 0x191422f42a7854e 0xc3c18880590422 0x15c005870b04fe 0x8640f880190342) (w 0x15941c282cb0b16 0x6dc0d182a70252 0x15942c481b90096 0x13f41f684f880b3)))) (q (q (q (w 0xadc2ca421989ee 0x3ba153c6450a66 0xa9c10c80a98152 0x8ac124846f090e) (w 0xa9e3cd82110c8a 0xdfc10c80a9056d 0x8ac1248433090e 0x1e6c153809f00e6)) (q (w 0x19140dd81830d8a 0x9fc1ad83110a42 0xcf400583850e16 0x6415982bd00ae) (w 0x1642c4801f004a 0x16633282bb0552 0x74a054c0ff0a01 0x89a0c1c40102e6))) (q (q (w 0xbf417841bb838a 0xfe2087c10f024e 0x8ec20384030602 0x39a0e9c2050976) (w 0x84c10a82370f06 0x117c1a384330102 0x104a10cc22b02de 0x38c3c08223046a)) (q (w 0x7ac0568790844f 0x108c2fb8227059e 0x85401d80ad8456 0x9c41398219046e) (w 0x145210cc20508ce 0xf40ab422784c2 0x6d4337850284c3 0xa14238427184a2)))))) (q (q (q (q (q (w 0xb2e02785e0854f 0x1832187c255049d 0xa442a543118812 0xdfe0ea825c8523) (w 0x1861ec829d00c1 0x52e0a585f50251 0x89e06d822704d9 0x1482136c1f10b75)) (q (w 0x12a40de43ed84aa 0x92c29c42298452 0x6f42a583f302d2 0x68417b8393040e) (w 0x9ec14685cd0c0e 0x24401185df03e2 0xaa4029825100e6 0xd0438982810c32))) (q (q (w 0x16cc25d8748837b 0x6f42ea80a501de 0x3be1dd86190552 0x14ca125c58b0ba9) (w 0x7c435281a10e2e 0x944077824b0046 0x153a011c61900a6 0x1742077c6e30d4a)) (q (w 0x9443718537037a 0x8a2011c02301de 0x5b41658607040e 0x3be2e885ef017e) (w 0xfb428a80230ec9 0x3be02980ee8047 0x1d9412886a50a66 0x8c1b083ed0a2a)))) (q (q (q (w 0x1b8405f84f88047 0x6f602982510b5a 0x6f408980ef09f1 0x1d94011851504a2) (w 0x162c31c402387da 0x1452011c5150046 0x8c29883ed0ba2 0x178429840ef84a2)) (q (w 0xfb40c5851b04a2 0x5b438b80230a2a 0x8c29880ef017e 0x94428a83ed0eca) (w 0x8c06d86448047 0xb3c2cb831e8047 0x6f61d183b681df 0x1422114c58b04d9))) (q (q (w 0x5fc0a5424b8eba 0x8a42a2414b8b76 0x83c0a586da82ff 0x1220a5c1cf0416) (w 0x46c253404984c6 0x8a612883e0841f 0x41a02cc11d00b1 0x9441d2410784aa)) (q (w 0x4ce13d8132823b 0x30a131c251080d 0x2fc22340c3817e 0xb2e128846c84db) (w 0x22066c2510199 0x9540c8400984ae 0x95612f837a8323 0x9b212bc0c50d2d))))) (q (q (q (q (w 0x4c3d6425f809a 0x6f615081bc84db 0x362150c3d70d1d 0x722063c0c7002a) (w 0x6d426a40d983ae 0x8ec12284f88393 0x31e06380d2848b 0x34e1e48181079d)) (q (w 0x160a0c0c2bf0d75 0x135c1a3437b857e 0x8840ba81648747 0x82c0488514874b) (w 0x6e4094420b8422 0x7241a341b7836e 0x7260b185428373 0xd2a18bc421062d))) (q (q (w 0xb1408443b782c6 0x9c608282708793 0x6e21e7c10509b9 0xc5c21e41b98c8a) (w 0x191415684af061e 0x1e242094317807a 0xf8610982150e0e 0xf020e1c07f0385)) (q (w 0xe72160c2c1058e 0x14b20a1c1470286 0x11f40ab41478ec2 0xe7623d8294858f) (w 0x91c1df84970d81 0xa141ce815704aa 0xe760ea80e684ab 0xe121dfc28d0b09)))) (q (q (q (w 0x1de413f433f867e 0x7b406a430d861a 0x7b601485b881ab 0xfce0d480330011) (w 0x143204ec3030139 0x40c28a43cf879e 0xfcc11543f989ea 0x9642ae856287e7)) (q (w 0x276184809c8803 0xacc01581f1004d 0xb6a013c0450b16 0x11402c805b0032) (w 0xace01b82b901f2 0x6760d181ab0339 0x186a203c1ab08bd 0x97c1908639024a))) (q (q (w 0x564213425f817e 0xa4416e41598752 0x75c03181608523 0x127418f82cf0362) (w 0x58611d825106b2 0xc6a0d8c0a50cd1 0xaac24983f70716 0x1142155c2ad082e)) (q (w 0x2cc322431b8166 0xc8402686128643 0x4642d343218c8a 0x102608b86488753) (w 0x1bec11882070331 0x1914026816d017e 0x14bc32285d10642 0x94429d419984a6))))))) (q (q (q (q (q (q (w 0x74a0ccc3ed0332 0x106c1ee81d38962 0xf4c11e83c30626 0x8ac21182a50946) (w 0x8c6128823b0956 0x74e128841b03a5 0x96418f80dd03fd 0x116c23782130382)) (q (w 0x94e11d82510456 0x18243b880b106c5 0x106c0e9848b038a 0x8ec128822b0846) (w 0x74e1298263058a 0x8c41ee827707b1 0x107c11e83c30626 0x8ac21182a50946))) (q (q (w 0x94411d84ab0602 0x8f61e98263058a 0xb1411e829d0ae9 0x107c2d183d9042a) (w 0xc04115846f054a 0x98c128823b0956 0x17342a2423d87a6 0x56c0e982df0a2a)) (q (w 0x6ac118841b0a42 0x12ac180823d0346 0xf4c13182510476 0x6c20e9c53b0aae) (w 0x7fc18f851500e6 0x84c0e0825304b2 0x8ac22d846f03a6 0x6c629d823b04a2)))) (q (q (q (w 0x6641ae82e70a31 0xb3c032813c8383 0x74e1278489015e 0x11e20ffc67d05e1) (w 0x1722118c2ed00fa 0x77424e41df83be 0x62620d81890956 0x43a0eec58b0b59)) (q (w 0x1084187410f88fe 0x94613680f2847b 0xd62129c1b50639 0x552131c1b5020a) (w 0x1d4c2ac426d8a3a 0xd2c134834884ef 0xb1638f8558853b 0xd627180350a89))) (q (q (w 0xb9e09382eb0aa1 0x114203ac07509e9 0xb8c2a242ed8182 0xbc402184e285e3) (w 0x2a428a42f180a2 0xc4e01e839c8603 0xc8626a810309a1 0xc84086810509cd)) (q (w 0x2c411d82228643 0x8c605782308693 0x5140e282130749 0xaec367835286c7) (w 0xe763a6858c86a7 0x15621d2c5d70ab1 0x7342ac42f585ea 0xf0e1f78558839b))))) (q (q (q (q (w 0x15621eec3f10ab1 0xf6c1cb43918722 0xfae1f58558872f 0x156217dc3db05f5) (w 0xf6c17c42f385e6 0x73e0e7855885f3 0xe521f6c6110ab1 0x19d42ac439587b6)) (q (w 0xfc633d855887df 0x156220dc3db0d59 0xc1c2ac443d8ad2 0x111e3588558860f) (w 0x1562228c3db0da5 0x7942ac446d8dee 0x110e1ed844283cb 0x1562238c6a10ab1))) (q (q (w 0xdd42ac403f807e 0x11e62e3855886eb 0x156223dc7190ab1 0xc942ac447f8e8e) (w 0x121e31e8558864b 0x1562126c24d0ab1 0x1bfc2ac448b8efe 0xed61da8558894f)) (q (w 0x19fa12bc3db04ad 0xf6c06144a987b6 0x4e61ed81388187 0x1562191c3db0645) (w 0x160c2ac400d801a 0x12f636585588963 0x1562076c0ed0ab1 0x1d542ac44c18b76)))) (q (q (q (w 0x131636d85588987 0x15620c1c3db0305 0x52c2ac417f82fe 0x131e1ed86be8297) (w 0x1562224c3db0891 0x6042ac437b86f6 0xc3618685588303 0x1162065c3db0195)) (q (w 0xca411243db89ae 0x2ae0558361047e 0x50602681710281 0x8fe14a83890eb1) (w 0x1142075c03b01d5 0x1202194c3510606 0xc0c17c429f853e 0x1c2c01783bc85f3))) (q (q (w 0x87421a43518016 0xad615a86d0843b 0x7ba228c03103dd 0x42c28044598066) (w 0x1cc0c8410b89c6 0x11d623a824e8903 0x19a211fc3d3047d 0xce435544c980e6)) (q (w 0x13361b487728997 0x1162268c3690709 0x8c23a41ad835a 0x1cc2a582e505a2) (w 0x8e2c283270502 0x1d6a1e1c6f90785 0x6a418e434d869a 0x116602786288353)))))) (q (q (q (q (q (w 0x33a17dc2fb0019 0x1a40ff406d80da 0xa14170847505fa 0x33e0b782cf0076) (w 0x8cc13383df0459 0xe4430183a683ff 0x11b413d83f0845b 0xbf613d846c85c3)) (q (w 0xbdc19682070785 0xb3418682e105fa 0x8b413b8391074a 0xb8613c8470845b) (w 0x53c11680250772 0xfc20a7c277087a 0xb3413f828f05ee 0xdd2116c14f0722))) (q (q (w 0xf5c09183b9057a 0x129c1d282f304ef 0xe44116827b059a 0x81c10e847a851f) (w 0x48c19584270772 0x129c1d283d704ee 0xc1c13d82cd061a 0x48e1478391045a)) (q (w 0x8760918025088d 0x8741e3827d08e1 0x73421a422d8246 0x34a0e6c391024a) (w 0xe4426181cd0ef6 0x56409280d681a7 0xe4406981bd0772 0xed409284ce81a7)))) (q (q (q (w 0x180c0b980d3007e 0xe441f88293064e 0x48c10e83c7029e 0xf1c170403f845a) (w 0x157a069c123043a 0xfe069803f0722 0x1ce2069c46901c9 0xcaa06bc27f061a)) (q (w 0x35e18680d705e6 0x35c166847f007d 0xf400440d78722 0x13a40ca41238456) (w 0x4960d582950b7a 0x10ec29d87110a01 0x14540928031068a 0x81423381ab0246))) (q (q (w 0x6640ea41238a8a 0x9bc0a2850a824b 0x66423784230b5e 0x5660cc8248829f) (w 0x2d20dec1990409 0xd4402d40b58332 0x65202cc05900ba 0x6640c9405d8332)) (q (w 0x6560cc81968327 0x3920cbc19904e5 0x66407440e58332 0x39e0cc80e681d3) (w 0x9ba0e6c1990401 0x6640fe41d58332 0x8060cc820283fb 0x72a0b7c19902dd))))) (q (q (q (q (w 0x6640f541cb8332 0x80e0cc822a83d7 0x93a102c199048d 0x66414a421d8332) (w 0x8b60cc82ce8457 0x12e20e8c19903a1 0x66427742478332 0x93e0cc83248493)) (q (w 0x12137c199068d 0x6640cd40058332 0x9ce0cc845e8337 0x862056c1990159) (w 0x66425542198332 0xa3e0cc849e84ef 0xf92077c19901dd 0x6641d142938332))) (q (q (w 0xaf60cc849c852b 0xdfa0e1c1990385 0x6641f042cd8332 0xb860cc83f2859f) (w 0x952179c199080d 0x66415542558332 0x74e0cc81d28557 0xc4a14ec1990539)) (q (w 0x6640c442f78332 0xbf60cc83da8313 0x12ca118c1990461 0x66411f43078332) (w 0xc4e0cc8474847f 0x3aa14fc199053d 0x66418840eb8332 0xc960cc840a8623)))) (q (q (q (w 0x34a067c199019d 0x66409140d38332 0x66605c84c08247 0x1d6a159c0db0565) (w 0x30c25e42fb85f6 0xc9e00d840e8187 0x134a114c1250451 0xb8426c432d85c2)) (q (w 0x13da114c32d0452 0x8a426a85070352 0x11402885210602 0xd5c1b4840f0062) (w 0x1a94168817f0576 0x3cc28a41a9864e 0xda114c2b301f2 0x8a61148045009e))) (q (q (w 0x1484170c245069d 0x103c193822900a2 0xaec302835280a3 0x8a401184428453) (w 0x6a415d84490352 0xaec22442298176 0x15fc02880bb0352 0xaec02887770452)) (q (w 0x6a41ce832280a3 0x3c04f405180a2 0x3e1818309013a 0x134407c807101f5) (w 0xa5c3a0827b0546 0x14404c80f9008a 0x27636f840f009e 0xd5c04fc3bf0c45)))))))) (q (q (q (q (q (q (q (w 0x2761ce809d0576 0x141438781ef0a1d 0xa8c03884b681f7 0xe0c2c280fb0356) (w 0x148402880990702 0x27402280310eee 0x27c1b2862306d2 0x1814207804f0872)) (q (w 0xc9c15d84390c46 0x1c617a835480a3 0x912004c0090405 0x113a04cc0bf0166) (w 0x27e0a2809d82ea 0x3ee1da83870b31 0x6a618f81f70459 0x8720fbc35b0169))) (q (q (w 0x1c92114c285058e 0x5ac29041df83be 0xec208808884f7 0x18fa044c25d0ac6) (w 0xfba14bc3330d52 0x35410742bb8726 0x5440be40d5805e 0x1b1a0a8c19f0342)) (q (w 0x192a0bec36901f2 0xa406881ed0612 0xda405d817d0642 0x28205dc30101f2) (w 0x5f607c85ab0dde 0x3040be83690cd5 0x4205dc0bb01f2 0x4602b805b02a6)))) (q (q (q (w 0xcac145800f04fd 0x15ac04680f90d5e 0xc1426580a0801f 0x434271405b86e6) (w 0x132c00782fa82a7 0x16c1b7815309ea 0x3e07c861f070a 0xce4059802d052d)) (q (w 0xb607c8371070a 0x28404680f50b51 0xb4007405b81f2 0x42007c0bb00b6) (w 0xe14313876b002a 0xac008402d8082 0x44401683370c3e 0x3c07c80410146))) (q (q (w 0x4fc385400f8176 0xdc19c802b870a 0x2a2016c0f90642 0xe1409f85150e16) (w 0x9fa01bc00f01f2 0xb419d8335004e 0xaa01bc00f006e 0xdc15c80270c3e)) (q (w 0x9e00780f9005a 0x6c06880d500dd 0xfe2015c02f0022 0x7c0c2402d801e) (w 0xe14347848d0542 0xde0218520805f 0xa402f81a303b2 0x1134017865d0062))))) (q (q (q (q (w 0x8340ab402f8406 0x148201ac03505c6 0x123430182a904c2 0xf3c2358515006a) (w 0x11f4254808f005e 0x106c10e82810546 0x32409982790ed6 0x2ec07c8339070a)) (q (w 0xe540168027001e 0xbc00686c6805f 0x2ec07c8027005a 0x340658300804f) (w 0x3c05d80f9070a 0xce4013c0270b0e 0xcdc354802a805b 0xc84013861f0666))) (q (q (w 0x3e4007802d0572 0xdbc09f82fa801f 0x9e1c2870b06d2 0x15c006801d098d) (w 0xe14385800b027e 0x9c266832b011e 0x3c07c80b90052 0x41428a400b8672)) (q (w 0x2c1fc402789c6 0x1bf2005c301004e 0x1cc19281eb0466 0x3c07880910a5e) (w 0x14bc10b800b01f2 0x2c07c80f10122 0x6ac00e808d09ea 0x3e405f80f301e2)))) (q (q (q (w 0x3c005825f0a42 0x3e10b81cc8017 0x1482015c1ab0011 0x9941b1402d82d2) (w 0xd609c8462805f 0x119c1ac802f04b1 0xd140ac85b5037a 0x3740fb8384805f)) (q (w 0x3e418c83130662 0x15e175821d0906 0x14ba02dc1510e49 0x6ac02e405f810a) (w 0x23613583a080df 0x16e09d81df00b5 0x8b407380730062 0x122a047c21d0842))) (q (q (w 0x8ec30440bb837e 0x1cc06640c98a5e 0x100437983488197 0x32c2b1842d0b6a) (w 0x63429080b10476 0x1bac01882908197 0x324230842104ba 0x104a066c0b10a5e)) (q (w 0x8dc11a81b30f02 0x71418f8219023a 0x14ea068c0b10a5e 0x34429d40cb8196) (w 0x66a065c5450196 0x11bc29980d18476 0x32c2a840d58406 0x80c23780d08197)))))) (q (q (q (q (q (w 0x14ea07ac53b01a3 0x154406580f5019a 0xd7423980568197 0x80c21985450462) (w 0x152c10e84890906 0x122409e82c30016 0x2c4175821d016a 0x32c005854b0a76)) (q (w 0x11402c40cd8aa2 0x4ce26c84eb008b 0x15a09cc2b301f2 0x122409e82a90af6) (w 0x2c2a582eb043a 0x40c06681390162 0x13c209cc0cb020a 0x4e415b83cf008a))) (q (q (w 0x32c07c8103019a 0x21414840cb81b6 0x336166811d0062 0x115208ec05b0a41) (w 0x74c20c8495071a 0xb3401d8557055a 0x36c25784a10a76 0xe6401f85510a8a)) (q (w 0x16c2fe41398196 0x158c112803100e6 0x119c215845d04ba 0x14ec058823b0336) (w 0x35606a80cb007e 0x14ba09fc0cb007d 0x35409c853b019a 0xa1c38440cd8aa2)))) (q (q (q (w 0x124c290831704c2 0xf041c3838d02aa 0xab41e9847d0942 0xfc29b821d095e) (w 0x2c2a583990a62 0x35606680cb01b6 0x155c18b826d0a41 0x2c2a580db0a8a)) (q (w 0x2540f0806c8273 0x16c0db80210052 0xa609d819f0b62 0x128409c40438086) (w 0x354058803f095e 0x16e06680cb01b6 0x10c29081ab0e89 0xfc2a78203089a))) (q (q (w 0x16c29f8533079e 0x36c180800b01f2 0xeba02dc0cd0196 0x6c4297406d870e) (w 0x16c09cc13f01ab 0xa6025802880b7 0x6fc1ee80230b91 0xedc18f83f50a42)) (q (w 0x1384058823b04ee 0x8e08280db079e 0x420a8c04509e5 0x16416d828d0032) (w 0x5442ce803105ba 0x14840d58203089a 0x4fc09980230052 0x36c180800b01f2))))) (q (q (q (q (w 0x33408181050196 0x111200cc13900b6 0xbc2974023882e 0x6cc01d80ac8053) (w 0xee10c816f035e 0x81c26185ff0499 0x16e1c880d7058a 0xeec07a80290a75)) (q (w 0x12341a683f08053 0x1a0c056c39106ca 0xa41c8801900b6 0x14ec01d852e80b7) (w 0xe440f2854b00be 0x151400c802900b6 0xef2014c01900a2 0xda435a403b86d2))) (q (q (w 0x6401480ff0a02 0x8e40d484908053 0x16e0de8467014e 0xd1406d87a70055) (w 0xe5c01a805f8a42 0xc2c07640358052 0x66a065c36506ce 0x6f42338369048a)) (q (w 0x1724039816e819b 0xd542ee83eb0062 0x23c0aa80a506ae 0x6401a80cd00be) (w 0x17e3d3806e806b 0x37c01e81c90539 0x113406d805f00de 0x10c271405f8406)))) (q (q (q (w 0x10e180800b01f2 0x12bc25087510aad 0x41402185210a76 0x1b4014803501b6) (w 0x10c290805f0256 0x36c01a800b020a 0x14400c40358052 0xa406a4019806a)) (q (w 0xabc25840198032 0x10e0d1826e806b 0x17e0d781b302c9 0x1482036c0510a89) (w 0x3f4290408f8c06 0x98c2718345019b 0x35629d83590346 0x11dc1d982990735))) (q (q (w 0x9dc0c482c907ee 0x3542ab83890622 0xaf424c84a3028a 0x14ec11d82a506b2) (w 0x33a06ac0190aaa 0x3ba06fc22901c6 0x75c02f40e38422 0x119c1a486d703c6)) (q (w 0x34c216842b0b6a 0x2c411d84010ac6 0x34e21082ca80bf 0x79c0f4811b018d) (w 0x67425a878b0a02 0x12240b8812905ca 0x5ac1658135065e 0x39c3c780310a42))))))) (q (q (q (q (q (q (w 0x138c02f807301a6 0xeec00c80db04e2 0x14ec2a880b10476 0x3606a82d1001a) (w 0x31e29781a90579 0x96436b8063013d 0x16d42338349044a 0x2c411d842d0856)) (q (w 0x39c01886e8813f 0x342a2805f013e 0x31c0f980d50776 0x14ec11d85510162) (w 0x51403e809c801b 0x8b41a5831f057a 0x3402fc54b06b2 0x8ec05880c703e6))) (q (q (w 0x3606a853b0aa2 0xaf203ec71d0a41 0x2c42a8409d81c6 0x14ec11d809d013f) (w 0x40448528813b 0xedc0d480630006 0x584116831f01ce 0x9643ca809b013e)) (q (w 0x108418a853b0476 0x6f42338557043a 0x14ba000c09d001a 0x152c29d809f08ca) (w 0x27410e84210002 0xdac15f82ba8003 0xbd41f680710a02 0x37c036400d814a)))) (q (q (q (w 0x14041b483570552 0x152c05283410aaa 0x35400c80a7001a 0x1012006c53b0002) (w 0xe4c1fa837b06b6 0x88c0df82c507ba 0x1b617a85b50b96 0x1512044c2d1065d)) (q (w 0x121c1858089006a 0x1b421680e500e6 0x3402f82f50476 0x640f9853b0476) (w 0x1402006c00101aa 0x79402d83930302 0x18040d840358a5e 0xde406780310a8a))) (q (q (w 0xd042aa852f010a 0xd42a5821d0842 0x400c800d0a76 0xa9c2a8400181aa) (w 0xa1402b400d8aaa 0x152c2aa85510a8a 0x6400080358016 0xaa419f866680b7)) (q (w 0x154405a845306b6 0x152c07c80db07f2 0x1ea4005821d0912 0x16e000801900b6) (w 0x8a202fc0190aa9 0x100a036c13d0c9a 0xf3404283d1038e 0xab41a185570626))))) (q (q (q (q (w 0x8c4142806d0552 0x120c21081bd0976 0xd741af821d0912 0xcf415885fc80db) (w 0x164336804b0dba 0x93c1ad806d0a8a 0xd241a581bf02b6 0xfe427187a90476)) (q (w 0x4142a580f90a76 0x17c06d805b0602 0x400582030846 0x43a025c5510032) (w 0x3ac093806b0832 0x134202dc4830842 0x1e41aa405f8662 0x2c2a580a501ba))) (q (q (w 0x106417482de80d7 0x144c21080eb024e 0x1342036c21d0906 0x38411482a90652) (w 0xda4142806b00da 0x3e42aa80a90a8a 0x874241804b0a96 0x1b600c80010016)) (q (w 0x1cc04280fb0a5d 0x1ac18f81bf00b6 0x1514036823b050a 0xd042a585550a76) (w 0x81424b821d0906 0x14041b480190016 0x6025800101fe 0xb9400cc05f026d)))) (q (q (q (w 0x3e405280dd06aa 0x16e1b4800b0a96 0x602580510001 0x12e10a81b3032d) (w 0xe410080d90399 0x116c07280e90262 0xafc224405f8866 0x2ac26e406b8182)) (q (w 0xb542a8406d89a6 0x5c429040798a76 0x26e0b685208113 0x148204ec13b0a41) (w 0x11c290404d809a 0x14e0298520808f 0x1cb204fc6070a41 0x167c29040a78316))) (q (q (w 0x2ae1e285208153 0x532058c18b0291 0xff429040b58316 0x33e2e68520818f) (w 0xa52069c74b0a41 0x97c29040d58316 0x36e18d852081b3 0x148206fc3a90a41)) (q (w 0x62c17e40e185e2 0x3960a0852081c7 0x1482074c71b0a41 0xbb429040eb83ba) (w 0x3be005854a81db 0xe3a072c1f301c9 0x1c100839f038a 0x70c21b840d010e)))))) (q (q (q (q (q (w 0xc1c02e80ef059e 0x39427481ab068a 0x113422d84970476 0x6f4101820508ce) (w 0x145429d83bb03e6 0x36a003c5550002 0xbc29d40878226 0xa428a402f8776)) (q (w 0x3e406d40e5800e 0x32405280de81b7 0x80c21180db0216 0x14ec072802f03e6) (w 0x9a40c7812c8193 0x19a4052831f0376 0x116c039807f0a82 0x714077820303d6))) (q (q (w 0x105c17783e680ff 0x80421b812f0716 0x57426481210826 0x12b418f8221014a) (w 0x854109845b0846 0x1fc101820504ce 0xbc077853b038a 0xa41cc83bb0a2a)) (q (w 0x23a017c0c9000e 0xd1429d407f8722 0x1c017807f011f 0xfc05682d680ff) (w 0xbc00b807f0016 0x182003c0070052 0x922014c3d30486 0x1294030402f80f6)))) (q (q (q (w 0xd3c0de82130486 0x6c2030c1ab05e6 0x44c2184007800e 0x2b6000851480ff) (w 0x73412081a70829 0x119c0ea827303fa 0x326101845b037a 0x36e270810d09e5)) (q (w 0xd62072c0070a5d 0x56c0a740f586fa 0x3ae07c80ea81f7 0x12840dc81a30155) (w 0x56411d83590eda 0x1f400085070a22 0x9402180ce80fb 0x14c03f824505b6))) (q (q (w 0x3ac056402580fa 0xd142834025804a 0x14e01280438002 0xc7428080b30c25) (w 0x14c012853b0356 0x3da012c053009e 0x19c405040538166 0x145407c86f50dc2)) (q (w 0x13c07280250002 0x1bd2012c0010a2a 0xa200dc4090036 0x22c069402983b6) (w 0xc40d5819080fb 0x13408e407f8122 0x33e01287428157 0x34e06783cb09c5))))) (q (q (q (q (w 0x34c060c0c101bd 0x24425440d3815a 0x9406980ad01ca 0x3f6012860a81d7) (w 0x342a240a98152 0x2a4085c073001b 0x87424180eb0a96 0x2a6056802501a6)) (q (w 0xd640d780fb0339 0x141c00380370476 0x142417184d50406 0x9605480250002) (w 0xde01280c1019d 0x2a627182530a01 0xda069c11301d9 0x9406980c10152))) (q (q (w 0x2240268642806f 0x91413781a3019a 0x6d4036404d810e 0x11bc12280f50b5e) (w 0x6f425d82030846 0x672036c21d0912 0x16bc06f80470042 0x11bc29d824500da)) (q (w 0x21c01b804d0406 0x960218021804a 0x196201bc1190ddd 0x44c1b480b70d6e) (w 0x9408882e08087 0xd1401040258042 0x141a010c025019e 0x4003850501a2)))) (q (q (q (w 0x119c0cd40018042 0x840438245037a 0x6a000c00101ca 0x23c0004021822e) (w 0xf5c13c80108003 0x16240448015079a 0x11c03e80df04f6 0x140416a82748023)) (q (w 0x12242da85cb0a76 0x21c03e821d02b2 0x1c000852f006e 0x2ec1114025815a) (w 0x56402985b5048a 0xe4c0438037004a 0x37c03e80a50022 0x14bc07c80ad0016))) (q (q (w 0x152008c0070002 0x6fc0588209016a 0x264183831f0422 0x29402981bd08ce) (w 0x10431c80150dea 0x1c000852f01f2 0x6a008c0ad0022 0x4407e401581f2)) (q (w 0x27402380e88023 0x1e4280401b81be 0x56424485b50b96 0xdc088803f043a) (w 0x1402012c0ad0022 0x3dc13a85570202 0x9400d81110042 0x42978011006e)))))))))) (q (q (q (q (q (w 0x155a00dc0ad000e 0x80c192821104b6 0x28404580aa8043 0x540564025810e) (w 0x5600080070a5e 0xeb41d8872f07b1 0x2c03582e70502 0x874241822b083e)) (q (w 0x155a01bc00101de 0x4ac01b80cf02c6 0x7403980e30326 0x1b840788031003e) (w 0x8ac2de80a10166 0x4401281ab01f2 0x4003852f015a 0xfa01bc0150036))) (q (q (w 0x8ec01040438086 0xdc0508043019e 0x6c01281ab002a 0x429780ad0022) (w 0x1e10f8001800e 0x2008c09b0001 0x314000401582e6 0x8605e80008037)) (q (w 0x2012c0bf0001 0x8bc00040378172 0x11e00381668087 0x2026c1cf0001) (w 0x1d7c00040538e6a 0xb6016800080ab 0x2035c48f0001 0x1c123406d88f2)))) (q (q (q (w 0x1f6372800080f3 0x2043c2570001 0x13040004089897a 0x2663828000811f) (w 0x204dc4c50001 0x5fc000409d8306 0x2ae0a580008153 0x2056c4c70001)) (q (w 0x1c3400040b181b2 0x2d606180008167 0x205bc4cd0001 0x7fc00040b9856a) (w 0x60cc80008177 0x32202fc00700bd 0x27c0944007800e 0x1940a383e6813f))) (q (q (w 0x27a031c07b00c6 0x1402016c0b3005a 0x8fc29540658042 0x2ce1198042813f) (w 0x1424286876d051d 0x27c29640bd8a22 0x2fe01b8300813f 0x108407380030459)) (q (w 0x3840164003843a 0xb606380118022 0x140401681a30395 0x4405f8011006e) (w 0x13dc1b083768023 0x2c4008402d8a1a 0x14e1ca80528023 0x14542aa81ad09c5))))) (q (q (q (q (w 0x2fe09180108163 0x8ac2de84e9020d 0xd3a060c15b0022 0x2ce06080110166) (w 0xc41fc80590161 0x155407c801103de 0x1512058c0110356 0x155c0588555097e)) (q (w 0x145407f80530a02 0x30405980ef0a5e 0x10fc03c40538022 0xa42a9407982ee) (w 0x2c616c85088053 0x164410a8079020d 0x64a03cc1ab069e 0x11a059c22b0b7a))) (q (q (w 0x107404640238046 0x14c1ca85fe808f 0x84c0fc8248811b 0x16440f181ab0096) (w 0x16f40de84670183 0x8b400880030456 0x2941168063014a 0x23410284ad00a6)) (q (w 0xaa416980b08187 0xa040d5848503de 0x14442f5813103a2 0x8ac25180c30a1e) (w 0x922058c011011a 0x6ac0c7814303b6 0x119c04f8591069e 0x125c101844d037a)))) (q (w 0x18c2958147040a 0x1414116800301ce 0x81421984ad0162 0x14c04680a50406) (w 0x38022 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,100616723734642),(1,1035927980457484320),(2,6125540257300004097690147737665578),(3,34456452142077007930638368),(4,216198622784774158),(5,1761313),(6,103371644061222677013782550),(7,1396146123604959254),(8,46),(10,1925291),(11,1058472916629209118),(12,103371237971617337102188566),(13,1794203),(16,14698127515),(17,477405752642912262),(18,1302683),(19,10604380193),(20,111229809516656373625462832),(21,25840670990350),(22,856725237389638850569404923930),(23,411071235719622812321058979655455657353222),(26,8486484171882575962143),(27,1286299),(29,986400479318876313),(31,129208120197234),(33,12617859226),(34,932333094333259921),(35,127242652495633466190471199),(36,10551893420373096783894),(37,175925551767584),(38,12282388594),(40,1794255),(42,12617777311),(43,4243161012352741285919),(44,7637672708778065272974),(45,12618559321049605070875),(46,1360113478899384334),(47,1072090532207275337998464704534),(48,486444838540402720),(50,14698111004),(53,15772377298),(54,1053943480156758130),(55,166029410222094),(56,990912328974418034),(58,83566574952471),(59,963870386419859479),(60,792372902952981750634516889632),(62,100617462038685),(63,130874152897481455849300000),(67,120410885709939),(68,12617965682),(71,100616723710066),(75,7896026206101379940494),(76,12684951709),(77,103366375194738),(78,1058445978661765235),(80,85772108693537),(81,968361341327909006),(83,8523413693780991590447),(84,12281856078),(85,100615649935474),(86,100066967896179),(89,26391433527310),(90,120409141207199),(91,14698561693),(92,1058466873409642653),(93,93697433009155169958764575),(94,8634058124475138129950),(95,126457663111200),(96,792372901071377815322396606470),(101,1040453024656056434),(106,79168864116768),(107,1058472920454709362),(109,1053925885352951841),(113,1360166255457517582),(115,1288047087694594062),(119,704545),(132,1558296054712647754),(133,103371644061222679429931095),(143,1657522581810946093),(144,222104838832168),(146,287),(158,1558295504352788506),(171,1504245711217672206),(175,32340684347767820887670790),(183,17594266599438),(188,355810211233259542),(189,2066251526631850164238),(201,1360113478899417102),(202,1360112928808026126),(222,413),(224,481935193746874447),(229,3221487645),(245,30790016974870),(247,463901001410535438),(248,1695915),(257,432),(258,420),(261,968374537144442910),(270,428),(275,247715023680618510),(277,424),(278,17594266632214),(280,856757880895007686586643243027),(286,2351151),(293,927828394858102817),(296,56826155070417468740812952),(298,32342566095827116572925966),(311,4026925088),(313,3758489632),(324,12027736552154121953286),(329,63779392602162),(335,517963990832963606),(341,2332729671694044334416522490560518),(352,199018786078797),(371,12618554794363857715222),(377,3758481440),(378,120410953375858),(379,355810211233259546),(380,119311374639219),(384,10604478497),(387,175925887434799),(390,1058472920589369458),(391,3506223),(393,47834259308566),(395,391221394537554136215129939994),(423,4026916896),(459,15705333875),(464,11437373169657520111647),(484,1558295504352813130),(500,7600878300365559554063),(508,10604445729),(509,12617969311018801094687),(516,100615985512601),(526,3449143),(528,3514655),(530,10671595670),(532,128656685768782),(535,23878056036510077672480790),(544,3318087),(549,94018982895770),(550,3547439),(552,644071375254192175),(555,3383607),(556,13892845727),(557,3547447),(567,3547457),(569,3210111814629971255314),(574,3514703),(576,130872971697813208642543630),(577,3514711),(580,3514715),(592,3416427),(598,3449203),(599,3408030),(628,126456051392551),(649,12618090908207934595091),(658,8486430115490425069607),(709,1695899),(712,175925618925600),(713,13892698183),(720,968374535870169230),(734,3481903),(749,127008023109774),(773,1687696),(779,15772278929),(794,87971601793169),(796,10671571089),(799,66498742218954119836795020),(804,824246703410593945),(809,1040449725517127830),(817,113810125045910),(849,225331384385924658206408327174),(876,129758144053347),(900,1824007878944710662),(916,15906611372),(923,202325776760880),(950,128653464543262),(963,1823983689688825871),(970,12215058489),(985,1695815)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0xe4116807b0181 0x80c22681bd08ce 0x126c08f812080a7 0x42046c70900c7) (w 0x1134037409f814e 0x1642037c0110406 0x6f4233806f03f2 0xfea037c01102de)) (q (w 0x1e1c17785130512 0x120c25280630882 0x8740de82150426 0x18e01c82f3069e) (w 0x29e2a5808502dd 0x7d40ad86d907c5 0xf441ff80b300ba 0x1840d582f3069e))) (q (q (w 0x8142568203089a 0x2c600183990022 0x1740ca81750045 0x7d403482928047) (w 0xffc09080790f0e 0x11341ea82150426 0x184179834f08de 0xc1cc820300a6)) (q (w 0x145405880110776 0xf4214806080d3 0x44001839900de 0x1db4030406f80d2) (w 0x44030c0030732 0x8a037c06f00d2 0xe1c17283e703f6 0x2042a5809f0ca6)))) (q (q (q (w 0x12b4039807b010a 0x80c102816f089a 0x29a011c3bb0022 0x8e0118397013e) (w 0xc400185db00dd 0x44168806280f3 0x8c1cc80790a96 0x182001c00300de)) (q (w 0x14bc008800300d2 0x80c24081788007 0xc2a281ab007a 0x10a001c5150022) (w 0xd3c11981f10b16 0xf22001c0030022 0x8e14384730d46 0x62021c03d0a89))) (q (q (w 0x120c05b82e501f2 0xe1200cc0ef043a 0xda400580f905f2 0xc07f8501016e) (w 0xaac17f810880c3 0xc4c14d82870046 0xbac10e8489053e 0xaac14180568047)) (q (w 0x8c06e8083027a 0xe642a882eb0462 0x87424484830842 0x1514001806101de) (w 0x8c03080348047 0x6ac05940238006 0x3bc3d98056806b 0x18400180230aa2))))) (q (q (q (q (w 0x10404b40038a2a 0x1682011c635022a 0x198a02bc20300fe 0x1e5417940618122) (w 0x149400784ec80c7 0x7600e80ac801f 0x3e422c406981e6 0x1e631c800280df)) (q (w 0x1f2031c0630021 0x14089825102b6 0x7cc0e582430a02 0x1092002c1db0466) (w 0x1428083990216 0x152c11980b50396 0x18e40d580d504e6 0x80c226821d0906))) (q (q (w 0x44001806300ae 0x15e0308002800b 0x13c039859305cd 0x87424180510cc6) (w 0x1403180570a96 0x45c03440058006 0x1600280030812 0x1ca41eb827d0c7d)) (q (w 0x19241e681870142 0x27400a8013003e 0xc02a807901e6 0xeaa009c00501f2) (w 0x36c09583d30e6e 0xa0401881ab01c6 0xe5c039800d05ce 0x1e4078800b010e)))) (q (q (q (w 0x120c00180f901e6 0x1294101844d061e 0x3bc0098011037a 0x102400e400d800a) (w 0x1407c80f3001a 0x1407c84590006 0xe00180250006 0x3a002c09301ad)) (q (w 0x5ec22b83e9007a 0x362c881ab08ce 0x39c03980a50155 0xc05480110092) (w 0xc0548011007a 0x42009c125001f 0x5c00ec54502f2 0xc341c240178006))) (q (q (w 0x3e418083690172 0x1dc00b8003007e 0x80a002c003000a 0x1d4297401f80be) (w 0x360028011001a 0x4c413981a5000d 0xc00685050a1e 0xfe43ca80050022)) (q (w 0x1e1798010800b 0x3600280130a29 0x44054803d0069 0x1454001800102b6) (w 0x16002800d0602 0x124c239838d0581 0x704156870902ae 0x16c1d084f1025e)))))) (q (q (q (q (q (w 0x120c22d84a100ce 0x95411381eb08fa 0x13cc10e8203095e 0x1dc01e87950206) (w 0x3bc180852f0496 0x1400180630016 0x85c003400d8022 0x341fc850509ce)) (q (w 0x361198088800f 0xbca007c23d001d 0x4400580130416 0x2e0038003009a) (w 0x4e00180950155 0xc05482f70021 0x13cc18b84f08063 0x3bc08180ff00ca))) (q (q (w 0xc05480110062 0x1c0058013014a 0x6c0164031800a 0xc410e8489006e) (w 0x1c0058013014a 0xbd40354005800a 0xc0658070800f 0xc1c11980548017)) (q (w 0x18c07c81bd08ce 0x4e3ca8011000a 0x26c119863901a9 0x1401280110006) (w 0x112c047402d8026 0xb407c80250006 0x18a002c0050026 0xc00282d10152)))) (q (q (q (w 0x4a016c3f90027 0x16002802d00de 0x4e001801f0021 0x2e2003c003000d) (w 0x21400b401f86da 0x13a42178544802f 0xb604280110356 0x152c02880170a5d)) (q (w 0xb42974017800e 0x5c003854b00a2 0x1c01f80be800f 0xcc00440078006) (w 0x440d5861709c6 0x9ba003c515000e 0x1c006c1ab001a 0x2003c0030022))) (q (q (w 0xea00ac003002a 0xc0400280f9003e 0xfc2aa4017800e 0x7ba00fc003002e) (w 0x3bc01e8205008e 0x4400f85450262 0x1c18080150a5e 0xfc30b84de803f)) (q (w 0x162016c1050006 0xe84013826b08a2 0xb40988205083a 0x14bc0088017003e) (w 0xc0407c801501de 0x1e28a8005000e 0xa4098802f0025 0x84c25285bd0072))))) (q (q (q (q (w 0x6f41158009042a 0x440d582f3069e 0xe404680528013 0xac02585510426) (w 0x119c1a7839905e6 0x4e00881bd094a 0x5604280510039 0x14001821b00d9)) (q (w 0x2e00d800a802f 0x2c2a580150a5d 0x22005c52f0026 0x1454297800b000e) (w 0x2400c83008013 0x84c097815e8017 0x64c02e8557042a 0x119c05781ab060e))) (q (q (w 0x89c0de822b0b7a 0x14bc04280070022 0x2ec2a8800901de 0x81420e8227014a) (w 0x14bc07780850016 0x11400880430012 0x1400480f90602 0x1454004810509c6)) (q (w 0x2e008800f0013 0x3e01080990135 0x40ad80350021 0x4401e800b0602) (w 0x2e00180090152 0x36001800d0021 0x5c0ad800f0179 0xb4400683010002)))) (q (w 0x1c00480030152 0x9401140018016 0x402080a2800f 0x182c0008007000a) (w 0x14000811708b2 0x22c01280aa800f 0x140018001000e 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h55 h56 h59 h60 h61 h67 h69 h95 h96 h112 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have u62 := (R (R (R Z4167 u60 60) u124 124) u126 126)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R Z1366 u59 59),(R (R u62 (R Z3198 u61 61) 62) u64 64),(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨Z529,Z1746,Z3718,Z529⟩,⟨Z782,(R u34 Z2134 34),(R (R Z3959 u60 60) u124 124),Z782⟩,⟨(R u82 Z1109 82),(R u128 (R u112 Z2473 112) 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R Z1469 u61 61),Z3337,(R u69 (R u65 Z237 65) 69)⟩,⟨Z616,(R u98 Z1828 98),Z3803,Z616⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2198,(R (R Z4032 u60 60) u124 124),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2623,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u69 Z328 69),(R u62 (R u32 Z1513 32) 62),Z3517,(R u69 Z328 69)⟩,⟨(R u69 Z659 69),(R u40 (R u34 Z1906 34) 40),Z3879,(R u69 Z659 69)⟩,⟨(R (R Z967 u67 67) u81 81),Z2276,Z4108,(R (R Z967 u67 67) u81 81)⟩,⟨Z1236,(R (R Z2721 u55 55) u61 61),Z1236,Z1236⟩⟩,⟨⟨(R u1 Z417 1),(R u63 Z1572 63),Z3595,(R u1 Z417 1)⟩,⟨Z729,(R u56 (R u40 Z2017 40) 56),Z3913,Z729⟩,⟨Z1032,(R u62 Z2339 62),Z1032,Z1032⟩,⟨(R u82 Z1319 82),(R (R Z2933 u59 59) u61 61),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1389 u95 95) u123 123),(R u63 Z3246 63),(R u1 Z102 1)⟩,⟨Z536,(R Z1769 u33 33),Z3739,Z536⟩,⟨(R u32 Z789 32),(R u98 Z2152 98),Z3969,(R u32 Z789 32)⟩,⟨(R u82 Z1121 82),Z2499,(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨(R u69 Z275 69),(R Z1494 u95 95),Z3424,(R u69 Z275 69)⟩,⟨Z622,Z1852,Z3830,Z622⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2217 u111 111) u123 123),Z4040,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1190 32),(R (R Z2642 u119 119) u123 123),(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨Z335,Z1534,Z3538,Z335⟩,⟨Z707,(R u34 Z1922 34),Z3883,Z707⟩,⟨(R u82 Z997 82),(R Z2300 u61 61),Z4119,(R u82 Z997 82)⟩,⟨(R Z1260 u17 17),(R (R Z2747 u119 119) u125 125),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u1 Z424 1),(R u32 Z1620 32),Z3615,(R u1 Z424 1)⟩,⟨Z749,Z2067,Z3923,Z749⟩,⟨Z1051,(R u112 Z2359 112),Z1051,Z1051⟩,⟨(R u82 Z1328 82),Z2948,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1394,Z3319,(R (R Z191 u66 66) u67 67)⟩,⟨Z557,Z1789,Z3765,Z557⟩,⟨Z805,(R u98 Z2161 98),Z3976,Z805⟩,⟨(R Z1151 u55 55),Z2525,(R Z1151 u55 55),(R Z1151 u55 55)⟩⟩,⟨⟨Z300,(R (R Z1499 u95 95) u125 125),Z3465,Z300⟩,⟨Z634,Z1881,Z3849,Z634⟩,⟨Z935,Z2223,Z4053,Z935⟩,⟨(R u32 Z1199 32),Z2647,(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨(R u69 Z342 69),(R u63 (R u32 Z1557 32) 63),Z3559,(R u69 Z342 69)⟩,⟨Z719,Z1958,Z3895,Z719⟩,⟨(R u82 Z1007 82),(R (R Z2323 u111 111) u125 125),(R (R Z4131 u60 60) u124 124),(R u82 Z1007 82)⟩,⟨(R (R Z1282 u73 73) u81 81),Z2753,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R (R u32 Z1630 32) u64 64),Z3620,(R (R Z510 u66 66) u73 73)⟩,⟨(R (R Z773 u95 95) u111 111),(R Z2089 u33 33),Z3930,(R (R Z773 u95 95) u111 111)⟩,⟨(R u69 Z1065 69),(R u112 Z2370 112),(R u69 Z1065 69),(R u69 Z1065 69)⟩,⟨Z1337,(R (R Z2961 u123 123) u125 125),Z1337,Z1337⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1423,Z3327,(R u69 (R u65 Z227 65) 69)⟩,⟨(R (R Z564 u67 67) u73 73),(R u40 (R u34 Z1800 34) 40),Z3789,(R (R Z564 u67 67) u73 73)⟩,⟨(R u112 Z812 112),(R Z2191 u59 59),Z4018,(R u112 Z812 112)⟩,⟨(R Z1176 u95 95),Z2594,(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨Z317,(R u32 Z1503 32),Z3493,Z317⟩,⟨(R u69 Z652 69),Z1892,Z3868,(R u69 Z652 69)⟩,⟨Z952,(R u112 Z2256 112),Z4062,Z952⟩,⟨Z1214,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1214,Z1214⟩⟩,⟨⟨(R Z402 u104 104),(R u63 Z1566 63),Z3575,(R Z402 u104 104)⟩,⟨Z723,(R (R Z2007 u104 104) u119 119),Z3902,Z723⟩,⟨(R u82 Z1011 82),(R (R Z2328 u111 111) u125 125),(R (R Z4165 u60 60) u124 124),(R u82 Z1011 82)⟩,⟨(R u18 Z1297 18),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z522,(R u98 Z1735 98),Z3649,Z522⟩,⟨Z777,(R (R Z2114 u73 73) u97 97),Z3945,Z777⟩,⟨(R u18 Z1087 18),(R u63 Z2398 63),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1349,(R (R Z2989 u50 50) u60 60),Z1349,Z1349⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z1367 u59 59),(R (R u62 (R Z3199 u61 61) 62) u64 64),(R u1 Z99 1)⟩,⟨Z530,Z1751,Z3722,Z530⟩,⟨(R u32 Z783 32),(R u98 Z2145 98),Z3963,(R u32 Z783 32)⟩,⟨(R u82 Z1113 82),(R u128 (R u112 Z2477 112) 128),(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R Z1470 u61 61),Z3339,(R u69 (R u65 Z238 65) 69)⟩,⟨Z617,(R u98 Z1829 98),Z3806,Z617⟩,⟨(R u82 Z906 82),Z2200,Z4034,(R u82 Z906 82)⟩,⟨Z1182,Z2630,Z1182,Z1182⟩⟩,⟨⟨(R u69 Z329 69),(R u62 (R u32 Z1515 32) 62),Z3521,(R u69 Z329 69)⟩,⟨Z660,(R u34 Z1910 34),Z3880,Z660⟩,⟨(R u18 Z972 18),Z2281,Z4109,(R u18 Z972 18)⟩,⟨Z1247,(R (R Z2722 u55 55) u61 61),Z1247,Z1247⟩⟩,⟨⟨(R u1 Z420 1),(R u63 Z1573 63),Z3596,(R u1 Z420 1)⟩,⟨Z735,(R u56 (R u40 Z2021 40) 56),(R (R Z3916 u60 60) u124 124),Z735⟩,⟨Z1038,(R Z2351 u48 48),Z1038,Z1038⟩,⟨(R u82 Z1322 82),(R (R Z2934 u59 59) u61 61),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z1390 u95 95) u123 123),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z185⟩,⟨Z544,Z1777,Z3749,Z544⟩,⟨(R u32 Z791 32),(R u98 Z2154 98),Z3970,(R u32 Z791 32)⟩,⟨Z1129,(R (R (R Z2511 u17 17) u33 33) u50 50),Z1129,Z1129⟩⟩,⟨⟨(R u69 Z277 69),(R (R Z1495 u95 95) u125 125),Z3460,(R u69 Z277 69)⟩,⟨Z628,Z1854,Z3835,Z628⟩,⟨Z917,(R (R Z2219 u111 111) u123 123),Z4044,Z917⟩,⟨(R u56 (R u32 Z1191 32) 56),(R Z2644 u123 123),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨Z336,(R (R Z1549 u96 96) u126 126),Z3540,Z336⟩,⟨Z713,(R u98 Z1936 98),Z3884,Z713⟩,⟨(R u82 Z998 82),(R Z2302 u61 61),(R (R Z4122 u60 60) u124 124),(R u82 Z998 82)⟩,⟨Z1262,(R (R Z2748 u119 119) u125 125),Z1262,Z1262⟩⟩,⟨⟨(R u1 Z426 1),(R u32 Z1623 32),Z3617,(R u1 Z426 1)⟩,⟨Z750,Z2076,Z3924,Z750⟩,⟨Z1053,Z2362,Z1053,Z1053⟩,⟨(R u82 Z1329 82),Z2958,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u32 Z1395 32),Z3321,(R u69 (R u65 Z221 65) 69)⟩,⟨(R (R Z559 u67 67) u73 73),(R (R Z1794 u67 67) u97 97),Z3773,(R (R Z559 u67 67) u73 73)⟩,⟨(R u112 Z807 112),(R u98 Z2163 98),Z3978,(R u112 Z807 112)⟩,⟨(R Z1153 u55 55),(R (R (R Z2537 u81 81) u97 97) u114 114),(R Z1153 u55 55),(R Z1153 u55 55)⟩⟩,⟨⟨Z308,Z1500,Z3467,Z308⟩,⟨(R u69 Z646 69),(R u69 Z1882 69),Z3854,(R u69 Z646 69)⟩,⟨(R Z941 u17 17),(R u112 Z2250 112),Z4055,(R Z941 u17 17)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u56 Z2653 56),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨Z346,(R u63 (R u32 Z1560 32) 63),Z3560,Z346⟩,⟨Z720,Z1971,Z3896,Z720⟩,⟨(R u82 Z1008 82),(R Z2324 u111 111),Z4153,(R u82 Z1008 82)⟩,⟨(R (R Z1285 u73 73) u81 81),(R u62 (R u56 Z2755 56) 62),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩⟩,⟨⟨Z512,(R (R u32 Z1631 32) u64 64),Z3632,Z512⟩,⟨(R (R Z774 u95 95) u111 111),Z2093,Z3935,(R (R Z774 u95 95) u111 111)⟩,⟨(R u69 Z1069 69),(R Z2380 u126 126),(R u69 Z1069 69),(R u69 Z1069 69)⟩,⟨Z1341,(R (R Z2964 u123 123) u125 125),Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1428,Z3328,(R u69 (R u65 Z231 65) 69)⟩,⟨Z565,(R u34 Z1801 34),Z3799,Z565⟩,⟨(R u112 Z818 112),(R Z2193 u59 59),Z4022,(R u112 Z818 112)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2615 u55 55) u59 59),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z318,(R u62 (R u32 Z1504 32) 62),Z3495,Z318⟩,⟨(R u69 Z653 69),(R u69 Z1893 69),Z3873,(R u69 Z653 69)⟩,⟨Z961,Z2258,(R (R Z4063 u60 60) u124 124),Z961⟩,⟨(R (R Z1230 u96 96) u120 120),Z2700,(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R Z403 u104 104),(R u63 Z1568 63),Z3579,(R Z403 u104 104)⟩,⟨Z724,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3906,Z724⟩,⟨Z1023,Z2329,Z1023,Z1023⟩,⟨(R u18 Z1299 18),Z2912,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z524,(R u98 Z1736 98),Z3684,Z524⟩,⟨Z778,(R (R Z2115 u73 73) u97 97),Z3949,Z778⟩,⟨(R u18 Z1094 18),(R u63 Z2399 63),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1355,Z3001,Z1355,Z1355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1370,(R (R u62 (R Z3200 u61 61) 62) u64 64),(R u1 Z100 1)⟩,⟨Z531,Z1763,Z3733,Z531⟩,⟨(R u32 Z785 32),(R u98 Z2148 98),Z3964,(R u32 Z785 32)⟩,⟨(R u82 Z1115 82),(R u112 (R (R Z2483 u104 104) u111 111) 112),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R Z1471 u61 61),Z3341,(R u69 (R u65 Z239 65) 69)⟩,⟨Z618,(R u98 Z1839 98),Z3826,Z618⟩,⟨(R u82 Z907 82),Z2205,Z4038,(R u82 Z907 82)⟩,⟨(R u32 Z1184 32),Z2636,(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨(R u69 Z330 69),(R u62 (R u32 Z1516 32) 62),Z3524,(R u69 Z330 69)⟩,⟨(R u69 Z664 69),(R u40 (R u34 Z1916 34) 40),Z3881,(R u69 Z664 69)⟩,⟨(R u18 Z981 18),(R Z2297 u61 61),(R (R Z4112 u60 60) u124 124),(R u18 Z981 18)⟩,⟨Z1248,(R (R Z2724 u55 55) u61 61),Z1248,Z1248⟩⟩,⟨⟨(R u1 Z421 1),(R u32 Z1617 32),Z3613,(R u1 Z421 1)⟩,⟨Z747,Z2064,Z3918,Z747⟩,⟨(R (R Z1046 u5 5) u17 17),(R u112 Z2356 112),(R (R Z1046 u5 5) u17 17),(R (R Z1046 u5 5) u17 17)⟩,⟨(R u82 Z1323 82),(R (R Z2935 u59 59) u61 61),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨Z187,(R (R Z1392 u95 95) u123 123),Z3317,Z187⟩,⟨Z545,Z1778,Z3756,Z545⟩,⟨(R u32 Z794 32),(R u98 Z2157 98),Z3971,(R u32 Z794 32)⟩,⟨Z1132,(R (R (R Z2512 u17 17) u33 33) u50 50),Z1132,Z1132⟩⟩,⟨⟨(R u69 Z282 69),(R (R Z1496 u95 95) u125 125),Z3462,(R u69 Z282 69)⟩,⟨Z630,Z1866,Z3837,Z630⟩,⟨Z922,(R (R Z2221 u111 111) u123 123),Z4045,Z922⟩,⟨(R u56 Z1192 56),(R (R Z2645 u119 119) u123 123),(R u56 Z1192 56),(R u56 Z1192 56)⟩⟩,⟨⟨(R u69 Z340 69),(R (R Z1550 u96 96) u126 126),Z3543,(R u69 Z340 69)⟩,⟨Z716,(R u98 Z1937 98),Z3885,Z716⟩,⟨(R u82 Z999 82),Z2307,Z4127,(R u82 Z999 82)⟩,⟨Z1265,(R (R Z2750 u119 119) u125 125),Z1265,Z1265⟩⟩,⟨⟨Z497,(R (R u32 Z1628 32) u64 64),Z3618,Z497⟩,⟨Z751,Z2077,Z3928,Z751⟩,⟨(R u69 Z1063 69),Z2364,(R u69 Z1063 69),(R u69 Z1063 69)⟩,⟨(R u82 Z1331 82),(R (R Z2959 u123 123) u125 125),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u32 Z1399 32),Z3324,(R u69 (R u65 Z225 65) 69)⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1795 u67 67) u97 97),Z3774,(R (R Z560 u67 67) u73 73)⟩,⟨Z808,Z2170,(R (R Z3979 u60 60) u124 124),Z808⟩,⟨(R Z1154 u55 55),(R (R (R Z2538 u81 81) u97 97) u114 114),(R Z1154 u55 55),(R Z1154 u55 55)⟩⟩,⟨⟨Z309,(R u32 Z1501 32),Z3488,Z309⟩,⟨Z647,Z1886,Z3861,Z647⟩,⟨Z948,Z2253,Z4059,Z948⟩,⟨(R u56 (R u32 Z1202 32) 56),(R (R Z2671 u50 50) u60 60),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z400,(R u63 (R u32 Z1562 32) 63),Z3561,Z400⟩,⟨Z721,(R Z1984 u55 55),Z3897,Z721⟩,⟨(R u82 Z1009 82),(R (R Z2325 u111 111) u125 125),(R (R Z4156 u60 60) u124 124),(R u82 Z1009 82)⟩,⟨(R (R Z1286 u73 73) u81 81),(R u62 (R u56 Z2768 56) 62),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩⟩,⟨⟨Z518,(R (R u32 Z1632 32) u64 64),Z3639,Z518⟩,⟨(R (R Z775 u95 95) u111 111),Z2102,(R (R Z3938 u60 60) u124 124),(R (R Z775 u95 95) u111 111)⟩,⟨(R u18 Z1077 18),(R u63 Z2394 63),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1343,Z2965,Z1343,Z1343⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z1446 u96 96) u124 124),Z3333,(R u69 (R u65 Z232 65) 69)⟩,⟨Z613,(R u40 (R u34 Z1811 34) 40),Z3800,Z613⟩,⟨(R u112 Z821 112),(R Z2195 u59 59),Z4023,(R u112 Z821 112)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2616 u55 55) u59 59),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z320,(R u62 Z1507 62),Z3496,Z320⟩,⟨Z654,(R u69 Z1894 69),Z3874,Z654⟩,⟨(R (R Z964 u67 67) u81 81),(R u112 Z2262 112),Z4103,(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z1234 u96 96) u120 120),Z2710,(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R Z404 u104 104),(R u63 Z1569 63),Z3589,(R Z404 u104 104)⟩,⟨Z725,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3908,Z725⟩,⟨Z1025,(R u62 Z2335 62),Z1025,Z1025⟩,⟨(R u18 Z1303 18),Z2921,(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩,⟨⟨Z525,(R u98 Z1739 98),Z3686,Z525⟩,⟨Z779,(R u34 Z2119 34),Z3951,Z779⟩,⟨(R u82 Z1103 82),(R u63 Z2401 63),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R Z1363 u59 59),(R (R (R Z3017 u114 114) u124 124) u126 126),(R Z1363 u59 59),(R Z1363 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z1381,(R (R u62 (R Z3201 u61 61) 62) u64 64),(R u1 Z101 1)⟩,⟨Z532,Z1764,Z3735,Z532⟩,⟨Z788,(R u98 Z2151 98),Z3965,Z788⟩,⟨(R u82 Z1120 82),Z2488,(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨(R u69 Z244 69),(R Z1473 u61 61),Z3385,(R u69 Z244 69)⟩,⟨Z621,(R u98 Z1841 98),Z3829,Z621⟩,⟨(R u82 Z910 82),Z2211,Z4039,(R u82 Z910 82)⟩,⟨(R u32 Z1187 32),(R (R Z2641 u119 119) u123 123),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨Z334,Z1532,Z3536,Z334⟩,⟨(R Z667 u73 73),(R u40 (R u34 Z1917 34) 40),Z3882,(R Z667 u73 73)⟩,⟨(R u18 Z985 18),(R Z2299 u61 61),Z4114,(R u18 Z985 18)⟩,⟨(R Z1259 u17 17),Z2736,(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨(R u1 Z423 1),(R u32 Z1618 32),Z3614,(R u1 Z423 1)⟩,⟨Z748,Z2065,Z3919,Z748⟩,⟨(R (R Z1048 u5 5) u17 17),(R u112 Z2357 112),(R (R Z1048 u5 5) u17 17),(R (R Z1048 u5 5) u17 17)⟩,⟨(R u82 Z1325 82),(R (R Z2938 u59 59) u61 61),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z1393 u95 95) u123 123),Z3318,(R (R Z190 u66 66) u67 67)⟩,⟨Z548,Z1780,Z3763,Z548⟩,⟨Z804,(R u98 Z2160 98),Z3975,Z804⟩,⟨Z1141,(R (R (R Z2513 u17 17) u33 33) u50 50),Z1141,Z1141⟩⟩,⟨⟨Z288,(R (R Z1497 u95 95) u125 125),Z3464,Z288⟩,⟨Z631,Z1880,Z3848,Z631⟩,⟨Z934,(R (R Z2222 u111 111) u123 123),(R (R Z4048 u60 60) u124 124),Z934⟩,⟨(R u56 (R u32 Z1197 32) 56),(R (R Z2646 u119 119) u123 123),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u69 Z341 69),(R (R Z1552 u96 96) u126 126),Z3553,(R u69 Z341 69)⟩,⟨Z718,(R u98 Z1948 98),Z3886,Z718⟩,⟨(R u82 Z1000 82),Z2309,Z4128,(R u82 Z1000 82)⟩,⟨Z1274,(R (R Z2752 u119 119) u125 125),Z1274,Z1274⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),(R (R u32 Z1629 32) u64 64),Z3619,(R (R Z509 u66 66) u73 73)⟩,⟨Z755,Z2080,Z3929,Z755⟩,⟨Z1064,(R u112 Z2368 112),Z1064,Z1064⟩,⟨(R u82 Z1332 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u32 Z1400 32),Z3325,(R u69 (R u65 Z226 65) 69)⟩,⟨(R (R Z562 u67 67) u73 73),(R (R Z1796 u67 67) u97 97),Z3787,(R (R Z562 u67 67) u73 73)⟩,⟨(R u112 Z810 112),Z2185,Z4017,(R u112 Z810 112)⟩,⟨(R Z1155 u55 55),(R (R (R Z2539 u81 81) u97 97) u114 114),(R Z1155 u55 55),(R Z1155 u55 55)⟩⟩,⟨⟨Z310,(R u32 Z1502 32),Z3491,Z310⟩,⟨Z648,(R u69 Z1887 69),Z3866,Z648⟩,⟨Z950,(R u112 Z2254 112),Z4060,Z950⟩,⟨Z1211,(R (R Z2696 u114 114) u120 120),Z1211,Z1211⟩⟩,⟨⟨(R Z401 u104 104),(R u63 (R u32 Z1563 32) 63),Z3572,(R Z401 u104 104)⟩,⟨Z722,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3900,Z722⟩,⟨(R u82 Z1010 82),(R (R Z2326 u111 111) u125 125),(R (R Z4160 u60 60) u124 124),(R u82 Z1010 82)⟩,⟨(R u18 Z1290 18),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z519,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3641,Z519⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2112 u73 73) u97 97),Z3940,(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z1081 18),(R u63 Z2396 63),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1344,(R u62 Z2971 62),Z1344,Z1344⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z1447,Z3335,(R u69 (R u65 Z233 65) 69)⟩,⟨Z614,(R u98 Z1827 98),Z3801,Z614⟩,⟨(R u18 Z890 18),(R Z2196 u59 59),Z4024,(R u18 Z890 18)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2620 u55 55) u59 59),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z323 u5 5),(R u62 Z1510 62),Z3498,(R Z323 u5 5)⟩,⟨(R u69 Z658 69),(R u69 Z1898 69),Z3875,(R u69 Z658 69)⟩,⟨(R (R Z966 u67 67) u81 81),(R u112 Z2267 112),Z4104,(R (R Z966 u67 67) u81 81)⟩,⟨Z1235,Z2719,Z1235,Z1235⟩⟩,⟨⟨(R Z405 u104 104),(R u63 Z1571 63),Z3591,(R Z405 u104 104)⟩,⟨Z726,(R u56 (R u40 Z2014 40) 56),Z3912,Z726⟩,⟨Z1027,(R u62 Z2337 62),Z1027,Z1027⟩,⟨(R u82 Z1316 82),Z2922,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z528,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3706,Z528⟩,⟨(R u32 Z780 32),(R u34 Z2128 34),Z3956,(R u32 Z780 32)⟩,⟨(R u82 Z1107 82),(R u63 Z2402 63),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z1364 u59 59),(R u62 Z3195 62),(R Z1364 u59 59),(R Z1364 u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
