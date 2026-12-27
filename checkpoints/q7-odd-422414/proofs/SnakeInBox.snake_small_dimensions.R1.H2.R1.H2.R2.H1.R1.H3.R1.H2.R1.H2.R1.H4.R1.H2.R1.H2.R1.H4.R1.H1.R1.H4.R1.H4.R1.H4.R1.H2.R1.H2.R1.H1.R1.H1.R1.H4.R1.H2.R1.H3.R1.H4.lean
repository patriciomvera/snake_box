import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s2400002 : Store4 := (node (node (node (node (node (lf 155655) (lf 7717937171) (lf 1053968771944571042) (lf 126453501706256)) (node (lf 43432789794823) (lf 1035945575865442438) (lf 139104127393965) (lf 16107462768)) (node (lf 118208171532435) (lf 7583948817) (lf 3260675) (lf 136355146301546)) (node (lf 811043) (lf 66526426882073) (lf 3490135) (lf 811043))) (node (node (lf 11208302727) (lf 100617260679318) (lf 128108608643239) (lf 126454038577176)) (node (lf 792721505079378056) (lf 58829979607051) (lf 1666395090623021106) (lf 136351656640566)) (node (lf 50029859659795) (lf 120410953392339) (lf 3473695) (lf 50029859659795)) (node (lf 1368103) (lf 1794139) (lf 3342691) (lf 1368103))) (node (node (lf 1138699) (lf 614467) (lf 136904835915977) (lf 16241623154)) (node (lf 86321931657363) (lf 1679437) (lf 139104664576213) (lf 131955220676686)) (node (lf 981871590588432522) (lf 7852466261) (lf 3506479) (lf 981871590588432522)) (node (lf 11879653543) (lf 1810525) (lf 3375473) (lf 11879653543))) (node (node (lf 86321394720907) (lf 47834057990151) (lf 129758144512202) (lf 16912728094)) (node (lf 47832446984211) (lf 5302214671) (lf 16712106216) (lf 133055537627226)) (node (lf 10805829783) (lf 12617996333166656798742) (lf 3211591) (lf 10805829783)) (node (lf 11879686285) (lf 778319) (lf 3359103) (lf 11879686285)))) (node (node (node (lf 1335431) (lf 133602945163411) (lf 1908965) (lf 136349106503696)) (node (lf 87420906365067) (lf 860233) (lf 1974385) (lf 16644333688)) (node (lf 118209782145159) (lf 598033) (lf 3449251) (lf 16913399920)) (node (lf 1859747) (lf 5973286937) (lf 3195229) (lf 1859747))) (node (node (lf 13355835527) (lf 8120623129) (lf 127558852591782) (lf 136349643374616)) (node (lf 3422740499) (lf 129206509478091) (lf 133605898215603) (lf 14630469699)) (node (lf 6107127827) (lf 133604958691475) (lf 3195173) (lf 6107127827)) (node (lf 6912663591) (lf 12765570287955625001034) (lf 3506535) (lf 6912663591))) (node (node (lf 2885902347) (lf 696393) (lf 132506789159081) (lf 10940039198)) (node (lf 99516339658901) (lf 761933) (lf 139104933028021) (lf 119861129461846)) (node (lf 720662262378037388) (lf 16443416787) (lf 3424567) (lf 720662262378037388)) (node (lf 15637815465) (lf 139103053766869) (lf 3391859) (lf 15637815465))) (node (node (lf 112710479126669) (lf 127007486189767) (lf 1941613) (lf 13825064995)) (node (lf 47832446984199) (lf 13893189830) (lf 139104664527069) (lf 15705350250)) (node (lf 720663361889681550) (lf 119311441649815) (lf 3293515) (lf 720663361889681550)) (node (lf 20267221006) (lf 6376087583) (lf 3473791) (lf 20267221006)))) (node (node (node (lf 89070240874630) (lf 16443154611) (lf 57731273482279) (lf 10200834072)) (node (lf 113810124972175) (lf 15638143177) (lf 16175136944) (lf 113261912113206)) (node (lf 720660063086346376) (lf 50033618231379) (lf 3383707) (lf 720660063086346376)) (node (lf 1482915) (lf 136903762043081) (lf 3318163) (lf 1482915))) (node (node (lf 7305658333200028598407) (lf 417835) (lf 62129454243881) (lf 12215091254)) (node (lf 14161191059) (lf 129206375243915) (lf 133605831098546) (lf 16241279043)) (node (lf 120407194837147) (lf 133605361344659) (lf 3326245) (lf 120407194837147)) (node (lf 127005875314855) (lf 121510733439179) (lf 3391851) (lf 127005875314855))) (node (node (lf 13624254603) (lf 1876169) (lf 9150666052578913616040) (lf 117658348077086)) (node (lf 1237015) (lf 15906480331) (lf 9298276040562678857908) (lf 131955757547606)) (node (lf 990878240020267148) (lf 14564368533) (lf 3350935) (lf 990878240020267148)) (node (lf 352267) (lf 139103053766813) (lf 3342709) (lf 352267))) (node (node (lf 17043571204107) (lf 127007083520135) (lf 139104396091627) (lf 14630469667)) (node (lf 100615582834835) (lf 13893157006) (lf 16980476124) (lf 2064613)) (node (lf 88521223381137) (lf 118761685926038) (lf 3178833) (lf 88521223381137)) (node (lf 132503030800529) (lf 761945) (lf 10470162448) (lf 132503030800529)))) (node (node (node (lf 4764852231) (lf 1396146124410372118) (lf 1612345848116297766) (lf 113259898847256)) (node (lf 97317584773263) (lf 1663051) (lf 63228563054643) (lf 126456051843126)) (node (lf 972865490711134344) (lf 50033618214931) (lf 3211543) (lf 972865490711134344)) (node (lf 1482925) (lf 136903761928345) (lf 3514795) (lf 1482925))) (node (node (lf 92919001391241) (lf 172626681348122) (lf 13282196226605859799080) (lf 14631010394)) (node (lf 12013756563) (lf 129207314768011) (lf 204517216788564) (lf 119860592590926)) (node (lf 120407194820747) (lf 1744981) (lf 3359023) (lf 120407194820747)) (node (lf 1035920284480454790) (lf 120960977617098) (lf 3244397) (lf 1035920284480454790))) (node (node (lf 11476885643) (lf 125358554317000) (lf 1630362445917274154) (lf 128653464518686)) (node (lf 47830836387863) (lf 15906480269) (lf 8121131097) (lf 15369715802)) (node (lf 1288081172555055126) (lf 1761367) (lf 3227973) (lf 1288081172555055126)) (node (lf 94569476931722) (lf 995415378645057692) (lf 3449251) (lf 94569476931722))) (node (node (lf 2080497675) (lf 127008023044231) (lf 139104127639725) (lf 15436374118)) (node (lf 118208171548823) (lf 647241) (lf 3162371) (lf 136354877866086)) (node (lf 1335331) (lf 5973401685) (lf 3342675) (lf 1335331)) (node (lf 131953274978448) (lf 13060772241828601151522) (lf 113259361976336) (lf 131953274978448))))) (node (node (node (node (lf 9518817198302440800262) (lf 11289920813158002606098) (lf 1089997568963535010) (lf 128652524994576)) (node (lf 5301723143) (lf 1646665) (lf 8855504637150434525356) (lf 16241279011)) (node (lf 118209782145171) (lf 925773) (lf 3293443) (lf 16913350762)) (node (lf 1368227) (lf 8120901717) (lf 3359067) (lf 1368227))) (node (node (lf 13355786375) (lf 450601) (lf 128108608413863) (lf 128653061865496)) (node (lf 792721505079361672) (lf 99739700883462732043010058) (lf 134706483716307) (lf 16912924726)) (node (lf 2080595979) (lf 133605092925651) (lf 3490079) (lf 2080595979)) (node (lf 3691323431) (lf 51133398278219) (lf 3408231) (lf 3691323431))) (node (node (lf 1812062219) (lf 680003) (lf 136904835915945) (lf 16644276344)) (node (lf 99516071190675) (lf 630859) (lf 139104664576181) (lf 133054732320846)) (node (lf 88521223397525) (lf 7852499029) (lf 3522863) (lf 88521223397525)) (node (lf 11342766217) (lf 6241869909) (lf 3457393) (lf 11342766217))) (node (node (lf 112709673787531) (lf 98530627489893313900199942) (lf 129758144512170) (lf 12214255651)) (node (lf 30238650327047) (lf 5302181903) (lf 16712106200) (lf 136354072559706)) (node (lf 10805829775) (lf 12617996332616565440534) (lf 3342663) (lf 10805829775)) (node (lf 15906250925) (lf 778271) (lf 3383707) (lf 15906250925)))) (node (node (node (lf 1204363) (lf 819754100241744018) (lf 1941733) (lf 16912613392)) (node (lf 113809185431691) (lf 14564270279) (lf 202317723697256) (lf 2064419)) (node (lf 7895918115861830975622) (lf 925713) (lf 3482023) (lf 136355683172466)) (node (lf 19596116002) (lf 8120901657) (lf 3244381) (lf 19596116002))) (node (node (lf 11208417415) (lf 335897) (lf 127008761233574) (lf 16912678936)) (node (lf 5570224147) (lf 113813212455051) (lf 134156727894226) (lf 15435874371)) (node (lf 6107127819) (lf 133605361377491) (lf 3227941) (lf 6107127819)) (node (lf 6912532487) (lf 12765570287955625000986) (lf 3178857) (lf 6912532487))) (node (node (lf 5033385995) (lf 1459212463857270850) (lf 136904835670185) (lf 100066161770526)) (node (lf 117108525703317) (lf 893005) (lf 139104664330421) (lf 15369683030)) (node (lf 8117288054694580748428) (lf 14295916693) (lf 3522871) (lf 8117288054694580748428)) (node (lf 15637749897) (lf 121510733455517) (lf 3424627) (lf 15637749897))) (node (node (lf 112711552966797) (lf 113812943986823) (lf 62129722712141) (lf 13825761358)) (node (lf 84022336846697872777953286) (lf 113813011087502) (lf 139104597410012) (lf 16108003440)) (node (lf 88521357631641) (lf 118211661586583) (lf 3342667) (lf 88521357631641)) (node (lf 20267188238) (lf 6376054863) (lf 3506559) (lf 20267188238)))) (node (node (node (lf 1105927) (lf 16443154581) (lf 57731273252903) (lf 10939990040)) (node (lf 113810124955787) (lf 14564270217) (lf 132506990739632) (lf 117659958689846)) (node (lf 7969714099905612644488) (lf 63227757764691) (lf 3162383) (lf 7969714099905612644488)) (node (lf 1417385) (lf 119311441666201) (lf 3375457) (lf 1417385))) (node (node (lf 84122371432583) (lf 417819) (lf 66527500755017) (lf 1278019)) (node (lf 10403111059) (lf 129207314800843) (lf 2007157) (lf 16643981379)) (node (lf 120407060603027) (lf 981902380739747986) (lf 3162407) (lf 120407060603027)) (node (lf 127004935774343) (lf 121510733439131) (lf 3457387) (lf 127004935774343))) (node (node (lf 10403045515) (lf 1745101) (lf 1925227) (lf 119857371365406)) (node (lf 17044108140563) (lf 13758980237) (lf 2039929) (lf 133055269191766)) (node (lf 990879889489035404) (lf 16443482325) (lf 3547567) (lf 990879889489035404)) (node (lf 876587) (lf 139103053717661) (lf 3252619) (lf 876587))) (node (node (lf 17043571204103) (lf 127008023109831) (lf 132507057873101) (lf 14631067738)) (node (lf 118207768879251) (lf 113813011087502) (lf 139104597410012) (lf 128658296356966)) (node (lf 88521290514584) (lf 118761685827734) (lf 3211601) (lf 88521290514584)) (node (lf 97318323159184) (lf 193520355475544) (lf 86871082516496) (lf 97318323159184)))) (node (node (node (lf 2617434119) (lf 12282388631) (lf 1612345848116068390) (lf 117657945423896)) (node (lf 720655664502898824) (lf 50033081294923) (lf 1666395641519816786) (lf 128655075131446)) (node (lf 972865490711117960) (lf 63227757748243) (lf 3277079) (lf 972865490711117960)) (node (lf 1876141) (lf 1117012018962530504) (lf 3539297) (lf 1876141))) (node (node (lf 110511187435657) (lf 1499295) (lf 136905372803303) (lf 15436316774)) (node (lf 14161240211) (lf 981897982156300426) (lf 139104933028083) (lf 15369617486)) (node (lf 711654513434574986) (lf 5973385299) (lf 3408175) (lf 711654513434574986)) (node (lf 335911) (lf 120960977617050) (lf 3309933) (lf 335911))) (node (node (lf 13624369291) (lf 1630279) (lf 1630361895557480490) (lf 131951999451166)) (node (lf 47832447000599) (lf 1062970472097464460) (lf 1693419988130267224) (lf 126458467762266)) (node (lf 1288081172555055118) (lf 48934106587159) (lf 3293509) (lf 1288081172555055118)) (node (lf 11879686315) (lf 1135028616360984732) (lf 3187075) (lf 11879686315))) (node (node (lf 43432789794827) (lf 963883583378350214) (lf 139104396091597) (lf 15704342563)) (node (lf 100615582834823) (lf 7583948873) (lf 3187075) (lf 16913317990)) (node (lf 319523) (lf 5973401673) (lf 3359063) (lf 319523)) (node (lf 1466419) (lf 13060808270625620115490) (lf 117657408552976) (lf 1466419))))) (node (node (node (node (lf 1138823) (lf 133602945179827) (lf 1089999767986790562) (lf 131951059927056)) (node (lf 5301854223) (lf 598087) (lf 9298226494919463764140) (lf 16241680498)) (node (lf 118208171532423) (lf 630801) (lf 3326211) (lf 133057014022256)) (node (lf 1400995) (lf 5973385241) (lf 3391835) (lf 1400995))) (node (node (lf 10134610055) (lf 450585) (lf 127558852821190) (lf 131951596797976)) (node (lf 1204243) (lf 99740291179273090748661770) (lf 134706483716275) (lf 13825065027)) (node (lf 50029859659787) (lf 118211795902611) (lf 3522847) (lf 50029859659787)) (node (lf 6912548903) (lf 51133398278171) (lf 3424615) (lf 6912548903))) (node (node (lf 2885804043) (lf 811075) (lf 136905372803273) (lf 2064540)) (node (lf 99516339626131) (lf 6241755211) (lf 134706483601589) (lf 136353267253326)) (node (lf 86322065875085) (lf 14564368595) (lf 3162419) (lf 86322065875085)) (node (lf 15637749927) (lf 6241869901) (lf 3482023) (lf 15637749927))) (node (node (lf 95118293049483) (lf 98531217785703672605851654) (lf 129758144315562) (lf 12215148598)) (node (lf 47830836371463) (lf 12322848423038629232654) (lf 136905574121688) (lf 16913219674)) (node (lf 10671579279) (lf 119311441748167) (lf 3162443) (lf 10671579279)) (node (lf 15906218125) (lf 6376087639) (lf 3408255) (lf 15906218125)))) (node (node (node (lf 1335435) (lf 1089970077883973778) (lf 2007269) (lf 10470227992)) (node (lf 87420906365063) (lf 15638012103) (lf 16175169768) (lf 2064547)) (node (lf 7896026205551422750854) (lf 12396716463577138528272) (lf 3514795) (lf 16913416306)) (node (lf 1384611) (lf 136903762043093) (lf 3277149) (lf 1384611))) (node (node (lf 13355901063) (lf 991273) (lf 1908841) (lf 10604478494)) (node (lf 5570256915) (lf 129207314784459) (lf 134156727894194) (lf 15704342595)) (node (lf 87421711769747) (lf 120410953375891) (lf 3260709) (lf 87421711769747)) (node (lf 88859811120682653817520134) (lf 12765570287955624935450) (lf 3211625) (lf 88859811120682653817520134))) (node (node (lf 10403029131) (lf 1679561) (lf 8855486620552901755048) (lf 10603749406)) (node (lf 954862087250813074) (lf 7315628109) (lf 9298276040563618513076) (lf 126458199326806)) (node (lf 990879889489084564) (lf 14832836821) (lf 3391803) (lf 990879889489084564)) (node (lf 1044931881915957384) (lf 139103053766861) (lf 3228021) (lf 1044931881915957384))) (node (node (lf 918828891648401546) (lf 127008023060679) (lf 200118431989836) (lf 14362001443)) (node (lf 84023517546404981246148614) (lf 113813011087502) (lf 16980541676) (lf 16242221170)) (node (lf 88521357631633) (lf 118761685926086) (lf 3457359) (lf 88521357631633)) (node (lf 166029074677774) (lf 6376054815) (lf 3539327) (lf 166029074677774)))) (node (node (node (lf 1543626759) (lf 1499191) (lf 56631493189671) (lf 100065759117336)) (node (lf 113810124955783) (lf 15638012041) (lf 1990771) (lf 119858981978166)) (node (lf 972865490711134356) (lf 63228026200147) (lf 3293455) (lf 972865490711134356)) (node (lf 1482921) (lf 136903762043033) (lf 3440993) (lf 1482921))) (node (node (lf 92919001325703) (lf 352283) (lf 13282160193960348811304) (lf 13825704014)) (node (lf 12013723795) (lf 120410416439435) (lf 66528306159701) (lf 2064451)) (node (lf 120407060603019) (lf 1089988771796639890) (lf 3211559) (lf 120407060603019)) (node (lf 127005875298439) (lf 121510733373595) (lf 3506539) (lf 127005875298439))) (node (node (lf 11476787339) (lf 1876173) (lf 1630362445917470794) (lf 15369224222)) (node (lf 17044108140551) (lf 15906611405) (lf 66528306077785) (lf 136353804124246)) (node (lf 1302559) (lf 14832803989) (lf 3178821) (lf 1302559)) (node (lf 7181000715) (lf 139103053652125) (lf 3375481) (lf 7181000715))) (node (node (lf 2080514063) (lf 118211393151111) (lf 132507057873069) (lf 1876131)) (node (lf 87421443301511) (lf 647245) (lf 139104597410012) (lf 131956831289446)) (node (lf 88521290514576) (lf 118211594469526) (lf 3244369) (lf 88521290514576)) (node (lf 131953275011240) (lf 1859683) (lf 100065222246416) (lf 131953275011240)))) (node (node (node (lf 4764917767) (lf 100617327796375) (lf 1612345298024710182) (lf 119856968712216)) (node (lf 792713258540826760) (lf 58829979639883) (lf 1666395641519816754) (lf 131953610063926)) (node (lf 1269787) (lf 63228026183699) (lf 3408159) (lf 1269787)) (node (lf 1876149) (lf 977398781112287384) (lf 3162467) (lf 1876149))) (node (node (lf 900812294115631238) (lf 1491102) (lf 132506789404873) (lf 15704752234)) (node (lf 14161436819) (lf 1053955576194228362) (lf 136905641320661) (lf 126457662455886)) (node (lf 981871590655615122) (lf 6241820755) (lf 3440943) (lf 981871590655615122)) (node (lf 7046766631) (lf 120960977551514) (lf 3342701) (lf 7046766631))) (node (node (lf 13624500363) (lf 56630687899719) (lf 130307900334283) (lf 133051511095326)) (node (lf 30238650327059) (lf 1695823) (lf 136905641238745) (lf 128657491050586)) (node (lf 1288081172555022350) (lf 12617996333166656897094) (lf 3342661) (lf 1288081172555022350)) (node (lf 11611234445) (lf 778331) (lf 3219847) (lf 11611234445))) (node (node (lf 5301723147) (lf 1035941177416278150) (lf 139104396091565) (lf 15704809578)) (node (lf 118207768879239) (lf 925775) (lf 3195139) (lf 131957099724906)) (node (lf 352291) (lf 8120901719) (lf 3408215) (lf 352291)) (node (lf 3691405331) (lf 13060808272824643371042) (lf 119856431841296) (lf 3691405331))))) (node (node (node (node (lf 1204359) (lf 133602810945683) (lf 1876195) (lf 133050571571216)) (node (lf 81605370651179753903570950) (lf 729161) (lf 9298240007367613317292) (lf 16643981347)) (node (lf 118209782210711) (lf 925769) (lf 3350935) (lf 136355548954736)) (node (lf 1466531) (lf 8120901705) (lf 3490139) (lf 1466531))) (node (node (lf 11208351879) (lf 991287) (lf 127558852821158) (lf 133051108442136)) (node (lf 1812127763) (lf 120410416455883) (lf 134706483585203) (lf 14362001475)) (node (lf 6107160603) (lf 133605361361107) (lf 3178789) (lf 6107160603)) (node (lf 3691307015) (lf 51133398212635) (lf 3457383) (lf 3691307015))) (node (node (lf 5033287691) (lf 630857) (lf 136905372803241) (lf 10603487262)) (node (lf 117108525670547) (lf 7315497035) (lf 139104933028053) (lf 16913121358)) (node (lf 121506840682645) (lf 14832804051) (lf 3309875) (lf 121506840682645)) (node (lf 11879653513) (lf 1567303803656110156) (lf 3539313) (lf 11879653513))) (node (node (lf 95118293082253) (lf 118211393167559) (lf 129207784521898) (lf 1335363)) (node (lf 47832447049751) (lf 113813078204559) (lf 16712007896) (lf 15436914790)) (node (lf 10671546511) (lf 119311441748119) (lf 3244363) (lf 10671546511)) (node (lf 20267221030) (lf 6376087631) (lf 3441023) (lf 20267221030)))) (node (node (node (lf 1335443) (lf 12148170901) (lf 1892455) (lf 86871619387416)) (node (lf 113809185431687) (lf 13490512009) (lf 16175169712) (lf 12214362166)) (node (lf 1253401) (lf 1728595) (lf 3547567) (lf 16913465464)) (node (lf 1417379) (lf 119311441764505) (lf 3342685) (lf 1417379))) (node (node (lf 13356032135) (lf 991257) (lf 66528037642343) (lf 1277987)) (node (lf 10403094675) (lf 120410282221707) (lf 134156727763122) (lf 16107044931)) (node (lf 87421711769739) (lf 133605092909203) (lf 3309861) (lf 87421711769739)) (node (lf 100616656707719) (lf 12765570287405265141786) (lf 3342697) (lf 100616656707719))) (node (node (lf 11476770955) (lf 1745097) (lf 9150634525732254580904) (lf 113260301500446)) (node (lf 954862087519248530) (lf 14832738507) (lf 9150688575524852891828) (lf 128657222615126)) (node (lf 990879889489084556) (lf 16443449557) (lf 3522875) (lf 990879889489084556)) (node (lf 1400875) (lf 121510733389981) (lf 3309941) (lf 1400875))) (node (node (lf 1171471) (lf 118210990497927) (lf 200118633341004) (lf 14362632278)) (node (lf 87421443301523) (lf 13893189774) (lf 16980541660) (lf 16644874360)) (node (lf 88521357598865) (lf 972895731106496662) (lf 3490127) (lf 88521357598865)) (node (lf 132503030833297) (lf 6375989279) (lf 83572547584016) (lf 132503030833297)))) (node (node (node (lf 2617368583) (lf 3691405351) (lf 1612345848116297798) (lf 10201096216)) (node (lf 711647915559436422) (lf 1044953874296258696) (lf 64329148555347) (lf 15369420854)) (node (lf 972861642219094152) (lf 63228026216531) (lf 3162391) (lf 972861642219094152)) (node (lf 1876137) (lf 136903762026649) (lf 3490145) (lf 1876137))) (node (node (lf 110511187370119) (lf 3422904347) (lf 13282196222757367775272) (lf 14362574934)) (node (lf 14161207443) (lf 129206509461643) (lf 204517015437396) (lf 117661569302606)) (node (lf 120407194820755) (lf 1089990970819895442) (lf 3309863) (lf 120407194820755)) (node (lf 819747502366670982) (lf 120410684874907) (lf 3178861) (lf 819747502366670982))) (node (node (lf 13624270987) (lf 1876181) (lf 1630362445917470762) (lf 126454441230366)) (node (lf 30238650343447) (lf 14832738445) (lf 8121131113) (lf 16913186902)) (node (lf 17044242358287) (lf 9003002018649834406036) (lf 3195205) (lf 17044242358287)) (node (lf 129204227498123) (lf 1135028616763703500) (lf 3424633) (lf 129204227498123))) (node (node (lf 5301739535) (lf 127007486173319) (lf 139104127639757) (lf 15435874339)) (node (lf 100615985504407) (lf 7583948877) (lf 3129438) (lf 133056342933606)) (node (lf 88521290481808) (lf 1777753) (lf 3342673) (lf 88521290481808)) (node (lf 131953275011216) (lf 63229100089443) (lf 9664225296) (lf 131953275011216)))) (node (node (node (lf 9597689991) (lf 12282290327) (lf 128108608643271) (lf 15369175064)) (node (lf 792721505079378060) (lf 50033081278475) (lf 1666395641519685682) (lf 133053121708086)) (node (lf 2080595987) (lf 102158438020455122562727954) (lf 3440927) (lf 2080595987)) (node (lf 1026919682631073954) (lf 1117012018828214424) (lf 3309923) (lf 1026919682631073954))) (node (node (lf 900812294652502150) (lf 581699) (lf 132506789404841) (lf 16107405424)) (node (lf 7748434236364146507923) (lf 1053962173263995018) (lf 136905641320629) (lf 128656685744206)) (node (lf 981871590655615114) (lf 7852433491) (lf 3457327) (lf 981871590655615114)) (node (lf 860201) (lf 120410617757850) (lf 3285391) (lf 860201))) (node (node (lf 7453250302387237781643) (lf 56630687948871) (lf 130307900137643) (lf 136350046027806)) (node (lf 47830836371475) (lf 5302214727) (lf 136905574121688) (lf 131956025983066)) (node (lf 10805829787) (lf 12617996333166656897046) (lf 3162439) (lf 10805829787)) (node (lf 15906218155) (lf 778327) (lf 3416479) (lf 15906218155))) (node (node (lf 2080497671) (lf 1035945575462789254) (lf 132507057627309) (lf 16107044899)) (node (lf 118209782161559) (lf 647185) (lf 3227907) (lf 133056611369066)) (node (lf 417827) (lf 5973401625) (lf 3424599) (lf 417827)) (node (lf 7717969971) (lf 133606435250403) (lf 15369109520) (lf 7717969971))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b12388c32b06d9 0x1c56383871385fa 0x1c5e11f8245082d 0x1c660bd81810831) (w 0x14f62d285d90a79 0x189238dc05505dd 0x56238ec7070716 0x1c861ee871f824e)) (q (w 0x175a391c6e30cbe 0x9417845d78bb2 0x1c9e1ff84248e4b 0x14e2394c39304b1) (w 0x10bc26d45398bc6 0x14442f084f68e57 0x17862f185e08a23 0x1802396c4f70b26))) (q (q (w 0x17ca397c6f50616 0x14ba398c65b0616 0x92c0c5855b0b22 0x169e28585a68e67) (w 0x1cac27b85e10ba9 0x1cd615983b88bc3 0xba239bc25b05d1 0x714228473984e6)) (q (w 0x1cf602b82f08e77 0xef439fc05305dd 0x1d0e15482ee8e83 0xbc23a2c50f0a49) (w 0x174c2dc4747811e 0x1d2e236852b0e93 0x92c23687490ab1 0x1d360d481e68e93)))) (q (q (q (w 0xbc23a7c30b0c11 0x17ac27b4751804e 0x13dc28785ec8ea7 0x171429045258a4a) (w 0x96c17847558a7e 0x1d6604882f08eaf 0xdca3adc06f0ead 0xf7c36440fd81fa)) (q (w 0x49c0ad475d87ba 0xf741f186528ebf 0x1d8e0e981e88ec3 0x80c29385db0a89) (w 0x1d540ad45458316 0x1d9e0ef84ec8ecb 0x139a3b4c4710919 0x12ec257476b872a))) (q (q (w 0x1dbe22284de8edb 0x165a3b8c66f0021 0x17142b645978b32 0x15be2cc856e8adb) (w 0x14242a447738a82 0x15261f286528a13 0x164c2c1c5e30b05 0x15362ef854c8eeb)) (q (w 0x42339c6730021 0x179c27b47778d1a 0xf3415383bc8bcf 0x1ca61c787288ef3) (w 0x1dee33980930d71 0x13b23bec50b0a7d 0x423bfc40b081a 0xf7c33786b70126))))) (q (q (q (q (w 0x2c09e478187c2 0xfb435b413d827e 0xfac328413f8c9e 0x4209fc13f07de) (w 0x1e0e12c86758cea 0x1b923c2c3dd0db1 0x1034275478787ba 0x17642bf47898816)) (q (w 0x15ea28fc51f0aff 0x1994008457b8bc6 0x14fc2e285e88bc7 0x19960f5853f89ee) (w 0x1b522a1c50f0a85 0x9623c5c693044e 0xdf4350478d879a 0x15ec2c9478f8d26))) (q (q (w 0x143628685228f23 0x148e365866f033d 0x67a337c5550495 0x14c2346c6f10d1a) (w 0x138a283c18b0a0e 0xdac17945318976 0x1e4e196837086d7 0x12b23a5c74b0315)) (q (w 0xffc23147958976 0x1e662ef85848f2f 0x10ec384457d8afa 0x9cc178479b8df6) (w 0x1e7e13382f08f3b 0x14823d0c4bb09bd 0x15c04b47a38ada 0x19423d2c2f105d2)))) (q (q (q (w 0xfa436445498a92 0xee22a4c54907da 0xc5c36d47a7856a 0x19ae33580108f53) (w 0x1eae1ef83e30ca1 0x19743d6c3f70cb1 0x19523d8c3e30f5f 0xf8c32447b387c6)) (q (w 0x101c20684aa8f6b 0x7ac3aa815c8f6f 0x1eee19283708f73 0x60c0dc47bd871e) (w 0x7040e284908373 0x17ae2cc85ea8f7f 0x13823e0c52502b9 0x12423e1c409081a))) (q (q (w 0x142c2e147c58522 0x16c23284048a17 0x1f1e13b82f08b87 0xbc22e5c5d90b95) (w 0x9d401847c984ea 0x1f3618585fc8f97 0x1f3e34a81a90db5 0xbc23e8c40b0909)) (q (w 0x176c27c47d3805a 0x62c00185270fab 0x17262ef85c88faf 0x1c023ecc1d303d9) (w 0x13e400147db844e 0xad417744f989f6 0x894113862889f7 0x1f7e1f086c28fbb)))))) (q (q (q (q (q (w 0x1b123f0c3e10d21 0xf8435c47e387c2 0x143c2a747e587ba 0x153e112861a8a1f) (w 0x100a3f3c1a90839 0x119a201c189080e 0xbba3f4c05900b6 0x15c23347eb8566)) (q (w 0xf7c35b47ed80aa 0x1fc618586c08fdf 0x193a3f9c47108c5 0xacc3fac3e107c6) (w 0x12cc27547f78ec2 0x1fee25984ee8ff3 0x183a3fec47109d5 0xf8c32547ff87c6))) (q (q (w 0x200e0ff84a09003 0xee43c6c3c90f19 0x1fbe1f087ee900b 0xba23dac7b50021) (w 0xd3c267480784ce 0x1fe623487f89013 0xf8c32c480b8936 0x16ce2e285b2901b)) (q (w 0xcd22d8c5df0b61 0xfdc22d45c58692 0x204623484f0901f 0x1dea409c43d0919) (w 0x1f9416e809507ba 0x20561ee86da8ef7 0x13c240bc3dd0db9 0x176c2b2481986a6)))) (q (q (q (w 0x206e15983be8acb 0xdca40ec4c709dd 0xcac1df481f84ce 0x16962ec85a49043) (w 0x14f60f3853d0835 0x1766015802f06e9 0xdc2411c34d04b1 0x209e13e88258516)) (q (w 0x123424781c9089d 0x20ae13a83749053 0x20b612c834d0775 0xeea417c28b04b1) (w 0xd1c12c4831859e 0x7e40c981f69067 0x7e6405845483ef 0x116241ac42d09cd))) (q (q (w 0x184c00848378b66 0xc3ea85548c27 0x63400845558496 0x1f561a784ea831b) (w 0x1afa200c4070801 0xa2c13d483987c2 0x20f619583709077 0x20fe1e682ad0779)) (q (w 0x12aa07ec72901f9 0xacc174484186a6 0x209641283749087 0x562418c831077d) (w 0x1472422c3ed01b2 0x1cb41f945df8bbe 0x211e3cc85e48e5b 0x1552424c4f70752))))) (q (q (q (q (w 0xaf214dc29b053e 0xa7e1dd83b900b6 0x212e10884a7099d 0x1282242c2d50909) (w 0x136a11bc45b046e 0xfa426c42d0966 0x1242427c023051e 0x177c2c248518876)) (q (w 0xc6418885548b0b 0x12340f184848623 0x7c01f44858922 0xdd200fc0a3013e) (w 0x9c3d245df84e6 0x16c39f485385e2 0xeac3ba83f28e7f 0x14142a8856a8eeb))) (q (q (w 0x11822b5c003054a 0x215e154885588ee 0xbb242cc2a705dd 0x10fc21342ed80de) (w 0x92a42ec1b110b7 0xfca42fc55d05f2 0x7040dc48618716 0x13dc2f5858090c7)) (q (w 0x1c7e292871e8bd7 0x92a2f2c5e509ed 0x6cc42d455d8aba 0xbca0d9c19f090e) (w 0x22c177485b8126 0x16062cc858090cb 0x17b22f4c5e909ed 0x219e27b82390a1e)))) (q (q (q (w 0xdc22a5c5530a95 0xba22a9c36d005a 0xdb2434c2ef0052 0x9fa435c55304fa) (w 0x562436c2e910d2 0x17ac1ae486f81ce 0x21c621784168bd7 0x16562ca857f06bd)) (q (w 0x109a439c44309cd 0x12b243ac4430362 0x92a43bc4bf040a 0xbc13d45598ab2) (w 0x10aa43cc425084e 0x1cec215487b84ee 0x10ec26f473b884a 0x21fe25d84ea90fb))) (q (q (w 0x8e2440c71b08c9 0xaa44364883824e 0x221e0e2844c910b 0x222625f8205095d) (w 0x92a445c1270759 0x844268455b8ab6 0x10e2446c4ab0962 0x6f620b841d037a)) (q (w 0x161a21cc1db091d 0x10e423245878b32 0x1b603681508873 0x13aa1abc0cb06ad) (w 0x17415d45998792 0x2202447c46308c2 0x211c1d54881856e 0x9cc1b6484789ee))))))) (q (q (q (q (q (q (w 0x224e21d848c9123 0x832200c1890801 0x60c0db420d830e 0x133e20684ce836f) (w 0x762202c1890809 0x103426641d9830a 0x82e0c3820a899b 0x120a268c40d09a1)) (q (w 0x102422644838816 0x11462048450889b 0x113a243c40b090d 0x1dec3b0444f8812) (w 0x202620688088ef7 0xa92425c40d1095 0x90415142a58482 0x80e0bf82028547))) (q (q (w 0x6b218fc243063d 0x8fc13241ad82f6 0x98e11f826284cb 0xfe21fdc18107f5) (w 0x6041fe43f98302 0x1e063c087aa87fb 0x1d7a3dec0f30f79 0x5fc2a2475f87c6)) (q (w 0x15ae120856a8a8b 0xa6a2e1c1890b85 0x90c188429b8482 0x1dd61ee87748623) (w 0xa0d9c0090365 0x141400145038a06 0x13f627e80028a0b 0xa27fc4ff0005)))) (q (q (q (w 0x149c0c540038a02 0x149e294818a8a03 0x62a294c52b0315 0x14bc0c5452b8a5a) (w 0x92e2ab824a8317 0x167227bc5ed09ed 0x176c2af452d8bb6 0x144e2ed85128a5f)) (q (w 0x14ca28bc5db0a2d 0x17742c445338bb6 0x13f62ee84fc8aaf 0x92a293c5dd0a4d) (w 0x174c2e6424b8bba 0x13fe2e984fe8abf 0x1562294c5d30a51 0x16fc00145598ba6))) (q (q (w 0x14ae2df852a8007 0x15a228ac5910a29 0x164428145698b22 0x156e2c8855a8a07) (w 0x42282c5510a09 0x64400841838306 0x6260c480108323 0x420bcc1790021)) (q (w 0x61c0084185830a 0x63e0c78010830f 0x422a8c6670021 0x19e400845898c92) (w 0x167634280108b23 0x422dfc6810021 0x19f400845cd8d12 0x26004819e8023))))) (q (q (q (q (w 0x67a006c00d033d 0x9141fd400f801e 0xfe612283f8833f 0x10121fdc24507f9) (w 0xd2442543fd880e 0x174e1f6886e880b 0x6ca2e1c0590b85 0x6d410541b38816)) (q (w 0x61c13c83328bb7 0x113c24845dd817a 0x113e3e881e30326 0x240c345ed9052) (w 0xb3c1774649801a 0xccc05e84ac8ccf 0x19f616a848e8cf3 0x21b2340c47b1051))) (q (q (w 0xd1c4204685854e 0x12b41a484b08d13 0xb943d1815a9083 0x21be02b82be9097) (w 0x1f4244ac2f105d2 0x1f46246849103c6 0x39444bc0df0a09 0xa64177489982ba)) (q (w 0x149629281589137 0x15122bcc5050af1 0x10ec242489d845a 0x227e23d84f0890b) (w 0xa6a450c27906e9 0x7ec24f429b863a 0x228e1a484ee863b 0x119c452c1df090d)))) (q (q (q (w 0x14142b18264914f 0x22ae26384ea9153 0x332456c30f06e1 0x22be0a9814f015e) (w 0x1182458c02906e9 0xa7442448b3859e 0x10d60df84349093 0x96245ac0f906e1)) (q (w 0x13c445bc3d307aa 0x22ee20f848c9173 0xd5e260832306ad 0x1f5245ec5070b79) (w 0x2dc19b47d5869a 0x9b445fc37306da 0x230e21e84249183 0x9b421248c584da))) (q (q (w 0x2326146848c918f 0xdca465c0f906e5 0x6d421548cd84da 0xffc44648cf84f2) (w 0x234e1ff846091a3 0x10a246ac3230955 0x130446a48d78362 0x12de25b84da91ab)) (q (w 0x10a246cc0ff06e5 0x130c25648db84da 0x11c423d829e91bb 0x2386116818a91bf) (w 0xf1a21ac43509b5 0x11822c5c5590b16 0x26a471c473055a 0x42445048e582e2)))))) (q (q (q (q (q (w 0x16be28385ae9143 0x10a2473c26d06d9 0x9b421e8825043e 0x23ae09a882091d3) (w 0x109a0e6c0390399 0xfca476c42b051a 0xb3c44745958b2a 0xdca477c3ff11a6)) (q (w 0x23241b648f184f2 0x23d6148876891e7 0x13b2479c47111e6 0xcd247bc88f0946) (w 0xcca47cc3bd0176 0xd7247dc2bb0016 0xc3c1ae48fd84be 0x230612788c091ff))) (q (q (w 0x2406126843d0fa1 0x127a481c0d11159 0xa641de4905861e 0x2ec15e83bc920f) (w 0x242614f83350016 0x242e1e783cb04b1 0x118423382d51149 0x243608288f0914b)) (q (w 0x224a487c10506e5 0x9bc1b9491188e2 0x2456100849e9227 0x13aa48bc02f036d) (w 0xa640fc491988f6 0x7e61dd83bd061e 0x245e21389170849 0x123248dc37709c5)))) (q (q (q (w 0x11cc230491d88e6 0x24862228258923f 0x248e1c8838d04b1 0x231a492c4410849) (w 0x42447848c78882 0x10941458878924f 0xe641cb82589253 0x24ae21d84e68733)) (q (w 0xee2496c44509cd 0x11e427848f991f2 0x24c623b8258925f 0x882499c1330775) (w 0x1324270493583f6 0x21561568854926f 0x24e62f385cb0935 0x139a49dc42d0835))) (q (q (w 0xe408c493d888e 0x25062168768927f 0x23f214dc3150535 0x12fc27148fd862e) (w 0x251619884b09287 0x124a4a3c78d10fd 0xb441dc449383de 0xf3443f494985aa)) (q (w 0xcac4a489229297 0x13b24a5c9231296 0x11ec43f494d88fa 0x19e4255494f84b2) (w 0x254615482e88cf3 0x138239bc2990e6d 0x9cc21249538966 0xe5c342825892ab))))) (q (q (q (q (w 0xba4145886c872f 0x255e1a2873490db 0x9924acc2a711f1 0x14142b58563048e) (w 0xeac00e804b014e 0x256e1af835d0752 0xdca4aec1df03b1 0x138a392c2750e4a)) (q (w 0x22c179495f898e 0x19bc2b282a492c3 0x259625c849a92c7 0x1cd61a983490e69) (w 0x25624b3c81d04b1 0x22ac12c495984a6 0x242c1de48ab8f1a 0xd7400e826492d3))) (q (q (w 0xc5c4ad496b86be 0x93c13388be92b7 0x1c6e38d846692db 0xd344ab496f856e) (w 0x25c613482e892af 0x247a4b9c2b30e71 0x93c1ec491f8552 0x25de073815c92eb)) (q (w 0x6da4bcc25b082d 0xb3c411497b804e 0x25fe05c83ba92fb 0xdc24c0c2b705dd) (w 0x12aa4c1c32f0206 0xb442464985897a 0x262621d8739130f 0x262e12c84450fa1)))) (q (q (q (w 0x22124c6c32f06e1 0xc9c2554885849a 0x23d43ea8258931f 0x21bc17847d588e2) (w 0xe6a437c2730e72 0x22524c8c24d04a6 0x113a4c9c24d04ce 0x261c3e8444f85a2)) (q (w 0x113e2278828930f 0x20ca4cac471091d 0x160c4ad4833859e 0x256e1f985930af6) (w 0x21ea4cbc55b0b9d 0x6d4214487b836a 0x24ce19889329333 0x266e0da82770851))) (q (q (w 0x22424cec345066d 0x267e1398373016e 0x1cea4d0c1c10851 0x127a4d1c4250522) (w 0x9a449249a58966 0x269e110823c924b 0xbc24d4c99712c9 0xc5c1af49ab84d6)) (q (w 0x232e39488ca935b 0xd724d7c12d02d1 0x99c1b649b1862e 0x23d444a49b38656) (w 0x138a4dac24d0516 0xb5427649b78992 0x123426e84ea9373 0xc0c2ae49bb88f6)))))))) (q (q (q (q (q (q (q (w 0x26fe1ff873a937b 0x270601580b70305 0xdca4e1c2ff0d21 0xc2c2fa49c584ea) (w 0x272617e8690938f 0x1a724e5c12d0bc5 0xbfc2fa49cd85fa 0xdd417383be939f)) (q (w 0x8bc35049d1865a 0xe2c07c861493a7 0x119a4eac6a10f1e 0xedc17949d787fe) (w 0x1a721dbc82b04ea 0x4bc4e549c99392 0x271e4e3869c9397 0x276608f81230a09))) (q (q (w 0x276e09081250a05 0x178a4eec3d31039 0x277e34b800f001a 0x277a4f0c22d0a0d) (w 0xd1425549df8012 0x27961ff89e3869e 0x15aa4f3c3450665 0x2ec1dc49e9808e)) (q (w 0x15f41ae49eb877a 0xb4415d457d875e 0x265c25b49ed88c6 0x277e34b89de932f) (w 0x213a4f7c73f0bc5 0x213e04d809f038e 0x2be0a780af02a5 0x28c0e58295003d)))) (q (q (q (w 0x27c60f184f0803f 0x27ce047808b0bc5 0x229e46983ff114d 0x27ba4fac29104b1) (w 0x9a412c49ef8166 0x197a4fcc77913ef 0x1ffc4fdc9230452 0x1d843fa82a70e52)) (q (w 0x27f61f187b30f56 0x19824ffc09705dd 0x201c3b087b3100a 0x1fd2500c7f50f56) (w 0x23c1754a0390ca 0xcb450042eb84ea 0x1ed2500c7ab0ec2 0x1eac1758a011406))) (q (q (w 0x9d43a342eb8fea 0xd3c277844e8e8f 0xed405983711246 0x9643fb8273065a) (w 0x1ecc15382f104ce 0xad43d587470f6a 0xed63fa876105d6 0x113a500c78d0775)) (q (w 0xeec1a6835309c6 0x9cc3fb82a704b2 0xbc413383b51402 0xad43a387b5065a) (w 0x1d843d587f505d6 0x40c11e43b58f66 0xcb41da82e706ea 0xad43d587470f6a))))) (q (q (q (q (w 0xed63fa876105d6 0xa9c3d589fb06d9 0x1ecc3b087f505d6 0x40c08487b4889f) (w 0x113c40049fb8f56 0xdd41c987ff13f6 0x1d8417582b506da 0x113e3d587f504ce)) (q (w 0x1ed2400c9fb1001 0x1eac227832d0e8e 0xbac3fa8761056a 0xdd44fe8800889f) (w 0x1d8415a87ab06da 0x74c22d48018fea 0x10bc20b85a30b62 0x103c20088d50f62))) (q (q (w 0x195a2d1c7ab101a 0xe3432f85a304e6 0x9d43da80b306e2 0xc841dd880104b6) (w 0x1ecc22782590f1a 0xa9c3fb82990f56 0x1fd43b082eb056a 0xbae33083b50cb6)) (q (w 0x1fd21dac4b309c9 0x14a42b3444f85d2 0x1ed43c6874089cb 0x1ecc227827504ce) (w 0x1eac19686610fea 0x8bc32f444f8ec2 0x1ffc39283910b47 0x9643da826701fa)))) (q (q (q (w 0xc8422782a7056a 0x1fd43d587b3065a 0x943d2444f8ec2 0x1d06133882505e2) (w 0x9d43da81330c59 0x201450082b51002 0x1fd43d587b30e82 0x113c330876105d6)) (q (w 0xdb44e0837285d7 0xbae1f182ea889f 0x61a3a0c54303d1 0x8441054761816a) (w 0x1eae25884ab0f4b 0xcb43d8c82706e9 0x1ed619584b08f67 0xcac25582110961))) (q (q (w 0x1fd410584b08feb 0x20c441647f78656 0x10ac0e281b68fff 0xe5430e4801884a) (w 0x203611382250dc6 0x1a54178816706e6 0xb4417748278476 0x203434a482d9052)) (q (w 0x4bc0b4480d8476 0x84c3bd8673019e 0x22d408a83490162 0x894271861d01f2) (w 0x209c13a823b0d2a 0xbac3f2875d101a 0x8ec34a82270dc6 0x74c0f3477b85d6)))))) (q (q (q (q (q (w 0x203606081148fcb 0xdca3bdc3dd0ef5 0x209e13a882b068a 0x1ffa4fdc0950f8d) (w 0x11824fec371104a 0xbaa501c46712ba 0xa44214416582ca 0xb542018259140b)) (q (w 0x281e1de846508ce 0xab446589230fb9 0x73c0e98839140e 0x20e6190832b05d6) (w 0x18d424f83d10ff5 0x7a429d86c70b92 0xcac3ef81ff1072 0xa41ba8373061e))) (q (q (w 0x1aec037877b004e 0x8ec3f083df0d6e 0x14ee1f082eb02ca 0x1b1c3efc3d10c69) (w 0xcb43358057077a 0x5941ef86b70ef6 0x1dec4fe853b07c2 0xf7c1f086b70d76)) (q (w 0x596175816702ca 0x14ee30d81010c25 0xbaa3fdc2730855 0x99c01e416782ce) (w 0x17341ca83730232 0x1e040c68091044e 0x178c1758093012a 0xbac0b280950126)))) (q (q (q (w 0x24c309823b02ce 0x1e061758165012a 0x1e341cc828f0225 0x2c43c586d70ef2) (w 0x1b2c17389eb077e 0xec40a686368227 0x18da41cc0b105d2 0x281e1dd86d707a2)) (q (w 0x281c30d81131071 0x1e0409b823b13a2 0xbac0b283df0ef6 0x153c349411382ce) (w 0x4dc11d89d10f03 0xbac0b283df0ef6 0x59e089810f02ce 0x8ec41cc2250bc5))) (q (q (w 0x59c17580950126 0x33a089c1650226 0xe5445a81150642 0x89411386130b9a) (w 0x4620b2c5e30322 0x1f8c1ca83730046 0x1f8411282270c32 0x8ec1f08165076e)) (q (w 0x1dec0b481390262 0x4620b2c2eb0226 0x9dc011826b072e 0x1fbc3c5854f05e2) (w 0x5a409c87710d96 0x8ec1ef86930ef6 0x596089816505d6 0x1dc43f781130fa5))))) (q (q (q (q (w 0xf7c3bd87ef09f6 0x20e20b3c1650226 0xf7c07c853b09f6 0xe5e08284fb020e) (w 0x18621b5c36b077d 0x1f8407c83e1044a 0x41c3bd8113072e 0x5960b282eb02ce)) (q (w 0x1e020b3c26d04b1 0x8ec0b4810101de 0xbac0898165026e 0x2002089c3df0ef6) (w 0x6943eb416584e6 0x57c17543978356 0xb541ec43b78226 0x13823bdc4ef09da))) (q (q (w 0xbaa3c0c20d0422 0x184a3f1c11302c2 0x27f419687c909f6 0x232a30fc61d0c3e) (w 0xbbc153825904ce 0x27463e186ee9073 0x1f344fe83211071 0x89c30f816f13a2)) (q (w 0x44c1758161044a 0x178a30fc3dd076e 0x1a54080810509f6 0xbac11d861f07ba) (w 0xcb415a85e28f9b 0x1f344fe87c905de 0xf7430f86970d2a 0x187e17583b70476)))) (q (q (q (w 0x127a1b5c2b506d5 0xf7430e47cd8b92 0x10244aa86e69073 0xf7434a49d1880e) (w 0x28261b282f0940f 0x20e2505c3dd0dbd 0x9644168395044a 0x281c3ce861f1416)) (q (w 0x1e1450488250476 0x13bc3c3482d85d6 0xe3c1c687dc8f0f 0xbac11d8a07105a) (w 0xd241a38786905b 0x74c216853c8f0f 0xaa41688817091a 0x99c3c3825905de))) (q (q (w 0x20b41b8837304b6 0x1e143ce88150352 0x282c175823b140e 0x9143eb453d8c3e) (w 0x1e1e14c845a8f0b 0xbac08981610a79 0x282440f878282c3 0x14f633a89fd0642)) (q (w 0x1024205848d0dd5 0x216429e481593fa 0x1f2440a832d09f6 0xedc30f81610fc6) (w 0xa44146837282c3 0x18640b58634876f 0x8ec3f083e1044a 0x5860b082eb0226))))))) (q (q (q (q (q (q (w 0xf8601380290855 0xdd41b8826d0ffd 0xbac0b181608a7b 0xf441de41618226) (w 0x5b431b461f8262 0x44c175830b0bf6 0x11623f0c3df02c2 0xd1c19a47e39022)) (q (w 0x5841ef86d08fff 0x2c403647e18fc2 0xeec27885c508fa 0x18dc0b683d109de) (w 0x33403648158dae 0x24cc1a484c308fa 0xf4427783bb09e2 0x1b5c31b816b02da))) (q (q (w 0xbbc15382b5102a 0x57c0b187ef0fc2 0x5843ae82eb0226 0x10ec213406d87be) (w 0x57e146827e8227 0x12720b0c28b04fd 0x1114246416387ee 0x6744fa84e085d7)) (q (w 0x2f427183df8416 0x1d7625d84ad0956 0x1d723f0c47709d9 0x12ec3f084e313c6) (w 0x12ac05e83de8ebb 0x119a1efc9e3095a 0x9ea3f0c46305a2 0x144b7880106ca)))) (q (q (q (w 0x20560cc81d88fdf 0x11343f780bd0416 0x82c0ca824d08e6 0x7623f7c0bd0fc2) (w 0x13843f784610562 0xf7c3f0820b0332 0xf7e25684ab017a 0x1fbe03b80850be5)) (q (w 0x1a4240bc0850f81 0x1a4051482d939e 0x216617e864e9073 0x27d635e82fd0de9) (w 0x196a503c47508c5 0xf7c271485990b2 0x1bd412f82e487bf 0x242ce4a0b8d82))) (q (q (w 0xcda506c6ed001a 0x16221d9c3b3068e 0x3c32a8009001a 0xc042f94a0f8caa) (w 0x284e476827a9423 0x109a50ac3ff0855 0x20642674a1787fe 0xbfc3f844cd899a)) (q (w 0x206617e86de8fe3 0xe2c3064a198d72 0xe2c30e460d8c86 0xcbc3d84a1b8dc6) (w 0x287e17e8604943b 0x28861df88310579 0x1862511c32504b1 0x12ec2764a2585fa))))) (q (q (q (q (w 0x28a61fb8698944f 0x282241c2d50905 0x287c2fc4a2b8072 0x120c27747f18fe2) (w 0x77c507448389da 0x138c1488886943f 0x23c2c4488789c2 0x10bc2454a2d8116)) (q (w 0x7bc0f88a0e945f 0x11f40e08a0e9463 0x13c2519c48d0922 0x16c09d4a3588e2) (w 0x28e6036872c946f 0x283a51dc47109d9 0x13ba51ec93d136e 0x22dc3164a3f89ba))) (q (q (w 0x28f432a8445147e 0x17942d88456947b 0x195c03687af03a6 0x1234519842708d2) (w 0x196427084bb07fa 0x28f449b8a3d0ed2 0x28f614e83ac9467 0xcdc45f800704f9)) (q (w 0x279e49189e6917f 0xb4425680bd09c6 0xf342754a3f88ba 0x290e0e984569483) (w 0x2916148828b0e4d 0x6c4105800b1405 0x12c425f8a0f148f 0x17aa524c3ff0956)))) (q (q (q (w 0x21cc50745eb80da 0x283c22184269497 0x11dc3304a499492 0x18b2526c2a911a6) (w 0x119c02c804f02a2 0xd2c1948589056e 0x109a527c3ff0d12 0x77c507843f148e)) (q (w 0xffc4698467114e 0x64c2288916948f 0x12ac260866094a3 0x293412c8a4f14a7) (w 0xffc32a827704d2 0x293e02e81d8949b 0xaec27882531119 0xa3413d853d11de))) (q (q (w 0x2d45278193122e 0x1c05e82090172 0x117c52683ff0caa 0x13c44464a5580ba) (w 0x23bc15d82530bba 0x293402e845f0caa 0xc9c52945dd87fe 0x9c42ee82ad04b2)) (q (w 0xffc32a8a550b12 0x1c19945dd80ba 0xcbc2c44a5384f6 0xab45294a5584f2) (w 0xcc42c44a5784b2 0x295c1268271111e 0x1774258884114aa 0xffc32a845f00ba)))))) (q (q (q (q (q (w 0xae42c4445f949a 0x7aa2eec8fb0662 0x2743f782e50ee6 0x14614c87ed00a2) (w 0x14415d897f0b11 0x11e42748a0f0382 0x12ac258888d0422 0x23b409f81a10bba)) (q (w 0x93c1368271051e 0x2934327825b0caa 0xffc22f87e108c6 0x2d429e827a80a3) (w 0x1142274c0070172 0x6cc43c8193140e 0x1304274858904f2 0xae419384ab098a))) (q (q (w 0x9644208463149a 0x195422f87e100a2 0x235433044e987fe 0x13a415d800504f6) (w 0x117c3f0805104b2 0x14652683ff0caa 0x235425584c5148d 0xffc12988410646)) (q (w 0x11cc17e865a88bf 0x1413d845f04b2 0x234c526864f0caa 0x24c444644e980a2) (w 0xffc32a8a5508be 0x223222fc05111a6 0xffc12c8a5308ee 0x45c114860e8a7b)))) (q (q (q (w 0x814107864b0ee7 0x119c46981df0366 0xffc42089e504a6 0xbec17b89968fdf) (w 0xe041ae857b0baa 0xc3c1a581170c1e 0x11c4260865b0956 0x14f419c89e50fde)) (q (w 0x9ec2168023005a 0x13a422f865110f2 0x193432a865307ce 0x193c12d83ff092a) (w 0x144469865f149a 0x131426081b285ef 0x6ce12983270956 0x11440e4809d1421))) (q (q (w 0x96447182d90cb6 0x9ec1f080230366 0x2934327865510f2 0x14423388d303be) (w 0x117a0d9c2f707fe 0xbdc0d9882100b2 0x6ce1ff805108ce 0x17cc18084910cb5)) (q (w 0x14fc0f342f7813a 0x14423381cf05f7 0x6841368a4d027e 0x1461ff81b311da) (w 0x234c23381df1495 0x93414582710bba 0x12fc25e8a4d07fe 0x110c50f413f80a2))))) (q (q (q (q (w 0x295c43c87e111a6 0x195452a813f04b2 0x12fc25e8a4d07fe 0x77c524413f80a2) (w 0x6ce02883ff11a6 0x245c01782090b11 0x224c42c4301884e 0x9643f081b305a2)) (q (w 0x12fc25e8a4d0caa 0xc020d9c3ff00a2 0x110452583ff0326 0x4fc25881b30516) (w 0x4fe02883ff097e 0x6ce256820507bd 0x138c50189e514ad 0x162413883ff0956))) (q (q (w 0x12ac2568a55017a 0x29341ff8655027e 0x1d9c3cb413f80a2 0x81443a8a0f08f2) (w 0xffc25d875d095a 0x195451f84aa84e3 0x75c23184670572 0xc061ff8051027e)) (q (w 0xa2c1c0c44109cd 0x1f8418084bd04b2 0x81443a8a0f03ae 0xffc028813f0caa) (w 0x2c25f820a8603 0xf7c1808051027e 0xc0602883ff0602 0x283c0e081c305ed)))) (q (q (q (w 0xbde32781df009e 0x1f8412c826d0bb9 0x14526865508ce 0xc0442084b1027e) (w 0x293417b445f87fe 0x109c02e88d30fda 0x117c0eb8a0f0886 0xc0425684bf027e)) (q (w 0x962028c3ff00a2 0x229a09fc473087a 0x130c09f8451049a 0x8142568841097e) (w 0x75c4698801141e 0x71432a800500ba 0x14439383ff0856 0x205217bc95d027f))) (q (q (w 0x176c2c44301827e 0x1c104880088bf 0x13c222fc42b08be 0x161c1d484c58782) (w 0xbdc46982990ea6 0x19841978549061e 0x117c25883310ca6 0x1441ff8301027e)) (q (w 0x6d4113864a85ef 0x12ec32f82f70b12 0xc0422f84ad0cc2 0x1441ff842b027e) (w 0x20040158772827f 0x814107864b0856 0x283c14a84c3095a 0x11e432f84511346))))))))) (q (q (q (q (q (q (q (q (w 0x71432a827108e2 0x118c02887270856 0x14633083ff027e 0xdca09fc05b0281) (w 0xdfc314420f843e 0xe2c30d421f86fa 0x129c05e820c84e3 0xc3c25842f78422)) (q (w 0x87c13886d48603 0x117e14e870284e3 0x21aa253c2950139 0x1892274c36d051a) (w 0x3fc328453d85fa 0x2d410d87a48a93 0x278c19183710956 0x14432e421b9082))) (q (q (w 0x176e15f82ee8af7 0x13c22eec4470921 0x9a4421477388ee 0x132e26582588f4b) (w 0x1fbe07780f50bc5 0xeca40ac2d909e1 0x24451643b38176 0x1fbe07b87ee914f)) (q (w 0x222a2ccc4c10b31 0x3c324488b87d2 0x23ee1f289ac8c93 0xd5a2e1c4070b85) (w 0xf9c47e4357871e 0x24c61c888c091fb 0x1d4a4aec3ed12ed 0x6043c243e387c6)))) (q (q (q (w 0x22363db888c8f0b 0x221a4b1c24112c5 0x93434248878f86 0x15f61f2857c8d0b) (w 0x22621cbc17b072d 0xf744ad43ed87da 0xd5e1e9835687bb 0x25b21f2c3e51361)) (q (w 0xf9c42448998722 0x205616b88149093 0x256e42084d10959 0x1402458c0251161) (w 0xf041dd49778456 0x26b61fb841892ff 0x182a4d8c59707e5 0x1bea503c6c705fe))) (q (q (w 0x287e3638a1184be 0x1142516c27d06e5 0x105a51fc42711da 0xbf435e4a47892e) (w 0x292e52784609493 0x16bc21b4a4d88c6 0x16be04a89aa886f 0x121a527c25d0621)) (q (w 0x1732529c4630fc2 0x1bbc004800d001e 0x284e509842a94ab 0x1f4252bc29d08b5) (w 0x21a216cc48d05b2 0x11f42474a598566 0x29761a4837094b7 0x183a52fc295007d))))) (q (q (q (q (w 0x13344a645498a92 0x3c0c444cd88fa 0x29862038009001a 0xeb2531c00f0305) (w 0xcac2a94a658532 0x10141d984ee94cf 0xdd414588228767 0xc3c4bf4a6986e2)) (q (w 0x29ae21f849092ff 0x1962536c25f0c9d 0x14ea028c65d00a2 0x4229dc359020a) (w 0x1ba4007800d0012 0x3c004818494df 0x34004866a94e3 0x18e2539c6bb001e))) (q (q (w 0x10ec48b4a758ebe 0x1024205848c94ef 0x29ee25d84e094f3 0x18e253ec3f70db5) (w 0x35c30d4a7f824e 0x74c34d4a8181ce 0x2a16093862c9507 0x2a0430a80d90d25)) (q (w 0x7a43aa875e9503 0x3c00485908eab 0x2832543c6e7001a 0x1d43aa4a0d801e) (w 0x2a260d482fa8eab 0x2a2e35081a90df1 0x1c42546c32b13f9 0x13a2547c28d0522)))) (q (q (q (w 0x107c05a8187056a 0x1a245338711095e 0x2a3c12c897d06a6 0xeec4188a8d1042) (w 0xfbc4254a8f8656 0x97c04282e49097 0x79c02287d69523 0x11b42454a9383d6)) (q (w 0x2a5e3b08370952b 0x62a0fec1fd0431 0xb5c0a64a998376 0x1a41eb42d78292) (w 0x13ba54dc14d0292 0x1b2431b8a9d87a2 0x12cc48d4a9f8dae 0x1a6c0d486f29237))) (q (q (w 0x82a550c1eb0ec6 0x71c0fa4aa38016 0x56a552c09f0136 0x1d52553c12700ea) (w 0xe1c4de475583a6 0x6fc21b49bd8706 0x6b221bc48b060e 0x2aa60f381e9002e)) (q (w 0x962555c06f0fd5 0x14cc5544aad91da 0xd0c3954aaf8a02 0xe0c299872d1552) (w 0x13dc2ae85010a86 0x14ce11681d313c2 0x1b2417e88430d6d 0x219615a88648d6f)))))) (q (q (q (q (q (w 0x1d22554c08f0f8d 0x16cc22b42cd859a 0x2ac615989ea8e93 0x2702559c1c1122d) (w 0x48c27c49c1856a 0x2ade21d84e0956b 0x11cc55cc2a908c9 0x2af623488929577)) (q (w 0x2afe25888410665 0x13e2560c06d09ed 0x11242484ac381c6 0xcfe19f84b88893) (w 0x2412562c21109dd 0x111424849058966 0x2b2625d84ee958f 0x1c6e159871b1405))) (q (q (w 0x96249dc25b1275 0x55c10c4acb8702 0x1e1c1774acd83da 0x2ad608f8ab48f0f) (w 0x3745614acf8a02 0x2b4623d82589587 0xcfe24e833f0941 0x141c29685d107f2)) (q (w 0x2b561118ad38a02 0x153a3aec3ff0eb9 0x106421684df0732 0xf541e8867907ea) (w 0x1b2c25d8ac907a6 0xd0c3ba454f8352 0x12cc25c8a9f0682 0x5428180ab093e)))) (q (q (q (w 0x7ac2e881d1046a 0x88c0c5850703ce 0x153c36981ff0432 0x17242a1854b0b4a) (w 0x6a42f284f70bce 0x18dc036866d0d4e 0x26c42da434189a6 0xffc1bb86cf1486)) (q (w 0x110433c84df07ea 0xf041e988b707a2 0x12ec5138ac908d2 0x153e366806d0d96) (w 0x16d60ff87e515a9 0x1b2422c83d11021 0x2a7a3f2c12b0096 0x140c09480ad134a))) (q (q (w 0xfe40e988670fca 0x141c29685d1067e 0x69c0d1818b0a02 0x16c42e485430b6a) (w 0x1b4c0ff85e509ee 0x19b435383410a9e 0x1e2c269863700da 0x12b21a0c6d70d26)) (q (w 0x1a244b345b58416 0x140a349c24f04a6 0x82a3c5c07f00f2 0x130427747e5817a) (w 0xffc2608aac934b 0x2a7e54086509363 0x1062556c78b0315 0x8ec32849419282))))) (q (q (q (q (w 0x263e25e898e95af 0x2b660ed81e308c9 0x123c248847f1241 0x2486033809e88ff) (w 0x186e36a822f0c35 0x1d2a56dc0f10ee1 0x28bc1818add845a 0x1444570c5c115bf)) (q (w 0x2b2414888b695c7 0x1b32572c53114f6 0x13b2571c66d15c6 0x292c3f94ae78986) (w 0x11c40cc8ae70806 0x7243b44a4b8dae 0x2ba636b852315cf 0x7ac575c1a10441))) (q (q (w 0x13dc3e0854301a2 0x129411d865100ea 0x7bc3f9894d0bf6 0x1b5c0368ae903b6) (w 0x292c36b89950682 0x17426681d88ca3 0x194420187f308c2 0x194636b84711496)) (q (w 0xffc46ec20511b9 0x1b2c45b8636929b 0x28d423888131497 0x2b8a328c6510dae) (w 0x1b4422986d500da 0x11dc4d84ae38ca2 0x18dc45b84f109de 0x1b2c29181b111da)))) (q (q (q (w 0x26c61a0894d07fe 0x165c1f989e11379 0x79c27885410782 0x28fc3cb81a1039e) (w 0xffc4d8819308f2 0x1b4436a866d0d4e 0x24e419e83f28a83 0x15741fc84b50706)) (q (w 0x278418183070b42 0x150436985110b26 0x19443688ae3081e 0x1b433686a708a6) (w 0x2b5a2a0c6d50dae 0x5c4515465180ea 0x1bc32885fb03e2 0x13dc2a187630c6e))) (q (q (w 0x17ea4d8c5230682 0x123c0f787630ca2 0x13dc2a1834108fa 0xd0446e89b08ca3) (w 0x22f645e846e9363 0x290c22d82c7045a 0x26c436989bd87ee 0x19b4244861b0ca2)) (q (w 0x16c436681d30daa 0x14ca30dc06d0bca 0x186c3688303060e 0x1a9c20085110baa) (w 0x1b41a082150cda 0x11ba299c6cf0daa 0x186e521845b058e 0x150c328c22d155d))))))) (q (q (q (q (q (q (w 0xd0410a866d09ee 0x103c0e986d500da 0x1b5c2a085330d9e 0x15062388a268a67) (w 0x1740ec81db14b5 0x150420187f308c2 0x1b2c572454188e2 0xb1c0d288bc9363)) (q (w 0x1df4521845b03ce 0xfdc2f285e90b62 0x19b431b89b10da6 0x150436781d30912) (w 0x26c648885418d9a 0x148c4f0c47d1125 0x18dc2a783fd10ea 0x103c21d89371362))) (q (q (w 0x15061a0806d0a82 0x1cb41e1828b0d6d 0xddc1cc855d073a 0x13842738507098e) (w 0xc1c21684310606 0x293423484770916 0x2b9420185110b82 0x19b436586a70c6e)) (q (w 0x139a35bc6cd00da 0x7a42fd806f094e 0x7743be830b06ee 0x17a439681cf03b6) (w 0x100c1e08a4b08c6 0x1adc23c8a2709e2 0x7762a086d100da 0x21cc253c28b0851)))) (q (q (q (w 0x292c29184410362 0xd0427684f10992 0x6c4253839c8d6f 0x139c29184c70732) (w 0x129e365893709c2 0x207612c88b71039 0x1adc23b84a70882 0x129e1a086cb0c6e)) (q (w 0x73c11a8a6508c9 0x6842a1858303ce 0xfcc214859b0b26 0x1b2427383770516) (w 0x292c220863707a2 0x129c23c84f10782 0x1b5c299806d03ba 0x8042e8833e83bb))) (q (q (w 0x11c1cb8507094f 0x116c3b181e70376 0x17a42d885c90efa 0x1a9c36983f70bca) (w 0x19e22c1c1d30cda 0x12ec3498ac907a2 0x1b3420086370b06 0x160e36784d30d96)) (q (w 0x148c241c4c90905 0x18dc2a783fd10ea 0xd042a08583081e 0x2bc3b8452380da) (w 0x17ec16d81710556 0x96418588b700d6 0x131c1458929073a 0x10940da84e109ce))))) (q (q (q (q (w 0x1b441a086cb084e 0x110445c406b8a82 0x10da035c6cb00d6 0x2072057c5390b82) (w 0x2bc0f381a111da 0xff403584690902 0x103c29186370a9e 0x77436781d30b06)) (q (w 0x14cc26985410da2 0x1b5c036866d0d96 0x2be40988b880d7 0xfdc2f285b108b5) (w 0x148e042875e83bb 0x259a299c2091289 0x1dc0f44539924a 0x1506113863080ef))) (q (q (w 0x153e4ef84470d39 0x160e11f824306c5 0x5422fdc74109ed 0xbf437e4151809e) (w 0x19b612f87e68c6f 0xe72349c44b09cd 0x138c270834d0522 0x1c2417e86c68523)) (q (w 0x14f629e86188d6f 0x1b2e3ee89d30c29 0xd6454080db0c1d 0x1b3e042815c8d9b) (w 0x19e236bc00d14e1 0x11dc55c46798976 0x161c1ad83aa8e83 0x1dc6162856a86b7)))) (q (q (q (w 0x1922332c1a90cc9 0x149240ec1ef03e2 0xd6e396875306b6 0x14942c083a506bd) (w 0x28324a2c7530e5a 0x111c24649b18dda 0x283627c85b693a7 0xf8a515c12706b5)) (q (w 0x8d42fd4a4b8a1a 0x23822fdca4b02b6 0x8d40f44a4b8ab6 0x29961f883aa94b7) (w 0x1b2636480e70d29 0x1572538c1210aa9 0x248255cc3c3060e 0x724050492183de))) (q (q (w 0x1e6416183ac95af 0x53a571c3c50bca 0x1f141cd4ae980ce 0x1c0a047c58196) (w 0x1a40a54aed800a 0x2bc6064811095df 0x1c02579c0c90299 0x14640764af583a6)) (q (w 0x2bde23c8a268a33 0x29aa2fdc0850bf5 0x37c2924a6b83e2 0x276e03f878b13b6) (w 0xeaa224c1f10891 0x107214dc3ad0536 0x15043214af984be 0x1a4411386c48a83)))))) (q (q (q (q (q (w 0x277c1138a5495f7 0x2bfe1e884f095fb 0x34004800f0b7d 0x7fc18b84a09603) (w 0x19c435487329607 0x2c1e17e86c2960b 0x224a584c12b0a05 0x4a45844b0b88f6)) (q (w 0x2c3618985549613 0x55c2828ae30ab9 0xd82587c07900fe 0x12da527c35f149e) (w 0xf0c2e7855d0866 0x37c39689db0a0a 0xdf403f8079149e 0x179c2bf85110baa))) (q (q (w 0x276c1e2872c93b7 0x74c44149db86fa 0x49415083ae9107 0x2c460ed86d6949f) (w 0x23f43794b138392 0x2a9c3014b158d7e 0x6dc51f4b178cb2 0x2c6e3b186be9633)) (q (w 0x198258ec1d30df9 0x2c5c36e4b1f8ebe 0x2c861fb8a42962f 0x186430e85230c1d) (w 0xdfc06c89449647 0x340048672928b 0x1bac5804b25801e 0x18641c586c49603)))) (q (q (q (w 0x2ca638e82fd164f 0x2c92595c5230dbd 0x77c4694b258db2 0x2a9c3054b2d93ae) (w 0x2ca659483f2965f 0xe72598c2b31405 0x29ec29889e30896 0x265e1a189968897)) (q (w 0x1b92599c4711499 0x49c3724b1f963e 0x2cde4d18372966b 0x62259cc253073d) (w 0x2cda59dc1030212 0x1c0a59bc27313a2 0x270439c4b3d83a6 0x268c39d88911182))) (q (q (w 0x28fc207827313a2 0x7b4024815a8e77 0x27462078b369383 0x13dc28685431381) (w 0x10924e0c0790ea6 0x245314a3f8812 0x49c35c4a63801a 0x5740ac8085166f)) (q (w 0xdd4145839e967f 0x12ec443439f86e2 0x202452e84ce910f 0xc0c1838996899f) (w 0x144439685e10baa 0xda441d4809885e 0xc2c2ff402d805a 0x17fe01781b886d3))))) (q (q (q (q (w 0xbea41dc78b0a8d 0x1c8431c4997872e 0x7e61fb81f894bb 0x2d060d881c9084d) (w 0x7a25a1c18508cd 0xdfc36847658eca 0xbc43f84b458c4a 0x4e43db8a8c968f)) (q (w 0x72c52f41398656 0x14ee07c853a94bf 0x2a62547c409151d 0x8543664a9982f6) (w 0x293e1f48a4e8d9b 0x13321f5c3eb1521 0x66c23f44cd8332 0xfbe1f7881688ff))) (q (q (w 0x2a9a40bc3e71479 0x7bc23f43e987d2 0xa6e1f3829a88ff 0x1a9a1f3c2531129) (w 0x28f611f86b107ca 0x13aa0efc1df0dad 0x227c2654a918692 0x6743c684cb89de)) (q (w 0x2c862348b20954f 0x28da536ca6d0cad 0x12c41dd83b90412 0x160e2c186a69693) (w 0xbea5a5c8090df5 0x71439d44118822 0x1cee4aa87fb13a2 0x9624e8c32b0771)))) (q (q (q (w 0xddc45648e791ce 0x2d24344888c915b 0x40d646898656 0x5fc29385450a6a) (w 0x14843be87628003 0x2d360e988669693 0x1b425a7c7630cb1 0x148a5a8c70706fa)) (q (w 0x294a5a9c0851692 0x19c0514a53830a 0x12bc1a7839e8147 0xcbc4c182090206) (w 0x1e4e081879296ab 0x2d2a5abc1c30371 0xf043964b4b8d6a 0x1a2c35a873296b3))) (q (q (w 0x178425a855a96b7 0x1c3418183070316 0x1c2434586b50df6 0xc0c5ad4b5d845a) (w 0x2d6e1c38383045a 0x2d2a5aecb5d0e12 0x8ec3304b4b892a 0x2d86045898096bf)) (q (w 0x2d6c3848b4b16b9 0x22c1b54b4b8e12 0xc1c03f8a7086d7 0x1f0429284b5078a) (w 0x17ba538c5e10e5a 0x18822f7c30b045e 0x29c43134b5b845e 0x29c630e86170c22)))))))) (q (q (q (q (q (q (q (w 0x13ce517846909e5 0x2d76133877904b1 0x170425983c109e5 0x13ce28885e10e5a) (w 0x202256dc0ff15b5 0x183a5b1c22f0c2e 0x2d8c117849514e2 0x195c38f86da94e3)) (q (w 0x286c38f860e96c7 0x29c65b18a710716 0x17bc117836b1449 0x2c11d810b14e2) (w 0x2d8a1b5c0d10082 0x16522f7c37d09e6 0xefc1de830f0782 0x29241be84f28b2b))) (q (q (w 0xdf42f78595056a 0xdac07b80ff00d6 0x2ae207bcb4b01a2 0xe2c06983f30a0a) (w 0xc3c2c38a6486d7 0x183c1b881270ea6 0xddc1c582711436 0x292a138cb5b09e6)) (q (w 0x169418187170e32 0xe1c2f7c42f0bce 0x2ba2279c4f30706 0x26c552803b116e) (w 0x2996045817100c2 0xbf435e86e70e5e 0x8ec13884f30c76 0x18ea07bcb4b01ee)))) (q (q (q (w 0xad4524427187a2 0x3dc2798271077a 0x2ae451540f79696 0x1414001851b01da) (w 0x1d7c03f807906d6 0x1d4c57185930a1a 0xdae093871f0a22 0xe0c40484b50bc1)) (q (w 0x169418387170bde 0x4422f7c42f0bce 0x195a38bc0c102e2 0x19dc10a823b06d6) (w 0xdae36d80a50d56 0x53411781710c41 0xeec058863b0e5e 0x13cc2c8836b04e2))) (q (q (w 0x1aa07bc0f71696 0xdae1bb837d06e2 0x2b8c1e183071495 0x1cfc35e44f38e5a) (w 0x1cbe07b85ef05fa 0x29264318b570139 0x17bc355867709e5 0x1b6c099863a89e7)) (q (w 0x2cc05d836b09e6 0x3dc08e85ef0b22 0xd7c03540f78e5e 0x220c054899689e7) (w 0x143c35786fd163a 0x18145b0872f89ee 0x1c7c4cbc3e90d82 0x143402086df1656))))) (q (q (q (q (w 0x10541724a718ea6 0x1b0422d808503da 0xae415a86fd163a 0xf4431f44158532) (w 0x105455cc3bd154b 0x16c411d865b14e2 0x13dc2f2856f0a86 0x3dc37a8b4b0ea6)) (q (w 0x14945958996882b 0x10436f823b0cb6 0x1bd43a9850d023a 0x265c09a863e932f) (w 0x291a20ac0f7082a 0x10cc26d84b7050a 0xf0c1878b0f06d6 0x114c2b5888b075e))) (q (q (w 0x1e2c571872f0b9e 0x49c068807f00f2 0x196c595871f0ebe 0x1abc33f86df0476) (w 0x143428885d5014a 0x179c2d287530b0e 0x1bf458e81dc8ad7 0xfac12d86c11086)) (q (w 0xcc4035870506ba 0xeec14c830f065a 0x15bc39683c1077a 0xdaa397c7530b02) (w 0x1c745a88adb065a 0x8ec32d872f06fa 0x18fa2b5c5bf0ad6 0xd74076471d825a)))) (q (q (q (w 0x12dc20b822f092e 0x924219828509b6 0x173c2b8851b061a 0x1e43c584f90006) (w 0x56c03a808500fe 0xb2438e865b0a4a 0x175428685810b4a 0x14443a985e70e5a)) (q (w 0x47405286af0cfe 0x15ac05980bb06d6 0x1bd410a84150b7e 0x3fc306400381ee) (w 0x183c3908a1a81db 0x152207bc0d101fe 0x12ba20ac0d10a4a 0x1d5c2be44338646))) (q (q (w 0xeea24bc2ef0532 0xc2452544b787a2 0x5c401d809a8a37 0x15ae038830c8a93) (w 0x34c11583971525 0x1fc3628a650c52 0x197c391875f010a 0x10437786b30d0e)) (q (w 0xc2c304823b0dc6 0x13dc2a187530a1a 0x1c4a2b8c7070c86 0x15c41e883bd056a) (w 0x1be438787070c86 0x74c54a45718006 0x16ec0c581e70862 0x2b8c03c878b072e)))))) (q (q (q (q (q (w 0x8ec32f81270ebe 0x170405286b30d0e 0x150c3a9850d0a22 0x2bd40ee457d89ee) (w 0xbf436282b30e02 0x27ac49982990e16 0x1c3c2be86e307a2 0x1c1c2b885cd0c86)) (q (w 0x190a2b8c0030df2 0x22b41d5457d87a2 0x16ee3a985870e5a 0x1b12389c52501a2) (w 0x1c1c2b882fd0e7e 0xd6c36a472f8006 0x219c18b820286b7 0x14140238045075e))) (q (q (w 0xf0c2ad855d0a8e 0x1c8c1ad875f01ca 0x161c321812d0cbe 0x1d4c57183070a1a) (w 0x47435986870daa 0x1d7a3abc6e3014a 0x14341e18307161e 0x1a1c3a987130e3e)) (q (w 0x197c052811d0d66 0x85438387570476 0xc39785cd0dc6 0x4cc32147578ae2) (w 0xc39785cd0eae 0xd1451640038ae2 0x12822b8c337049e 0x1414397c17f0302)))) (q (q (q (w 0x39406f825d0aba 0x1d5e18b88fb07ca 0x287c14c885b0cc1 0xf940ee875704b6) (w 0x2cf438687030df6 0x28f42f385cb0082 0xf141e187530b02 0x22b64ed875e90b7)) (q (w 0x1d5c32749338cba 0x148c32b475791fa 0x22543ab89978d7a 0x24ca516c3e504b6) (w 0x227c51686f70d06 0xf0c1e2885b0476 0xdf43968a3d0782 0x1604286804100d6))) (q (q (w 0xc2f385cb0ea6 0x24ce45e8a4290b7 0x1a2c37d822d07ee 0x17942d8870d0e06) (w 0x183a516c72d078a 0x3fc1178415024e 0xcda523c359020e 0x290c1b884691522)) (q (w 0x196430787af0e52 0x1e1a3d7c7890016 0x188c59183f703a6 0xa64177827c8f0f) (w 0xc3c19b83af049e 0x1e1c394837106e6 0x1ebc093875f00de 0x227c3c4823b045e))))) (q (q (q (q (w 0x161c286800b148e 0xf042f285b10ea6 0xc2448a2d0e5a 0x3440838b628f0f) (w 0xdc445183368f5f 0x8bc3108a658e52 0x2c37387af113e 0x8bc53286268f5f)) (q (w 0x291c3c386ed113e 0x1cb41e08a2d0f5e 0x1e1e00580030912 0x17b207bc10701ed) (w 0x93c12b825309de 0xdac19b8349068e 0x216c3c3838b01ee 0xc00587530a1a))) (q (q (w 0x1ebe4978b328f0f 0x1ebc50f485b8e1a 0xf044b7885b07ca 0x100c3a9872d0b02) (w 0x1ec23d7c06b06fa 0x25bc52385718ae2 0x1e1c3d784030016 0x8bc30747878006)) (q (w 0x1ebe06880ff0e3e 0x182c1e183c50a35 0x146e396868b0d6a 0x216e33089db163d) (w 0x19ec35688ad0cb1 0x1c0c4418660915b 0x219c1d387e2948f 0x22b4532c3c103a6)))) (q (q (q (w 0x143c3a9850d148e 0x1cb42f285b109ee 0x195a456c23b06fa 0x7ec45686f31106) (w 0x13dc287823b157e 0x100424a800b00d6 0x29960fd8a6494e3 0x882548c68104b1)) (q (w 0x1840378a499492 0x191428d8b1f03f6 0x143c3a9850d148e 0x299458b4b2b89ee) (w 0x218c00681f10442 0xedc246849108fa 0x2cac46e87891522 0xc39687af0782))) (q (q (w 0x16c43a9850d0802 0x2a45874b2b8bca 0x291c3308b1f0e3e 0x1d4c286868b0d6a) (w 0x2a42523c4f70a1e 0x49c32a864f1326 0x2d2e1f885bb1092 0x5c43af806f0135)) (q (w 0x196454880610076 0x1ba431e8623162e 0xdac1878a471696 0xe2c1c1838701ee) (w 0x143411d821b1656 0x1e1c53884010ea6 0x8ec42d47878006 0x1b1a538c6b50d16))))))) (q (q (q (q (q (q (w 0x146c3308b610a46 0x2d5e11d87530a1a 0x148c5978b610d8d 0x1d4c286823b0cc2) (w 0x21343b44b2f8f0e 0x1cb42eb83c10ffa 0x220413e484d8bce 0x1ac07b83731192)) (q (w 0x14341bb837d0716 0x2cbc2388753109a 0x2a423c3c7870006 0x293c3274b2f9192) (w 0xc5c47e8b150eae 0x197429186c28eaf 0x1d7c32e47578eae 0xbbc12d806f07ca))) (q (q (w 0x1ef45484b15912a 0x265a5adc6550c1e 0x28f458a87578eae 0x2d6c453499780d6) (w 0x1bc04b822f0ebe 0x882453c99305de 0x2a441db849110c6 0x15c43d880bd064a)) (q (w 0xafc4cb87af114e 0xf1411d8789113e 0x28b41f983c10786 0x14442c980030912) (w 0x1d4c2c385810a1a 0x218e3c385e70b96 0x16ec0938b5b0b11 0x167459084ea914f)))) (q (q (q (w 0x96419283490022 0x229c1e08789113e 0x45a58ac5e50b62 0xa3c19b8b230162) (w 0x25b61b9824f12da 0x1b9c2c8889f1445 0x25b44538b150782 0x3dc1b5823b148e)) (q (w 0xe2c1c1838700d6 0x1434431837706fa 0x1b9e3c380030ea6 0x218e2c485230cd5) (w 0x2afa453ca710df5 0xfb24b6c01114ca 0x193c33489c113b6 0x1d4c286825f0826))) (q (q (w 0x22542d68435047e 0x8fc12d824b0aba 0xd74126828309b6 0x12b41878a910966) (w 0x25b410484b11082 0x1ac11d88a70f12 0x125420080030912 0xf042f285b10a1a)) (q (w 0x164c1f983c3078a 0x14442ea87530b02 0x22321f6c7870dce 0x218a209c777065e) (w 0x2a444c98825065e 0x86c3d784130f12 0xfcc1e083ed0476 0x1b9c20087870006))))) (q (q (q (q (w 0x1d4c28685110b26 0x264c548868c87db 0x644431818d031e 0x1ac4c1821b0cea) (w 0xfb41bb837d0476 0x1e1c00187530a1a 0x292a10dc6e70802 0x1a2c35a83e5050a)) (q (w 0x16041e183c50e1a 0xfb61be87530e5a 0x1ca2209c4cd1665 0x5c408a814b05a6) (w 0x18ac0608a030a36 0x1ddc3788103045e 0x100c39683c10c8a 0x198233ac3ed00d6))) (q (q (w 0x280c14c83af024e 0x3dc1b5830f0476 0x1ac3a9850d0b0e 0xe2c201841307da) (w 0x1e1c20184130cea 0x229a1f6c0030436 0xdf442687530a1a 0x1fcc4ad4675892a)) (q (w 0x6240c28191030e 0xc33a806a90c7 0x20a233ac3ed0436 0x1edc394839308e6) (w 0xcbc453c98316aa 0x86c1f688630cea 0x20a210dc7870006 0xba4126825505a2)))) (q (q (q (w 0x97c35c43ed912a 0x10b40af841705d2 0xa6423486db091a 0x74c1fb81dd08ae) (w 0x179436e85a50b62 0x1b6c372884d0bce 0x1ac33ac37d0dc2 0x25b610d87878006)) (q (w 0x11a4262c4c50e59 0x17942d881d308ae 0x1b9420986dd07ee 0x1b8436d80030806) (w 0x159416e82a29383 0xe1c07b866f0ae2 0x1044e0838b0706 0xb1c3a9850d0ce6))) (q (q (w 0x17942d8845b08ae 0x104c36e81d307ee 0x1aa436d86e10dca 0x2cba4e0c0030806) (w 0xddc50d83730f7a 0x11a44e08103098a 0x1b740e983f708ae 0x17942d886e50826)) (q (w 0x100c36d86d90006 0x86c4b684c58dc2 0x136c2088a4292db 0x13bc27884b308d2) (w 0x16c428885d506fa 0x1b74208c1d30bca 0x1cb41e086e5109a 0x270636d806b06fa)))))) (q (q (q (q (q (w 0x194c4c985fb0d71 0x100446a823b1522 0x213636c86e5109a 0x1ae436e80850ec5) (w 0x194c1db82670ed2 0xc8c372823b1522 0xe2c07b836b06e6 0x14342a1884d06ee)) (q (w 0x270436c875309ee 0x86c4b6884d8006 0x2cf40ee87028437 0xef414c86fb0e1a) (w 0x25b610d872d0782 0xc3c1598a1f06b9 0x16041e083bb077a 0x264e03587530e5a))) (q (q (w 0xef419682b90eed 0x25b44c98b590776 0x13544bc496d8436 0xfdc07f893906e6) (w 0x1bec38687030c56 0x16941bb83bf061e 0x203c38144d58bce 0xa6437d870d167a)) (q (w 0xe2c2f285b109aa 0x184a26ac37d00d6 0xdac1df80ff0572 0xdf403587930716) (w 0x1524503497986ee 0xf6c17782590c56 0xef43f6804f0816 0xe2c501846708c2)))) (q (q (q (w 0xc843bb82b911c6 0x1ac3c984d512f2 0x100c4b6837706fa 0x188a26ac0030436) (w 0x7e6310862703f2 0x13ce06880ff09e5 0x8322a4c7bf0371 0x88405e896d958a)) (q (w 0x8bc0fc84f30a92 0x1cb41e083bb061e 0x172c3a985810436 0x104c2f285b10bce) (w 0x13ce00184d50806 0xeec1b583d101d9 0x133a4c9c37d00d6 0xa3c27781170426))) (q (q (w 0x7e412c80ff06e6 0x8820fcc89f0f12 0x152432084d9063a 0xc840fc83d101da) (w 0xe2c0358993061e 0x16c4279837706fa 0x104c2f385e50b96 0x86c26a84030006)) (q (w 0xc76508806a83f3 0xd7450f82b50eed 0x1ac1be87530b02 0xef418783310656) (w 0x135610d81f90776 0x3b420083cb1119 0x1ac195837112f2 0x7e4396837706fa))))) (q (q (q (q (w 0x3b626a83c10436 0x1016110840509dd 0x1ac1af80d10a92 0xc3c19587530b02) (w 0xcac035837d0776 0x86c0fc80ed0776 0xcac4c944d58006 0xf04396837d00d6)) (q (w 0x86c0fc80ed09aa 0xdac07b806a81db 0x1b920fcc37d0716 0x94c2f6421b945a) (w 0x2ec19b824f04ae 0x1d4c286821b03f2 0x86e07680030912 0x191226ac1350c89))) (q (q (w 0x13543bb84d98266 0x3b210dc0ed0436 0x86e10d84030fd2 0x2cc05c85490441) (w 0x1ddc2f6c00309e7 0x15c210dc0ed0436 0x1ebc2b8488d8e7e 0x504029813f05de)) (q (w 0x1ebe262823b01da 0x1e1c1e1889f132d 0x172c1e082c90f5e 0x1cb428685810b0e) (w 0x86c00187530bce 0x4fe076823b027e 0xe2c08e84151119 0x8ec0a0837d00d6)))) (q (q (w 0x162a09fc0ed027e 0x90c19e82bf132e 0x9fc1ae824d0506 0x1604286806b04b6) (w 0x179c2e587530b0e 0x28f43ab47878592 0x1604286806b0786 0x179c2e587530b0e)) (w 0x1cb43c383ed0592 0x2cc05d836b0016 0xc11d80ed027e 0x4fe03580030cea))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4206317045658006388775),(1,9150666050926625734750),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1053922586415644778),(15,8596975459854200217740),(22,119310837670039),(40,1040418382992457758),(53,1753174),(54,95),(59,166031557738513),(81,6494033124652764766344),(87,9335137998565105500317),(118,74961887142624318423244894),(123,708176663915802414923828109336),(126,8412683683694915035271),(137,1121528813870399654),(156,8966104026349407748235),(158,119857371906203),(159,41210976791881935428190711005766951006),(168,8117337594290481823883),(175,1049465171377447046),(176,1035947225669755014),(177,13651113095330943262770),(178,8523413693780991590534),(179,8523422700980582056135),(188,80273610948643),(193,91819019944070),(194,94018043199622),(195,98416089710726),(196,124804368777350),(197,27112308770),(198,92918531571846),(199,95117554827398),(200,99515601338502),(207,194621209362531),(214,10847144912192706764806),(217,9187577560622870315189),(219,100066833784966),(220,126455112851590),(222,891425031574052344718489616454),(230,8560081976655523029137),(236,11544125578),(238,4243233078744483184682),(239,1067478468093370536),(251,16107577488),(252,86447346669406725698691161),(254,1396146123604934675),(257,1378164161762451474),(261,100067639189650),(262,133052988022930),(263,972895730301067431),(269,623996742129907825762016108638),(271,136349643120727),(283,916185041101089603360561643547),(293,1769960838145835074),(305,12027664488512367419398),(306,12027736546106405347334),(312,1139537164394782822),(328,1121530462466654360),(333,7017998476881165118530817162952710),(335,8634067138824709456076),(337,12175256455500821782538),(338,12175328513094859710474),(358,4021867640762111950914),(363,923325895078527124),(364,1135039612953886861),(373,136905372827849),(374,113813011087375),(379,16443400371),(381,6308577318),(384,133605830836307),(392,225331384349017657608356577286),(398,1135033564296503367),(399,12470512453668838203410),(415,13726043988680449474610),(416,14362787926),(427,9335146994218279608473),(429,614082941444539965649719648282),(436,15369109617),(448,136904701575369),(459,463907048120270858),(460,1121521666105114777),(463,9150553451042148909206),(473,9335169527059689398427),(474,136904768684149),(475,128107534688406),(494,19109802627393729415829663466943692834),(495,9187577560622870315190),(496,127008760782983),(497,3506207),(498,12618090910408166268998),(499,1053962173868007622),(500,157236269932561),(501,12322888959833657655327),(502,74962293200719308108980422),(503,5301854230),(508,194620672491619),(509,194621209395299),(510,16242262243),(512,15705358563),(513,16242229475),(514,76473708666593784018288790),(520,76472675203012113199775831),(521,9335169527061703123170),(522,55314186098591803512143896),(537,1099011914171326642),(538,931039717331005828323848421448),(539,13577344132335170011170),(540,1085497268340605101),(548,132504641413265),(549,76473745663672971284521112),(550,1080992019110232232),(551,972895730300936330),(552,1117024664621220008),(559,1135035755065368651),(575,1121528812594897041),(577,9335174029561348661420),(578,76171514199766513923948765),(579,1135039063399170220),(585,1085497268139040913),(587,62567150450249943745183770),(595,15054209561987537190931),(603,1139531116342124698),(610,41210976781974788225628721949436526682),(613,9335137994166320562357),(614,1139547061408899245),(615,9150688575523980214422),(616,1135043461982617780),(618,138553163210891),(620,138553163210899),(626,22213361698),(628,8597218685024632193230),(633,8892366572058016112774),(635,3539038),(636,14351864145614343323654),(637,120410415939723),(638,14499438098204019736582),(639,14647012050793696149510),(640,26038566946),(641,14942159955973048975366),(642,15089733908562725388294),(643,27447853090),(644,3449143),(645,3481969),(646,3514655),(647,3547451),(648,3383390),(649,3186959),(650,3318031),(651,3186967),(652,118477903405421912725274630),(653,9297807598022717825112),(655,2810143),(657,157236270325791),(658,51679127093270),(659,26374111266),(660,26642546722),(661,26910982178),(662,3187043),(663,3187015),(664,139104933011672),(665,1094498968963309715),(668,626472924034096136793515221196),(669,968361341193633816),(670,131955221004312),(671,2482270),(672,16644489372),(673,3547439),(674,513440047757066258),(676,132506587553926),(677,3547447),(678,3416379),(679,75264229273503114548084790),(680,80273610948675),(681,118761685926023),(682,207996898847144967019859886086),(683,3219805),(684,1787975236655317058),(685,1824004033674281026),(686,1837514832556392514),(687,3252597),(690,3187019),(692,3318091),(693,831929559200759143003972558859),(694,3481935),(695,3514703),(696,599232500292500697545736077446),(700,12507189738243388162054),(701,1058472916629209118),(702,1139547059999432824),(703,3449175),(704,3514711),(705,1540348726613663766),(706,2842911),(707,3514715),(708,711649014735487006),(709,3431499767861029175362),(712,1035908187906162790),(714,66196141802112751541870614),(715,3514721),(716,1139544312226996437),(718,1089951383434608754),(721,136350045290521),(722,3449191),(723,3481959),(727,113812943659143),(728,3416427),(729,3481963),(730,9003105606936741445778),(733,7932775543322434035738),(735,1080944184179867760),(737,1090000867430719627),(738,1103514963975757970),(740,3416435),(741,3449203),(742,1116972981198831736),(745,1288077325875011610),(747,3449209),(748,118211594215559),(749,8634058125027981770890),(750,136905372336297),(751,1040449725517127830),(752,4464634545523806421080),(753,819735405792378934),(754,3407966),(755,3440734),(756,3473502),(757,48384350765126),(758,74961887142624869051580510),(759,66528037625950),(765,6308880415),(767,126457193234599),(774,136349912072281),(777,684627416971264024),(781,13430860050305494302762),(783,1139531115805270173),(795,131957099675727),(804,1026919683100868776),(808,11142378412154198245410),(818,56631157514254),(819,121509928083598),(821,927821796849270862),(822,13208332681419566997559),(823,1747442840008982594),(825,981864992377716826),(828,76473745663672971553325268),(830,132505983885488),(832,76473708761179824573751496),(834,1035948325181448397),(836,5111781311830288951767624546762908),(838,138550546104488),(841,136903694819497),(859,16913400014),(868,8043744286519219970071),(869,16644489368),(870,711652309847171095),(871,1288081175776321558),(875,1026919682631098536),(883,41210976791881935428051072478410948699),(904,1094495120471548102),(905,7932523340643722059802),(906,136355549659256),(907,5792966772361025167496),(908,196819561537571),(909,129207784661199),(910,1080951332146405488),(911,51683153666070),(912,157236269932566),(913,10552654622726823018518),(914,118761685901447),(915,1094503917638443206),(916,1026940026482163865),(917,13872496542763753201752),(918,6308986968),(919,203417369329699),(920,131951999713310),(921,3099395317541732941858),(922,1103511116020621519),(923,13892149319),(924,127008023109834),(925,74962330121229603585056975),(926,113813078196363),(927,13892804747),(928,1139539912234213546),(929,129206509478030),(930,3547423),(931,118211392708743),(932,1914089222441812010),(933,490950638600257570),(934,166033168457770),(935,136349106503793),(936,113812742398087),(937,3506270),(938,58829979246609),(940,113812742332561),(941,13892116495),(942,9335174031210683621558),(943,157236269932558),(944,98416425255046),(945,20267753486),(946,423361456797597710),(947,139104596893867),(948,139104396075240),(949,136904768675993),(950,1139547611231568050),(951,1121530463808848073),(952,262471398731836522570574807046),(953,139103993299149),(954,414381199403401242),(955,138548264124550),(956,1139531116141191322),(957,1139544860774793372),(958,3481903),(959,2072805),(960,1121529363692937362),(961,7822338331537795268742),(962,445878354550276102),(964,16980418780),(965,14942159955973921456143),(966,1139536064883155144),(967,1117010367546597430),(968,2892119),(969,986407080079843475),(970,1139547611231699122),(971,1094504467595583658),(972,3416411),(973,1135044010932306022),(974,127008023109774),(975,118211393167502),(976,1139547611231748312),(977,2744607),(978,1058472920723611849),(979,990912328639307915),(980,8486484121853924925523),(981,1094498968359321746),(982,8633787858466026315806),(984,8486470663288824971398),(985,69521315270132641979064454),(986,1094498968963571890),(987,16309330130),(988,423359257774309390),(989,972895731307430035),(990,118211795427475),(991,16174620839),(992,51679127060494),(993,2040037),(994,614091105273031192835504939157),(995,127007485706375),(996,118211392684167),(997,64987400504012844940984455),(998,1878064824006098994),(999,1035947773277192231),(1000,1135039612953886924),(1001,113809588076679),(1002,9335137998015148269772),(1003,2435150380407661346822),(1004,166033436753934),(1005,136355146186807),(1006,16644243511),(1007,1139532216458133582),(1008,129207784546474),(1009,13356582241024900415530),(1010,116010692018355),(1011,1612345298024710199),(1012,129207784136843),(1013,129207314800782),(1014,129207784038539),(1015,716156463526002742),(1016,16107815056),(1017,1139543212648317098),(1018,1094498968963571893),(1019,8966135553749580955794),(1020,139102985822317),(1021,1040455773166624934),(1022,1139544862318485724),(1023,1089992620221554834),(1024,1040455772025569414),(1025,1666395090623021111),(1026,9335079442422691348680),(1027,118211393175753),(1028,36574212409954727363280962),(1029,111834973357709642949214290),(1030,7969714102104837243027),(1031,13355960682153647882282),(1032,16980344941),(1033,132506990731465),(1034,16980222093),(1035,12765628834750780792858),(1036,131956025802831),(1037,1058466323049865370),(1038,8892357563211104788625),(1039,972895730905194646),(1040,1094495120404332698),(1041,1026942225639637192),(1042,118211594494102),(1043,968391031765778567),(1044,9150670557827942875336),(1045,968389382498336903),(1046,113261912653878),(1047,1026940026280837319),(1048,120410617782426),(1049,1026942225236975816),(1050,16711876713),(1051,1914089222441615402),(1052,7563957791726800871560),(1053,11326598117526849339407),(1054,1094495120471548054),(1055,1139539913039519898),(1056,133605831123122),(1057,129207314800838),(1058,1288077324264357913),(1059,423388948615282714),(1060,481935743771099215),(1061,2914918868503522131982),(1062,5030639290085985192442241412218970),(1063,7342524800849396482188),(1064,136905372786864),(1065,932353985725317264),(1066,1139539913509396685),(1067,1139539913509298381),(1068,131955221053470),(1069,3189349604240403220683060988522444015880650786),(1070,1085494518957400233),(1071,1837514832757751874),(1072,1585333595596881945),(1073,74962367019223544285446278),(1074,120410415964299),(1075,51680402292762),(1076,13893189767),(1077,8486475169637500305608),(1078,1035947225669820618),(1079,8634116677871190270156),(1080,13208413754460270772294),(1081,136904701575337),(1082,1121523315976364201),(1083,1121529913046130869),(1084,8560329705974331457736),(1085,1040455772629557383),(1086,1121530463808970968),(1087,1139547611231781084),(1088,129758144356491),(1089,1414189112973738015),(1090,1058472370632253645),(1091,9335174031211019157671),(1092,1121529911972389045),(1093,1558296054712582175),(1095,8707921672962785788108),(1096,1040450275608510671),(1097,136905372827879),(1098,1053962173465329862),(1099,1012661248707141040212998701062),(1100,9187568539678377894089),(1101,13892698187),(1102,544998230698909714),(1103,139104395952333),(1104,1040449725516931207),(1105,139102986608851),(1106,9298240006267967611082),(1107,5030639293411158597394696448172179),(1108,2068998919981883390543564107759622),(1109,76473745632148873740386504),(1110,4746536969883081693298052966309938),(1111,66498742309027761852973196),(1112,118211594018951),(1113,1062978719844114637),(1114,972895731106177177),(1115,1139536064882999453),(1116,1139540463399272605),(1117,1085497268072374471),(1118,504463086749810722),(1119,4908912642396202648349303235002568),(1120,8929264583050610270409),(1121,1085494518957547718),(1122,1085494518957662409),(1123,1121523315976626377),(1124,132506990485703),(1125,8412683683694915084441),(1126,1040450275608436886),(1127,1040455773166428295),(1128,623996742166823858302160109778),(1129,1094504467595583690),(1130,1139544311555875029),(1131,1044962120432017577),(1132,972895730301067417),(1133,1044962121573015718),(1134,1139544311555612853),(1135,76473450488742895968469198),(1136,27112972322),(1137,1085496717980950733),(1138,5792966769611910512776),(1139,69823878770938177635631308),(1140,8892371093253520957623),(1141,8966104026352293486731),(1142,127008761258150),(1143,73450951463264434129682638),(1144,1040450275608019079),(1145,9335137998014275797193),(1146,1139543212648243401),(1147,626471110829865676385589772492),(1148,8929215044004330766538),(1149,12618090910408166268950),(1150,103367400792108542938767439),(1151,12618523257621661278278),(1152,1135039612953878729),(1153,118761684885527),(1154,1666466566462398514),(1155,120960977158219),(1156,599233709292125307270466224332),(1157,1026942225773822109),(1158,1040450275608092807),(1159,972895730300870791),(1160,1139547611097555175),(1161,972895730502123655),(1162,1666395641519685651),(1163,1044962122311057576),(1164,1139544862318362829),(1165,16711065689),(1166,132506923630797),(1167,1085496717980852429),(1168,8892109854235006476430),(1169,1121521666105204940),(1170,1121523315976560841),(1171,1040450275608289415),(1172,8560329705974532849870),(1173,136905372786904),(1174,136905372664009),(1175,139103993299117),(1176,9187568546825404866761),(1177,109411919227735492549476386),(1178,100616455241779),(1179,139104932921525),(1180,522480785271013458),(1181,1612416773058781222),(1182,136905372663977),(1183,7969754636150751019153),(1184,108208195993507317894889510),(1185,136905506881717),(1186,423388398590615577),(1187,76473745663678469782593736),(1188,130306826453197),(1189,76473745663674071132086487),(1190,9335147005214604058805),(1191,626472924476876542457211945160),(1192,129206509478086),(1193,16712007797),(1194,1044962122311327951),(1195,1058466323519676623),(1196,8929215044004330725581),(1197,9298276039463032750258),(1198,1288077325875011598),(1199,139104932790485),(1200,932356186828841099),(1201,32039633624114613744893962),(1202,112443752355270242096283730),(1203,9335174022963339559112),(1204,8412701696994047139994),(1205,6937391252185562137352696987500616),(1206,1139543761397112978),(1207,129207784562827),(1208,127007486197961),(1209,1058472920723677391),(1210,995415378108162204),(1211,26038517785),(1213,100066833784975),(1214,1026942225639629000),(1215,120406858768467),(1216,129206508961931),(1217,1094493471136735379),(1218,1121529913046376658),(1219,1135039612953886923),(1220,9187564043225576104141),(1221,76171514199766513722491084),(1222,1094493471136465043),(1223,1121529913046425813),(1224,136354006221005),(1226,139104396075184),(1228,1044962120432017543),(1229,1044962121035997319),(1230,1089990971155439762),(1231,1040450275608486035),(1232,1044962120431968425),(1233,74962256293719262833090758),(1234,139104530170069),(1235,97867676237974),(1236,7504788693720779802232948387283010),(1237,113812943519879),(1238,13208386729564038815782),(1239,5903674262249538740366),(1240,1089970077414260850),(1241,8966104026902922125513),(1242,9335137988668561154249),(1243,139104932790453),(1244,139104597287117),(1245,9335174030110165246157),(1246,896305162691914260501747810338),(1247,614091710584585833374241325254),(1248,72846267115957688801673306),(1249,113261911916561),(1250,972895730904776839),(1251,131953610326070),(1252,131955221250102),(1253,6715331001493094449206),(1254,131953609793590),(1255,100065222451254),(1256,1094495670428688586),(1257,136905372827817),(1258,9150404803113427607606),(1259,1094503917571096746),(1260,15089733908563597942790),(1262,139104932765853),(1263,819754099772031030),(1264,1139547611097522349),(1265,133605831155925),(1266,1094503917571219669),(1267,75264044968212307621019794),(1268,262466865186225991416331493382),(1269,120960977551507),(1270,71032730812578762820239498),(1271,7637771786870221488182),(1272,139102986313901),(1273,7637771781922016583734),(1274,131956832059494),(1275,8523422699330979070151),(1276,626467483757186866425871523994),(1277,127007485845639),(1278,8412701704141543784598),(1279,7637861860511566610566),(1280,9335079442422691332250),(1281,129207784521866),(1282,1040450824424702118),(1283,16913121424),(1284,977399330801049742),(1285,6774919088359350094984720541106190),(1286,13466420430076284846086),(1287,810742502202261534),(1289,8523413693231168536710),(1290,1094503917571063974),(1291,1094503917638443174),(1292,131956026753114),(1293,1117012564556595289),(1294,73450730012249808406995078),(1296,8634062630277010899082),(1298,113259899133976),(1299,139104933011692),(1300,8486321992267675230262),(1301,423388948615323679),(1303,1657391190910009447),(1304,8892141388778314014750),(1305,9335174030106943537182),(1306,139104396075228),(1307,914317596245057682),(1308,753752),(1309,139104597450987),(1311,127008962789574),(1312,1139544861982810317),(1313,199018853261410),(1314,1094503917571219657),(1315,623992510003771150917522063432),(1316,569507732995238805647169519750),(1318,129758144512172),(1319,12765628834200420605963),(1320,74962256293718161576345773),(1321,623994324019996159026714984582),(1322,1116991675178483832),(1323,13355924648408021327914),(1324,129207314800775),(1325,20267098126),(1326,1288149350664626198),(1327,128103306305670),(1328,124806650757288),(1329,1026919682631073959),(1331,1094495120471548039),(1332,8412710711340798935190),(1333,132506654679185),(1334,8486430102296889712670),(1335,1053941280395296874),(1337,927840490828922958),(1338,1288149350664626190),(1339,9187564043226314096808),(1340,1974501),(1341,139104933011688),(1342,8486484121854260568154),(1343,119857236664347),(1344,963870386016215063),(1345,128655074705451),(1346,86871888322587),(1347,1035926881885814886),(1348,56631157514282),(1349,1117019163639873575),(1350,8966144560948835467414),(1351,1094502817254269082),(1352,76473708761179824573808840),(1353,91276334531287110448726022),(1354,13578443010644114210892),(1355,7969961829223145488518),(1356,3309607),(1357,623987674079140805354408018065),(1358,139104597270685),(1359,7896026205551489368087),(1360,1360215745762869262),(1361,100067639189643),(1362,1139542661952921712),(1363,1139543211574362293),(1364,127007485730951),(1365,129207314800655),(1366,2435150380408533827599),(1367,11142292817372193816610),(1368,1058466873409659027),(1369,8560329705972183736487),(1370,14351864145615215878150),(1371,136905574195431),(1372,9335133485617682530416),(1373,1085496716705767594),(1374,136905372786797),(1375,8966135553199758000274),(1376,432),(1377,117570471175457090184601610),(1378,139102986346675),(1379,136905372541104),(1380,139104933011676),(1381,9187519005580102107340),(1382,767614100285683726121861111835),(1383,2435150380408533901318),(1384,9335137999114659856584),(1385,916111901088998416892740042786),(1386,916111901088998416893075669026),(1387,8596943934656338837640),(1388,129206173704365),(1389,6752197464743073595478),(1390,544995485409706018),(1391,13577348635934663172130),(1392,15200662114421103714338),(1393,51683154042906),(1394,1139547611231715485),(1395,1139543212647915689),(1396,8117346603139205382289),(1397,100617260548135),(1398,119857371897991),(1399,66498483964537087903039633),(1400,6678442016945168629896),(1401,8117382631936224346265),(1402,136355146301483),(1403,1139547611231772845),(1404,13208332681419566997542),(1405,136353267761230),(1406,1116992775227015336),(1407,139104060399773),(1408,1080962878159519856),(1409,13651108582384393183287),(1410,8043185786288417079336),(1411,133054732320881),(1412,14942272563556993163270),(1413,1139547611097522381),(1414,19109417214564702136893316372453474310),(1415,15620274857742383508448618827323949071),(1416,1026919682966642856),(1417,1049464069583937707),(1419,86446830160544071911555166),(1420,74962256293718160368271494),(1421,1360215744151404558),(1422,131957099724843),(1423,1288168046524088334),(1425,10552519508140932399128),(1426,981883686357368922),(1427,1117005967486820430),(1428,106394622792125097779642460),(1429,1520417432103698237533188938744450765673156177648354549848),(1430,1094503917571096749),(1432,1058470171944542346),(1433,1139543212648317100),(1434,138553095086107),(1435,981897973699174427),(1436,1117012018358452376),(1437,1022435325195247754),(1438,16913350699),(1439,10552519508136636440598),(1440,1040455771018895529),(1441,8670987639219748421766),(1442,1080981568514555993),(1443,131954684067982),(1444,19261120526),(1445,1551071085004659165968545702303518812113570566848264216658),(1446,58830180728858),(1447,1360215740929785870),(1448,1117024663345430617),(1449,58829979639839),(1450,9150679553479170785427),(1451,623992810943868415865835446360),(1452,14831829080),(1454,626466576730762747728709083290),(1455,16912932894),(1456,129206508986507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2400002,get4 s2400002 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2400002 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104c09f86e70989 0x4fe001821b0806 0xdae00884110b21 0x16c1dc85c509dd) (w 0x1cb41e0806b06d6 0x13cc10d813f01da 0x882208c00301da 0x61c0c1822f082a)) (q (w 0xd6408e873f0476 0x17161178414898b 0xece2a483b30441 0xa7c1ac811d0b8a) (w 0x13cc44f823b098a 0x1044076872d0782 0x4fe001821b027e 0x8ec20a83b306e1))) (q (q (w 0xddc1be838b00d6 0xc076811d027e 0x100c10d84130436 0x4bc42d413f8006) (w 0x1ddc32286fb0d6a 0x22b45a686f28437 0x100424a8abf03f6 0xece03589c1023a)) (q (w 0x104605c80bb0961 0x3b400184010766 0x7ec52443b3827e 0x8bc433851b082a) (w 0x1340298b3d025e 0x105608e87770c8a 0x235411d8b2b0281 0x3b41ac884d082a)))) (q (q (q (w 0x105620083b3027e 0x2c8c14788e5162d 0x1e2439f8a911696 0x5040268053148e) (w 0xdcc1e0823b027a 0x3dc18783230b76 0xc27b874503f2 0x21341d980ed023a)) (q (w 0xe0c1c58377027e 0x3b42088415070e 0x1dda07bc401027e 0x344202438b89aa) (w 0x16c1dc830f06be 0x15fc1e0854906d6 0xe2c1be85e70e5a 0xc07680f700d6))) (q (q (w 0x3fc306872c86d7 0x1a241e083cd14d2 0x61c02d81350772 0xcac3da823b0f6e) (w 0x100407b841106d6 0x86a07bc0ed027e 0x213434584f70e8a 0x16c02c846508e2)) (q (w 0x1254076806b10c6 0x17b409f80f70006 0x148c330421b81da 0xc3c1d789630476) (w 0x2b8c3a2879903f2 0x114c08e84f70bca 0x2d5c1c383830082 0x1642328471109a))))) (q (q (q (q (w 0x3dc001886300b6 0x229a020c0ed027e 0x3b410d80410176 0x10609f80f70006) (w 0x18d41dc831d11fd 0x179c396857f0782 0x86e4c0806b06fa 0x93c1a687eb10d5)) (q (w 0x86c19583b907b6 0x4d4232847108e6 0x218c02d805300b2 0x4fc07b800301da) (w 0x3b400184f30082 0x196440b864e8083 0x1c3c2098af481db 0xc6c58640f783d2))) (q (q (w 0x2bd414c880e827f 0x1b1420982ef0e02 0x1d7c291870f00de 0x1d4c2f2850d0b62) (w 0x8ec32f80030dc6 0x10438584030df2 0x3de03a80f68437 0x219418dc5fb0d89)) (q (w 0x13dc2a180f70c12 0x173411d865f0006 0x3de10d80410806 0x220c1d781fb0601) (w 0xbbc20087010532 0x1bc30486c516c2 0x49c3af83e90a46 0x13dc28685870a1e)))) (q (q (q (w 0x3dc11d865f0ea6 0x3de02085cd0dc6 0xbbc0378a5b02b5 0x150c3a9850d056a) (w 0x197c07b831b09ee 0x3de02085cd0476 0xa64177806f03d1 0x1be43808af503ba)) (q (w 0x100c0058b310e16 0x197c18d84f70a86 0x86c02080f70476 0xa0c1948a908437) (w 0x1d7c0608b0f017e 0x143406886290c86 0x1c7c38789450786 0x1a1c36a835b0ea6))) (q (q (w 0x49c05286ef0d66 0x30c26843018dc6 0xd445aa84af1522 0x40c4c180bf104a) (w 0x1bbc0018301065e 0x197c07b821b0412 0xfaa05fc0410476 0x1be436a87530ade)) (q (w 0xc060818a8c8187 0xa6415986c50186 0xcc425883bf0802 0x1bbc10d8209017e) (w 0x3dc020823b0cbe 0x30e1538868817f 0x76207bc1d30dfd 0x86e247846515b2)))))) (q (q (q (q (q (w 0x1c41383371055 0x1fec25482208637 0xd462608432863b 0xd6e133873d05d1) (w 0xdae104832f0961 0x23e21c5c2af0771 0x1eca1d9c25305a2 0xa3413e43eb8206)) (q (w 0x105651f89a2880b 0x1fea219c0931301 0x9cc4cf844f0312 0xe2e1c5829e8953) (w 0x1316136820f0851 0x6da268c6cd153d 0x10a414b87bf0042 0xb3c4374021887a))) (q (q (w 0xc9c14f42978e72 0x89c34e44d584a6 0x146e080898c89e7 0xafa2ddc18f14a5) (w 0x6242dd42bf800a 0x59e0b387108b77 0x24a22e2c275121d 0x29e44c545ed8876)) (q (w 0x109c0e085dc8bf7 0x9622eeca770876 0xffc3d5460d8dd6 0x11c4447467590d6) (w 0x1b7429186be8d13 0x193c42486588d9b 0x49c1d546d58ca6 0x286c51c46e780da)))) (q (q (q (w 0x1bbe09387128dd7 0x1c2239ec0a90a89 0x93c1eb475785fa 0x12fc43e4787849a) (w 0x19d628d86748f5f 0x18aa3d9c1cf1511 0x2124112830f116a 0xf04381823b0d46)) (q (w 0x1bea407c6c70dca 0xb5447784650f66 0x19d41a3883307ae 0x1e1c407823b0d46) (w 0x7b21ebc06d0de2 0x14fe03681a90a7e 0x123c2238475141d 0xb8444546758922))) (q (q (w 0x7c40f78b248de3 0x49c03687128f0f 0xb3c56c867c8f67 0x1e643788b1e8cfb) (w 0x1b9427b85e50e8a 0x1b1c1e0806d0cc2 0x1edc47343d787ae 0x1b5637386d48de3)) (q (w 0x12aa373c0890021 0x1a6a3dbc4df083e 0x1a52407c701044e 0x212431b484d844e) (w 0x216e11386a28c6f 0x1b41eb837716b1 0x222e424863c87af 0x146c1b881070f55))))) (q (q (q (q (w 0x10a41078020911b 0x2972107c43d04da 0xc3c32c837101a2 0x1e64542888b102e) (w 0x1b43a9850d0bca 0x229e13780fc902f 0x18e2288c06d0a21 0x1b2c45a830f1116)) (q (w 0x22b631a823b0782 0x188a472c20f116d 0x21242cb870110c2 0x245a430c06d0ea6) (w 0x239420381970812 0x23961eb88ad0476 0x3e40b4806f1635 0x2c9c39648e782d6))) (q (q (w 0xeac08e88e711ff 0x179427b87990a86 0x13de03683c10d72 0xf0437583c110c1) (w 0x5a4373860290c3 0x22dc08e82ff04de 0x21243cc86e90756 0xeae03683c10bca)) (q (w 0xeac373c84d0dc5 0x5ac07c83730476 0x223418784f710c2 0xf5c45688e50802) (w 0x165c59444f78a36 0x222a374c06d0ea6 0x18d437488b5061e 0x13dc1e086351032)))) (q (q (q (w 0x9b446588fe8dd3 0xf541e086bb116e 0xf0431b481980da 0xf541e986f1061e) (w 0x232c37546379032 0x18dc36c88b704da 0x1ba41ea84f70782 0x17bc362463787ae)) (q (w 0x17be35e806d0d82 0x5ac07c83ab06e5 0x146c1eb85ef10c2 0x223418786e909ee) (w 0x13dc50c86370802 0x2a14389864e8757 0x18e41e0881700da 0x29e445b44f78756))) (q (q (w 0x2d4258420f841e 0x1c8a2f7c3710f56 0xdc42f780d103f2 0x83c20086d5061e) (w 0x1d4c3cc850d0e5a 0x13dc1d583c10bca 0x1a520fcc06d07ae 0xec113811901fe)) (q (w 0x286c17f85fd02e2 0x22dc37183c10e5a 0x83e35c806d0db2 0x7e627b83d703f2) (w 0x1bc407f84010bdd 0x2ca436a830f06e2 0x17943a987990b2e 0xf4c1ea83c100da))))))) (q (q (q (q (q (q (w 0x7e427b83ab07ae 0xf620fcc1f91432 0x23bc1ff82d511aa 0xbf4548863e8757) (w 0xd1c1ec82550c6a 0x9344ba425590d6 0x7e41d5825509ef 0x10342da425587ae)) (q (w 0x8ec45b819d080e 0x11c447b88f28757 0x3e401d8118880f 0x101c59487f102d6) (w 0xf541e087530b2e 0x7e428d83ab00da 0x19521d5c3d704aa 0x16d603686d90dde))) (q (q (w 0x83c20387b310b1 0xf541e085b5116e 0x7e412a83ab07ae 0x83e084891283f3) (w 0x1c1a12ac4711051 0x14c40fc43ab89e6 0xddc39641f987ae 0x1b41e081f907af)) (q (w 0x101e1e08a3883f3 0x1a721ebc06d07ad 0x17d2279c625044a 0x12122dac6010352) (w 0x107c273448594f2 0xd1c1a6886a8c03 0x18e611387148c6f 0x6a434e46559392)))) (q (q (q (w 0x1b42f346d58dea 0x1b6611387068bcf 0x952374c06d108d 0x18dc45f42558efe) (w 0x56231bc1f910d6 0x1b40ae415980da 0xd76036835c82bb 0x56a1f9c06d07e5)) (q (w 0x1b41d6415b80da 0xea603683a8875b 0xd8a1b0c06d06c1 0x1b41af436380da) (w 0xebe03683ae86bf 0x1f02172c06d05c9 0x1b43dc46eb80da 0x179603685e48ddf))) (q (q (w 0x17a2378c06d0ea5 0x1b443345e980da 0x149603685248e27 0x282a396c06d12d5) (w 0x1b449c475380da 0x178603685e08f73 0xbea0eec06d03b9 0x1b451542fb80da)) (q (w 0x199603686648f83 0x2ca240bc06d15c5 0x1b44a2481980da 0x20260368808908f) (w 0x1d92424c06d162d 0x1b459f476580da 0x160e0368582909b 0xa020c06d0081))))) (q (q (q (q (w 0x1b438f400380da 0x1b3e03686ce8e3f 0x2fa2cac06d0b29 0x1e244a7406d80da) (w 0x1e262c08360817f 0x134654084d10c95 0xd8a21cc4750871 0x240c1d748618a3e)) (q (w 0xe141c4855c90cf 0xe2606c8626870b 0x1eea445c23b0d3d 0x19c0b947bb8206) (w 0x4244e24067813a 0x138c17b8220911b 0x11361db844c85ef 0x155619e80ad0aa9))) (q (q (w 0x1f5a456c1bb03cd 0x29c024801b0376 0x5740ad81eb03d2 0x177a00dc7450a86) (w 0x19c05048b5865a 0x6c421f81cc80cf 0x22fe263887c839b 0x232e44981e310a1)) (q (w 0x2aba472c1d308d9 0x8ac29448e7915a 0xbdc0e2844c91df 0x7161ca837109ce) (w 0x68c0d381d10fad 0x68e2a181eb03d2 0x1bc23ebc2270e15 0x65422848f38a1a)))) (q (q (q (w 0x23fe0e9871291ef 0xe5431382251115 0x243e042884a9117 0xd34489c34f09dd) (w 0xc2c04886069273 0x211c32e82fd0d86 0x9624a2c6e105e2 0xba24a7c6ed1272)) (q (w 0x1dcc4b1c94f0516 0x762203c377080e 0x20fc1e68059125e 0xa2c421483f8e82) (w 0x20fe41f894f12d7 0x2444382828b1289 0x248c36983990c4e 0x9624a2c3a10dda))) (q (q (w 0x258c4a2897d1226 0xaa420349138dda 0x101e41f86e11226 0xf9241fc3170dd1) (w 0xc5c1d749138b02 0x16162c283ae928b 0xaea237ca0d08dd 0x224c442494f859e)) (q (w 0xd7a4b1c2eb04b2 0xafc436451f8a3e 0xafe44a892302c2 0x1a72237c1d508dd) (w 0x7fc10c49758476 0x262e27484de92f3 0x11f4175498d90fa 0x265e21d88789327)))))) (q (q (q (q (q (w 0x1d7a4cfc47d09e1 0x29ca2c2c1270b0a 0x21f426488731196 0x11ec49287829347) (w 0x2984007800d0012 0x13244d188cb1126 0x21f445f8873081a 0x105c39b8454881b)) (q (w 0x179c2f285a50b62 0x2a1c3ca89b107ee 0x11c4530864914de 0x10b453c846908fa) (w 0x1d8a39bc4e7088e 0x105c12d82f100de 0x2b042f385430b4a 0x1e544d883f7085a))) (q (q (w 0x1fcc0088a610c92 0x3400486d7150e 0x111c53c8a61001e 0x257c12c400f89ce) (w 0x111e04982ef0556 0x14343be87631091 0x17c03786f10bd2 0x96439f82ab0ef2)) (q (w 0x7840f784e3098e 0x76c51384030fe6 0x1cdc0078447091e 0x17e53c84e7088a) (w 0x63a223c07502b5 0x27fa02fc00f00be 0x131c12c823b059e 0x111453c84ed09e2)))) (q (q (q (w 0x199c12c46498016 0x1bc27684f1098e 0x29e42f4877d1542 0x7bc02f8649088a) (w 0x289c20187f309ce 0x1cdc247800f03b6 0x17e1678868801f 0x13b427884c704b2)) (q (w 0x3c273844514f2 0x3e20689b70e6e 0xb1c45e81a505f5 0x16c40e98a4308b6) (w 0x19f427846498bca 0x19a4324466788fa 0x199c35f86c307ee 0x1224273844504b2))) (q (q (w 0x26dc53986bd0d76 0x138c25d84c7127a 0x105a206c00f081a 0x16041b1464984ba) (w 0x1aee3e685e48cfb 0x1b5e0be818108b5 0x17a239bc2990759 0x3ec0884783906e)) (q (w 0x6c5604035806a 0x20de2d985e88f9b 0x1002424c3990a61 0xa9c4fb487d8fd6) (w 0x259a45fc2ef05e2 0x268e1e48253049e 0x179a241c1990905 0xa743c149c18b4a))))) (q (q (q (q (w 0x27164e084188f07 0xba24edc29d075d 0xb0c15149f7859e 0xde41bd855c8587) (w 0x1e263c486f093ff 0xc243374a0b84be 0xfdc37a4305860a 0xee451b83ba941b)) (q (w 0x40c08485be9423 0x20de41b845a943f 0xf941b086c90ca5 0x288e09386de8d93) (w 0x1c4a3ebc7d70d3d 0x1f542064a2b83fe 0x91422a86ac945b 0x49c4334a378482))) (q (q (w 0x6a417d48678e42 0x24e44334a3d8d3e 0x2b043cc870d0e8a 0x28f411d865d0bca) (w 0x219415586e104b2 0x99c17782990dda 0x28f617882730dee 0x6ac0d280790f09)) (q (w 0x1234216841b03d2 0x74c41b845908d2 0x17a43be85e70b4a 0x219c49c870c947f) (w 0x2cc448f86e104b2 0x16c43a28a3f0dfe 0x19742f28ac10f32 0xbbc14c86ed0476)))) (q (q (q (w 0x1bdc201826704b6 0x9d42ce80a504e6 0x24dc386459d85e2 0x7bc11389b10e16) (w 0x106c216849103e2 0x1a7c0d485e70b4a 0x9cc37b825b0b3a 0x3dc51e449185e2)) (q (w 0x9cc201849112de 0x277438540f785e2 0x11a41688a2f04b2 0x190438688b709e2) (w 0x124637685e90a16 0xbbc13380f70e0a 0x3de17882730dee 0x9cc13384910ded))) (q (q (w 0x1f5a285c2f105de 0x26ac14584e70006 0xbc41778491051a 0x258a248c6f70912) (w 0x89c34f459d88e6 0x249456847d78476 0x1bb420383fd1126 0xff4445892890cf)) (q (w 0x1c3449c88670876 0x10ec3b487d70e16 0x219e3eb870b0e1a 0x222e3ea86671665) (w 0x1bfc49cc1d305f5 0x1bdc0d4888b12c7 0x1a7c37688670806 0x258a433c70d0476)))))))) (q (q (q (q (q (q (q (w 0x76c4ca488b8352 0x222c0edc7f31666 0x8ec34f84030dee 0x1c2c433892b0e1a) (w 0xbf438248678fae 0x2774565488b90ce 0x101c37686410ee6 0x1f5c385888b0d86)) (q (w 0xe0445b4a3d8e1a 0x1b0c2038a3d0c82 0x1f5c38586ed1116 0x79427844078e1a) (w 0x22dc08e814f1362 0x23b411c816b0886 0x85c2418627084e 0x190428782250342))) (q (q (w 0x1bfc0e98ac105f6 0x1a7c376840707fa 0x1c343eb870b0476 0x1a4c4d841e590ce) (w 0x189c264839904b2 0x13bc3b989dd125e 0x1c2c3768641044a 0x6a44b1870d0fae)) (q (w 0x8ec34f81e50dee 0x119c39b86e0880f 0x161c0e7823507a2 0xf0437882fb0c82) (w 0x1bdc0d48963080e 0x1a7c38681e50806 0x1f0436941e58476 0x1b840f2865d0f66)))) (q (q (q (w 0xf04320870d07a2 0x22fc39a86fe880f 0x150c27788e703a6 0x8f410a870d1582) (w 0x101c0f286ed0d06 0x1bc3e64693881e 0x1a0c35886930d3f 0x1baa349c1e50cba)) (q (w 0x139c03783990712 0x122c385842d0922 0x17042788469145e 0x1a4c37b85110e1a) (w 0x1974376835912b2 0xe26583840703ca 0x1a0c358869f0a15 0x124658381e50cba))) (q (q (w 0x2ab21c4c3890da6 0x37c234848b037e 0x1d14369875f09e2 0x2b04248870d0b82) (w 0xe24370871f0a22 0x197434186b1080e 0x20ec3af438983ca 0x1c4c3a280df0406)) (q (w 0x49c0e98ac10e3e 0x104c20f8828880f 0x1d0c3b488c9145a 0x1b4c20386ff08e2) (w 0x1a0c35880f705e2 0x8f410a82dd0dda 0x19741c487050e1a 0x23cc3af40f783ca))))) (q (q (q (q (w 0x197407b806f080f 0x1da438640f783ca 0x2cc44218403083e 0x150c3b1449190ca) (w 0x242c278450b9582 0x11a446486410e1a 0xbbc178829908b2 0x17942d8850b00de)) (q (w 0x1b8424886ff03a6 0xe2438286ed01ee 0x124603a850a81ef 0x38c1118acf02b5) (w 0x38e56086eb0e8a 0x1492349cac30a01 0x1bfa349c693159e 0x181c0f2865d0922))) (q (q (w 0x23cc0ad40f781ee 0x204c20184128923 0x11c427888b705d6 0x3dc376870d0c82) (w 0x1f3207bc3890e0a 0x197434186b1010a 0x1a4a0f2c6c303ca 0x38c111807b0102)) (q (w 0x3de07b81e481c7 0x45a0f2c0d70e3d 0x2b9c4ca4389806e 0x190612688a68c0f) (w 0x208a341c0fb15b5 0x1a7e08881150526 0x1384263882f09cd 0x1b0e04282e48d63)))) (q (q (q (w 0x1b86073886112b9 0x78e0f182eb03ed 0x15fc51c897f06bd 0xe6408546ed8bce) (w 0x58c31e410b9246 0xd261a4833682c7 0x1b0a37bc99d09c6 0x56a367c6cf0f46)) (q (w 0x2ada37fc1271692 0x15fc2f3470b897e 0x6e42ff87508e6b 0x17fe187835c8373) (w 0x9cc197810306e9 0xe261cc83888e6f 0x227a3a8c3cd12b1 0xdf41f947a3879a))) (q (q (w 0x93c1908a008f67 0x17fe12f85fe8f9b 0x1f5e12c8923041d 0x77a411c08f1355) (w 0x12ec25541df8816 0xfae00383ea8817 0x268a0e6c1f10399 0xb541d9482f84ae)) (q (w 0xe2e3d3838a8767 0x20a212bc2570f99 0x90c2aa47a794f2 0x1b261ac86c88aab) (w 0x177a09fc243027d 0x5f4237431d863a 0x106269804088df 0xe22128c2510c81)))))) (q (q (q (q (q (w 0x3fc0e2438981f6 0x33e0a180ce838b 0x50e27782d5144d 0x105648682790829) (w 0x19060b283e10f39 0x1eda3e6c06f0f39 0x2c4c24647b7897a 0x123e3f08473091e)) (q (w 0x50409e804d02a5 0x4f604d81f6809b 0x276a0a0cb370c9d 0x2a8c0ec4153824e) (w 0x288c17e814083ef 0x1c0c14e85849077 0x161636386610dca 0x1fc222fc45f0dc9))) (q (q (w 0x2143604861813a 0x130c27748678cb6 0x136026814c9117 0xefa453c25f06b9) (w 0x16aa3ffc3bd0ffe 0x119a4b1c72d0a5e 0x195a0efc46103be 0x1882233c69901ce)) (q (w 0x229c1af869901b6 0x23ae15c88ea92ff 0x274a3c8c79106b9 0x12fc0d949b188e6) (w 0x2cc0c484b08367 0xae41b883bb0ec2 0x154e4e8832b0aa6 0x3ec01b80cf0231)))) (q (q (q (w 0x168c30740378712 0x22dc44f8258819f 0xdf4533806a8b47 0x100425849d386ee) (w 0x276e104832f0e6e 0xdcc1b8842305ed 0x11f440940ff81fe 0x280609386948847)) (q (w 0x28f633f86af0035 0x4f251fc56d0bd1 0x15c254413d83c2 0x15e392873905e2) (w 0x28720f0c82103f1 0x88c28044a9800e 0x74403e853e8e4b 0x38607081fc943b))) (q (q (w 0x6ee0df81bb0831 0x9620dfc2530b39 0xe3c1b841fd958e 0x113c476438f8646) (w 0x113e1ff826d148a 0xc8c42089e3152d 0xf4e1e989a48b3b 0xf34167873903f1)) (q (w 0x7e24d2c47b09e2 0x23a40db4a4790de 0x13bc523832b0bb2 0x10a43df8a610986) (w 0x9b421e88c50846 0x1dfc4d282590faa 0x10a6514869a8847 0x9622ecc1d30e99))))) (q (q (q (q (w 0xb924abc95712d6 0x181c0f949a58ade 0xcac4584607932a 0x11c445986889163) (w 0x12ec42482909167 0x279452282588523 0x291e09383ae9453 0x13941514a49862e)) (q (w 0x1d400d42c7858e 0x139603c889680eb 0x197436988450c4d 0x19761be835c8c4f) (w 0x84456289b90731 0x12ec0a146d3936e 0x13ac16888688287 0x83442484bb00be))) (q (q (w 0x13ae3e180070da6 0x1b9433081270e25 0x21a415382a9167a 0x88427581fb0476) (w 0xaa450146d381f6 0x26e603a8ac0912f 0x1bc378850d163d 0x9ac01b82f10776)) (q (w 0x84410684bd04b2 0x1b4c1cc84e305ee 0x13ac3e1823b000e 0x46201bc0fb0442) (w 0xf6c14a8389028e 0xd4c1cc80fb04b2 0x17c1cc84e709c6 0x8843e184eb006e)))) (q (q (q (w 0x6d40dc403781f6 0x189201bc037035e 0x17e32d8a23108a 0x157429284e50035) (w 0xc0c30886170c1e 0xde41bd8b4506fe 0x25b411041479582 0xbc4564802f035f)) (q (w 0x6e60038a390782 0x185c30789d913fd 0xdfc0a383030c22 0x1f4c0dc4147968a) (w 0x9401381ae8373 0x28e41e081b91592 0x1ac0038013028e 0x25da0a3c23b006e))) (q (q (w 0x18ac35a8845156a 0x8ec0a3868b0cc2 0x143401b806b0026 0x10ec4cd41478de2) (w 0x1c24185860a835f 0x30c12c89a30373 0x6bc22087c7011e 0xc6a061c99b0812)) (q (w 0x6d40028b3b063a 0xf9c1ce420d90f6 0x266c2208277006e 0x6d450a80c3041a) (w 0x1294110421184ee 0x6d43e384e3004a 0x24d2108c21110f6 0x189c0ac833f01a2))))))) (q (q (q (q (q (q (w 0x22e459a427789a6 0x23ba13bc27714fe 0x157c13b860f0c8e 0x11a4165846d0b72) (w 0x14342e085c90916 0x110437885110bca 0xff422983f50812 0x84411d803710f6)) (q (w 0x10b4061820d036a 0x36428f42779336 0x196c312805f062e 0x9dc5a287050dbe) (w 0x1ac108823b006e 0x17e0d780c3041a 0x18ac3308b351089 0x88422587808187))) (q (q (w 0x78c429802503e6 0x9ac22289ab1046 0x1c2fd825903fa 0x1004342803714f2) (w 0x6be02f88690566 0x77438141e3905e 0xa6437d870d167a 0x78c02f88690566)) (q (w 0xacc0d78401131e 0x6be11d805f10d2 0x1b9433088470c55 0x94c51682be83c7) (w 0xb7400789b5073a 0x6bc11d81e314f2 0xde02f806b006e 0x2bb4066814b0c89)))) (q (q (q (w 0x2674200887f10ee 0xa9c4a882d105a6 0xe44419809502ee 0x1d1c4348923072a) (w 0x9d441588270f92 0x29e401b888d0212 0x6e201bc05f000e 0x248c41982d110fe)) (q (w 0x42441583910f86 0xdc0a38869111a 0x9641b4860c80bf 0x21a402f831b054e) (w 0x22341c88109104e 0x51a02fc037028e 0xde02f8747006e 0x20aa02fc26b0735))) (q (q (w 0x1bc37040cd8212 0x72c228414784b6 0x2240b4414b852a 0x2984089412f825e) (w 0x2acc21341af94c6 0x5944bd87c88373 0x29144be41e38ff6 0x9cc1748057052e)) (q (w 0x12f427141fd83f2 0x762108c259041b 0x9d655d82a90872 0x93c1c6832310d5) (w 0xcbc08085de84ef 0x1e7404a80930312 0x4be0b6812e812b 0xa561b6841f0bdd))))) (q (q (q (q (w 0x12bc20f80b506e9 0x137414a42978956 0x81455f4295852e 0x60452b867a852f) (w 0x1cc55a431d82fa 0x141a039c15d02b2 0xf0c42f43698456 0xe2617a83851472)) (q (w 0x48429280ab075d 0x181a1edc6f10b0e 0x7244d043e7899a 0x102623d87a68393) (w 0x11a43d34427849a 0x15e13980568897 0x1792228c5cf12c9 0x285407b447b8f32))) (q (q (w 0xf0c1e2866e89cb 0x50e0a180f689d7 0x1d62108c9230421 0x248c0b3451f84b6) (w 0x3da0b3c3cf0796 0x36c34e43cb8f6a 0xc2c2da40db8c4a 0x12c407b455f8daa)) (q (w 0xea618b83a88963 0x3b63298a8501d9 0xc3c1fa84990961 0x16d62e58ad28933) (w 0x21fa2f7c76d01ed 0x248c4db460783f2 0x12a625480f68c1b 0x184646587af035d)))) (q (q (q (w 0x46a170c2e10759 0x214248414b8296 0x53a248c6c7075b 0x1e5c07b406580ca) (w 0x189e1ff81b2829f 0x3da195c32b01ed 0x81c07b4205840a 0x12fe25f80f6840f)) (q (w 0x3da261c4c301ed 0x12ac07b44ad895a 0x12be25780f68957 0xff21ffc3ff01ed) (w 0x129407b43fd892a 0x128e25180f6894b 0x3da19bc495066d 0x130407b44bb8976))) (q (q (w 0xc8e19180f68983 0x3da193c32701ed 0x125419a43298652 0xcc619880f6866b) (w 0x3da197c32f01ed 0x82407b44bd897a 0x170e24a85c28413 0x100a369c82101ed)) (q (w 0x21fc07b4403892a 0x1c3644480f68e0b 0x3da3b6c8d101ed 0x1c9c07b478191aa) (w 0xd5e1ab80f68e4f 0x3da3cbc84101ed 0x234c07b45998b32 0x1ed624a88c08f5f)))))) (q (q (q (q (q (w 0x2422388c71101ed 0x252c07b47c3892a 0x1f4e24a88f88f8f 0x3da410c98301ed) (w 0x125449848279286 0x21064df80f69067 0x3da422c9e301ed 0x125444c48539366)) (q (w 0x21ae4f280f690bf 0x3da3fbc7f701ed 0xf7c07b47f58fea 0x21fe52280f687bf) (w 0x3da3cac79501ed 0x299c07b488992b6 0x133624a84cc9133 0x3da45cca2701ed))) (q (q (w 0x1eac07b48c194f6 0x23464a380f68f57 0x3da469ca8f01ed 0x2b2407b48d5951a) (w 0x14c629880f691df 0x3da47ccae501ed 0x237407b4909929a 0x21de43b80f691bb)) (q (w 0x3da498cabf01ed 0x275c07b475d8eba 0x250e59680f6926b 0x133a39dc4950e75) (w 0x221c07b44cf892a 0x4e609c80f6910f 0x3da1b5c36b01ed 0xd4407b45338a66)))) (q (q (q (w 0x104e24a841286a3 0x3da1d9c4950765 0x125418d486390c6 0x15c624a85708637) (w 0x3da180c30101ed 0x7e407b44118822 0x135626a80f683f3 0x3da4a3c9d101ed)) (q (w 0x146c07b494b95ee 0x19e633c80f68a37 0x3da205c40b01ed 0x2fc07b47a18f42) (w 0x212642480f6817f 0x25624a6ca1701ed 0x1c2c07b4959892a 0x1bde24a86f68e17))) (q (q (w 0x26723a8c4950ea1 0x12541a4495b892a 0x1cde39b80f68693 0x3da3dbc7b701ed) (w 0x12543ff4965930a 0x154e2a980f68fff 0x3da0f0c1e101ed 0x6cc07b488b9116)) (q (w 0x25b64e980f68367 0x3da475c8eb01ed 0x7f407b497793b6 0x108e21180f683fb) (w 0x3da1e9c3d301ed 0xa4407b444f889e 0xa5e14b80f68523 0x3da4bdca2901ed))))) (q (q (q (q (w 0x12541f34095812a 0x83610680f687cf 0x3da24ac59d01ed 0xe3c07b459d907a) (w 0x9de13b80f6871f 0x3da14ac29501ed 0x84407b483d9162 0x59e0b380f68423)) (q (w 0x3da303c60701ed 0x189c07b46118c22 0x3fe07f876a81ef 0x295a313c1c5072a) (w 0x1640a848b187ee 0x132e0ce84ca82a3 0x1d262f483f70e91 0x115a4c1c6bd0d7e))) (q (q (w 0x17a42d9878314fa 0x263e1be86e2930b 0x266e34d87830d21 0x195c32c87ad1485) (w 0x268621789ac933b 0xbc24d1c1ff11fd 0x1a442fa827313e6 0x1b2a4d6c2fd0616)) (q (w 0x2ce24d9c9230e52 0xd143e149bf849a 0x1cd447d4345853e 0x2746023894491f7) (w 0x13ac27c812502b6 0x37c0728a39050a 0x1bc42c3850d11f6 0xfd439d806a93a7)))) (q (q (q (w 0x157419e87b90e5a 0x1a4429385070ac2 0x1a742f082fd0d32 0x1bc42c0868f0cc6) (w 0xa241bb8a390592 0x178635084d7045a 0x1ca24ebc3070e65 0x1bc035879d084e)) (q (w 0xe843af86910d92 0x15741e382f9050a 0x1a7429585070b1a 0x8b425a86a313ae) (w 0x1a3c33184db0d96 0x14342ea86a10d2e 0x28e416486f10b02 0x14ae325851106ee))) (q (q (w 0x103c3dc87690851 0x157421a833d0d46 0x198c29385070b5a 0x14442ea83770d1e) (w 0x135c11685e10912 0xb24295842d0512 0x14ae1bb86a11472 0x5a404d80610fdd)) (q (w 0x5143f781108b1b 0x44604d858d00c2 0x2343f787170bc5 0x277a088c1110112) (w 0xe44e58ae915e6 0x1a7a01cc1110066 0x251a0a2c25306aa 0xdf43214355855a))))))))) (q (q (q (q (q (q (q (q (w 0x89c321458d9472 0x11f4278869f87a2 0x1e32364c47d1172 0x13344cf819b1326) (w 0x111424946c98d92 0x124c45b899e8927 0x22da38bc47d0336 0x1fbe4cf819b1326)) (q (w 0x1332461c8c91185 0x150c2ec48c98fde 0x89c38086f91582 0x168a4ebc7ef1327) (w 0xf4c0cd89d71026 0x27124ebc47d1192 0x1be4545848d085a 0x1fcc0a783f5044e))) (q (q (w 0x8544eb89951622 0x1fbc0cd81930332 0x28b23f7c47d1192 0x66c333868905ba) (w 0x13b426684b302c6 0x179c2e5863b08fa 0x1b243f7840303fe 0x58c4f084cc82c7)) (q (w 0x7f42c6834082c7 0xf640cd86808b1b 0x1b2427b84ed06a6 0x11f445c87ef09e2) (w 0x66c10a858d02c6 0x1fbc27886c90782 0x58e0b1847d1172 0xd4e34a84070c95)))) (q (q (q (w 0x2812051c1ef0145 0xa4c1b643d98516 0x862149c09b109e 0x2d446a436d834e) (w 0x10463fb83cb0822 0x20a434e44f78d2e 0xab422e892305fa 0x9bc13c86910802)) (q (w 0xcac34b83751056 0x9be44c894709ee 0x34408285250c95 0xcac1dd811d04de) (w 0x107c24689cc84df 0x2524153869104fa 0x12bc145834f04b2 0x2cc05c83750b3a))) (q (q (w 0xeec02d826f0bc6 0x13dc1958697128e 0x9f6098863084df 0x34453483cf0c61) (w 0x47413e864b02b2 0xfcc2cd87450656 0x9bc1e083770d2e 0x56441889b282b3)) (q (w 0x206a0acc6970656 0xcac448840113de 0x5642ce889909ee 0x178c475863084fb) (w 0x5642ce88990166 0x404367864a869f 0x1b4c14c82b90312 0x96c44c84f7069e))))) (q (q (q (q (w 0x5642ce80d10e22 0x1a8a13ec27d0d22 0x13dc200826d0f1a 0x9bc34b81590e22) (w 0x230c12c415984fa 0xffc47184710b32 0x12ec47a876e84df 0x162a13ec47111a2)) (q (w 0x1a644bf88fd0626 0x1f541fe85ed0d1e 0xb7417e82f90d3a 0xd041cc82c906ee) (w 0xd3e35186971246 0x214421d83fd0371 0x12be35186970faa 0x192a27bc3fd0a71))) (q (q (w 0x1a5442383e50a3e 0x17d427b851f92ae 0xf04257869d0616 0xe6430a89230682) (w 0xd3c34886a30d2e 0xddc51c85e70afe 0x248c28f8340895f 0x1a4434b83990c2a)) (q (w 0x28e42f3857f069e 0xe8415f44f786ee 0xd0c3dc451f8d2e 0xc5c22845398626) (w 0x10a429c858b0ab6 0xc1c18585f509ee 0xddc51c82c90d1e 0xd0426985e70b96)))) (q (q (q (w 0x114625786971246 0x162c144c2890c91 0x147c27bc4290a72 0x1a64228869d0faa) (w 0x1a8c1a78691095e 0x1a5c34789230682 0x15fc1bb8a390592 0x1a621a7c5e70b4a)) (q (w 0x28e4164868f09ee 0x11462f385a506ee 0xd04257c3170e59 0xe84207869110de) (w 0x12bc320834089ef 0x1a7228fc40f0d22 0x166617e858d913e 0x13ac351852f0a3e))) (q (q (w 0x15fc1e083fd0d1e 0x147e1bb8a390bce 0xbf434e87a30d45 0x96446283448c93) (w 0xff4324858b0672 0x1a5434b868f05ba 0x1a7451c82c90782 0x10d21a2c37705fa)) (q (w 0x1a061a1833d12c6 0x162c337852f09ed 0xb2432083410d02 0x28e42f385d70afe) (w 0x103c1bb87d507fa 0x122434886970d1e 0x136a27bc6a10d46 0x1a3c2c583430bc2)))))) (q (q (q (q (q (w 0xc1c16485e70bae 0xddc34e86a11472 0x13ac29784ae89b7 0x28e4347834109b6) (w 0xddc18385e70afe 0x13e427544db8d3a 0x56c34a80d5024a 0x1bc32589570dd6)) (q (w 0x1d6430a83fd014a 0x1ca439d89ad05e2 0xc1c2fa84db04e6 0x1bc41a7850d0616) (w 0x198c20783771472 0x1a7434886970d1e 0xf94553869481ab 0x1904535834113be))) (q (q (w 0xa141fe84cd0bea 0x13dc3ea82830612 0xd3c06a857f0d46 0x1a5c1bb86910bce) (w 0x35417c834481ab 0x136c3ea86a289b7 0x1cca26dc6970742 0x1ca41a083e5050a)) (q (w 0x1a3c33186cb045a 0x15fc1e283c30d2e 0x28e41a786a10bce 0x14aa27bc69506ee) (w 0x255c22845d7869e 0xe8434b82dd01aa 0x17fc1dd40d589ee 0xbf434e84db0d32)))) (q (q (q (w 0x1ca41a080d50d22 0xddc51c83c10d2e 0x18c409885e70afe 0xd3c36584f70bae) (w 0x80425c849e81ab 0x13e403c875e869f 0x173c28b834f01d6 0x74142855b0cde)) (q (w 0x23ec18b83e50786 0x179c2e5857f1472 0x1a4200ec6f10a1a 0x7434a87510c92) (w 0x26441ce84d3021e 0x1a3c33183770682 0x1a8c1608253049a 0x1904348401d81aa))) (q (q (w 0xfd41d08429068a 0xcf424d83f510aa 0xb04347858b0686 0x1a8c00e83a101aa) (w 0x179c2e583771472 0xc1c3d1869c821f 0x43e06a86a3021e 0xf540b880390a55)) (q (w 0xe606a89bf0c62 0xe42fa830b0b19 0xe606a863107aa 0xf0c2e583a31351) (w 0x28e42f388370612 0xc2634d868f0852 0x2a0c18486411385 0xf543b9430987fa))))) (q (q (q (q (w 0x134c35182c10612 0x18c41ea85988613 0xf5444f434381aa 0x147c2148836868b) (w 0xa64154869b1506 0x2a0c3a4434f81aa 0x1a6423484770d36 0xc1c1a7873905b6)) (q (w 0xd0c34883450d3a 0xddc18485f500d2 0x7408786950072 0x354351863107aa) (w 0xe60958a2a803b 0x1fc206ac5cb0bcd 0x17b4496410f82de 0x42418d412b932e))) (q (q (w 0x65c3bf868c8613 0x1bc20cbc19b033a 0xffc400419b8cfa 0xc6e0e9853e833b) (w 0x123a1a1c33703f1 0x65c12c4345832e 0xd3e0cb872884b3 0x3f21cec1970f19)) (q (w 0x65c3b640fd832e 0x360cb800c88a3 0x22aa004c1970011 0x65c491448f832e) (w 0x12e60cb8966893f 0x1f1a26dc1970fa9 0x65c48544f7832e 0xe660cb83988a3f)))) (q (q (q (w 0x27f2295c1971081 0x65c45b453f832e 0x16660cb88048b1b 0x279a2e7c19713f1) (w 0x65c4be45d7832e 0x17b60cb8a688bc3 0x23e22ffc19711a9 0x65c0574649832e)) (q (w 0x19f60cb8968815f 0xc02340c1971521 0x65c5ae4301832e 0x1a5e0cb881c8d13) (w 0x212215fc197057d 0x65c58846c9832e 0x1cb60cb88be8e53 0x298a399c1971459))) (q (q (w 0x65c3584759832e 0x42e0cb810a8d63 0x168a3afc1970fad 0x65c0df45a3832e) (w 0x7f60cb81fc837f 0x25ea148c1970521 0x65c0d7476d832e 0x1dbe0cb8956835f)) (q (w 0x59a108c1970421 0x65c3084167832e 0x18360cb860c8c23 0x10420a2c1970289) (w 0x65c1374411832e 0x65e0cb827c84df 0xcec0568579063d 0x20412f8a0b0336))))))) (q (q (q (q (q (q (w 0x9f637585250086 0xaae15a82ab0bad 0x160a18fc36502c1 0x20da19dc6a701ce) (w 0x15e6122824103a6 0x26242c1c49f00ad 0x16c455e8a368baf 0x1aca3b9c4530bca)) (q (w 0x200a3b9c773044e 0x1db23bfc243048a 0x1b0a3c6c3ff123e 0x90452347b9947e) (w 0x3543bf47c78486 0x90411f87b881ab 0x1ad23dcc6a50eff 0x1ab41ff8a4d02c6))) (q (q (w 0x11c435a47d58ee6 0x3543b986ad0faa 0x6a44e0841c8ee7 0x1f563558245047e) (w 0x8fc3f347738ee6 0xbf435247d7848a 0x1dcc17e86ae8fdf 0x200e1ff871a8fef)) (q (w 0x1ad2402c3ff0c81 0x16943eb86ab0eba 0x1ab406a82150bce 0x8fc32e47d78af2) (w 0x10540b2465d8486 0x197435387d507fe 0x1cd435687d70d66 0x1dcc10a857901aa)))) (q (q (q (w 0x214a20ac7f70d4a 0xcac159859912d6 0xcec40287d48cbb 0x15e406a87350d5a) (w 0x1fdc35284150c9a 0x11ec3e340d5842a 0x90c11f85ea8677 0x10562bc86ac8487)) (q (w 0x21c41e888ef0d65 0x8fc2f485a70c66 0x1ab2122c6b5048a 0x1fbc23dc5791006) (w 0x91635782450d56 0x17ae15a873f0da5 0x90411f811d121d 0x34436746ab8c9a))) (q (q (w 0x8fc32686ab0bfe 0x8fe2f586a50482 0x1a3c11f81070271 0x8bc30b410781aa) (w 0xab424f834f0d66 0x27209cc9470aa6 0x8c16985f70d2e 0xaf41e587f505fe)) (q (w 0x33420083750d4a 0x1a3c41e88a10212 0x251c122810701aa 0x22ea011c1390656) (w 0xfac15e83751292 0x15444bb81030a66 0x1a3c4a381390046 0x41c195824501aa))))) (q (q (q (q (w 0xc0409986328047 0x4ea04ec0d50d1e 0x4242ff85ed079e 0xcac06a868f0aa2) (w 0x8ec04e8023020e 0x1a3a011c0d50d1e 0x90a04ec0d50476 0x41e01186a706fa)) (q (w 0x10e449e882714c1 0x11ec436871b0273 0x1dfc35686a50566 0x27432680230af2) (w 0x8e08386b3048a 0x24243f987291329 0x2302083c3ff10ba 0x246424f413b8876))) (q (q (w 0x193211fc4bb0a62 0x354347823b0676 0x8e01186a901ab 0x1ab4352871b0d51) (w 0x1e642bc877f0f8e 0x193401184030bca 0x25c433e4023813a 0x2aac0ad8633023a)) (q (w 0x27432683e30a1a 0x35435482b30046 0x105404e864d0f72 0x9a415482588047) (w 0x6541028916813b 0x6c410540d587fe 0xffc4a680d503be 0x1ec092815a81ab)))) (q (q (q (w 0x1aec48d88fa824b 0x8fe0fc823e8483 0x962121c32d0a7d 0xc842cc42458642) (w 0x1e0412c42d384b2 0xfae2aa835e8677 0x19e220ac4431299 0x40c45a4439908a)) (q (w 0x167442a876c88f7 0x1db4466453f87fe 0x216c387455184b2 0xf7e26e83de8aa7) (w 0xf7c2958a350aa5 0xdd40da832b0686 0x21ac3ce872709ca 0x23c413c83e1089e))) (q (q (w 0xd0e1ff8005000e 0x2934126866714a1 0xac4303818506d6 0x1f8423b87af0552) (w 0xffc3c0853f0aa2 0x125422843df8686 0xf861ff800b065e 0x113e10588f701a9)) (q (w 0x113c44481951631 0xc8c2a8824d05a2 0xd0c1f083ff0f56 0x9361918370832b) (w 0x652168c76d0aa2 0x21820cac2d108e6 0x3406a8b410396 0x3561ff87ed1112)))))) (q (q (q (q (q (w 0x12b410981510c89 0x11cc0ca80d5040a 0x1ebc4b7804f03c2 0x61402c805d03ae) (w 0xb443f0834307c2 0x70c430405987fe 0x1fb400684150382 0x118423981b307fe)) (q (w 0x13c15881d70f3a 0xffc16887e10fda 0x7da027c3df00b2 0x253410381b70326) (w 0xcbc1b582950962 0xd0c02c804f030a 0xf7c1ff82d10fc2 0x7ac0bd801a809f))) (q (q (w 0x17a43be8ac1010a 0x1f427c40598046 0x26ba02ec0230106 0xda41c4407d82da) (w 0x6445440838046 0x66c1bd80430242 0xc5c47d86eb0a4a 0x22cc51a40d58046)) (q (w 0x54616082588243 0x5ec0c08af90ced 0x49456184ea830b 0x1bc451c850d05f2) (w 0xedc46d41958046 0xac13c84e48367 0x894312402b8686 0x15c1ca873a836f)))) (q (q (q (w 0x75e099863e8387 0x2cc1e5887d0951 0x39c29240b38172 0x8a438340b98da2) (w 0x17bc38441e18c4a 0x17fc07980b503c2 0x1bb205ac33103ae 0x1b440eb80db168a)) (q (w 0x2820f0c69d016a 0xec0b7806f0372 0x9ec172844107fe 0x1b041408a210fe2) (w 0xefc14c800b000e 0x5be12d81d70662 0x5a40dcc16b0c7d 0x2d41df816f05ce))) (q (q (w 0x75c0f080ef0d3a 0x5be2f4856d0662 0x20dc1fa840b0e11 0x7de40d86fd163a) (w 0x19bc02e819d0ea5 0x7dc3608a2105ea 0x15b4143837902de 0x2c00385e91472)) (q (w 0xefc14c867f014a 0x2d436883bb0782 0x8c19881d70d3a 0x8c039830482df) (w 0x5c401d811a80e7 0x147c06080730c0a 0x28e428683790c7e 0xe641e0867f0de2))))) (q (q (q (q (w 0x5bc32d80e70cb6 0x75c1dd883103c2 0x1a7405a86d10662 0x28e2039c69d0db2) (w 0xf0438485ef16a2 0x8240eb83010776 0x1e22039c33100e6 0x28f456040b585c6)) (q (w 0x2c740ee416f90ce 0x67640d86fd0dea 0x1e940f0c67d0c7d 0x1bf20fbc1d70762) (w 0xbbc03781f70a16 0x6843ec42078762 0xefc03782e70856 0x17a43be83fd0dfa))) (q (q (w 0x84e03981d71036 0x84c39683c90e11 0x672109c1d70776 0xa64109807303ae) (w 0x1c220cec1d7077e 0xa6422c846909ea 0x81c35d83bd0966 0x17a42d98213061e)) (q (w 0x7fc0eb86fd163a 0x7dc40d420780e6 0x7de0eb82071562 0x51e3f581471085) (w 0x2f405b8aeb05f5 0x283425040bd963a 0x2f434e81ff03ee 0xc3c37e85e50b92)))) (q (q (q (w 0x9a40f040bd80e6 0xacc59888430806 0x1cc0eb800b017a 0xfdc37e4073833a) (w 0x196c039816e817b 0x5a403781a282df 0x19fc08780231582 0x5bc0778073014a)) (q (w 0x1ce0b7897503ae 0x1cc279823b02dd 0x45416b839880e7 0xeac0dc863f0182) (w 0x6dc38e823b01de 0x26e2087c23b0d3a 0x2d4c37e416f8046 0x1b7c39b804f0d82))) (q (q (w 0x676087865b00e6 0x221c3ca84211181 0x82411087090347 0x21fc44a41b981e2) (w 0x75e1cd89910516 0x25c01e8269168d 0x75c08a811702e2 0x6c40ce83ad0d82)) (q (w 0x2c11083d30006 0x3c4087865b0412 0x6e400380c10e12 0xf043e0403d80e6) (w 0xf601e863e812f 0x88208ac22f0e0d 0x4542f780b70346 0x82401e86250e12)))))))) (q (q (q (q (q (q (q (w 0xf405c869c807b 0x15aa05bc10f0cb6 0x15645618575024a 0x2e601183c309d6) (w 0xdc208ac03d0755 0x894312839501e6 0x1a7405b832f022a 0x8c27f403d807a)) (q (w 0x4560118502816f 0x162a08bc0230a09 0x8c2ad419d8046 0x6e6011866e8347) (w 0x92a0ebc0230ab9 0x8c27c41e18046 0x81e01184fc83ef 0x2762109c02307b9))) (q (q (w 0x8c1cb42298046 0x9ee0118a928497 0x2b0a140c0230f15 0x8c55a42878046) (w 0xa5601182cc8517 0x2022158c0231611 0x8c00d42cd8046 0xb4601183848037)) (q (w 0x1a4a16bc02308dd 0x8c07142e38046 0xb9e01189fe81c7 0x2b3a03ac02300e9) (w 0x8c27543018046 0xcbe01189d2860b 0x1b3a011c02304f9 0x80447f427d84b6)))) (q (q (q (w 0x14e02984fa8687 0x18b42f8862f02dd 0xdae52d815a86d3 0x1bc4560850d0a86) (w 0xda41e8866106f3 0x8ec43282ef00de 0xda602982b5077a 0x1e3c1be80e70cbd)) (q (w 0x57c1ae836309be 0x2a821c2c34104b6 0x100c4b78ac10a86 0x13ec03783690e72) (w 0x16521c4c2b50da6 0x1e8408c84d1043e 0x173c0af8161051e 0xda4002810d0682))) (q (q (w 0x2c3ff84fb0126 0xe741df83470712 0x1bba086c2b5077a 0x271c03780e70abe) (w 0x5d408682e8843f 0x13ec049808b07a2 0x28e2086c2b5077a 0x96c2fd86e10f1e)) (q (w 0x1bc10f82e90d0a 0xe241a084fb0116 0xef41a383c1061e 0xda415a83bf021a) (w 0x1e3c44989c682eb 0x1b8412c82d51472 0x5d4174825b04d2 0xd0427d808b00de))))) (q (q (q (q (w 0xf04187838906d2 0xad41df83bd068e 0x13ec049810d0cc2 0x16a42c083848117) (w 0x6a4174825b083a 0x1eca086c64b0cae 0x137c350878f0f22 0xba40a3825b02be)) (q (w 0xb543b7810d0682 0x24d44b783f50946 0xf04045805508ca 0x1ffc1df830f077a) (w 0x13ec04983890016 0x14c00282b506d2 0x14c5588b4280a7 0x1564f580530312))) (q (q (w 0xbda045c32b0775 0xcac2c2410d86ca 0x2cd44254147861e 0x9e44cc417588be) (w 0xa3e37d879b043f 0x51c0ba89490919 0x1b1c11d8661010a 0xa3c20782770ebe)) (q (w 0xad612d80370912 0x51c1b884dd0955 0x1b1c11d8661010a 0x100415a8109006e) (w 0x51e244828f081e 0x161c372815316bd 0xdd4378830f0656 0x1b1c0848703028e)))) (q (q (q (w 0xcac59a4147806e 0xdc3638375075a 0x54e084823b0cc2 0x281c23f89b10d19) (w 0x54c017810d0e1a 0x103c13b875f0212 0x51c01b8489051e 0x11cc4408274821b)) (q (w 0xa141648554828f 0x2d605a86ea82a7 0xc3213ac79d00d5 0x7dc2b9807100f6) (w 0xf0c1e2830503c2 0xf64134802083c3 0xa3e1ff87aa8043 0xb9a15aca6103bd))) (q (q (w 0x269437842d585ea 0x7fc34e42e984be 0xf04278866085ef 0xd962c684ca868f) (w 0xa6e0ad80810535 0xa6a1b4c0d30229 0x2e6292815b0172 0x146214dc1f70609)) (q (w 0xe0c0dc4385840e 0x14340928287032a 0xbf405c42878de2 0x161c28682f505f2) (w 0x32c12c40b98de2 0x8361c6820c8713 0x9621c6c2810315 0xabc33e439784da)))))) (q (q (q (q (q (w 0xd5628f8354855f 0xe6e1b9895b06e9 0x4de08081370485 0xfa121c37700ad) (w 0xfe04d809f038e 0x2bba04fc82504b1 0x1ef41b882590176 0x14ea079c0f30182)) (q (w 0x10141b941c7844a 0x2bf43b58a77072a 0x89430982fd0b7e 0x64433581890bc6) (w 0x178c0e3818f031a 0x24ec1b943b18476 0x2bf430983950ed6 0x16940e385e3044a))) (q (q (w 0x6340c781a90bce 0xec40b285910322 0x59611d85e30312 0x106415d842d1239) (w 0x11c40ec83f508ca 0x6360d481631666 0x2b5a0c7c76b0a79 0x19540c7844d0396)) (q (w 0xe6c1a885a28323 0x106c1b2825b0416 0x16940d4842d076e 0x1dac31141c78bce) (w 0x6340e385d9101e 0x150c112840f0322 0x1f242f385a51582 0x4140b481310476)))) (q (q (q (w 0x6360b2808d02da 0x10b4315876b0e1d 0x14b42ec83fa8323 0x1c6412d87250736) (w 0x6340c884190836 0x2b042f385430b4a 0x4c40d48225044e 0x2340b6810502d2)) (q (w 0xcc088418d82ca 0x1a4433180830c2a 0x1f2411d818d0d2a 0x5b408281690262) (w 0x2bea041c165011a 0x7e414e86c711de 0x248453580088223 0x1c0c17e888b0dfa))) (q (q (w 0x8ec1d781110d7e 0x7e43788587023a 0x5b40b481310f92 0x9e41ba830f011a) (w 0x108c3724111820a 0xdd419181111432 0x1f2448682790736 0x5b408281690262)) (q (w 0x7e44084111811a 0x268c0e987830df6 0x44435e86db0de6 0x5b40b4811d0262) (w 0x636082808d0f92 0x13c447784710ca9 0x27b4501419183f2 0x6445158403039e))))) (q (q (q (q (w 0xe6c02741918df6 0x8ec0c6819104f2 0x5a408e81310106 0x41404687c902da) (w 0x74027408d82ca 0x23434c890d0222 0x59408280830476 0x23623b87048107)) (q (w 0x41615d894f15dd 0x150c0828a031541 0x1ec420180b11582 0x4dc003823b0952) (w 0x244037812d02da 0x1632082c10100fa 0x6840a68a9b0366 0x4dc560854303d6))) (q (q (w 0x1f4037812d02da 0x41405883250202 0x1a40a440b18106 0x7c40d74069813e) (w 0x31c1cf885108fe 0x532062c0c1018a 0x314034c069069a 0x4041b8812d02da)) (q (w 0x1a60348370818b 0x3044e482251449 0x2c4062810f00d2 0x4b40b6823b020a) (w 0x20c080807d0122 0xfe149803e80d3 0x1f604d8a5f09cd 0x4bc11d80f90d95)))) (q (q (q (w 0xd9c01f408380d2 0x184044800502da 0x20a01fc12f01f2 0x224002816d00fa) (w 0xfc09780f900c2 0x10c125403f80d2 0x2b042a182fb14b6 0x1a600d8ac080c3)) (q (w 0x1f61b98a0906e9 0x20e29289030dd1 0x22638f82f5050d 0xa8a048c11d0dd9) (w 0x12c41b409b848e 0x29ac53940498092 0x19c401186da8163 0x8640fd84988047))) (q (q (w 0x482062c1a90cda 0xcbc48940c787fe 0x7540fb410187c6 0x10c16483ea820b) (w 0x28e42c082850032 0x1bc43c485250dd6 0x54a088c8fb0ce2 0x6405a8a390cd2)) (q (w 0xd7c29286eb0086 0x663c486f10b02 0xc12096c32712c9 0xf9414284af0a5e) (w 0x4be3788a390b02 0x6600c8a6d0f11 0xba209bca4f03ed 0x4fc03d815b0096))))))) (q (q (q (q (q (w 0x15fc16482f9114e 0x179c51c80e50e8a 0x56a025ca0b1582 0x143440b894513d2) (w 0x25e203dc6f10b0e 0x1cc2df414981ce 0xdf4345810082a7 0x37c072811682cb)) (q (w 0x4bc06a881705ce 0x5b42c38a4e82db 0x1ea437981270de2 0x63632b86770db6) (w 0xc1406f80e5026d 0x1c0434383170f82 0xdf44c787230cbe 0x40209bc06b06f6))) (q (q (w 0x1b7a0c8c6dd0cf6 0x2682080c67f0202 0xa240d181011532 0x16940c883f70a72) (w 0x64651c82c90bce 0x7b20d9c12f0db5 0x101a0e3c17d02f6 0x161c500816d13a2)) (q (w 0x17942e4872f0de2 0x39c06a41cb862e 0x17942e4872f0396 0xb3206ac341062e) (w 0xb3435041cb86fa 0x130c51d41d58d32 0x7b641b880e83b3 0x91e17e87b30d89)))) (q (q (q (w 0x9e61fd81170b41 0x652057c471015d 0x101a0cac6a107e2 0xf6c0fb4287810a) (w 0x49434d81b9053a 0xbe404486f10a1a 0xbd417081950786 0x56c0408525063a)) (q (w 0x6a044c6f10a1a 0xa1c3388ac1010a 0x163426787fc824b 0x5b4035863506ca) (w 0x34420380790cd2 0x5540a088130a4a 0x1dc20cac471081e 0x20fc06f89450e5e))) (q (q (w 0x1fc3ce806b062e 0x161c2e4806f00f2 0x1bc42f2871f080e 0x6542298293824e) (w 0xa044704195824a 0x101c28788830402 0x19a436286bf1582 0x226c4a242a3824a)) (q (w 0x1e64037879d00d6 0xaee09385e5080e 0x1a420cac1950546 0x178439c42a3844e) (w 0xb8602b8a3511ea 0x1aa18ec1250d8d 0xaec18e42438486 0x1f342034195832a))))) (q (q (q (w 0xc9608a88e08647 0x7e44cf888b0161 0x31c35f87550bf2 0x151a058c125032a) (w 0xd36101832f8502 0x1c7c20388ff01be 0x19a410a80b100d6 0x31c35f81550282)) (q (w 0x49457d8125032a 0x1e3444f886e8163 0x22520fec05703fa 0x25c035435193ee) (w 0xe6e44f8894812f 0x74c41b822d0f09 0xbbc14c863d0c86 0x1bc03c807f01be))) (q (q (w 0x41c03584070e3e 0xe7e0ca80b103fa 0xe7c44f83d304b1 0x7f404b839b04d2) (w 0x25e0ca80b1020e 0x2c638f80a90699 0x25c1cfc1550479 0xad21d7c31d012f)) (w 0x2c15b82971286 0x29787fe 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4206317045658006388775),(1,1117024664419754118),(4,98967590600839),(6,98967590600843),(7,9335174030109896728654),(8,1053922586415644778),(12,8486430102296956952598),(13,238046549368846),(14,119309226369078),(15,8596975459854200217740),(16,8892371088854870311078),(17,569518308734706944349917405206),(21,1058472920454586482),(22,119310837670039),(26,6752269527285920596103),(27,136903090692231),(28,517963988618002443),(30,1080944732324888602),(31,118208171581585),(32,126456119214201),(36,58830448975883),(37,34760417739564374206726175),(38,66498963579883554308522130),(39,1058472920454709362),(40,1040418382992457758),(41,14698537099),(42,8670960626971927199878),(43,127008090284239),(44,647199),(46,1751943688038268943),(47,74961407666921881160179847),(48,56627667623954),(50,8117346603139205382283),(51,53199119348145500932128904),(52,2281955342),(53,1753174),(54,1117019163707261062),(57,131956093378672),(58,238046549368849),(59,166031557738513),(61,19109802600157536914418208046552596486),(62,968387732626915470),(65,7969961764346052993050),(68,7343089005991124888657805323788314),(69,990912328974418034),(70,9335174026811630264434),(72,986336702744453142),(74,8523418197380618772594),(75,76473708761180373657542687),(77,12175256455500754657290),(78,8671010162719537586375),(79,968390482211733654),(81,8892109854235006476424),(87,1139543212648358045),(88,34457743409660766323990543),(89,69521315270104604231188594),(90,396364601266266134),(91,1787947744971800582),(92,34759974977156613325185050),(94,8855491060922825105507),(95,76473745654662473360932978),(97,10552672637125332762711),(98,886458763679773548575596142614),(99,76473450479741743960539250),(102,968389382498607239),(103,136350046289950),(106,539806541374907995385489899551),(109,8855256894083166822423),(112,1396163716931960851),(113,43434400563231),(118,856725237389638850569405431838),(121,4462664967887481000125215976611985),(123,1121525515335147634),(126,968386083359498375),(127,9187518998982964994201),(128,72543592475269423551930399),(130,14352048798147941646342),(131,9335137998015349317746),(133,75263639076759851607670918),(134,76171514199756065341497458),(135,131952066846832),(136,8043298378478862458902),(137,1121528813870399654),(138,1823976541990764550),(139,1841990940500246534),(144,9335137998015014060238),(146,14630379551),(149,9187564043226314358990),(150,1121520566727778418),(151,4243210554148874018894),(155,7018421899527984078438873261039705),(156,75264524660124915628327026),(157,1139547611097522290),(158,8855234387633123737736),(159,284752506234715910803514540038),(160,981897979068268571),(161,139104932700274),(162,995412626375909526),(163,132506923425997),(164,11437499287489516716063),(165,74962256302719860588355732),(167,1062978720179241074),(168,14228717645),(169,1080984316354281584),(172,986406528108871734),(173,157232243359758),(174,157232243326990),(175,1049465171377447046),(176,1035947225669755014),(177,139104395567159),(178,9297704011932552060959),(179,75264155662188648540119154),(182,2332729671694228797331117218938890),(183,2281955345),(186,76170960693776288250585102),(188,80273610948643),(193,91819019944070),(194,1612415116274950179),(195,98416089710726),(196,124804368777350),(197,27112308770),(198,579425459663677857937589198926),(199,9187559540175704539160),(200,4868357726705708258749708734488607),(202,74962293187201905243938847),(203,9335174030111171895410),(205,47834259308566),(206,418884249006473288),(207,194621209362531),(209,222656742391880),(214,10847144912192706764806),(215,9187564043223227007144),(217,69521277926227353057026126),(219,131951596798007),(220,213310893555784),(221,196819494387753),(222,891425031574052344718489616454),(223,9187564045424532250829),(225,72544072590571531473723507),(226,9187559539076192723097),(227,20267163662),(228,127006882013353),(229,544998234658758743),(230,8892371075658583056529),(234,74961887138098727153762358),(235,224306009833544),(236,1139543212647948402),(237,139104396075234),(238,517972787932512298),(239,1058470170803470504),(240,2271860159962013048732082250047494),(241,8523413693780991590568),(242,50031470305305),(246,9150639002934877700138),(251,1751918947952836614),(252,995415378846400626),(254,76473450461720198424158322),(257,1378164161762451474),(258,100617462112370),(259,1769933346462318598),(260,100617327632498),(261,100067639189650),(262,136903627808882),(263,972895730502393991),(264,1121514518407086194),(265,2332739578539273610330769466179618),(269,1085497268340605066),(271,1044962121572868231),(276,1841990941372801030),(283,916185041101089603360561643547),(287,76473745654661374050680946),(288,75259875432023019672190998),(289,127007485272150),(290,986406530055766216),(291,12987624833856393936983),(293,56627466223626),(294,972895731307430002),(296,118210990121095),(298,9335169526511544615112),(299,1139531116678127770),(300,14228750536),(305,12027664488512367419398),(306,12027736546106405347334),(311,9335137998015349612658),(312,1139537164394782822),(314,127007485706326),(315,9187514494833447780466),(316,34458297014635613919461382),(317,11142013585398666772486),(318,896259761522335766),(320,1823976542863245327),(323,6107553823),(324,1612345298024849481),(325,1751918948825391110),(327,8671010161618347769970),(328,9335174019114646208626),(329,69823103552763587965075487),(330,490950639741468744),(331,4766938251050645703121184612245618),(333,28110882937739409526702086),(335,8634067138824709456076),(337,113261912465486),(338,12175328513094859710474),(341,75263639108311990523805835),(343,8080597252170094690443),(344,1824007879146037254),(349,1040445321094324255),(351,75264266383184937822576844),(353,1486237360290619402),(355,32946549349753918035607562),(358,544998234658758744),(360,224306345377817),(361,9335038907826619105480),(362,224306345467983),(363,33853944821344630030352390),(364,1135039612953886861),(368,9335137998015349579983),(369,2029322010786923626502),(370,1504245711217672206),(371,224306345467980),(372,463918595677175822),(373,136905372827849),(374,113813011087375),(379,1080963973845483571),(381,344102),(384,180162678873088006),(386,213311497658440),(388,8043748803868984664179),(392,225331384349017657608356577286),(397,58830784749582),(398,138553096519711),(399,1035947225468428422),(401,1040449725314850847),(402,544954247817543686),(403,120410819158130),(404,117112149532786),(405,120410953375858),(407,1382623779380936719),(408,120410684416114),(410,963886882650996851),(411,981901281160478835),(413,9335070433024010682482),(415,13726043988680449474610),(416,14362787926),(417,63229099458579),(418,1085496717980836020),(419,129752976039966),(420,1103501769634365555),(422,34456378337079166884790287),(423,119311441690777),(424,1053963823470993606),(425,981884784928538638),(426,71032472544650382047158386),(427,9335020892325443477618),(429,118211393167499),(430,1540279456911474758),(431,1540279456911474710),(432,1540279456911376406),(433,1540278906820018198),(434,1139543210299138205),(436,122404993754203550075928582),(437,166045449183246),(438,1396146124410241031),(444,253966),(448,136904701575369),(450,212942008510136900825406062598),(452,918844285683703957),(453,1053963273782313099),(454,180162678873014287),(455,968391028141899890),(459,1040449725651321031),(460,136903761952921),(461,76473450475232097019224262),(462,139103053766856),(463,1490975),(468,12765664863547799822410),(469,136355549462640),(470,5301854234),(471,74962293187201911350845471),(473,1067473522573025395),(474,136904768684149),(485,1017933926738837618),(489,139102516387954),(491,1777756),(493,50032745373715),(498,12618090910408166268998),(499,9335169526511543910515),(500,157236269932561),(502,74962293200719308108980422),(503,5301854230),(505,23623073880),(508,194620672491619),(509,194621209395299),(510,15705333875),(511,129208120270962),(512,15705358563),(513,15436898419),(515,6107160590),(516,9335169526511208865992),(517,1139547610090717298),(518,1139547611097399374),(520,1017933926738870386),(521,9335169526511544582259),(531,1139547061341700301),(532,8634112154473641828406),(537,129206509101195),(538,931039717331005828323848421448),(539,13577344132335170011170),(540,76473745587107379774406770),(547,157232243359761),(548,132504641413265),(549,1117025214175707245),(563,8486322015906839584791),(573,8523382168583600005267),(575,1121528812594897041),(577,1139547611030438069),(578,9298280541963685781725),(579,1135039063399170220),(583,9335174027361318961352),(584,138552289779738),(585,9187564045973415370897),(587,62567150450249943745183770),(591,136903762043084),(593,134705409843314),(594,134705409581170),(595,15054209561987537190931),(596,8486470661086043594866),(597,134155586912370),(598,134155586650226),(600,124258908258418),(603,1139531116342124698),(604,1139547609688015048),(605,139104933027954),(606,136905641074802),(607,136905640812658),(608,139104664330354),(609,139104664068210),(610,8560329700476840386743),(614,1139547061341233267),(618,8634067138824910782578),(620,138553163210899),(621,1139543212648243404),(626,1058472919313989746),(628,8597218685024632193230),(635,9335174018015335997554),(640,26038566946),(643,27447853090),(644,3449143),(646,3514655),(647,3547451),(648,413),(649,3186959),(650,3318031),(651,3186967),(653,972895727683526770),(655,121510733349021),(657,157236270325791),(658,2080587798),(659,26374111266),(660,26642546722),(662,3187043),(664,139104932790386),(665,1017933924591100018),(670,131955221004312),(672,16644489372),(673,3547439),(674,513440047757066258),(676,132506587553926),(677,3547447),(678,3416379),(679,75264229273503114548084790),(683,3219805),(690,3187019),(692,3318091),(694,3481935),(695,3514703),(696,569518312461471699435135221875),(701,1058472916629209118),(702,1139547059999432824),(704,3514711),(705,1121523315238363340),(707,3514715),(708,711649014735487006),(710,139103053611165),(712,1035908187906162790),(715,3514721),(716,1139531116342493384),(718,986407080079573106),(721,1139543211104600221),(722,3449191),(723,3481959),(727,113812943659143),(728,3416427),(729,3481963),(730,1042381785096107204932450713634),(733,9298240006262598221958),(735,1080944184179867760),(737,1062974317032202355),(738,972895730904850567),(740,3416435),(741,3449203),(742,1116972981198831736),(745,1288077325875011610),(747,1121528813870309583),(748,166033437286455),(749,8634058125027981770890),(750,1121528813870399670),(751,1040449725517127830),(753,819735405792378934),(754,416),(755,420),(756,424),(759,1139547609016713330),(765,9298280541963685626060),(767,986406526230118514),(768,1121523316043743431),(774,1139547609352470709),(776,9187564043225642893426),(781,13430860050305494302762),(783,1139531115805270173),(787,1121528263040491673),(795,69521389070625237620080840),(796,136355549659191),(800,1040455773166624950),(804,139104932307058),(808,11142378412154198245410),(810,136355549659318),(814,9335110967620418527346),(818,6912663566),(821,927821796849270862),(822,13208332681419566997559),(825,981864992377716826),(826,75264524660099074420359198),(832,9335169526511208923336),(833,824242854582894678),(834,1035948325181448397),(836,76472638732920062094139546),(838,138550546104488),(847,1139547059999432759),(856,1139547610493321415),(859,16913400014),(861,63779392602162),(865,1504245711217672223),(868,1139547608613855346),(869,16644489368),(870,10552591572335260942367),(874,1080990366620844071),(875,199018785882147),(876,136355548889143),(883,136354073067610),(885,2080555022),(886,986372986695770134),(888,428),(891,1121516168143847539),(895,58829979246606),(901,1121528813870030962),(902,1121511768218574962),(904,986407080079966322),(905,3355787290),(906,136355549659256),(907,9335174030107010637969),(908,196819561537571),(909,129207784661199),(911,6107160598),(912,157236269932566),(913,10552654622726823018518),(914,26038689826),(915,1058473471284658290),(917,13872496542763753201752),(919,203417369329699),(920,131951999713310),(921,9335174030111171772494),(922,343),(925,74962256293718162583183475),(926,513440047757066263),(927,13892804747),(928,1139539912234213546),(929,129206509478030),(930,3547423),(931,118211392708743),(932,517973337956999210),(933,490950638600257570),(934,166033168457770),(935,136349106503793),(936,9335038907277064642675),(937,827016490278240978391219650574),(939,16913399887),(940,98967590600871),(941,13892116495),(942,9335174026812368273522),(943,9187446939189165613191),(944,98416425255046),(945,20267753486),(946,23091824771086),(947,139104596893867),(948,139104396075240),(950,1058472920589369458),(951,1058466323519627468),(954,414381199403401242),(955,138548264124550),(956,1139531116141191322),(957,1139544860774793372),(960,1139534964968824946),(962,445878354550276102),(963,8892312527214696603738),(964,48384350666774),(966,8892389116448593272946),(967,1117010367546597430),(969,986407080079843475),(970,1139547610090455154),(971,124259109585010),(972,3416411),(974,127008023109774),(975,118211393167502),(977,139104395944141),(979,1117025214578606280),(982,8633787858466026315806),(984,8486470663288824971398),(985,193522167414871),(986,8523377665534265466995),(987,75264155639667351533183090),(989,972895731307700371),(991,16174620839),(992,50583642497055),(993,579422437386274564424498511987),(994,614091105273031192835504939157),(996,118211392684167),(997,64987400504012844940984455),(998,127008023109647),(999,1035947773277192231),(1000,1135039612953886924),(1001,8117553798412569755763),(1004,166033436753934),(1005,136355146186807),(1006,16644243511),(1007,1139532216458133582),(1009,13356582241024900415530),(1010,116010692018355),(1011,1612345298024710199),(1012,129207784136843),(1013,129207314800782),(1016,16107815056),(1020,139102985822317),(1021,1040455773166624934),(1022,1139544862318485724),(1024,1040455772025569414),(1025,1058472920723611762),(1026,8671010164368804855922),(1027,118211393175753),(1029,111834973357709642949214290),(1030,7969714102104837243027),(1031,136355146809450),(1033,132506990731465),(1034,16980222093),(1035,6107537434),(1036,12987624852554333225052),(1037,1058466323049865370),(1039,972895730905194646),(1040,972895729294139506),(1041,113812943544455),(1042,118211594494102),(1043,136903694655602),(1046,113261912653878),(1047,139104932815061),(1048,120410617782426),(1049,9187519000082476769395),(1050,16711876713),(1051,58830449360938),(1052,7563957791726800871560),(1053,8855419053359652659227),(1055,517964540790104090),(1057,129207314800838),(1058,124259378307186),(1059,50033617788953),(1062,1288149354020069398),(1064,136905372786864),(1066,1139539913509396685),(1067,1139539913509298381),(1068,131955221053470),(1069,16912924793),(1070,1085494518957400233),(1071,9187460451637516640371),(1073,74962293205176722878677106),(1075,1080977170870697999),(1076,13893189767),(1078,1035947225669820618),(1080,13208413754460270772294),(1081,136904701575337),(1082,1121523315976364201),(1083,1121520564311597170),(1084,8560329705974331457736),(1085,1040455772629557383),(1089,1414189112973738015),(1090,1058472370632253645),(1093,139102986346610),(1094,972895730905047175),(1095,8707921672962785788108),(1097,136905372827879),(1099,1058470171139219594),(1101,13892698187),(1102,544998230698909714),(1104,1040449725516931207),(1105,139102986608851),(1106,9298240006267967611082),(1107,12618036865563303231567),(1110,20267221033),(1111,66498742309027761852973196),(1112,109412029908202684592807978),(1116,139104932954226),(1118,504463086749810722),(1120,139104932921458),(1122,1085494518957662409),(1123,1121523315976626377),(1125,136905372786861),(1127,1040455773166428295),(1129,1049459124130234482),(1131,1044962120432017577),(1132,972895730301067417),(1134,1139534962821079154),(1135,76473450488742895968469198),(1137,1085496717980950733),(1138,200118431744043),(1139,1360143166183129122),(1140,8892371093253520957623),(1142,127008761258150),(1143,139104932823154),(1145,287),(1149,517963990832963606),(1151,7181058074),(1152,1135039612953878729),(1154,1666466566462398514),(1155,120960977158219),(1156,9335110974215340597362),(1160,1139547611097555175),(1162,1666395641519685651),(1163,1044962122311057576),(1164,1139544862318362829),(1167,1085496717980852429),(1168,8892109854235006476430),(1170,1121523315976560841),(1171,1040450275608289415),(1172,8560329705974532849870),(1173,136905372786904),(1174,136905372664009),(1175,139103993299117),(1176,8338910223695174844530),(1177,109411919227735492549476386),(1179,139104932921525),(1180,876582),(1182,136905372663977),(1183,7969754636150751019153),(1184,108208195993507317894889510),(1186,12765664862997775466522),(1187,990912328974811250),(1188,130306826453197),(1189,1139547610694393970),(1190,1058473471284396146),(1192,129206509478086),(1193,16712007797),(1194,1044962122311327951),(1196,8117553798412234236019),(1197,981904029939548275),(1198,1288077325875011598),(1199,139104932790485),(1200,932356186828841099),(1202,1121520566325100658),(1206,986362543550120025),(1207,129207784562827),(1208,127007486197961),(1209,1058472920723677391),(1216,129206508961931),(1217,70730646877534465519370282),(1218,69521277926230652866912298),(1219,1135039612953886923),(1221,75264635318065312367788238),(1222,75264635367604908268863694),(1223,1117012560395837527),(1225,136355147202615),(1226,139104396075184),(1227,75264524642109967228846280),(1229,70729761325728686972256298),(1230,109416420787265219813277726),(1231,139104395952301),(1232,108203325485551235583762470),(1233,63229099696154),(1235,97867676237974),(1237,113812943519879),(1240,1121528814138663081),(1242,9335137988668561154249),(1243,139104932790453),(1245,9335174030110165246157),(1246,896305162691914260501747810338),(1252,131955221250102),(1253,6715331001493094449206),(1255,100065222451254),(1258,9150404803113427607606),(1262,139104932765853),(1263,819754099772031030),(1268,262466865186225991416331493382),(1269,120960977551507),(1272,139102986313901),(1274,131956832059494),(1277,127007485845639),(1280,981884777949028379),(1281,129207784521866),(1283,16913121424),(1287,810742502202261534),(1288,8117553796209922244754),(1289,8523413693231168536710),(1292,131956026753114),(1293,1117012564556595289),(1294,56630150881291),(1295,8855405529915917942896),(1297,1080983764852793371),(1301,63225609928730),(1303,1657391190910009447),(1304,8892141388778314014750),(1305,9335174030106943537182),(1306,139104396075228),(1308,753752),(1312,1139544861982810317),(1313,199018853261410),(1316,12765664862997775466527),(1318,129758144512172),(1322,1116991675178483832),(1323,13355924648408021327914),(1324,129207314800775),(1325,20267098126),(1327,128103306305670),(1328,124806650757288),(1333,132506654679185),(1335,1053941280395296874),(1337,927840490828922958),(1338,1288149350664626190),(1345,128655074705451),(1349,1117019163639873575),(1354,13578443010644114210892),(1358,139104597270685),(1362,1139542661952921712),(1364,127007485730951),(1365,129207314800655),(1367,11142292817372193816610),(1371,136905574195431),(1372,9335133485617682530416),(1376,432),(1378,139102986346675),(1382,767614100285683726121861111835),(1385,916111901088998416892740042786),(1386,916111901088998416893075669026),(1390,544995485409706018),(1391,13577348635934663172130),(1392,15200662114421103714338),(1400,6678442016945168629896),(1401,8117382631936224346265),(1402,136355146301483),(1405,136353267761230),(1406,1116992775227015336),(1407,139104060399773),(1408,1080962878159519856),(1409,13651108582384393183287),(1410,8043185786288417079336),(1413,1139547611097522381),(1422,131957099724843),(1423,1288168046524088334),(1434,138553095086107),(1437,1022435325195247754),(1438,16913350699),(1447,1360215740929785870),(1456,129206508986507)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2400002 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x964134843d0e4d 0xa5c43182090f2e 0x21ec48f876d00ae 0xd3214bc3ff10ba) (w 0x49c34588ff07b6 0x1bfc03782ef0532 0xebc14b8703042a 0x25e1cf8195012e)) (q (w 0x1b743fd81a11271 0x5120cac2e107fa 0x187412c809901e2 0x8bc4a882f1146a) (w 0x204c20f8aa90ce6 0x1da44ca83e716c2 0x104c04cc4710dc6 0x68403787d881e3))) (q (q (w 0xf1a0a2c42b05e2 0xbec0d685350aae 0xa5e0e98215045a 0x96c1ae82b58626) (w 0x44416480e5028a 0x16042c381371472 0x2b0437885430e8a 0x1ac07883fd0dba)) (q (w 0x1b8c2078155032a 0x3c609280970d72 0xd74072833d052d 0xb241cd825b06c2) (w 0x16044c78a390782 0x41c03586dd0de2 0x1b8c20780f103fa 0x1b9409280970d72)))) (q (q (q (w 0xf6a04bc39f012e 0x1594078c1d3054a 0x5b428088e7070a 0x1fc117822d0a86) (w 0x1c7c560881700f2 0xa1c33486c500d2 0x28640938215081e 0xd2c0264107812e)) (q (w 0xdc43da80f3066e 0x25c1d5404d82e2 0x49657d82fd01e7 0x55c0344107820e) (w 0x1e740b6806a832b 0xa520b6c06f00f2 0x171c1f984370786 0x7f600d83070b36))) (q (q (w 0xb74207816d080d 0x5fc473416d824e 0x150c14988ff03a6 0x85416e840f1582) (w 0x15c0354293824e 0x41a14ac37706fa 0xce404e42938526 0xbbc58286dd013b)) (q (w 0xc0c18381d305e2 0x1a4037822d11ce 0x41c2078ac10a86 0x1b7c3718671042a) (w 0x352149c293012e 0x41c16e840f0646 0x35614986e70526 0x1c7c03780e704e9))))) (q (q (q (q (w 0xeb43604107880e 0xa4e04b82759446 0x68e0c583c30345 0xa0214bc2870d89) (w 0x62c557856901e2 0x205c2a18079045a 0x19a40a084071582 0x103c0aa829705fa)) (q (w 0xa4c0928a19042a 0x25bc2df40f1812e 0xf601e83ff10f6 0x1bf447f80b10dfd) (w 0x85433f8a23007a 0x205c2db88e4807b 0x1a1c21b88e703ee 0x14442e08ac10a86))) (q (q (w 0xc440be82388163 0xdf418384970a8a 0x496560850f102e 0x1ac06f80b1045a) (w 0x1fc03c80d1009e 0x49c203871f00de 0x2058c215081e 0x2bd444182fb115a)) (q (w 0x1c0456085430a1e 0x492000c215081e 0x1bc3ce806b01be 0x1fc03c871f045a) (w 0x2c4093800106f2 0x85406a8097007a 0x19ec1c6400181e2 0x2c1201ec54511fe)))) (q (q (q (w 0xc1c17882ef013a 0xde4116806f0606 0x239a04ec6df0dc6 0x2b042a180b183a6) (w 0x274092c6dd01ab 0x19c40788215081e 0x3cc000c0970002 0x27608386a0812f)) (q (w 0xf0c183850703ad 0x8b433187c1102e 0xc8c0358127044e 0x40788097013a) (w 0x52a000c0010dce 0xffc4a688ed0712 0x11e40a740978eda 0x6c40f38759039e))) (q (q (w 0x1b1204ec9090342 0xe7427840f180b2 0x296a079c4711026 0x1b1a083cac10a86) (w 0x1244083814b810a 0x3ce00080f3020f 0x24520a7c3ad0d89 0x75c29280ab096a)) (q (w 0x1404283828b03ee 0xc1c03f80790b92 0x1a42f2822d0606 0x1b0433486c50157) (w 0x3ce07981b180b2 0x1494040822905a9 0x1b1a040c6eb016a 0x234a05ac00104de)))))) (q (q (q (q (q (w 0x8743b0894d0fd2 0xffc027802b0796 0x5c404e80968057 0x18d42a188550c32) (w 0x1fc456086c7045e 0x2d400086c507fe 0x1b1415180f300b2 0x11c410d404f80b2)) (q (w 0xde204bc0530566 0x13e000804f1556 0x2761bc80850c69 0x18d405ac2fd0c7d) (w 0x1c0404287d881e7 0x164c2a187b30d8a 0x1ac0d085111582 0x13c1fe88c511da))) (q (q (w 0x20641c988d88437 0x91c383421d84da 0x164c10e806b0f66 0x147c10d86550a22) (w 0x86e1e08001013a 0x228c3e188c504b1 0xff400087a3053e 0x87610d8645009e)) (q (w 0x1d6400483211425 0x1f0a004c36504b2 0xa7c004824f118a 0x261fe87a3133e) (w 0x4d41dd82af0489 0x8740048106848b 0x410d83fd10ba 0x16457d4009809e)))) (q (q (q (w 0x2ac36040098012 0x86e02c80ab8cd2 0x1f8a004c0090361 0x9a41ce89eb0532) (w 0x150c3808af5028a 0xff443d85cd1582 0x17942d8870f00a6 0x78a10ec04f0002)) (q (w 0xb8a0f1c955087e 0x257409180170446 0x78c03581490ba6 0x1bc42f3850d0a12) (w 0xff4343821d0d42 0x14dc0d641e3809e 0x6b603f828104f6 0x14c3fd847b0305))) (q (q (w 0x6b41bc418390f6 0x87600880a5035b 0x2b042a1840f0cf6 0x8b41fe887b042a) (w 0xd7407282b4848f 0x91c0a2825b0f12 0x14c1fe83a1081e 0x1bc42c08ac10a86)) (q (w 0x6b611681ac828b 0xdf43d982c90289 0x1ac0f185110b26 0x13c1fe80090306) (w 0x89c00e41458002 0xa0c21a424780ae 0x2bf425985ad06ca 0x133427785270c62))))) (q (q (q (q (w 0x29ac11686630912 0x103c03a85f5049f 0x164c3d983c11582 0x89c33185110baa) (w 0x1a8c123806b06fa 0x240f18145044e 0x1a1c57a88e680eb 0x96c189835c828b)) (q (w 0xc0c18382f1033a 0x14442c987b306fa 0x1bc0f1c6f10b02 0x21ec0a9814506f2) (w 0x14c1d0840f042a 0x2b042a1806b0002 0xff400480750e76 0x9941b14145809e))) (q (q (w 0x1bb42b1830f06f6 0x5c08e8229096e 0x39c0a485d312ba 0x1a1c35086430e1e) (w 0x142437885810a1a 0xe840f142478bce 0x78c037806883c7 0x91c11386630d3a)) (q (w 0x1d439d806b028a 0x13c1fe8001081e 0x241a004c00905ba 0x2bd4321845b07a2) (w 0xeb42f2811d0b62 0x1b1438083f50e1e 0x267a03ac001009e 0x237452a864307a2)))) (q (q (q (w 0x2403a885d0e1e 0x177a03ac7150002 0x14c19581831676 0x60e0378378828b) (w 0x2bd441b829905de 0x78e027870107ea 0x14c299887b0b99 0x24000807503c6)) (q (w 0x74c3284075873e 0x2b0433486bf0a86 0x1d4027840f00b2 0x8720f1c39f042a) (w 0x19ec0b786031552 0x150c10a8053081e 0x244292421d9582 0x71c0ab88fe8123))) (q (q (w 0x8b410e81ad02fe 0x2b042a18215081e 0x13c1be809101be 0x78c000814500d6) (w 0x6b2000c00900ea 0x2656085430cf6 0x2bf2027c17b03cd 0x13c4277847d0986)) (q (w 0x6000839e80eb 0x13bc31884c10b45 0x5fe113870e828b 0x6b6378850d0d99) (w 0x2ee03680bb0ae1 0x83c1a4863709dd 0x78e1b880bb000e 0x260a05dc0bb0f61))))))) (q (q (q (q (q (q (w 0x74c3d38469130a 0x2ec003895b104a 0x6b442680d103c6 0x100c09086f10a1a) (w 0x64390898e8177 0x66378850d02aa 0x1e4142872f0535 0x160420383e5062e)) (q (w 0x28e42f385cb0de2 0x1b6c02586b8835b 0x55409b81ad0ce2 0x39437885870a1a) (w 0x4035801901be 0x2ec00084030242 0x280404440198002 0x16c400c86950d22))) (q (q (w 0x48437885e50b0e 0x104a00cc0010806 0x1d22025c0010806 0x1af40e983f71016) (w 0x179c2e580590d7e 0x2741e8829f061e 0x400c87a30096 0x161c09380888033)) (q (w 0x21418d40898de2 0x85404486db0dba 0x17942d8821515f6 0xfdc37c40898002) (w 0xc3c25082270fb6 0x1a7c2f385cb053e 0x12c04487a303fe 0xb4a00cc0010032)))) (q (q (q (w 0xf6c16b4089900e 0x101c00a883708aa 0x1bc2d8889b0e3e 0xfdc04ec5e5102e) (w 0x1be43808127080e 0x2ee24480010dc6 0x144d584090bb5 0x2ec020818303c7)) (q (w 0x60e02580190002 0x1a6c214809d06a5 0x5540c186951402 0x12c00c84890002) (w 0x143c0ff8882813b 0x89c05d41839582 0x27604e804b0032 0x2ee3808af5106d))) (q (q (w 0x83e08e857d0779 0x159c12d809b0379 0x7dc05b82f30b56 0x39406f806f008e) (w 0x1ac107852502b6 0xb7424482990112 0x1bc428686870742 0xfdc05d85e70b4a)) (q (w 0x1e8c00086f90e02 0x32c01a8a6e8137 0xc3c508836502e2 0x8bc23e835d0c46) (w 0xe743d3825b06fa 0x208c178868100d6 0x5bc3018747011e 0x1a6c33d8041000e))))) (q (q (q (q (w 0x2de378858102aa 0x104009822f0709 0xc3c11b40bb86b2 0x2ec00e842906de) (w 0xbc4037815d01a2 0x48c08f82570d12 0x172c378850d023a 0x10205dc6d70bce)) (q (w 0x2bfc318415d8f92 0x574214845508d2 0x143405d815b00de 0x41422c40bb8de2) (w 0x39406f88bd0a02 0x1ecc1648091045a 0x1b5c05d806b06fa 0x2dc28885930912))) (q (q (w 0x27ac02085e28177 0x1ac3d983c110d2 0x1e8c05d82990112 0x89c288859300a6) (w 0x26c00085e50b62 0x6600c804b013a 0x2aa025c1551075 0x64078804b075a)) (q (w 0x22606f807a8097 0x1c9204dc7c90005 0x28ac06e804503ee 0x224035809b0d42) (w 0x49c203801500de 0x55434386e30e46 0x22616e86f10a1a 0x12d414c8a490339)))) (q (q (q (w 0x6cc3958869060e 0xdf43d982c90202 0x164c020830900d6 0x1bc42c385110baa) (w 0x2b74517409b85ba 0x1a54500869d102e 0x14442e086990cc6 0x22404d82270002)) (q (w 0xb144f440898002 0x5441f8a4901be 0x64044804a8137 0x2aac0ad408988a6) (w 0x143438a82b3041e 0x64044821b0de2 0x404484030e36 0x6b40c886e28113))) (q (q (w 0x63409b811101be 0xc009830900d6 0x55437885870a1a 0xb7400080190112) (w 0x60c350409d8096 0x21c2055c6e30e02 0x1a6421483530eb6 0xeac2f385a502aa)) (q (w 0x224025809d0156 0x2ac11380190002 0x6c2025c089013a 0x6ec163409d8032) (w 0xfdc41b845700f2 0x1be43808af500d2 0x2ae2f385a50d0e 0x1bd437e8b1d1379)))))) (q (q (q (q (q (w 0x2ee2f285b10cfe 0x2c637986770161 0x7dc47282010e25 0x141c28085bd0516) (w 0x2c42178a2f0e32 0xde4181822d00f2 0xc00980ab0176 0x169428885c1042a)) (q (w 0x16c456085430bce 0xb741d080010bca 0x1bc3e4806a8157 0x4cc0ad85d30b9a) (w 0x128418783bb023a 0x190c1fb81ff07a2 0x143437c87010d42 0x14c2f385cb0de2))) (q (q (w 0x37611386988177 0x69441b8079058d 0x26845418069145e 0xb742e0869b0852) (w 0x37421787190a22 0x89c00085e70b4a 0x27405580bb0756 0xe8400080190112)) (q (w 0x12e08380198096 0x1bc035815d10b5 0x5543728b1f02ca 0x1c3c38d86f10a1a) (w 0x12c00c80010806 0x16443486c68097 0x10459e88370532 0x216c37d870307ee)))) (q (q (q (w 0x400c804b0e1e 0x12e12582fa8033 0x174419f82310c35 0x179c2e585070b7a) (w 0x5402381148113 0x8c4292815b106e 0x174419f82010466 0x1bc428685070316)) (q (w 0x10204ec5e70b96 0x1e1c4ca40ab911a 0x19c40ec816f0bfa 0x5bc04785fc8177) (w 0x1b8c338804103c6 0x55405d80590282 0x49c37182271402 0xe3c1288150811f))) (q (q (w 0x286c03586830372 0xb341be8383070e 0x4c145808f0dbe 0x19c459a8041000a) (w 0x1b8c36d82271402 0x1600c8001024e 0x5bc30484490d01 0x222c4cf8a550d0e)) (q (w 0x2bd4030401387a2 0x47c17e86c50566 0x12dc19380130e0e 0x1be4387820f0c86) (w 0xd7c0354013823a 0xeec0458157061e 0x25b41f983c106d6 0x14442c9811d0082))))) (q (q (q (q (w 0x150c37885810a1a 0x89c0ac408f9582 0x8b433183008177 0xdf437680e701ca) (w 0x47404780bb00d6 0x1400980190002 0x2aa002c0010032 0x1aa009c2cd06ee)) (q (w 0x1e7c12c408f8396 0x1b439f88628157 0x51c26d8821111a 0xfb4133868080db) (w 0x53c03684010f02 0x2954065803480db 0x267c0b8827f04b2 0xc1432182831116))) (q (q (w 0x109c17887c10782 0x1b14304862903ee 0x36406f806f00f2 0x101c1d6816f002a) (w 0x1a1c036806b0a4a 0x1d1c3a7406d8dc6 0x1b407880030e0e 0x9ec1fd81ba8197)) (q (w 0x1e4140859f0496 0x179c2d2868708a6 0x1c4a078cac10a86 0x1c0449881d303f6) (w 0x1be400380f10802 0x37c3718407002a 0x32c001806b0a4a 0x1d0c12c406d80da)))) (q (q (q (w 0x32e068807d04ce 0x1b140658af50e99 0x18a4035835701c6 0x150c073806f0c86) (w 0x2b04292840703ca 0x1c3c371806d0d42 0x6400086870df2 0x7e451a406d800a)) (q (w 0x1e4054804a8197 0x1afc0ad81d311fe 0x14941d6850d0d7a 0xa240f040e38de2) (w 0x1ae4334815b0f82 0x169407280df0d7a 0x179c29283ad0a1a 0x32c1fa806b0de2))) (q (q (w 0x32e24480e30242 0x1da4178828d0f4d 0x40603780f188e2 0x1bc08081e30081) (w 0x32c378850d02b6 0x32e0008019073e 0x2b7a038c0710649 0x219c1d686bd0cd2)) (q (w 0x40628885c102aa 0x38c22988f302b6 0x1403680cb0002 0x12ac22e84f481c7) (w 0xd7412c830f0982 0x21a4178825b04d6 0xdf43d983c1110a 0x14442c9815d00d6)))))))) (q (q (q (q (q (q (q (w 0x41602086f10b02 0x14340ad806f02b9 0xb3437e41078de2 0xdf40fd88ff0012) (w 0x41c035893101be 0x10400381050802 0x56c0378525042a 0x32c07186f10a1a)) (q (w 0x14000801900da 0x26116873c800f 0x2aa01ec22d0079 0x35c3a18621071e) (w 0xcea082c0d10d32 0x41443883f510ae 0x1f412d82670756 0x56c03785e70b4a))) (q (q (w 0x149406886f10a1a 0x2a0c004871280fb 0x32c00c807d044e 0x1c29280e300da) (w 0x1a72004c0050002 0x1ac2e9837d03aa 0x1b406580190012 0x1c378850d000a)) (q (w 0x57424840078002 0x2bc40f8868c8013 0x5c401989210142 0x30c06f80710c16) (w 0x104322800900d6 0x54037868b02aa 0x1bc428686e5080e 0x1242004c52501a2)))) (q (q (q (w 0x2438486fb0026 0x400c800500da 0x24384808f000e 0x400386fb0032) (w 0x1c42d800500da 0x237c3d3400780da 0x261958825073a 0xb241868249078d)) (q (w 0x45c2bb858f0f66 0x1e4004806b01be 0x19a40ad8447002a 0x164c28680d10d8a) (w 0x14443788525075a 0xf2a004c4890742 0x14c19580cd030e 0x151c10140138a66))) (q (q (w 0x1a1c380828111fe 0x2dc44e88fe80db 0x1bc4286815b00da 0x4c035852501be) (w 0x2410a80970802 0x114c08087148013 0x1f6378850d02b6 0x1f415e894909e1)) (q (w 0x20942cc805b073a 0x149406885ff0656 0x3340c4801280fb 0x2cc2cc805b00fa) (w 0x34419585ff104a 0x14340ad806f0a4a 0xb34433405b8de2 0x1c54001896d13ea))))) (q (q (q (q (w 0x24378850d02b6 0x854036407d82aa 0x37c03e8aab007a 0x14340ad805b00d6) (w 0x85400486f10a4a 0x7ec01782208013 0x1c0c29988ff0eee 0x14c3f582f10802)) (q (w 0x56c03780850d8e 0x1bc4292850d01a2 0x1400c80010012 0xab42004009800e) (w 0xcac2088947013e 0x1ac31483d106ae 0x1a8407380d70c86 0x112403a402f81a2))) (q (q (w 0x17d43d983c1028a 0x174c06f866300e2 0x542c980bb00d6 0xbc378850d02b6) (w 0x2400285250a22 0xf60008019000e 0x174c23381cb0d39 0xbc01e80bb00d6)) (q (w 0x143400c800702aa 0x400485250de2 0xd541a7402f800a 0x10442ce88250802) (w 0x1914035862b0656 0xbc35180e701ae 0x4004852501a2 0x600380050032)))) (q (q (q (w 0x16101832f02b5 0x962003c27d0e21 0x261c7834f103e 0x229a00cc52d0609) (w 0x22c187806b06fa 0xc72017c3d1096e 0xf6000843b0ed2 0x232c42887bf03e5)) (q (w 0x401e83fd0226 0x29ac49b81ae80b7 0x5d2036c43b1196 0x109412d86c7010a) (w 0xff402d806d0876 0x1d6201ec001007a 0x1db4447887308ea 0x3dc1ff894d068a))) (q (q (w 0x24f4308405b8876 0x1c625f84e080db 0x5dc03888af0c89 0x1f4412982d9090a) (w 0x1d621d813b00b6 0x265c03ec4a5134d 0x7240e08ab7005a 0x1d41ca8071035e)) (q (w 0x232c480885100da 0x4ec02d843b02aa 0x6ba016c03d0002 0xf44658a6b0e16) (w 0x962016c02d0002 0x71c00d403d898e 0xb43f8401b8a86 0x1b0433f80b880b7)))))) (q (q (q (q (q (w 0x132038ca191446 0x34431a86190782 0x50438f81e50106 0x28640aa807105fa) (w 0x141c16881fc809b 0x16340b940718456 0x1bc03389f1027a 0x19a4539861900e2)) (q (w 0x134c0aa82fd0606 0x28642218441081e 0x9d40008453005a 0x27c2038c05b005a) (w 0x1bc31a80670b1a 0x29cc35f81d30eca 0x11040aa82fd0282 0x110c4938a5f00e2))) (q (q (w 0x1344e489b701fe 0x9d4000802d00b6 0xfc4097404d805a 0x1bc428687c10a46) (w 0x16e035840f1432 0xeb2026c02d009a 0x13ba033c2fd1446 0x110403386350b1a)) (q (w 0x134016800109ba 0x1dd2026c00109ce 0x141c0eb83150786 0x19a40a086190456) (w 0x55417e8303060e 0xb41bb8a1904ea 0x16c000804d072a 0x13601686b7005a)))) (q (q (q (w 0x1ac3e083c111dd 0x16c0fc88ee80b7 0xb402686b71432 0x6ec044402d8002) (w 0xfdc2d285b1009b 0x19a435f85e70bca 0x16e00084d30d7a 0x100c2448121050e)) (q (w 0x19c093849080cf 0x1ff4200843880cf 0x1ac3e083c10a62 0x1a32038c4bb047e) (w 0x88203ac93d104e 0x1a34386820506ce 0x152403a849f1362 0x9dc503847f021a))) (q (q (w 0x49c038849080eb 0x19e000802d00ce 0x48436e83f70099 0x19c424484d30dca) (w 0x1b6c2f385a50806 0xb400085e50b62 0xf5448c407180ce 0x18742868a750d92)) (q (w 0x8c06c86f1010a 0x1ae425d823f00d6 0x48c08f824a8047 0x22e08184a88107) (w 0x19c03880230dc9 0xe32011c001005a 0x189c30c80d30456 0xa1c334871f080e))))) (q (q (q (q (w 0xf92033c0230002 0x75c17389f504ba 0x11c00a80df022e 0x1c7c20388170786) (w 0x1cbc09387c11492 0x179c2c085870b96 0x19c03583170de2 0x8c50c8023005a)) (q (w 0x23424f853080cf 0x23e17e870900e3 0x7e404780710d8d 0x211c1cc8618811f) (w 0xa1c363808d0a62 0x23c03587c10782 0x23603380230002 0x7e414388ef0d8d))) (q (q (w 0x1adc21c8530811f 0xb40468401011e 0x286403380230002 0x127a011c39f0046) (w 0x261c1dc402d855a 0x236465875880cf 0x10ec3b483fd0255 0x1034585849e811f)) (q (w 0x23c363409f8d8e 0x23e0008059013e 0x2c0204fc9f103e9 0x2902059c9b7125e) (w 0x2de24f84dd08ee 0x11dc156881505b5 0x139c1c8849f073a 0x2ca05cc0010046)))) (q (q (q (w 0x110c05b839d05fa 0x401180b90882 0x18c0b9801e8167 0x233c04f85bf048a) (w 0x1fc417e8073073a 0x12e41fe88750c4e 0x40aa8441073a 0x7e04780b30046)) (q (w 0x18e25c848109e1 0x2c02039c39109cd 0x1cc1ce82fd00c6 0xff443a801f126e) (w 0x23c00080230166 0x7c0478756803f 0x19fc0ca8080803f 0x23c17e806b075a))) (q (q (w 0x26dc539401f803e 0x110c05b839d125e 0x1ac446b40638882 0x24bc2e18a7308ee) (w 0x1ce49b82b9077a 0xb63c9802d13d5 0xae4039887503bd 0x87c49b802d0cd6)) (q (w 0xe44262402d80c6 0x1b1c031802d073a 0x13c42408a72805b 0x21d41ce84b90906) (w 0x1b1c1fe88c707fa 0x21d4539402d805a 0xecc3e1892f08ba 0x13bc27887d30992))))))) (q (q (q (q (q (q (w 0x18d436383d1105e 0x4047801f005a 0x2524449401f8046 0xb619588e90422) (w 0x18e000816701e5 0x18c1c582fd02a5 0xac19588a1005a 0xc9c3db402b8002)) (q (w 0x6d427288ed04b2 0x1db4298892b0b76 0x21dc0ef82ad0572 0xb61ff88750a66) (w 0x19c43c84a3156d 0xb421d813b090a 0xb6016813b1202 0x12ec27782fd1549))) (q (q (w 0x401687570002 0xae011801f0056 0xac36387df11dd 0x7e0118001003e) (w 0x28e2015c3911259 0x18e1e0802d85ce 0xf04033c90705d1 0x16a016c02d0df6)) (q (w 0x1b1c244840303b6 0x62c1b4852480b7 0x1fc03c822b0602 0x40e280690c32) (w 0x1e12039c05b0cd2 0x10c424d86bb0402 0x12cc183848b027e 0xf4427884ef08d2)))) (q (q (q (w 0x1fc03c83030c6a 0x1cc03580690296 0x17042e5805b0d82 0x1af433485110bce) (w 0x16600f802300b2 0x47438482991571 0x143417e815b0ea6 0x263202dc6f10ade)) (q (w 0x1ce19584bb09ee 0x344084810b000d 0xefc2ff88310532 0x8e2003c32b02aa) (w 0x100425881fb167a 0x1ce195807300ea 0x96c4a382990d85 0x287c3af8375079e))) (q (q (w 0x1cc05a813502a6 0x1474290854d0ada 0xbf4003811d02b6 0x214195808b04ee) (w 0x2fc22288c0800f 0x1ce0cb827109aa 0xbd4039806300cd 0x614114802d00b6)) (q (w 0xbd42d2811d01ca 0x1ac2f383ad07de 0x7c0008085000e 0x262a003c02300b2) (w 0x7e19584bb09ee 0x4011c6490c69 0x1e02c80070d8e 0x10a412f8835082d))))) (q (q (q (q (w 0x179c2d28699003a 0x166003839e805b 0x63a02dc95f04b1 0x19dc20c8225085a) (w 0x179c2d2817b0302 0x19e220825880c7 0xdc41b98321072d 0x9cc4a8858280e7)) (q (w 0x6fc3b7892a80eb 0x12cc35d408192e6 0x22e0c08278810b 0x149428680a90009) (w 0x90a002c6f111fe 0x1bc42cb8a390f66 0x1aec3fc8458811f 0x16c41e083a5074e))) (q (q (w 0xac41a1409f8bca 0x116c150818b0496 0x17942d886630852 0x2a634c81ab034a) (w 0x28e41bb806d0f1d 0x3a4062819a8167 0x19b450e80e10116 0x152c22981a904be)) (q (w 0x22e2f385a51582 0x2d602a89710739 0x2de3ca87e50815 0xffa05cc3170481) (w 0xd0205dc3f51606 0x3161bb837f00ae 0x114289830b010d 0x8c410c8725002a)))) (q (q (q (w 0x2b0433282fb0a96 0x1c1c34382dd0002 0x85411386f91516 0x16944a040158c72) (w 0x89c54586f90bce 0x540ed83f5042a 0x261548008802b 0x5fa022c03f140d)) (q (w 0x24142744015802a 0x7e2065c4e709c6 0x9ea00fc071003e 0x864070817d01d2) (w 0x8c4038c1a90e9a 0x35e10a823c819b 0x217c071c49f00b5 0x1c433b8ad281cb))) (q (q (w 0x152c2a1822303fe 0x39e2f385cb1582 0x215c07280f38682 0x114c10a84030e36) (w 0x1dea07fc01509a6 0x834080c4bb0c92 0xa4447741038cba 0x3fc0818885020b)) (q (w 0x18c29440ff802a 0x122c165846d0b72 0x14442e0818f085a 0x854112822301e6) (w 0xe54065406389a6 0x38407481f68197 0x89431280cb0682 0xbdc10c8725143a)))))) (q (q (q (q (q (w 0x19fc37a86d50d82 0x2b042a5821500c6 0x22e2031c5e70b96 0x7c065c10508ee) (w 0x5422980ff00c6 0x1aec21683b480c7 0xdc412d830f0836 0x152c10c80d106e6)) (q (w 0x3ce2f385a51582 0xacc52c88a500a9 0x3ce1ca80f281ff 0x4260d481078682) (w 0x89437d80e70c56 0x42e0ff84d3042a 0x43600a845300c6 0x42e00a84530215))) (q (q (w 0x1f9c332825b05d9 0x242f385a50df6 0x8641fd834101a2 0x18ac118852d00e2) (w 0x79c11282230e4a 0x85434586fb0352 0x2b042a5854308a6 0x2608680630d6e)) (q (w 0x18e37d808b0d8d 0x1c616e88570e65 0x3a40fb81d10071 0x18ac079834101c2) (w 0x6a410c8725044a 0x85434586fb0dca 0x1c6c0ff8ac10a96 0x54004840300e2)))) (q (q (q (w 0x146c1ad87768073 0x22e24f82110b8a 0x150c3a682230199 0x3361a08ac10a96) (w 0x85439986fb0116 0x5400482dd028e 0x18aa01cc03901ae 0xbac247408b844a)) (q (w 0x42a070c8e308e2 0x42e004840303b6 0x8f400f80450c89 0x5401c810b042a) (w 0x42c01c8062803f 0x7e10a801f0682 0x2400f84711171 0x482004c10b002a))) (q (q (w 0x88c2da401581c2 0x114c11386870bce 0x7e0ff8009081e 0x200201cc0e906d9) (w 0x34407a836104b6 0xc0c3a58436808b 0x1a1c28885c100c7 0x114c11382230e0e)) (q (w 0x7c1ff81db081e 0x26da00fc17f0012 0x215c2c140e18732 0x16e1c0805a81d3) (w 0x3d6004801f093e 0x13c202dc39900b5 0x6da085c477079a 0x10b42458b0101c2))))) (q (q (q (q (w 0x14442e08215122e 0x110c4948872821b 0x24bc234810c8223 0x245c220839d091e) (w 0x7c10a871b0222 0x89429e410d8012 0x298407089b70ede 0x7c08580f5021a)) (q (w 0x7fc4a9849c8223 0x7c22185e70b96 0x11044a941158012 0x11e40ff848f093a) (w 0x179c08a85cb0222 0x42c07a810d07ea 0x38a07ac01f0012 0xb3c497410b88ee))) (q (q (w 0x42c5268461111e 0x2e2074c83301d2 0x2c0436f80e101b6 0x85448b842d0916) (w 0x109205cc5110b82 0x2e206dc4430d62 0x11dc06d846903fe 0xd04004801f149a)) (q (w 0xf43b340b9842a 0x245c23182cf0882 0x64c23c892f03be 0x85407480b90332) (w 0xf607a801f0012 0x2e61e083d7136d 0x36e24f87b501c5 0x7fc24e84b309d9)))) (q (q (q (w 0x179c2e580db08ee 0x36e1fa8009003e 0x2b5205cc0b909e1 0x114c0ff80bb0ce2) (w 0x242f385cb081e 0x8541a0801f09a6 0x244407a803d01b6 0x293201ec009003e)) (q (w 0x1a2c56a40bb890e 0x114c2f385cb03fe 0x7c00484d3081e 0xca44b2403d807a) (w 0x1c24111806281b7 0x114c28885c10d16 0x7c3ae84d3081e 0x18e01e82150012))) (q (q (w 0x2c06d889704b1 0x66412980ba8017 0xa3c498820b0666 0x1d7407f89250016) (w 0x1db403640bb87fe 0xffc03180f7068a 0x26004801f007a 0x42200fc0bd0de9)) (q (w 0x854379862301ce 0x1c04269800903fe 0xf60048227044a 0x11a41588aff0f9d) (w 0x79c21b818b034e 0x1bd406e863b0446 0x74c4d1804f0bb2 0x14442e08215007a))))))))) (q (q (q (q (q (q (q (w 0x1bea01ecac10a86 0xf4031c7030bb2 0xf60048ac10a86 0x1b63a8839d0971) (w 0x12e2027c17d009d 0x11205ec39d0ef2 0x1160b4834105ce 0x5ac1818afb0ff6)) (q (w 0x150417e81a100de 0x79c3b186cb0a0e 0x13c37885810446 0x74c10a8ac10a86) (w 0x203c4d1811d0db2 0x2b5206dc3fd042a 0x13c2f385cb03fe 0x13b206ecac10a86))) (q (q (w 0x11a40fb80ad010a 0x140421b81a70086 0x170411181e70ec6 0x2b042a1804f0a22) (w 0x2160ff89a303a6 0x5ac57980650019 0x27ec43986250b7e 0x27c51c8377018a)) (q (w 0x249405e858d0dbe 0x36087811d07fa 0x1964178335096d 0x1b7c14e809f0751) (w 0x181401f834100ca 0x43c00686c100ee 0x268c08e80850c7e 0x36c26980dd03a6)))) (q (q (q (w 0x2b042a1840f042a 0xf40ff86f10b0e 0x112006c0d70012 0x22c363816b0386) (w 0xff410a82fd0606 0x35c3788581007a 0x141c4d1811d0c8a 0x1bc02787090446)) (q (w 0x150c00687030ec6 0xcd2006c0091582 0x12dc0a6834b0182 0x120c05b403d87a2) (w 0x340048215008b 0x22e04a8640810b 0xb1a04ac0091325 0x23fc0f680490562))) (q (q (w 0x16840d38217033e 0xbf40f384370316 0x203c1118af50a0e 0x17042a1804f044e) (w 0x2410a85111582 0xeac04a840f001a 0x295c3714049842a 0xa64023861f010e)) (q (w 0x1684289819f08b6 0x27e34385070a02 0x22e2056c1430209 0x1bf452180bd88d2) (w 0x8f404580ac8183 0x214200800d042a 0x8a045c0090092 0x17942d880c105fa))))) (q (q (q (q (w 0x2141fa800d0116 0x18a011c0090092 0x8c024cac10a86 0xac416140638012) (w 0x67c389845b0086 0x15a429681a7042e 0x1d8c0c5850103ce 0xbf41118703167a)) (q (w 0x179434585430b62 0x24011800d1582 0x8c3848063081e 0x1d8c3e68afa801b) (w 0x150c01f860900ee 0xac437140239582 0x88c0b5803d0316 0x8c1a080390fba))) (q (q (w 0x8540ff89a3023a 0x2bd4343870101ae 0x241138ac10a96 0x6840104023812a) (w 0x861e982fb0b46 0x1d8c17d8017013d 0x88c01086c500ee 0x35c00082150046)) (q (w 0x2b042a18af50e02 0x2411385e50b62 0x190c04a840f001a 0x18341484021844e) (w 0x1e5405b8ac50286 0x17741fe88c08047 0x41c31140398876 0x8540d485d90292)))) (q (q (q (w 0x7fc560854b0a86 0x19dc3c28088807b 0x47c0918acd034e 0xf437981d311fe) (w 0x2b042a5854309a6 0xf60ff85e50b62 0x176431180f30199 0x2b042a182150352)) (q (w 0x1b6a021c22503fe 0xac407c80ef00ca 0x5ac037801702d2 0x18ec0c5876305f6) (w 0x18840e988ff023a 0x28cc02186f30cee 0x7fc1128223007a 0x150c0b184890012))) (q (q (w 0x8c010800d1582 0x8400482150802 0x3400482150072 0x860bf80178042) (w 0xe600480170091 0xf609686850bf5 0xb04381868b1265 0x2adc48084bd04b2)) (q (w 0x12242f285b10446 0x342ee83fd07ea 0x8410a8039002e 0x3635180098012) (w 0xac24f87bb04b1 0x862888ae0802f 0x198c34e86a10d32 0x195a015c4530012)))))) (q (q (q (q (q (w 0x196c32f86470042 0xac229823b0002 0x11c0ee81d48043 0xc2c0eb80870706) (w 0x1d8c2358515060e 0x150c24585070316 0x10bc0d581a50b82 0x1a6c17d85111582)) (q (w 0x1a7454186a10d32 0x416e80090cc6 0xce402f402b8042 0x5c40eb80310232) (w 0xc1c01980fb0f96 0x11ac03780030e62 0x18b428381a10ec6 0xbec2e085430916))) (q (q (w 0x2b0421780cf045a 0x196432b81d30a22 0x432d865f0c8e 0xac11d802b0042) (w 0xc07886608007 0x1f427640218002 0x19840ed84710806 0x1040108025004e)) (q (w 0x24325865f0006 0x112c22c40218002 0x26ac012c8690532 0xc02085e50b62) (w 0x74c004864b0cbe 0x9e00080210cb2 0x84013806f169d 0x860008ac10a86)))) (q (q (q (w 0x272c0b4816b0d95 0x9e00486310012 0x18541b080f90681 0x2754178822f04b6) (w 0x34437885810d42 0x9e0048021004e 0x7a40f581d10495 0x1bc04985e3014a)) (q (w 0x845608543004e 0x1a8a013c0090d32 0x1a6a015c5af04aa 0x16bc0158a83004a) (w 0x242f280270b62 0x8411d80210006 0x122c16588e48007 0x16f41fc849d09ae))) (q (q (w 0x2abc28382310b42 0x8b42e085430b96 0x862888ac10bce 0x84a012c2e10cc1) (w 0x11c404b8099068e 0x9403582dd03b6 0x15ec010865b052a 0x103c323864b08a6)) (q (w 0x4001865f0012 0x239a012c0010cc2 0x103c013cac10a86 0x19640e986470057) (w 0x40018009004a 0x243318020804b 0x8b416481a28043 0x200c34a8307011e))))) (q (q (q (q (w 0x198c229840f0042 0x2434e86a10012 0x8ec01240218006 0x1a8a010c0210063) (w 0x28d201cc009012e 0x1a5410986a30782 0x7402b806b0072 0x198c229840f05ba)) (q (w 0x243508003052a 0xffc0ed86a28073 0x8400480030072 0x198c01540218062) (w 0x2454180030012 0xe012823b0042 0x2a52010c8050175 0x7dc28085b70862))) (q (q (w 0x294181807f00f2 0x1b6c36f867300d2 0x13c28885c11492 0x182012cac10a86) (w 0x16244a280a5046a 0xa6401286570ca6 0x25bc2f28a030f32 0xdc42b80e500d6)) (q (w 0x1c6c2298003047a 0x1eec37b40258806 0x1ac24f80ab06e2 0x1494068809b0e86) (w 0x1a2c59a86e500de 0x1bc43cc850d163e 0xc11e82dd0bca 0x100c38d802b88a6)))) (q (q (q (w 0x32a012c0250cc2 0x94018c0030206 0xcc426c881a8073 0xc01b80530b76) (w 0x127c12680aa8087 0x5c41cc880c808f 0x1ac4c080c30b76 0x3443228743008e)) (q (w 0xfa4390806f0c16 0x1bc42868b1f0dca 0xc11e80370cc2 0xe411e80250086) (w 0xe615980b4804b 0xa643078a490c39 0x2b4c232805b0456 0x73c11884690e82))) (q (q (w 0x150c0278027086e 0x2b043cc85c90b82 0x134c00485e50a22 0x1ac01c840f08a6) (w 0xc11e803700ea 0x196c0b686de8087 0xdc01c80430cfe 0xe60128003047a)) (q (w 0x28e41bb86011085 0x1c6c15980550782 0x94001823d006e 0x10c01c802a8087) (w 0x24c2015c0390cc2 0xaa415b8583030e 0x249443b800b03be 0xac1ff880310ea))))))) (q (q (q (q (q (q (w 0xc11e8037004a 0x96414686b08017 0x1bc17782f1054e 0x96001882f06f2) (w 0x26742348aff0c59 0x2c2f280250b62 0x1e459e804a804b 0x1ddc1bc80b1014a)) (q (w 0x19840048ac10a86 0xc01b800b004a 0x98a012c053047a 0x106c36e807b050a) (w 0xbec21881d3046a 0x179c2d2824b0316 0x1fc14082070ac2 0x714311402b80f2))) (q (q (w 0x149406f80d300d6 0xc100811f11fe 0xde401580b08073 0x2b042a182dd0012) (w 0x10e456809c8057 0xac58e86fd003e 0x2b042a1804f0072 0x2c11e800309a6)) (q (w 0x129c125401f804a 0x6942e482a10a0e 0x74c17d85e5106e 0x195c3d686530cb2) (w 0xc269801f0c8e 0xbea00fc0250016 0x5e40e980050106 0x14c29980110b22)))) (q (q (q (w 0x100400180370012 0x404422895e8023 0x9600180110802 0x9459a80050e05) (w 0x2b042a18011009e 0xaac4b040118012 0xdc2058531063e 0x2c008823c804b)) (q (w 0x943984011803e 0x19843ca8209030e 0xdc200801f0022 0x460058003047a) (w 0x9c3ce806d1679 0x103c004837900de 0x24945608543009e 0x49200fc00307fa))) (q (q (w 0x7c207800902da 0x7e5608543009e 0x9c3ce80ad1679 0x103c004837900de) (w 0x150c027801f0006 0x7e00580111582 0x9610483310bdd 0x940c481870959)) (q (w 0x9625d803700a6 0x7c32380d50cb1 0x2c0048011081e 0x74c1fb80428017) (w 0x12008cac10a86 0x5c3bb4005966a 0x26c5b0874300d6 0x101c3cc860b00de))))) (q (q (q (q (w 0x1b9438f85e502de 0xdc16e868b166a 0x1c438d8453047a 0x5e00184030016) (w 0x1ac31180d90121 0xf044dd849f0732 0x188200fc3771472 0x24414c80d903ba)) (q (w 0x127c1cc806b10da 0xddc51c83c11376 0xb74001800b001e 0x3c00b801f03a6) (w 0x7e16e80030016 0x28e41e089bb057d 0xc005800f06ee 0x7c00b802b85ba))) (q (q (w 0x1a2c00886fa803f 0x5c381800309a6 0x6fc3994011803e 0x21d4046401785ba) (w 0x24dc00b83fd0226 0x6a00bc5d70876 0x2b044c382ef00de 0x204001801b8876)) (q (w 0x8f40058011002e 0xaec372401f8006 0x4411e8017003e 0x1cca008c0030016) (w 0x2c00fc2dd028e 0xd4405f40398006 0x10042058845063e 0x3c01289b50072)))) (q (q (q (w 0xc11e803705ba 0xacc09c400f8016 0x2c001876f0e36 0x57c0b084e6804b) (w 0x1bc068804705e2 0xdc59a8b1f0a4a 0x1bc4286800f047a 0x2c0a380250006)) (q (w 0x4c01e40258022 0x1a2c00240138802 0x9400987030012 0x8f40058011001e) (w 0x1e3449540058006 0x4c09d801a8027 0x44001800b000a 0x100c0ed8660800b))) (q (q (w 0x1982008c0050016 0x14008800f801e 0x123c19689588023 0x16243308599073a) (w 0x4e175803700a6 0xa64009802b0cc1 0x1eb43a4883708d2 0x195c001800b047a)) (q (w 0x14008865903a6 0x1982007c005001e 0x4ec3304011802e 0xc002800f0022) (w 0x182002c00b047a 0xa644a282350252 0x39403584331406 0x3437888570b0e)))))) (q (q (q (q (q (w 0xc00486990d2a 0x8ec201871b000a 0x187c34a400b800a 0x20dc31880a90532) (w 0x1a8c541869b05f6 0x3e00280090852 0x2c007823b0009 0xc411d800c8017)) (q (w 0x1a8a007c00b000a 0x2c0018009008a 0x1411d800f0802 0x139c4ee80668017) (w 0x9c0e786310e82 0xc207801d001a 0xc01080090cc6 0x3e002823b0016))) (q (q (w 0x243318a83004d 0x8ec007800b081e 0x7c001400b800a 0x1002007c0090d46) (w 0x7425d8023156e 0x2400182dd081a 0x2c004800f0d46 0x192a001c0050476)) (q (w 0x16001800900b2 0xc002800710b1 0xc00489c8800b 0x1f12002c0050476) (w 0xa449f803501fa 0x20e405180a1141e 0xcc07d8af11462 0x192c32f80050082)))) (q (q (q (w 0x46a003c0090002 0x10f4462803b1252 0xff450783650192 0x73400180af099a) (w 0x400280090c96 0x2e00080070cc2 0x103c3238009004d 0x1c005805103a6)) (q (w 0x1e00080cf0002 0x40038171019d 0xc17f864e800f 0x18b400080070be6) (w 0xc02c40018002 0x19643d6804c800f 0x134c002848903b6 0x17942d886570c8e))) (q (q (w 0x198420185e90b4e 0x3b2005c0070002 0xf042498675073a 0x23bc23e871703de) (w 0x140018a330332 0x17cc00586610002 0x17943cc864f05fe 0x28ca005c003000e)) (q (w 0x2c33080051196 0x20b2000c0070002 0x1e11d80030012 0xa6434a861f0c61) (w 0x1a6c541845b1162 0x16cc35184130852 0x2434886990bd2 0x8ec0018403000a))))) (q (q (q (q (w 0x3e4039400b8002 0x1ecc1e0824e801f 0x2c207806b0f1e 0x1bc42cb86a30baa) (w 0x1400486a10a22 0x4400786ca8023 0x2400e86a30f46 0x8ec0058001000a)) (q (w 0x1e00080070002 0x145c4a280a701d5 0xc1413082df045e 0x1e3c3d983e511f6) (w 0x1bc42c3858100d6 0x1a44288859305f2 0x2e00486a10006 0x2c007c03f139d))) (q (q (w 0x2434886950c62 0x1c00081550006 0x1aa003c0010476 0x240018691001e) (w 0x1a8c00a802c8017 0x100c00080050016 0x240018691000e 0x7400280071256)) (q (w 0x18c4000823b0012 0x1e000823b0012 0x1a440988735005d 0x1c00080090006) (w 0xe8c02e82e48017 0x1ecc1ae83050632 0xfc035878f04be 0x15b42c082f9139e)))) (q (q (q (w 0x14442f486f10b26 0xc34886630d2a 0x1a8a007c0090d42 0x1a84000800f0016) (w 0x1a6400486310012 0x2e000823b0012 0x267c4ef8a6b139d 0x1a4400283d11116)) (q (w 0x2c00480070006 0x36004800d0c62 0xbe40598019033d 0x273c14e803f106e) (w 0x1c063869b1506 0x1a44002800b081e 0x3434a80010006 0x2431886a30012))) (q (q (w 0x2a72005c0010476 0x1c00586a30976 0x153c3b4400d8012 0x1a8c23880b91296) (w 0x1c00280090912 0x2f435140058016 0xc003800b1336 0x1a540028a830012)) (w 0x243188009001a 0x10476 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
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
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h28 h29 h30 h32 h40 h48 h50 h55 h59 h61 h95 h97 h112
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u26 := (R u30 (R u28 (R u18 Z1299 18) 28) 30)
  have u92 := (R u28 Z1394 28)
  have u93 := (R u29 Z1447 29)
  have u94 := (R u30 Z1500 30)
  have u22 := (R u32 (R u30 (R u29 Z1502 29) 30) 32)
  have u14 := (R u32 (R u30 (R u29 Z1503 29) 30) 32)
  have u62 := (R u32 (R u30 (R u29 Z1504 29) 30) 32)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u24 := (R u32 (R u30 (R u28 Z1617 28) 30) 32)
  have u16 := (R u32 (R u30 (R u28 Z1618 28) 30) 32)
  have u64 := (R u32 (R u30 (R u28 Z1619 28) 30) 32)
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2400002 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u29 Z1254 29),(R Z2537 u97 97),Z3912⟩,⟨Z318,(R Z1798 u97 97),Z2799,Z4010⟩,⟨Z551,(R u40 Z2021 40),Z3323,Z4160⟩,⟨(R u18 (R u1 Z840 1) 18),Z2233,Z3722,(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1391 u92 92) u123 123),Z2624,Z3934⟩,⟨(R Z404 u104 104),Z1872,(R (R Z2938 u59 59) u61 61),Z4048⟩,⟨Z631,Z2091,Z3464,Z631⟩,⟨Z917,Z2276,Z3774,Z917⟩⟩,⟨⟨Z194,(R u34 (R u1 Z1666 1) 34),Z2681,(R Z3958 u14 14)⟩,⟨Z486,Z1905,Z2997,Z4110⟩,⟨(R Z670 u93 93),(R u34 Z2131 34),Z3542,(R Z670 u93 93)⟩,⟨(R u82 Z997 82),Z2329,Z3826,(R u82 Z997 82)⟩⟩,⟨⟨Z275,Z1764,(R (R Z2747 u119 119) u125 125),(R Z3980 u62 62)⟩,⟨Z528,(R u40 Z1962 40),(R (R (R Z3119 u92 92) u123 123) u128 128),Z4130⟩,⟨(R u95 Z756 95),(R Z2195 u59 59),Z3644,(R u95 Z756 95)⟩,⟨(R u82 Z1114 82),(R u63 (R u48 Z2390 48) 63),Z3880,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1277,(R u98 (R u82 Z2583 82) 98),Z3916⟩,⟨Z328,(R u40 (R u34 Z1811 34) 40),Z2859,Z4014⟩,⟨Z558,(R u48 (R u40 Z2029 40) 48),Z3333,(R Z4164 u62 62)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u48 Z2241 48),Z3743,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u28 Z1404 28),(R (R Z2645 u119 119) u123 123),Z3938⟩,⟨(R u1 Z420 1),Z1881,Z2958,Z4083⟩,⟨(R u29 Z637 29),Z2100,Z3489,(R u29 Z637 29)⟩,⟨(R u23 Z935 23),(R Z2297 u61 61),Z3791,(R u23 Z935 23)⟩⟩,⟨⟨(R u1 Z211 1),(R u34 Z1720 34),Z2692,Z3962⟩,⟨Z497,(R u40 (R u34 Z1916 34) 40),Z3004,Z4114⟩,⟨(R Z718 u94 94),(R u98 Z2151 98),Z3575,(R Z718 u94 94)⟩,⟨(R u82 Z1009 82),Z2361,Z3835,(R u82 Z1009 82)⟩⟩,⟨⟨Z288,Z1778,Z2753,Z3993⟩,⟨Z532,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3220,Z4144⟩,⟨(R Z772 u111 111),Z2205,Z3668,(R Z772 u111 111)⟩,⟨(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55),(R u63 Z2398 63),Z3884,(R (R (R (R u23 Z1153 23) u24 24) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1323 82),Z2598,Z3920⟩,⟨Z335,(R u98 Z1839 98),(R (R (R Z2910 u104 104) u119 119) u128 128),Z4038⟩,⟨(R Z612 u92 92),Z2065,Z3341,(R Z612 u92 92)⟩,⟨(R u82 Z903 82),Z2257,Z3756,(R u82 Z903 82)⟩⟩,⟨⟨Z139,(R u30 (R u29 Z1452 29) 30),Z2654,(R Z3944 u14 14)⟩,⟨(R u65 Z441 65),Z1888,(R (R Z2964 u123 123) u125 125),Z4097⟩,⟨Z648,Z2109,Z3496,Z648⟩,⟨Z952,Z2307,Z3803,Z952⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1737 98),Z2699,Z3970⟩,⟨Z512,(R u98 Z1937 98),Z3017,Z4120⟩,⟨(R Z722 u94 94),(R u98 Z2158 98),Z3613,(R Z722 u94 94)⟩,⟨(R u29 (R u23 Z1037 23) 29),Z2365,Z3849,(R u29 (R u23 Z1037 23) 29)⟩⟩,⟨⟨Z302,Z1782,Z2781,Z3997⟩,⟨Z541,(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z4152 u62 62)⟩,⟨Z814,(R (R Z2219 u111 111) u123 123),Z3689,Z814⟩,⟨Z1227,(R u48 (R u40 Z2446 40) 48),(R Z3896 u14 14),Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1367 u31 31) u59 59),(R (R Z2616 u55 55) u59 59),Z3928⟩,⟨Z387,Z1852,Z2932,Z4044⟩,⟨(R Z616 u92 92),Z2077,Z3424,(R Z616 u92 92)⟩,⟨(R u82 Z910 82),Z2269,Z3763,(R u82 Z910 82)⟩⟩,⟨⟨Z184,(R (R (R u29 Z1473 29) u31 31) u61 61),(R Z2673 u50 50),(R Z3951 u14 14)⟩,⟨(R u65 Z449 65),Z1898,(R (R (R Z2991 u26 26) u50 50) u62 62),Z4104⟩,⟨Z659,Z2117,Z3536,Z659⟩,⟨(R Z966 u87 87),(R (R Z2323 u111 111) u125 125),Z3813,(R Z966 u87 87)⟩⟩,⟨⟨(R u65 Z237 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2724 u55 55) u61 61),Z3976⟩,⟨Z519,(R u98 Z1950 98),(R u28 Z3087 28),Z4126⟩,⟨(R (R Z747 u16 16) u31 31),Z2170,Z3635,(R (R Z747 u16 16) u31 31)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z2377 u112 112),Z3861,(R (R Z1070 u87 87) u93 93)⟩⟩,⟨⟨(R u23 Z314 23),Z1792,Z2788,Z4006⟩,⟨Z545,(R u48 (R u40 Z2016 40) 48),Z3317,Z4156⟩,⟨Z830,(R u48 Z2224 48),Z3706,Z830⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z2511 u50 50),Z3906,(R (R Z1233 u87 87) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1259 u26 26),(R Z2538 u97 97),Z3913⟩,⟨(R u23 Z319 23),Z1799,Z2802,Z4011⟩,⟨Z554,(R u48 (R u40 Z2025 40) 48),Z3325,(R Z4161 u62 62)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u48 Z2235 48),Z3733,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z118 65),(R u32 (R u28 Z1399 28) 32),Z2630,Z3935⟩,⟨(R Z405 u104 104),Z1874,Z2946,(R Z4049 u62 62)⟩,⟨(R u29 Z632 29),Z2093,Z3465,(R u29 Z632 29)⟩,⟨(R u23 Z922 23),Z2281,Z3786,(R u23 Z922 23)⟩⟩,⟨⟨(R u1 Z205 1),(R u34 (R u1 Z1668 1) 34),Z2682,(R Z3959 u14 14)⟩,⟨Z488,(R u40 (R u34 Z1906 34) 40),Z2998,Z4111⟩,⟨Z698,(R u34 Z2134 34),Z3543,Z698⟩,⟨(R u82 Z999 82),(R u48 Z2330 48),Z3829,(R u82 Z999 82)⟩⟩,⟨⟨Z277,Z1768,(R (R Z2748 u119 119) u125 125),Z3983⟩,⟨Z529,(R u40 Z1965 40),(R (R (R Z3120 u92 92) u123 123) u128 128),Z4131⟩,⟨(R u95 Z758 95),(R Z2196 u59 59),Z3651,(R u95 Z758 95)⟩,⟨(R u82 Z1115 82),(R u63 (R u48 Z2392 48) 63),Z3881,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1282 u93 93),(R u98 (R u82 Z2586 82) 98),(R Z3917 u62 62)⟩,⟨Z330,(R u98 Z1827 98),(R (R (R Z2881 u24 24) u55 55) u64 64),(R Z4015 u62 62)⟩,⟨Z560,(R u48 (R u40 Z2031 40) 48),Z3335,Z4165⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26) u50 50),(R u48 Z2242 48),Z3745,(R (R (R (R u18 (R Z900 u2 2) 18) u22 22) u26 26) u50 50)⟩⟩,⟨⟨(R u65 Z128 65),(R u32 (R u28 Z1411 28) 32),(R (R Z2646 u119 119) u123 123),(R Z3939 u62 62)⟩,⟨(R u1 Z421 1),Z1882,(R (R Z2959 u123 123) u125 125),Z4091⟩,⟨(R u29 Z638 29),Z2102,Z3491,(R u29 Z638 29)⟩,⟨(R u23 Z936 23),(R Z2299 u61 61),Z3793,(R u23 Z936 23)⟩⟩,⟨⟨(R u1 Z212 1),(R (R u34 (R Z1729 u2 2) 34) u50 50),Z2693,Z3964⟩,⟨Z498,(R u40 (R u34 Z1917 34) 40),Z3010,Z4117⟩,⟨Z719,(R u98 Z2152 98),Z3579,Z719⟩,⟨(R u82 Z1012 82),Z2362,Z3837,(R u82 Z1012 82)⟩⟩,⟨⟨Z293,Z1779,Z2756,Z3994⟩,⟨Z533,(R (R Z2006 u104 104) u111 111),(R (R Z3224 u125 125) u128 128),Z4146⟩,⟨Z804,Z2211,Z3670,Z804⟩,⟨(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55),(R u63 Z2399 63),Z3885,(R (R (R (R u23 Z1154 23) u24 24) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1334 82),Z2604,Z3921⟩,⟨Z341,(R u98 Z1840 98),(R (R Z2911 u104 104) u128 128),Z4039⟩,⟨Z613,Z2067,Z3382,Z613⟩,⟨(R u82 Z906 82),Z2258,Z3758,(R u82 Z906 82)⟩⟩,⟨⟨Z172,(R u30 (R u29 Z1453 29) 30),Z2655,(R Z3947 u14 14)⟩,⟨(R u65 Z443 65),Z1892,Z2965,Z4099⟩,⟨Z651,(R Z2112 u97 97),Z3498,Z651⟩,⟨Z953,Z2309,Z3806,Z953⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1739 98),Z2700,Z3971⟩,⟨Z513,(R u98 Z1938 98),Z3071,Z4121⟩,⟨(R Z723 u94 94),(R u98 Z2160 98),Z3620,(R Z723 u94 94)⟩,⟨(R u29 (R u23 Z1038 23) 29),Z2374,Z3854,(R u29 (R u23 Z1038 23) 29)⟩⟩,⟨⟨Z305,Z1789,Z2782,Z3998⟩,⟨Z542,(R (R Z2010 u111 111) u119 119),(R (R Z3228 u94 94) u125 125),Z4153⟩,⟨(R (R Z826 u96 96) u112 112),(R (R Z2221 u111 111) u123 123),Z3690,(R (R Z826 u96 96) u112 112)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R u48 (R Z2458 u16 16) 48) u64 64),Z3897,(R (R Z1229 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u95 Z1379 95),(R (R Z2619 u55 55) u59 59),Z3929⟩,⟨(R Z401 u104 104),Z1854,(R (R Z2933 u59 59) u61 61),Z4045⟩,⟨(R Z617 u92 92),Z2080,Z3427,(R Z617 u92 92)⟩,⟨(R u82 Z912 82),(R Z2270 u112 112),Z3764,(R u82 Z912 82)⟩⟩,⟨⟨Z185,(R u127 (R u95 Z1598 95) 127),Z2678,(R Z3955 u14 14)⟩,⟨(R u65 Z450 65),(R Z1900 u97 97),Z2992,Z4107⟩,⟨(R Z665 u93 93),(R u34 Z2119 34),Z3538,(R Z665 u93 93)⟩,⟨(R u28 (R u18 Z972 18) 28),(R (R Z2325 u111 111) u125 125),Z3816,(R u28 (R u18 Z972 18) 28)⟩⟩,⟨⟨(R u65 Z238 65),Z1746,(R (R Z2726 u55 55) u61 61),Z3977⟩,⟨Z522,(R Z1955 u104 104),(R (R Z3092 u59 59) u64 64),Z4127⟩,⟨(R (R Z748 u16 16) u31 31),Z2174,Z3639,(R (R Z748 u16 16) u31 31)⟩,⟨(R u82 Z1103 82),(R Z2381 u112 112),Z3866,(R u82 Z1103 82)⟩⟩,⟨⟨Z315,(R Z1794 u97 97),Z2793,Z4007⟩,⟨Z546,(R u40 Z2017 40),Z3318,(R Z4157 u62 62)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u48 Z2228 48),Z3716,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1235,(R Z2512 u50 50),Z3907,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1265,(R Z2539 u97 97),Z3914⟩,⟨(R u23 Z320 23),(R u40 (R u34 Z1800 34) 40),Z2804,Z4012⟩,⟨Z556,(R u48 (R u40 Z2026 40) 48),Z3327,Z4162⟩,⟨(R u82 (R u65 Z862 65) 82),(R u48 Z2236 48),Z3735,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z125 65),(R u32 (R u28 Z1400 28) 32),(R (R Z2641 u119 119) u123 123),Z3936⟩,⟨Z406,Z1875,Z2947,Z4079⟩,⟨Z633,Z2094,Z3467,Z633⟩,⟨(R u23 Z924 23),Z2283,Z3787,(R u23 Z924 23)⟩⟩,⟨⟨(R u1 Z206 1),(R u34 (R u1 Z1669 1) 34),Z2690,(R (R Z3960 u14 14) u62 62)⟩,⟨Z491,(R u34 Z1910 34),Z3001,Z4112⟩,⟨Z702,(R u98 Z2145 98),Z3553,Z702⟩,⟨(R u82 Z1000 82),(R u48 Z2331 48),Z3830,(R u82 Z1000 82)⟩⟩,⟨⟨Z281,Z1769,(R (R Z2750 u119 119) u125 125),Z3984⟩,⟨Z530,(R Z1984 u55 55),(R (R Z3121 u92 92) u123 123),(R Z4132 u62 62)⟩,⟨(R u95 Z764 95),Z2198,Z3661,(R u95 Z764 95)⟩,⟨(R u82 Z1121 82),(R u63 Z2394 63),Z3882,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1286 u93 93),(R u98 (R u82 Z2587 82) 98),(R Z3918 u14 14)⟩,⟨Z331,(R u98 Z1828 98),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4016 u62 62)⟩,⟨Z564,(R u40 Z2034 40),Z3337,(R Z4166 u62 62)⟩,⟨(R u82 Z901 82),Z2252,Z3746,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 (R u28 Z1412 28) 32),Z2647,(R Z3940 u14 14)⟩,⟨(R u1 Z424 1),Z1886,(R (R Z2960 u123 123) u125 125),Z4093⟩,⟨Z645,Z2103,Z3493,Z645⟩,⟨Z941,(R Z2300 u61 61),Z3794,Z941⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1735 98),Z2696,Z3967⟩,⟨(R Z509 u66 66),(R u34 Z1922 34),Z3013,Z4118⟩,⟨(R Z720 u94 94),(R u98 Z2154 98),Z3591,(R Z720 u94 94)⟩,⟨(R Z1021 u92 92),Z2363,Z3845,(R Z1021 u92 92)⟩⟩,⟨⟨(R Z296 u66 66),Z1780,(R (R (R Z2778 u22 22) u50 50) u62 62),Z3995⟩,⟨Z536,(R (R Z2007 u104 104) u119 119),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4148⟩,⟨Z805,(R (R Z2217 u111 111) u123 123),Z3684,Z805⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R u63 Z2401 63),Z3886,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1341,Z2610,Z3923⟩,⟨Z344,(R u98 Z1841 98),Z2912,Z4040⟩,⟨(R Z614 u92 92),Z2070,Z3388,(R Z614 u92 92)⟩,⟨(R u82 Z907 82),Z2259,Z3760,(R u82 Z907 82)⟩⟩,⟨⟨Z175,(R u30 (R u29 Z1455 29) 30),(R Z2670 u50 50),(R Z3949 u14 14)⟩,⟨(R u65 Z446 65),Z1893,Z2968,(R Z4101 u62 62)⟩,⟨Z653,(R Z2114 u97 97),Z3500,Z653⟩,⟨Z963,Z2311,Z3808,Z963⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1740 98),(R (R Z2721 u55 55) u61 61),Z3974⟩,⟨Z517,(R u98 Z1948 98),Z3085,Z4122⟩,⟨Z724,(R u98 Z2161 98),Z3632,Z724⟩,⟨(R u29 Z1043 29),Z2375,Z3858,(R u29 Z1043 29)⟩⟩,⟨⟨(R u23 Z308 23),Z1790,Z2783,Z4004⟩,⟨Z543,(R u48 (R u40 Z2013 40) 48),(R (R Z3229 u94 94) u128 128),Z4154⟩,⟨(R (R Z827 u96 96) u112 112),(R (R Z2222 u111 111) u123 123),Z3691,(R (R Z827 u96 96) u112 112)⟩,⟨(R (R Z1230 u87 87) u96 96),Z2488,Z3901,(R (R Z1230 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1381,(R (R Z2620 u55 55) u59 59),Z3930⟩,⟨(R Z402 u104 104),Z1866,(R (R Z2934 u59 59) u61 61),Z4046⟩,⟨Z618,Z2083,Z3462,Z618⟩,⟨(R u82 Z914 82),(R Z2271 u112 112),Z3765,(R u82 Z914 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R u95 (R (R Z1600 u87 87) u93 93) 95) u96 96),Z2679,(R Z3956 u14 14)⟩,⟨(R u65 Z452 65),(R Z1901 u97 97),Z2994,Z4108⟩,⟨(R Z667 u93 93),(R u34 Z2122 34),Z3539,(R Z667 u93 93)⟩,⟨(R u18 Z974 18),(R (R Z2326 u111 111) u125 125),Z3817,(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1754,Z2732,Z3978⟩,⟨Z524,Z1958,Z3111,Z4128⟩,⟨(R (R Z749 u16 16) u31 31),(R Z2191 u59 59),Z3641,(R (R Z749 u16 16) u31 31)⟩,⟨(R u82 Z1108 82),(R u63 (R u48 Z2385 48) 63),Z3868,(R u82 Z1108 82)⟩⟩,⟨⟨(R u23 Z316 23),(R Z1795 u97 97),Z2794,Z4008⟩,⟨Z547,(R u48 (R u40 Z2019 40) 48),Z3319,Z4158⟩,⟨(R u18 (R u1 Z836 1) 18),(R u48 Z2229 48),Z3718,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u29 Z1247 29),(R Z2513 u50 50),Z3908,(R u29 Z1247 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1271,(R u98 (R u82 Z2577 82) 98),Z3915⟩,⟨Z322,(R u40 (R u34 Z1810 34) 40),Z2805,Z4013⟩,⟨Z557,(R u48 (R u40 Z2028 40) 48),Z3328,Z4163⟩,⟨(R u82 (R u65 Z864 65) 82),(R u48 Z2240 48),Z3739,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 (R u28 Z1401 28) 32),(R (R Z2642 u119 119) u123 123),Z3937⟩,⟨(R u1 Z417 1),Z1880,Z2948,Z4081⟩,⟨(R u29 Z634 29),Z2096,Z3488,(R u29 Z634 29)⟩,⟨(R u23 Z934 23),Z2285,Z3789,(R u23 Z934 23)⟩⟩,⟨⟨(R u1 Z207 1),(R u34 Z1719 34),Z2691,Z3961⟩,⟨Z492,(R u34 Z1911 34),Z3003,(R Z4113 u62 62)⟩,⟨Z710,(R u98 Z2148 98),Z3560,Z710⟩,⟨(R u82 Z1008 82),(R (R Z2354 u14 14) u62 62),Z3832,(R u82 Z1008 82)⟩⟩,⟨⟨Z287,Z1777,(R (R Z2752 u119 119) u125 125),Z3991⟩,⟨Z531,Z1997,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4142⟩,⟨(R u95 Z767 95),Z2200,Z3665,(R u95 Z767 95)⟩,⟨(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55),(R u63 Z2396 63),Z3883,(R (R (R (R u23 Z1151 23) u24 24) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1322 82),Z2594,Z3919⟩,⟨Z333,(R u98 Z1829 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z4036⟩,⟨Z565,Z2064,Z3339,(R Z4167 u62 62)⟩,⟨(R u82 Z902 82),Z2253,Z3749,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 (R u28 Z1413 28) 32),Z2652,(R Z3941 u14 14)⟩,⟨(R u65 Z437 65),Z1887,(R (R Z2961 u123 123) u125 125),Z4095⟩,⟨Z646,Z2106,Z3495,Z646⟩,⟨Z951,(R Z2302 u61 61),Z3800,Z951⟩⟩,⟨⟨(R u65 Z226 65),(R u98 Z1736 98),Z2697,Z3969⟩,⟨(R Z510 u66 66),(R u98 Z1936 98),Z3015,Z4119⟩,⟨(R Z721 u94 94),(R u98 Z2157 98),Z3596,(R Z721 u94 94)⟩,⟨Z1023,Z2364,Z3848,Z1023⟩⟩,⟨⟨Z300,Z1781,(R (R (R Z2779 u22 22) u50 50) u62 62),Z3996⟩,⟨Z539,(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4150⟩,⟨Z808,(R Z2218 u111 111),Z3686,Z808⟩,⟨Z1224,(R u63 Z2402 63),Z3895,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u28 Z1343 28),(R (R Z2615 u55 55) u59 59),Z3926⟩,⟨(R Z347 u87 87),(R Z1850 u104 104),Z2920,Z4043⟩,⟨(R Z615 u92 92),Z2076,Z3422,(R Z615 u92 92)⟩,⟨(R u82 Z909 82),Z2265,Z3762,(R u82 Z909 82)⟩⟩,⟨⟨Z176,(R u29 Z1464 29),(R Z2671 u50 50),(R Z3950 u14 14)⟩,⟨(R u65 Z447 65),Z1894,(R (R (R Z2990 u26 26) u50 50) u62 62),Z4103⟩,⟨Z657,(R Z2115 u97 97),Z3505,Z657⟩,⟨(R Z964 u87 87),Z2320,Z3810,(R Z964 u87 87)⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1742 98),(R (R Z2722 u55 55) u61 61),Z3975⟩,⟨Z518,(R u98 Z1949 98),(R u28 Z3086 28),(R Z4123 u62 62)⟩,⟨Z735,Z2166,Z3633,Z735⟩,⟨Z1059,(R Z2376 u112 112),Z3860,Z1059⟩⟩,⟨⟨(R u23 Z310 23),Z1791,Z2787,Z4005⟩,⟨Z544,(R u40 Z2014 40),(R (R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63) u64 64),Z4155⟩,⟨(R (R Z828 u96 96) u112 112),Z2223,Z3696,(R (R Z828 u96 96) u112 112)⟩,⟨(R (R Z1232 u87 87) u96 96),Z2499,Z3904,(R (R Z1232 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u95 Z1384 95),Z2623,Z3933⟩,⟨(R Z403 u104 104),Z1867,(R (R Z2935 u59 59) u61 61),Z4047⟩,⟨(R u29 Z630 29),Z2089,Z3463,(R u29 Z630 29)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2275 u112 112),Z3773,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u34 (R u1 Z1663 1) 34),Z2680,(R Z3957 u14 14)⟩,⟨Z455,(R Z1903 u97 97),Z2995,Z4109⟩,⟨(R Z668 u93 93),(R u34 Z2125 34),Z3540,(R Z668 u93 93)⟩,⟨(R u28 (R u18 Z985 18) 28),(R (R Z2328 u111 111) u125 125),Z3823,(R u28 (R u18 Z985 18) 28)⟩⟩,⟨⟨Z244,Z1763,Z2736,Z3979⟩,⟨Z525,(R u40 Z1959 40),(R (R Z3118 u123 123) u128 128),Z4129⟩,⟨(R u95 Z753 95),(R Z2193 u59 59),Z3642,(R u95 Z753 95)⟩,⟨(R u82 Z1109 82),(R u63 (R u48 Z2388 48) 63),Z3875,(R u82 Z1109 82)⟩⟩,⟨⟨(R u23 Z317 23),(R Z1796 u97 97),Z2795,Z4009⟩,⟨Z548,(R u48 (R u40 Z2020 40) 48),Z3321,Z4159⟩,⟨(R u18 (R u1 Z838 1) 18),(R u48 Z2230 48),Z3719,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u29 Z1248 29),Z2525,Z3911,(R u29 Z1248 29)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
