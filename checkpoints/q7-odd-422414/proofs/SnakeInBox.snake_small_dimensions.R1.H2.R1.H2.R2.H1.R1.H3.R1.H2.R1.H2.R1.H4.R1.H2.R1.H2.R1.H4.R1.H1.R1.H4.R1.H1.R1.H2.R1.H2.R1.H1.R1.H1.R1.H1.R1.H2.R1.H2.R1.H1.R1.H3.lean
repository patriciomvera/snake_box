import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2524997 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 10603642910) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1466531) (lf 5973286983) (lf 132507057856721)) (node (node (lf 25840603750407) (lf 119859250413626) (lf 25840603750407) (lf 25840603750407)) (lf 6862972516324592599178) (lf 13893189830) (lf 3490077)) (node (lf 83573018345606) (lf 132503030800529) (lf 5973401673) (lf 3408207)) (node (lf 86322065875085) (lf 1531963) (lf 106994141370980030466244642) (lf 3219847))) (node (node (node (lf 4765048839) (lf 1335350) (lf 4765048839) (lf 4765048839)) (lf 56628003282983) (lf 1663051) (lf 1675403389523623988)) (node (node (lf 936836693155217544) (lf 12885835840) (lf 936836693155217544) (lf 936836693155217544)) (lf 11879686285) (lf 132505178595473) (lf 3162411)) (node (lf 7969714099905612644488) (lf 63225878437907) (lf 12765570287405265141786) (lf 3391835)) (node (lf 10551960966121102983182) (lf 35738222026797) (lf 1612345298024710182) (lf 102264245534736))) (node (node (node (lf 900812294652502150) (lf 16107044899) (lf 900812294652502150) (lf 900812294652502150)) (lf 7046832169) (lf 981897982156300426) (lf 1999068)) (node (node (lf 10403111059) (lf 835670) (lf 10403111059) (lf 10403111059)) (lf 11745444006) (lf 102158438020455122562727954) (lf 3473719)) (node (lf 50029859659787) (lf 16443154611) (lf 14832853205) (lf 3506535)) (node (lf 35736342749209) (lf 11806492703664302850080) (lf 1630361895557480490) (lf 10200989720))) (node (node (node (lf 86321394720907) (lf 11677876270) (lf 86321394720907) (lf 86321394720907)) (lf 32438747488267) (lf 15906611405) (lf 3416479)) (node (node (lf 30238650343447) (lf 933989) (lf 30238650343447) (lf 30238650343447)) (lf 62126769446929) (lf 14832836821) (lf 3375425)) (node (lf 120407194820755) (lf 31339772813337) (lf 6376054815) (lf 3375473)) (node (lf 106113677910169) (lf 125358554317000) (lf 15906726093) (lf 10469425180)))) (node (node (node (node (lf 1204363) (lf 113260301500446) (lf 1204363) (lf 1204363)) (lf 1384611) (lf 7047159881) (lf 132506990739664)) (node (node (lf 81605370651179753903570950) (lf 128655343566906) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1417261) (lf 7583965263) (lf 3473695)) (node (lf 31338296188951) (lf 8855234388183685070992) (lf 12691760790363645214744) (lf 3211601)) (node (lf 720662262378037388) (lf 32439015923739) (lf 893029) (lf 3408255))) (node (node (node (lf 11208417415) (lf 12886237248) (lf 11208417415) (lf 11208417415)) (lf 56628003266567) (lf 50033081278475) (lf 2007273)) (node (node (lf 7674638256168252833928) (lf 933955) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433647) (lf 1080978823225868432) (lf 3408175)) (node (lf 7969822190145161560200) (lf 102266662445218) (lf 120410684874907) (lf 3342685)) (node (lf 87971601793174) (lf 35738221977629) (lf 13282128667113555558440) (lf 119856431841296))) (node (node (node (lf 2885804043) (lf 11677384750) (lf 2885804043) (lf 2885804043)) (lf 12416524455) (lf 5436448843) (lf 25636634718)) (node (node (lf 14161240211) (lf 14630559834) (lf 14161240211) (lf 14161240211)) (lf 62125695688749) (lf 14631461010) (lf 3211577)) (node (lf 85232590831888008332066826) (lf 1098979476296319124) (lf 14832853149) (lf 3309929)) (node (lf 2214830105) (lf 12953452704) (lf 129758144315562) (lf 10201251864))) (node (node (node (lf 918828891648401546) (lf 13825065014) (lf 918828891648401546) (lf 918828891648401546)) (lf 90067113590792198824411146) (lf 44535523139655) (lf 3547567)) (node (node (lf 30238650327059) (lf 933990) (lf 30238650327059) (lf 30238650327059)) (lf 132503030849709) (lf 14832803989) (lf 3547567)) (node (lf 120409073868947) (lf 35737953542169) (lf 6241787937) (lf 3539313)) (node (lf 106113677893777) (lf 56630687948871) (lf 132507057627309) (lf 113260167282716)))) (node (node (node (node (lf 1105927) (lf 15369224222) (lf 1105927) (lf 1105927)) (lf 1482921) (lf 14564270279) (lf 1085497268139327664)) (node (node (lf 44533509398543) (lf 113262583201856) (lf 44533509398543) (lf 44533509398543)) (lf 4094042157) (lf 7583965257) (lf 3178789)) (node (lf 84122774184073) (lf 1466419) (lf 1794139) (lf 3359063)) (node (lf 990878240020267148) (lf 1414162721943142426) (lf 1941733) (lf 3539327))) (node (node (node (lf 9740205152083657170950) (lf 1335382) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 96218610196615) (lf 99740291233316286277107722) (lf 1908921)) (node (node (lf 5570224147) (lf 15369617486) (lf 5570224147) (lf 5570224147)) (lf 25841409253391) (lf 63228026200147) (lf 3522863)) (node (lf 32437673631771) (lf 3825639475) (lf 120410617757850) (lf 3514795)) (node (lf 10738720918) (lf 1581121) (lf 15638012073) (lf 128652524994576))) (node (node (node (lf 5033517067) (lf 113261375242286) (lf 5033517067) (lf 5033517067)) (lf 11879653513) (lf 7315529805) (lf 3162371)) (node (node (lf 99516339658901) (lf 131956025983066) (lf 99516339658901) (lf 99516339658901)) (lf 35737416622097) (lf 7852433491) (lf 3391803)) (node (lf 102815008792731) (lf 30239992635415) (lf 778331) (lf 3457387)) (node (lf 2214797329) (lf 614467) (lf 62129722712141) (lf 10201382936))) (node (node (node (lf 25839664226315) (lf 1876022) (lf 25839664226315) (lf 25839664226315)) (lf 96218878664843) (lf 12322848423588720623686) (lf 3244303)) (node (lf 47830836371463) (lf 106114751783057) (lf 48934106488855) (lf 3260741)) (node (lf 8043618171440365453450) (lf 106115288703129) (lf 12986931216839938277408) (lf 3178869)) (node (lf 864779649745617040) (lf 98530627489893313900199942) (lf 62129722695761) (lf 15369207836)))) (node (node (node (node (lf 2617368583) (lf 10604134430) (lf 2617368583) (lf 2617368583)) (lf 1876149) (lf 15638077641) (lf 1666395641519816754)) (node (node (lf 97316510998665) (lf 15369502784) (lf 97316510998665) (lf 97316510998665)) (lf 7315234829) (lf 132505178595533) (lf 3309861)) (node (lf 119307817394327) (lf 63225475784723) (lf 50033349713947) (lf 3490135)) (node (lf 18144022454287) (lf 12550750362) (lf 57731273252903) (lf 9663963152))) (node (node (node (lf 92919001391241) (lf 835619) (lf 92919001391241) (lf 92919001391241)) (lf 3288670247) (lf 129207314800843) (lf 134155989614776)) (node (node (lf 10134659219) (lf 13825359950) (lf 10134659219) (lf 10134659219)) (lf 1360112928808026126) (lf 63227757748243) (lf 3309875)) (node (lf 50031738724379) (lf 7852204085) (lf 6241869853) (lf 3342691)) (node (lf 18144022470673) (lf 35737953509409) (lf 58830516477995) (lf 86871619387416))) (node (node (node (lf 11476885643) (lf 15369355310) (lf 11476885643) (lf 11476885643)) (lf 1400875) (lf 15906480331) (lf 3260675)) (node (node (lf 954862087519248530) (lf 15704342629) (lf 954862087519248530) (lf 954862087519248530)) (lf 62126769446957) (lf 14564368595) (lf 3244349)) (node (lf 102814874558603) (lf 1396146674501730326) (lf 6376087639) (lf 3244397)) (node (lf 88521357631641) (lf 1679561) (lf 13429734148748914294828) (lf 86871887822876))) (node (node (node (lf 43433863553039) (lf 933942) (lf 43433863553039) (lf 43433863553039)) (lf 102816082649227) (lf 114363102478534) (lf 3162391)) (node (lf 84023517438318590189256710) (lf 132504104607917) (lf 12617996333166656798742) (lf 3211591)) (node (lf 51131384569883) (lf 12953526441) (lf 1859683) (lf 3342709)) (node (lf 417827) (lf 13826064583) (lf 13577380161132188991568) (lf 10469916700))))) (node (node (node (node (node (lf 1138823) (lf 102265185058846) (lf 1138823) (lf 1138823)) (lf 1859747) (lf 7047028807) (lf 132507057856689)) (node (node (lf 43432789794823) (lf 12483076154) (lf 43432789794823) (lf 43432789794823)) (lf 8633913991695816810658) (lf 1712209) (lf 3359007)) (node (lf 86871620378758) (lf 132504104607889) (lf 5973401625) (lf 3440975)) (node (lf 121506572230805) (lf 33539064487979) (lf 15302680738) (lf 3416479))) (node (node (node (lf 10134560903) (lf 12482723875) (lf 10134560903) (lf 10134560903)) (lf 56628540153895) (lf 50033081294923) (lf 2007253)) (node (node (lf 936845489248239752) (lf 704579) (lf 936845489248239752) (lf 936845489248239752)) (lf 15906250925) (lf 132505178579089) (lf 3244331)) (node (lf 7969822190145161576596) (lf 92484965266054652776169490) (lf 121510733439179) (lf 3440987)) (node (lf 10551960966121102950414) (lf 35738222026781) (lf 1908841) (lf 105562780467216))) (node (node (node (lf 1138699) (lf 16107462768) (lf 1138699) (lf 1138699)) (lf 7046897705) (lf 1053955576194228362) (lf 1933532)) (node (node (lf 12013723795) (lf 15704342614) (lf 12013723795) (lf 12013723795)) (lf 1450033) (lf 120410819158163) (lf 3506487)) (node (lf 50031738740763) (lf 12416622741) (lf 121510733455517) (lf 3178857)) (node (lf 2214846489) (lf 106115221553312) (lf 130307900137643) (lf 102264782405656))) (node (node (node (lf 95117487743115) (lf 12482723894) (lf 95117487743115) (lf 95117487743115)) (lf 58827831894059) (lf 14832738445) (lf 3449251)) (node (node (lf 47830836387863) (lf 1876082) (lf 47830836387863) (lf 47830836387863)) (lf 91882494649641645356941328) (lf 16443449557) (lf 3473729)) (node (lf 102815008776331) (lf 35737953558569) (lf 6375989279) (lf 3457393)) (node (lf 106113677910161) (lf 1630279) (lf 15906726061) (lf 102265050841116)))) (node (node (node (node (lf 1335435) (lf 10603905054) (lf 1335435) (lf 1335435)) (lf 1417379) (lf 5973286921) (lf 132506990739632)) (node (node (lf 81605370723237347941498886) (lf 131953878499386) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 3288703019) (lf 5436465169) (lf 3490079)) (node (lf 48929945346057) (lf 8855301943827497320592) (lf 14564368537) (lf 3162451)) (node (lf 8117288054694580748428) (lf 1414163272303001642) (lf 958565) (lf 3441023))) (node (node (node (lf 13355901063) (lf 13825064995) (lf 13355901063) (lf 13355901063)) (lf 56628540137479) (lf 58829174300683) (lf 2007257)) (node (node (lf 1204243) (lf 13825130574) (lf 1204243) (lf 1204243)) (lf 26941189349415) (lf 1728595) (lf 3440943)) (node (lf 1269787) (lf 98968060313746) (lf 120960977617098) (lf 3318163)) (node (lf 87971601793174) (lf 35738221912093) (lf 13282160193960214593576) (lf 9664503824))) (node (node (node (lf 5033287691) (lf 102266258800686) (lf 5033287691) (lf 5033287691)) (lf 11342766217) (lf 6241755211) (lf 1056881)) (node (node (lf 14161436819) (lf 15369715802) (lf 14161436819) (lf 14161436819)) (lf 35737416622121) (lf 1744981) (lf 3277113)) (node (lf 85232590957988797898440714) (lf 31339772796967) (lf 14832803997) (lf 3342697)) (node (lf 35736342732817) (lf 106115221553312) (lf 1062978719843958954) (lf 119856968712216))) (node (node (node (lf 918828892453707914) (lf 704566) (lf 918828892453707914) (lf 918828892453707914)) (lf 90068884478223274941366282) (lf 44535523139599) (lf 3383707)) (node (node (lf 47830836371475) (lf 131957099724906) (lf 47830836371475) (lf 47830836371475)) (lf 106114751783081) (lf 16443416725) (lf 3178821)) (node (lf 120409073868939) (lf 35737953443865) (lf 8657772625) (lf 3391859)) (node (lf 106113677861009) (lf 47834057990151) (lf 15906480301) (lf 10469687324)))) (node (node (node (node (lf 1543577607) (lf 10604036126) (lf 1543577607) (lf 1543577607)) (lf 1876137) (lf 15638012103) (lf 64329148424243)) (node (node (lf 82209907429036952849072140) (lf 12885606464) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 3288702989) (lf 5436416017) (lf 3195173)) (node (lf 101715094462613) (lf 32439284441139) (lf 51133398278219) (lf 3408215)) (node (lf 990879889489035404) (lf 102816351084699) (lf 2007269) (lf 83572547584016))) (node (node (node (lf 84122371432583) (lf 14630469667) (lf 84122371432583) (lf 84122371432583)) (lf 95668787273890) (lf 120410416455883) (lf 16443580633)) (node (node (lf 3422773267) (lf 13825261646) (lf 3422773267) (lf 3422773267)) (lf 1360113478899417126) (lf 63227623530515) (lf 3244337)) (node (lf 50029859676187) (lf 4094074931) (lf 1810525) (lf 3539297)) (node (lf 10671571094) (lf 35738222010417) (lf 1080992018976014504) (lf 131951059927056))) (node (node (node (lf 10403029131) (lf 11677646894) (lf 10403029131) (lf 10403029131)) (lf 15637815465) (lf 7315628109) (lf 3187075)) (node (node (lf 117108525703317) (lf 14630666330) (lf 117108525703317) (lf 117108525703317)) (lf 62126769446959) (lf 6241853525) (lf 3473723)) (node (lf 120407194837147) (lf 11437233557518980268054) (lf 778327) (lf 3506539)) (node (lf 4362346521) (lf 680003) (lf 62129722712109) (lf 128653061865496))) (node (node (node (lf 25839664226311) (lf 835638) (lf 25839664226311) (lf 25839664226311)) (lf 129204361732267) (lf 12322848423588720623630) (lf 3375377)) (node (lf 47832447049751) (lf 132504104607919) (lf 47834326425623) (lf 3293509)) (node (lf 1286173) (lf 12953526453) (lf 12987084340327049003040) (lf 3195253)) (node (lf 864779649611399312) (lf 98531217785703672605851654) (lf 62129722695729) (lf 10469818396)))) (node (node (node (node (lf 4764852231) (lf 11677319203) (lf 4764852231) (lf 4764852231)) (lf 1026919682631073954) (lf 14027399305) (lf 1666395641519685682)) (node (node (lf 97317584773257) (lf 12885737536) (lf 97317584773257) (lf 97317584773257)) (lf 11879686315) (lf 114912858316945) (lf 3326245)) (node (lf 119307280507017) (lf 32439284424723) (lf 12765570287955625001034) (lf 3211609)) (node (lf 18144022421519) (lf 102816283967642) (lf 1612345848116297798) (lf 10939924496))) (node (node (node (lf 110511187435657) (lf 1335398) (lf 110511187435657) (lf 110511187435657)) (lf 3825541159) (lf 120410416439435) (lf 16443613405)) (node (node (lf 10403094675) (lf 14630469718) (lf 10403094675) (lf 10403094675)) (lf 96768768688294) (lf 63228026183699) (lf 3359031)) (node (lf 32437673615379) (lf 7852236853) (lf 6241820701) (lf 3408231)) (node (lf 35736342749213) (lf 11806492703664571351088) (lf 1630362445917470794) (lf 10200834072))) (node (node (node (lf 13624369291) (lf 11677777966) (lf 13624369291) (lf 13624369291)) (lf 32438747504683) (lf 13758980237) (lf 3293443)) (node (node (lf 1237015) (lf 15705350250) (lf 1237015) (lf 1237015)) (lf 35737416572945) (lf 14832804051) (lf 3277117)) (node (lf 120407060603019) (lf 1396146124410372118) (lf 6376087631) (lf 3309933)) (node (lf 88521357631633) (lf 1745097) (lf 16175177963) (lf 10469269532))) (node (node (node (lf 25840603750411) (lf 105565599039546) (lf 25840603750411) (lf 25840603750411)) (lf 129205167055019) (lf 114363102478534) (lf 3490073)) (node (lf 87421443301523) (lf 132503030833297) (lf 12617996332616565440534) (lf 3342663)) (node (lf 51131384569869) (lf 12953526425) (lf 63229100089443) (lf 3252619)) (node (lf 811043) (lf 13423403142) (lf 13577380161132188991536) (lf 10603487262))))) (node (node (node (node (node (lf 1204359) (lf 105563719991326) (lf 1204359) (lf 1204359)) (lf 434221) (lf 5973352521) (lf 132507057660081)) (node (node (lf 43433863536647) (lf 15369453626) (lf 43433863536647) (lf 43433863536647)) (lf 8633859947400709554314) (lf 5436465229) (lf 3408159)) (node (lf 86871553228934) (lf 7084346957107568115856) (lf 5973385241) (lf 3457359)) (node (lf 121506572230797) (lf 33539064487963) (lf 827491) (lf 3359103))) (node (node (node (lf 11208302727) (lf 12483584058) (lf 11208302727) (lf 11208302727)) (lf 30239724199943) (lf 58829979623499) (lf 2007221)) (node (node (lf 936845490254913676) (lf 14630469699) (lf 936845490254913676) (lf 936845490254913676)) (lf 15906218125) (lf 132505178546321) (lf 3309867)) (node (lf 7969822186296669536392) (lf 92487031301390908245950482) (lf 121510733439131) (lf 3490139)) (node (lf 10551960965571011592206) (lf 33539064504349) (lf 62129454243913) (lf 113259361976336))) (node (node (node (lf 1006739467) (lf 933923) (lf 1006739467) (lf 1006739467)) (lf 7046766601) (lf 1053962173263995018) (lf 16376496348)) (node (node (lf 14161207443) (lf 16107044950) (lf 14161207443) (lf 14161207443)) (lf 35737416622125) (lf 14228807826) (lf 3522871)) (node (lf 50031738707987) (lf 16443187381) (lf 14832853197) (lf 3211625)) (node (lf 2214846481) (lf 12953518256) (lf 129758144512202) (lf 105563317338136))) (node (node (node (lf 95118293082253) (lf 12885426230) (lf 95118293082253) (lf 95118293082253)) (lf 58827026554891) (lf 15906480269) (lf 3482023)) (node (node (lf 30238247673863) (lf 15704342630) (lf 30238247673863) (lf 30238247673863)) (lf 106114751783085) (lf 14564368533) (lf 3506497)) (node (lf 120407194820747) (lf 35737953558553) (lf 6241853521) (lf 3482023)) (node (lf 88521223381137) (lf 47834058006599) (lf 16175177933) (lf 105563585773596)))) (node (node (node (node (lf 1335443) (lf 119857371365406) (lf 1335443) (lf 1335443)) (lf 1482915) (lf 7047028745) (lf 132506990543024)) (node (node (lf 1187857) (lf 12483182650) (lf 1187857) (lf 1187857)) (lf 4094009387) (lf 62127843434513) (lf 3522847)) (node (lf 48932092911641) (lf 8855301943827497287824) (lf 14564270233) (lf 3277139)) (node (lf 990879889489084564) (lf 1414163272303001626) (lf 1876195) (lf 3473791))) (node (node (node (lf 13356032135) (lf 13825761358) (lf 13356032135) (lf 13356032135)) (lf 88859811084653856798556166) (lf 58829979607051) (lf 2007225)) (node (node (lf 1812127763) (lf 119860592590926) (lf 1812127763) (lf 1812127763)) (lf 26941189349391) (lf 50033618231379) (lf 3457327)) (node (lf 17044376608787) (lf 102266595197074) (lf 120960977617050) (lf 3375457)) (node (lf 87971601793174) (lf 11658617006051033448476) (lf 16175145161) (lf 15369109520))) (node (node (node (lf 2885902347) (lf 105564793733166) (lf 2885902347) (lf 2885902347)) (lf 15637749927) (lf 7315497035) (lf 8657969217)) (node (node (lf 7748434236364146507923) (lf 14630568026) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 26941189333009) (lf 5973385299) (lf 3309881)) (node (lf 87421711769747) (lf 31339772796951) (lf 14832738461) (lf 3391851)) (node (lf 2214830097) (lf 106115221553312) (lf 129207784521898) (lf 10201374744))) (node (node (node (lf 918828892453732493) (lf 14630469686) (lf 918828892453732493) (lf 918828892453732493)) (lf 90068884532266470469812234) (lf 44535523106831) (lf 3326217)) (node (node (lf 47832446984211) (lf 15704408170) (lf 47832446984211) (lf 47832446984211)) (lf 97318524493969) (lf 48934106587207) (lf 3195205)) (node (lf 6862900449933387776138) (lf 11511025036863824265240) (lf 5973352481) (lf 3424627)) (node (lf 725166411895472272) (lf 56630151012359) (lf 8855504637150434525356) (lf 119857237147676)))) (node (node (node (node (lf 4764803079) (lf 128653464518686) (lf 4764803079) (lf 4764803079)) (lf 1482925) (lf 13490512009) (lf 63228563054643)) (node (node (lf 82209907429036952849072136) (lf 119859653066816) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7315267629) (lf 7583965201) (lf 3227941)) (node (lf 119307280507029) (lf 63225610018867) (lf 51133398278171) (lf 3424599)) (node (lf 1302559) (lf 12550815914) (lf 57731273482311) (lf 85771570872336))) (node (node (node (lf 92919001325703) (lf 14631067738) (lf 92919001325703) (lf 92919001325703)) (lf 92370185240710) (lf 129206509478091) (lf 16443580601)) (node (node (lf 5570256915) (lf 128656685744206) (lf 5570256915) (lf 5570256915)) (lf 1360113478899417102) (lf 63228026216531) (lf 3162419)) (node (lf 32437539397651) (lf 7852171315) (lf 6241869909) (lf 3162467)) (node (lf 1318945) (lf 35738222010401) (lf 1925227) (lf 9664610320))) (node (node (node (lf 11476770955) (lf 119858445107246) (lf 11476770955) (lf 11476770955)) (lf 12416524425) (lf 14027432139) (lf 3195139)) (node (node (lf 954848893111279762) (lf 835685) (lf 954848893111279762) (lf 954848893111279762)) (lf 62125695688721) (lf 7852466261) (lf 3506491)) (node (lf 102814874558611) (lf 1396146674501828646) (lf 778319) (lf 3539307)) (node (lf 4362346513) (lf 811075) (lf 62129722466349) (lf 131951596797976))) (node (node (node (lf 25840603766799) (lf 15704342582) (lf 25840603766799) (lf 25840603766799)) (lf 102815948431499) (lf 12322848423588720590862) (lf 3457297)) (node (lf 47832446984199) (lf 132503030849681) (lf 12617996333166656897094) (lf 3342661)) (node (lf 33537051025429) (lf 12416622745) (lf 12987084340327048937504) (lf 3277173)) (node (lf 319523) (lf 98531217821732469624815622) (lf 62129722499121) (lf 128653330300956)))) (node (node (node (node (lf 2617434119) (lf 11678277678) (lf 2617434119) (lf 2617434119)) (lf 1368103) (lf 15638143177) (lf 1666395090623021106)) (node (node (lf 114910844690577) (lf 128655746220096) (lf 114910844690577) (lf 114910844690577)) (lf 11611234445) (lf 132505178595529) (lf 3162407)) (node (lf 119309428007049) (lf 63225878470707) (lf 12765570287955625000986) (lf 3293529)) (node (lf 17044242358287) (lf 102816283967642) (lf 1612345848116297766) (lf 95667175669776))) (node (node (node (lf 110512261243017) (lf 15704342563) (lf 110512261243017) (lf 110512261243017)) (lf 7046766631) (lf 129206509461643) (lf 16376496348)) (node (node (lf 12013707411) (lf 827478) (lf 12013707411) (lf 12013707411)) (lf 11812593834) (lf 102157552558725185994768402) (lf 3408183)) (node (lf 50029859659795) (lf 12416622771) (lf 6241755165) (lf 3424615)) (node (lf 2214846493) (lf 11806492703664571351072) (lf 1630362445917470762) (lf 10939990040))) (node (node (node (lf 13624500363) (lf 128654538260526) (lf 13624500363) (lf 13624500363)) (lf 58827026571307) (lf 14832771277) (lf 3326211)) (node (node (lf 17044108140563) (lf 16107044965) (lf 17044108140563) (lf 17044108140563)) (lf 62126769446953) (lf 16443416787) (lf 3309885)) (node (lf 120409073885339) (lf 1515577) (lf 6376087583) (lf 3342701)) (node (lf 106113677910173) (lf 1745101) (lf 132507057873101) (lf 10940022812))) (node (node (node (lf 43432789794827) (lf 113262180548666) (lf 43432789794827) (lf 43432789794827)) (lf 129204361715851) (lf 13960339658) (lf 3162395)) (node (lf 87421443301511) (lf 106114751733905) (lf 1777753) (lf 3162443)) (node (lf 85837127663781805736280076) (lf 12416524441) (lf 106993846205060452603936802) (lf 3449251)) (node (lf 1368227) (lf 1646665) (lf 13577380161132188794928) (lf 10940039198))))) (node (node (node (node (node (lf 1335431) (lf 10603749406) (lf 1335431) (lf 1335431)) (lf 10773348927599370633250) (lf 7047094345) (lf 132506789224625)) (node (node (lf 43433863667727) (lf 12483084346) (lf 43433863667727) (lf 43433863667727)) (lf 8633913990596238000266) (lf 5436465225) (lf 3440927)) (node (lf 1253401) (lf 8855301943827497320616) (lf 5973286937) (lf 3490127)) (node (lf 121506572181645) (lf 33539064422427) (lf 860261) (lf 3383707))) (node (node (node (lf 13355786375) (lf 12885426211) (lf 13355786375) (lf 13355786375)) (lf 56628540203047) (lf 58829979639883) (lf 16443416757)) (node (node (lf 936845490254913672) (lf 835651) (lf 936845490254913672) (lf 936845490254913672)) (lf 1062946280693907596) (lf 941365585509941392) (lf 3359023)) (node (lf 7969822190145161576584) (lf 102816485367955) (lf 121510733373595) (lf 3244381)) (node (lf 88521357615255) (lf 33539064438813) (lf 62129454243881) (lf 9664380944))) (node (node (node (lf 1812062219) (lf 1335410) (lf 1812062219) (lf 1812062219)) (lf 11879653543) (lf 1679437) (lf 1056863)) (node (node (lf 12013756563) (lf 933974) (lf 12013756563) (lf 12013756563)) (lf 26941189365777) (lf 119860996235410) (lf 3178809)) (node (lf 50031738707979) (lf 16443154581) (lf 121510733389981) (lf 3260777)) (node (lf 4362346527) (lf 12953518240) (lf 129758144512170) (lf 113259898847256))) (node (node (node (lf 112710479126669) (lf 548918) (lf 112710479126669) (lf 112710479126669)) (lf 58827831861259) (lf 1695823) (lf 3514795)) (node (node (lf 47832447000599) (lf 16107044966) (lf 47832447000599) (lf 47832447000599)) (lf 97318524526737) (lf 16443482325) (lf 3522881)) (node (lf 120409073901723) (lf 31339772715033) (lf 6241853473) (lf 3506545)) (node (lf 106113677893785) (lf 56630687899719) (lf 16175177901) (lf 10469531676)))) (node (node (node (node (lf 89070240874630) (lf 10604027934) (lf 89070240874630) (lf 89070240874630)) (lf 1417385) (lf 14027399367) (lf 132506722107568)) (node (node (lf 44532435656719) (lf 12885450816) (lf 44532435656719) (lf 44532435656719)) (lf 7315234859) (lf 7583965261) (lf 3293473)) (node (lf 84628054252200188107210772) (lf 8855301943827363070096) (lf 119311240331416) (lf 3342675)) (node (lf 990879889489084556) (lf 1414163272302936090) (lf 1908965) (lf 3506559))) (node (node (node (lf 891803995751907463) (lf 704547) (lf 891803995751907463) (lf 891803995751907463)) (lf 88859811120682653817520134) (lf 99740291179273090748661770) (lf 1908953)) (node (node (lf 3422740499) (lf 13825253454) (lf 3422740499) (lf 3422740499)) (lf 26941189316623) (lf 63227757764691) (lf 3506479)) (node (lf 17044376608779) (lf 1482805) (lf 120960977551514) (lf 3490145)) (node (lf 10738720922) (lf 11658630518499183001628) (lf 16175145129) (lf 9664512016))) (node (node (node (lf 5033385995) (lf 11677491246) (lf 5033385995) (lf 5033385995)) (lf 12416589993) (lf 6241787981) (lf 1056833)) (node (node (lf 86321931657363) (lf 128657491050586) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688745) (lf 6241820755) (lf 3359035)) (node (lf 87421711769739) (lf 31339772698647) (lf 995415378645057692) (lf 3441003)) (node (lf 4362346525) (lf 581699) (lf 1941613) (lf 15369175064))) (node (node (node (lf 17043571204107) (lf 827446) (lf 17043571204107) (lf 17043571204107)) (lf 102816082665643) (lf 43435743043599) (lf 3211535)) (node (node (lf 30238650327047) (lf 16107061360) (lf 30238650327047) (lf 30238650327047)) (lf 132503030849705) (lf 48934106587159) (lf 3227973)) (node (lf 8043492070650799079562) (lf 11511056563710483300376) (lf 12987084340327049003088) (lf 3506547)) (node (lf 864779649745649808) (lf 56630687883271) (lf 1974385) (lf 10469810204)))) (node (node (node (node (lf 1543626759) (lf 131951999451166) (lf 1543626759) (lf 1543626759)) (lf 1876141) (lf 14564335817) (lf 1666395641519816786)) (node (node (lf 82209907429036952849055752) (lf 12885729344) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7315365933) (lf 101553901283135817486237712) (lf 3260709)) (node (lf 101715631349911) (lf 63225878454323) (lf 51133398212635) (lf 3473751)) (node (lf 18144022454295) (lf 12550815898) (lf 57731273482279) (lf 86871082516496))) (node (node (node (lf 110511187370119) (lf 1335397) (lf 110511187370119) (lf 110511187370119)) (lf 1384489) (lf 129207314784459) (lf 16443449529)) (node (node (lf 5570453523) (lf 131955220676686) (lf 5570453523) (lf 5570453523)) (lf 1360113478899384334) (lf 50033618214931) (lf 3277107)) (node (lf 32437539397643) (lf 4094107701) (lf 6241869901) (lf 3309923)) (node (lf 18144022470681) (lf 35738221944865) (lf 59930564976683) (lf 85772107743256))) (node (node (node (lf 13624254603) (lf 11677769774) (lf 13624254603) (lf 13624254603)) (lf 8560118009301034123400) (lf 14832738507) (lf 3227907)) (node (node (lf 954862087250813074) (lf 1876070) (lf 954862087250813074) (lf 954862087250813074)) (lf 35737416605713) (lf 7852499029) (lf 3522875)) (node (lf 120407060603027) (lf 1396146674501828630) (lf 778271) (lf 3178861)) (node (lf 87045020344130017658339344) (lf 11953940565911115726914) (lf 13429720636300764741676) (lf 10201481240))) (node (node (node (lf 43432789811215) (lf 16107044918) (lf 43432789811215) (lf 43432789811215)) (lf 129205167038635) (lf 12322848423038629232654) (lf 3490065)) (node (lf 84022336846697872777953286) (lf 106114751766673) (lf 12617996333166656897046) (lf 3162439)) (node (lf 51129237069837) (lf 106115288604825) (lf 12987084340326780502048) (lf 3309941)) (node (lf 352291) (lf 113812943986823) (lf 62129454063665) (lf 131951865233436)))) (node (node (node (node (lf 4764917767) (lf 442403) (lf 4764917767) (lf 4764917767)) (lf 30239724216359) (lf 8560262142083443769480) (lf 2007157)) (node (node (lf 792721505079361672) (lf 131954281152576) (lf 792721505079361672) (lf 792721505079361672)) (lf 15906218155) (lf 114912858284177) (lf 3309863)) (node (lf 6789122479188201341064) (lf 63225610002451) (lf 12765570287955624935450) (lf 3359067)) (node (lf 10551960966121102983190) (lf 35738222026805) (lf 1612345848116068390) (lf 9664118800))) (node (node (node (lf 900812294115631238) (lf 15704809578) (lf 900812294115631238) (lf 900812294115631238)) (lf 3825606697) (lf 129207314768011) (lf 1999084)) (node (node (lf 14161191059) (lf 1876054) (lf 14161191059) (lf 14161191059)) (lf 11812593830) (lf 102158438002440724053245970) (lf 3424567)) (node (lf 32437673615371) (lf 12148170901) (lf 12839352759550854397980) (lf 3457383)) (node (lf 18144022437905) (lf 11806492703664571285536) (lf 1630362445917274154) (lf 95667712540696))) (node (node (node (lf 909820593553113227) (lf 131953073193006) (lf 909820593553113227) (lf 909820593553113227)) (lf 58827831877675) (lf 15906513101) (lf 3350935)) (node (node (lf 30238247673875) (lf 16108003440) (lf 30238247673875) (lf 30238247673875)) (lf 62125695639569) (lf 14295916693) (lf 3350935)) (node (lf 102815008776339) (lf 35737953558581) (lf 6376054863) (lf 3285391)) (node (lf 88521357598865) (lf 1876181) (lf 132507057873069) (lf 95667980976156))) (node (node (node (lf 43433863536651) (lf 12482953274) (lf 43433863536651) (lf 43433863536651)) (lf 129205167022219) (lf 13960339654) (lf 3244315)) (node (lf 86871620378770) (lf 132504104607913) (lf 5973401685) (lf 3342667)) (node (lf 121506840682651) (lf 864792845361676440) (lf 106994141352965631956762658) (lf 3187075)) (node (lf 1400995) (lf 5436416071) (lf 13577380161131920359472) (lf 95668115193886))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2132478c5890bad 0x1e8a479c2d505c2 0x23ce479879d05a6 0x122447ac55508e1) (w 0x23e620b83e091ef 0x23ee240840f08f9 0x1a0a47ec0750569 0x23fe37086838f0e)) (q (w 0x1b82480c77d0d55 0x50c0cf49038f0e 0x241e0608396920b 0x1b9a484c49b08f9) (w 0x4ac1cb46e78cd2 0x1a9e3c386a69217 0x24360e385570aed 0x243e4668143110d))) (q (q (w 0x68c488c6830e59 0x19ac3c286489227 0x24563c3872c8cd7 0x192439687870f09) (w 0x1b3a48cc577122f 0x12543d746cf8f0e 0x12543cb491b91ce 0x1cac34c491d902e)) (q (w 0x247e1eb82070de6 0x168439fc6650e7d 0x248e21c852a9243 0x24963c287870ec1) (w 0x249e24d849f07c1 0x1a3220dc41b005d 0x1dec3ac49298cd2 0x175e1eb85d70dde)))) (q (q (q (w 0xb0233bc7310ced 0x89c159492b84f6 0x24be3538760925b 0x1fda498c2d30781) (w 0x1922499c8d10a72 0x19a43c849358f1e 0x1a3634689378c92 0x24e635687650d11)) (q (w 0x1fda49dc3e30901 0x9ec401493d8746 0x3f40d8493f8ffe 0x12540e885769283) (w 0x15442a988ba9287 0x251e0a181a0928b 0x1ad24a4c2630569 0x81c19286910efe))) (q (q (w 0x1ad649c81a0864b 0x252e0e180e10345 0x1b824a6c29f0c7d 0x176c304494f8d9e) (w 0x1fa421c87f492a3 0x176c2e249538fda 0x255e1b8821a92ab 0x1cba4acc831001d)) (q (w 0x2576372895b8e62 0x1d94382495f8aea 0x258632788048e0b 0x1abc383c7310e0d) (w 0x259633186be92c7 0x20324b3c9110ae9 0x1e1c38f49698ab2 0x1b524b5c72d0e3f))))) (q (q (q (q (w 0x1e0c368496d8cce 0x25b64b6872492df 0x22524b8c64f10f5 0x20d400749738c9e) (w 0x257e4af83be906b 0x3a414c829001d 0x5340a78825904a 0x1e2e3c5864892eb)) (q (w 0xf2249bc9370d89 0x255a4bbc6430546 0x10cc297495786ee 0x199435649798a8a) (w 0x1b8e37182b712f7 0x1b8435dc7870d75 0x199c361497d86b2 0x1c524bfc68b06b2))) (q (q (w 0x260634387158efa 0x1a1a388c7870e21 0x19a43b4478792ca 0x30408249838bfe) (w 0x2086410800e930b 0x192435687650f19 0x1ac24c3c2b70d5b 0x262e15b89898cd2)) (q (w 0xf224c6c7150e05 0x15141f0498f85ca 0x264e388872c9323 0x199c345499589f2) (w 0x1b243c086928ccf 0x58c007468b840e 0x22fc418821a8d93 0x266637583d6932f)))) (q (q (q (w 0x266e0ff82010729 0x26762c885930c7d 0x1a6a4abc99b12ae 0x14ba32fc2070cbe) (w 0x314296469b8876 0x267e07d81ac9337 0x20c436449a182be 0x268e0b381b28d93)) (q (w 0x20d24d2c55310fd 0x269e0b3816302be 0xf124d4c27b0b91 0x1b8c1df49ab85e6) (w 0x26be2a98574935b 0x1c4c4d8c7830e41 0x26d638286889367 0x240435f49b788ea))) (q (q (w 0x26e617c83c89203 0x22ea4b4c9691015 0x25a64b485610aba 0x1e124ddc4b51199) (w 0x240e32483bf1206 0x26f644383a30fe5 0x26fe3fc83a31119 0x270644a84b51141)) (q (w 0x3a40ec81d001d 0x155c405482d905a 0x15ec40a49c38aa6 0xaf24e3c819138b) (w 0x24e40d149c984f2 0x4c43f949cb856e 0x1e3a4e6c8871026 0x1a340d1478f8e62)))))) (q (q (q (q (q (w 0x105c20e860e939f 0x105c22a84a893a3 0x1d8a4e9c47f0902 0xf7425447638cca) (w 0x98c1c749d587b6 0x276616883c093af 0x7b24edc77d0ed9 0x173c30549dd82ba)) (q (w 0x27860ec81ac93bf 0x14b429884570885 0x2796127830493c7 0x279e43682271199) (w 0x11fa4f4c1d50f2d 0xcf41cb49eb8906 0x27be4a7838c93db 0xae24f8c24f132d))) (q (q (w 0x1dfc32849f39202 0x81c000869113eb 0x27e612e826513ef 0xae24fdc7830ed5) (w 0x139406c49fd84c6 0x194c328800093ff 0x194e20783fa8ca3 0x280600180090201)) (q (w 0x54c501c1dd035d 0x281e18e88c6940b 0x28040d94a0986b6 0x2836015847e9417) (w 0x266e0b0899b0365 0x11f2507c1651415 0xa1a329c4810ca6 0x1e0c3544a118536)))) (q (q (q (w 0xb0450882be9427 0x23041138852942b 0x7f40ff82c0942f 0xe3a50aca151433) (w 0x7f4119494f929e 0x89c16087fe8467 0x12741f04a1b843a 0x287e18e8390943b)) (q (w 0x6ca334c6690dad 0x89c2d046d781b6 0x80c2c685829443 0x16402d85cc9447) (w 0x289e2e785c6944b 0x129a514c4390901 0x28ae305860d0832 0x10e4516c5531155))) (q (q (w 0x171a517c555128a 0x187c31e4a318bb6 0x28d601682be9467 0x28de32184e70a9d) (w 0x18fa51cc27b0579 0x187c3204a37946e 0x28f62ed863c9477 0xa0251fc55310d5)) (q (w 0x283c0b3800f146a 0x77c04e852f1336 0x17841f084a90a82 0x7fc2c885e30bb6) (w 0x11f420785cd0b8a 0x15044c84a0f8902 0x283a520c52b1323 0x283e4a28a2f1446))))) (q (q (q (q (w 0x283c516c5551459 0x154c4ac4a0f9386 0x12045164a438056 0x6c40b281611486) (w 0x251451789c3035e 0x3140d64a0f941e 0x29161a08640945f 0x28ca3b5ca130ed5)) (q (w 0x28ea519c6170b9e 0x5a42964a478a66 0x292e21d85309493 0xaf2526c7650ea1) (w 0x190c527c29f0546 0x294e12382bc94a3 0xb0412380290469 0x1641604a55857a))) (q (q (w 0x11643214a57942a 0x296e18e838c94b3 0x207252ec4e30c81 0x1d3252fc00f1432) (w 0x298e35e8a618f06 0x1684532c57b118d 0xe4436886610e76 0x2304429822704c6)) (q (w 0x2694016831d14ae 0x4ac0b2816712b2 0xf8c4e1899b0a5e 0x12044638a0f1186) (w 0x26444358945145a 0x11f42078945117e 0x1b462a98a2d0902 0x11fa39dc4dd0989)))) (q (q (q (w 0x18142f64a67893a 0xa1431f82bf14d3 0x11fc19582150682 0x30c0078a430052) (w 0x10cc50783970732 0x59c0d988bf0876 0x25144e186d11062 0x285a521c553145a)) (q (w 0x2826504821d142a 0x231c50bc57b0b81 0x29944604a6b9182 0x19843a68a6a94cb) (w 0x295442946618d7a 0x1084330825904c6 0x290c4d28a0f1186 0x28242a986d11062))) (q (q (w 0x36c52189a5141e 0x2514516843b10d6 0x190a330c5530da2 0x29a43214a098b9e) (w 0x294415e802d08fe 0x964131885314ae 0x231a535c8bf1186 0x19943698a3f143e)) (q (w 0x190c2e785bf0ea2 0x584293800f14d6 0x269433081b30256 0x154c46188311486) (w 0x1b4421084330876 0x270c5078945145a 0x1db43be874e8cc3 0xe2a332c6170b76))))))) (q (q (q (q (q (q (w 0x24bc15a46d18cd2 0x1d36509874c8da7 0x198e33186bf06a9 0x16ea35fc1670731) (w 0xb0c30747518b9e 0x1c2e3bf870a8edb 0x1dfc37e48318dd6 0x24be21c85308dfb)) (q (w 0x17f24a2c6230c81 0xb443d949a58586 0xaa416989c390be 0x270e47989c2941f) (w 0x6ca509c0290365 0x1df439e4a1f8a52 0x1df602c81ae8e7b 0xaca516c4e107c1))) (q (q (w 0x10441f049019202 0xc34107830a947f 0xc36188839c8617 0x290e44d857b1139) (w 0x16fa519ca330b75 0x1b4c2fe4a6b949a 0x1ac64c186b08da7 0x1baa3dec7bd001d)) (q (w 0x1bae1eb800113ea 0x260e189831b13ed 0x18f2104c209001d 0x4e43f549f589c6) (w 0x24041ad4a6d9176 0x29be24a85769203 0x11e23b3c7310ecd 0x1d43cf4a718872)))) (q (q (q (w 0x247a53ac84914e7 0x38c0cf42998532 0x1e0c3424a778ac2 0x29e648b85728f07) (w 0x146c53dc9b10f11 0x10a43754a7d8c92 0x16c2214a7f8846 0x68a540c52d0a56)) (q (w 0xe5a541c3570f0e 0xe2430e4a8582ce 0xbfc3054a878b82 0x9c20a80409513) (w 0x264c2bb404184aa 0x79c1e3425589f2 0x24143c187209517 0x1baa390c1430a3e))) (q (q (w 0xe523c1c4b7095a 0x24442bb4a8d8682 0x2a46098819e951f 0x2a4e2578315123d) (w 0x11f2529ca530581 0x25ac2b94a9580b6 0x1b7c37f4a978a3a 0x2a66000842f0cba)) (q (w 0x10d454dc5e10b89 0x2a7e0ef81b0953b 0x17e2397c7670e5d 0x6ba2d2c5a50922) (w 0x24dc1ab476782a6 0x2a860ef81a8926f 0xd5a551c68d033d 0x2a960cf87878f0e))))) (q (q (q (q (w 0x2a9e27b89810345 0x17e2547ca8f033d 0xbf41e54aa98912 0x19243c787189557) (w 0x2412556c4f90f1f 0x1e24324468d8d1a 0x2abe29986408f13 0x6b237ac6f507ad)) (q (w 0x24542b74ab1836a 0x1cc438c47858f0a 0x24560798aac8e33 0xe44556c6690f21) (w 0x6b43ff4ab38c92 0x1b1637486c4956b 0x1202374c1d314f1 0x6c255bc1b30056))) (q (q (w 0xd741e54ab983c6 0x2af617f83c49577 0x17f255fc6c506b5 0x17841f04ac18912) (w 0x2b16079819e9587 0xf5a492c9250c91 0x50c1c846ef8dde 0x2b260a1851e958f)) (q (w 0x18f2379c6f307ad 0xa542eb4acb8a66 0x168411e85aa959b 0x1e143244acf8b36) (w 0x20c641883d68f0b 0x71442683030f39 0x1cc43924ad1838e 0x2b4e0b585308e4b)))) (q (q (q (w 0xd5a556caad0c91 0x1742204ad581e6 0xe3256bc5c70b8a 0x3cc4244aad955a) (w 0x2b6e21085c495b3 0x147248bc9170ae9 0xe5a53dc64914f6 0xfa42384add82a2)) (q (w 0x23de1f488f695bf 0xf02570c0770341 0x26dc0d04ae386ca 0x80419549b780ee) (w 0xa060ff82808657 0xa1a141c1ff0505 0x7fc142428783fe 0x8d60fe8234850b))) (q (q (w 0xca2196c2010659 0x16442f643298402 0x16ce2c785b28bdb 0x160a4e1c3b11385) (w 0x7fc50845838406 0x9ae0fb826a9423 0xfd2486c64f1219 0xf4421843f5879e)) (q (w 0x10be1e8842e8863 0x16a2136c1f704d9 0x161c2d545a98b0e 0x18862c586208b57) (w 0x1762191c1f90645 0xf4c26045d98b12 0x12f61e984bc8983 0x9a225fc3d3097d)))))) (q (q (q (q (q (w 0x7d4117426983ee 0x8b60fa822c845f 0xfc21f9c3cf07e5 0x7ec2bf43f1879e) (w 0x15f60fd857c8aff 0x252a2c0c1fb0b01 0x1644534494b8aae 0x24162ae890494d3)) (q (w 0x250a20dc3f70835 0x286452a49438c96 0x29563258a6e9433 0x2a62192c1f90649) (w 0x7dc4fc4a6f87a2 0x9562a9825493f3 0x1e0a53fc3d114fd 0x155c547478387a6))) (q (q (w 0x2a5e2a88a96951f 0x2a4a4dbc563136d 0x6fc4824a9387a6 0x196e32d8000837f) (w 0x232ec65d0001 0x195c00046558caa 0x632c80008caf 0x81a32cc691040d)) (q (w 0x1a5410346918d26 0x1a5634b82068d27 0xf5a103c699040d 0x1bc41eb46978dda) (w 0x1a663c8864887af 0x19d2324c78d0c91 0x1cc433d46758eca 0x1a0639886808cf7)))) (q (q (q (w 0x1bda376c77f0e69 0x1dfc33c46f18efe 0x19f63bf867c8cf3 0x1a8234ec77f0d39) (w 0x1e043b946a18efe 0x19563c086548def 0x1a5a348c7810d21 0x1dec32b46978f02)) (q (w 0x1a4e3bd86928caf 0x1d1a377c77b0ddd 0x1d7c00047318ebe 0x1a563af86948003) (w 0x1a3a1ebc75f07ad 0x1cac38e468f8e56 0x196e395865a8e3b 0x19b2379c72b0de5))) (q (q (w 0x1b7c32e466d8dbe 0x7f60fe800e8cbb 0x3a106c20d001d 0x7fc00742038406) (w 0x806100800e83ff 0x3a105c20b001d 0x1ff400746df906e 0x1cd641d800e8e57)) (q (w 0x3a3a3c847001d 0x1f74007475f9086 0x1dce41f800e8ecb 0x86a007c79b001d) (w 0x2c10d4007800e 0x36006821a8017 0x15f210dc3d50afd 0xf542c0457d87aa))))) (q (q (q (q (w 0x86e2c2821a8aff 0x15fa2bec5850af9 0x117c534457f8b0a 0x1dee2b08ac48b03) (w 0x2452390c55d0e41 0x7e4549477f8ac2 0x13ec0ce84768f03 0x26c438a87050a42)) (q (w 0x1e363c4878b0c92 0x2b7a3c8c02d03f9 0x26c4380479b884e 0x1ff64b7838c8fbb) (w 0x20de00580070401 0x183241dc3a30779 0x164142483f88c2 0x211e06483969087))) (q (q (w 0x17f248ac66b0dc1 0x10cc23e4925924a 0x1ff63fe868494d3 0x68c07880eb0cb9) (w 0x2a6601581b09527 0x1c3a562c9150781 0x1c40e4adf8cba 0xbe4572c00b001a)) (q (w 0xf1c1e4837706e2 0x140b84ae790b2 0x2bae0998a7695d3 0xf22576c35d0789) (w 0x276c3814aef8586 0x2bce3ee851a95e3 0x1d0257ac35d078d 0xfa42cd851b0e4a)))) (q (q (q (w 0xde45724741884e 0xef257bc85906e6 0xfec23f4af9922a 0x2bf62228afb8006) (w 0x173c4d24aff88fa 0x137626e8640934b 0x13da552c31d1549 0x1bcc3a44b0181ce)) (q (w 0x2c1632e874a9607 0x1c5a583c5db15ad 0x15ec27a85bb149a 0x2c2625a842707d2) (w 0x11f2585c31d1091 0x36c0d84b0d8a52 0x5940b0881c961f 0x197437d83f29623))) (q (q (w 0x1bee311863c87e7 0x2c4e25584210a55 0x1c5438384fb08e2 0x1dea58ac78b126a) (w 0xc441cb4b178256 0x168c3044b198256 0x2c7622b85c49637 0x2c7e2dd828f0bb1)) (q (w 0x190a572c85915c9 0x109c53e4b218a66 0x146c234856e94fb 0x1c544d8895b09ea) (w 0x2c8e3c58789126a 0x1e121fac01b07e9 0x12d459147858912 0x152c2a683e09647)))))))) (q (q (q (q (q (q (q (w 0x2c9e32f875c964b 0xef24fac4e113e9 0x2b9c4264b2983a6 0x2cae18183c895cf) (w 0x74c0e8884d0f3a 0xdc45724b2d836a 0x103c3044b2f86ee 0x10643054b318826)) (q (w 0xfd42384b338c1a 0xc0c30743f588e6 0x2cde18183cc966b 0x2ce62ed85e51501) (w 0x2cee227844b08e1 0x11c402580170cb9 0x3b44244b3d88ea 0x6d40e78ae6967f))) (q (q (w 0x110a573cb2d0f7e 0xd341914b4188b2 0x2d16062881c9687 0x6d40e783c71099) (w 0x1bbc393853e968f 0x185c05b84bc8e4f 0x10dc2e24b498c32 0x12c2184b4b8bba)) (q (w 0x1efa218c47508e2 0x7245a3884d165e 0x114c5664b47839e 0x190a566c5f90bfe) (w 0x112c2dd4b4d8bb6 0x197c3a54b4f88a6 0x2d4e2f3863e96a3 0x190a418c8311691)))) (q (q (q (w 0x10fc2974b558a46 0x2d664ab8a8a96af 0x166a56dc5db15b5 0x120c3044b1b9636) (w 0x259e4b3819e96b7 0x2d7620b841d12a1 0x13125afc1590731 0x13d25b0c52f0192)) (q (w 0x32c4234b6387d2 0xa6c4214847898a 0x12ac30d4b65872e 0x2da6210852e96cf) (w 0x3245b5c4430a5d 0x2db654084c50012 0x49c09480b901b1 0x6ac07e8b4496df))) (q (q (w 0x54c296852f087e 0x73c0e987df0f7e 0xd741de4b45836a 0x151c2a183e096e3) (w 0x1a4c351826a8a8f 0x10c437e899896e7 0x14041f4844b16eb 0x2dde269848911ee)) (q (w 0x12242ba857710a6 0x1c144ad8b4d10be 0x215c42d8649126a 0xf1a5bcc5b5109e) (w 0x2d14426897715ee 0x21543ff8b79036a 0x217c2d68950968b 0xf1a5bcc4830912))))) (q (q (q (q (w 0x2df63df8b7b86f6 0x6d40e781c9109a 0x256c5bc857516ff 0x26442a487df126a) (w 0x215442c8b450a66 0x2de60ed81ae968b 0x179431e4b8182a6 0x12ac2108a329707)) (q (w 0x1862519c52d0a5e 0x212c5858b859476 0x276c5308a3302ce 0x216c2bd878b0f12) (w 0x212e42a885d10c2 0x2d1c0e789771099 0x2d1442587fe9617 0x18e41ae83c09097))) (q (q (w 0x183c426863b0586 0x1e742d68b350c12 0x122424584fd10be 0x14cc2ba8a790906) (w 0x1a64373893512b6 0x15243ef8b7f168b 0x215442c884b1322 0x12e407584fa9097)) (q (w 0x2dfe2ee85c4968f 0x15d25c3c5ad07c1 0x11d40cd857716ee 0x1c142da83e9162a) (w 0x122449a895b0c92 0x143428583e0962b 0x2e261bd83ca96ef 0x2e2e270845d11f1)))) (q (q (q (w 0x190a5b0cb610a55 0x2c544294b8d8bc6 0x2d3442f884f10ae 0x2c56425885b10aa) (w 0x15243ef81bd1689 0x216458a8b459322 0xf2a58ac84b10aa 0x2c5c4294b8f8586)) (q (w 0x24d43338a331092 0x1e24530878b13b6 0x2e244264b918af6 0x70c0e38ad10f7e) (w 0x2b4642d8b91036a 0x190c1e6c9a50799 0x71c3df884d06f6 0x216c5c881b50386))) (q (q (w 0x1d84568885f0912 0x217442588610cd6 0x21645a28855162a 0x2a6a425c84b10aa) (w 0x18943204a9b886e 0xe64063832a95a3 0x197437f4b15872a 0x11d4218807d0106)) (q (w 0x9a2218c3e9168e 0x185a37fc6590d42 0x2cf25a2c78b13b6 0x159428086f5167e) (w 0x12d41f484f509f6 0x14dc40d884f10ae 0xe40934b3f8a6a 0x2cfc4294b9186fa)))))) (q (q (q (q (q (w 0x212c49a87190e0e 0x254259fc85b10c2 0x12242cf885f0b46 0x29fc59e801d0906) (w 0x13fc05684230dea 0x147428d84fb0a02 0x215c25a83e91646 0x1c64383881b109e)) (q (w 0x1e2c39e89350e4a 0x2b92591c8611096 0x2c8c4294b938c4a 0x172a591c85b167e) (w 0x173c59045cb8842 0x29f425a8852972b 0x2c8c42e8861167e 0x14cc5c6484b9096))) (q (q (w 0x2cfe25a8b629647 0xbec308478f8f1e 0x2d8e39785748c23 0x67a5cbc5cf0c7d) (w 0x11741f04b9981c2 0x2e7622a86089737 0x19625cfc065013d 0x1d9c3ef4ba18dda)) (q (w 0x6d40e181c90ffe 0x2e9626c89229747 0x4ac55ac1971569 0x6d427b851d01b6) (w 0x24d453c87190e4a 0x21844298ba7896a 0x10cc5b04ba989fa 0x142c4c883e11757)))) (q (q (q (w 0x2e8c53c450b8a1a 0x215428587bf09fa 0x212c42888591752 0x2ea621a83e08a17) (w 0x247a5d6c29f0501 0x1bf42174baf8472 0x36c55a442f9332 0x4ac23c83e309f6)) (q (w 0xcd431046fd836a 0xf8255ac6170c3a 0x6bc3ff4bb18c46 0x178c31f4bb3838e) (w 0x2c062818b00976b 0x2eaa5dbc94507c1 0x1bec1f04bab87ba 0x123c21746fb9322))) (q (q (w 0x147437e804f0aea 0x6d45d9442f8842 0x1cb428e85750256 0x1bf63c4866b1362) (w 0x13fc396842f0a35 0x19ac38a89b10a02 0x217c3c58789174e 0x212c428884f10ae)) (q (w 0x187c31c442f896a 0xac01381249767 0x18a431f4bb987f6 0x10bc5ddc5db12a2) (w 0x1712217c5b510a6 0x10841bd81b5079a 0x213428d87bf0aea 0x26c43b185030e5a))))) (q (q (q (q (w 0x19245d3866b0dfa 0xf3625a885f0f12 0x1cb438f8adb0a35 0x94401f46fd8aea) (w 0x25041bd81290796 0x1f7c3ff87bf01a6 0x6d457381c503a2 0x1e7442c85830dfa)) (q (w 0x21340ea86fc95b7 0x12743ce83e115b6 0x120c1e684a10932 0x160c4258851085e) (w 0xf3642984b510b2 0x19441f780f509f5 0xc7c212842d1332 0x140427f861d0a36))) (q (q (w 0x2e9c38a89db1362 0x21742bd878b0f12 0x213c42b84b5079a 0x214c424885b1036) (w 0x109621c847c879b 0x12043ff894107f5 0x213447981c7093e 0x140c0da87bf1712)) (q (w 0x17f42b785750586 0x192433587630e5a 0x120c429884b10a2 0x1cbc2fe442f90be) (w 0x17142e7842e8dfb 0x160c42588510872 0x171421285db10b2 0x160c42588510872)))) (q (q (q (w 0x142c1e6885510b2 0x11f4428458390c2 0x2e8c5be4adb9096 0x1dd455a4b7d836a) (w 0x13fc2cd83d709da 0x2e9e2ba85730be2 0x174437d83fd16fa 0x108421985bb0b9e)) (q (w 0x213c42b885915b6 0x15ec429884b10a2 0x29843c589db0e7a 0x216c335872d0f12) (w 0x2df642f886110ba 0x1e743ef8b810ffd 0x2e9c0ea81cf038e 0x173c2e886fb07fa))) (q (q (w 0x2b6c21084330b76 0x216442f8b7d109a 0x212c428884f10ae 0x276c39e857b10a6) (w 0x1cb43c48a610f16 0x218442e885b0cd6 0x18242d686fa95b7 0x108421985bb0b9e)) (q (w 0x214442c8adb08fa 0x1e24530857b1096 0x2b6e430885d10b6 0x127c3ef81cd0f39) (w 0x12ac29589910a92 0x17443798777156a 0x213c42b8859085e 0x276c2bd884b10a2))))))) (q (q (q (q (q (q (w 0x13fc28085750f16 0x19ac39684830ade 0x10be42f885310b6 0x2df63ff8a051099) (w 0x2e9e0e281d50fbe 0x1bec24f879d039a 0x108421985bb0b9e 0x212c4288859085e)) (q (w 0x15d43c48a610af6 0x216c335872d0906 0x7545be442f90ba 0x2e9c3ce4b7d838a) (w 0x15d421784a115ce 0x19ac3968adb0906 0x142c1e688550b06 0xf36430884b10a2))) (q (q (w 0x2dfa217c4e11749 0x2c34297450b886a 0x13d22c1c4391246 0x10e449184ab1276) (w 0x2b6e34b86f89277 0xf1a573c3db0a9d 0xb7432f4b7f83d6 0x9641ca4ba585b2)) (q (w 0x2ef607981a2974f 0xf1a597cb2f16fd 0xdec5454bbf83d2 0x28b622b8a2c9783) (w 0xf1c1e482f712ad 0x6c456c87fe9787 0x242256cc1b501b6 0x126450e4bc5886a)))) (q (q (q (w 0x2f1e21a847c943b 0x176c5ae89f507c1 0x120402d81ae96bb 0x2f2e07989049793) (w 0xc8a5e6c1dd0791 0xc4430e43238d6e 0x2f3e203859a8d6f 0x15dc39687111275)) (q (w 0xf3429985830906 0x14b22c1c84b10a2 0x99c2e044c38986 0x2f462ed8b209277) (w 0x120c5e9c3e308fd 0x1c642bb84f517ab 0x214433589350e5a 0x218442984b51096))) (q (q (w 0x17943214bd790aa 0x2c8c5c98aae97b3 0x2504067881c9647 0x19740ec80430246) (w 0x3cc06d80f50ffe 0x165442484fb01da 0x1c644fd8acd156a 0x19ac49a87890ec2)) (q (w 0x2c8c5e8837d10be 0x14e43ef881b0b6a 0x1bcc3bb86f5096a 0x14dc29a884f10ae) (w 0x2ad2021c85b079a 0x21742bd878913f6 0x1efc3bb885b0086 0x159428085030de6))))) (q (q (q (q (w 0x214c25a8bd709fa 0x215c42a85370a6a 0x10e43083cd109e 0x168c2f8860910bd) (w 0x11fc2e783e30b36 0x1cf42bb85bb0906 0x1e243c5872d14c2 0x108442e857b0cd6)) (q (w 0xf34299852b1246 0x216c021884b10a2 0x120c586481b90c2 0x29844fd85771466) (w 0x15ec33587890e5a 0x160c429481d90ba 0x14cc40d881d0086 0x212c4288043079a))) (q (q (w 0x19022c1c86110b6 0x10e429780c90e76 0x212c42885331246 0xf8240dc3cd0086) (w 0x1e04424481d88be 0x1c2c30b86191692 0x8f431e89990c3e 0x168414785cf0812)) (q (w 0xf8c2e085bb0b36 0x215c23e847f0842 0x15ec4258851109e 0x1cf43c489fb14c2) (w 0x2eda385c85b0f16 0x10cc10e80fd0836 0x1ffc29585a11622 0x2ad43bd84ab09da)))) (q (q (q (w 0x1bcc3df87771092 0x1c2c42985010a06 0x1cf45a78a330256 0x1e2c3338a6113f6) (w 0x21742bd89350f12 0x213c42b88591036 0x212c42885110a66 0x134c430885b0086)) (q (w 0x17fa021c3cd0b06 0x106e24a8a550e5e 0x2b642c1c4b509ed 0x25dc597470b90a6) (w 0x1e0625a84f48e5f 0x10c1e685670e15 0x215443089350e32 0x71c397884c8e17))) (q (q (w 0x1cbe0da8b810ffe 0x1efa40dc1b51615 0x206c3ef8ba30e5e 0xf3429980430e16) (w 0x1cbc5be879c8e5f 0x14cc385881b0fbe 0x2a9a021c043079a 0x13ea1e6c0e3096a)) (q (w 0xd62385c51b1366 0x104423f472f81ce 0x176c319863e8fbf 0x18cc320481b92a2) (w 0xbfc5688ae49097 0x212c304860f0bce 0xf84230863e9097 0x138442c841d0c66)))))) (q (q (q (q (q (w 0x214c584885a909f 0x212c42786090b9e 0x213427e881b10ba 0x215e325885f0c9e) (w 0x190c32085e51761 0x18e242ec8590b5a 0xbfc57b8ae50c4a 0x2a9e304860f0bce)) (q (w 0x2b3631f82f91725 0x2bdc1e24ad98c1a 0x2b642f386031617 0x2182553caa70b5e) (w 0x193c4268aa710ae 0xf8242bc64b10be 0x217422e863f09ce 0x217642c84190c02))) (q (q (w 0x2b3256cc6250c7d 0x2c2a544c60b1512 0x217454486050bce 0x193c426885110ae) (w 0x215642a864b10be 0x215e2138af30f35 0x2b3631d8af70c71 0x10a579c669071d)) (q (w 0x1184304485590aa 0x1f7c4278b0b87c2 0x213442584e110b2 0x2c36325885f0c9e) (w 0x126424e8b8b176d 0x217c42c8b0d1623 0x179c57b4b0d8c96 0x188c42e8a890c72)))) (q (q (q (w 0x2a9c24c849d07c2 0x192c426885f161a 0x215402188590c9e 0xfa4073899490ab) (w 0x122c42d88490ae2 0x213427e8b350f3a 0x1efc59688530c9e 0x213c325885f0a1a)) (q (w 0x216442585331322 0x192c42f864f109a 0xf8426c8a808f3b 0x2a242f285db0f7f) (w 0x1e7420b8b8b10ba 0x193c325884d10be 0x214442a804310b2 0x213e06584c48f3b))) (q (q (w 0x217c42587df1321 0x2164327864b109a 0x212e3ce88550086 0x1264428ca5d07c1) (w 0x105c5c5864b10be 0x1e7402188591096 0x2134553885e8f3b 0x10c425c64f0c96)) (q (w 0x176c5b6485b8f3a 0x190431186430bca 0x2a242f38acc932b 0x213442f885d132a) (w 0x1e74021864f0c96 0x2eda426c85510b6 0x126424e885b9322 0x2164325884b10be))))) (q (q (q (q (w 0x10c42a879d109a 0x18f431986088087 0xa8c31f479d8bca 0x21361a2863e9097) (w 0x295242ac2c30789 0x23da37ec4950dfa 0x9642de48598842 0x217e09c851c90bb)) (q (w 0x265632c86a104d9 0xe7252ec14d1041 0x1640ff4a8984f6 0x29760a78a5c954f) (w 0x1f82566c27f0739 0x2c363cf853903b6 0x1f04591c50310d5 0x4fc32e4b2d81f6))) (q (q (w 0xb2c32c4b2f8276 0x50432d4b49858a 0xda41de4b7d827a 0xb2c1034369873e) (w 0x59c2984b81858a 0x3400588209727 0x5741cc4ba390e2 0x2f4617982ba9763)) (q (w 0xe625d1c0071745 0x3ec0d94bd784f6 0xb025eec16117b7 0x29ba5efca53046a) (w 0x3242954be18096 0xbd415f4be38a5e 0x138426c852c97cb 0x120422a844497cf)))) (q (q (q (w 0x57c4104be988fe 0x11642204beb82c6 0x15ca5f6c5cd0b8e 0xbd44e84bef8e5a) (w 0x2e8e4388ba297e3 0xf2a5f9c1c31001 0xf1a5fac2fd06ee 0xbdc1e44bf786e2)) (q (w 0x11fc22b8a3e97f3 0x5540c64a3f88fa 0x2ff6327893497f7 0x2ffe0c780bb0325) (w 0x402600c2a30c85 0x93411a41018056 0x300e0f183ca849b 0x30161cc80c70729))) (q (q (w 0x301e1b883771745 0x2c6a604c1cd0fb1 0x26442964b1b8e7e 0x303653183589817) (w 0xad2607c3410655 0x1ac415b4c119312 0x304e4a783be8d63 0x8024bec97d0781)) (q (w 0x136c5cd4c158186 0x305e20785310a5e 0xe6260cc28d13ed 0x7f41604c1b84f2) (w 0xd944be4c1d83fe 0x307e0e987ca92fb 0x30861d181cb077d 0x2eb62e68bad0b89))))))))) (q (q (q (q (q (q (q (q (w 0x11f2611c3e30b41 0x6ba60bc481182e 0x8844fb4c2582ca 0x11842a74c278452) (w 0x1e82614c6410c7e 0xc7430d4c2b85aa 0xd6c12c830c985b 0x1a8432c430d8566)) (q (w 0xf3c56d83f0985f 0x30c622e84a895b7 0xaca619c9fb0c35 0xc741aa4c359312) (w 0x2b8e1698ae2986f 0x27de1ea858513ed 0xe2a61cc2f90789 0x89c2be4c3b863a))) (q (q (w 0x30fe1288124987b 0x23ba620c6330c79 0x13142984c43892a 0x311e06281b2988b) (w 0x15242974c4982c2 0x136c2974c4b82a6 0x17b2569cad3098a 0x31361e2863f0546)) (q (w 0x299a627c4db0989 0x13746054a6787ee 0x233a26ec3db0a82 0x104c1fd4c518af6) (w 0x315620883fa98a7 0x182262bc57b0c31 0x11642e64c598b5a 0x21c3cb4c5b8b8e)))) (q (q (q (w 0x1d43d24c5d80f2 0x11d262ecc5d1012 0xfe40174c5f87d2 0x318e04389ce98c3) (w 0x1e8a632c0f309ed 0x1fa2633c805038a 0x31a643e88090262 0x222c40b81310fed)) (q (w 0x177e2ef85c698d7 0x2aa2636c48908e5 0x1b4434c4aa98c96 0x224404388048da3) (w 0x9a432d86a498df 0x1ed417888a098e3 0x2c003874698e7 0xb940034c7591c6))) (q (q (w 0x1c4124c7785d6 0x267a63cc8850016 0x7f415d4c7b82c2 0x31f6005800703fe) (w 0x31e263fc26f0579 0x58c1cc4c79801a 0x31f60068c7c9903 0x131e29284db098d)) (q (w 0x2044003800b0e55 0x20a2641c811001a 0x2264003800b001a 0x3ec0af81b2990b) (w 0x57c0b18828990f 0x226c1f488929913 0x93c12482ba9917 0x1bcc16f82068577))))) (q (q (q (q (w 0x323e2f185c6991b 0xcf41ca4c9184e6 0x122c24a88b69927 0x325e29c87e2992b) (w 0x182a64cc5390fc1 0x92411a4c9b8bb6 0x11c62138470993b 0x6bc15d8059050d)) (q (w 0xdcc1bc80068577 0x32861958396993f 0xe62651cc150365 0x27b46504ca584ea) (w 0x32a6195839c994f 0x2532655c3e910d1 0x15ec4394cad8c5a 0x32c603c879e995f))) (q (q (w 0xd409389ff023d 0x108c3c149ff81fa 0x11842f644238852 0x190431f827b0853) (w 0x2fb23c1c3451926 0xa40d84cb384f6 0x32de13d85cc996b 0x28be0048a2f13c5)) (q (w 0x190265cc3790795 0xf1a214c63f0852 0x8c415f47838f06 0x9e40ff8c831977) (w 0xafa65ec2bd04de 0xba46414cbf8052 0x139c5cd4cc185de 0x330e1f48ace9737)))) (q (q (q (w 0xafa662c4890ae9 0x320a663c24f0492 0x482664c2fb0602 0x2bc5a14ccb8076) (w 0x540184b438662 0x2542bb84750816 0x2e6c32140158916 0x276c30e440b8c7e)) (q (w 0x2014188864f0f16 0x271c1e28349096a 0x183c318880b1032 0x14442a784e91026) (w 0x2644592880d0cc2 0x1894408860f0b5a 0x2b642ed8ad108c2 0x74c28189188c63))) (q (q (w 0x202c40287b90c9e 0x18e4330837306ea 0x204424186011716 0x74c2818bee9737) (w 0x20143dc864f0cd6 0x2fbe330837306ea 0x1ba6330864f0dd1 0x20343ef8b091011)) (q (w 0xf1c59a81ed0a92 0xf843dc86e9100a 0x18e427e84e116ee 0x202c40c881317de) (w 0x198429986251022 0x20545cd86310c06 0x2b6423085cf0bb6 0x18e2318c62515a2)))))) (q (q (q (q (q (w 0x1824307863b049e 0x1ba43dc4b9b8b5e 0x179417f8b77100a 0x13f45c586090c1e) (w 0x2fbe29985af1022 0x28743998c5d1315 0x89c32786230aea 0x1ffc402863903aa)) (q (w 0x330417f824f0f2e 0x16bc40882c31992 0x1ba24c5c4831002 0xdf440287b90a06) (w 0x182c31d863906f2 0x204c5f78b9b1316 0x16bc29986611016 0xf8427586409317))) (q (q (w 0x129401c837d0252 0x7540e987970f72 0x2b3a5cdc811036a 0x1dd43a48ab509da) (w 0x134c28083d70de6 0x2e6c2ba89190896 0x29344fd872d0b76 0x19243c4866b0e7e)) (q (w 0x203c40388050c9e 0x117c2e784830bde 0x20644e3860f0c16 0x204c2d78c9b102a) (w 0xf121ebc80b0aa6 0xf5e1eb8b9b86f2 0x192420f873f1845 0x18244e385e507c2)))) (q (q (q (w 0x190a4e3c81112a2 0x198432789c70c0a 0x201431c82270c46 0xbfc12782510ffe) (w 0x262c2d783d71982 0x19021ebc8131002 0xf5e4c583d70c56 0x320a4c5c6611229)) (q (w 0x18fa1ebc63107ae 0x189431e46318bb6 0x2fbe213880c938f 0xf82611c4270a3d) (w 0x5742964cc1894a 0x333613185bc9993 0x15c2667c963056d 0x191c29c8aeb1222))) (q (q (w 0xd9456246478a06 0x1922488c1d30c9e 0x1c2a490c57b1242 0x140c455470b896a) (w 0x140c3e94ac58f8e 0x334628187d695d7 0x1a2669c2e50789 0x64c321805308ca)) (q (w 0xdcc6414053831a 0x111447d4cd586f2 0xb844924cd787b2 0x6dc5cc49258c9a) (w 0x15c424587b09733 0x1c4444e872d166a 0x23944768b3f0dd2 0x107427e850d0fa6))))) (q (q (q (q (w 0x1ba61938396883b 0xe5c1cc82791829 0x27a60e389e8966b 0x33662998a090bf9) (w 0x12244344cdb8ec2 0x15c0354cdd90ee 0xbdc17e8ba299bf 0x338e068812899c3)) (q (w 0x1f02672c08710d1 0x73c4af4ce781c6 0xdd4671495f8746 0x3f44104ce996ee) (w 0xa8c2c04ceb81f6 0x131e06484c68b03 0x2fda633c9e918cd 0x7ac5fa4ced83ce))) (q (q (w 0x33be016823497eb 0x20da564c55d1591 0x127462c4837801a 0x31962b08c6499e3) (w 0x2a7a2c1c5590b05 0x156c3cd4cf381fa 0x2b862b18ae08f37 0x2cfa4a3c55d128d)) (q (w 0x15845a34b3f8ab6 0x1f7e20b87de968f 0x2ff25dec5611779 0x7ec4fb4bfd8aae) (w 0x33163258cc493ef 0x1e3a594c64f1651 0x138451f478f8ab6 0x31c60fb8c70947f)))) (q (q (q (w 0x1e0a26ec3df09b9 0x6dc3234783842a 0x27fe10889fe8c8f 0x33a2517c161145d) (w 0x192c3c24ce98432 0x1bf632586fc8f0b 0x309a1e6c55d0799 0x15845494c2783ea)) (q (w 0x1d062af87408ac3 0x10c23c6c5630f19 0x155400a44318ac6 0x3fc0028102802b) (w 0x40e32585a481ff 0x1e022d2c5531601 0x155463647818ab2 0x2c062aa8cc49527))) (q (q (w 0x2b8a636cb8b147d 0x144ff4ae38c9a 0x1e162aa878493ff 0x215a53ec55b14f9) (w 0x156438548578abe 0x1c2e2af8b088ab3 0x17b2584c3a31205 0x1e423a4cc5853e)) (q (w 0x33d62a983e90916 0x22e32b86710115 0x33de02d85270889 0xf22442c88518f1) (w 0x14cc2964c7985e2 0x33ee2bd859c99f3 0x305a574c00315d1 0xb41264cfd8872))))))) (q (q (q (q (q (q (w 0x1e5424587e8849b 0x34061f4859e99ff 0x1832681c21d057d 0x16443054d058bb6) (w 0x335c1fd4d078b1e 0x342e02e86529a13 0xaf2686c1c90fc9 0x53c0d74d0f80b2)) (q (w 0x171402e82809a23 0x7741e342818b8e 0x16a65a885a89a27 0xf1a68ac4391429) (w 0x10e447d4d17836a 0x2e5e5cb85fc9a33 0x2c68dc00d1839 0x347617282eb18ee))) (q (q (w 0x10f6001843d0ca5 0x148268fc43b182d 0x109c2e04d21884e 0x3496232806a9a47) (w 0x190a421c843072d 0x12d430b4d278bce 0x2c00682028c2f 0x7f22c6c58d000e)) (q (w 0x123445c4d29801a 0x1a5436d448d8f6a 0x34ae2d186388db7 0xf1251aca350901) (w 0x5ba696c37905d6 0x34be602839900b6 0x34c6097812d0cb9 0x1bd2699c2f50579)))) (q (q (q (w 0x149c6974d35974a 0x34de16a87969a5f 0x14c23a0c4b50e81 0x12ac67c4d398842) (w 0x34ee1f4880899f3 0x1afa69ec31d06ad 0x343de4d3f84b2 0x1f3c00387cf0016)) (q (w 0x2c00387729a83 0x301246dc8db001a 0x1c0ff4d4384de 0x89c4344d45801a) (w 0x4c43f64d479166 0x1d062bd87409a93 0x15ec159874d1999 0x31d439a8263044e))) (q (q (w 0x1c44288db1746 0xcb406a83490016 0xd2405c81b2865b 0x340b08ca302c2) (w 0x10c19680050012 0x17462240b989c2 0x1afc0b382850012 0x19842a781ed0172)) (q (w 0x3cc67340b989c2 0x199c0d185bd14ca 0xad435486af14c2 0x1074461432d8cc2) (w 0x107633088cf116a 0x220443f83cd0f85 0x9641318399111a 0x10c62e841d065a))))) (q (q (q (q (w 0x15240bf847f07ae 0xf8420880b91a26 0x1904330853309c2 0x180c31c84fd16ee) (w 0x173c2ed85e50b02 0xf1c0da863f0b22 0xc0c1618abd1356 0xaca05cc3c505f2)) (q (w 0x15ec11386190ed6 0x2e8c39a832d863a 0x236c1ca882504c6 0x2b9463a81ff1462) (w 0x20dc006800b000e 0x187c2c986250b1a 0xb0c55e89ab0172 0x18e205cc3c505f2))) (q (q (w 0x15ec46643cd96ee 0x16360a18d48883b 0x221466682271819 0x2f442bd839515ee) (w 0x7f439a81ff01ce 0x2e8c6a08c75132e 0x20dc006800711b6 0x173c2ed85e70016)) (q (w 0xdec1b9835d0b22 0x18b431f80b906f2 0x298c1aa40b98172 0xc742bd8227199a) (w 0x11342688b0283fb 0x186420182410b56 0x16742d085c10c3a 0x15ec13181fd0566)))) (q (q (q (w 0x1b04526873f12f6 0xc741aa86bd13f6 0x264c2b841fd844e 0x1d3607385030b06) (w 0x1f223b5c0791171 0x21d2531c0f301c2 0x20d255ec86304c6 0x1e4a572c7650a72)) (q (w 0xaf257bc1cd0392 0x1f62581c003050e 0x1f8a5e8c1390286 0x38c4354c0d8266) (w 0x3a531ca630f82 0x1c39a4c458016 0x235e46b800b001a 0x272a63ac00d18e9))) (q (q (w 0x200c0708075044e 0x339e3e187a1110e 0x258e15a896308e5 0x35262e784210b7d) (w 0x183a61acc350d31 0x21c4894d4b8942 0x3cc1ac49139602 0xacc0248c189a9b)) (q (w 0x4c45cc4d4f856e 0x354e0f183c89aa3 0x323a6aac1bb0ef5 0x9641594c8f84ee) (w 0x356616983be9aaf 0x356e1b281c10779 0x2b46aec31b06b5 0xe34026826a9abf)))))) (q (q (q (q (q (w 0xce41034d618716 0x24d26b1c58b0476 0x15240c64d658cc2 0x30b625a8c2c9acf) (w 0x22ec3f585490c81 0x283c479889e9ad3 0x21d411388e491e7 0xc1a507c2b71292)) (q (w 0x29605280a104a2 0x2a964358a631549 0x25626b5c0751015 0x19aa6b6c1af029e) (w 0x5440d74d6f8cc2 0x35ce24786f49ae3 0x17326bac04904d9 0x35d415b443f887e))) (q (q (w 0x641174d758566 0x8b2117c2b3056a 0xa3c4784d77803a 0x35e62ff85fb091e) (w 0x267a6bdc15512b1 0x1a74117499f829a 0x114c2eb422f8cb2 0x35f652685bc8baf)) (q (w 0x19426bfc43b08f9 0x2bcc34c4d81827e 0xbbc174899695e7 0x155c0e38af89b07) (w 0x277e2d189de95f3 0x265a6c2c4350b91 0xd345514d8780ca 0xb4240434d955a)))) (q (q (q (w 0x25a40a18aac9b13 0x6ca4b4c80b1176 0x34f41c680db0256 0x1aee18e86bb0d9e) (w 0x265a6c5c1e70791 0x362c67682eb05ca 0x70c3f587c91b17 0x3bc3284d8d837a)) (q (w 0xb9419e89969b1f 0x36461e483c705d6 0x17f26c9c33d1355 0x33c0824d95892a) (w 0x19843278b089b2f 0x366e01d80a69b33 0x240a6cec53910bd 0x224c6cfc6610c9e))) (q (q (w 0x13443104da18586 0x1a7634e86589b47 0x3a407780490ca1 0x50c48289471566) (w 0x1e9c24a89249b4b 0x265c17782ed118a 0x189432185cf0546 0xd8c32c8da51ad2)) (q (w 0x1a6433386e70782 0x228c330864f17fa 0x231c18e882f117a 0xe84161817310d6) (w 0x36844058893073e 0x368612c82bc924b 0xaf26d2c1431566 0x369445d852b0b86))))) (q (q (q (q (w 0x186c2558a651186 0x190c3c489fb0c32 0x231c18e86410c3e 0x21fc449864f10d6) (w 0x202c43f8661124a 0x36963308788924b 0x4c46d3c38d12de 0x21ac463831d1016)) (q (w 0x1fac32788930746 0x249643f8893124a 0x281e4358a0710fd 0x2d9e296861f16cd) (w 0x36a626684490dd5 0x15d407480ef0096 0x251c564851d0ae6 0x199c392895b120a))) (q (q (w 0x50c327838d0daa 0x152459288bb07fa 0x22fc45e88a30cc2 0x36ae299880b105e) (w 0x19424f7c13113dd 0x68407480ef008a 0xa4c32c81311522 0x1b54340866702fa)) (q (w 0xef41b1835f071a 0x20bc45e88a3077e 0x4c4299889310d6 0x36ac3f589ef0c9e) (w 0x1984405889310d6 0x3bc0248da8808b 0x14742b9857501d2 0x67c0d083911592)))) (q (q (q (w 0x1a0c367871f12b6 0x5f60a186e10dca 0x12c1c8896d1591 0x3a407786510092) (w 0xa4e0a1819f0342 0x14742b984b10a11 0x1a1434189b10e5a 0x81c38e88c70526)) (q (w 0x22f445183630cb2 0xff4083886b105e 0x1a06449864f0286 0x23140f284a51b35) (w 0x196416d82dd0f4e 0x20bc45e88a30526 0x109c24b42938586 0x2e94384826b05b6))) (q (q (w 0x1bd434b86a5040e 0x14426684490de6 0x2b2428e85730aea 0x25bc4d8872d0722) (w 0xf0414986850d06 0x50c327817d0d02 0x152459288bb07fa 0xe841d1839f0fd6)) (q (w 0x22fc45e88a3008a 0x224c154886b105e 0x11633085331016 0x15cc1d084cd175d) (w 0xf04224851d06a6 0x25943968d5b06d2 0x1a0c0be89671362 0x1c8432786850d0e)))))))) (q (q (q (q (q (q (q (w 0x22ec1fe8143120a 0x22f44518549164a 0xd94299882f117e 0x4c43fe8d5080a3) (w 0x298c02887eb0746 0x249433080450f92 0x224c435887f140e 0x224c40581c71016)) (q (w 0x1463308698808b 0xd940bec98b0779 0x4ac0d742938f92 0x1f221a9c661155a) (w 0x25046b6449783a6 0x6d424b8681933e 0x1a060ec8680892f 0x262c1e046d5808a))) (q (q (w 0x193c384c2c30dcb 0x1c863e483650e3b 0x1a643628d03186d 0x1ff646383650cc2) (w 0x21ac36a87c90e42 0x125c43f88930c9e 0x358224bc0451126 0x196430e86a114ca)) (q (w 0xef4296835f0956 0x19a44fd812b14da 0x2ab416d82d70dce 0xc7448186990f12) (w 0x77c33087a7118e 0xaa4435882f117a 0x125c3f583a3008a 0x21ac149889310fe)))) (q (q (q (w 0x21fc24b87eb0746 0xc741a942939126 0x1144358293118e 0x21fc24b87eb0746) (w 0x2d9c32042939126 0x1e2c0958a6d13b6 0x193c4494353955a 0x1b540e782928dab)) (q (w 0xa4e24b87eb1126 0xe2a24bc31d1559 0xc7434c86691b42 0x74c3844721918e) (w 0x1f22384c6810f92 0xd9438486810ffa 0x21ac43f86810f92 0x30ea384c0451126))) (q (q (w 0x33bc16088c704b2 0x1e9c24588ab08fe 0x120c43582f505de 0xa4c299866112be) (w 0x73c1df86e10d9e 0x21fc38487eb0746 0x5c2367c2c31126 0x6bc0608527152a)) (q (w 0x231a3fec47d0362 0x77c3e483650d76 0x12243d388ab0ffa 0x1b8436788c5092a) (w 0x257c0e78483077e 0x14cc022886b0cc2 0x1c243f583a30526 0x116161889310fe))))) (q (q (q (q (w 0x21fc1d1872110d5 0x1fac4498661008a 0x116449864f0e12 0x22ea149c3a70cb1) (w 0x15243e48a63037e 0x30c423e41bf9b16 0xd1432046bb91f6 0x1c2656889968d9f)) (q (w 0x245a390c2eb05ca 0xc7449b47fd892a 0xd741bd88c714c6 0x1c84435880b078a) (w 0x2314325866110fe 0x245a492c0450172 0x323404b495f8a72 0x141429e817b074a))) (q (q (w 0xd4c08586750a0e 0x24dc3248919122e 0x192c41788bd1146 0x2e446284950fd6) (w 0x1f2414488c7063a 0xd741b987a7132e 0x34b40da81dd03c2 0x24941e483c51aa6)) (q (w 0x114390886b0cc2 0x10e4626409790fe 0x108422b8ac91176 0x2b8445586bb0a66) (w 0x1c7c0df87eb0262 0x15d4399872d1252 0x265c24a862506e6 0xbac17882e50f4e)))) (q (q (q (w 0x231432586610a66 0x5ee4058d8d0172 0x1e9c0a1849512cd 0x14cc2a481e91176) (w 0x6fe32586611016 0x1fac0988aa5118d 0xd741bd8a63037e 0x36340bd83c9078a)) (q (w 0x11405c88c510fe 0x5ee04b86611016 0xf1c5cb81b516c5 0x265c24a862506e6) (w 0xb0c17882e50f4e 0x34b405c88c50c96 0x6d43fe87a6837f 0x192c0df83c91aa6))) (q (q (w 0x5ec05c88c50cc2 0x11602280970a66 0x194404080ef0345 0x2d24333813b027e) (w 0x2be44818bfd069a 0xd7c57c4097838e 0x98c2bf4097812e 0x5c00f82b90b42)) (q (w 0x2d24376867901f2 0xd6461b83130636 0x16aa07cc22706aa 0x5ee2ce85a10806) (w 0x1b1418d8d5f1559 0x11841f041bf8d32 0x352a1a6c60d13a2 0x6741ad43538606)))))) (q (q (q (q (q (w 0x4ec6c046758572 0x363a3fec6590e43 0x87c4c1492581d2 0x259e12d8261044a) (w 0x1b424c5c373078d 0x15fc2d046d184c6 0x3e24f7c7390036 0x3e632783bb1652)) (q (w 0xb4c2d18c9b1189 0x7c15b859f0586 0x96c103865b002e 0xe2c1ad88c304c2) (w 0xd7c463831d0da2 0x1b1439e80f906c6 0x6fc4b786e71312 0x1e2404b86990f16))) (q (q (w 0x198441788bd1146 0x21fc43582270c9e 0x25e449804510a6 0x287207cc2ab0775) (w 0x368c30e41bf8c46 0x1de42be8a078c32 0x29b632c865f0dda 0xd52552c36306be)) (q (w 0xe2c12d8aa501f2 0x25bc4fd86e70d8a 0xc7436887890d32 0x21fc41788bd118e) (w 0x1984022885310d6 0x25e44980970c9e 0x35a426a84d7152d 0x2c430d861f0c42)))) (q (q (q (w 0x9841c380170cb6 0x197c15982b70ef2 0xd8c1da83b3040e 0x231c18e8c3706b6) (w 0x1a644fd89890d8a 0x22f445182270f12 0xe843278661105e 0x25c46083a3073e)) (q (w 0x214c435887f1126 0x6cc4054097808a 0x3e609580db033a 0x22aa4b4cd5312d1) (w 0x173421084391526 0xb0c16a87a712d2 0x3e44618259056e 0x296c368838b06b6))) (q (q (w 0x1b144638a23063a 0x1a64383896f1312 0x21ac11389350f12 0x25a605c88c50c96) (w 0x230254bc9910c81 0x214c330887f12d2 0x196a4b4c097008a 0xaca552c08100f6)) (q (w 0x2d8e1488b2984b6 0x262455980f90571 0x1bc41f840f98d32 0x35e424484910eae) (w 0x1bc6325859f0bfe 0x353c36580df06dd 0x5c37885a70d2a 0x215419b8227056e))))) (q (q (q (q (w 0xd6c1ae80f904c6 0x1cf43b08b63186e 0x1e2c33589890d8a 0x2e4462864b0d32) (w 0x228c11388c7063a 0x21ac43f882f117a 0xec4330804510a6 0x1164608969012e)) (q (w 0x202a04bcd130fd5 0x13841a640f994c6 0x1a6649c82b4869b 0x1bc62e68059182d) (w 0x14224b4c5af132d 0x1722284c6970e36 0x2e1a38dc29b0546 0x17a6306860f0bd2))) (q (q (w 0x17a45b1c4a31981 0x2d9e131838a8bd3 0x2e1e18082fb132d 0x17625cbc57b0c39) (w 0x11342ec4b27964e 0x30c65928944975f 0x170261dc6250851 0x31362bd878914c2)) (q (w 0x197c646c74b02f5 0x356e04389469983 0x2ef208dc11b0141 0x9e45af4d5f80ee) (w 0x195c33f814a96bf 0x68c49c82b88297 0xf3c1e984fa8cff 0xabc15f80429273)))) (q (q (q (w 0xf026b0c2c3043a 0x1dea16dc36305b6 0xeb23c3c0f30f0e 0x35a619986db8db6) (w 0x28826bcc4fd0249 0xd7c32c4d8187d2 0x1f4041814a9b1b 0x140424382549b1f)) (q (w 0x12243d94d9b87ca 0x2df264acc950f4a 0x140c3e24da18102 0x36a624588ac9b47) (w 0x12842d783010c1d 0x9bc17382bc9b57 0x339667288009b5b 0x36be53180e70f71))) (q (q (w 0x68a2efc2770bbd 0xb4c4814db1810e 0x35160058d449b67 0x14726c2c5e11b09) (w 0x17126dac72509de 0xf82561cac31752 0x261a5d4cb2517b2 0x176c3d84987844e)) (q (w 0x36d45514db78f66 0x13da6daca79126a 0x29e455187190a2a 0xfa44904db9926a) (w 0x210c1ca4dbb844e 0x31d64718c749087 0x140427f853d123d 0x1742e18b409b7b))))))) (q (q (q (q (q (q (w 0x2b061698ac09683 0x36fe44880790f45 0x36605d84eb01b1 0x2576580895d1261) (w 0x1bd26e0c8c90e4d 0x19426e1c53d0a76 0x11ac28f851b016a 0x36d26e2c08500fe)) (q (w 0x333c62f4db58286 0x197c6e14ccf844e 0x31062f28c409b8f 0x372645d80f310d9) (w 0x2ddc24d80670141 0x26c4224851e8937 0x1e2629b8789122e 0x35ea6e5c4a11a09))) (q (q (w 0x1940c74d7b82b2 0xc002816e9b9b 0x373e0678bfa82df 0x3116003800d1889) (w 0xae26e8c14310c5 0x34409146ad8d5a 0x27ce4f9835a9ba7 0x47a6d9c64d1b65)) (q (w 0x7543ca4dd58072 0x89c6804dd7839e 0x37661f485a09a03 0x102a0d4c0fd0351) (w 0x326c68285db0832 0x376e024865a9937 0x2c003800d0ec9 0x2a860a78aa09bbb)))) (q (q (q (w 0x190a584c1cf1611 0x343af4ddf8a92 0x1fa26f0c00b000e 0x12d430e4de3839e) (w 0x193c5844de5863a 0x379e0a787729613 0x196a6f4c2a3013d 0xdba6f5c145028e)) (q (w 0x12bc375468b8d16 0x37be0de87e49bdb 0x1f92563c263158d 0x10b42904df18a72) (w 0x5644144df38282 0x37de0f083c69beb 0x94c6fcc29b1a89 0x37f60de87e29bf7))) (q (q (w 0x23aa6ffc22719f5 0x255c1e24e018172 0x6f40e287949c07 0x381e10a84289c0b) (w 0x1e8269bcd37102d 0x98c4754e09838a 0x8541844e0b9116 0x7ac59b4e0d8422)) (q (w 0x38146048796966f 0x21f404388029813 0x30ae615888a9c0b 0x1b4a707c1bd1521) (w 0x3332369c2590b9e 0x70c3e24e118af6 0x74c3dc4e13838e 0x5444f64e15838e))))) (q (q (q (q (w 0x140c0718db89c2f 0x2c00388349b73 0x6f43db4835801a 0x7243ec4e198386) (w 0x378270dce190f72 0xfa44734de191be 0x387e24489189c3b 0x354a41ac8cb1069)) (q (w 0x35141ca48cb85ee 0x1f240e887a69c43 0x1eb63d68c449c47 0x2bdc3db81d10f29) (w 0xbf40f48cb895ef 0x7140e887b8988b 0x1e5c0e187929c4b 0x140c3e84e259c4a))) (q (q (w 0x1f540e487f69c4f 0x38ae17b83c29c53 0x10e45d64e2d83d2 0x38c62ed82809c5f) (w 0x213a719c43d1759 0x1524664839709ba 0x7a45fc484f82ba 0x1ea40a187a09c6b)) (q (w 0x38de0d1819f00ea 0x38e645c848b0f69 0x34a600580071a51 0x2202425c84b0851) (w 0xa8c1844e3b992e 0x38fe09988809c7b 0x390654889050fd9 0x1fd4721c57b1465)))) (q (q (q (w 0x4ac4e681310ff2 0x2aae0f58aaa9c8b 0x377235ac6b50569 0x140c46247f18fe2) (w 0x2bac4614ddd8faa 0x1f0c281887e9c8f 0x1edc28187ea90ff 0x1dae3b587b49c93)) (q (w 0x349267bc45719ed 0xd1c06c4d25854a 0x23ce15488f281b3 0x317a6b1c1f51ac5) (w 0x156c2384c5f8abe 0x15462a88d9c88e3 0x383a6cec1d9133d 0x15746f945578aae))) (q (q (w 0x37ce0ed8d108abb 0x24c2483c0c3120d 0x161c2d449318c9a 0x1bfe0fb86fe8b53) (w 0x259a2ebc5890bad 0x22946e0496783f2 0x2c9e2c48b26914b 0x1d3220dc64b0835)) (q (w 0x155448945538aa6 0x1d363278af88aab 0x17a2489c1f91305 0x193c4ae45e9842e) (w 0x158e2b18c6292bb 0xe622afc55f1b75 0x83c15d49839a5e 0x2be62ad8dc48577)))))) (q (q (q (q (q (w 0x2b022adc55b1845 0x341c1a64ac18c9a 0x17a617d85e8869b 0x317a611c48b08e5) (w 0xf745b54c638916 0x136e4f184c509b6 0x2dae3d485390f29 0x3882697c29f1a89)) (q (w 0xa6c1424dbb906e 0x34ee69d88129b83 0x371612c812b0731 0x317a707c0e31521) (w 0xb543d84e218e0a 0x2332725c2631c16 0x393627c858307d2 0x233249cc9391145))) (q (q (w 0xc8a727c7f30272 0x8456d43238002 0xbac1e540218b3a 0x2c044b5855a9ca3) (w 0x2032729c1390a72 0x295272acbd10b1a 0x9bc6a24e57838a 0x396e2448c5e9cb3)) (q (w 0x39767098e151009 0x1f0a72fc1d10f45 0x2682730c87b03a6 0x5546fa4e6383be) (w 0x322440281bd0fca 0x57c0a887649beb 0x37be6f788048ecb 0x10fa732c5391601)))) (q (q (q (w 0x7940c4443f84fa 0x8040ff839c9ccf 0x37c66f888948403 0x37bc0e781c70fb1) (w 0x22440e388089bdf 0x39ae2a4852c9cd3 0x39b644d81c71025 0x227444a8d211121)) (q (w 0x39be0e3872a9a43 0x5566f78df502aa 0x1942737ce6f1051 0x5c6ed4e71815e) (w 0xcc469a4ddb840e 0x1e245568491099a 0x257c2a883bd14f2 0xe8c29c8b090272))) (q (q (w 0x24d4392866b0dc2 0x24d613f8a308cd7 0x15602a84eb0321 0x2762275c3e91171) (w 0x7ec30e4915922a 0x17423e49d983f2 0x2e5e25a8b96955b 0x226c45089211139)) (q (w 0x13e427588e89a6b 0x390c44e44eb8b06 0x2242721c89b1142 0x36a43d44e739916) (w 0x16e02d86529b53 0x226c43d8e111141 0x71c6424e75913a 0x58c0e787649cef))))) (q (q (q (q (w 0x5640aa4df59bea 0x15ec69141559bde 0x1f940e687a29cf3 0x12e46f64dd79bae) (w 0x28420a8afa9bdb 0x396273dc4a108fe 0x39f615f82c1049e 0x5ae004816b15a5)) (q (w 0x1a6a261c1610985 0x11645b0469b82ca 0x16443044ad387ba 0x2a54297458f8b1e) (w 0xb4c37145918876 0xd7469e46e39262 0x10ec0b54e7f81b6 0x16ce2d986389d03))) (q (q (w 0x247a07ccdaf01f1 0xbe46a2491f8ba6 0x3a0e00184449b5f 0x3a162228a951415) (w 0x1aa5abc16516ad 0x1ae05080a70542 0x2854143820f19dd 0x57c0b1875e8543)) (q (w 0x3a2613c8bde9d0f 0x1472745c35d0c71 0x2272746c6610286 0x71c44a4e8f838e) (w 0x1ea40ea88949d23 0x3a560ea87b09d27 0x2032192c0af0649 0x3a3c40a4e919d22)))) (q (q (q (w 0x3a5e095855a9d1f 0x1f4a60fcc1f1129 0x344a74cc89d03a6 0x89c3564e9b86e6) (w 0x117441f46ad8cc2 0x389241fc4570e36 0x37cc3b94e9d86f6 0x3a861758cb89d3f)) (q (w 0x3a8e456848911a1 0x3a6c6228e3511ad 0x39461bb8e509d4b 0x25fe330897f033d) (w 0x2b9a753c5db1665 0x122440b4ae787b2 0x73c3f64ea99012 0xb4c1dd4eab912a))) (q (q (w 0x192c327889e9d5b 0x263c5fa87f09d5f 0x31e471247f197ee 0x7a463c4eb1836a) (w 0x378e6f188909d67 0x32e249ec93d113d 0x89c3cf4eb585fa 0x1ab44324eb78f5e)) (q (w 0xa1275ccc6f1136 0x7fa75dc06100ca 0xb0c15e427984f2 0x118422b89a89d7b) (w 0x355e1618d569353 0x3afe473822710ed 0xf023c5c6610f15 0x71c4004ebd9d7a)))))))))) (q (q (q (q (q (q (w 0x3b0e6b7872c9d83 0x205253dc66114f5 0xbfc6d74bef97de 0x67e330819e9b5f) (w 0x13d20d1c6610345 0x19842bb44f58cc2 0x15ce33085728aef 0x6920d0c6610341)) (q (w 0x19844a141a58cc2 0x147e330851e9287 0x146a28ec6610a39 0x19842ba451b8cc2) (w 0x15c633085708aeb 0x13e22b7c6610add 0x198427d44f98cc2 0x13de33084f689f7))) (q (q (w 0x11ca290c6610a41 0x198423a44738cc2 0x11de330847688eb 0x272a4e7c661139d) (w 0x198454149cb8cc2 0x29e63308a789507 0x2a4252ac66114a9 0x198449b4a918cc2)) (q (w 0x19263308648926f 0x2cf21fac66107e9 0x19845594b3d8cc2 0x2a8e3308aa29567) (w 0x2dd259dc6611675 0x19840214b758cc2 0x1bf633086fc8087 0x217a48cc6611231)))) (q (q (q (w 0x1984490485f8cc2 0x2d163308b449243 0x245a488c6611221 0x19845cc49178cc2) (w 0x258e33089629733 0x106a673c66119cd 0x19846a8441b8cc2 0x1b4633086d09aa3)) (q (w 0x257a481c6611205 0x1984626495f8cc2 0x30d63308c34989b 0x261a6dac6611b69) (w 0x198466749878cc2 0x35863308d60999f 0x2bca3c4c6610f11 0x19845844af38cc2))) (q (q (w 0x36e63308db89613 0x125a6d9c6611b65 0x198435a44978cc2 0x19fe330867e8d6b) (w 0x308a726c6611c99 0x19847204c238cc2 0x38de3308e369c83 0x24e2707c6611c1d)) (q (w 0x198448a49398cc2 0x34d63308d34922b 0x13aa690c6611a41 0x198470f44eb8cc2) (w 0x1a36330868c9c3f 0x395a6d8c6611b61 0x19843354e578cc2 0x19ae3928d648cc3))))) (q (q (q (q (w 0x3b1632580b911dd 0x3b14763c64f1141 0x272e11389ca9d8b 0x2002764c71909f1) (w 0x218a07cca6301f2 0x260427d4a6399ce 0x339e4da81a29303 0x3b2e34289b10a39)) (q (w 0x3b361bc837318f9 0x30360cf89051819 0x202c43589cb1181 0x35ae6b587a69397) (w 0x3b3e1e283731629 0x123403b8ce718bd 0x231c47788b911d2 0x265a673c8190f6a))) (q (q (w 0x267472c4ed184de 0xf145cd8ecf06e6 0x3b4e03b81a29cb3 0x62a6fbc37b1bed) (w 0x141c37a418b80c2 0x114c2fe4ed58a0a 0x123c39687610aea 0x3b5e043847488a7)) (q (w 0x3b6624285370ae9 0x64a04ac4950129 0x26d423a4edb964a 0x3b7605f8190936b) (w 0x197276fc1310341 0x1a640d140dd81ba 0x64a770c0750d33 0xf8408c846508c2)))) (q (q (q (w 0x2d437541198a1e 0x8ec1594ee3899e 0x7411d8c189dcb 0xadc15a80ad009a) (w 0x24a44c481a30342 0x90c2d4401d866e 0x8be772822e8b53 0xefa60cc43911a5)) (q (w 0x7637383c1003a 0x3b9e0d6814d0e8d 0xeea550caa119e6 0x196c103835f073e) (w 0x87c112825b04c2 0x1b9c4c482b7056a 0x3ba65b180a08777 0x1ed2775c0d30302))) (q (q (w 0x73c3fc81d51542 0x71c40c81d30fae 0x34c7744aa1836a 0x37cc3a34ee98222) (w 0x1ed455080fb01fa 0x75440c87d70ff2 0x2a860e381d3039e 0x1f5c776c37b1a25)) (q (w 0x22846f987b503a2 0x3ec3a34eef9542 0x232c64f4ef181fa 0x22843a388e31a26) (w 0x1f5c0e887b51542 0x6ba777ceef1de2 0x3bbe0da8eef0182 0xbdc17e8bf718e9)))))) (q (q (q (w 0x1f5c3da8ef39712 0x3bbc3fc81c9039a 0x3bbe55088a1036a 0x27c71682fd18e9) (w 0x446088811301a2 0x31d24c2c0031309 0xbf40948ef586e2 0x27c0c98b8b05ee)) (q (w 0x3bde47181110142 0xbf463a8371177d 0x3bd277cc7f900ca 0x3be41e18efb86ee) (w 0x1d1c0118ef700ca 0x1f5c45080c1130a 0x1fe2011c7f90f6a 0x1fe40328efb177e))) (q (w 0x26140888188930b 0x11e445c41118ff2 0x1ed4011811088f3 0x70c0e281bd0fae) (w 0x22840da8eef1032 0x239542 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(10,3925385817382702776456505317245334546639101966),(14,589390329183402365469699661432475378507790),(16,487301631484064890391735115939970007236679),(17,10134372385),(32,109413823348873),(33,1425454),(34,1523798),(40,3539072),(41,8117342099539577962640),(42,74054823978149208564908171),(45,113809856487558),(53,62871669612204502599942280),(69,1582191371073917348503010435743750),(74,82211124914145817679478792),(75,869295893823275036),(82,594274090083935937877033230476),(92,1974465),(108,134700644655253),(110,1012654900665982928595003195398),(124,10604445719),(127,10604445847),(128,109411608748178),(129,1657386792527913033),(140,586852495399830085237791187092),(141,65591900280288359054712972),(165,1825580289944514897476308764278790),(170,7084391984306607669281),(181,120410080764043),(183,981871590655615111),(189,108816532138533191453835302),(190,576496490458316832),(197,66496823744058005491163275),(207,1288047087694594070),(208,1288047087694594062),(209,1288047087694561294),(210,1288046537603203086),(212,720663361889706119),(223,1103514415159451855),(254,19109924334234076596652248870003597359),(255,94018043199622),(256,842257802512646278),(257,124804368777350),(259,14905419600110310195234),(260,92918531571846),(261,95117554827398),(262,99515601338502),(269,194621209362531),(278,10847144907794660253702),(279,411078048925822023393198867443441444667426),(281,11678318759),(282,11275657350),(294,15637995687),(298,38688873246482259215908886),(308,10994520702001000833034),(309,10994736874783114616842),(310,10994736881380184383498),(316,842269349062525062),(320,8707921672960638042284),(321,1053944579064430763),(322,1053937981860438154),(323,1053944578930204810),(329,960671695881713977011655163933),(332,18112759891526742782501742838389424141),(336,8633972545088243720330),(349,70729023469513376347193503),(365,96718788228417418722279441),(389,1080969475564880016),(390,6288294749438710112992674367979542),(401,1338782651207984607975840436797446),(402,282280554095039643588122443799),(404,12483723443),(405,12081062034),(406,2353044272575195376354240345006122),(422,1085489020795486384),(425,1085495067438227601),(436,96718788228419618550841369),(477,4828285576670432177931104467669742351640838158),(486,9003056068441828425881),(491,132502695165982),(504,12027664488512367419398),(505,2068998919981883390543564107759622),(506,827042477460455760500823244872),(517,129757674610888),(525,4169432583401338306577),(526,981847947866824794),(529,2028466291749516073564784185065478),(530,129207314809039),(532,134156526633132),(535,1058466323519676623),(536,31243321878943707634555287773012210295862385197087),(542,15772278923),(543,1058470171944280203),(553,15200693639616548700192),(568,12322906976431257542726),(569,1504246261309063182),(570,1504246261309030414),(571,1504245711217672206),(572,936859786455957582),(582,927820695726858321),(587,4722884429816101527578),(589,564566249777520207764793729160),(606,12470404365078758055954),(607,12470512451469814947858),(608,12470512453668838203410),(609,990912328840241299),(611,14832787611),(621,8634062628074497917066),(622,14698586266),(629,12618500737974256984086),(634,1540279456911474758),(635,1540279456911474710),(636,1540279456911376406),(637,1540278906820018198),(644,247614909629780805311978291224),(645,1085496717980852429),(653,1558296054712647754),(654,1558296054712647706),(655,1558296054712582170),(656,1558295504352788506),(675,1026942225773822109),(680,1558295504352665629),(681,284754017687187878264692801561),(682,34155548960833047976206358),(683,1288061931101593622),(684,34760011924705551143452694),(685,12765628834750780792858),(686,12765628834200420605963),(687,316947410622438421332469669935),(688,8296213655892576140887563882840074),(689,4722722293080878473238),(695,1585337443753328720),(696,1585317652275527712),(697,1585337443753328672),(698,1585337443753263136),(699,1585337443484827680),(702,194620672491619),(703,194621209395299),(704,130307833077937),(705,12618090910408166268950),(710,981870484633411611),(711,16175112400),(712,990912328505090187),(722,1540278906819895321),(724,31738066224965565326655522),(725,1621357445551554600),(729,9003092090641509187752),(741,1062978719843696715),(747,32947139713123221101887532),(748,1639371844329504812),(751,1085496717980688557),(756,132505379643537),(758,1080994218401956012),(776,8892393620597372199057),(779,13651113095330339184727),(784,204517015191604),(792,16376537323),(803,38991215381850356149624857),(804,3473536),(808,14351864145614343323654),(809,13893189766),(810,14499438098204019736582),(811,14647012050793696149510),(812,14315123789751604543522),(813,14942159955973048975366),(814,15089733908562725388294),(815,15089887040847405711394),(816,21269940092459379959954090940745121821),(817,1896046233139953702),(818,35063092006408789468790858),(819,3514655),(820,3547451),(821,2842752),(822,3350793),(826,6288294709540321106910483858055195),(827,3514641),(828,3186967),(829,3514649),(830,3186971),(831,14206428078128464511811598),(832,87421711753302),(833,3383583),(837,247607352773352924822072737816),(838,4722776342873476685846),(839,3318049),(840,14499591230488700059682),(841,14647165183078376472610),(842,14794739135668052885538),(843,14499591248083033849922),(844,14508844018487257410486286),(845,990912328437588107),(846,10884029392041627942946),(848,3186987),(851,3383599),(854,4722830383870988599310),(856,316946806048744545341571121166),(858,14508844018487257410519054),(859,1666430276136091730),(861,1080985420496978064),(863,120409073991839),(866,3547447),(868,6899798441130074357846),(871,14765465781),(872,4722848401019082522671),(873,586835264922934209310628372494),(874,12885958742),(875,10671570967),(877,247606446115881701997610811420),(879,80273610948709),(881,34154552733070276633559054),(882,576496490189815840),(883,3547457),(884,102816485163155),(885,2028448957264014187361744988487686),(886,3187043),(887,14647165200672710262850),(888,71032804635591001771688075),(889,14942313105852063088706),(890,15052993570294320398402),(891,3219829),(893,1062974871083516104),(894,4169450597799847788561),(895,247605539200129040543652315146),(898,3481935),(899,3514703),(900,120957823156310),(901,284758853980834210783664201807),(904,3383639),(906,3449175),(908,3514711),(909,129206173704365),(910,97311141593120),(911,3383643),(912,117570471193471488694116358),(914,3514715),(915,247616118703174372530829410332),(917,711649014735487006),(919,11437373169657520111641),(920,3285353),(922,80273610948710),(925,16443400338),(926,3449191),(927,3481959),(928,284758551638698843234070356047),(931,80273610948722),(934,35738154893343),(936,1630433364417462346),(943,1080944184179867760),(945,3481969),(946,6899798441129537486876),(947,120407261962397),(949,927820695726317583),(950,132506722107441),(953,1053922586415644778),(957,10551929453568162258970),(958,94018982895755),(959,4722762847470307696671),(960,12618090910408166268998),(961,8855306452925152616608),(962,62128581705807),(963,26296202859679909463449626),(964,576510785250131994),(965,3440768),(966,316940156329556390618482655263),(967,38689869442725882091987023),(968,109412615340170),(973,100949254004974105169363023),(974,1085488471039672525),(982,810742502202146832),(990,684627416971264024),(991,579424855274829802577182949576),(1006,2842959),(1007,14564319433),(1016,58337127877493368577728540),(1022,16616688732437931716369072554770653190),(1037,132506923507920),(1038,1067478470241165512),(1040,80273610948662),(1042,837749804301860922),(1044,864771402066083904),(1046,927821796849270862),(1048,503637179181652529255754080857739783372866),(1050,981883686357368922),(1051,1026919683100868776),(1053,96718788228419618752167965),(1055,1085496717645291693),(1057,1053945129088696492),(1059,14228807867),(1061,134156526633137),(1062,15839207605),(1063,14698373277),(1064,1026941675883823304),(1066,12953518129),(1067,264950301641537240492568870991),(1068,12323339334091656585295),(1069,125359024079048),(1070,1630397080600928354),(1071,12765561280206010277917),(1087,102264782659642),(1090,837768498281513018),(1106,65889888668765151050661916),(1125,106114483216529),(1131,98967590600806),(1133,1053941280395296874),(1144,1639370194860736556),(1145,1080969473349263407),(1146,1504246261309063238),(1147,12322934004626561294410),(1148,1026940026280878284),(1149,13893189833),(1150,11142049619144025038865),(1151,2629919),(1152,16624574910307145563291670),(1153,576496490458251296),(1154,10551947470165694996502),(1155,12550594707),(1156,113813212446865),(1157,12550815771),(1158,1585315452715278367),(1159,981886980193509403),(1160,35737819283481),(1161,2028404386284037923462673126735878),(1162,4722659247634904252433),(1163,70374918848544),(1164,70374650413088),(1165,131951059845201),(1166,1080950781651853342),(1167,153825742750172195953045889649568328777762),(1168,4722884455657577693222),(1169,1058466873409683663),(1170,117570471175457090184601610),(1171,1026937277300465809),(1172,3547423),(1173,129205167055014),(1174,11142297321521979711530),(1175,1058466323049865370),(1176,11806425149669892284448),(1177,1080983767806247005),(1178,1085496717980688523),(1179,576491542320398358),(1180,22951780374),(1181,13355924648406880313355),(1182,8855301932278463569979),(1183,8670739917045080899614),(1184,87971601784967),(1185,1585329197147168785),(1186,1802453),(1187,10551947470165694996494),(1188,11142315338119512449038),(1189,1288059732078305294),(1190,16375980203),(1191,1445688469694529562),(1192,132506923630800),(1193,7490080713748104462364),(1194,132506923581642),(1195,869297544836251801),(1196,80273610948694),(1197,3514721),(1198,34155548960842945191600160),(1199,576510785451458589),(1200,105563720523806),(1201,24181431311148993462222862),(1202,3449143),(1203,247607957310063223079140941863),(1204,1085495615381930070),(1205,2892123),(1206,2842939),(1207,3416379),(1208,105565599572026),(1209,119859653386330),(1210,6862904954082770862138),(1211,120959232483488),(1212,120410416455834),(1213,3481903),(1214,316932297130984129881297854486),(1215,16926990787607296603275286),(1216,1292580927314640918),(1217,8154375214119725023388),(1219,4722830383871055749134),(1220,3547439),(1221,12953493664),(1222,2810191),(1223,106114617548960),(1224,125359158419656),(1225,2892119),(1226,2150183023526277184971203076702218),(1227,98967590600790),(1228,14315123807345938333762),(1229,120960977199251),(1230,229),(1231,720663362091032723),(1232,842261101920067731),(1233,120409073901718),(1234,13577871088677286715472),(1235,842260551895662682),(1236,1058467422225785007),(1237,132504104665263),(1238,316932297315451575566598406158),(1239,12987084339227201765408),(1240,3416411),(1241,2842967),(1242,1292577078822617102),(1243,24181431293125797785845777),(1244,132504104575136),(1245,981847947531182163),(1246,837755299443515453),(1247,837755300248821821),(1248,981890277722185792),(1249,1080959577744744497),(1250,8633787858466026315806),(1251,15839494325),(1252,102816149790859),(1253,47755742930957153228472334),(1254,837756402579324955),(1255,576478346570022926),(1256,132505715417264),(1257,1080983221473689744),(1258,131955691233424),(1259,11585037196439035699226),(1260,203417369329699),(1261,3449203),(1262,66195588431350926515830928),(1263,132502963200105),(1264,716158662750707862),(1265,8634062630277010899082),(1266,7084382987553988771984),(1267,119852807610407),(1268,86871082803233),(1269,13893156945),(1270,102816753819802),(1271,1010267275124060900622499700743),(1272,833264898989719638),(1273,16624574905800796888285198),(1274,15839469781),(1275,29922832695026112912244742),(1276,2170465435547780508135207559380998),(1277,3416435),(1278,11142315338119445266446),(1279,55616823422433217888854151),(1280,10201784459),(1281,106113543676058),(1282,120409476554909),(1283,13726043985930529177650),(1284,1802349),(1285,87421510418571),(1286,114363102060679),(1287,11142887295272188502030),(1288,1053944579265749130),(1289,91819892490375),(1290,1053944579131490442),(1291,13355960682153647882282),(1292,11745443991),(1293,6272604610430912225310),(1294,1085492868750647503),(1295,986404330495271062),(1296,13208332681418425950255),(1297,227),(1298,129207784136843),(1299,129207784259693),(1300,129207314800838),(1301,8892393606303452627088),(1302,1026942225639629000),(1303,8634062628074900676755),(1304,132506923581610),(1305,916185044975410292786373419106),(1306,932356185352691847),(1307,129757003481244),(1308,129205167063215),(1309,1802357),(1310,134156593750236),(1311,1026942225639669967),(1312,1026941125658230984),(1313,1053947873639292992),(1314,14765433011),(1315,958557),(1316,990912328639144083),(1317,986403781007851659),(1318,3481963),(1319,15906234541),(1320,14765383853),(1321,11745444009),(1322,1585329197147226129),(1323,1053944579131490459),(1324,14765629643),(1325,11585073225236054728730),(1326,716158662817660982),(1327,80273610948654),(1328,3416427),(1329,460561452792494988757978964000),(1330,7181459542),(1331,132505044328583),(1332,120410483581133),(1333,1914089222441615402),(1334,61479127544630898690383651207710572578),(1335,262466865186225991416331452422),(1336,1058466322915647686),(1337,648548036309671951),(1338,783705503623798799),(1339,10551929440923711389721),(1340,70374918914080),(1341,576511335945879578),(1342,4722848418613416312911),(1343,2028466290842674116885172300431366),(1344,8634067138824709456076),(1345,16926990841650492131688462),(1346,120409074057375),(1347,7505387856700126030729720984199195),(1348,1058448728716075162),(1349,106115221397657),(1350,134702725243050),(1351,38688873214930670927953942),(1352,10551803340134145040406),(1353,1504264403250921486),(1354,114363102093451),(1355,134155721203912),(1356,109412145684615),(1357,129207784661197),(1358,129207784562893),(1359,87421443293329),(1360,7650943009),(1361,576478346570055702),(1362,122406174417886809864421391),(1363,94018647244934),(1364,1657386792527921231),(1365,869295894494912657),(1366,114363102224523),(1367,1998941),(1368,87421510402081),(1369,576493191252230170),(1370,13726043985930529439826),(1371,932356184211669127),(1372,106113543618705),(1373,106114684551225),(1374,1053944571010342955),(1375,1950088878576943126),(1376,13577312604387052888111),(1377,8670996659617572446408),(1378,113259898937422),(1379,94904624852840169098043423),(1380,12765561280205473407007),(1381,16376496221),(1382,1058448728715903115),(1383,891425031278863905493223014470),(1384,1802421),(1385,130306893635789),(1386,11437373169657520209951),(1387,8707921672962785788108),(1388,1933493),(1389,247614002861602096447494873094),(1390,102816283877533),(1391,12507189738243388162054),(1392,10551893412126692425745),(1393,96718234826095207838384153),(1394,8043483057952845250653),(1395,121510666248348),(1396,981886983818403975),(1397,1053925882802675799),(1398,12953452601),(1399,12953321521),(1400,3039567),(1401,576493741612023834),(1402,12953321529),(1403,85772108693537),(1404,64640729236572871077548868048787881999),(1405,114363102462091),(1406,70730204164734479723225288),(1407,8634058125577939419336),(1408,1585329197416046624),(1409,8633913992795529773191),(1410,13318846477486608433158),(1411,8892389113699881304268),(1412,35738087718941),(1413,72846340947973834312122568),(1414,5940567715208625569808),(1415,10738720791),(1416,1085492869086191823),(1417,120960976576587),(1418,12550832298),(1419,10552235715936553009183),(1420,12549775387),(1421,128457260727661745998151750),(1422,1062978719844114637),(1423,901329760518984575619112189995),(1424,1933405),(1425,5973131289),(1426,125359158263965),(1427,33853944681719847509622818),(1428,11142099159290017587238),(1429,132504104468625),(1430,716155363745538102),(1431,123615100291544634567647238),(1432,132506990485703),(1433,132506990485680),(1434,842269347921715334),(1435,1085473625417654417),(1436,8892398117600668303566),(1437,1504253408134668358),(1438,8296332496021207130562548075782162),(1439,103367400792108542938767439),(1440,130305953980587),(1441,1378133375638200343),(1442,576524531696156754),(1443,12618090908207934595091),(1444,117269494144196338226946082),(1445,1085496717980950733),(1446,16175161564),(1447,1630361895557636173),(1448,13318999609771288756258),(1449,16376537261),(1450,129757070647499),(1451,1058466873409265803),(1452,869297543963713689),(1453,132506990739537),(1454,1085496718115152076),(1455,102816082534539),(1456,120960977633482),(1457,1085492868750647441),(1458,8633918497494803005611),(1459,11585037196439035723823),(1460,120960977158219),(1461,981870490338172944),(1462,8634067138824843673804),(1463,534854176828936409132123234440),(1464,11806749443478283321376),(1465,2150183021712667094620374800023562),(1466,454634856505781752285016908601761049657410),(1467,125358889861273),(1468,87421711761553),(1469,12953321625),(1470,122407096840658888262115334),(1471,106115221364881),(1472,122105197422654854925770786),(1473,134156593627341),(1474,1666452816124461106),(1475,1085466478122246230),(1476,106114684551321),(1477,125359158403281),(1478,15772385453),(1479,106115221422129),(1480,7969754636150751019153),(1481,986403780672577695),(1482,893021),(1483,111829881547431942942285874),(1484,10551785325185745502233),(1485,12953452713),(1486,1085497268139303115),(1487,6494033124652764766344),(1488,13097638680886774136866),(1489,98967590600758),(1490,123616834470152191827386402),(1491,12550815787),(1492,1085492868750573725),(1493,120960977592525),(1494,8670987639222433071242),(1495,1639371844329496620),(1496,120409073991837),(1497,127557845844085),(1498,16376488109),(1499,125359091187912),(1500,7969894269181756645524),(1501,16175161552),(1502,10551929453568162258958),(1503,106115221397649),(1504,12953297049),(1505,869297543158374545),(1506,129206509478033),(1507,129206576603341),(1508,932353985255563403),(1509,86441553801713007995387935),(1510,106114684543133),(1511,13208332681419164295238),(1512,711654509138894875),(1513,13960339527),(1514,13892198471),(1515,129205167055002),(1516,16175038669),(1517,87421510426771),(1518,120407194804371),(1519,11745443974),(1520,262466865186225991416331493382),(1521,120960977551507),(1522,132502896558225),(1523,120411087610010),(1524,1053962173465280650),(1525,842260551895662646),(1526,8670987648019868237962),(1527,8634058098081557733406),(1528,1085486820698218641),(1529,86865042743321),(1530,106114214731921),(1531,106115020095641),(1532,106114483224721),(1533,8117409653533988520083),(1534,28723126303),(1535,990879889489027212),(1536,14765400237),(1537,869295894964723857),(1538,12550750355),(1539,869296444452053046),(1540,86871888756769),(1541,1026941125658214554),(1542,86445058993852977741291542),(1543,16443138194),(1544,1950085030084952078),(1545,316932297315501115712523730970),(1546,98416425255046),(1547,1026941125456904346),(1548,1058459725509574746),(1549,102816082509963),(1550,96217066455174),(1551,981890282084319265),(1552,96718788228419618215272465),(1553,1504245711217238030),(1554,120407261962379),(1555,2089335797133173826439968242941962),(1556,134155050057884),(1557,8855274904080005603375),(1558,111829918476942290041921591),(1559,11031603344631304355874),(1560,125358621393053),(1561,1878064824006098994),(1562,576487143736950822),(1563,11437499272096421175334),(1564,132504104665261),(1565,131957100290220),(1566,13060772240176380764199),(1567,65288783458239153595138196),(1568,1085495618066653389),(1569,131949046407185),(1570,106114214764689),(1571,116009148301459),(1572,120410684514451),(1573,120410080534685),(1574,4722884455657577725994),(1575,14832787602),(1576,8634058074443668545626),(1577,15637995654),(1578,14564253830),(1579,13651113095330943262770),(1580,132506990543049),(1581,129207784546474),(1582,927828394320977935),(1583,12322888959833724805134),(1584,7600959369563341914247),(1585,12322888959833657188366),(1586,12617969311018801094687),(1587,105563720646689),(1588,7600896314770914394139),(1589,8855274911783164182555),(1590,125359158403279),(1591,7600923336362504347663),(1592,163425616307353245215308726278),(1593,797233348962942992),(1594,98967590600818),(1595,8412584591307564245127),(1596,106114617442449),(1597,986376289995923603),(1598,8412526042313250930856),(1599,102816149790893),(1600,102815747006603),(1601,810742502202261534),(1602,864790096045736000),(1603,102815008759955),(1604,7084391984856363483200),(1605,105558418448448),(1606,123323641973908741550309414),(1607,129207784399021),(1608,129207784300717),(1609,102816753819818),(1610,131955220938833),(1611,837755298839748666),(1612,85768148836406),(1613,132506923598000),(1614,12416508038),(1615,1026926830329102471),(1616,102816418054290),(1617,806231754809622662),(1618,102815948292235),(1619,102816753598610),(1620,842272097774551186),(1621,927798153926205494),(1622,12416557227),(1623,63229100056630),(1624,648561780674912271),(1625,71032730812578761746538634),(1626,91819959640199),(1627,1058470170803527855),(1628,106114684625056),(1629,96768768680071),(1630,56523923687580201645129758),(1631,96768768532615),(1632,59485224696296469153607600217912557602),(1633,7302553856236453113800483941245000),(1634,1080994218401956011),(1635,12416573609),(1636,990912328639144093),(1637,65289410570967669760229521),(1638,13355929156955920621615),(1639,255041945181199821217651351566),(1640,83570534850647),(1641,106115221545133),(1642,869296444452093982),(1643,1053962173465305226),(1644,13577380161131182161968),(1645,15200693639617622704176),(1646,131955220422710),(1647,918845935957803149),(1648,869293696008462390),(1649,65288783476248604570755208),(1650,927828388281180175),(1651,72543149947084032430047254),(1652,7527086821577518686344),(1653,716156463526002742),(1654,106115020071065),(1655,13356040359),(1656,132506990534857),(1657,87421443252359),(1658,12322888959833657434129),(1659,128657693171867),(1660,120406858768467),(1661,13208386729564038815782),(1662,1058471271456170138),(1663,927827294809628700),(1664,108202698242195238399959087),(1665,11812593703),(1666,132506923434160),(1667,16175112368),(1668,8634058125027646193798),(1669,113810930229382),(1670,864776894657339417),(1671,96768768565387),(1672,87971601817739),(1673,106115221414045),(1674,66196326490280453752537226),(1675,12953518113),(1676,129207314800841),(1677,68915413334124902462079110),(1678,1026926829993599151),(1679,1026941125456511115),(1680,856725237389638869256136818714),(1681,13355924648408021327914),(1682,130302598029450),(1683,16175038637),(1684,1026919682631073959),(1685,134154915610729),(1686,12953444521),(1687,1067478468093370536),(1688,123615100178952994481725446),(1689,132502896590993),(1690,8633940987997967613990),(1691,8855148803289835233310),(1692,120410617364555),(1693,927828390495969310),(1694,11437499272096421175318),(1695,120409073901611),(1696,810742502202212376),(1697,102816082665619),(1698,1026919682631098536),(1699,113254932537383),(1700,1630433370859986986),(1701,1085495067438088337),(1702,11437373169657520111647),(1703,3367548648892260790728930442054176270729756678),(1704,10551803352778528759833),(1705,106114684543121),(1706,86441406128679025882931226),(1707,1360184405720948774),(1708,96718788444595699669393440),(1709,86441553765684210439553055),(1710,11437247068317056942099),(1711,86441406191729420733243409),(1712,3288653839),(1713,1819518574713471015),(1714,3506304),(1715,986376289861714068),(1716,247606446115877198397983440924),(1717,711647911733485583),(1718,5903674262249270198358),(1719,3383424),(1720,102815075917981),(1721,123314603015258981840519234),(1722,747805852612901954708832616486),(1723,10847144907794660253719),(1724,6789090952341407989849),(1725,842259452384034902),(1726,1914089222441812010),(1727,120410483581067),(1728,108202661326189092844003375),(1729,1085466478122491990),(1730,129206509478058),(1731,6641584557594231545942),(1732,113813010833543),(1733,869290945887281238),(1734,960671696029278924051612762146),(1735,14955417426364607916704153666395979791),(1736,869293146118553686),(1737,1085473625216540847),(1738,13577380161132188532753),(1739,5829878276556489662598),(1740,292766414593589277),(1741,4722758339472834953238),(1742,87421711753363),(1743,35738154827808),(1744,1002758937318736161087940681743),(1745,864774697312247872),(1746,3408000),(1747,576493741612089370),(1748,981897978128842833),(1749,132505044066449),(1750,102816082665617),(1751,8892357570357997478059),(1752,10551893420373096783894),(1753,508942496047685664),(1754,38689020838453094954303519),(1755,1067432284041068560),(1756,4722776358266639474713),(1757,1026923531458674856),(1758,16617236431784211581225751566692401181),(1759,7600923328665922953231),(1760,1053939631262097546),(1761,15052993575241854238749),(1762,12549709851),(1763,2028471238975574080618283734941725),(1764,119852807479319),(1765,1085496716705530001),(1766,8117346603139205382289),(1767,8117409653533988561043),(1768,837719562094108699),(1769,65288783476248604570755222),(1770,55616823422429918951276689),(1771,105563586428961),(1772,13208332681419566997542),(1773,16616688715104353277841031299877453839),(1774,131951596798041),(1775,15839486109),(1776,1080962878159519856),(1777,927847086824210465),(1778,111829881506892948957519927),(1779,70728027219221609805037674),(1780,8744535901644524716168),(1781,122407096840672632358789126),(1782,19109680895795185690677187267669344262),(1783,105563720744993),(1784,981890282352779328),(1785,87421711687819),(1786,7084391984856363483169),(1787,12953313433),(1788,1026919682966642856),(1789,1049464069583937707),(1790,837755296490463263),(1791,108203104088588605979025455),(1792,128655813378154),(1793,869297544232272025),(1794,7600896314764337471503),(1795,134156526633141),(1796,837748699420696607),(1797,8855491099955487432747),(1798,1080963428250927248),(1799,86441406101644783734988825),(1800,109412029912708484048576559),(1801,105563317084191),(1802,86871619674145),(1803,842274847291859101),(1804,85772107784223),(1805,86871888822305),(1806,1080925489059192903),(1807,576522880616620064),(1808,15680196381248863199246),(1809,83572548091937),(1810,86871620321313),(1811,83569729544279),(1812,1080949682677350433),(1813,869295894763405457),(1814,869295894763380881),(1815,71032730817082911062605962),(1816,8892389113697733558444),(1817,8670987641972285980846),(1818,106114483200145),(1819,708167595791243854139286085654),(1820,113259362271313),(1821,981886983817895994),(1822,8855504605810728960144),(1823,8043618117555973234715),(1824,86446239585456102966550550),(1825,916185045491923666189163905088),(1826,503678055356426800436371287143981313679387),(1827,128653061865561),(1828,85772108242972),(1829,594281947880267333963476230187),(1830,103371200875429273300230166),(1831,981870487519322139),(1832,869290946692645017),(1833,34156102417216048789192733),(1834,981871590654828571),(1835,1585329197147217937),(1836,106115422879919),(1837,12322934004626561294350),(1838,105563720712225),(1839,864770297587572761),(1840,864793393237540897),(1841,842260551761551505),(1842,12987016784682498129949),(1843,5792971277609987088524),(1844,927847086958428193),(1845,120410617389210),(1846,105563720302625),(1847,7084261373319203307553),(1848,117570471157442691138142214),(1849,113262583144512),(1850,109416420616143826665865263),(1851,7084360466806669058079),(1852,109412029908202684592807978),(1853,8892262976621531725963),(1854,8412557572458780418214),(1855,11437814574651831443511),(1856,120410416308363),(1857,1053962173263995015),(1858,579421832517504857892661223576),(1859,8855279415932480438384),(1860,102816082387078),(1861,134155989614649),(1862,12765561280206010277919),(1863,1053947876525031457),(1864,981890282486972449),(1865,981890281547448353),(1866,1053921484755968033),(1867,12765845015779298992207),(1868,1053947876122378273),(1869,106115020087453),(1870,869296443512455201),(1871,70728027219216661935603818),(1872,106114617516192),(1873,1080983771161509969),(1874,869282149794193510),(1875,132506923376816),(1876,1080977170870444062),(1877,981890282352754721),(1878,96718788444595699669467183),(1879,16107700353),(1880,869290945954381857),(1881,106114617417873),(1882,106114214789265),(1883,79167991635984),(1884,62266763971516821129257002),(1885,8633859946850014077069),(1886,96720522695278442079256608),(1887,131948911910951),(1888,86865781112865),(1889,2891904),(1890,1056882),(1891,12885958770),(1892,1932092624492609558),(1893,1292583676697788442),(1894,8412584594056276205740),(1895,106115422879914),(1896,6899893027719043416150),(1897,10551893412126692392977),(1898,15052993573043099418649),(1899,12322785372643577421855),(1900,12987084338676909056032),(1901,8412616105508497162380),(1902,8117517738275576635532),(1903,10551803340134145040398),(1904,14508844018487257410486289),(1905,16617236416925606785221221818539524102),(1906,11142090152090762821673),(1907,48362899556348220757033074),(1908,4888625263500792456934719464022156),(1909,4888625263500792465943018230390920),(1910,106113543676057),(1912,716156463526002802),(1913,869282699281571954),(1914,7121276472952225996914),(1917,869296444452053106)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2524997,get4 s2524997 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2524997 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x44671a8efb177d 0x1fe24c2cdd518e9 0x7140de87b50222 0x2062088caa11142) (w 0x6d40888aa18362 0x70c55041118046 0x6d401181110fae 0x4460c280a08047)) (q (w 0x694550c92900a1 0x2b360b18acc9bab 0x6b2777c2631565 0x73c3304ef783c2) (w 0x104453846618c96 0x192c6dc4411882e 0x25ae4b5851e9df3 0x219247ec2d511f9))) (q (q (w 0x3144f14efd81ce 0x9ec5ef4eff82d2 0x317c4c68b3e9e03 0x3c0e25a8a7a931b) (w 0x3c1625284a30df5 0x3c1e18e81310f0d 0x14823c3c31d0f0d 0xbbc0214f09896a)) (q (w 0x3c3662484c49e17 0x107a220c4570881 0x9611a802519de 0x1c6447a8b1309f5) (w 0x3c3e36086c30e0a 0x346e00580071a35 0x26d603b89b51da5 0x2192788c64f1909)))) (q (q (q (w 0x226c44e88a103fa 0x7f63278897111e 0x85c7884f138086 0x11f2109c2190426) (w 0x3c5e5568f15888a 0x18e4127884d1a89 0x181c3028a1d0c46 0x115c23e46078536)) (q (w 0x3abc10986071e2e 0x2e0e3148b829e33 0x3c5c75785e50c12 0x3abc10986069e37) (w 0x253278dcf191e36 0xc6854f1d8c46 0xa1278fc2871a17 0x28d43294d0b9a16))) (q (q (w 0x3c7c68589c9088a 0x341c50e84991e3a 0x226a4e4ceaf1e36 0x179478a4f1d8c9e) (w 0x2724757860d155a 0xdd46a249c99e36 0x2f1c1f04f1586fa 0x22643188623143a)) (q (w 0x3abc32785db19e2 0x160420549c99392 0x3c6e327889c978f 0x193c450878710c9) (w 0x3c866498b148f0f 0x3c8e1ae81fd12e2 0x3c9631c86010815 0x3c8c793c2bd0085))))) (q (q (q (q (w 0x2f1c7928f298bde 0x12641f086231392 0x28c2795c213093a 0x3cae4e48f2b1446) (w 0x3cb62d7824f0c1d 0x183c2f285ad15fd 0x18fa57fcd050c1a 0x18d657f86030c6a)) (q (w 0xc1423f8cef0581 0x272431a86090bce 0x18d67958f2d15fe 0x2192797c64f1ce9) (w 0xacc1138f318c9e 0x98c79787551312 0x3c6c78e82ef0086 0x189458a89711e22))) (q (q (w 0x179c2ed86030c72 0x190a799c2c30b9e 0x28c42228f3588ae 0x33c423e8a2315f6) (w 0x3cac57f86351e66 0xc7444546359392 0x18d631a8eae9393 0xd744b88cc71e25)) (q (w 0x16bc7968638998f 0xf8c07c84fa9e27 0x68a795c47f035e 0x3cde633896101f2) (w 0x3ce631283750c71 0x3ce47888f2d187d 0x193c7214c3f8c1e 0x1c5c3898a4d13f6)))) (q (q (q (w 0x30fc78681f11e56 0x12ac26280bf018a 0x10e450e86d50a5a 0xf8467885e70b5a) (w 0x25141098b610866 0x1e1a0f8ceaf0c6a 0x319c4b08f3306ba 0x29240b089711422)) (q (w 0x82478847878256 0x14a43c38a67041a 0x16b42f3860f03e2 0x10ec21c83e119e2) (w 0x25145b08a1d0866 0x18d475786d50426 0x2a54556805e83e3 0x23ec4c8405f8876))) (q (q (w 0x1e1e109863503e2 0x1e1c29389ed1429 0x3c44012830500be 0x183c0368f130c72) (w 0x16b42f3863b0bb6 0x15142a48cf1093a 0x3abc10981f11322 0x3b74296405f8c6a)) (q (w 0x1f7c02f406d82ae 0x18d6160804283e3 0x17c109899110a1 0x1312219c43303e2) (w 0x26445208be309b2 0x84c21981f100be 0x84c588847c8867 0x1e723c3ceaf00be)))))) (q (q (q (q (q (w 0x642428c05f0932 0x1114001805b00ae 0x21441f084e50866 0x1e1c0f88899145a) (w 0x6bc40244e580be 0x13940f987e50c8e 0xc02d8afb0906 0x21445bb84450f8a)) (q (w 0x10cc44a88931d5e 0x17c3c38899145a 0x2d7475741f183e2 0x7c43c3805f086a) (w 0x3c4202fc64f1132 0x10ce2f381f195a2 0x3abc6d584e58c86 0x1284757464780be))) (q (q (w 0x342c791478780be 0x18ec17a86390086 0x33c42f4860f12a2 0x17c4c885410b5a) (w 0x3abc2f782130f0e 0x3c64791863890a3 0x10c2f785db0c06 0xbec788862505ea)) (q (w 0x36ac3c3885115fe 0x3c4456c8eaf00be 0x191c4288aff05f6 0x17c7578dab0f0e) (w 0x17943ef83e080bf 0x191c02f84e10426 0x18bc30446479d5e 0x3abc02f864710a3)))) (q (q (q (w 0x3a0c23e405f8f0e 0x2242323c47f18aa 0x1c5a3c3c05f0c9e 0x1c2c59f85cf1636) (w 0x1762508c57b07d2 0x2b2c2ad4a2d8eae 0x2ad426b86649493 0x16ec3a789db0a2a)) (q (w 0x2b2e32788968ccb 0x3abc27e8a110da9 0x28464b98ec70f0e 0x1efe4c8879d0f7d) (w 0x1cf44a48d811961 0x3cbc3aa874f1312 0x3abc18082ef0086 0x3b1c2bd83810f0e))) (q (q (w 0x2bee1618f1b1e3a 0x7d41e984b91609 0x13d4567807f0032 0x1c5439e89490566) (w 0x3cbc3aa874f1312 0x2b2c75785ef04c6 0x3c6c763857b0702 0x1d563c38f1d07d2)) (q (w 0x2c1606d81b101f1 0x8f43a2825f0d21 0x168456785bd03ea 0x1c5c39f8a4d0b36) (w 0x2fc40f98b0509f2 0x17bc57d8f11065e 0x3b1c2bd8acb1d5e 0x3c741f4850d1e36))))) (q (q (q (q (w 0x17c5b685490f0e 0x1d5402183db07b2 0x13f41fe82c30daa 0x274462c85cf0bce) (w 0x17c78d8a110f7e 0x206c78e82131d5e 0x206c75747559d5e 0x21464288eae9037)) (q (w 0x13f44b9870b1d8d 0x1a42508c6d50f0e 0x7d411e874504ba 0x166c2d08acf0b7a) (w 0x3e211ec73f149a 0x1c5c27c80db1346 0x281a11ec043047a 0x96437b83950622))) (q (q (w 0x27ec56785bd0e8a 0x1c5c389873f149a 0x2fc40f98b0509f2 0x17bc27e832f047a) (w 0x1b541f48acb1d5e 0x15ec42783fd0f0e 0x5aa11ecf1b1d8e 0xbbc0b5c28500ba)) (q (w 0x173c11e8f11162a 0x3abc2f28b770bce 0x18ec5b6423d8426 0x1efc11e89d08d23) (w 0x3c6c42885cf1422 0x3c743aa89711036 0x8f61098eaf00be 0x1bde02f864f1b7d)))) (q (q (q (w 0x25ca38bc2fb1e21 0x3c1478e8ec7131a 0x120c3c382131d5e 0x3c6c5088f1c8eab) (w 0x1d542e784a316ba 0x3abc27e82130daa 0x13645ae8a81047a 0x3abc02f8b630946)) (q (w 0x1d56109823d1716 0x1d54253845f0c85 0x105c1098b8b00be 0x1c2c78e4755847a) (w 0x1b543c384fd0b9e 0x2d7454089731e36 0x3b1c02f8b8b0946 0x3abc11e8b6309b2))) (q (q (w 0x8f45b189f50426 0x1bdc251ceaf0426 0x271c78847558eaa 0x1efe75782e905de) (w 0x117c3df8c410c15 0x1d5402184a3094e 0x84c11e8b8b082e 0x1f1211ec05f1d5e)) (q (w 0xa3c1c744a39dfa 0xc741ad438f852e 0x23d43ee851a894f 0x26d23aac3e9096a) (w 0x12d436a47dd81e6 0x2ce4321481b9d8e 0x1bdc667485180be 0x18944268638931b))))))) (q (q (q (q (q (q (w 0x263478e484d847a 0xbbc4c6c0430daa 0x3c724dac2c31d5e 0x3b1c78d8263065a) (w 0x2bc4239432d8086 0x15e421089d18c32 0x187c1968a310b92 0xa6c021863f0dee)) (q (w 0xc744da8f1105d2 0x3cc424184a50586 0x3b1c4b88c591666 0x21444c885ad109a) (w 0x12ac40d89730426 0x9dc4f14a119d5e 0x59c29886bf00ba 0x2402e8ca895e3))) (q (q (w 0x120c25289b495f7 0x2bec4f189511d4e 0x14c45788f111e62 0x17c4268a1102ce) (w 0x84c42889910b5a 0x3abc255881b12e6 0x6cc50c80429423 0x149c221805d1e46)) (q (w 0xb02582c54500be 0x3ca40218605004a 0x25c4663828703fa 0x2c14298816702ca) (w 0x176c31d863906ba 0x26442d68a110bce 0x206c109897310a2 0x3abc2f7823d0956)))) (q (q (q (w 0x18140128a1483fb 0x3c8c7948cc70086 0x179c31d82870c72 0x206e11e85ad0bde) (w 0xba431f861f0659 0x129416189b51e22 0x31645998f310906 0x26442d6881b109a)) (q (w 0x594757821310a2 0x171240dc16712e2 0x206c2ed8a119446 0x274240dceaf0a62) (w 0x187c18e86f70af2 0x18fc4b880431462 0x3c4457882e90536 0x120c2528f31136a))) (q (q (w 0x176c4a88ea7109a 0x26442d68ec700be 0x1084757821310a2 0x1bdc4b149b59036) (w 0x2ccc24184a50586 0x26444b8826318b2 0x10841098eaf10a2 0x1bde4da8f1b1036)) (q (w 0x258e428852715f5 0x10c17482ef1a35 0x21344b186f71666 0x110c10989910b5a) (w 0x3abc4288545136a 0x18e237bc81b00be 0x26d437b863b160a 0x21444c885ad1036))))) (q (q (q (q (w 0x84c75785ef047a 0x206e4c889448def 0x311a428c21310b5 0x17c5b684c5098e) (w 0x179442883db0bb6 0x2e0a263c6f71d5e 0x84c2d686fb1322 0x258e2a2864290a3)) (q (w 0xb0c174871b0659 0x18fc30f8b331e62 0x258c37d86430a46 0xcb238dc9710426) (w 0x187c16182ef1422 0x2644291863f1666 0x3c4479889710426 0x2144321884d0e36))) (q (q (w 0xcb675786f7098e 0x2d8c16187bf1319 0x3abc304860b0906 0x3cc431e86230426) (w 0x131e2638eaf10a2 0xcb42638541108d 0x1014567432d8dee 0x1c2c1f4879b0e62)) (q (w 0x146c33286d50eea 0x1cf438387250a42 0x15ec2dd874f0ea6 0x109c5658eaf0bde) (w 0x3cd458344c79d8e 0x1e02332c05f0b8a 0xfa442b87150ad6 0x14cc28d86d50e46)))) (q (q (q (w 0x199478d84270c86 0x288c78e897303fa 0x15ae757832d1d8e 0x173c2ed84c71e35) (w 0xcb44b98f1d0ad6 0x13ea0fec1fd1d5e 0x26c438a8521033a 0xfa43cd87010e06)) (q (w 0x193c3d1432d884e 0x15ae5118b06898f 0x3c6c21387551d8d 0x120c22e8f1d0ad6) (w 0x14cc757897300be 0x3c6c3a08ec688bb 0x183c6828f1d0b46 0xbd44b9853308ba))) (q (q (w 0x16bc219445d9d5e 0x10ce757860f0c1a 0x3c6c19684b51d8d 0x2d8c3118a3d1e3a) (w 0xbd422e84330906 0x21c03b8043098e 0x3abc109896112e6 0x3532196c6d503fa)) (q (w 0x3c3c30086231d16 0x3cc2418f0516c6 0x16bc5688c7c8867 0x8741f484330c1e) (w 0xafc7988f1d0daa 0x131c17a821314a2 0x2584043804300ee 0x3abc0fe823d065a)))))) (q (q (q (q (q (w 0x2d8c2d6860e8867 0xbd421985411322 0x21c03b8043098e 0x3abc196821312c2) (w 0x5ac141432d83fa 0x189431c8f2302d7 0xbec18080431e22 0x183c4a885ef05ea)) (q (w 0x15142a083e10b5a 0xa0e11e8eaf0426 0x18e420f86911661 0x17c18289e504a2) (w 0xf842d6860f12a2 0x3abc10985450a82 0x316202fc283047a 0xf8402f84338bce))) (q (q (w 0x3abc10985450a82 0xb04530885c80bf 0x3c742bd8f370d0a 0x3c442e78f39004a) (w 0x17c17782e918b2 0x254478d860f0506 0x16b4763832d03fa 0x84c2a2854107c2)) (q (w 0x1f72012c23d1d5e 0x3cc478e86d507d2 0x129426381fd12c2 0x37bc1f080250906) (w 0x15142a485410426 0x11da012c1fd1d5e 0x1c5438284fb1626 0x2ef407986870d12)))) (q (q (q (w 0xcb478e83e91e62 0x1b540fe8961004a 0x49c0148d9680bf 0xdf401c82570252) (w 0x7c4141c5af0602 0x319c6f78d271cba 0x3abc11e805f036a 0x3cc2012c02503fa)) (q (w 0x83c1eb832d177a 0x3c6a02fceaf03fa 0x120c4a88973084e 0x1a243828c5f08ee) (w 0x9419683e900be 0x1b5478e8eaf0b5e 0x37bc1418e5c80bf 0x7f4757823d18ce))) (q (q (w 0x183a02fc05f036a 0x16b42528f390e2e 0x17c757823d164a 0x39746f78c670426) (w 0x17c75784e503fa 0x12d41f4898080bf 0x3cc436a8bbd01e6 0x258402f832d1d8e)) (q (w 0x3c74012897303fa 0x1d40d040258f0e 0x221c4c3886280bf 0x12d428e41f1941e) (w 0x22342ac888083fb 0x18a4301863e8427 0x1a3444a423d95fe 0xc1473d81b50dca))))) (q (q (q (q (w 0x9422280570582 0x11f421082130586 0xf8c2f383d701f2 0xd7423f821119de) (w 0x3c5c649804506ea 0x2bfc4a886090bca 0x8f431c86410a66 0x282c22240578c4a)) (q (w 0x190402b847d19ee 0x2544312863906ea 0x15e11e86090bca 0x38da109ce8508f9) (w 0x36ac1ce80431542 0x2c54a8bdf0656 0x11f422280030012 0xc1625a84fa8507))) (q (q (w 0xf5c07c8e5d0505 0x179c2c780250426 0x254430485e51e2e 0x7c2109c057047a) (w 0xa0c4bd80f314ea 0x49c02281b50c92 0x3cb4128839d0086 0x2f7c082832b1b56)) (q (w 0xc004800b152a 0x941eb847d088a 0x3c5c2f382c30b1e 0x1fb20f8caff0bca) (w 0x26fc25a88811612 0x298427d8e751206 0x7643c58da50e2a 0x10c02280db036a)))) (q (q (q (w 0xcac1ce81b3035e 0xc0048a9517be 0x84c0f8847d088a 0x3c5c23f83e300ae) (w 0x254430485cf0bca 0x9457f82c3047a 0x1dcc708882480af 0x3c4a0f8c7470e6a)) (q (w 0x163c006899b0c76 0x208411389208427 0x8f63a387350ee6 0x1c1f086231e25) (w 0x10a141c58f14ce 0x84c1418c1d047a 0x11fc23e83e30876 0x15c2ed8a69004a))) (q (q (w 0xf844c884c28427 0x1b946d18a78847b 0x11429981af036a 0xd741ba89ed0c82) (w 0x16b430786390586 0x941068161047a 0x189402b8a690b1e 0x299c54b423d8426)) (q (w 0x163c1098625047a 0x1bea109c0571afe 0x29a442d423d99e2 0x4ac55142838b1e) (w 0x13140798e6f0a5a 0xcb601289591042 0x276c5308e451545 0x1e2c6d280f914c6)))))))) (q (q (q (q (q (q (q (w 0x1b458a81ef16de 0x1a46338d0b0086 0x346d582ef04a2 0x1644320862d065a) (w 0x176c534858f004a 0x183c16185e707ae 0x32141ae86e480db 0x18ec6f78f130c72)) (q (w 0x179c012806d0a92 0x332036c60f0586 0x33623e852319ee 0x8342628a951495) (w 0xdd432080ff019a 0x189431c833d0686 0xf6c2d68a6700da 0x179c2ed82130506))) (q (q (w 0x163c02b8a69047a 0x1b6241891680af 0x15c01284a118ce 0x12746188a1c819b) (w 0x39046068880841b 0x6fe2c981be8427 0x334299823d8c82 0x5c455b40cd80ae)) (q (w 0x28020f8c44503e2 0x16c0d981af022e 0x14329405b8006 0x3c8402d844503e2) (w 0x3c942e78da514c2 0x6fc4c88b250816 0x126424e80250086 0x45e5118a31133a)))) (q (q (q (w 0x127415e86050815 0x102a08bc99d022e 0x33bc5f441f18bb6 0x3c9415f805b0492) (w 0x7c40df89910c0e 0x2d4c685405b893a 0x45c0f8805b037e 0x33411e899d093a)) (q (w 0x115456b405b80ae 0x4e44eb41178b8a 0x7c61748c7e837f 0x8f62f3883f0c85) (w 0xa0e30c89db0f15 0x2dc2196cb390c79 0x1fa46f186390746 0xcb44c885490b5a))) (q (q (w 0x12ac45584b5115a 0xc7430c861d0c3e 0x1b843c589db1162 0x16c44888691ade) (w 0x13bc49b445d804a 0x378c31c8a7906ba 0xcb429989910b5a 0x184c25a88ad109e)) (q (w 0x9443488b10956 0x187c02d88ab1172 0x120c3b686e4865b 0x378c31c891706ba) (w 0x9429989910b5a 0x126602d88911162 0x4ac0b38d551011 0x213c3f484991466))))) (q (q (q (q (w 0x3694530878b13b6 0x21a40128d650cce 0x22e422e887d1122 0x3c0a24ec05b1156) (w 0x22b432085331216 0xcb430e8311093a 0x943c589db0c3e 0x22ac45c845d10fa)) (q (w 0x2d6c48b432d80b6 0x2a02261c5330c76 0x130c59c852b173a 0x213c24e86291bc6) (w 0x2d1425584b5115a 0x16d401288ab065a 0x16c45c845d10fa 0x31646f1806c865b))) (q (q (w 0x15ec196406d8a92 0xcb602d88b31172 0x28f422085490931 0x28c42ed85c500ba) (w 0x117602d832d116a 0x115c220806d07c1 0x190c45880250a66 0x171402e845d0c46)) (q (w 0xcb445a85db1462 0x25f202dca2300b6 0x67a036c0e10382 0xcb60dd807b124a) (w 0x166a22ec7630c91 0x70453b43e787ce 0x126638c84fa8383 0x369224ec2d30dc9)))) (q (q (q (w 0x7ec2e044c39866 0x11bc27d44c783ee 0x2e620d2c521034a 0x94481446f8266) (w 0x1566250860c89cb 0x6822b5c4210a3d 0x29a2c7c80b1ad6 0x35ec37445918066)) (q (w 0x398c4ac459392b2 0x224a300ccf31be6 0x385c4054607839e 0x1f240e481c30fd6) (w 0x1140da83c706e2 0x18a475a89968c53 0x181c314c1b517f2 0x18f653586488c0f))) (q (q (w 0x71c3e486011015 0x224c30387eb03a6 0x35b2303c629008a 0x71440581b51b3a) (w 0x388c3d381cd0fd6 0x54402246298c0e 0x202c31480fd1dee 0x388c0e288930fd6)) (q (w 0x181c3d381d5039a 0x18a60338b768c0f 0x15cc299819300a6 0x83c45f812909fa) (w 0x1a0c3968d7b006a 0x1a0440580db033e 0x2a2c01286070256 0x24ac1854053808a)))))) (q (q (q (q (q (w 0x95c20f85810c0a 0x17f4462430b8b62 0x28477582c30906 0x22fc2e7830b013e) (w 0x2a2c0128d7b006a 0xac01486430302 0x67c34487631af6 0x181c095880b01b6)) (q (w 0x308a08ac1150306 0x1dc2f088c3084e 0x28423d87a71156 0xf84321845f08b2) (w 0x34c0c08183022a 0x57445d88bf00a6 0x1c146bd802b006a 0x11406d819f0d12))) (q (q (w 0x181c09586811016 0xd5c1488d6880a7 0x9444983bd0782 0x1b84029835d06ee) (w 0x67c343868312ca 0x181c41788bd01b6 0xe04340880b02e6 0x8dc022886b0256)) (q (w 0x4560128d6480a7 0x49a185c3771515 0x47c0c186410c56 0x35ec01a805306fa) (w 0x37a44cb4053808a 0x2a222fc0d10302 0x265c15185eb11f2 0x60645f80d10302)))) (q (q (q (w 0x60408f850d0231 0x46645f84e30c6e 0x464320854d16ed 0x14c6bd8033117e) (w 0x117c0904119808a 0x4ac303819f01b6 0xa8e019845e8303 0x4a40c983451b0d)) (q (w 0x15d429986410546 0x181c16185910906 0x4a2151c0250066 0xa8c1e0835d08be) (w 0x60434186e10e5a 0x1a0440586070232 0x1146bd803300a6 0x190a08cc893004a))) (q (q (w 0x23fc0cf41818306 0x4841ae80db0782 0x4ac30381810252 0x18fa151cd7b0066) (w 0x614321445f8c6e 0x2a3c24180a1030b 0x4ac405860701b6 0x1146bd80330d02)) (q (w 0x138e27e8119004a 0x16c649283630cb1 0x117c2718181023d 0xcc340880b0546) (w 0x224c01280451af6 0x61404f41818232 0xcc08c81810586 0x265a08cc0451af6))))) (q (q (q (q (w 0x14c08c8e3519da 0xe6208cc1e500a7 0x18a405041819d76 0x181c45f85770906) (w 0xc2c012803903ca 0x21c24d88aa830b 0x22f40c28733003a 0x181c45f88a3105e)) (q (w 0x224c012803903ca 0x214c161880b0616 0x3284022418585da 0x117e09480cf0547) (w 0x8440f2824f030a 0x117a0c2c1190072 0x224c303893106ba 0xbc089825688bf))) (q (q (w 0x82420c840f0462 0x44e06980cf07c2 0x44c118c37d0251 0x84445f845f0086) (w 0x120c48687330dce 0x632089c30b1126 0x2e2c20b83e101a6 0x27c03080670226)) (q (w 0x79445f8185014e 0x44e40581190072 0x61645f8b8b0319 0x36c6d88e7d0085) (w 0x61409481210492 0x34c45587331252 0x120c5b184a1121a 0x44c4628b87014e)))) (q (q (q (w 0x8440f28607117e 0x11418588930072 0x8c2089c80b0232 0x44c27e803903ca) (w 0x46410882a28227 0x44e3408113019e 0x338c29984fd14f1 0x11430389ed031a)) (q (w 0x941cb832b01a2 0x1402281e518f2 0x4660f280530066 0x2d7c1cc85931da1) (w 0x44c0f280530232 0xd744ae4119808a 0x33c6528958830b 0x14c02280650312))) (q (q (w 0x1842c9423183ca 0x14c4cb80d10312 0x8c4022811303ca 0x19467489968463) (w 0x44c0c6818908c6 0x8c401981e500a6 0x23142aa88aa84af 0x2847748533124e)) (q (w 0x3444cb8065031e 0x22fc06d825701a6 0x44c300880b0c0e 0x4640298853008a) (w 0x95e118803303ca 0x231445581851125 0x2d8c49382f7024e 0x28404f85331716))))))) (q (q (q (q (q (q (w 0x3444cb8065031e 0x79430388bf01a6 0x4842318b76813f 0x95c04f818d0312) (w 0x44c45f82310066 0x79408c805310a6 0x27e303891680a7 0xf12069ca0b0509)) (q (w 0x2934324411386e6 0x1b6169806c8233 0x2220c2c1e3078d 0x195c29c867112ba) (w 0x1243f588bb011a 0xacc0a8816703e6 0x37c35381b30362 0x25f437080db01ca))) (q (q (w 0x20bc3e48ae306ca 0x65432586071146 0x6ba06fc2d30762 0x321c0ef8cf30d92) (w 0x192c29c809e81cb 0x3f47408958813f 0x27c45d81670366 0x1e9c24a80791156)) (q (w 0x1a0464387eb01ca 0x214c435822701be 0x1b14186409f808a 0x33642ba40df9312) (w 0x125406f87330ed2 0x36c0f187a705aa 0x181c0b381b3035e 0x14e404b41898c96)))) (q (q (q (w 0x125432586070aea 0x8c63258ec3012f 0x22ec11881850f4d 0x11404f88930312) (w 0x27e429886b044e 0x1fac07c81331545 0x181c1e381e903d6 0xea42d841859016)) (q (w 0x36cc55186e50756 0x1fac099818985a6 0x224c03687c900a6 0x228c41788bd030a) (w 0x192c43582270c0e 0x27c405807b1ad6 0x181c372418590a6 0x2ee2118c2d30c96))) (q (q (w 0x23ec4938a4109be 0x10e42128a2916ee 0x27e212bc8bf178a 0x230c61a8189025a) (w 0x228c41788bd04ae 0x1b43e482d30c0e 0x8c41b1835f044e 0x1b43e480530fd6)) (q (w 0x192c43582271126 0x22ac040807b1ad6 0x214c04f880b010e 0x231a036c1851176) (w 0x1a1c4b2835b063e 0x616074812d1732 0x199c1598dc51731 0x62636086c312f6))))) (q (q (q (q (w 0xd6c1888ba71869 0x2a9410382c90312 0x22f41b08367030a 0x1fac11388a3105e) (w 0xf1c0f587c903d2 0xf146ab8398830b 0xd6409586c112f6 0x7ac07c818512fe)) (q (w 0x202c6b5806d078e 0x181c022864b013e 0x1b6429886b044e 0x272c0d0812f1249) (w 0x181c451882f1016 0xeac32c80e510d6 0x1f2433380530fd6 0xd941b1835f0d5e))) (q (q (w 0xb4c37182b7135a 0x22f402280251126 0x21ac1138607105e 0x21544e5409f90a6) (w 0xf1c0f181eb01f2 0x1b44298607013e 0x9142068030813f 0x19dc24a80950d62)) (q (w 0x192c16a82b70d5e 0xc433686f48063 0x4c206810b09a6 0x25452a86b10aea) (w 0x22f4325849508a6 0x256c33b86071146 0xb5415b86a70d5e 0x4e42982270f4e)))) (q (q (q (w 0x91420684d30531 0x1ac42fe85750126 0x1254229809514aa 0x1abc4ad86770c96) (w 0xb5415b86a70ec2 0x4c1ac835b0662 0xb5415b86ab12ca 0x89c036809f0f4e)) (q (w 0x181c451882f117a 0x4e460885310d6 0x14140408d311ae5 0x32c1954031880a) (w 0x25624a857480db 0x214a04fc64d0939 0x396009835d0462 0x6546b586071395))) (q (q (w 0x42e42987a705aa 0x2a8c48b803114f1 0x14cc3f5864b139e 0x34bc6a286431c6a) (w 0x3e4085837906e6 0x228c41788bd0f92 0x65442988bf0c0e 0x39444980131e42)) (q (w 0x224c009837b008a 0x14cc48b403181ca 0x616303810b8c86 0x6140c4c29f1629) (w 0x232c3d3864b092a 0x202c1bc8373132e 0x11407288930062 0x9ec75e40138026)))))) (q (q (q (q (q (w 0x39624485768063 0x2eda0c2c0251add 0x2eac45f8b6107b6 0x187c4ed88308463) (w 0x1904532878b07fa 0x8c421c88c3176e 0x22fc45188bd1756 0x2302118c8bb004a)) (q (w 0x2e943ae88f11242 0x100455485ff052a 0x12242bb85090812 0x14e429e82311156) (w 0x20bc45e85330a76 0x1d841af86071146 0xd9446381850e5a 0x8c6012889310d6))) (q (q (w 0x230c46083e31241 0x2d12122c42508fe 0x153c384425794ca 0x230c13d8d8514a6) (w 0x13346d6824504ae 0x1e9c28484cb09aa 0x22ac2418491091e 0x2c042ba80950ae6)) (q (w 0x181c45188bd0462 0x21ac1b280250026 0x231c0c2872d1126 0x3652118c7eb008a) (w 0xb841df86db052e 0x8c40b980530f4e 0x1f240c286e10ec2 0x22f41b2836306be)))) (q (q (q (w 0xe044358607105e 0x14e4498025008a 0x1b6c3c583330cc5 0xef41e0829105ba) (w 0x22f40b98d6f0dc2 0x6161c08607105e 0x1bca118c5390a3d 0x15d428e84910962)) (q (w 0x36944d885390f12 0x12c62688c0848b 0x59c40581a1124a 0x4ac30388a3105e) (w 0x95c12288ba84af 0xe5c1ca812b04b2 0x199c1aa83590622 0x19643c58d6512ca))) (q (q (w 0xea416e88c3040e 0xef41e080310522 0x20bc45e86e10e5a 0x6143f586071146) (w 0x9444988c700a6 0x35bc022886b0026 0x2b7407c4031804a 0x22ea029c0451b16)) (q (w 0x1e9a0c2c539150a 0x181c0c280951572 0x125466c8094830b 0xb0c17887a7048b) (w 0xe541378957078a 0x14c3f5818501f2 0xd541ac831101b6 0x4c4358607008a))))) (q (q (q (q (w 0x1d8c3c589650062 0x14e6b2895b0c92 0xbac12bc625132d 0x334c2f783c50852) (w 0xc4009805306ba 0x1e0c4f840538c96 0xa661e383c9131e 0x2b9c01684a908fd)) (q (w 0x256429384410582 0x26a45118a250b9a 0x36441788a4502fe 0xe5460282bd162a) (w 0xc4029827b17ae 0xc602280130bde 0x874022892b0025 0x3b341e240538062))) (q (q (w 0xb045d58cc48547 0x14cc29c86431176 0x1e9c03b80951156 0x362c3f5829903d6) (w 0x1cb433380f90342 0x192c6b78d651546 0x4c2f786071016 0x14c018821d008a)) (q (w 0x69c14c430b8256 0x25c3d342998bde 0x6c41c981e31e42 0x35944ad8299030a) (w 0x22ec0a887eb0c96 0x4c185804502ce 0xd046968d44812f 0xe5c1cc826f0852)))) (q (q (q (w 0x4c2f788bf012e 0x281a04bc053008a 0x187c62b41858af6 0x83c21488c10533) (w 0x17d42ba430b8b6a 0x190c1a585330dca 0x16f44cb85cf0616 0x181c58a825904de)) (q (w 0xc400985ef10d6 0x276c3248a4d1126 0x25c01280450f16 0x85461d4013918e) (w 0xc453280128063 0x35bc39685ef0b6a 0x230a009c097004a 0x28c2009c01300a6))) (q (q (w 0x25a4305405384f6 0x9bc2de85cf15b2 0xf343e4409784b2 0x11404b82bc8617) (w 0x2e40128649149a 0xc2a04bc013118a 0xd741b285e50c06 0x360c1e0862515b2)) (q (w 0x35bc37080970586 0x21ac30388c10af6 0x224c01288c3117e 0x14c00988c50172) (w 0x4c4628045118e 0xc2e1a5817a812f 0x25a186c7071ac9 0x95c31f40979446))))))))) (q (q (q (q (q (q (q (q (w 0x95e00988c50bb6 0x14cc45f894516c5 0x181c00988c5122e 0x2e446243338906) (w 0xb6c488801486fb 0x1bd4449866d05a2 0x134c225840106fa 0x11cc23a89171232)) (q (w 0x1c1c19987a700f2 0x359437086730e5a 0x228c45e88ab1ade 0x214c009886b0c0e) (w 0x1faa00ac483012e 0x83645f8539041a 0x181c09581670b1d 0x24a410688bb09ba))) (q (q (w 0x181c0228051122e 0x2874241809710a6 0x231400a84a1117e 0x94c12b40158026) (w 0x28c4682895104ee 0x288c00988c5008a 0x4c1be420d802a 0x118430183cc84af)) (q (w 0x9de568862515b2 0x1e9c03c89871181 0xd943e48277170e 0x181c16186e506ba) (w 0x230216dc8c5117e 0xb6c30785a31bfe 0x231c00988c510d6 0x192439f88c3002a)))) (q (q (q (w 0x25c42988ab041a 0x1f22106c2571126 0x1b941b2805716ee 0x181c2f282571126) (w 0x182410688bf10d6 0x4c462860f0586 0x1cf43c5420d802a 0xb6e46388c31bfe)) (q (w 0x26246828d571461 0x230411382db00a2 0x21ac00a820d0b46 0x25c4298013118a) (w 0x95c01240139446 0x109c31e40138026 0xd543628050802b 0x8364e08d20812f))) (q (q (w 0x21d425a84270a41 0x2bf212bc86d10d2 0x192216dc47d08ae 0x392c615433392f6) (w 0x1baa1bec2b70572 0x2b2405884cd0096 0x5c392878910be 0x2a8c6b286670342)) (q (w 0x245c53c84050262 0x13fc28086f4877b 0x103e186879a881b 0x305220bc94d050d) (w 0x117e4958a890052 0xf241e3824f1bf1 0x34c6c9884a88c7 0x176c70640d3842a))))) (q (q (q (q (w 0xf1431f80d308be 0xe64653832b181e 0x78c50083970186 0x4e428f40d383c2) (w 0x1204514842110da 0x1c4438f84f907c6 0x2e443b449b90c6 0x138e591894309bb)) (q (w 0x21ca24dc49b0025 0x21ac27c850587d2 0x21a22aac7c11646 0x1f8406d85550936) (w 0x1c440698b2303ba 0x7843e084e30e5a 0x6ca24dc1e30f3e 0x7ca2aacbeb166a))) (q (q (w 0x117c0698be9109e 0x34e0d7809d0366 0x140c2bb89930b05 0x6d401288790b1f) (w 0x21b424187c10026 0x77464c849a8b27 0x28a443685930937 0x32fc50680d3142a)) (q (w 0x284c06d80fd0056 0x34e00181b3035e 0x35943928b210a3d 0x2fa42e180250256) (w 0xb04069800310da 0xac24084210052 0x16c60b38d148b27 0x9ec63b8e9b02e1)))) (q (q (q (w 0x12042d88be90b26 0xa40158cbf0582 0x34c002800310e2 0x23ec254847c8b27) (w 0x190c2f085c30bb6 0xc0b8817f03b6 0x164c0d880d3000a 0x30822d8c92b0582)) (q (w 0x9443283a3129e 0x2754786852a8bd7 0x1e7c2f582f30d76 0x54c21287e1013a) (w 0xb0c43185b10872 0xb0415f892b04b2 0x164c0d880d30256 0x2a342a786408b63))) (q (q (w 0x28e41798c7713aa 0x7740f1817104f6 0x17ae002800310e2 0x4ac29c896b0ae9) (w 0x21b42418421036a 0x120421a85eb004a 0x34c0a887e11452 0x6c42d8802d08fe)) (q (w 0x2c8c48c46018b26 0x18040b881d90f82 0x10d424185eb004a 0xb4240847f1452) (w 0x34c00280030b62 0x164e2c981b1036a 0x294458185810c85 0x120423f8be90a4e)))))) (q (q (q (q (q (w 0x34c0018a15005a 0x21c45e345b18b26 0x2fa401682bf19ae 0x16c42c9800302ce) (w 0xb6c52c45eb81a6 0xb042f58f1708fa 0x59c5f48cd7005a 0xc06985930b62)) (q (w 0xa841388f1e81a7 0x9c6069855517be 0xa1c50a820f0469 0x1554138848100ba) (w 0x9c60698bdf01a6 0x1372150c0d317bd 0x26bc26ec0250c96 0x14e40da871f0e5a))) (q (q (w 0x12d443c459390da 0x21b429c85930a3a 0x1f840b0812b10d6 0x208406081b114ba) (w 0x34c13882a104fa 0x9448c45938906 0x126e0da886d0936 0x6cc0d78b2d19fa)) (q (w 0x208443884830b26 0x34c13882a104fa 0x8c609c82308b27 0x125443b8c5312a1) (w 0x8c43f08b790f3e 0x13e424d87131362 0x36c0d38b2d0026 0x21b41f1882110c6)))) (q (q (q (w 0x28dc0a681b3035e 0x34c13e88210aaa 0x10d4210842508fe 0xa842c9847d0b86) (w 0xbbc65d40d384e2 0x72c1d184e484e3 0xf2401241cb8762 0x10d67648d648543)) (q (w 0x141427d449b87d2 0xbcc43b4505896a 0x3594012864b0542 0x34c43485050e32) (w 0x141626e8ec28543 0x15dc2b9848b1619 0x14160da84dd0a0a 0x1f843cf848b12bd))) (q (q (w 0x2c8c3e081d903be 0x137406988690a0a 0x33ac4d14505836a 0x15563e081671836) (w 0x1c1c567857b16e9 0x1e2c6b282e10e7a 0x1d142aa88631842 0x1cb44d7853d0d2e)) (q (w 0x1e7c2458d6f0dc2 0x7840ef87e110ca 0x21cc3e083e903b2 0x21bc59184ff0a02) (w 0x1374069886910ce 0x1556282886d036a 0x137424581b51232 0x136a2c9c0d310d2))))) (q (q (q (q (w 0x268c60d845f1dfe 0x594143445f82ce 0x6cc5288d331a0a 0x14cc43b82c30906) (w 0x387c584891901b6 0x218c439849b14f2 0x76c43287e108be 0x15542c9879f03c6)) (q (w 0x21a40da850510da 0x21da22fc4dd01a6 0x32fc59182f51c3e 0x1f8441087c10392) (w 0x6c43b380c119d6 0x34c43481af184a 0x137448c450589ba 0x117c282879f0916))) (q (q (w 0x1f82069c0d310d2 0x208226ec1cd0ece 0x31ec4a08555984a 0x13740698b230f82) (w 0x34e22f85050f3e 0x34c4368b0f0541 0x34e43c801308be 0x26601d80991db5)) (q (w 0xa862bf82290b41 0x369222fc57b11cd 0x4642e044dd804a 0x13e46e4880c8233) (w 0x82418345058f02 0x8c5de42098416 0x222a183c8791032 0xe622bfc8d10286)))) (q (q (q (w 0x2afc028459384fe 0x17ae10a8b148b63 0x2aca300c04b0ca1 0xb4c1594603863a) (w 0x18a65ae805a8c17 0x13e427d84cd0981 0x23b41318c348c6f 0x1ff40d0463d911a)) (q (w 0x3bc1af83630742 0x273c37289031252 0x195e1d8802500a2 0x24941c6839f0cb1) (w 0x1c846c64663833a 0x244c3318aa3126e 0xec401280510cd2 0xd8c03e80830cc7))) (q (q (w 0xefc1e086570742 0xec40128d6f0dc2 0x199621c86f08caf 0x19b617c82ff18e9) (w 0x31d2338c0e10d19 0xf241e3824f068a 0x19ce01b8124868b 0x2d82340c1e51995)) (q (w 0x254221bc3dd086e 0x118a341cd0504a6 0xe640ee8d1313da 0x91c495469182a2) (w 0x23ba358c27b057a 0x138461446c185de 0x1b5613f8c808d93 0x11da088c17f0221))))))) (q (q (q (q (q (q (w 0x17841e646e3810e 0xf361ba8ad90c4a 0xd32374c1eb0151 0x15ec141434d9716) (w 0x1bae32588168507 0x22d44598b971155 0x13da378c8ad1172 0x1e2c38a8a7919f2)) (q (w 0xc161f483048def 0xa1222dc45b19bd 0x233a14ec0a3053a 0x315c3fa470198ae) (w 0x1c261ee8bb68e07 0x37bc63381590315 0x21c4094159836a 0x1c2e55089468317))) (q (q (w 0xf2a388c4070b51 0x39c27c471785e2 0x3040d844f98a06 0x288c285471b835e) (w 0x1cce0168be88e47 0xe64522817f1305 0x115423f4741872a 0x2e5c44a44558902)) (q (w 0x227444d88931142 0x226c14188a08e8b 0x2eaa141c025113a 0x15145ec474f8a8a) (w 0x33142f585ec8ea7 0x1da61ed881a8eab 0x6ca2d7c5af0c1d 0xb4c705476d920e)))) (q (q (q (w 0x1d960b187648f0f 0x384a02dc0b900b5 0x2e4012479b820e 0x6de0db8e0e8f4f) (w 0x2523dfc64d1ab1 0xf7c3b440958c96 0x39632580e487bf 0x114a230c46115a5)) (q (w 0x341c1a644538c96 0x102e4ce840a869b 0x18a23b4c1f716e5 0x8641e646298172) (w 0xf360e18db88433 0x37b23f5c3d31dc5 0x941df47ed87a6 0x2e402b43bf8762))) (q (q (w 0x1ff60128d3480af 0x3be240dc64b1c3d 0x9475c482f8386 0x9de1ba82769063) (w 0x1a196c32d0341 0x6ca41fc37706e2 0x1164222484781fa 0x21460a989e0909b)) (q (w 0x1672429c0db09ed 0x79c23148558b0e 0x207423e485799da 0x1acc171481d91f6) (w 0x26746dd42e38d26 0x1ace2c68e3e8d27 0x182241bca45106d 0x177408b860d1bf6))))) (q (q (q (q (w 0x384436411798b6 0x7ac01f45dd8f96 0xaf201fc1250246 0x38433f412584e6) (w 0x1ef411380870386 0x208439a882d0e56 0x190c4d283c484e7 0xef629c83bc8cff)) (q (w 0x68204bc227012d 0x21c45b47bd9542 0xfa427a485b902e 0x14bc627853090bb) (w 0x38946768c089147 0x22c61f1859e9157 0x22ee0b281611051 0x22fe4238bdd1051))) (q (q (w 0x149c04e8a511605 0x7cc016848108fe 0x59c0a988bb142a 0x11f45068a1e91f3) (w 0x12042c08b5491ff 0x23fc0d9802b197e 0x28524a2cc491052 0x25140b385291b12)) (q (w 0x7ca4a2cc491052 0x283465f809d1cd6 0x25360d981af117e 0x36433948f991f2) (w 0x16c32084a90c5a 0x23e4679891909fa 0x11fc22a85270906 0x9450a802d0902)))) (q (q (q (w 0x6d40a9816708ce 0x2902339c94d034e 0x2264339843911f6 0xac5148a148ce7) (w 0x19cc0d888f98052 0x1bda339c94d02ce 0x6d43e288930a06 0x6cc0d788bf01b6)) (q (w 0x19ce01286731176 0x6cc0158a291289 0x22fe3398c491052 0x28424a2cbab0951) (w 0x285404e89450c0a 0x23ec240802d057e 0x19cc294852511fe 0x14960b388bb02ca))) (q (q (w 0x22642928d1f117d 0x22ec0b288f88a4b 0x14940d781b102ce 0x14844b683908a4b) (w 0x2462294c4b5063a 0x14a4450467383a2 0x24ac449825910f6 0x108441480290582)) (q (w 0x149444a84811792 0x21940d7812b0e36 0x1645ef45298362 0x14a401588291133) (w 0x14a60d881af0e36 0x1e46495815f0f21 0x22da45dc6bb1245 0x3cc40948bf9c3a)))))) (q (q (q (q (q (w 0x89c31a48f990e6 0xbc408948ff843a 0x13845c58b0a8227 0x21cc07387d0928b) (w 0x22424a6c85d09ee 0x222a4a7c89f0912 0xbbc2d749598912 0x112c1e88b748b5f)) (q (w 0x2a424aec8f507a3 0x333c473496181e6 0x32ac47c4963916e 0x34ec27b84f518ca) (w 0x270c481496989ea 0x134145876892d7 0x320a3b4c38d0716 0x39724b6c2e705da))) (q (q (w 0x29a4b8c1b518f2 0x241c5fd81211716 0x32f44b9c811019e 0x25c401c896d1bde) (w 0x25b44b88e03036a 0x37ba01cc211041e 0x24aa4bec1b518f2 0x1cac08f80298052)) (q (w 0xaa449f8c051926 0xbd404c80310702 0x2660688b5f1022 0x412495ca390061) (w 0xec340859112e6 0x152c592834d16c6 0x164249fc0d11022 0x2fec313872b16c6)))) (q (q (q (w 0x264495893f0c82 0x2665af881101a2 0x350c3958033173d 0x2d7c04c896d1906) (w 0x6d44b8803912fa 0x1e416a8cce8073 0x16460018be88133 0x189e324870508ed)) (q (w 0x482408c42708e5 0x1f8a090c1270686 0x1634440813317a2 0xd0e765819e824f) (w 0x16363f483a31121 0x836012866b0419 0x199c4348ae10f3d 0x19ae5518d6501e6))) (q (q (w 0x34f2495c26315e5 0x24fe343896515da 0x25c64fd8a3b1859 0x25ce3e583651129) (w 0x1fda4becdd110d9 0x239a0ddc8170376 0x23bc46888eb172e 0xb4c2fe497f918a)) (q (w 0x3c0c58c84c29303 0x842cd4983896a 0x24342808dc28043 0x26cc42f498d8aea) (w 0x36a24cbc4b50b06 0x29e448c8cff0a72 0x7740f18cfe9337 0x26a620086f4934b))))) (q (q (q (q (w 0xd8c5a48b290cb1 0x1fc35649ad86be 0x3b46ae49af84c2 0x112422885ba9367) (w 0x90c11d859c8893 0x2540bb8092936b 0x24e24a867712b6 0x1f1208bcb4b022d)) (q (w 0x221a0bbc7b7039e 0x21d233bc8890af6 0x388434449c1995e 0x1a26769848b00ee) (w 0xb045ef802d0b21 0x272e131892c8b23 0x1046217841107c1 0x34cc4a080fb154d))) (q (q (w 0x11da217ca9f035e 0x322c31349d18e0e 0x1a941364627804a 0x2274213862693af) (w 0x2c745834627912a 0x1d9c63349e18bb6 0x20a24f2c1b51bae 0x17324f8c1ad029a)) (q (w 0x19ca369c5c50da6 0x50c29046738916 0x11742ff4a0f896a 0xb4403a801c88bb) (w 0x231c0e087d69423 0x370414e41c19032 0x238430b88bc853b 0x185e2c585851192)))) (q (q (q (w 0x204c4068b971029 0x1ecc03a8816917b 0x270e4e186e49427 0x14250fc1c7102d) (w 0xdc20f4a339422 0x304497403787ee 0x133c25f43f7818a 0x29bc39285210a3e)) (q (w 0x107e32587891aca 0x3a2225fce010049 0x53c0d544cf8006 0x24160708904946f) (w 0x1d1a51dc1db146d 0xccc15a4a3d82c6 0x57c1cc43338ed6 0x29660e487f89497))) (q (q (w 0x231a525ca4b0655 0x299653c8a6399a2 0x78429c8a6b9d8a 0xf1c3fc88d3036a) (w 0x292c19e8d130d7e 0x292e06181b28d7f 0x29be35f8393194e 0x30d453ac22711d1)) (q (w 0xf141618a7790f2 0x1afc12c8ec514de 0x261c47446bf90c2 0xb5403a88790c96) (w 0x1afc3da881910c2 0xc9c3368aec94df 0x2a0404b88e89503 0x21e453788ef1d8a)))))))) (q (q (q (q (q (q (w 0x3bea04bc8610622 0x2a060f58a6f97f2 0x7ac5408e2b1309 0x31d417e83c4930b) (w 0xde463a4a819c56 0x29aa540ca8117f2 0x11bc469852d0a66 0x3b1455088790fae)) (q (w 0x2a040da81e90ff2 0x32c05e8097130a 0x206406380c3064e 0x29d406f40978d7e) (w 0xf1416180e100a2 0x21e443086bf1032 0x3b1404b832b067a 0x37e76289ce8187))) (q (q (w 0xb1c32c446f8046 0x96415c82b5043e 0x6840978399124a 0x11bc02889891252) (w 0x21e447088a9108a 0x1d43fc80231d8a 0x1aba237c8190f6a 0xb5447e86b50126)) (q (w 0x79c237409380ea 0x30c3eb83c703d6 0xcf419786bf10c2 0x1f5a061c0970656) (w 0x21e455180e116fe 0x17a237c0230256 0x3b1423787b51542 0xcf435f881910c2)))) (q (q (q (w 0x30c09580970656 0x3bec1e3405f8046 0x30e0f58ef2812f 0x26846798a3d035d) (w 0x23bc5d3809288df 0x37dc40c81b90172 0x2f0406187f90f6a 0x118a049c05f10c2)) (q (w 0xb5477040c39316 0x1abe56e8a588373 0x1afe29c8a8511a5 0x1afc3fc81511405) (w 0x1f5c76286af14ca 0x1afe1a286408d5f 0x1abe049805f0d5d 0x8c762890b1545))) (q (q (w 0x21e4357881901c2 0x17e04987d700be 0x78c6018041014d 0x1cc15c404188fe) (w 0x2bd449b4093844a 0x262415a82b712ce 0x372a357caef00a2 0x107c477490b8606)) (q (w 0x21e416183031396 0x22a442280010e1a 0x1f5c0f588e90792 0x5c03d80f301d2) (w 0x1c2c55186711312 0x50c43c802300a2 0x223440c8ec510c2 0x1c2a20fc8d300be))))) (q (q (q (q (w 0x107c3da81c500ea 0x17c44688611032 0x1fe220fcec511a6 0x257c66886719dda) (w 0x31d24b3c49514aa 0x2fe41e482fd1316 0x23bc4b387b503c6 0x234c6b2895b0172)) (q (w 0x107e20f80231d8a 0x231a336c66d0795 0x8c6ad441f883e 0x199c469805f111a) (w 0x3b14430841f1aca 0x11b44d286ae92cf 0x13e453c89190a72 0x22a43eb8cd101ce))) (q (q (w 0x1c64233887911c2 0x2cda357c8c71aca 0x38e44778bf91df6 0x19c24c2c4670912) (w 0x1abc0f0898512be 0x107c4b388190046 0x223443088d31d8a 0x25dc04b441f80be)) (q (w 0x245c48c8a630a66 0x23ba04bcec50046 0x25c2448e391656 0x298c339409788ce) (w 0x78c0f087b50fae 0x273a04bcec5012e 0x3b1443c80e10386 0x10044cc4671810e)))) (q (q (q (w 0x2c0476b84d30896 0x21c244881b1526 0x33b477d866c8d5f 0x79c35788ef1372) (w 0x68476f87210ff2 0x199c383895b01de 0x1f5c0118d65139e 0x25c40c80870ce2)) (q (w 0x238445488451d8a 0x218402f888d10f2 0x19963328e2e812f 0x2184070807501bd) (w 0x199206fc02310f2 0x17c471866d9446 0x19c620f80971172 0x3b14446826314ed))) (q (q (w 0x5e41c546af91da 0x281448987f90722 0x23a4356807300e2 0x25bc35782cd058e) (w 0x22a45358ec51b4a 0x98c083887911c2 0x19c4011888d11da 0x17c43080df1032)) (q (w 0x381c63a40df883e 0xf2417b82fd068a 0x38d435f434583c6 0x4c43fc854903d2) (w 0x20640708ec51546 0x2cac0118879068a 0x4ac3fc8cfd03d2 0x21e4471819f1aa2)))))) (q (q (w 0xc0c02046af8046 0x22e433883450942 0x37c3da8107012e 0x38455086ae8083) (w 0x1ed476280411032 0x17c446887901be 0x10604b88b9083e 0x24b41618a6f0795)) (q (w 0x144131898911d2 0x7ac762866d11da 0x223443c886111c6 0x107c04b88b900be) (w 0x6fc0410fae 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(9,86),(10,4722852930459380867114),(14,589390329183402365469699661432475378507790),(16,59485062437019639940397353020015870024),(17,933921),(18,1572993),(20,1058448728514551943),(24,16108044469),(27,70125667467950870095929479),(28,6899870500373311791134),(31,4381495708741934918596408827347078),(32,106114549956633),(33,1425454),(34,1523798),(40,3539072),(41,1085496717980688559),(42,74054823978149208564908171),(43,132505648365775),(45,16175005774),(47,106115422863474),(53,62871669612204502599942280),(54,14161445043),(69,1582191371073917348503010435743750),(73,11142081144341416517639),(74,1585329197415661585),(75,106114549956687),(76,279805581928444819058503049233),(79,508942495779250208),(82,594274090083935937877033230476),(92,1974465),(97,125357278978208),(102,1085486271345197214),(105,11745353782),(108,134700644655253),(110,1012654900665982928595003195398),(111,106114550210674),(114,1585329197147611168),(124,10604445719),(127,10604445847),(128,109411608748178),(129,1657386792527913033),(133,129750962667552),(136,8154397715624180719752),(137,106115020218513),(138,3506368),(139,72846451628441024945823924),(140,576519582752784426),(141,65591900280288359054712972),(144,7969808679346279465096),(146,129204428857517),(147,8043618172539943247899),(165,1825580289944514897476308764278790),(170,7084391984306607669281),(172,66498004470788910746787873),(181,1053962721006289067),(183,981871590655615111),(187,864776900562919448),(189,108816532138533191453835302),(190,576496490458316832),(192,70729060313452031253815437),(194,112443752332747846248202290),(196,130304678723757),(197,711624821519540239),(207,1288047087694594070),(208,1288047087694594062),(209,1288047087694561294),(210,57496048109911269118111202800784588822),(212,720663361889706119),(219,10551929455767118389273),(220,34153888587224981499461649),(221,8855148809891133005857),(223,94904624852840719457837085),(224,10552249262473522716698),(229,292766414593564689),(248,132503701938349),(254,12765664863547799822362),(255,94018043199622),(256,842257802512646278),(257,124804368777350),(259,14905419600110310195234),(260,72542633523834856305410182),(261,95117554827398),(262,70730204155719026278400026),(265,86446239720617418101612566),(268,129208187003033),(269,194621209362531),(278,10847144907794660253702),(279,411078048925822023393198867443441444667426),(280,1558295503815794717),(281,11678318759),(282,11275657350),(286,132506923409581),(290,111234162488896653529186321),(294,15637995687),(298,38688873246482259215908886),(299,856725237389638826925274611738),(308,10994520702001000833034),(309,10994736874783114616842),(310,10994736881380184383498),(312,132502896582791),(313,510079054363919250939435147306),(315,1085492866670010521),(316,842269349062525062),(320,8707921672960638042284),(321,1053947873706115122),(322,1053937981860438154),(323,1053944578930204810),(329,960671695881713977011655163933),(332,13651694059682874056754),(334,70729835076710823032340616),(336,886472062269703258505560317959),(337,1026926829725147308),(349,70729023469513376347193503),(365,8634071641874446803144),(369,2271877482961575959455378239143952),(386,103367400792108542871592982),(387,1288116362497679374),(389,7302553856236453104770742550421544),(390,2744448),(401,1338782651207984607975840436797446),(402,282280554095039643588122443799),(404,12483723443),(405,12081062034),(406,529526884168629542562048714466553277685786),(409,62264992948970058536050730),(417,27808651527870649867649046),(422,132505983983792),(425,1085495067438227601),(436,96718788228419618550841369),(446,747788327911460538984306098190),(455,1414190210337841178),(477,4828285576670432177931104467669742351640838158),(478,2596396044780768522501843235102749),(479,1441187618913386528),(486,576510785921212441),(488,454634856505789181738788928763192979030086),(491,132502695165982),(495,1794261),(499,13208337187768711700553),(504,12027664488512367419398),(505,2068998919981883390543564107759622),(506,827042477460455760500823244872),(507,1058466322848080019),(517,15839404232),(518,15052993573043837698114),(519,38689574294820702671994959),(520,8670996655769617293516),(523,1099006964422500490),(525,4169432583401338306577),(526,981847947866824794),(527,119859720863858),(529,2028466291749516073564784185065478),(530,129207314809039),(532,134156526633132),(535,8892118861434395500689),(536,31243321878943707634555287773012210295862385197087),(537,132505111437485),(538,576509136654090262),(539,129207382008013),(542,15772278923),(543,1058470171944280203),(544,995415378242396298),(548,1630361895557537869),(553,1855545174051389472),(554,13893214406),(557,111611974221965),(558,576522881690370096),(559,1080927140004585571),(560,15906595021),(561,1026926829993549984),(567,6899802946929194836082),(568,12322906976431257542726),(569,1504246261309063182),(570,1504246261309030414),(571,1504245711217672206),(572,936859786455957582),(582,927820695726858321),(587,4722884429816101527578),(588,1932092074401251350),(589,4722830402015615115286),(590,4722875425365424463904),(593,864774697177841687),(595,11437499272096353927190),(606,12470404365078758055954),(607,128651518410858),(608,12470512453668838203410),(609,576524531696025650),(611,199018785882147),(615,12550791307),(621,8634062628074497917066),(622,3408064),(625,1585373175330578449),(626,864726866609963040),(629,12618500737974256984086),(634,1540279456911474758),(635,1540279456911474710),(636,1540278906014588953),(637,1540278906820018198),(642,103371201069098900751310918),(644,247614909629780805311978291224),(645,1085496717980852429),(653,1558296054712647754),(654,1558296054712647706),(655,1558296054712582170),(656,1558295504352788506),(658,8080606254972510920768),(660,71032029719193326229643328),(675,1026942225773822109),(680,1558295504352665629),(681,284754017687187878264692801561),(682,8080394567646136287286),(683,1288061931101593622),(684,1085497266461343889),(685,12765628834750780792858),(686,12765628834200420605963),(687,316947410622438421332469669935),(688,8296213655892576140887563882840074),(689,4722722293080878473238),(693,1558357077675171866),(695,1585337443753328720),(696,1585317652275527712),(697,1585337443753328672),(698,1585337443753263136),(699,1585337443484827680),(702,194620672491619),(703,8855419042361449373723),(704,130307833077937),(705,12618090910408166268950),(710,7600923335263932358715),(711,316947410032070549528281030678),(712,1053962173465092266),(713,129205166882955),(722,1540278906819895321),(724,31738066224965565326655522),(725,1621357445551554600),(727,132505111224489),(728,576490992228941846),(729,9003092090641509187752),(741,1062978719843696715),(747,32947139713123221101887532),(748,1639371844329504812),(750,981868287690530839),(751,1085496717980688557),(756,132505379643537),(757,12550774954),(758,1080994218401956012),(768,117570803266390011985125382),(769,4722884429266077171738),(771,704545),(773,11142342363015744405542),(776,8892393620597372199057),(779,24832065637),(784,204517015191604),(787,8634058116773255315470),(788,1085496718115045454),(792,16376537323),(794,11409866798),(795,846853145309220564801958363154),(798,70729023212774654361329702),(803,8634058130525808877772),(804,3473536),(808,14351864145614343323654),(809,13893189766),(810,14499438098204019736582),(811,16616952421097869300463539164922773535),(812,14315123789751604543522),(813,14942159955973048975366),(814,15089733908562725388294),(815,15089887040847405711394),(816,279804675381591002585202180125),(817,9135121246392914320891094153031535434934031302662),(818,71032804635591001771557038),(819,3514655),(820,3547451),(821,62264992948955214055202842),(825,576509136116850705),(826,6288294709540321106910483858055195),(827,1053944575104409658),(828,3186967),(829,3514649),(830,3186971),(831,111229292841234208018800720),(832,65289410557456870878118033),(833,132506923434153),(836,31133049944347491539533841),(837,247607352773352924822072737816),(838,4722776342873476685846),(839,3318049),(840,1026926830463213725),(841,102816418201768),(842,14794739135668052885538),(843,14499591248083033849922),(844,14508844018487257410486286),(845,990912328437588107),(846,10884029392041627942946),(848,3186987),(851,3383599),(854,4722830383870988599310),(856,129205167055017),(857,8043618171432042995739),(858,14508844018487257410519054),(859,1666430276136091730),(861,1080985420496978064),(864,797233352654340208),(866,3547447),(868,1098999819744780444),(871,14765465781),(872,4722848401019082522671),(873,4766925866811376307484243003826190),(874,129205166923915),(875,10671570967),(877,247606446115881701997610811420),(879,80273610948709),(881,12322780866295170981919),(882,576496490189815840),(883,3547457),(884,62871263855890825760309384),(885,131951999590430),(886,3187043),(887,14647165200672710262850),(888,13651644576718465384498),(889,14942313105852063088706),(890,15052993570294320398402),(891,66194370797584786510839830),(893,1062974871083516104),(894,4169450597799847788561),(895,247605539200129040543652315146),(896,916146359274931756155043266610),(897,916146356987535491015058538524),(898,3481935),(899,3514703),(900,125359091261640),(901,4722776342873476685838),(904,31738066265497961972989986),(906,3449175),(907,869295894897623185),(908,3514711),(909,10738720915),(910,97311141593120),(911,3383643),(912,117570471193471488694116358),(913,132506923425997),(914,3514715),(915,247616118703174372530829410332),(917,711649014735487006),(919,11437373169657520111641),(920,3285353),(921,8634058125025498710151),(922,80273610948710),(925,16443400338),(926,3449191),(927,3481959),(928,7490220366573608378526),(930,13651644576717525745714),(931,80273610948722),(934,35738154893343),(935,14698537165),(936,1630433364417462346),(937,16175030477),(938,1080994218401956027),(943,1080944184179867760),(945,3481969),(946,842260551895662620),(947,120407261962397),(948,52174349017582079009859655311515041832),(949,927820695726317583),(950,102815008768147),(953,1053922586415644778),(957,10551929453568162258970),(958,94018982895755),(959,4722762847470307696671),(960,12618090910408166268998),(961,8855306452925152616608),(962,62128581705807),(963,72544183090809514660061227),(964,576510785250131994),(965,3440768),(966,316940156329556390618482655263),(967,38689869442725882091987023),(968,71031734548770148672823434),(973,105555331112985),(974,1085488471039672525),(979,1974401),(982,810742502202146832),(990,576478346570055694),(991,11806425149670160719904),(1006,215425748266949306274684330001),(1007,14564319433),(1013,2028471242300489109506482273075206),(1014,2332724718724998253256490438705158),(1016,58337127877493368577728540),(1022,1053947870619107366),(1032,12322906976431257542670),(1037,62128313196576),(1038,1067478470241149130),(1040,80273610948662),(1042,837749804301860922),(1044,864771402066083904),(1046,927821796849270862),(1047,508956791510655001),(1048,7600923336362504347690),(1050,981883686357368922),(1051,1026941673333424296),(1053,96718788228419618752167965),(1055,8412584594056007590023),(1057,1053945129088696492),(1059,87421510426759),(1061,134156526633137),(1062,1067481769178652810),(1063,14698373277),(1064,986375740105891990),(1065,1540314091594899538),(1066,1612345298226266150),(1067,1026926829389455513),(1068,12323339334091656585295),(1069,8855364983772758269967),(1070,12618036865563303231567),(1071,12765561280206010277917),(1087,102264782659642),(1090,837768498281513018),(1100,96217670443142),(1105,120410080493714),(1106,65889888668765151050661916),(1109,869294244489199649),(1112,1612398074985766950),(1117,72544220132996174979874960),(1118,916146359275120907338318757918),(1119,1080977167783485511),(1125,106114483216529),(1131,98967590600806),(1133,1053941280395296874),(1144,1639370194860736556),(1145,1080969473349263407),(1146,1504246261309063238),(1147,12322934004626561294410),(1148,86868264411159),(1149,13893189833),(1150,11142342353119804121105),(1151,93465401024551),(1152,16624574910307145563291670),(1153,576496490458251296),(1154,86441553675610017862246425),(1155,12550594707),(1156,113813212446865),(1157,1085496716705669265),(1158,1585315452715278367),(1159,981886980193509403),(1160,35737819283481),(1161,2028404386284037923462673126735878),(1162,4722659247634904252433),(1163,70374918848544),(1164,70374650413088),(1165,131951059845201),(1166,1080950781651853342),(1167,153825742750172195953045889649568328777762),(1168,4722884455657577693222),(1169,1058466873409683663),(1170,117570471175457090184601610),(1171,1026937277300465809),(1172,3547423),(1173,4722848401019082498074),(1174,11142297321521979711530),(1175,1058466323049865370),(1176,11806425149669892284448),(1177,1080983767806247005),(1178,1085496717980688523),(1179,576491542320398358),(1180,22951780374),(1181,13355924648406880313355),(1182,8855301932278463569979),(1183,86747548793258855467769878),(1184,87971601784967),(1185,1585329197147168785),(1186,8892375604000712237256),(1187,10551947470165694996494),(1188,11142315338119512449038),(1189,1288059732078305294),(1190,12618257541945044385871),(1191,1080977173152145472),(1192,132506923630800),(1193,7490080713748104462364),(1194,132506923581642),(1195,869297544836251801),(1196,1080966170586767418),(1197,3514721),(1198,55497419007054343473973257905663180870),(1199,576510785451458589),(1200,86441406101657428185833501),(1201,4868288370025719521417251082592270),(1202,3449143),(1204,12618500774807896514642),(1205,72541969292404120854429728),(1206,6641625099887354978334),(1207,3416379),(1208,126038633780181514431455287),(1209,8043645190834743615543),(1210,6862904954082770862138),(1211,120959232483488),(1212,120410416455834),(1213,3481903),(1214,981886976972283931),(1215,13651671607113128214578),(1216,111225898279994890608189487),(1217,56522004955947568431063127),(1219,4722830383871055749134),(1220,3547439),(1222,555399311443182152242994370102815805923357),(1223,106114617548960),(1224,125359158419656),(1225,2892119),(1226,2150183023526277184971203076702218),(1227,284754017687192385712879280150),(1228,14315123807345938333762),(1229,65894057930196373654405152),(1230,229),(1231,720663362091032723),(1232,842261101920067731),(1233,120409073901718),(1235,842260551895662682),(1236,123314123350373469155549250),(1237,132504104665263),(1238,64473683330876377718920003313610309666),(1239,38689426612764127604891659),(1240,3416411),(1241,11437373171306787553299),(1242,1612345298024603689),(1243,24181431293125797785845777),(1244,132504104575136),(1245,981847947531182163),(1246,837755299443515453),(1247,837755300248821821),(1248,128650578780214),(1249,72541969292404120854396960),(1250,8633787858466026315806),(1251,15839494325),(1252,8855274888140710928435),(1253,91277847448039477437923375),(1254,837756402579324955),(1255,576478346570022926),(1256,1932087675817869326),(1257,1080983221473689744),(1258,131955691233424),(1259,14905446625006609326090),(1260,203417369329699),(1261,3449203),(1262,66195588431350926515830928),(1263,132502963200105),(1264,8892389113700082729166),(1265,8634062630277010899082),(1266,120409409323041),(1267,119852807610407),(1268,86871082803233),(1269,13893156945),(1270,102816753819802),(1271,1010267275124060900622499700743),(1272,475417337985142373782020735040),(1273,16624574905800796888285198),(1274,15839469781),(1275,29922832695026112912244742),(1276,2170465435547780508135207559380998),(1277,3416435),(1278,11142315338119445266446),(1279,55616823422433217888854151),(1280,10201784459),(1283,13726043985930529177650),(1284,1802349),(1285,87421510418571),(1286,114363102060679),(1287,104576326557677776622018591),(1288,71947061667895796566120936205619290129),(1289,8855148803294063091727),(1290,1053944579131490442),(1291,13355960682153647882282),(1292,11745443991),(1293,6272604610430912225310),(1294,1085492868750647503),(1295,1080950779504238625),(1296,13208332681418425950255),(1297,227),(1298,129207784136843),(1299,129207784259693),(1300,129207314800838),(1301,8892393606303452627088),(1302,1747458235386396716),(1303,8634062628074900676755),(1304,132506923581610),(1305,2596396037224945202379067945639953),(1306,932356185352691847),(1307,720663362091008139),(1308,129205167063215),(1309,716158662482206859),(1311,1026942225639669967),(1312,1026941125658230984),(1313,1053947873639292992),(1314,14765433011),(1315,958557),(1316,104581086470681735912349722),(1317,98416962257043),(1318,3481963),(1319,15906234541),(1320,14765383853),(1321,11745444009),(1322,1585329197147226129),(1323,1053944579131490459),(1325,11585073225236054728730),(1326,716158662817660982),(1327,80273610948654),(1328,3416427),(1329,10201481305),(1331,132505044328583),(1332,120410483581133),(1333,83570534875168),(1334,61479127544630898690383651207710572578),(1336,1058466322915647686),(1337,648548036309671951),(1340,70374918914080),(1341,576511335945879578),(1342,4722848418613416312911),(1343,2028466290842674116885172300431366),(1345,16926990841650492131688462),(1346,120409074057375),(1347,7505387856700126030729720984199195),(1349,106115221397657),(1350,134702725243050),(1352,10551803340134145040406),(1353,1504264403250921486),(1356,109412145684615),(1357,129207784661197),(1358,129207784562893),(1359,87421443293329),(1360,2351232),(1361,576478346570055702),(1362,122406174417886809864421391),(1364,1657386792527921231),(1365,869295894494912657),(1366,114363102224523),(1367,1998941),(1368,87421510402081),(1369,576493191252230170),(1370,13726043985930529439826),(1372,106113543618705),(1373,106114684551225),(1374,1053944571010342955),(1376,13577312604387052888111),(1377,8670996659617572446408),(1378,113259898937422),(1379,94904624852840169098043423),(1380,12765561280205473407007),(1382,1058448728715944075),(1383,891425031278863905493223014470),(1384,1802421),(1386,11437373169657520209951),(1388,1933493),(1389,247614002861602096447494873094),(1390,102816283877533),(1391,12507189738243388162054),(1393,96718234826095207838384153),(1394,8043483057952845250653),(1395,121510666248348),(1396,981886983818403975),(1397,1053925882802675799),(1399,12953321521),(1401,576493741612023834),(1402,12953321529),(1403,85772108693537),(1404,64640729236572871077548868048787881999),(1408,1585329197416046624),(1409,8633913992795529773191),(1411,8892389113699881304268),(1412,35738087718941),(1415,10738720791),(1418,12550832298),(1419,10552235715936553009183),(1423,901329760518984575619112189995),(1426,125359158263965),(1427,33853944681719847509622818),(1431,123615100291544634567647238),(1432,132506990485703),(1433,132506990485680),(1437,1504253408134668358),(1438,8296332496021207130562548075782162),(1439,103367400792108542938767439),(1440,130305953980587),(1441,1378133375638200343),(1442,576524531696156754),(1443,12618090908207934595091),(1444,117269494144196338226946082),(1445,1085496717980950733),(1446,16175161564),(1447,1630361895557636173),(1448,13318999609771288756258),(1451,1058466873409265803),(1452,869297543963713689),(1454,1085496718115152076),(1455,102816082534539),(1456,120960977633482),(1457,1085492868750647441),(1458,8633918497494803005611),(1459,11585037196439035723823),(1460,120960977158219),(1461,981870490338172944),(1462,8634067138824843673804),(1463,534854176828936409132123234440),(1466,454634856505781752285016908601761049657410),(1467,125358889861273),(1468,87421711761553),(1469,12953321625),(1470,122407096840658888262115334),(1471,106115221364881),(1472,122105197422654854925770786),(1474,1666452816124461106),(1476,106114684551321),(1477,125359158403281),(1478,15772385453),(1479,106115221422129),(1480,7969754636150751019153),(1481,986403780672577695),(1482,893021),(1483,111829881547431942942285874),(1485,12953452713),(1488,13097638680886774136866),(1489,98967590600758),(1490,123616834470152191827386402),(1492,1085492868750573725),(1493,120960977592525),(1494,8670987639222433071242),(1495,1639371844329496620),(1496,120409073991837),(1497,127557845844085),(1498,16376488109),(1499,125359091187912),(1501,16175161552),(1502,10551929453568162258958),(1503,106115221397649),(1504,12953297049),(1505,869297543158374545),(1506,129206509478033),(1509,86441553801713007995387935),(1510,106114684543133),(1511,13208332681419164295238),(1513,13960339527),(1514,13892198471),(1515,129205167055002),(1517,87421510426771),(1518,120407194804371),(1519,11745443974),(1520,262466865186225991416331493382),(1521,120960977551507),(1522,132502896558225),(1523,120411087610010),(1524,1053962173465280650),(1525,842260551895662646),(1526,8670987648019868237962),(1527,8634058098081557733406),(1529,86865042743321),(1530,106114214731921),(1531,106115020095641),(1532,106114483224721),(1534,28723126303),(1535,990879889489027212),(1536,14765400237),(1538,12550750355),(1539,869296444452053046),(1541,1026941125658214554),(1543,16443138194),(1544,1950085030084952078),(1545,316932297315501115712523730970),(1546,98416425255046),(1547,1026941125456904346),(1548,1058459725509574746),(1549,102816082509963),(1550,96217066455174),(1551,981890282084319265),(1554,120407261962379),(1555,2089335797133173826439968242941962),(1556,134155050057884),(1557,8855274904080005603375),(1558,111829918476942290041921591),(1559,11031603344631304355874),(1562,576487143736950822),(1563,11437499272096421175334),(1564,132504104665261),(1566,13060772240176380764199),(1569,131949046407185),(1570,106114214764689),(1572,120410684514451),(1573,120410080534685),(1574,4722884455657577725994),(1576,8634058074443668545626),(1577,15637995654),(1578,14564253830),(1580,132506990543049),(1582,927828394320977935),(1583,12322888959833724805134),(1584,7600959369563341914247),(1585,12322888959833657188366),(1586,12617969311018801094687),(1587,105563720646689),(1588,7600896314770914394139),(1589,8855274911783164182555),(1590,125359158403279),(1591,7600923336362504347663),(1592,163425616307353245215308726278),(1593,797233348962942992),(1594,98967590600818),(1595,8412584591307564245127),(1596,106114617442449),(1597,986376289995923603),(1598,8412526042313250930856),(1599,102816149790893),(1601,810742502202261534),(1602,864790096045736000),(1604,7084391984856363483200),(1606,123323641973908741550309414),(1607,129207784399021),(1608,129207784300717),(1610,131955220938833),(1611,837755298839748666),(1613,132506923598000),(1614,12416508038),(1615,1026926830329102471),(1617,806231754809622662),(1622,12416557227),(1625,71032730812578761746538634),(1626,91819959640199),(1627,1058470170803527855),(1628,106114684625056),(1631,96768768532615),(1632,59485224696296469153607600217912557602),(1633,7302553856236453113800483941245000),(1634,1080994218401956011),(1636,990912328639144093),(1638,13355929156955920621615),(1640,83570534850647),(1641,106115221545133),(1642,869296444452093982),(1643,1053962173465305226),(1645,15200693639617622704176),(1646,131955220422710),(1648,869293696008462390),(1650,927828388281180175),(1651,72543149947084032430047254),(1652,7527086821577518686344),(1653,716156463526002742),(1654,106115020071065),(1655,13356040359),(1656,132506990534857),(1657,87421443252359),(1658,12322888959833657434129),(1659,128657693171867),(1661,13208386729564038815782),(1662,1058471271456170138),(1664,108202698242195238399959087),(1665,11812593703),(1666,132506923434160),(1668,8634058125027646193798),(1669,1053956123936522411),(1670,864776894657339417),(1671,96768768565387),(1672,87971601817739),(1673,106115221414045),(1675,12953518113),(1676,129207314800841),(1677,1026919682832433320),(1678,1026926829993599151),(1681,13355924648408021327914),(1682,130302598029450),(1683,16175038637),(1684,1026919682631073959),(1685,134154915610729),(1686,12953444521),(1688,123615100178952994481725446),(1689,132502896590993),(1691,8855148803289835233310),(1692,120410617364555),(1693,927828390495969310),(1694,11437499272096421175318),(1695,120409073901611),(1696,810742502202212376),(1698,1026919682631098536),(1699,113254932537383),(1700,1630433370859986986),(1701,1085495067438088337),(1702,11437373169657520111647),(1703,3367548648892260790728930442054176270729756678),(1704,10551803352778528759833),(1705,106114684543121),(1711,86441406191729420733243409),(1712,3288653839),(1713,1819518574713471015),(1714,3506304),(1715,986376289861714068),(1719,3383424),(1720,102815075917981),(1722,747805852612901954708832616486),(1723,10847144907794660253719),(1724,6789090952341407989849),(1726,1914089222441812010),(1727,120410483581067),(1735,14955417426364607916704153666395979791),(1740,292766414593589277),(1741,4722758339472834953238),(1742,87421711753363),(1743,35738154827808),(1744,1002758937318736161087940681743),(1746,3408000),(1747,576493741612089370),(1749,132505044066449),(1751,8892357570357997478059),(1753,508942496047685664),(1754,38689020838453094954303519),(1755,1067432284041068560),(1758,16617236431784211581225751566692401181),(1759,7600923328665922953231),(1760,1053939631262097546),(1761,15052993575241854238749),(1763,2028471238975574080618283734941725),(1764,119852807479319),(1766,8117346603139205382289),(1767,8117409653533988561043),(1769,65288783476248604570755222),(1770,576477796478664718),(1771,105563586428961),(1772,13208332681419566997542),(1773,16616688715104353277841031299877453839),(1774,131951596798041),(1775,15839486109),(1776,1080962878159519856),(1777,927847086824210465),(1778,111829881506892948957519927),(1779,70728027219221609805037674),(1781,122407096840672632358789126),(1783,105563720744993),(1784,981890282352779328),(1785,87421711687819),(1786,7084391984856363483169),(1788,1026919682966642856),(1790,837755296490463263),(1791,108203104088588605979025455),(1792,128655813378154),(1794,7600896314764337471503),(1795,134156526633141),(1796,837748699420696607),(1797,8855491099955487432747),(1798,1080963428250927248),(1801,105563317084191),(1802,86871619674145),(1804,85772107784223),(1805,86871888822305),(1811,83569729544279),(1812,1080949682677350433),(1814,869295894763380881),(1816,8892389113697733558444),(1817,8670987641972285980846),(1818,106114483200145),(1819,708167595791243854139286085654),(1820,113259362271313),(1821,981886983817895994),(1822,8855504605810728960144),(1827,128653061865561),(1828,85772108242972),(1830,103371200875429273300230166),(1831,981870487519322139),(1832,869290946692645017),(1833,34156102417216048789192733),(1834,981871590654828571),(1835,1585329197147217937),(1836,106115422879919),(1837,12322934004626561294350),(1838,105563720712225),(1839,864770297587572761),(1840,864793393237540897),(1842,12987016784682498129949),(1843,5792971277609987088524),(1844,927847086958428193),(1845,120410617389210),(1846,105563720302625),(1848,117570471157442691138142214),(1849,113262583144512),(1851,7084360466806669058079),(1852,109412029908202684592807978),(1855,11437814574651831443511),(1859,8855279415932480438384),(1862,12765561280206010277919),(1863,1053947876525031457),(1864,981890282486972449),(1865,981890281547448353),(1866,1053921484755968033),(1867,12765845015779298992207),(1868,1053947876122378273),(1869,106115020087453),(1870,869296443512455201),(1871,70728027219216661935603818),(1872,106114617516192),(1873,1080983771161509969),(1874,869282149794193510),(1875,132506923376816),(1876,1080977170870444062),(1877,981890282352754721),(1878,96718788444595699669467183),(1880,869290945954381857),(1881,106114617417873),(1882,106114214789265),(1883,79167991635984),(1887,131948911910951),(1888,86865781112865),(1890,1056882),(1895,106115422879914),(1898,15052993573043099418649),(1900,12987084338676909056032),(1903,10551803340134145040398),(1904,14508844018487257410486289),(1906,11142090152090762821673),(1907,48362899556348220757033074),(1910,106113543676057),(1911,4722848400468722704410),(1912,716156463526002802),(1914,7121276472952225996914),(1915,869282149592932502),(1920,129205167054982),(1921,4722884447410435317786),(1922,8892393618399087435921),(1923,284752505349182113926925770781),(1924,12765664862997775466522),(1925,132503030800430),(1930,1026922431410167961),(1936,12550873258),(1939,11812552750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2524997 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7840d880db06b5 0x1cc03888191226 0xb1c13186ad00ea 0x18f44768965059a) (w 0x288c11386650f16 0x238c47088a911d2 0x17c446887910c2 0x1f5c20f80971172)) (q (w 0x10606f87b50082 0x17e63d8c250e8d 0x3b1402040719282 0xd94113872e8083) (w 0x1b14463887911d2 0x2284012886100a2 0x1bd2039c7d70082 0x29e448c8535090e))) (q (q (w 0x35944ad8ed91daa 0xb2c1b586e4812f 0x14cc5b48a9281bf 0x5740c0818e858f) (w 0x61c094418183ca 0x249c01d84fd0142 0x14cc2a1854714f2 0x5740f28cfd0302)) (q (w 0xcb409686508303 0x249a096c3630cb2 0x4b443c418787be 0x238c0c087f90756) (w 0xd746b2866700e6 0x1ec24e8db3066e 0x7404388b90102 0x8c16988a900a2)))) (q (q (q (w 0x228401288e1108a 0x61a096c8610082 0x39c4777418191c6 0x8ec32c87211546) (w 0x60421288ed0c7a 0xcdc096888d0742 0x20403d849d1b66 0x14400e80871172)) (q (w 0x211401182d31152 0x104450802511c2 0xd3c192412d90c2 0x23b431e8ac70476) (w 0x2234346886111c2 0x60602080250046 0x266447884911301 0x2c455286510eb6))) (q (q (w 0x108456485210a6a 0x50c0c085b508fa 0x1c9444683a10d1a 0x25bc32487631aca) (w 0xcdc6b784531b4a 0x20403d849d1b66 0x14400e80871172 0x211401182d31152)) (q (w 0x104450802511c2 0x8ec6ba418190c2 0x14820c3c6a5040e 0x196c166caa30162) (w 0x11f4210818716fa 0x25ec6b287250b6a 0x3ac43541878c92 0x9409e8aa301d2))))) (q (q (q (q (w 0xc9646980410046 0xacc2fd85b70a3d 0x8ec12185390266 0x61c4768207075a) (w 0x25ec3b18d650e4a 0x12746d983370c92 0x21c45c808100f6 0xb4c4548051003a)) (q (w 0x9447088450046 0x1b7443080411142 0x822099c1810702 0x4a40538037019e) (w 0xf8453c803b09fa 0x19c03084cb0a6a 0x12442d180a50dea 0x1fe44c085fb03ca))) (q (q (w 0x22a414483ab052e 0x17bc03988e311c2 0x114c32487631b66 0x12741ae82d31ade) (w 0x94450802310c2 0x197446981330082 0xc94552808100f6 0x7404388b9025a)) (q (w 0x8c16988a900a2 0x104450802511c2 0x2662033c84510c2 0x117448c84cb0812) (w 0x19440338483124e 0x20445c812d064a 0x114c00e808700f6 0x21141698d6f00a2)))) (q (q (q (w 0x218447188e11152 0x1044508023004a 0x1c9409e82cc80cf 0x13f4066412d9aca) (w 0x21e2099c04111de 0x231c02080250efe 0x11fc1f181950266 0x19e03388ef0942)) (q (w 0x21c0ca8307118d 0x19c45c866710c2 0x19e02080251aca 0x238445488451465) (w 0x1044508023004a 0x19e43080670f6a 0x104450802309c9 0x42e2ed810a8267))) (q (q (w 0x120c0208023004a 0x14cc50489808303 0x61e32489170ec6 0x94430818111de) (w 0x120c02088a10046 0x1024121891e8303 0x19243b1845d1302 0xc1e1b18878859b)) (q (w 0xdb2192c0411142 0x1b2c31e821b044e 0x1a541c08ccd0e72 0x238442286db0cbe) (w 0x1cc0838041004a 0xc9419b886111da 0xe846b8888c864b 0x1fe40ec8a09064a)))))) (q (q (q (q (q (w 0x245c52685330a72 0x4cc0c08649122a 0x8c012886105a2 0x206403980411142) (w 0x3b9a0c0c48300ce 0x33cc0ef8df31de2 0x19c40c8073064b 0xcb44af87f8865b)) (q (w 0x8c01281810f6a 0x17a0c0c4830082 0x206403981df19e6 0x1c4039405f80ce) (w 0x60446980671032 0x72e16881ca868b 0x72c4468d3f0665 0x17c3da82d1004a))) (q (q (w 0x104450818111a6 0xd140ec87f910c2 0x72e03980671032 0x1a6c199cef10365) (w 0x245c4df853302ce 0x120c01180250266 0x234c02f87b505a2 0x218402088a10302)) (q (w 0x19c40c834503b2 0x2232099c1cb00e6 0x19a423787f9037e 0x23b402881df065a) (w 0xb0c1688d050f6a 0x19c40c8073004a 0x36cc47788d30266 0x10445088610046)))) (q (q (q (w 0x228401180251206 0x16b44c841818082 0x240a0dfcb4d12a2 0x60402f87b505a2) (w 0x2284011802510c2 0x26445c41818082 0x2d8447488790872 0x23bc24a83df118e)) (q (w 0x21844718133037e 0x245c299805f0f6a 0x4cc0df88ef092a 0x104011802511c6) (w 0xb3204cc05f0f6a 0x114c04a8a5509a6 0x1cb448a82d1092a 0xf7c5b641bf9ade))) (q (q (w 0x13f432185e500ae 0x4cc48b89190a66 0x245419b81bf11de 0x1ed404c88ed0302) (w 0x94450802300be 0x22a447088610082 0x268c4df4057908a 0x1c46bf81d91de2)) (q (w 0x228402f80571c72 0x19c40c80730082 0xcca02bc1810266 0x20640398399155a) (w 0x15aa02fc13300ce 0x5443fc847d0a72 0x19c40c805f0256 0x359439288d30266))))) (q (q (q (q (w 0x17e020802500ae 0x25046ce8d110e8d 0x17c4df807183b2 0x19c40c80731142) (w 0x26fa02fc0410302 0x22840ef832d08de 0x19c40c80730082 0x1dac40840678302)) (q (w 0x19c46988b91c72 0x15c4308d650e0e 0x23b402f8041004a 0x23bc24a818680af) (w 0x19c3da80571776 0x9445080230266 0x336a020c8610082 0x125476289171ade))) (q (q (w 0x17e011805785c2 0x39441e3898f1de9 0x2282033c04103c2 0x23bc3da806700be) (w 0x11bc6f989be80e7 0x1cc54f81df1de2 0x26fa033c0671142 0x1b92039cdf30daa)) (q (w 0x21e4161809986ca 0x1cc3a38cbf0267 0x9445081b10182 0x8c0208c79035e) (w 0x193404c887880e7 0x8c3da88ef05c2 0x93c1b98c748133 0x22841e383c9131e)))) (q (q (q (w 0x1f5c03980410132 0x17c3da407380ce 0xaf202fc9bf03b6 0x1f5c01180410266) (w 0x9ec477864d00ce 0x1cc477804100be 0x35bc66d8a6a80bf 0xaf416180999d8a)) (q (w 0x23bc24a804100ce 0x17c45081e30f6a 0x371a099c02300e6 0x19cc53582df0a0e) (w 0x238445488450132 0x22341d383a50fae 0x2660118ec5092a 0x346435d84370951))) (q (q (w 0x22e40c0c439084a 0x8c4af88d30132 0x4cc13d84951d8a 0x78c3da81dd0ff2) (w 0x19c02f88a100e6 0x1e0a02fc04111de 0x9ec65b8b150e82 0x22ec064816c80cf)) (q (w 0x10413e88e3182e 0xf1451a8c9c80e7 0x19c03982f1057e 0x1ce0208a230b9a) (w 0x10447182f10545 0x26dc1f488c68133 0x22e404c87b5091a 0x23bc3fc80730262))))))) (q (q (q (q (q (q (w 0x324447488190046 0x2a8a039c0411446 0x14bc070812b1d8a 0x1cc42b85490fae) (w 0x173440c802311c6 0x231a039c8791446 0x50c7628aa301e6 0x8c43c807311a6)) (q (w 0xf7c5b040739032 0x2f2c46980998a92 0x1444948023118e 0x22344df8879004a) (w 0x17c40c8041196e 0x190a064c8a11446 0x10e447f81339682 0xe14469835b0a92))) (q (q (w 0x2f5c44689bf1796 0x21e4079877b0256 0x24a436280c9118e 0x10401288a100a2) (w 0x23a402f88190046 0x2f2c60c8ce68193 0x2064039811301e6 0x324402f8c75118e)) (q (w 0x288c0208d2d10f2 0xe141ab405f8046 0x14436280e11546 0x1ed4531894280e7) (w 0x1f5c03988191196 0x31d4669835d06f6 0x10469688790062 0x8c4778d6f0e5a)))) (q (q (q (w 0xdfa02fc5ef00be 0x1ed40ed82bb0062 0x3244df86e505c2 0xe04020805f1142) (w 0x14449485ef0046 0xb8419287b4830f 0x61c45089bf0dca 0x24a4011838100be)) (q (w 0x2fa4275405f80a2 0x234c3a38cd10056 0x53446380db1de2 0x76c0d781b10ece) (w 0x56c3a341879be6 0xdd41a4415b82ae 0x10413d8ece837f 0x189406881be8397))) (q (q (w 0x6fe43c83650fae 0x228463a89bf0dca 0xb0c17982e905de 0xa8e18880410702) (w 0x2ccc15dc40b0c19 0x19046878054859b 0x207415e854b050e 0x179c2ed804111c6)) (q (w 0x15240ad852e80ab 0x15445c801511a6 0x179c58188ed0b9e 0x16fc21080410bb6) (w 0xb342e785db11da 0x2bcc1518381137e 0x1563248a4d1566 0x3b1402a80b91141))))) (q (q (q (q (w 0x1b9418881be80ab 0x31d460989bf1566 0x228401282c30702 0x23bc02b88a082b7) (w 0xb9c0dfc7b500aa 0x6fa0adc15b0082 0x56e020815b05da 0x14cc2fe85cf138d)) (q (w 0x12546b789170ec2 0xb0c02a88ef1d8a 0xb9463a83b118e6 0x56e020815b05d6) (w 0x6fe0ad837b0789 0xd74039805f1031 0x6fc3eb8af3078a 0x154477815b10f2))) (q (q (w 0x1ed40c381c080bf 0x1e2c38a88a114aa 0x35943338d6f0e5a 0x22844df80c914c6) (w 0x231a039c10711de 0x1c440c88790ef6 0x26fc33380730fae 0x1541c08af31aca)) (q (w 0x156762805f1142 0x69202fc51311e9 0x11d2039c4b701d6 0xbcc621415b89e2) (w 0x61e02088a118e6 0x56e40d848902b5 0x298a0d2c1cf12bd 0x5445c41bf80e2)))) (q (q (q (w 0x20c096865c8383 0x1c14213881100fa 0x1c1423889a90c92 0x1745f442a38c92) (w 0x17466b42df8902 0xb4177c3fb0ca6 0x22e428882bf05be 0x6fc40c88ed0546)) (q (w 0x134c29b85390ff2 0x8c7628919122e 0x10442288a911c2 0xf22151c041057a) (w 0x50c57980c903d2 0x10412c827b111a 0x6fc40c82a3057a 0x1fe42f789190082))) (q (q (w 0x3b1401189170a72 0x6fe0df88188547 0x152192c2bd0081 0x8c192814304b2) (w 0x15c72c88a080ab 0x8c0208055111a 0x1fe40df82a30f6a 0x3b1448c89170a72)) (q (w 0x37476a40558046 0x190c66282bc80af 0x245c29980411756 0x234c2f78ec50046) (w 0xf6c38440dd80aa 0x22e447b842116c2 0x238c47480dd118e 0x245c29986490e0a)))))) (q (q (q (q (q (w 0x1544698ec50046 0x6fe28088c681bb 0x188c45c89270849 0x168c225863911ee) (w 0x1ed432f85f9081a 0xb841ae835f0bae 0x240c0be82d905ba 0x238c47088a9108a)) (q (w 0x19243828d6f0ec2 0x21e447485b509fa 0x245c26981bf118e 0x6fe0118ec51232) (w 0x7843fc89611031 0x72c5c4888d03ce 0x3240df41cb8046 0x231c43c81cb1142))) (q (q (w 0x15446980dd14c6 0x24646b286670bde 0x42a02ac0231d8a 0x1544778ec50046) (w 0x167c3118d2a81bb 0x108478a821d16c2 0x23d415e82bf14a2 0x334420783e911a6)) (q (w 0x238c02d88c711d2 0x1924382878b0e7a 0x245c299891909fa 0x1544778ec50046) (w 0x15606e88ed0082 0x18942fe86c118e9 0x190c60086410b9e 0xb0c2998ec50082)))) (q (q (q (w 0x1d84011891700aa 0x1ed202acec51ade 0x125422c88b91212 0x23bc06485ed0912) (w 0x2b443218c750b5e 0xa24064c4830082 0x21140b983070db6 0xcdc1d8805511c2)) (q (w 0x8c76286e51206 0x62432140dd8702 0x240c1d88ad10192 0x3b140118a790a66) (w 0x1dfc46340c980aa 0x195c45c847f07c6 0x24443eb80711032 0x2384454884510f2))) (q (q (w 0x26fc44680550906 0x8c76289030192 0x42e20688c68193 0x195c02d88ef08a6) (w 0x1f5c32f80711032 0xe8443c891106c6 0x22a4422888d137e 0x240c19b8d6f11c2)) (q (w 0x13f40118ec50dca 0x335c0e041898192 0x1dec0958bd711da 0xa3414b88d3118e) (w 0x1b6c2a48b251032 0x5cc06e8b5f00e2 0x10447188e1108a 0x240c19b8d650cce))))) (q (q (q (q (w 0x1b941b181890702 0x24443eb80231d8a 0x16c477407190f2 0x197c0858485091e) (w 0xd8c03887f90756 0x2384454884510f2 0x1b94481833700aa 0x32427e80231d8a)) (q (w 0x1c630788ee8047 0x120c1f1846908f1 0x11fc45c40c98842 0x167a06ec4830912) (w 0x9642df80c91a06 0x173c47688e9057a 0x1cf4020860d1a0a 0x3b143248a4d0f16))) (q (q (w 0x32616180550906 0xafc10e859f11d1 0x32447780dd07c6 0x3b143c5873d0082) (w 0x1c2064c2c300aa 0x120c06485a30bee 0x8e01182c300aa 0x92c622845b0145)) (q (w 0xafc23e8cef041e 0x125406e88b90f6a 0x10405c88ef0912 0x228402a81870906) (w 0x93423f40238046 0x24da020c60f057e 0x94551817d070a 0x4e43f240558762)))) (q (q (q (w 0x28e2108a8680e3 0x1bbc18c84b30c39 0x2c9c3ab87590ca2 0xa5412085f30bb2) (w 0x30d4201804b0036 0x1444c48cfb0572 0x36944fd86490e7e 0x3262bd8119089a)) (q (w 0x2ad206ec30d08e1 0x5340ff410b8eee 0x108c47a4187829e 0x126c27d85010ada) (w 0x359438c870707d2 0x159c277851c8313 0x2141f58474837f 0x13fc2b3851b14fe))) (q (q (w 0x26620e0c5010ada 0x6fa0e5c5350a6e 0x21740e084fb015a 0x2140c441bf87d2) (w 0x6fc2b684ef18be 0x359438387190e4a 0x17e02f856e841f 0x11dc21382a10845)) (q (w 0x15a44cc86ed15f2 0x1cfc02f8487090a 0x454324872512b6 0x17e1f484ad096a) (w 0x51c1dd83b715e5 0x8a125c07f04c2 0x6ba126c7c9096a 0x11a42b742a1836a)))))))) (q (q (q (q (q (q (q (w 0xf9432881cb0a36 0x70427b84f5003e 0x1cb438387190e4a 0x1446b78d650496) (w 0xa8470a41c18c9e 0x6c442987c88497 0x359453d87190ace 0x4ac0da8e150c9e)) (q (w 0x29ea125c24d0496 0x70632781c1028a 0x5dc70a81b50ecd 0x5de12587cb0762) (w 0x92e32580b90fa9 0x9163b0872d0489 0x7f43e5424d9ade 0x7b439681670e3e))) (q (q (w 0x6d43c98023012a 0x1dc43442a38256 0x1e4423f40778f3e 0x149c2208c2913aa) (w 0x5fc5128cb700ce 0x10a4511864117ae 0xbac349878305e2 0xbac349862505e6)) (q (w 0x9bc2f540679cb2 0x3afc4f9406780ce 0x10c3258a1310ee 0xc363258876860f) (w 0x17ac14d8cad0789 0x23440dc87a88633 0xc1c4c141b9901a 0x15241cb81b90622)))) (q (q (q (w 0x14cc01181ed02fe 0x2e400981b50086 0x96430f806701f2 0xc643498b9b05fa) (w 0x18944ce8b1508c6 0xc1c64a8918864b 0x18e40da84fd18da 0x94c12c846305fa)) (q (w 0x1a4c58a8b9b049e 0xc9407c8067133a 0xc1e18880b90632 0x2b9c1fc802f04e5) (w 0x9fc1c988a308fa 0xbe07f82590b86 0x8cc01787410b99 0x38f40f4809d0136))) (q (q (w 0xcf419383c5078e 0x10c51183070422 0xc94214863f00ce 0x352017c0b90632) (w 0xd2204dc4e90176 0xbf40f640bb86e6 0x26c05d86931736 0xe5c1ca80c302fe)) (q (w 0xc644ce8325005e 0x94c2708638805f 0x1a4c6148b9b049e 0xe5c542809b0176) (w 0x1b2204dc99d0d22 0x94c2e186391726 0x2c540368b9b049e 0x18fc4ce86910d26))))) (q (q (q (q (w 0x38f2036c0b90852 0xcf41e283c703c6 0x18fc04d806d0422 0xe4c525406d8172) (w 0x31840ff409b981e 0x57c0d38ae71586 0xe5c4218a85159a 0x2e6c12382510136)) (q (w 0x139c3498b1508c6 0xbc348806d0c4a 0xc64033899d1446 0x1b632588d0805f) (w 0x39243e585390545 0x1f5204dcddd0a06 0x30d205dc7930dfa 0x35632586fd1d6e))) (q (q (w 0x24cc40e8c950aa5 0x2ec06a887711a2 0x173c00980230136 0x1a445428043036a) (w 0x96432086230172 0xbf4161899d08c6 0x170c1cb86931736 0x190c03383191086)) (q (w 0x26e0178ad1162a 0x1ee440b85030df9 0x20bc3cb40bb9dc2 0x6e405d87930f66) (w 0x6d412c86430b9e 0x2b4458a899d08c6 0x3e44ee80b90086 0x19c00983970136)))) (q (q (q (w 0xb0c58a899d08c6 0x2b443498b9b05fa 0x7b204dc319005e 0x178403481910366) (w 0x2448380bd050a 0xbf404d8c0f0726 0x1a4c58a84631736 0xbc320864315a2)) (q (w 0xbe18c8067133a 0x1a63ea80e710ed 0x15ca04dc5330685 0x205a05dca5516d6) (w 0x9642e186b50da6 0x2f435a86ea817b 0x170c3298c9518ba 0x2c5412c80591b82))) (q (q (w 0x383409582c30086 0x14ac31d8638817b 0x37042628b770b86 0x267458a83df08c2) (w 0x7ac18482531c1a 0x255c1e28067078e 0x140b78319005e 0xf145ac80bd0006)) (q (w 0xf1c0f081eb036a 0xbc033831912ae 0x31c60740bd8172 0x115c57383e081ab) (w 0x35442185c50a4e 0x2f4321863f09ce 0x19c18c8b59133a 0x91205eca23005e)))))) (q (q (q (q (q (w 0x35632588fd0d4e 0x93207fceb71201 0x5be3cb88170c96 0x3543cf80f301fd) (w 0xc441cc82590086 0x3cc34c40d5872e 0x10c06a88771426 0xb0c0b7839904b2)) (q (w 0x414270803e81ab 0x5ac001854f15ce 0x18fc31885e51b82 0x20dc1a08327067e) (w 0xe5c06a82ff1b5e 0x7ac0f080bd0732 0x255c1e283c7036a 0x19c18c802f16b2))) (q (q (w 0x382a017c013133a 0xfe02180b90c96 0x92033c64b097d 0x258a01fc2a9007e) (w 0x119c43b87b300f2 0x3560178024817b 0x92c012403f807e 0x5ae36b835a81ff)) (q (w 0x16840b7c4f30025 0x1aa44fd857b0c3a 0x1aac4b2835b0e7a 0x37020bfc227125a) (w 0xc458a8c0f0012 0xc419441919096 0x6463d382a90322 0xf1419e802f0651)))) (q (q (q (w 0xe520c8c191004a 0x192c44541a796ca 0x7b632587f68373 0x3782108c6150045) (w 0x192c50942338c96 0xbdc17e8232848b 0x32e41194247804a 0x940f188cb048e)) (q (w 0x5fe18e817e848f 0x5fc125c64b11cd 0x8c161803f0372 0xaa40c881a70f4e) (w 0x38449f890482ff 0x140c0874191804a 0x25bc1c5839102ea 0x34f436186bd0cf6))) (q (q (w 0x8c087c0e7063a 0x6d401281dd03da 0x7b40f4824482eb 0x8c18e810f1506) (w 0x4c07381750dd6 0xdec07f80d50372 0xf241e281b506ba 0x1e9c01f802502fe)) (q (w 0xfe3d3830d00ce 0x19e1d283170719 0x8ca087c53312e1 0x5fe012837906e6) (w 0x325432580bd116d 0x4c3d382c305ee 0x37742b840bd804a 0x256c1238c950c96))))) (q (q (q (q (w 0x30dc78386c30dd6 0xf241ae837b036a 0x89c33280bd078a 0xc34154824b1446) (w 0x85401781b90026 0x7b42998023042e 0xfc2f186430a92 0x172205ec7a7004a)) (q (w 0x7b42108bcd0536 0x3a3442f851b0dd6 0x12d4616876f0e4a 0x8c29980bd00da) (w 0x2ed42f1861f0c86 0x6e4009803f061a 0x2f63d38025005e 0x18e4511863b0501))) (q (q (w 0x8c299899709fa 0x25c438985a4834f 0x39c01184b5034e 0x7b418480ff04a6) (w 0xaa468981e303c2 0x6e4009803f061a 0x2f40bf8025005e 0x26c4b841a78f4e)) (q (w 0x1a140a180f3096a 0x9468b809b9796 0x1bac0d383c6848f 0x5fc0118013048e) (w 0xc3401781b9017a 0x5fc1e280250f4e 0x1e9c0368025017a 0x9145df81ec834f)))) (q (q (q (w 0xbc0dc8bbd1522 0x1bac07980bd02fe 0x9400987a7061a 0xd6c36186671a2e) (w 0x5fc00986eb01e6 0x6e4011831d017a 0x943d3830d005e 0x5fc1e38024848b)) (q (w 0x22fa05ec7a7017a 0x192c27c88df0cca 0x288c0d3803f0552 0x39c1ad86c30e32) (w 0x91405e81e101fe 0x6e4011831d0026 0xc341258227005e 0xc201fc0250f4e))) (q (q (w 0xc411940bd8172 0x10c1728d2d034f 0x91601280b9007e 0x10c0c88e590371) (w 0x9405c830d007e 0xf141bd80ff0046 0x9412283c9036a 0x354449f80228323)) (q (w 0x3fc07082e50372 0xc41198cd306f6 0xc3401f80431a5a 0xaf2070c0250172) (w 0x7b42a48643053e 0x8cc17280d501c2 0x34b40c8806d0062 0x9405c803f0086))))))) (q (q (q (q (q (q (w 0x2f34172823281c3 0xfc0218d2d1d36 0xb9415e4191804a 0x7b6012803f0086) (w 0x334c1ae81750025 0x10c4c781e101fe 0xc3407086eb007e 0x7b412c80250172)) (q (w 0x69c01280b90372 0x2e401f80431a5a 0x5fa06ac0d5004a 0x8ca070c0250172) (w 0x2e401f80431a5a 0x13842d94175804a 0x1bac0c8854f15ce 0x6d469680130136))) (q (q (w 0xfc0218023078e 0x35431f85e10c82 0x9405c806d061a 0x5d4312802f0372) (w 0x1b607080250172 0x37742b8899309f1 0x5d63258db68137 0x4c186809b01fd)) (q (w 0x29c445b409b8c96 0x1bac20c84130fba 0x26c28681e10c72 0x94009830d036a) (w 0x28a445f409b8c96 0x109464a40ff87c6 0x192c07f809b0906 0x4c01f804305e2)))) (q (q (q (w 0x14cc4c88175004a 0x16d4312863f0c82 0xf141e382f1133a 0x2e4070803f0086) (w 0x8cc036802501aa 0x10c01280b91a5a 0xb94092406d807e 0x10c06a806d0137)) (q (w 0x4a012c025007e 0x94550403f8ef6 0x14206ac77b00db 0x3863628051804a) (w 0x2f3c06e40ff86b6 0x31c435183ed0dde 0x1cf4213811904d2 0x3a5a0bac0250f16))) (q (q (w 0x6ec481417f8a66 0x94445889f127a 0x9404387bc8323 0x6d44c78e12834f) (w 0x39c0bb84a28373 0x8ce0bb87c483db 0x25b2122c2f11711 0x91e17382ed1cee)) (q (w 0x1172125c0251d59 0x4f4039424d804a 0xc741af876880e7 0xac42d84251847e) (w 0x94e0128603063a 0x9ce75b80791a8d 0xf0213fc0f30025 0x942bb429f804a))))) (q (q (q (q (w 0xc1e01285728547 0x17e2184c0250bf9 0x942fd430d804a 0xc9601285748633) (w 0x273a193c0250bfd 0x9412a4329804a 0xcb60128a7884ab 0x1dfa199c025126d)) (q (w 0x943c6433d804a 0xd160128d6e8687 0x36921a4c0250f15 0x946b2436b804a) (w 0xe4e012864886ff 0x2aca1d6c02514f9 0x9455143c1804a 0xfae012878e87cb))) (q (q (w 0x24621b4c02506d1 0x9449043f9804a 0x103e0128b4487f7 0x369a209c025122d) (w 0x94368441f804a 0x10de012895e8847 0x30d222cc0251899 0x946da445b804a)) (q (w 0x118e012898688bb 0x1e22234c0250ac5 0x94579446f804a 0x11de0128d9a88e3) (w 0xf3223cc0250abd 0x9424b43cd804a 0x125e0128914891b 0x1ab224ec0250d19)))) (q (q (q (w 0x9453d44ad804a 0x12de0128ed88967 0x3c0a00ec0250039 0x9437244bf804a) (w 0xeee01283ba8997 0x20ea270c0250c05 0x942c744e5804a 0x126e012849a89d3)) (q (w 0x5208cc0250231 0x941de4015804a 0x13ae01286f6877b 0x10d227ac0251ba9) (w 0x942614435804a 0x13ee012899a8987 0x25aa28ec0250cd5 0x940be4537804a))) (q (q (w 0x150e0128eee82fb 0x26322a3c0250e15 0x9433f454f804a 0x157e01289ae8aa7) (w 0x28ca06fc02501bd 0x944954563804a 0x15ae01289c28ad3 0x284204bc025012d)) (q (w 0x944c0456d804a 0x15c601286728adf 0x692096c0250259 0x9406441a5804a) (w 0x37601280dc8193 0x83a0c4c0250311 0x9402f420f804a 0x9601280ba80bf)))))) (q (q (q (q (q (w 0x397a05dc93d1115 0x6d40d8457383a6 0x15de6f8855a8aeb 0x5f22c7c9b106d5) (w 0x9f45ef45b186ca 0x15ec6be427d8006 0x22cc45a85b38726 0x5420e85bc8b6f)) (q (w 0x221a00ac393149a 0x333220ec88907f6 0x17964098815138a 0xc5c5b3833b0985) (w 0xc622fcc0510cd2 0x218a2fdc3090e22 0x17f644488871bfe 0xa0a2ffc5330659))) (q (q (w 0x2192301c865063a 0x38ec196460f9bfe 0x18ee3ba8a068c2b 0x183e44d860f1139) (w 0x18f6445881b10f9 0xd94324c31d0665 0x192e44f87d510ee 0x12fa326c31d0a85)) (q (w 0x1d4c43b464f8272 0x21a440d88768cd7 0x31644e087508cdb 0x21c45b083e10842) (w 0x16ea338c8751756 0x29042e784211382 0x19c41ed84d913ea 0x104443a8393149a)))) (q (q (q (w 0x330a338c8711756 0xd2439e88731382 0x19ce434801310de 0x19ca33dc79d16b9) (w 0x21a424386f30e92 0x14f4433886f0ce2 0x120c43b867b0a76 0x14e443684fd0546)) (q (w 0x19c643885330fc2 0x27042108a090b75 0x21c45db83db16c2 0xe4c52688751756) (w 0x3944348bab0822 0x14cc27e88710ce2 0x19c63f0853910da 0x19c633883450e59))) (q (q (w 0x1e7c6798c7b0aa9 0x7240e688010f82 0x19c42aac1b5037a 0x19c63f0853910da) (w 0x1f8427e85550659 0xbc43245558ce2 0xcb443181cf0ce7 0x19c42aa886d0c9e)) (q (w 0x155600987e109fa 0x160c338c7150691 0x35c19f83968cf7 0x15540ae818d017e) (w 0x17fc2aa8cc909b2 0x2fe27e87c10386 0x332426c8dcf0989 0x155427e832d0a66))))) (q (q (q (q (w 0x35c0e3867281af 0x178443a40bf817e 0x72c32886430aba 0x243419683ff0a66) (w 0x2ddc5e08865038e 0x21c4433881f10de 0xd14396855509fa 0x1c64282837f0e4a)) (q (w 0x19ec1bf80f101d6 0x200427e8013096a 0xf3400940d790da 0x35c05f886d0f82) (w 0x219205fc801017e 0x70c0e387c116f6 0x13660e487e0867f 0x1f841e48e9b19c1))) (q (q (w 0x72440088650f3e 0x6d40e181d303a2 0x301c1e345e18f82 0x7343cf45ff9196) (w 0x20042f081b50bfe 0x19ce0e78865037a 0x7544008eed10c9 0x19cc3f085e1038a)) (q (w 0x1a0406788208cff 0x37cc675468d946e 0x21c4592868d0d27 0x3f40c186808d1b) (w 0x21c4592868d0352 0x44608881a88307 0x6ac050806119d5 0x60c5c5811114ba)))) (q (q (q (w 0x1864388b250076 0x21941e38e35180d 0x19fc3cf80611d82 0x6d42f086730fc2) (w 0x6d419f880080c3 0x6bc6798a5c8143 0x2002050c1b50142 0x73c0de88650bfe)) (q (w 0x2860da80a10fc2 0x44605084d90f81 0x344c6a986cf19c1 0x60c0e988648307) (w 0x44405087c100c2 0x18605087c117e6 0x186030867f0f3d 0xe4a050c24f1745))) (q (q (w 0x120c62c41118e7e 0x1e423141838826 0xb0c17480430353 0x14cc0c18990849f) (w 0x18420c1c5e7042e 0x375c0c142e9894a 0x85c4c885ad05d2 0x190c05c85490bce)) (q (w 0x1df415341838bce 0x18e2f382fb00c6 0xa9e43d81cf0fc5 0x70402fc20f00bd) (w 0x1f6c3f787e70fe6 0x17c2a841c1839e 0x223c41387e51136 0x17e75581c1112e))))))))) (q (q (q (q (q (q (q (q (w 0x3a64321817f035d 0x26c46f781b5183e 0x33cc105417f86d6 0x17c00941c19342) (w 0xa9c3218de30a66 0x10bc03180430382 0xe4c3828def036a 0x378c0bf836b1362)) (q (w 0x375c17d8c9b0ab2 0x179c0c180b9042e 0x18e2d682e880bf 0x85c0318b251a4d) (w 0x33c451540638bce 0x130c25a801282ff 0x1e8418e863f0c3e 0x35c42f3802303aa))) (q (q (w 0x18c74981b518ce 0x70605c818300be 0x16c0bf824f1135 0x85c2a68b2516ee) (w 0x7042b982330f46 0x179c05c805f00c6 0x82e30f860282ff 0x21ec0bf8645171a)) (q (w 0x35c42f380230382 0x2e402f806318ce 0x10cc592405f836a 0x104a0bfcd27042e) (w 0x17c0bf84830a66 0x120c209417f9a4e 0x83e1af86da8383 0x179c3218ae70575)))) (q (q (q (w 0xaee0bf818305f2 0xba66a68c371005 0x1dd43a5830b140d 0xd7c1b186950cbe) (w 0xbe438e82cc85f3 0xa242f788831046 0x276c39e805f0bce 0xb2c660430b8692)) (q (w 0x89c42a8227067f 0x132c38e8c7f0086 0xd2439e82890bde 0xbe41a588548867) (w 0x18640fc83150866 0x17bc185863f0c3e 0x1cf402f85e70512 0x18a2185c34913b6))) (q (q (w 0x85c11e8b0708ce 0x18cc6788944847b 0x85c02d88b50867 0x93c3d844a58bce) (w 0x12942f382cd0bd2 0x15ec321863f0c46 0x288c11e85e70616 0x96458a424f8306)) (q (w 0x1822166c89d1a46 0x168c166805b1716 0x15ec0f880430c1e 0x225443d889d0c86) (w 0x85c10a823d049e 0xd2439e8a230bce 0x60c15d8393149a 0xeb44dd88c0849f))))) (q (q (q (q (w 0x10cc45942cd919a 0x18fc29982cd00b6 0x8f412788e50c86 0x288c0c185e7042e) (w 0x226c1d1848c842f 0xbe2127ce4f0fe6 0x9644648a3118a2 0x296c1c5813903ee)) (q (w 0xa242f783a309ca 0x1b9c18e8a2300be 0x276c39e80510cd2 0xaec10b824f0692) (w 0x18fa02fc18302fe 0x138412c8a310416 0x179c02f88950272 0x85c51181830576))) (q (q (w 0x187c11e870280bf 0x93c02f85e70c7e 0x85c18e834913b6 0x60c15d817f1446) (w 0x1c6038889480bf 0x189a02fc05f0045 0x154a09cc8911b7e 0xe4c20987630a66)) (q (w 0x60e1798c9a82ff 0x82e1ab8d7706a9 0x218c43685471001 0x8f64558c66842f) (w 0x2a2127c0db0cf5 0x37ba054c2fb00ca 0xcc09442bb8172 0xddc00542cd907e)))) (q (q (q (w 0x71400742fb86e2 0xeb617f83c28617 0x397401d81b5014d 0x33a4642443398ce) (w 0x15340e384330602 0x319c72e803b0152 0xf845b181b50576 0x15342a580b918ce)) (q (w 0x2a41eb43018576 0x319c72e8b630076 0x153418083e1036a 0x267405c82bb0a96) (w 0xf1c316884a8153 0xaee05481b50792 0x263c7588e511905 0x1ffc63c823d036a))) (q (q (w 0x2bd461b4301836a 0x75a252c2270867 0x1a3c6f582590126 0x201c2be87370b9a) (w 0x24e2bc85b50ff6 0x24c0df8e331011 0x169428d85790842 0x181c25f84b51bca)) (q (w 0x5cc1d885331006 0xaa440687fb101e 0x1c6438380511312 0xd244ed837f0e4a) (w 0xaec0118301005e 0x13d2049c54900c2 0x50c25941bf84a6 0x70c3e587c3096a)))))) (q (q (q (q (q (w 0x152472e8607005e 0x75e29981951c32 0xccc09580db0359 0x1f0c18e87cb097e) (w 0x1a44689806106ba 0x6d43dc87cf0466 0x19ec18e888084a7 0x19ec40642bb8666)) (q (w 0x39c1ae810d1a26 0x140c15d44d980c2 0xbc03080e709b2 0x75c2a4860704a6) (w 0x43433d42bb8a66 0x7b40708d3d12e6 0x94c73080610c0e 0x14cc0eb85490c0e))) (q (q (w 0x6d46b840e18576 0x38607082bb1cba 0x43611981d31a19 0xd7419941d381c2) (w 0x1840da81d7878e 0xbc07387e3063a 0x38403081c90c0e 0xdcc6a0425383a6)) (q (w 0x94c6a983c705fa 0x38470d81b51196 0x3860708af703a6 0x375c1bd8d171bad) (w 0xb3c15b41d381c2 0x66c4928659043e 0xebc14882b484a7 0x186215dc387066e)))) (q (q (q (w 0x96c17ec57d1ac6 0x1b7415d838b0846 0x89c112865b0e6e 0xd6c09f81990276) (w 0x262418e81bf0666 0x276c02886690d8a 0x30f430c42bb8692 0x1cdc19b833b186e)) (q (w 0x96c130865b04a6 0x65c2a1848d09c2 0x276c15d80ef01d2 0x1441a489890d8a) (w 0x1fc40214197863a 0x1f9c3f187f7032e 0xec40de87db0fde 0x65e0da8bc300c2))) (q (q (w 0x74c6f7837116fd 0x2fe4641425381c2 0x37bc0cb8bf504a6 0x74c07081b50152) (w 0x65e679882881c3 0x13f4030848307f1 0x2cfc257872683a7 0x219c4378873129a)) (q (w 0x15540b984fd090e 0x21c40098b77089e 0x21b45e9878084a7 0x21c400981d30822) (w 0xd2438a825310d2 0x18427e832d07f2 0xaee288864684c3 0x104625784d7081d))))) (q (q (q (q (w 0x1c9c37984b50215 0x124413089c10822 0x15540b9886710de 0x1841fc832d089e) (w 0x4c1a489db09fa 0x1c9c20383e68217 0x2d7415d89c10822 0x21a4439810b10ee)) (q (w 0x219c437801304a6 0x74c2aa817310e2 0x1841fc832d089e 0xd2439e871509fa) (w 0x18440d866a8217 0x7646b841d389fa 0x1534321846101ae 0xf741ec850f0aaa))) (q (q (w 0xcec31042538216 0x51430d841f04c3 0x1ec4a342bb8642 0x19e415d80f70ca2) (w 0xffc37989990eee 0x12d43c08535003e 0x1c541fc832d0cf6 0xdfc333834913b6)) (q (w 0x1d3c0e9886881ef 0x218c07b886d03a7 0x4c287810704a6 0x219c40f886f09fa) (w 0x111c1ee83d900c2 0x143a07bc10b1092 0x94e08583dd07b2 0x120c0858a6901ad)))) (q (q (q (w 0x21a427e806107f2 0x18427e83f90916 0x155412981e50f3e 0x74c08540bf817e) (w 0x26643008f0881af 0x50c1ff801f01d6 0x141433d85470a6a 0x1c544d880d710da)) (q (w 0xcb41a4836b07f2 0x207c43784fd0026 0x42c223806110ce 0x2fe05f88631002) (w 0x19b206bc0f701a6 0x14e432740f780c2 0x42e3db87cb0f86 0x306a0e9c50114fd))) (q (q (w 0x25c43f041e582c6 0x12fc2998c970a72 0x21fc31e425386d6 0x25cc25a85a48577) (w 0x5840b2882487bb 0x1254170830882cb 0x101e03a832887cf 0x1046445809f10f5)) (q (w 0x1caa223c49906fd 0x70c3e1430b8616 0x71420344619006 0xd7454544078f5e) (w 0x132429186408933 0x252062c0c50e76 0x1e7c43687e10a72 0x31424044c990ee))))))) (q (q (q (q (q (q (w 0xf8c2238012818b 0x31625580db018a 0x382226cc1d91a21 0x184113835b063a) (w 0xdfc33384071c6e 0x129a203c34912ca 0x204c4008803044e 0x101e1a48965080e)) (q (w 0x45a1d6c3770759 0x304208bc50b133a 0x9ce22d805104e6 0x26421f0c99d07c1) (w 0x267400644f5933a 0x2e4ce800a801b 0x1bea003c99d000d 0x26745db450f933a))) (q (q (w 0x15364ce8b8a8a97 0x2c922a9c99d16ed 0x267460b4555933a 0x16b64ce8a408ae7) (w 0x31da2f0c99d1815 0x267450e45e7933a 0x17fe4ce8c9e8bd3 0x3472300c99d18f9)) (q (w 0x26746a24603933a 0x18464ce8f048c13 0x346a30dc99d1e29 0x267451f4627933a) (w 0x18ce4ce8df88c5b 0x9da322c99d124d 0x26743144277933a 0x191e4ce8d288c53)))) (q (q (q (w 0x2ea2335c99d10ad 0x26744a2466d933a 0x19e64ce8cfc8ce7 0x30a332c99d0cc9) (w 0x267464d40c3933a 0x60e4ce81828cff 0xbea166c99d0599 0xe9414942fb933a)) (q (w 0x4dc09a84230ca2 0x87c112864d063a 0xa4e17983c8826f 0x133405a8adf0981) (w 0x20c1f4849b088e 0xe9619483e5008e 0x1ee440580f909d1 0x8c48e8bc10983))) (q (q (w 0xbc40144cd901a 0x1a3601c89e889d3 0x2652347c34f0995 0x34642d64691851a) (w 0x18741a889388b5b 0x1c5439e89db0b42 0xf4c1ea83cf0692 0x152a1e7c8a70046)) (q (w 0xf3c43343d38a82 0x1f40a081a0879f 0x16d4521811887ab 0x14bc5f1816c8d33) (w 0x62e0c58d4682db 0x190a34dca450655 0x1fac27b46a38a4e 0xb4c1658b268d4f))))) (q (q (q (q (w 0x14e475146a9852a 0x72355c32d07f2 0xadc0fa868f10de 0x25ec0288469010e) (w 0x1942347c3cf0726 0x1fe1e7808500fe 0xf3c0d18da1033d 0x4f400d83f2810b)) (q (w 0xf942238501008e 0xf3c25a867b0652 0x3bc4da835687e7 0x16ec1478c710dfe) (w 0x15ec30985190232 0x1cf44b2836b14c2 0xf3c09e81410692 0x184e4f08b4c86af))) (q (q (w 0x7d40fd8dd91071 0x1abe71388c08d5b 0x91235ac5030545 0x100406e424583d6) (w 0x15961e785650396 0x205a35dca1f113d 0x5f235ec7f7037a 0x3b7a35fc89f0176)) (q (w 0xc5c145823f1bb6 0x11c435f81910cce 0x21041bf83e5083e 0x1fdc445881711ba) (w 0xf3c44f81bb0176 0x1af43bd88c48177 0x205c095837f0cce 0x64643b815702c2)))) (q (q (q (w 0xfe20ddce6b18d5 0xd6a20fc43508da 0x15c43d9446d9d7e 0x1f541e282f11bba) (w 0x358c115865a88e3 0xf3c0798ad506b6 0x216c07983288d7b 0x140218ca3102e)) (q (w 0x23140c8800910ee 0x2f5c3fb889f039e 0x1b064f18e6b005e 0x15ca05dcc6b0175) (w 0x117c30e45238a46 0x23ac255836b13f6 0x117e01181910cf2 0x1b0e12c845911cd))) (q (q (w 0x222c297839d0842 0x23ac29180cb063a 0x117c01181910cf2 0x644735839d90ee) (w 0x1fdc09b816a88bf 0xc7432681bb08be 0x10c1a4896510ee 0x23ac01188dd1082)) (q (w 0x222c0c8839d125e 0x87407f416b879e 0x6cc06d80ff942a 0x6441ce892f0012) (w 0x8c445831d02d6 0xf0412c8bde8377 0x117c635888b063a 0x5ac01180050376)))))) (q (q (q (q (q (w 0x1b0c1cc416b90ee 0x1084011892f11d6 0x6441ce816b0a62 0x5ac06586c082d7) (w 0x6441cb81910012 0xe766ee85708377 0x252a1e0c57b11d5 0x70c43b806d083e)) (q (w 0x22dc3ea8ddd01c6 0x104a22fc8c5102e 0x8b424283e91676 0x196c32e869f081a) (w 0xca409f8083083e 0xdfc383846907ca 0x2a2c44f4523879e 0x1fdc11d8523038e))) (q (q (w 0x25941ae855706b6 0xdfc1a483330cce 0x22dc46e88410156 0x222c18e816b08be) (w 0x231407980230376 0x359a055c877102e 0x6ec35f80cf03b2 0x64405580fb1dee)) (q (w 0xfe46de832488bf 0x210464a8b0905ae 0x1fdc1e787b311ba 0xd8c0d681d903be) (w 0x231477b889f06be 0x1cb40b58ab108be 0x3ec0dd888b068a 0xc9643b81910156)))) (q (q (q (w 0x117e32580691189 0xccc325835d08e1 0x22dc0c881ad01b6 0x21dc18e832502d6) (w 0x2ac01181bb1116 0x5ac1ce88b688e3 0x5ae3d983250faa 0x6cc0f180db0c95)) (q (w 0x222c0c8847102d6 0x2ac19280230376 0x6b406d846c873b 0x2594055819103c6) (w 0x222c43b831d0692 0xe7402180230376 0x222c192845f02d6 0x24cc055c0230376))) (q (q (w 0x8a0b5cbdb029a 0x4ac46888c5097e 0x5ae0b58bdb0156 0x6464998e29060d) (w 0xc1e1ad831d0045 0x1b1443b8ebf06b1 0x37740c8432580a2 0x117e33d8022873b)) (q (w 0x23444628ddd00d2 0x348a034c16b0156 0x27e20b5c427163e 0xf3c000446d879e) (w 0x11c61e7865a8003 0x1582325c3cf0cb9 0xf3c3934561879e 0x19761e786ee8cb7))))) (q (q (q (q (w 0x266235fc3cf0de5 0xf3c37a46c1879e 0x1a5e1e786968d87 0x1952328c3cf0ca1) (w 0xf3c59e4655879e 0x10c61e784308d93 0x2df2365c3cf16e9 0xf3c59746d1879e)) (q (w 0x1b561e78c708da7 0x34c236bc3cf184d 0xf3c6a746e5879e 0x1bb61e78aa48dd7) (w 0x244a377c3cf1249 0xf3c39046f3879e 0x175e1e785d68deb 0x52a37bc3cf1b85))) (q (q (w 0xf3c6c7414b879e 0x1bf61e78dea8df7 0x72330c3cf0cc1 0xf3c76a401d879e) (w 0xeee1e783ba8dff 0x195a331c3cf0cc5 0xf3c2844657879e 0x10361e7840c8a13)) (q (w 0x22a1dec3cf0779 0xf3c2a7408b879e 0x158e1e785628a9f 0x15b204bc3cf012d) (w 0xf3c191456d879e 0x3261e780c88647 0x72a0bac3cf02e9 0xf3c02b41cb879e)))) (q (q (q (w 0x4de1e7813680af 0x1aca1d2c3cf0749 0x65409343cf82e6 0x1ace6fa8154824f) (w 0xef2381c79117ad 0xc842a141bd837a 0x1c261c382b4877b 0x26240d0870b877e)) (q (w 0x45402886670dce 0x21ec24688648e23 0x31542a6847a8e27 0x10ec00186528e3b) (w 0x194e18f835a8877 0x2cec28084ff0cb5 0xe4c3828413121a 0x1b5232dc3450e5a))) (q (q (w 0x44467d471f851e 0x1b2459d840c8223 0x1faa364c0ed09e2 0xc62390c3ff089e) (w 0xd1422d87610b2e 0xfa45a386fa8e4f 0x10ac49d46fb860a 0xe2c026838c8e57)) (q (w 0x1cfc4ed82f88e5f 0xd24265857b0742 0x23744758d9f0726 0x1dec022473b9082) (w 0x1b62bf806d0e83 0x1d1e3d781d10fa1 0x30723a4c6510cb1 0x1c6c60e4751996a)))))))) (q (q (q (q (q (q (w 0x15d23a9cd111282 0x34444a0800f01f6 0x3e6eb8c67036a 0x200a2bac94113e1) (w 0xe2a3acc87b038e 0x25943348d3d076a 0x1d6e18e834900a2 0x1ada3b1c0c90b65)) (q (w 0x159c25f46b78a32 0x66c0cc85830ed3 0x140427f8a7e8337 0xfac25a80730686) (w 0x1c9438c866707d2 0x8741fd407386fe 0xfa44e8837e8687 0x1dbe4e488768ed7))) (q (q (w 0x39419b84090b51 0x1b8439683bf053e 0x11cc22584128813 0x16a61bf8707090a) (w 0x1df644a814310f5 0x6c20086510395 0x4f428b88f508e6 0x1a042aa477f87aa)) (q (w 0x1a066fe88028aab 0xc7461b810906b5 0x1c5e38b80428213 0x38c20ebc31d03ad) (w 0x2c18547819446 0x344c4ff430b800e 0x1e2650a80428f07 0x10a3c5c64508f9)))) (q (q (q (w 0xed4324478d9a66 0x8ec3454649891a 0x1e4609584e08f1f 0x10a3c9c65f0d85) (w 0xbd40214247848e 0x1c2c02386d68f3b 0x26241a286e108b6 0x3ec74f47a380a2)) (q (w 0x5343b947a7835a 0x53e67987a7029e 0x26b412d834b0715 0xed41dd807f0cb2) (w 0x26241dc836306be 0x73c0a787f480ff 0x22747478e991d2a 0x33b446d414f836a))) (q (q (w 0x1960a78bf500ca 0x46c08f80330e39 0x379c082411b99ee 0x41671682cd0246) (w 0x153408d87851169 0x64c299810509fa 0xc0c06888eb1cce 0x6d471683c311b6)) (q (w 0x346032814f17ea 0x4162a6811d0dd1 0x3441b88e3511b5 0x1552068c14f17ea) (w 0xdc446d82f7020a 0x13f422f410597ea 0x233c07981050246 0x5340ab80c1102a))))) (q (q (q (q (w 0x3440678bff1cce 0x21d430381b500ca 0x117c4674065829e 0x6d40e188150ece) (w 0x391c303887501ce 0x2052032c0650fa6 0x1943d881c51a26 0x7443e9837b029e)) (q (w 0x1960a780650f62 0x2fe417d8aab11b5 0x2dec3e940c197ee 0x53c03287f50392) (w 0x7840604065836a 0x1dcc07d81b08183 0x3060f08cf30182 0x21d45fb805f11b5))) (q (q (w 0x23ac068c1e1075a 0x1ec403283f9092a 0x165c1ad41058182 0x187c18e88e50c32) (w 0xc9c2d186390046 0x13bc1bd8b890586 0x41427e81e110ea 0x1ec406888eb092a)) (q (w 0x27ec1a287610182 0x230c02886c506d6 0x47606281b08237 0x47e26185a31765) (w 0x8c161831d064e 0x23ac24a837b1712 0x4143b084fd01a2 0x78443a811b068a)))) (q (q (q (w 0x2222060c0c10f62 0x2222060c0c1005e 0x3cc032802f093a 0x30440a88751186) (w 0x1941f240d1919e 0x30440a88c301e6 0x2e42f6410590ea 0x63c32182a508ca)) (q (w 0x4ac09887f503ce 0x22240608815020a 0xd6c1d3878e820b 0x25bc4b28a5b00ce) (w 0x155c78386850d0e 0x4142a487f50262 0xec403288d9107a 0x205446180f3020e))) (q (q (w 0x222418e80d10182 0x914021406790ea 0x19e01780668183 0x8a068c12b09d5) (w 0x20c369406780ce 0x41e40d8e00820b 0x1c642418bd309f1 0x21d4032837f07f2)) (q (w 0x19c72388c30fa6 0x48e12d85d68237 0x19c0328e47020d 0xf92033c11b116a) (w 0x6c1fd4107827a 0x13c08c411b8032 0x8fc772414f809a 0x63e137804282af)))))) (q (q (q (q (w 0x10a0c9c3e90d5d 0x12fc44a41cf8d62 0xfac43941d18efa 0xca2137c86910da) (w 0xe841df42a5883e 0xbde5eb8042859b 0x6c023844f0d4d 0xca4196871907fe)) (q (w 0xfe41bf843507ca 0xbee33d88331192 0xfe4457882b0e41 0x11c00d82a5065a) (w 0x1c6427b83e50652 0x18a2152c43506fe 0xfac406434b8a16 0xdc640588131012))) (q (q (w 0xeb61528d3b0869 0x1c5433d8e4d1159 0x9be137834901ce 0x1daa1dfc5af0085) (w 0x1fb403e81a1009e 0x1c1459d848710ba 0xfe407889290e2a 0x1441a48393065a)) (q (w 0x10a027c3e90936 0x11c434f43c3996e 0x12d4440422d845a 0x2f840d043eb863a) (w 0x1c94333846f1e12 0xecc12843ff86fe 0x374a20fcd3d04a3 0x3cc253437586ea)))) (q (q (q (w 0xfa459d8430886b 0x1eba218cb010912 0x318a22fc8731abe 0x148a232c79f00ee) (w 0x10d434482230f56 0x1ab422f846501e6 0x199c38386c50e7a 0xdfc02883490276)) (q (w 0x14041e8445f8a3a 0xfa4580848909fe 0x21f4441863d11ee 0x2521e8c88b110e) (w 0x1196328808b0396 0x3cc40f804f10d1 0xfca243c0f310de 0x204c41c88cd11f2))) (w 0x22cc40d88e687e7 0x94f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1805962143481282566),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,864775250758606864),(9,86),(10,8043298389475321307178),(14,8782530966035846037480816169443342),(16,59485062437019639940397353020015870024),(17,114),(18,106393515609144219029667872),(20,1058448728514551943),(23,1581243),(24,16108044469),(27,70125667467950870095929479),(28,6899870500373311791134),(31,1288059732145463322),(32,1085481873298555055),(33,1425454),(34,1523798),(39,2332732150294427396269865938714655),(40,432),(41,1085496717980688559),(42,19647221536770239666315286),(43,2028461336663004930983957629059078),(45,16175005774),(47,16174653495),(48,442401),(49,132502762266769),(50,15704342561),(51,15705055338),(52,131952066846832),(53,62871669612204502599942280),(54,72543592795024994880192543),(56,8043645193032022056987),(57,2332732150294538076734308196016134),(59,927820691699654671),(63,4828538746751685027472768763911684393686802450),(66,1002817873374779577945752330262),(69,193132550029904561722414415878),(73,8154330162179659276318),(74,1585329197415661585),(75,15052993574142812094489),(76,14698496157),(77,129205569708205),(79,508942495779250208),(80,833264898989719606),(81,7505387883296789250697935456788507),(82,594274090083935937877033230476),(84,132505983500321),(85,131956093378672),(92,1974465),(93,594269254159224484082668666898),(94,15705055413),(95,119307615756342),(96,106113140924462),(97,12953411744),(98,14161666199),(100,19109863487005265641663488428377161762),(102,1085486271345197214),(104,8080070268882895724566),(105,11745353782),(106,391843406298734618),(107,14563565622),(108,134700644655253),(110,481935193277063238),(111,292759817054060569),(112,995382389537398817),(114,1585329197147611168),(123,131955220480054),(124,10604445719),(127,70729023424457031457062934),(128,109411608748178),(129,1657386792527913033),(130,123615579906890551015989263),(131,409845160357314579),(132,93695994037013331371630617),(133,65893320060437822446428184),(134,105563586494497),(135,126034759864846843623465015),(136,517972787999858726),(137,106115020218513),(138,3506368),(139,1085496717980836020),(140,58830449360938),(141,517972787932028935),(142,116012369576095),(143,7969822165402928169010),(144,7969808679346279465096),(145,269902968529905427266192924715),(146,129204428857517),(147,981886983817388059),(150,409868250168680467),(153,120960105144491),(155,2332742053813671624023010051375133),(156,70730204155719030103605295),(165,222846737750257574251306500102),(167,58830448975883),(170,7084391984306607669281),(171,1360118426701742121),(172,66498004470788910746787873),(173,100949475293838794884833294),(178,8080511661237051899962),(181,901329760518984575620118863948),(182,66499000662538279307149450),(183,5570617367),(186,9774940824157369249809953751065154881345405730826),(187,83567246057496),(189,108816532138533191453835302),(190,35738154893344),(191,869295890736218144),(192,1080993117883719824),(193,132506923311279),(194,112443752332747846248202290),(195,770202957992124550),(196,2089335804690251615226250368565254),(197,7600770183187707256847),(199,102815948431406),(200,106394327545113238834118744),(201,684596077466869831),(203,58034306095248657091739712),(205,103367400738063144695619599),(207,1288047087694594070),(208,1288047087694594062),(209,1288047087694561294),(210,50033148305437),(211,355810211233259546),(212,3800385093794521276433),(219,10551929455767118389273),(220,788225052746457119),(221,1080984319642722416),(222,3689758674745876013085),(223,34758794277445106609111062),(224,14026506272),(229,1747451637243011144),(231,129205167005742),(232,539799892430474062016878739487),(233,16617195866965004942089304557700136966),(235,7121163851618144673814),(242,102816082550923),(246,7084234319280275202071),(248,132503701938349),(254,12765664863547799822362),(255,94018043199622),(256,842257802512646278),(257,124804368777350),(259,14905419600110310195234),(260,72542633523834856305410182),(261,767611684168065468537604784168),(262,70730204155719026278400026),(263,16616668454981902090252497059898998812),(264,6644457523),(265,86446239720617418101612566),(267,8043618172533098151950),(268,129208187003033),(269,194621209362531),(278,252553672137058329290067755014),(279,411078048925822023393198867443441444667426),(280,1558295503815794717),(281,105563317084184),(282,11275657350),(286,99516406693921),(290,106114617385105),(291,58035080966592741018812449),(293,11806425149670160793647),(294,62129386946608),(295,680106771759169623),(296,52174531574135881825906638357912756270),(297,6862891420189849215002),(298,3247018814125625311254),(299,856725237389638826925274611738),(304,204517015191613),(308,10994520702001000833034),(309,10994736874783114616842),(310,10994736881380184383498),(311,8043708220888427716633),(312,132502896582791),(313,927820691297132586),(315,132503299301529),(316,842269349062525062),(318,15772016779),(319,3691241495),(320,8707921672960638042284),(321,1053947873706115122),(322,1053937981860438154),(323,1053944578930204810),(329,132504104591520),(332,13651694059682874056754),(334,70729835076710823032340616),(335,1441187618644951072),(336,10671570977),(337,193519952724000),(338,7600454922966447415318),(339,864793393505976353),(349,8855364999168605503520),(355,100953386305342292135370766),(358,11806208973588706730016),(365,8634071641874446803144),(367,1053962173465280683),(369,2271877482961575959455378239143952),(372,767579045237236939775961128998),(375,8634058125027646464134),(379,129205166882862),(380,4126125165187520389393436947090803875570352162),(381,65890700316498841330507798),(382,67133519155187911042231414372339908647),(384,869281592588378142),(386,103367400792108542871592982),(387,1396148323769171990),(388,1657386792527724592),(389,54408008319311277563445281),(390,1657386792527921232),(396,1657386792527921200),(401,143617366974359995321851920390),(402,1080925486978555926),(403,1657386792259289136),(404,17594266599438),(405,12081062034),(406,6174736416),(409,30790016974870),(414,396364600662482975),(415,3991985854153201052113576856492454261295464482),(417,752164366870962246),(418,413),(420,420),(421,1085496717980852302),(422,132505983983792),(425,1085495067438227601),(427,10688513161489111981268767336894274006150851846171),(436,11806208973589042167833),(437,416),(440,8043708244529739661342),(442,7969808679346547925142),(446,747788327911460538984306098190),(447,428),(455,1414190210337841178),(457,424),(462,12987588811659330912368),(466,2312449737668424247267662166745110),(470,7600770175493810159638),(477,71946493673768975580257750110984880142),(478,4243233054552072863763),(479,132505111175214),(480,8855491060922825105507),(481,1058470170803527726),(486,50033617788953),(487,981886975428763675),(488,58492806733617403465048020852658356256),(489,120410819100872),(490,10551947481160811274251),(491,132502695165982),(494,6937123884340047380452213776637977),(495,1794261),(496,14228750536),(498,17594266632214),(499,1657386792527601681),(501,65893319875754501448589363),(504,12027664488512367419398),(505,65892286858094620319531040),(506,827042477460455760500823244872),(507,1058466322848080019),(508,5906235424),(509,517972787932479526),(511,156547502900490542402913964823707813822470),(515,65893320069440623654330390),(516,68457533955206618866512324429724532768),(517,15839404232),(518,1837523629521952844),(519,63779392733266),(520,72542633564303475236790304),(521,6174670880),(523,1099006964422500490),(525,4169432583401338306577),(526,8633913959253377761318),(527,427446162770274953533887961668028731867158),(529,481918149437308975),(530,129207314809039),(532,134156526633132),(535,8892118861434395500689),(536,32156849903345165088026223914452236448469449179167),(537,93698872183985379184402470),(538,93695994163116321102151711),(539,50033148035101),(541,14698537099),(542,15772278923),(543,1058470171944280203),(544,995415378242396298),(547,47834259308566),(548,1630361895557537869),(553,1855545174051389472),(554,13893214406),(556,517972787932512298),(557,26391433527334),(558,3394610784961363705887),(559,510074821758225793464175689759),(560,837756402310529057),(561,463901001410535438),(562,32154296149511649499722228245633590960677097390086),(564,355810211233259542),(566,264949393471234821048244518918),(567,50032946708506),(568,1823976541990764550),(569,1504246261309063182),(570,1504246261309030414),(571,391856603189739542),(572,34760565381070958293868591),(579,510066056603316237629491765271),(582,517946946456313882),(587,292764765259038737),(588,106113409425465),(589,463919145969901590),(590,409860003831472150),(593,864774697177841687),(594,767581160931208250468149420079),(595,1080977167112405024),(598,463901001343385614),(601,50583642456090),(603,1585317101915709472),(606,12470404365078758055954),(607,517964540790104090),(608,47758178202940250400227358),(609,63779392602162),(611,199018785882147),(612,106394327545113238296772640),(613,35737886392352),(614,594277112435306396755939295262),(615,12550791307),(620,87421711753355),(621,8634062628074497917066),(622,3408064),(624,517946396431958042),(625,1585373175330578449),(626,11806208973589243494429),(628,106113475756062),(629,8080367507011749019670),(634,14832853192),(636,1540278906014588953),(637,8043708243432174190624),(642,103371201069098900751310918),(644,30226429398166602210934808),(647,129757070590152),(653,1558296054712647754),(654,7600707124545580163098),(655,1558296054712582170),(656,1558295504352788506),(657,136127403725285994049282505562781470867474),(658,8080606254972510920768),(660,71032029719193326229643328),(667,8855220860884947009568),(673,481917599077490714),(675,409860003831472142),(677,14765621448),(679,8276094658303894024842268803063837),(680,1558295504352665629),(681,14564294809),(684,1085497266461343889),(685,12765628834750780792858),(686,12765628834200420605963),(687,3800385095994014294027),(688,1012721393541430119660534218762),(689,30225543778783187941187601),(690,117269752556261899925921871),(692,481918149437284378),(693,8855220860884946976800),(694,1072086299564918101250582765585),(695,13577312604387119996975),(696,48383813427217),(697,120410416431258),(698,475417337985142375432093515840),(699,7018253522754801600073995938955290),(702,194620672491619),(703,8855419042361449373723),(704,130307833077937),(705,12618090910408166268950),(710,7600923335263932358715),(711,347),(712,1053962173465092266),(713,129205166882955),(722,1540278906819895321),(724,43435876941838),(725,1621357445551554600),(726,1058466323049865418),(728,292766964819165209),(729,517973337956999210),(731,8634004031248475471914),(741,1062978719843696715),(748,1639371844329504812),(750,981868287690530839),(751,1085496717980688557),(752,120410617741466),(754,896339316432751875460639875102),(755,869293696008708231),(756,132505379938511),(757,12550774954),(758,1080994218401956012),(764,4243233067197262110767),(765,7464206541237453734074509424951330),(766,108207494769468566795665455),(767,106115288629383),(768,810744701695393960),(769,106114953126063),(771,704545),(772,98967590625448),(773,11142342363015744405542),(775,108207494796490164559937583),(776,1085497267266920593),(777,1085496717980942542),(778,8043618171435868438560),(779,24832065637),(781,101716369694873),(784,204517015191604),(787,98967791960232),(788,132506923401294),(790,121510599196879),(792,16376537323),(793,98967926169768),(794,11409866798),(795,846853145309220564801958363154),(797,14759061654058264068146),(798,8855364999164310536224),(802,116562259992721),(803,98967590600871),(804,34759015656392787813941270),(805,1841990940500246534),(806,4243233054552609906714),(807,4243165518152532975645),(808,1751918947952836614),(809,11437499269896189689875),(810,1769933346462318598),(811,2028436574538595664740951072702495),(812,14315123789751604543522),(813,16617175579601525328585055278362517532),(814,1787984033285242952),(815,15089887040847405711394),(816,34155844162791320274092061),(817,1115125743146102711470055765401584230054576134),(818,8670987648569691291822),(819,3514655),(820,3547451),(821,106114348982425),(822,132505379864733),(824,343),(825,1085495068377948360),(826,6288294709540321106910483858055195),(827,1053944575104409658),(828,129207314800794),(829,517963990832963606),(830,3186971),(831,16175161520),(832,837756402578964513),(833,132506923434153),(837,247607352773352924822072737816),(838,6899870500367943082014),(839,2914878324013321682975),(840,2150183024433192946639856491315210),(841,5866771764703908732982),(842,14794739135668052885538),(843,1769969634775760968),(844,7084067697090454093866),(845,14765416594),(846,10884029392041627942946),(848,3186987),(849,129757070581915),(852,32946032782360415232712738),(853,8855419053354955046941),(854,196818420490275),(855,10201383001),(857,864793943195303969),(858,1585314902959194137),(859,111832242766699426004688923),(861,1080969474289303585),(862,421969577030705656456758333513648002187274),(863,1824012830304206920),(864,1747451636638908488),(865,1837523629186318408),(866,3547447),(868,55497297295264351977437296352259489815),(869,55497419007053436558229603100800909382),(871,14765465781),(872,14942272545964605792262),(873,15089702383366206349318),(874,17531121683048928624328710),(875,255045873156951779398740230154),(877,247606446115881701997610811420),(879,80273610948709),(881,12322780866295170981919),(882,15089589791726120427526),(883,3547457),(885,411077715827796721407849408258558233034758),(886,14942074387581001416719),(887,14351814606019314769930),(888,13651644576718465384498),(889,247605841542286926641138581510),(890,14351832620417824284678),(891,1837523629790265373),(893,3813583975953095399874167421898407295639011343),(894,14942272559708702466054),(895,1837523629521862681),(896,916146359274931756155043266610),(897,8670866033785418539146),(898,3481935),(899,3514703),(900,91276150149420264703877134),(901,6491118808599484406086204083363854),(904,475388622307086762605864542222),(905,7084387457061372788762),(906,3449175),(907,869295893890867246),(908,3514711),(909,10738720915),(911,32945368614000418885812230),(913,132506923425997),(914,3514715),(915,34156139364758386114945066),(917,13355924648407215857675),(919,1414163272303001611),(920,3285353),(921,8634058125025498710151),(922,80273610948710),(925,39881586242154793436902133908132724768),(926,3449191),(927,3481959),(928,10552375309931271938074),(930,13651644576717525745714),(931,83572548223009),(932,247603725516224686323537100806),(934,35738154893343),(935,14698537165),(936,6457112614907715666058),(937,788217906391654553),(938,1080994218401956027),(940,864793393640194081),(941,34759015656392788417978390),(943,1080944184179867760),(945,2332742054721878693805620354924578),(946,842260551895662620),(947,120407261962397),(948,4243161013453393764378),(950,102815008768147),(951,1080966172868739123),(953,1053922586415644778),(957,10551929453568162258970),(958,8043645209524696244251),(959,3724613747799608054975243769990684050920300571),(960,1085496715296227500),(961,58337459959421291421966471),(963,72544183090809514660061227),(964,1053944578527281198),(965,116562125734033),(966,132502560841774),(968,698121168120897578),(969,247613398103517349159771635746),(973,105555331112985),(974,132503030603822),(977,1148624501472269723853804686489857121245683730),(982,810742502202146832),(991,11806425149670160719904),(1007,14564319433),(1014,2332724718724998253256490438705158),(1022,1053947870619107366),(1032,12322906976431257542670),(1037,62128313196576),(1040,80273610948662),(1042,837749804301860922),(1044,864771402066083904),(1046,927821796849270862),(1048,7600923336362504347690),(1050,981883686357368922),(1057,1053945129088696492),(1059,87421510426759),(1062,1067481769178652810),(1063,14698373277),(1064,986375740105891990),(1068,12323339334091656585295),(1069,8855364983772758269967),(1087,102264782659642),(1090,837768498281513018),(1100,96217670443142),(1105,120410080493714),(1106,65889888668765151050661916),(1112,1612398074985766950),(1118,916146359275120907338318757918),(1119,1080977167783485511),(1125,106114483216529),(1131,98967590600806),(1133,1053941280395296874),(1144,1639370194860736556),(1145,1080969473349263407),(1147,12322934004626561294410),(1148,86868264411159),(1149,13893189833),(1150,11142342353119804121105),(1151,93465401024551),(1157,1085496716705669265),(1159,981886980193509403),(1160,35737819283481),(1165,131951059845201),(1166,1080950781651853342),(1169,1058466873409683663),(1172,3547423),(1174,11142297321521979711530),(1176,11806425149669892284448),(1177,1080983767806247005),(1178,1085496717980688523),(1184,87971601784967),(1188,11142315338119512449038),(1191,1080977173152145472),(1193,7490080713748104462364),(1194,132506923581642),(1196,1080966170586767418),(1197,3514721),(1198,55497419007054343473973257905663180870),(1202,3449143),(1204,12618500774807896514642),(1207,3416379),(1209,8043645190834743615543),(1210,6862904954082770862138),(1211,120959232483488),(1212,120410416455834),(1213,3481903),(1214,981886976972283931),(1215,13651671607113128214578),(1220,3547439),(1223,106114617548960),(1231,720663362091032723),(1233,120409073901718),(1235,842260551895662682),(1237,132504104665263),(1238,64473683330876377718920003313610309666),(1240,3416411),(1241,11437373171306787553299),(1242,1612345298024603689),(1244,132504104575136),(1245,981847947531182163),(1246,837755299443515453),(1248,128650578780214),(1250,8633787858466026315806),(1253,91277847448039477437923375),(1254,837756402579324955),(1257,1080983221473689744),(1259,14905446625006609326090),(1260,203417369329699),(1261,3449203),(1263,132502963200105),(1265,8634062630277010899082),(1266,120409409323041),(1267,119852807610407),(1269,13893156945),(1270,102816753819802),(1271,1010267275124060900622499700743),(1275,29922832695026112912244742),(1277,3416435),(1278,11142315338119445266446),(1280,10201784459),(1283,13726043985930529177650),(1285,87421510418571),(1286,114363102060679),(1287,104576326557677776622018591),(1290,1053944579131490442),(1291,13355960682153647882282),(1292,11745443991),(1293,6272604610430912225310),(1296,13208332681418425950255),(1297,227),(1298,129207784136843),(1299,129207784259693),(1300,129207314800838),(1302,1747458235386396716),(1303,8634062628074900676755),(1304,132506923581610),(1308,129205167063215),(1309,716158662482206859),(1313,1053947873639292992),(1314,14765433011),(1315,958557),(1316,104581086470681735912349722),(1318,3481963),(1319,15906234541),(1321,11745444009),(1322,1585329197147226129),(1323,1053944579131490459),(1325,11585073225236054728730),(1326,716158662817660982),(1327,80273610948654),(1328,3416427),(1331,132505044328583),(1332,120410483581133),(1334,61479127544630898690383651207710572578),(1337,648548036309671951),(1349,106115221397657),(1350,134702725243050),(1353,1504264403250921486),(1356,109412145684615),(1357,129207784661197),(1358,129207784562893),(1359,87421443293329),(1364,1657386792527921231),(1367,1998941),(1368,87421510402081),(1370,13726043985930529439826),(1372,106113543618705),(1373,106114684551225),(1374,1053944571010342955),(1376,13577312604387052888111),(1378,113259898937422),(1379,94904624852840169098043423),(1383,891425031278863905493223014470),(1384,1802421),(1386,11437373169657520209951),(1388,1933493),(1389,247614002861602096447494873094),(1390,102816283877533),(1393,96718234826095207838384153),(1394,8043483057952845250653),(1396,981886983818403975),(1397,1053925882802675799),(1399,12953321521),(1402,12953321529),(1403,85772108693537),(1408,1585329197416046624),(1409,8633913992795529773191),(1412,35738087718941),(1415,10738720791),(1418,12550832298),(1419,10552235715936553009183),(1432,132506990485703),(1437,1504253408134668358),(1440,130305953980587),(1441,1378133375638200343),(1443,12618090908207934595091),(1444,117269494144196338226946082),(1445,1085496717980950733),(1446,16175161564),(1447,1630361895557636173),(1448,13318999609771288756258),(1451,1058466873409265803),(1456,120960977633482),(1459,11585037196439035723823),(1463,534854176828936409132123234440),(1468,87421711761553),(1471,106115221364881),(1472,122105197422654854925770786),(1474,1666452816124461106),(1476,106114684551321),(1479,106115221422129),(1480,7969754636150751019153),(1482,893021),(1483,111829881547431942942285874),(1488,13097638680886774136866),(1489,98967590600758),(1490,123616834470152191827386402),(1494,8670987639222433071242),(1495,1639371844329496620),(1496,120409073991837),(1502,10551929453568162258958),(1506,129206509478033),(1509,86441553801713007995387935),(1514,13892198471),(1518,120407194804371),(1519,11745443974),(1520,262466865186225991416331493382),(1522,132502896558225),(1523,120411087610010),(1524,1053962173465280650),(1525,842260551895662646),(1526,8670987648019868237962),(1527,8634058098081557733406),(1531,106115020095641),(1534,28723126303),(1538,12550750355),(1543,16443138194),(1546,98416425255046),(1549,102816082509963),(1550,96217066455174),(1554,120407261962379),(1557,8855274904080005603375),(1558,111829918476942290041921591),(1559,11031603344631304355874),(1563,11437499272096421175334),(1564,132504104665261),(1572,120410684514451),(1573,120410080534685),(1577,15637995654),(1578,14564253830),(1582,927828394320977935),(1583,12322888959833724805134),(1586,12617969311018801094687),(1587,105563720646689),(1588,7600896314770914394139),(1589,8855274911783164182555),(1591,7600923336362504347663),(1596,106114617442449),(1597,986376289995923603),(1601,810742502202261534),(1602,864790096045736000),(1604,7084391984856363483200),(1606,123323641973908741550309414),(1607,129207784399021),(1608,129207784300717),(1610,131955220938833),(1617,806231754809622662),(1625,71032730812578761746538634),(1628,106114684625056),(1631,96768768532615),(1638,13355929156955920621615),(1642,869296444452093982),(1643,1053962173465305226),(1646,131955220422710),(1650,927828388281180175),(1652,7527086821577518686344),(1654,106115020071065),(1655,13356040359),(1657,87421443252359),(1658,12322888959833657434129),(1661,13208386729564038815782),(1664,108202698242195238399959087),(1665,11812593703),(1666,132506923434160),(1668,8634058125027646193798),(1669,1053956123936522411),(1672,87971601817739),(1673,106115221414045),(1676,129207314800841),(1682,130302598029450),(1691,8855148803289835233310),(1692,120410617364555),(1694,11437499272096421175318),(1696,810742502202212376),(1699,113254932537383),(1700,1630433370859986986),(1701,1085495067438088337),(1702,11437373169657520111647),(1705,106114684543121),(1712,3288653839),(1720,102815075917981),(1722,747805852612901954708832616486),(1724,6789090952341407989849),(1740,292766414593589277),(1742,87421711753363),(1743,35738154827808),(1749,132505044066449),(1753,508942496047685664),(1764,119852807479319),(1766,8117346603139205382289),(1771,105563586428961),(1774,131951596798041),(1775,15839486109),(1776,1080962878159519856),(1778,111829881506892948957519927),(1783,105563720744993),(1784,981890282352779328),(1791,108203104088588605979025455),(1794,7600896314764337471503),(1795,134156526633141),(1811,83569729544279),(1814,869295894763380881),(1816,8892389113697733558444),(1821,981886983817895994),(1827,128653061865561),(1828,85772108242972),(1831,981870487519322139),(1832,869290946692645017),(1833,34156102417216048789192733),(1834,981871590654828571),(1835,1585329197147217937),(1837,12322934004626561294350),(1838,105563720712225),(1840,864793393237540897),(1842,12987016784682498129949),(1844,927847086958428193),(1845,120410617389210),(1846,105563720302625),(1849,113262583144512),(1852,109412029908202684592807978),(1855,11437814574651831443511),(1859,8855279415932480438384),(1863,1053947876525031457),(1864,981890282486972449),(1869,106115020087453),(1870,869296443512455201),(1872,106114617516192),(1873,1080983771161509969),(1874,869282149794193510),(1875,132506923376816),(1876,1080977170870444062),(1881,106114617417873),(1882,106114214789265),(1883,79167991635984),(1887,131948911910951),(1903,10551803340134145040398),(1920,129205167054982),(1924,12765664862997775466522),(1925,132503030800430),(1936,12550873258),(1939,11812552750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2524997 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0227bc4870759 0x20c2cd86510b0e 0x2d1c2158c5f0af6 0x23dc24484311676) (w 0x142e3568b0107d2 0x25fa2a6c4530fd9 0x15561b589fb0ede 0x129a2abc6510e85)) (q (w 0x20121d6c3ad090e 0x13841c583b70332 0x3cc18243b7863a 0x7dc0fa82b8890f) (w 0x36006830a8b5f 0x111a185c77b04ad 0xb9c09245d78fda 0x82e34e820a824b))) (q (q (w 0xb9e15c8787056d 0x218c3f081bd10d9 0x147a0dec86f103e 0x112235c41308d6) (w 0x654734468581e6 0x1a2637786588d0f 0xc9e2448409064d 0x10262c385890631)) (q (w 0x1a92117c263045d 0x9ae135869d88e2 0x198a193c761064d 0xb6416e807d0106) (w 0xc9a34fc6570652 0x2aa2166c6e1059a 0xe2a193c5870b12 0x3bc0d146a584be)))) (q (q (q (w 0x34606883e48347 0x1a9e0fa860b1081 0x416194810507c9 0x41407780e90c95) (w 0x1ba61c4835a8d63 0x1c2c2d786f51691 0x542db470b8342 0x16de6ef87e0802b)) (q (w 0x1962051c4ab0145 0x1c760a186f51192 0x283c075844b17c1 0x8ba225c017097e) (w 0x8be47288d51072 0x1762390c6f50cb1 0x1bd43888757058a 0x4622ecc1a7010e))) (q (q (w 0x281c1c185bd175e 0xe8432f875d0ef2 0x1dae1a489db073e 0xa5612f82950b79) (w 0x1dac12082390221 0x1e162bd817d0996 0x46400b804b08e1 0xe141c183e50342)) (q (w 0x81c3bc8a070642 0x199c1cf83a10cbe 0xc861a489db06fe 0xc321c2c06f0341) (w 0x1b0a3c3c4490ba2 0x14bc3be46c38802 0x19e43be478f8256 0x14d432e47a78256))))) (q (q (q (q (w 0x39ac051878e8cbb 0x1df409887e50a92 0xd244ed887b0256 0x2c02051c4dd14c2) (w 0x11aa3bec4890efe 0x11ae1bf87250a72 0x198a3bfc84d0c85 0x195c03e82dd05b2)) (q (w 0x1744227830c8cc7 0x113e5118612861b 0x1e3e4c485af0039 0x14fa3d5c0f305f5) (w 0x6743d9c7290b52 0x104c34f86b109a6 0x50c41988c907f2 0xf3e1e7897d027e))) (q (q (w 0x21f214fc2dd053d 0xd8c14f42dd92b2 0x68e04181a2853f 0x194413483ed0dc5) (w 0x5ac14787570d42 0x298425b83d50b76 0x1cb433387070232 0xdfc21384dd025a)) (q (w 0x21f433b8889068a 0x19420b5c823110e 0x15941f6812d07aa 0x37420984270cce) (w 0xb74444837f07f2 0x220c411888710fa 0x18f43be8740851f 0x220443e888b10c6)))) (q (q (q (w 0xd1439688831046 0xf561bf87070cce 0x68c33183cf0341 0x3a8c456886d11a2) (w 0xdfc33388331192 0x27640e98868879f 0x3c241d684ff01d6 0x11430b84b501e6)) (q (w 0x12742a38143002e 0x276c22783d5079e 0x6541bf83490e4a 0x5ac44041d38046) (w 0xc2c022416b8bde 0xdfc39286670286 0x1af22a3c16b089f 0x1c0430e80450972))) (q (q (w 0xc742bd872b052a 0x22b443688cf0cae 0x151c46688331192 0xd244ed896502d6) (w 0xf3a0b5c4dd14c2 0x74c0b583d5089e 0xa6c33f416b8046 0x19b20e9ca311c62)) (q (w 0x13a14dc9bd07be 0x56c194404f881a 0x13a0adc37f0e0e 0x56c07886d311ba) (w 0x199c2d483290342 0x121432d415b86fe 0x237405d804f02e6 0x1c641f48b47032a)))))) (q (q (q (q (q (w 0x153c32d40bb86fe 0x1cb405d8489064e 0x192c1f483450ec2 0x2d1c0ad808300fa) (w 0x2ee1bf871907d2 0x1dc425584ff1569 0x67437a8e6b054a 0x21f40ca812b18d2)) (q (w 0x56e1a489db1056 0xa962ed86111a09 0x15ec3c2829505f1 0x1fb4242854e852b) (w 0x111c03e86fb0c96 0x1dec0d18501168e 0x13dc1f480f3177a 0x208c443887d10c6))) (q (q (w 0xd1439681951106 0x1f61bf87190cce 0x1de42918585140d 0x41409d823b06be) (w 0x3cc3bd843515aa 0x25941bf8667063a 0xfea082c34913b6 0x21cc43a83e91a06)) (q (w 0x117c17a82a5020a 0xbd61a4873d0d5a 0x22cc02d84fd09ed 0x3c42ec43cf832a) (w 0x270423485a9199a 0x10c0e98ce510ea 0xf3c35682f5020a 0x1cf42f7804500fa)))) (q (q (q (w 0x288c26e8a610692 0x1eca17ac19502d6 0xa5439d43cf89a6 0xf562bd8b84852b) (w 0x21cc434881f0175 0x107c2ea83188177 0x15ec2cb89f7081a 0x22cc45788b71a8e)) (q (w 0xd7c325810502b6 0x4ec0fa823b0032 0x1dec21a8055008e 0x1f405d80f3177a) (w 0x25943348045075a 0xd2402887610cce 0x14440ca834506fe 0x8b203ec2f502d6))) (q (q (w 0x4ec1ad823b03ea 0x34f205dc31d1a7a 0x259407981b515ea 0x41603086070692) (w 0xbc4172823d0019 0x56e0da83cb05d6 0x1802070c54901c1 0x33b4728800d05e2)) (q (w 0xbf2006c1b5131e 0x1b4c12d84710e72 0x2d9c397838b0276 0xd244ed831d091a) (w 0x8940fa80510cd2 0x6fc0cc870882d7 0x26240da8b8f02d6 0x3cc199835d00a2))))) (q (q (q (q (w 0xd244b28435063a 0x102a0b5c0610c0e 0x105423d41998b9e 0x13d42a2864500d6) (w 0x1e7c6ef816d0a82 0x170447e85cf0842 0x21cc4e088770b66 0x2984028898904c6)) (q (w 0x1ae21d819506d6 0x377c3d78dcd0bd9 0x25e43f988fd0a92 0x4ac0988ebf044e) (w 0x1ac18e864d0cea 0x26241a4896504c6 0x6dc435406b80a2 0x377c0f587e10f82))) (q (q (w 0x16cc47e85cf0f3e 0x199c131887310ee 0x1ac028898906fe 0x7a43d741b780ce) (w 0x3afc11387f311fa 0xc7432686750262 0x19c131806b036e 0x1444c4834912ca)) (q (w 0x3b7c2e785b680d7 0x6544398ce50b66 0x21c1e741b784c6 0x351c35884a71602) (w 0x4fc0fa8ebf044e 0xc7432686750262 0x1cb4131806b036e 0x25941bf8667068a)))) (q (q (q (w 0x19c02889890692 0x89c21a406b8a22 0x5ae303806102d6 0xc5c1d784710db9) (w 0xe3c040807b015e 0x5cc24e8ac70ad2 0x21b44be82170b66 0xec4439881f037a)) (q (w 0x1443348263032a 0x6de1a4896502d6 0x193456389e70ce9 0x5ac03581b7063a) (w 0x1444b289890cd2 0x8c03382630692 0x3524297406b8086 0x1bca0b5c5491bbe))) (q (q (w 0xd620dbc2cf0592 0x89c16181bf9576 0x130c011422d9396 0x190425583890c3e) (w 0x8f62a48e6b02d6 0x298409581310fc2 0x103419642cf86d6 0x12c321864b0a66)) (q (w 0x16cc22c85cf089a 0x1864257826085eb 0x22a130c38d0c3a 0x8e4027840d0836) (w 0x19642d381110f0e 0x192c3b88261062e 0xbd4133825f0ca2 0x276c1a2876101d6))))))) (q (q (q (q (q (q (w 0x298402886690692 0x199c0d0801706d6 0x270402283e506fe 0x207c43788730552) (w 0x1ac03382cf0046 0x180c1e4404f90ee 0x15c3e081e719da 0x3acc3cf8e5700de)) (q (w 0x1274237872d002e 0x6541a281bd042e 0x21dc40f886f00d6 0x13e027897d10da) (w 0x187430c84d10979 0x65411e89cc80af 0x1be095836b14c2 0x11442f886bd0041))) (q (q (w 0x16ec2098b0104be 0xff421085330b82 0x1784298852d0fb6 0x12ac2c584d11cd6) (w 0xc742bd861d0c32 0x1cf44b283450e5a 0xdac530834913b6 0x2d3c2ca830c8043)) (q (w 0x1ca404a86370a7e 0x1cb4369808b0e1e 0xdfc38c83450ec2 0x4fc098836b14c2) (w 0x6f60a183a50276 0xd6c2d08211088d 0x1cf44b2822b07de 0x5ac3ed42118692)))) (q (q (q (w 0x13fc0de426183ee 0x3cc5de84eb0422 0xdfc3338021008a 0x4c4130813b027e) (w 0x861b58a610256 0x1bc010823d18d5 0xdac53082a9032a 0x15ec01140218256)) (q (w 0x173c08188a5169e 0x395c29984d30c86 0x49c75987a9012a 0x50c010890f0afe) (w 0xd143b0872d0262 0x281a010c36b14c2 0x1864377833b0ee2 0x13842bd81f704ce))) (q (q (w 0xd244ed848d063a 0x843a0406f87ca 0x19c027837f0cce 0x108422c402180d6) (w 0xdcc0dc8d40809f 0x6540ad837b06f2 0x1ac01081c30373 0x1b1c197836e8043)) (q (w 0x140c15f86f50c06 0x8740fa80190476 0x2ef421a8ad501a2 0xec418e804501e6) (w 0xd244b2837f0cce 0x21a403b847280d7 0x1e7c2108439092a 0x1f842a48eb30a5e))))) (q (q (q (q (w 0x4c4095806b10ee 0x1ae010837f0e0e 0x34f441a83770bb9 0x5fc299835d0d9e) (w 0x3acc3d48495012a 0x1ac436857f024e 0xd1439681430136 0x8c010834912ca)) (q (w 0x124146826a80d7 0x123427080e903ee 0x12a42124077802e 0x21a412281279a32) (w 0x2a6c022843101f2 0x1dc439881f10ee 0x199c38387190342 0xd141bf83e50e5a))) (q (q (w 0xaa42da81951446 0x8c288806b0042 0x3ac03983fe8263 0x21bc40f886d008a) (w 0x68400b807710e6 0x16d41bf83e50cce 0x4c403582a90042 0x351c1ad406b8046)) (q (w 0x6dc496407388d2 0x22bc45b81318712 0x20433c80731166 0x4fc342832908d2) (w 0x26241a489650256 0xdfc333874100a2 0x5fe0a18dc880e7 0xca41ad80810261)))) (q (q (q (w 0x15fc4f388c902fe 0x25940a1813f121e 0x1d0402889890692 0x199c021802100e6) (w 0x2c02039c06b06fe 0x19944348ce5058e 0x10c0ca812b12fa 0x50e22580448263)) (q (w 0x684434866510da 0x1c9409881a707ca 0xdfc39686670e0e 0x10c2da8a23068a) (w 0x1cc0118877103e 0x8a010c02100d6 0x12b2010c021020a 0x26aa035c2270dd2))) (q (q (w 0xafc10e835906ba 0x1ce179834912ca 0xd6a020c4a10081 0x4161a489651a06) (w 0x82098ca2303a5 0x1dc0d040218172 0x11d420086f680ef 0xb7431e8b010296)) (q (w 0x1cb4441887d051e 0x222c1bf8707068a 0x3a4077864b033a 0x222433b814f10c6) (w 0x100c1f8417f9046 0x2224443841d19f6 0x81436a8118837b 0x187402b83570a32)))))) (q (q (q (q (q (w 0x119c0de83510c32 0x195438686f902fe 0x3cc07780e90002 0x218c44388231106) (w 0x53c1a489db0e7a 0x1c7a000c8890cee 0x187408c85bb063e 0x14b429784ab0842)) (q (w 0xa3c58088810a66 0xd14396886310fa 0xdac530834913b6 0xca408d86771116) (w 0x15e01088871112 0x33ec04a84030ded 0x22c325814b083a 0x3fc50a831f043a))) (q (q (w 0x208c44185110876 0xd2439e83450e5a 0x46c33b814f0552 0x119c44388890652) (w 0x145429a8ab48297 0x41c3bb808b012a 0x119c0a588810da2 0x4194811b00ae)) (q (w 0x221c4118677029e 0xd14396888910c6 0x84445834913b6 0x1d04011812b0552) (w 0x841bf866710c6 0xc7c18a846c8003 0x2594194835b0102 0x1d8c34280578692)))) (q (q (q (w 0x220c2fe841d0b4e 0xd2439e88891046 0x8c4438863044e 0x8444580010086) (w 0x1d8c1f7846c8003 0x10742d3831f062a 0x220c11385fd06b6 0x222443188871046)) (q (w 0x5fe1a4873d12ca 0x3cc3d080230182 0x430381c508c2 0x8443181951116) (w 0x11c44eb40018172 0x12b4231804d0516 0x13607480ef033a 0x676010868510c5))) (q (q (w 0x395c37f866b0f85 0xb04045864b08a6 0x220c10e822b1ac2 0x8443188871046) (w 0xd620dec2a90e5a 0x220408381bd0932 0x19e41bf86670426 0x11c23380010256)) (q (w 0x222c1a2832907ca 0x84431834912ca 0xf3402241bd833a 0x19e444081bd0f86) (w 0x841f2812b0002 0x103402241bd833a 0x72c1968413091e 0x220c14085cf0206))))) (q (q (q (q (w 0x38b41a287611116 0xd64328864b06ba 0x10c11384070102 0x22041098107037a) (w 0x221c41181950cf2 0x8c511800110c6 0xd244b2837f0cce 0xf9419480470256)) (q (w 0x1120dec021033a 0x18f43be81cb87a2 0x6741f281bd10fa 0x42da88231106) (w 0x199c1a2872d1116 0x6f6010837f0e0e 0x816230800d0d01 0x19ec25a85670a35))) (q (q (w 0x19945d688810842 0x288c000843d040a 0x3cc1bf87250046 0x6540de88630c0e) (w 0x381406042058042 0x1e84102887d1cb6 0x6f430381c508c2 0x654445837f0e0e)) (q (w 0xe12060c021110e 0x1cc431412f825e 0x1ce060819d0042 0x12842d188b108fd) (w 0x381403a87a106a6 0xca40398043044e 0x6541a4873d033a 0x3040108863110e)))) (q (q (q (w 0x118400681d280e7 0x288c06080730d02 0x601081950002 0x221c440830510f9) (w 0x2aec1aa400d8ce2 0x118c25682c30712 0x204c11380510d8a 0x22432a866e8043)) (q (w 0x84044c01700e7 0x20340a38c790086 0x2b40d687fb1006 0x234233800101b6) (w 0x197c4f740218256 0x24b40ab82c9036e 0xd6c198831d0712 0x10c035822706b2))) (q (q (w 0x203440b8c79028e 0x203c3fd88031026 0x1b144c4800116f2 0x4ac1a4873d00a2) (w 0x40d7880280d7 0x16d4485806a8183 0x30433c8e550042 0x222010c12b035e)) (q (w 0x6fc035c047015a 0x89c4e584ad0586 0x204c63c804304c6 0x30402886c51312) (w 0x20543fd8467011a 0x4ac0d780010042 0x28a41248cee8043 0xaa417882bf0e2e)))))))) (q (q (q (q (q (q (q (w 0x15e451088128113 0xd2439e80430cca 0x28a404483e30002 0x2ae406285ac8113) (w 0x1972044c4390112 0x173c36c851f0206 0x17342e383af0842 0x96412d8337102e)) (q (w 0x12342708c3703a6 0x200c40783b11446 0x44098043044e 0xdfc39281730046) (w 0xd143b080510d8a 0x13bc02240c198f2 0x1f642a88539065a 0x200c1bf87250182))) (q (q (w 0x224406800108de 0x89c18380010042 0x200c02886c51026 0x2260008c790086) (w 0x221c1138af506b1 0x31e40218ab901b6 0x224060c0510d8a 0x40c0eb80228207)) (q (w 0x2260448ab901b6 0x8b41618b8901f1 0x1b144c488131396 0x19c000880300a2) (w 0x40e63c804281f3 0xe3c5d040f981f2 0x4642df85850436 0x64039821f0096)))) (q (q (q (w 0x8b4161894908b6 0x7e4189831b1aa6 0x30432682630a86 0x40c07c8ab901b6) (w 0x1b144c484670002 0xdac53080510cd2 0x2240338021011a 0x104c2ed891c8043)) (q (w 0x187425589230a66 0x9642e685c90af2 0xd244ed831d09c2 0x8c044c4391006) (w 0x30600086790256 0x120c48e82f30c19 0x14cc2dd84130b9e 0x12ac298852d0842))) (q (q (w 0x29841a489db0c3a 0x271440940f986d6 0xc7402180f9033b 0x104a07cc0011006) (w 0x5e44fe82b30122 0x2d9c0b587d9026e 0x19a44c480f904c6 0x203c1b58a6100a2)) (q (w 0xc7409587970ff6 0x24603380011006 0x8a07cc05f07ad 0x24601080c10122) (w 0xf241e382e519a9 0x8c32681378086 0x200c06080670122 0x16b2048c0210002))))) (q (q (q (q (w 0x3072060c439023a 0x1c6c240810101fa 0x6b208ec0430362 0x28a20b5c16107ee) (w 0x80c4a081b10202 0x474154866502d6 0x295a080c43b0872 0x4760d7871b0ea2)) (q (w 0x1ad20b5c1af0121 0xac3e1804513d6 0x19340b289410362 0xdfc4ad816b0256) (w 0x40408e804300ce 0x246011843b0122 0x4ac0d68e7f078d 0x60c48e416b8c9a))) (q (q (w 0x5e640687d9086e 0x10c0c180010999 0x5e6000804302f2 0x34dc2098b950611) (w 0xd143b0891d102e 0x2440bc80010172 0x33541e341798042 0x4de00081368307)) (q (w 0x89c064c0c91441 0x1cf440985e50af6 0x203c1b58a610692 0x200c0dbc2630ff6) (w 0x8c03381370002 0x3a6c2f3413782f2 0x9f40ff8171197e 0xc44c41719432)))) (q (q (q (w 0x1c6c0d88171023a 0x289c1844171835e 0x222c496849504b2 0x288c44381d31856) (w 0x1444c487a10086 0x48a0bcc3450ec2 0x134c49683090a02 0x125404a82d514aa)) (q (w 0x48e46687a911a2 0x12d46168a470a35 0x10f45d684210246 0x1c9451181d3008a) (w 0x1444c4837f12b6 0xd244ed83450ec2 0x5c40bc85b50086 0x48e04881370042))) (q (q (w 0x6c456d80db02fd 0x254229811b0a6a 0x2e4615888b06fa 0x221c51085990806) (w 0xd1423386770bfa 0x1cf44c4837f12b6 0x1e8444088830692 0x144362804302d6)) (q (w 0x84091817100ce 0x8601181370122 0x6bc2c880590239 0x98c577845a80b3) (w 0x1c6c13e8c1c8123 0x4de0b081ae8247 0x11ec02284830d69 0x25040d8802b0f82)))))) (q (q (q (q (q (w 0x440081371042 0x270401141378876 0x256c09b84210232 0x10c55e806706fe) (w 0x2004080843b023a 0x6ba09bc0210002 0x108411887e114ba 0x20040698863175a)) (q (w 0x28940d741718002 0x36c281858282f3 0x25040d880450f82 0x21b4511817902e2) (w 0x1c6401180011002 0xe420b8c37f0e4a 0x19a418b85f90a32 0x1bf41de41bd80a2))) (q (q (w 0x10b40de82070dae 0x27042d985c10ba6 0xdac530881f10de 0x6f643982290442) (w 0x10c55e80910046 0x218c0b8806700b2 0x21dc43680011002 0x8601081370172)) (q (w 0x104c29989770305 0x72a048c0011d52 0x4de1bf895b0e0e 0x5c64168c7b1589) (w 0x2c041f4832712b9 0x60e28084ff0912 0x6c456280fd02e1 0x1d7c4a087d482e3)))) (q (q (q (w 0x250439a40ab8156 0x2ac0c187d118f6 0x5c6288850302e2 0x32540898eb50c4d) (w 0x263c022817107f2 0x1c1c51185b5087e 0xd143b0837f12b6 0x1e0c46b41138042)) (q (w 0x31ec5fb837b0e6a 0x14cc5ab89770d5e 0x3afc113881b1602 0x10cc08980431a8e) (w 0x1444ad86c5026e 0x24428885b506fe 0x129441241138042 0x2e408941378e6a))) (q (q (w 0x288c0618bec8227 0x22044f384328187 0x4da0b8c0510d8a 0x344c0a689770bfe) (w 0x4ac0fe82530a66 0x144362837f0e4a 0x5e4061413782e2 0x8408980911446)) (q (w 0x288c01081130c26 0x140408d87ec8123 0x2d3c30e80451cb6 0x206c58089c50e56) (w 0x20244098817063a 0x1c1c40787fb1006 0xd244ed837f12b6 0x10a2089c36b14c2))))) (q (q (q (q (w 0x186430f814d931e 0xc740b5857b0086 0x144362887d1166 0x175a0bcc34913b6) (w 0x1b2459d842b0236 0x23dc72d8b010a02 0x222c31e82dd07d2 0x256c3838883110e)) (q (w 0xd2439e86ad06fe 0x2c0436481d6837f 0x1c1c40d8489064e 0xd143b0837f12b6) (w 0x13e461280aa838b 0x6fc0e288bf0aaa 0x44c02281790d5a 0xdfc38c80670002))) (q (q (w 0x24401083490e7a 0x2ae0648ccc8123 0x242064c2930085 0x60c40d40918172) (w 0x1c1c1f484f90faa 0x1d841bf895b0e32 0x2440114179868a 0x1140c188728123)) (q (w 0xd14383895b0ec2 0x16d443480f706fe 0x1444048802110ee 0x1b3c05083c8838b) (w 0x25dc21b87e11a26 0x104c0e2853310da 0x8466e80011002 0x34c3c040a18122)))) (q (q (q (w 0x28400088011372 0x33d402140a18122 0x3ad4175879f10d6 0x21cc05e8ba31972) (w 0x25dc1bf870710d2 0x2e466e84130a66 0x8601080910142 0x5b409581e90111)) (q (w 0x10e421d80010a5e 0x22468c84f48113 0x247426040898042 0x112048c1e703d2) (w 0x2443ec85390c9e 0x203401080011006 0xfe2044c0890002 0x222c3d0849510fe))) (q (q (w 0x2240f181808123 0x940c840a18042 0x114281810a82db 0xdfc4ad816d82da) (w 0x840ee81e303c2 0x1862044c0890142 0x14cc320861f033a 0x205c0f58797012a)) (q (w 0xd244ed837f12b6 0x2f5435a40a18002 0x2843dc804509f2 0x256c38c8803063a) (w 0x84044800106fe 0x64630182bc8143 0x33346ff85f31395 0x381c20b81910086))))))) (q (q (q (q (q (q (w 0x26242bd86190c3e 0xd244ed873d00a2 0xc7421d836b14c2 0x1abc48d83f88323) (w 0x187c557832c833b 0x15ec0c886191bba 0x19c048831d033a 0x8405081e303c2)) (q (w 0x226044834913b6 0x222c71d80950f41 0x256c044816c8123 0x7740f181e106fe) (w 0x1872044c0210142 0x1b2c39b84ed0afa 0x1140c185010d7e 0x79c3ec84370a7a))) (q (q (w 0xdfc4ad8707101e 0xd244ed83450ec2 0x206c754841309a6 0x16d40008809102e) (w 0x1ee42818044812b 0x206c401831d012a 0x840008809102e 0x44c03340958112)) (q (w 0x2560008089012a 0x1e416a8227056d 0x1fa43fb87950fe6 0x37740c1819c80f3) (w 0x16d42888045158a 0x1c1c1a2876112b6 0x78c64a83f906fe 0x22404a802103c2)))) (q (q (q (w 0x11435a810a8143 0x7841bf895b0142 0x2540f18c9503ba 0x2b12050c0890042) (w 0x78c64a83f903c2 0x42e0448021012a 0x10842dc87910a5d 0x141c34b86f907ea)) (q (w 0x389c3f987d10a7a 0xdfc3838b850af6 0x134c299834913b6 0x1ad4022416d863a) (w 0x5b47248e530f96 0x104c1bf895b0576 0xd143b0832707f2 0x28403381dd03c2))) (q (q (w 0x8404a81e3192a 0x24ca0c8c10b0112 0x64444588dd02da 0x19c0ee81e10216) (w 0x3254050841307f2 0x224010809503c6 0x34e408c40898046 0xd244ed861d0956)) (q (w 0x22605c8088812b 0x2860918ae9035d 0x42e69b8c5d08c5 0x2e12087c10f097d) (w 0x30ac0d4416d863a 0x89c219887d0f42 0x6762e785ca8323 0x10a0d4c27b0085))))) (q (q (q (q (w 0xbcc02141c5857e 0x77615482848397 0x10a0f3c2ed0085 0x293c02141e994ae) (w 0x816529804283d7 0x2eb2108cbdf0085 0x306c02142138552 0x88665980428437)) (q (w 0x292116cb030085 0xaa471840a58552 0x8f615486648463 0x10a0e9c2a903a5) (w 0xaa46854245931e 0x94e31380428493 0x210a130cc910085 0x34c02142678552))) (q (q (w 0x14e029804281a7 0x10a104c2a90411 0x28e4021426b84e2 0xe601c804284e3) (w 0x14da13dc5250085 0x14a402142818552 0xa3e3818042850b 0x10a149c2a90ad5)) (q (w 0x10bc02142b38b22 0xaf626780428577 0x10a14ec2a90539 0x9e402140298052) (w 0x7c60f8804284f3 0x10a13ec27d0085 0x1a3402141e583ca 0xb067808042857f)))) (q (q (q (w 0x10a07fc0ff0085 0x26c02142c797ca 0xb263a980428137 0x4c20a5c14b0085) (w 0x10402141318552 0x41608280428083 0x10a08ec11d0085 0x53402141238246)) (q (w 0x4960928042829b 0x10a0dcc1b90085 0x56c021405980b2 0x286050804282b7) (w 0x1ee2021cea10085 0x424085835d16fe 0x200c511823d186e 0x8c0008813044e))) (q (q (w 0x22402886c50602 0x24c32041098002 0x30b4087861f1caa 0xdac011880d0c0e) (w 0x200c084834913b6 0x24e05c80890002 0x9e053802718a5 0x6d40818e9d02b5)) (q (w 0x4240db80228213 0x2244018093102a 0x33cc39a40938002 0x94a085cc2518f6) (w 0x26c02180a11d36 0x159c127415b8202 0x108409b851b035a 0x56c0b88213096a)))))) (q (q (q (q (q (w 0x8c511836b1362 0x181c0da843d0202 0x21f2080c0930112 0x10cc109888b10b2) (w 0x14436280231446 0x2e4113837f0e0e 0x2243038101036a 0x1fcc0e487d0826f)) (q (w 0x40c09b8ea50216 0x24c04481b5184a 0x94c5fb8af68207 0x26c0da80430ece) (w 0x14436281908137 0xdec545807882b7 0x1ebc3a381cd00f3 0x40c04d802302b6))) (q (q (w 0x1444c48093036a 0x26e04480b90202 0x30e0da827d0185 0x6c45008bf70015) (w 0x43c011400b836a 0x221c4668ea51c9e 0x232c75a800b026e 0x30c303836b036a)) (q (w 0x22404981010136 0x1d1c2a880788017 0x5c40ad89bb110e 0x26c061800b0046) (w 0x1441b589891362 0x181c0da80b90202 0x3f40b2400b8112 0x13e40d781b10f86)))) (q (q (q (w 0x47203cc87d07d2 0x221a02cc0590876 0xa6446b407980f2 0x8c122814d063a) (w 0x276c02180c9017a 0xd2438a80790692 0x24c02c80670c0e 0x10e0058089036a)) (q (w 0x6c406d81d70019 0x16430380430046 0x2c04481b50126 0x222c587817e801b) (w 0x1b1405c802302d6 0x2c033800d00a2 0x2240da86070126 0x367468888248017))) (q (q (w 0x54c26d400d9282 0x78c271879e8087 0x18401081e10f82 0xd1439680011002) (w 0x7a40d740018016 0xb0c0e2400b843a 0x1b1461b84cb043a 0x764164402180a2)) (q (w 0x1e64d9807e80cf 0x20a203fc1530cf1 0x2264a0857501f6 0x1dea049c0c10141) (w 0x224c04dc0010f4e 0x40288929100a 0x4c5e584308143 0x16d405088910046))))) (q (q (q (q (w 0x226c413880510f6 0x24a41a2872d113e 0xdfc38c870700a2 0xcdc34540a18002) (w 0x8ec38984e1051a 0x8c69e84350f4e 0x444b882710f6 0x2f607980510d8a)) (q (w 0x8c0e880e10a55 0x111c21085670956 0x39a473988f70936 0x181c3cd80f3017a) (w 0x227c1bf87070142 0x28600088051136 0xb0c174821d0389 0x2f602886c50996))) (q (q (w 0x12d4223801b08c9 0xbec4408501027a 0x3cc09580470cf2 0x200c445877b177a) (w 0xd1439688231106 0x4c23380511252 0x10342ea83e68037 0x185c17d871d0afe)) (q (w 0x6433c86d30116 0x4ac023813b03ea 0x1dec5de80f3086a 0x1412060c01308ce) (w 0xc642418595084a 0x103450388f10546 0x1a5432f87750eba 0x9442298d9f0742)))) (q (q (q (w 0x1fec4078813102e 0xd7c00d831d0182 0x16d400980bd06c6 0x13744fd896f0142) (w 0xd143b0872d0002 0x1c6402886c51252 0x200a00dc02306fe 0x30600080bd80fa)) (q (w 0xc12061c00100f9 0x2c040c181018d92 0x205c4048ea91036 0x30c3fd880f1026) (w 0x1cb405085b50026 0x1c6438383450ec2 0x6e011801b06fe 0x30e1ba8b911905))) (q (q (w 0x1d6c1ad82591435 0x2f142a980c301b6 0xc7402886c5036a 0xedc18440c384c2) (w 0x17342e282590b9e 0x3aa447b8e5b0842 0x288c0e380c31012 0x397463386070142)) (q (w 0x13744b78def0eb2 0xdfc38383450ec2 0x400d8e6d0d76 0x19c3e2401b8046) (w 0x43c25a80710b4a 0x43a038c27b112a 0x2c0447b81830a2e 0x227c03888911036))))))))) (q (q (q (q (q (q (q (q (w 0xdac000887b1136 0x1c1c1a287610e5a 0x1f0a038c37f0e32 0xd6406d80e7153e) (w 0xb840e287a1043a 0x14436284cb0586 0x77c09380908143 0xd943e180670126)) (q (w 0x1c41a2872d0142 0x2a742da80230026 0x1e4a048c01b1446 0x367c22987db0742) (w 0x13fc28082511612 0x77c09380250c2e 0x19a439680670126 0x2a741a489db00a2))) (q (q (w 0xd14370829f1446 0x1c4048802106be 0x16d400d80230026 0x1bf407a867a8127) (w 0x81c4b9840d021e 0x1edc1d0807f0cbe 0x9445848d9f08a6 0xd7c04987cd0f76)) (q (w 0xa7c048802106ca 0xd14370836b0002 0x4c03880510cd2 0x1fe00d85b50046) (w 0x1f5458480670fed 0x222c010836504a2 0x144334807f11ba 0x16d4011801300e2)))) (q (q (q (w 0x404580407f8036 0x21f431e83d105ba 0x208c44188871116 0x1c6438383450e5a) (w 0x61c5f6409186fe 0x24e0ec8851035a 0x250404980fb14bd 0x47c2cf409383b2)) (q (w 0xfe427e84f109de 0x36c1a78a9f192a 0x30e1ae83490e7a 0x297c270812b108d) (w 0x39e47f8bdd04b2 0x22bc2c682511b3d 0x60a080c0510cd2 0x1d8439680c3060a))) (q (q (w 0xdfc38c8707068a 0x94416641039036 0x40419381030d5a 0x288c13e85b50126) (w 0x14433483450ec2 0x8418e83490e7a 0x111a080c0230026 0x23dc0bc86c90a26)) (q (w 0x122440d8b0107d2 0x1f443e687bb0f8e 0x16d401083650202 0xd1439680130046) (w 0x2ba2080c37f0e0e 0x211c1ad81d901ce 0x1f5401080c31282 0x239c45f875f09f2))))) (q (q (q (q (w 0x24418e810100d2 0x8c13e85b50002 0x1c6402886c50026 0x16d4038807f06fe) (w 0x1c600d80130046 0x211c679818115d1 0x1924730406780ce 0x6c4033812b01b6)) (q (w 0x41428123035e 0x1c40da801b0046 0x24c54f8dd680cf 0x6d44a08a5f01f6) (w 0x34f43b383dc80ff 0x8cc0f6810d1cc2 0x1b1438c806700fe 0x9f4000805106fe))) (q (q (w 0x6c00980231446 0x201200dc071036a 0x1baa033c0010136 0x2ef409682270102) (w 0x208c40188871102 0x1c602889291312 0x26cc0fb80f50dd5 0x1fe113892d06b6)) (q (w 0x182c03880918706 0x1b144c482d31b66 0x205a038c22700a2 0xd8c1af807100da) (w 0x19c1f9822705d2 0x10f430b82130842 0x288c011823d0026 0x276c02886c51252)))) (q (q (q (w 0x19e233801b0692 0x3d432887710c41 0x51c28d84d70672 0x30b41aa835b1366) (w 0xc74113810f096a 0x21ec413889b112a 0x144362836b0002 0xd244ed837f0e4a)) (q (w 0x24b4024869080db 0x1c6411888708c6 0xe8403f883914d9 0x27c19b8071063a) (w 0x1b841698db3053e 0x1443628989068a 0x1942038c34913b6 0x26b40878011028e))) (q (q (w 0x23443af8c371366 0x2104034888b1d7e 0x84c210806d00e2 0x8f4009843d0c2e) (w 0x26241b585b51446 0xd244ed80510d8a 0x19e00d80670046 0x2c041ad86c90025)) (q (w 0x253c18e82271036 0x225c44d889f1122 0x1cb4000887b104e 0x1c1c02886c5068a) (w 0x161430c406986fe 0x3404457407f8b16 0x4c038858711aa 0x24e03483490e7a)))))) (q (q (q (q (q (w 0x26cc04dc0f50ca1 0xd6c4d6855f0026 0x3afc45b876f186e 0x210446e88e71116) (w 0x1b144c480690126 0x16d4033802300a2 0x2bc34e40678036 0x5c0fb828d04da)) (q (w 0x30dc1aa83590092 0x1a61138463125a 0x30dc1cf821f14d9 0x221c41c831d0742) (w 0x24e169824b00d2 0x29c09480cf0411 0x29401d80371a4a 0x18e4311800f07c2))) (q (q (w 0xc64241808f0b46 0x171c2e785e30ade 0x6d4231892d04b2 0x3e54e855305a6) (w 0xde1c5825b14d9 0x3c4438839063a 0xed41b1835f02ee 0x4049835d06ca)) (q (w 0xd143b086e10b6a 0x14433486c51312 0x1b41a489db0c2e 0x181c21e82130842) (w 0x6c511823d00ce 0xee403583ba801f 0x30dc4d9835b021e 0x1dbc468819503aa)))) (q (q (q (w 0x1aec420888b1d7e 0x84c210806d001e 0x288c11e843d0c2e 0x144362836b0002) (w 0x181c00d834913b6 0x3e011846700ce 0x396c1ad8b0f18dd 0x227c448831d044e)) (q (w 0x1b14000887b1136 0x1ae1bf870700a2 0x1a616980690495 0x21f4560819d11ed) (w 0xd6c04d865880db 0xc744d9825b00fe 0x1a41b1835f00da 0x24b402481f704b2))) (q (q (w 0x288c2da822708c6 0xd7c01b406985a6 0xc7404983b506c6 0x1a4443883911aa) (w 0x30da01bc6070b6a 0x222c75f88b700f2 0x1ac01b884111ba 0x26241a287610dc2)) (q (w 0x1c1c02886690d8a 0x6c1a489db06fe 0x3c0338607036a 0x7d4390400f8046) (w 0x2ef421a877b0032 0xd6c00b86508037 0x196411384631366 0xe2c0fb825b14da))))) (q (q (q (q (w 0xed41b1835f0e5e 0x1fc30382d30126 0x1bd403b4037863a 0xa441cf80ef0cb2) (w 0x24a43a684cb00aa 0xd244ed807f00a2 0x25d45bc4055863a 0xa9c0ea89410f42)) (q (w 0x6d4000887b1cc2 0x1a606d8ab080cf 0x396c07980830311 0x181c44b889f100a) (w 0xd2a035c37f0e0e 0x1c8c314406d88ce 0x24203bc467001e 0x132c496833706c6))) (q (q (w 0x14436289891b3e 0x1063ce804080f3 0x18c2047c03319d1 0x3a9c78586330c4a) (w 0x2d2c2ed8a310a1e 0x77c15d40919446 0x246048800e8127 0x30dc1d082230cbd)) (q (w 0x25c1b285b106d2 0x14436283450dc2 0xc741a489db00fe 0x25044cf8734812f) (w 0x244309409b83b2 0x1de0078a2300ee 0x3e03b8131001d 0x22203bc27b1009)))) (q (q (q (w 0x82a044c4d903b2 0xe841cf823903ea 0x1b140be84cb186e 0xd244ed807f00a2) (w 0x77c5004091863a 0x29e1698318814b 0x276c30c83eb081d 0x2f443d40c38692)) (q (w 0x5840d940bd8002 0x43ac80bc81cf 0x403387588203 0x3fe07980fe80cf) (w 0x443d8077063a 0x1dea03bc43b001e 0x222c40180f30296 0x4c00780511252))) (q (q (w 0x43e1ed83d28207 0x166a07fc00f01fd 0x1f642768d990bee 0x14cc2a48413065a) (w 0x187440b873d170a 0x204c1a489db138a 0x1dc081831d01fe 0x1de009800f0876)) (q (w 0x40e00781131029 0x24451805d0c69 0x10d407f812b043a 0x40418e81030ef6) (w 0x1b14494801300ee 0x1dc40c2407780a2 0x1bd409f80bb06be 0x24a4079877b15aa))))))) (q (q (q (q (q (q (w 0x276c18e80510d8a 0x28c03740ff8692 0x444d889d1486 0x1ddc310406f801e) (w 0x319426a811b0da2 0x30c5de877b062a 0x24a40098b97096a 0x276c1bf871900a2)) (q (w 0x19dc44388230692 0x200c440800f1112 0x3fc46740a380ee 0x10d45e5801903ea) (w 0x24a40378013177a 0x30e00780510d8a 0x1dc06188bd0025 0xd244ed80a3063a))) (q (q (w 0x3845c24077801e 0x15ec18e8de51d22 0x181c7478e6d00ce 0xd244ed800100ee) (w 0x13b42074077801e 0x18e4241861f07f2 0xf8c3e1850d08fe 0xd741b283e10b46)) (q (w 0x2840878cfb07f6 0x1e24009874f043a 0x221c1a4873d0876 0x443d88890cee) (w 0x28603b800f1116 0x222443e81bf0025 0x69410740a3801e 0x17cc2f88d9f0996)))) (q (q (q (w 0x16cc1f185d30b36 0x2204159825905be 0xd2439e80a30142 0x19dc44388831046) (w 0x1b84445829f1112 0x443d800f068a 0x149c1ea89528143 0x123424089bd0746)) (q (w 0x297c0958153005a 0xd6c06d80e70366 0x9ec21d8789043a 0x14436280010a22) (w 0xc74007834913b6 0xac177402d88ce 0xb7c270812b0366 0x3c01682b304b2))) (q (q (w 0x104c2998b84805b 0xd244ed894f1486 0xd244ed816c8147 0x3940c180128187) (w 0x1cb447588b511ca 0xdfc38383450ec2 0xce469e40e18a22 0x1ddc0098a0709de)) (q (w 0xcb422484050d7e 0x30c26885330826 0x144362861d0c32 0xc7403f836b14c2) (w 0x42a061c34913b6 0xb843e887af03be 0x24445982cd06ca 0x30c0fd857b11ce))))) (q (q (q (q (w 0x405180e1068a 0x284016800f063a 0x276c3a240a380ee 0xe7c3a440c38692) (w 0x7d411580b105b2 0x30dc69e84cb02fa 0xc7403f80510d8a 0x1b8414f834913b6)) (q (w 0x267c3b940e1868a 0x1fd426c81d91282 0x233c04b86610fa6 0x20f447588b511ca) (w 0xd244ed831d00fe 0xd244ed86f0812f 0x140435f877681cf 0x3841af8013140e))) (q (q (w 0x394580872b169e 0x187430c84d101ce 0x29841a2872d0af6 0x276c18e807f06d6) (w 0x14d436140e18692 0x2c045d284b701ba 0xb34466835f0912 0x20e404884a71166)) (q (w 0x1fc1a2872d01c2 0x25c1a489db063a 0x210414a88e681bb 0x1fc1b58a610e7a) (w 0x3741a489db063a 0xb405180c3012e 0xc7403b800f0002 0x19240cb402d8142)))) (q (q (q (w 0x1d9c09580db021a 0x28bc26d89e50362 0x192204bc1b5184a 0x6c40d780db0256) (w 0x276c3a280a1836a 0x16404b831d0692 0x1dc01681b500ce 0x239a016c00f0002)) (q (w 0x6c00940598782 0x5d40a78a488037 0x186426884bb0c3e 0x276c1bf87250c3a) (w 0x17442e985cf0692 0xdac53084270b76 0x1a5418f863a80ef 0xa3408d809788da))) (q (q (w 0x1efc1af82e70c16 0x222c20882270b4e 0x19dc2fe888910f6 0x44118883110e) (w 0x1444c483450dc2 0x3c1a489db0e7a 0x17cc66640a3805a 0x2274521860f1396)) (q (w 0x4a061c89b113e 0xc7403f88eb00e2 0xb405180c313b6 0xd2439e836b14c2) (w 0x400780511312 0x272c1d98c3680e3 0x37618e8423044e 0x173c37e8ddf13cd)))))) (q (q (q (q (q (w 0x182c2fd8207044a 0x26f4169809f053e 0xe7c1d080dd11ce 0x98c32684230d4e) (w 0xc7403f80c300e2 0x1d8437080010146 0x1443628989068a 0x29841a489db0e7a)) (q (w 0x1c6016800f06d6 0x262400080c310f5 0x29841a4873d00a2 0x28e016800f06d6) (w 0x1874061c335081d 0x3b430584f308da 0x89c51085a701ea 0x17f4444888b02fe))) (q (q (w 0x262444188870cee 0xd244ed873d00a2 0x386051802d001e 0xd14370803711d5) (w 0x14433486c51312 0xb4007834913b6 0x1c430380e10146 0x4ac03488f8806f)) (q (w 0x98c32680dd0eb6 0x1c430380e1006e 0xb402886c51312 0x6405d402d8146) (w 0x3cc5de877b027e 0x13d42a54037886a 0x7dc35340698e9e 0x13d44bc854a80e3)))) (q (q (q (w 0xf7c2628e6a8147 0x137c06784c48177 0x33e2a48e6b031a 0xe2a016c02d0045) (w 0x6ca070c25f074e 0x2c1ad40e583d2 0x14436281b101b6 0x9c23f400b801e)) (q (w 0x2212013cd4b0942 0x120c29983bf15a2 0x33427e83f9065a 0x39e016805f0002) (w 0x2f607380bd0045 0x8dc073c3150db5 0x8b410e823506aa 0x132c1618291038a))) (q (q (w 0x208c02f800f02fa 0xb4000887b1106 0x3207fc0510d8a 0x3fc011400d83b2) (w 0x2f400687c306ca 0x360b9800110f6 0x1b0437780d10025 0x4bc22484930a76)) (q (w 0x1e8430a83f9065a 0x304066804109fa 0x222444188230cee 0xb4000887b001e) (w 0x144494800d0fc6 0x2f6401836b14c2 0x100c060cb510b55 0x8d420e8cfb046e))))) (q (q (q (q (w 0xb0c0e2822d043a 0x5f426583ab0752 0x220c411805f0bde 0x221c000887b1112) (w 0x3c01183490e7a 0xb5c3d040ff805a 0x1f0c1d580931b3e 0x2f407f836505f2)) (q (w 0x1cf44ed80230cee 0x17bc00788870692 0x443d88831046 0x3600687e3005a) (w 0xd5414882cb01cd 0x144362817d0996 0x974162892c817b 0x2f41d4833e81cf))) (q (q (w 0x19dc17c817d0996 0x220c411802d0bde 0xd244ed873d044e 0x221c028898901ce) (w 0x3c444800110f6 0x4a006c00d0046 0x40448d3d0946 0x53c05a814881ff)) (q (w 0x97c34c84e10a32 0x1dc43ba867d0d2a 0x3fc1b08367140e 0x1b140b980890f8a) (w 0x2274413807f00a2 0x290c30e805f07ae 0x276c18e800f0002 0x392044c02d0692)))) (q (q (q (w 0x30dc69e821d01b6 0x2d600780510d8a 0x281c3ba80e10d29 0x1f9405a8339136a) (w 0x290c03783d70112 0x209c44e82831136 0x19a402f800f0002 0xc7403f873d00a2)) (q (w 0xb4006834913b6 0x88c3c2805480df 0x1b1461b809103ea 0x1fc1b58a6100a2) (w 0x1561a489db063a 0x9446cf83a10035 0x14433486c51252 0xd244ed831d00fe))) (q (q (w 0xf5c02a836306be 0xb42f7800d00be 0x22635282f88037 0x144334857b0642) (w 0x276c18e807f0e7a 0x4a048c3630692 0x1443628929006e 0xb4006805f07ae)) (q (w 0x1dd4398817a806f 0x15ec0488a0703ea 0xd7c1b1801b006e 0x17c2f783d700aa) (w 0xb41a489db0e7a 0x6e037800d063a 0x13644a082870421 0x1f4c58487f503b2)))))))) (q (q (q (q (w 0x19a402f800f04a2 0x276c18e807f00a2 0xde1b2802d0692 0x19a42bd876b0111) (w 0xdac530873d00a2 0xd244ed831d00fe 0x136404d405586c6 0x230407a835a8113)) (q (w 0x71432c821d0ca2 0x1cbc16182d7026a 0x1fcc4de8d9914b6 0x1f4404987af0112) (w 0x19a436285ef00aa 0x276c18e807f00a2 0xd941af802d0692 0xd6a044c02106c6))) (q (q (w 0x276441c83fb02de 0x8401b808903ea 0x1b1418e806f0036 0x341a489db00a2) (w 0x89c055401b8046 0x227444d8a4304c6 0xdac530873d104e 0xd244ed831d00fe)) (q (w 0x9c1ec84428043 0x76c51d829b1896 0x1c2c37e83d7119a 0xaac1578b8109c2) (w 0x1ebc3f9839f0586 0x7d4113822501b6 0x125c272817d0996 0x1b8402f8c371a7a)))) (w 0x1b144948989068a 0x276c18e807f00a2 0xb400d80210692 0x9e000800f001a))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1581242),(3,98967590600839),(5,6862909458775198285870),(6,102258474147872),(7,15772106807),(9,86),(10,70730204155676696490369066),(13,102258272747552),(14,8782530966035846037480816169443342),(16,70729244515129256667701295),(17,114),(18,106393515609144219029667872),(19,837732756368056352),(20,1058448726903808046),(22,16107651127),(23,1581243),(24,16108044469),(28,6899793932026177134622),(31,1288059732145463322),(32,132505043869742),(33,70730241049189036453937290),(34,1523798),(38,2150190451166623591223145204506647),(39,914293953456300074),(40,432),(41,1085496717980688430),(42,2332754435331308020672441090498594),(43,156547669236452464418905822690118446866454),(44,1080992561147805795),(45,16175005774),(47,16174653495),(48,442401),(49,132502762266769),(50,15704342561),(51,12482723873),(52,14698537160),(53,39880734487411562919534094223793209377),(54,132506923581647),(56,1360219033223684131),(57,193128923104871765245213884422),(59,156548666299545028595440071467502076837934),(60,2089335803480514048811931305107488),(62,62266764097610463937036319),(63,203417369485362),(66,1002817873374779577945752330262),(69,193132550029904561722414415878),(71,61661895242363033078603911),(74,66194370739048437453832234),(75,33798507801783515874212154151055292171583620399110),(76,14698496157),(79,508942495779250208),(80,5866582565134872797217),(81,120410416414874),(82,725166961315684491),(83,13577312604388730609711),(84,132505983500321),(92,1974465),(93,120407060594834),(94,156546505452079246850470126818318499446812),(95,119307615756342),(96,277330306792363168098576302114),(97,517967838720729139),(98,14161666199),(100,132504104468526),(102,1085486271345197214),(103,986376289861714073),(104,8080070268882895757334),(105,10670751790),(106,391843406298734618),(107,14563565622),(108,134700644655253),(110,6288294727676311582168549293482031),(111,292759817054060569),(115,91277847448042775972798509),(123,131955220480054),(124,132501754798110),(130,792663774342791190),(131,409845160357314579),(132,106113475657761),(134,105563586494497),(135,14698586316),(136,517972787999858726),(138,3506368),(139,1085496717980836020),(140,58830449360938),(141,517972787932028935),(144,7969808679346279465096),(145,1058433884033695790),(146,129204227285038),(153,120960105144491),(156,70730204155719030103605295),(161,3858282108536589581857312142223896106030522383),(167,58830448975883),(170,7084391984306607669281),(171,1360118426701742121),(172,66498004470788910746787873),(189,108816532138533191453835302),(190,35738154893344),(197,7600770183187707256847),(199,102815948431406),(201,684596077466869831),(204,14027391085),(205,103367400738063144695619599),(207,1288047087694594070),(208,1288047087694594062),(209,10551893424771143294983),(210,50033148305437),(211,355810211233259546),(212,129205167022126),(220,869220019064791064),(221,1080984319642722416),(222,38882251633620000226278907387845099559),(224,14026506272),(226,11812519982),(229,132504104607790),(231,129205167005742),(233,1085496717980680239),(238,1053936882281431087),(242,102815008645166),(243,97318121644078),(245,15906218030),(248,132503701921838),(254,12765664863547799822362),(255,94018043199622),(256,842257802512646278),(257,124804368777350),(258,11409891374),(259,14905419600110310195234),(262,70730204155719026278400026),(264,11409604654),(265,8670987639222432776239),(267,8043618172533098151950),(268,129208187003033),(269,102814673100846),(272,71032730812578761746235438),(279,50183103177285430466226859415423017004),(280,8892389113697733541935),(286,8670987648569691291695),(291,58035080966592741018812449),(292,1053956123802296367),(294,62129386946608),(297,98967590600750),(298,3247018814125625311254),(299,856725237389638826925274611738),(307,1053945129088679983),(308,10994520702001000833034),(309,132502493650990),(311,8043708220888427716633),(312,129205167063086),(313,927820691297132586),(315,132503299301529),(316,842267148361449518),(319,3691241495),(320,8855085709465080946720),(321,1053947873706115122),(327,8670866033784344625198),(329,8855085709464812511264),(334,70729835063185730029289519),(335,11806425149669825126432),(336,10671570977),(338,1085496717510836369),(350,12550496302),(351,6899793888045712023582),(352,129205166719022),(355,132502292406318),(365,8634071641874446803144),(369,2271877482961575959455378239143952),(379,129205166882862),(380,4126125165187520389393436947090803875570352162),(381,65890700316498841330507798),(386,103367400792108542871592982),(388,1657386792527724592),(389,57494912166266088324134390370190745626),(396,1657386792527921200),(400,156547669236558932703114722015737167478815),(401,143617366974359995321851920390),(402,1080925486978555926),(404,17594266599438),(405,12081062034),(406,6174736416),(414,396364600662482975),(417,752164366870962246),(418,413),(420,420),(422,132505983983792),(436,11806208973589042167833),(437,416),(440,8043708244529739661342),(447,428),(457,424),(462,12987588811659330912368),(470,594273484366381774987793268767),(481,1058470170803527726),(486,50033617788953),(491,132502695165982),(494,6937123884340047380452213776637977),(495,1794261),(496,14228750536),(498,17594266632214),(499,1657386792527601681),(505,65892286858094620319531040),(508,5906235424),(509,517972787932479526),(516,202317723639856),(517,15839404232),(518,1837523629521952844),(519,63779392733266),(521,6174670880),(529,481918149437308975),(532,134156526633132),(536,32156849903345165088026223914452236448469449179167),(538,93695994163116321102151711),(541,14698537099),(542,15772278923),(544,995415378242396298),(547,47834259308566),(549,3858185466848698294028083097479201133080797199),(553,1855545174051389472),(554,13893214406),(556,517972787932512298),(557,26391433527334),(558,3394610784961363705887),(561,463901001410535438),(564,355810211233259542),(565,3357663223379833077775),(566,264949393471234821048244518918),(567,50032946708506),(568,1823976541990764550),(571,391856603189739542),(572,34760565381070958293868591),(579,846785747288953183204089978911),(587,292764765259038737),(590,409860003831472150),(593,864774697177841687),(598,463901001343385614),(601,50583642456090),(603,1585317101915709472),(607,517964540790104090),(611,199018785882147),(612,106394327545113238296772640),(613,35737886392352),(621,8634062628074497917066),(622,3408064),(628,106113475756062),(629,8080367507011749019670),(637,8043708243432174190624),(644,30226429398166602210934808),(645,267919560966108526460150633889908909287297848044683295),(647,129757070590152),(654,7600707124545580163098),(656,1558295504352788506),(673,481917599077490714),(678,4594110059563465895698507691254160013154926598),(683,1625818158386462726),(684,1085497266461343889),(685,12765628834750780792858),(686,12765628834200420605963),(688,1012721393541430119660534218762),(689,30225543778783187941187601),(690,117269752556261899925921871),(694,1072086299564918101250582765585),(695,13577312604387119996975),(696,48383813427217),(697,120410416431258),(699,7018253522754801600073995938955290),(704,130307833077937),(705,12618090910408166268950),(711,347),(713,129205166882955),(727,166029410197518),(729,517973337956999210),(751,1085496717980688557),(752,120410617741466),(756,132505379938511),(757,12550774954),(771,704545),(772,98967590625448),(773,11142342363015744405542),(775,108207494796490164559937583),(776,1085497267266920593),(777,1085496717980942542),(779,24832065637),(781,101716369694873),(788,132506923401294),(790,121510599196879),(792,16376537323),(793,98967926169768),(794,11409866798),(802,116562259992721),(803,98967590600871),(805,1841990940500246534),(808,1751918947952836614),(809,11437499269896189689875),(815,15089887040847405711394),(819,3514655),(820,3547451),(825,1085495068377948360),(826,6288294709540321106910483858055195),(828,129207314800794),(833,132506923434153),(835,927847081589350431),(836,2028377149487147582856308617043978),(839,2914878324013321682975),(841,5866771764703908732982),(842,14794739135668052885538),(844,7084067697090454093866),(845,14765416594),(848,3186987),(849,129757070581915),(851,11142914320168420458531),(852,32946032782360415232712738),(853,8855419053354955046941),(855,10201383001),(857,864793943195303969),(859,111832242766699426004688923),(861,1080969474289303585),(863,1824012830304206920),(866,3547447),(872,14942272545964605792262),(874,17531121683048928624328710),(875,255045873156951779398740230154),(879,80273610948709),(882,15089589791726120427526),(883,3547457),(885,411077715827796721407849408258558233034758),(886,14942074387581001416719),(887,14351814606019314769930),(893,3813583975953095399874167421898407295639011343),(894,14942272559708702466054),(898,3481935),(899,3514703),(904,475388622307086762605864542222),(908,3514711),(914,3514715),(915,34156139364758386114945066),(919,1414163272303001611),(921,8634058125025498710151),(926,3449191),(927,3481959),(935,14698537165),(938,1080994218401956027),(945,2332742054721878693805620354924578),(946,842260551895662620),(948,4243161013453393764378),(949,492747977225853128264794927620303740010530),(950,102815008768147),(953,1053922586415644778),(957,10551929453568162258970),(958,3925385819705789055908942782879184890057973787),(959,1053963273715146890),(964,1053944578527281198),(965,116562125734033),(966,132502560841774),(967,1072086299564922611997035716622),(969,247613398103517349159771635746),(977,1148624501472269723853804686489857121245683730),(981,65890700316498842874019871),(982,810742502202146832),(1007,14564319433),(1022,1053947870619107366),(1032,12322906976431257542670),(1037,62128313196576),(1046,927821796849270862),(1048,7600923336362504347690),(1059,87421510426759),(1063,14698373277),(1069,8855364983772758269967),(1105,120410080493714),(1118,916146359275120907338318757918),(1131,98967590600806),(1133,1053941280395296874),(1145,1080969473349263407),(1148,86868264411159),(1149,13893189833),(1160,35737819283481),(1172,3547423),(1174,11142297321521979711530),(1176,11806425149669892284448),(1177,1080983767806247005),(1178,1085496717980688523),(1184,87971601784967),(1188,11142315338119512449038),(1191,1080977173152145472),(1194,132506923581642),(1197,3514721),(1202,3449143),(1204,12618500774807896514642),(1209,8043645190834743615543),(1213,3481903),(1214,981886976972283931),(1220,3547439),(1233,120409073901718),(1235,842260551895662682),(1238,64473683330876377718920003313610309666),(1240,3416411),(1241,11437373171306787553299),(1242,1612345298024603689),(1246,837755299443515453),(1248,128650578780214),(1250,8633787858466026315806),(1257,1080983221473689744),(1260,203417369329699),(1261,3449203),(1263,132502963200105),(1265,8634062630277010899082),(1267,119852807610407),(1270,102816753819802),(1275,29922832695026112912244742),(1277,3416435),(1283,13726043985930529177650),(1285,87421510418571),(1286,114363102060679),(1291,13355960682153647882282),(1296,13208332681418425950255),(1297,227),(1298,129207784136843),(1302,1747458235386396716),(1304,132506923581610),(1313,1053947873639292992),(1314,14765433011),(1315,958557),(1318,3481963),(1326,716158662817660982),(1327,80273610948654),(1328,3416427),(1331,132505044328583),(1332,120410483581133),(1337,648548036309671951),(1350,134702725243050),(1353,1504264403250921486),(1356,109412145684615),(1370,13726043985930529439826),(1374,1053944571010342955),(1378,113259898937422),(1383,891425031278863905493223014470),(1384,1802421),(1386,11437373169657520209951),(1388,1933493),(1390,102816283877533),(1393,96718234826095207838384153),(1394,8043483057952845250653),(1397,1053925882802675799),(1408,1585329197416046624),(1418,12550832298),(1419,10552235715936553009183),(1432,132506990485703),(1440,130305953980587),(1441,1378133375638200343),(1443,12618090908207934595091),(1446,16175161564),(1456,120960977633482),(1463,534854176828936409132123234440),(1472,122105197422654854925770786),(1482,893021),(1483,111829881547431942942285874),(1489,98967590600758),(1496,120409073991837),(1502,10551929453568162258958),(1506,129206509478033),(1518,120407194804371),(1523,120411087610010),(1524,1053962173465280650),(1525,842260551895662646),(1526,8670987648019868237962),(1527,8634058098081557733406),(1534,28723126303),(1538,12550750355),(1543,16443138194),(1546,98416425255046),(1559,11031603344631304355874),(1564,132504104665261),(1572,120410684514451),(1573,120410080534685),(1578,14564253830),(1586,12617969311018801094687),(1587,105563720646689),(1591,7600923336362504347663),(1602,864790096045736000),(1604,7084391984856363483200),(1606,123323641973908741550309414),(1607,129207784399021),(1610,131955220938833),(1617,806231754809622662),(1638,13355929156955920621615),(1643,1053962173465305226),(1646,131955220422710),(1650,927828388281180175),(1657,87421443252359),(1658,12322888959833657434129),(1664,108202698242195238399959087),(1668,8634058125027646193798),(1699,113254932537383),(1702,11437373169657520111647),(1720,102815075917981),(1722,747805852612901954708832616486),(1724,6789090952341407989849),(1740,292766414593589277),(1743,35738154827808),(1749,132505044066449),(1753,508942496047685664),(1764,119852807479319),(1771,105563586428961),(1776,1080962878159519856),(1783,105563720744993),(1784,981890282352779328),(1791,108203104088588605979025455),(1795,134156526633141),(1827,128653061865561),(1835,1585329197147217937),(1838,105563720712225),(1842,12987016784682498129949),(1844,927847086958428193),(1846,105563720302625),(1849,113262583144512),(1852,109412029908202684592807978),(1859,8855279415932480438384),(1864,981890282486972449),(1875,132506923376816),(1876,1080977170870444062),(1883,79167991635984),(1887,131948911910951),(1924,12765664862997775466522),(1936,12550873258),(1939,11812552750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2524997 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1b1411384350025 0x27dc3b5403780a2 0x19d41d082251072 0x150c211813b027e) (w 0x262401b88e504c6 0xdac53080510d8a 0xd244ed831d00fe 0x19441d9872e806f)) (q (w 0x4c07a89b300f2 0x3741ad883d135a 0x19a43628989044e 0x276c18e807f00a2) (w 0x2ec466406f8692 0x640d586fd01f6 0x81c4a4845b03b2 0x4ac1d083b3137a))) (q (q (w 0x1f4413185430846 0xf5c03788e51072 0xd7c1b28363006e 0xc7403f8021004e) (w 0x17c2f7800f0002 0xd244ed80511312 0x8c00d802d001a 0x16cc14b838a801b)) (q (w 0x26d43ba869504be 0x226c5218339140e 0x19a4413889d0506 0x276c03f873d00a2) (w 0x19c006401b8692 0x3c010800a804f 0x2b541eb8001036a 0x1443628027063a)))) (q (q (q (w 0xb402f800d0c0e 0x17c56a83d70142 0x181c02886c5005a 0x2e013831d001a) (w 0x2840fb80551cd9 0x2c00d83b50716 0x1443348027063a 0x19401685ef0002)) (q (w 0x2e011800d001e 0x34a006c58f1e11 0xf7c3c5400f8016 0x17142e783e70f3e) (w 0x4a00dc8770872 0x21b41f281a10896 0x1c943b0801b12fa 0x20045fe83450cce))) (q (q (w 0x44328863103e 0x16d451184670016 0xc846cf401b801e 0x4442dd85a70be6) (w 0x1e2447d821d0842 0x43c1f0836b14c2 0x218c00088650e9e 0x21d443b886f103e)) (q (w 0x21cc4e0843b0016 0x1de2010c01b0016 0x14d42ae8ab50c96 0x276c22e84b501d6) (w 0x46c435849d0692 0x218c010821710da 0x1c944e08875103e 0x200400d887306fe))))) (q (q (q (q (w 0x8c00580d30016 0x18200dc00b00c2 0x34245f440218016 0x2c06b805a804f) (w 0x6c016c4670046 0x25f40a1819e8037 0x8f44d8866710da 0x288c26e837f0e22)) (q (w 0x18440f886308ce 0x219443b82d31002 0x16d400d800b0002 0x26240ab40378046) (w 0x1446d9809f0642 0x184437881f1382 0x4432802310ea 0x6c55e887710c6))) (q (q (w 0x2c40080370016 0x1ddc5034037805a 0x20403d86ed0646 0x19e005886280ab) (w 0x3c241c381450f45 0x11421e82130842 0x367c392839f0742 0x21cc43682d306fe)) (q (w 0x4432886f10ee 0x6c11e80670016 0x312c436406f9446 0x4643f081bd0842) (w 0x21d41698d9908b6 0x219443b89c1157a 0x6c01b800b0002 0xb4011806700de)))) (q (q (q (w 0x200200dc00b00c2 0x2c000886500fa 0x2d82016c0230036 0x3c01640378842) (w 0xe84229879280cf 0x13fc28083370486 0x27c6d9824d068a 0x3374169804501ee)) (q (w 0x218c40f886f10ee 0x19c005800110ca 0x37c425f40678036 0x184033406f912a) (w 0x18c1eb40678016 0x2c030802c80f3 0x19a007c00f005b 0xc143e8407d83a6))) (q (q (w 0x6b203fc7c70f96 0x33d43cf81d90d26 0x21cc0168a5d008a 0x6c43483930e0a) (w 0x367a044c00f0016 0x1dac2e0844d0d52 0x270443a8abd199a 0x1f0406f836903a6)) (q (w 0xe4c3708a4d0112 0x842f78a23068a 0x207c431800110ca 0x3c005806710de) (w 0x246679802c8113 0x14cc67a8b4d045d 0x262438283370742 0xe4c24b8d9f0826)))))) (q (q (q (q (q (w 0xb44245804500a2 0x219401080910f3e 0x21a403388630002 0x224007800b0036) (w 0x9bc11880428043 0x15c43cf80631446 0x843e080450a06 0x21a40448003000a)) (q (w 0xb4033801b0016 0x277c2cd4021801e 0x270443a8abd0b7a 0x19c43583e900fa) (w 0x1cfc43988691446 0x367c1618393149a 0x18400d88630746 0x1f84005800110ca))) (q (q (w 0x8c005800f0042 0x1a6a005c3810003 0xe641ca80c70a4e 0x6e0178000801f) (w 0x421c8a230785 0x288c00785cc8043 0x10a2007c0010352 0x2ec4000402d981e)) (q (w 0x10e0e181b8805f 0x412022c3990001 0x7bc1cb81e70622 0x391c30d803d16de) (w 0x3cc09580d109fa 0x24a443a88150ef6 0x18246f7801300a2 0x353201ec001031e)))) (q (q (q (w 0x1b9432f801906be 0x1dec5de80d1081a 0x1fcc47c85d10ba6 0x16fc263887311aa) (w 0x1b14494869908b2 0x4c1c98a4d00a2 0x18e21088fa8033 0x1162033cdef0032)) (q (w 0x15ca031c81300c6 0x1dec22c812b0842 0x18c033887711ce 0x9640288929007a) (w 0x37bc034801307be 0x182411b801b109e 0x3c3a7875515b2 0x228a01ec001031e))) (q (q (w 0x40dd88e7009e 0x18e0d48000809f 0x2033c1690001 0x59c000406982ba) (w 0x2260b1800080fb 0x2048c1510001 0xe54000409382be 0x2861cd80008137)) (q (w 0x9a2055c3970001 0x63c00040b58016 0x31e13a80008177 0x2068c9a70001) (w 0x2fac00040d3951a 0x37e4d1800081bb 0x2070cc050001 0x2c36a40e58436))))) (q (q (q (q (w 0x3de644800081eb 0x2d0a07fc2210001 0x27b400041018016 0x4160058d748207) (w 0x2085c2010001 0x1d94000410f82aa 0x47674380008227 0x208fcf210001)) (q (w 0xbdc0004127962a 0x4b613380008253 0x2029c0530001 0x164c000412f839e) (w 0x4d63aa80008263 0x209bc1590001 0x9c4000413b991e 0x50e3b68000827f))) (q (q (w 0x20a2cadd0001 0x17ac00041478bbe 0xe601c80008293 0x20a5c28f0001) (w 0x2c191414d857a 0xa6014800082a3 0x20a9cd710001 0x9e400041558d66)) (q (w 0x5660f8800082af 0x13a20adc1e50001 0xafc000415d8016 0x586160800082bf) (w 0x1bea000c9350001 0x2c02641638016 0x1de0058076809b 0x15205ec00b0179)))) (q (q (q (w 0x10c4461400b8016 0x20f440a88b511ca 0xd14396851111d6 0xdfc38c83930e0a) (w 0x4ca02ac03d001e 0x132a099c0990a92 0x20ac2fa820706be 0x104c35f889110d2)) (q (w 0x14cc28084ff1602 0x8dc0098b61075a 0x174c2108ad90c12 0x4642e785890ba2) (w 0xd14396857b0b66 0xdc00c416584b2 0x22cc14f8b010a66 0x1b840b288731136))) (q (q (w 0x96400d83450e5a 0x4cc1ef80550176 0x2e542d94019807a 0x6440488131602) (w 0xf412c83450e5a 0x2c5c027401980aa 0x24a443b88170026 0x15400c825900a2)) (q (w 0x116421080988033 0x640328def1cda 0x6600d800f04b2 0x49a01bc20504a5) (w 0xf63a7813515b2 0x140427f850b10d1 0x1cb41d6877b11f2 0x1c140288929068a))))))) (q (q (q (q (q (q (w 0xdfc38c83930e7e 0x367c4a7404f87ca 0x174c145828d0612 0x187202ac3450ec2) (w 0x3a405780b11382 0x1444027801280cb 0x37bc01e80450256 0xfc43b404f805e)) (q (w 0x4ac0288929009e 0xfe0178def008a 0x13e2998ad1024d 0xfc40b88091602) (w 0x1cb40178def007a 0x12407a403d868a 0x6c00c803c807f 0xf8200cc023001e))) (q (q (w 0xf62f48a6714d2 0x64029ca2300a5 0x17a462a847e8133 0x2e40668be7007a) (w 0xf7c01e40af8032 0x19c21d801903fe 0x35405f403d815e 0x72c0ac83d7019a)) (q (w 0x2bc095803d1e4e 0xf600c80230026 0x10401e810918cd 0x32c055403d8032) (w 0x19e07284db13c6 0xb1a057c099007a 0x21d443483e90686 0x14741f2877b11f2)))) (q (q (q (w 0x4ac1eb80511252 0x8c0098159015e 0x6604c803d0032 0x4246f7806900cd) (w 0x6604c803d0032 0x21a201ec7330389 0x19e439886d1cf2 0x26a04cca2501fd)) (q (w 0xb60a480e1005a 0x372204dc4fd0241 0xdfc1f287251e12 0x3440640af8026) (w 0x1084094812b015e 0x4c51180630b9a 0x20cc2a688d0801b 0xf8c1618447096a))) (q (q (w 0x9c5f48011007a 0x2ef417d80470a02 0x144494834501e6 0x11e1a489db0c2e) (w 0x2e5c058c3110155 0x534023887510da 0x11e1a489db0026 0x12d45cb80c302a1)) (q (w 0x3c440f88751382 0x6840258dc901d6 0x11c057819f0ef6 0x276c02889290026) (w 0x2c445e40478692 0x4c23383f3008e 0x11e006834913b6 0x192c237840d1cad))))) (q (q (q (q (w 0x3c440f88770116 0x6840258dc901d6 0x4c057819f0ef6 0xd1439680511252) (w 0x12e1a489db0c2e 0x12d425f8a47081d 0x4ac025880d138a 0x4c00683f3008e)) (q (w 0x3fa006c4670046 0x11e511809901ca 0x15ec05586b70231 0x9641a489db116a) (w 0x2332025c0451166 0x22e45688d10a16 0x1df4473848710ed 0x22c25a89d90096))) (q (q (w 0xeb4185850109fe 0x1cfc4ed80130c2e 0x1cb438387190e4a 0xdfc1c983491252) (w 0x340238051068a 0x1aac40d87e88117 0x22e04580228133 0x204402480550169)) (q (w 0x1c1c5268e790d42 0xdfc1c980230aca 0x205440683f90826 0x203c40488131d52) (w 0x11c00d808b102e 0x4a02ac019001a 0x144494812b0616 0xfa045c37f0e4a)))) (q (q (q (w 0x1dc08d80b70ba6 0x2a4c29085bb0232 0x204c40a880d138a 0x205c407880917de) (w 0x1c1c3928a4d0116 0x34023837f0726 0x6402a80230256 0x5840478036801b)) (q (w 0x11c0928063178a 0x10c72e8def18ce 0xde00681b50032 0xfe0af815d1009) (w 0xac123809b0679 0x2fa401e803307c6 0x1ac734814d004e 0x3a4472e8c67104e))) (q (q (w 0x10c0e380371cda 0x6d43038061007e 0x14c006c019001a 0x2fc3d580128067) (w 0xf5c02d802309fa 0x340ac801908ce 0x18e40698126806f 0x6d40648c66807f)) (q (w 0xde0068041006e 0x58c56786e50e95 0x68c1f4857b08ee 0x23344678dc9177a) (w 0x1c6443688ad1066 0x276c30b83930e7e 0x24a4009830b0692 0x1061bf872500a2)))))) (q (q (q (q (q (w 0x103432580830ac1 0x12c25b896913b2 0x10425a813d0282 0x185c38c83450e5a) (w 0xc2c095834913b6 0x1c9402889290026 0x5642f783d706fe 0xdc00680190046)) (q (w 0xc1401140338066 0xe41bf80f30e32 0x39b47488c671cd2 0x6d430380610192) (w 0x6400680370066 0x6629c84be801b 0x5345f48a99004d 0x11f416d877e8067))) (q (q (w 0x1604205403799ae 0x9c01e8cd7006e 0xe629c855a806f 0x55201ec0fb02ad) (w 0x54c08681af1282 0x48a020c1b50036 0xa60d880330052 0x6645680190fd1)) (q (w 0x29347238a170d5d 0x8c009839309d6 0x84452f825917ba 0x108406d80210876) (w 0x3403e81b30ae6 0x840e08a0c8043 0x6cc062852d0a66 0x32010c00d00fa)))) (q (q (q (w 0x56c0ab89e31892 0x3c006807d008a 0x64c56240338042 0x10e009844709d6) (w 0x10a017c133005d 0x278c06f84ab01b6 0x3c0198003108e 0x3e006807d0042)) (q (w 0x4a45f4802b004d 0x9ba010c14d0366 0x6cc00640278a06 0x1fc01e80a08067) (w 0x56c01980db182a 0x84013837f0e32 0x8c0068013001e 0xf6013807e8067))) (q (q (w 0x211c0d980db0046 0x841bf80330e32 0x86007800d0026 0x7ac302801b061d) (w 0x4bc0318a230b8e 0x4fc23f809d027e 0xda014c0290296 0x3c014800d0112)) (q (w 0xa600680210112 0xce014800f008d 0x4ac0688ae503f9 0xde04980890122) (w 0x186c01a8d7909f5 0x39943e5403599e6 0xd4021c39d0f6e 0xc4214800701b2))))) (q (q (q (q (w 0xd61a2872d0122 0x173c25f8015119d 0x565688ad90a66 0xf606d80fd0079) (w 0x5401a826b000d 0x4ac00c82590176 0xdc01e80270122 0x4c1bf87190e4a)) (q (w 0x32540278412802b 0xd40ef8042806b 0x191a021c3450e5a 0x18d410281f304ee) (w 0x524021878d1e4e 0x4ac00c801b002a 0xf40d880270122 0xdfc39280370e32))) (q (q (w 0x3c01080290066 0x104011800d0026 0x19c43a400d801a 0x5612c8044801f) (w 0x199c0d0801707c9 0x1a46f7401786fe 0x3433c88308043 0xad4496818a8053)) (q (w 0x682019c2d30c16 0xdba020c329009a 0x8dc3668315079a 0x353464286d106b6) (w 0x4c09d877b01e6 0x31bc0408679112a 0x199c51185b50082 0x20141a48965022a)))) (q (q (q (w 0x219444d8227104e 0x15a021c00d0036 0x1ff42d3876304fe 0x89c021889d0c1e) (w 0x226c4328827112e 0xe4c39f801b100a 0xfcc0094043801a 0xb4c49680330cf2)) (q (w 0x25ec3478015001a 0x3402182d30726 0x16645a3800a808f 0xd143b080a70e4e) (w 0xe4c4bd860b05a6 0x1b5c07580848097 0x182c0258297040e 0x27c19b839312f6))) (q (q (w 0x14400e807b1b66 0xd143b082d30812 0x2e8c0098237002a 0x21a433c813b10da) (w 0x288c347804710e6 0x27ec08a87190cce 0x25ec038801b09ba 0x3402182d30726)) (q (w 0xa346178104808f 0x89c496829f0097 0x16d402388131002 0xe4c4bd80710dc2) (w 0x10246d9809f066e 0xd143b0804305a6 0xec14e4047801a 0xf7c21d80a30c8a)))))))) (q (q (q (q (q (q (q (w 0x1f443d7801307e6 0x1a3c12c892d0066 0xe4c4bd80710ac6 0x2b8c3b082d30812) (w 0x11400683450dc2 0x252019c043008e 0xf9443682590166 0x2c0328107008a)) (q (w 0x7401989c110ea 0x6c26e89fb00a2 0xcdc1c9897b00e2 0xb4c2048db3013e) (w 0x341a287610086 0x54496400b808e 0xb4c00588131002 0x341c9897b0086))) (q (q (w 0x2e043758d9e8017 0x3534042810706be 0x3784009823701e6 0x20433c813b11a2) (w 0x25ec4b2804110b6 0x4541c983490cce 0x205c46e88411446 0x3475f88e710ee)) (q (w 0x16d400d800b113e 0x3bc1d4846c803b 0xc940be82cb00ca 0x39c17c80bd0996) (w 0x27ec4bd873f0ec6 0x23ac26e839307f6 0x3afc44f801d00b2 0x237440b887711ce)))) (q (q (q (w 0x6c006800b1082 0xc541af83548017 0x9640cd84ac803b 0x3cc1ad83110142) (w 0x259408a87190c0e 0x3a4473682270692 0x6d472e8def019e 0x201400a860a8067)) (q (w 0xe4c4bd86bb0066 0x1847368033844e 0x2e00d800b001a 0x6d46f780cf1cb9) (w 0x4442c3846c8077 0x10403280ef0596 0xdfc333832908c6 0xd244b2801d13b6))) (q (q (w 0xaac3c7404383ee 0xb0c75340478562 0x18a428780290d1e 0x176c30983d704b2) (w 0x1b40a38a31022e 0x1bbc3a14029801a 0x8dc02b826502f6 0x17c5108c850ec6)) (q (w 0x225c44e8a43044e 0x201444d8865104e 0x1361c9873f0bde 0x1ec446d8dab1169) (w 0x20ac2ac8798809f 0x16cc2c387630b9e 0xb0c0278dff07f6 0x12b4496808700ea))))) (q (q (q (q (w 0x161c17c4053844e 0x132c2bd8dff01ce 0x21c03a82ad009e 0x89c02981f70086) (w 0xe4c39f897b0bde 0x11a2021c34913b6 0x1ebc6d588b304fe 0x20e446a88d70ada)) (q (w 0x10e028805f0086 0x8a422686511459 0x25ec15c85b30232 0xfb42ab404f8726) (w 0x13c15583fb02f6 0x2b40a782cb058a 0x69c23480870d1e 0x35c4e0887500b6))) (q (q (w 0x17bc021881f10e6 0x2002021c3930e7e 0xa4026804301f2 0x2c511800d0172) (w 0x199c2d780408053 0x1061c9897b06fe 0x904132864b1919 0x118c256806501de)) (q (w 0x16741a489db0652 0x10e1c9873f044e 0x2594113827f06b5 0x10a026c00d0692) (w 0x25ec2d780410af6 0x97406040418726 0x10e23184ad0482 0x8fc145889705c5)))) (q (q (q (w 0x23423184ad0772 0x118c16183cb18ce 0x13e1ae81b50bde 0xf2c18182ff0f59) (w 0x1c62a40539872 0x36ac02f805b08fe 0x14c63386870942 0xc54027808700ea)) (q (w 0xd641ad835d03f2 0x18407981b5044e 0x341a489650c0e 0x13e00d8e6c800f) (w 0x1e014800b000e 0x288c029c14707ad 0x11fc2508c6680ab 0xfec40483e30036))) (q (q (w 0x89c02a881508f2 0x181c03080071026 0x1e005800d0052 0x862005c0b10099) (w 0x2b8c05387d10b46 0x173c00588e71136 0x1d84370800715b2 0x2e00d800d068a)) (q (w 0x24c41b1804b0c15 0x89c014c2d31b66 0x203c4098817100a 0xcbc00d800b0ff6) (w 0x25ec1a286e1000e 0x2e2da800d0726 0x173c31c85a30631 0x12e1ae8ad90c4a)))))) (q (q (q (q (q (w 0x6c43282d31262 0x1c00580d710ee 0x341a287610dc2 0x4b41a08e068017) (w 0x1c006800b042a 0x136113845a8017 0x1561c9897b0569 0x1c05583410c61)) (q (w 0x3a432940578016 0xc0c53982b480b3 0x1140818259078a 0x19e08183c480c7) (w 0x974132821f0d11 0x25ec02a82b70652 0x2ef4009406b8726 0x1bb2036c37f0cce))) (q (q (w 0x16a02cc2af00b2 0x1ebc2508ad10c5a 0x1ac04380751166 0x1ae46a8839065e) (w 0x226c5c0805900d9 0x239403582c300ce 0xcbc41c88d51026 0xd244b2800b000e)) (q (w 0x13202cc00d00ae 0xd3402d406b802a 0xf5c5688041010e 0xb0c2f78215001a) (w 0x2c003805900d6 0x1b5a020c00d00ae 0xca4132825d00ca 0xe4c4bd8055056e)))) (q (q (q (w 0xfea02cc34913b6 0x10841f185c1008e 0x2194250847d08fe 0x1640318ce514e6) (w 0x29344bd8051065e 0x2004439886f0726 0x1682023c8751382 0x53c23886d7003e)) (q (w 0x199c19481a100ca 0x276c1c9873f06fe 0x1d8c2d0401f8692 0x2e0400f82af055a) (w 0xb0c0338865058a 0x20044e08875008e 0x10440f886f10e6 0x2c02b83930e7e))) (q (q (w 0x2e003832f001a 0x2841a3813703b9 0x2a45a68a450c82 0x1c10a800d0036) (w 0xcc00640078016 0x13c00d800700c2 0x2cc423f40078016 0x110427383e10bd2)) (q (w 0x190c31f852708ae 0x288c2ed800112aa 0x4ac13f83e48003 0x255200fc0070017) (w 0xce30985db0d46 0x740148053102d 0xd24370897b12ca 0x1fec2da83450726))))) (q (q (q (q (w 0x89c00d8805101e 0x288c006801f1026 0x11c4366836c803f 0x8dc00980eb01c6) (w 0x36cc19b804b1746 0x6c43282d3013e 0x1d840d0813b00f6 0xd141f280170cce)) (q (w 0x207c0958a2306fe 0x21dc00680d71002 0x5e00f80070002 0x209a00fc76307f5) (w 0x25a020c1f70d4e 0x46c15684cb0486 0xd2439e8dff13b6 0x89c00e801f04ba))) (q (q (w 0x10a023c0510d8a 0x7402382b705a6 0x100c02886c51312 0xfec1a4873d1bfe) (w 0x2e4016401d844e 0x7c12c801d100a 0x203c40a89c5044e 0x1c00588130ff6)) (q (w 0x281a005c017001a 0x24c46d98101066e 0xd244ed83450dc2 0x740668876803b) (w 0x21a406b89c110ca 0x1bb43bb86b9034e 0xd244ed83e500ca 0x24a4003812b0342)))) (q (q (q (w 0x207c00b800d00a2 0x2e00d800b1002 0x6c00580210075 0x4ac2b381fc802f) (w 0x1c64030800718ca 0x181c25a837f0e4a 0x2c00b8e910016 0x1da41b840178036)) (q (w 0x181c0958069101a 0x5c0058def000e 0x159c0768582803b 0x203400881fd00e6) (w 0x4ac034810f0092 0x1840038463009a 0xb4c0ea8def0ff6 0xdfc3928719100a))) (q (q (w 0x2c303800d102e 0x7423380171026 0x5c03c8dee800f 0x6c0058c67000e) (w 0x2e0ed8152800f 0x14008c32b0155 0x3dc0d28112802f 0x77c505401d81a2)) (q (w 0x2aa00fc1af0216 0x2600480219946 0x5e00b8007003e 0x2b1457580390f6d) (w 0x27c04c8ae312e6 0x95c01b8cf3073a 0x5c095807d041a 0x1c94003800d0016))))))) (q (q (q (q (q (w 0x144373837f12b6 0x253c2818254802f 0x7e73987c50946 0x8600381310041) (w 0x228c5a08ad90021 0x460108005008a 0x1c085803d0365 0x440a1837f0e32)) (q (w 0x4600380130262 0x5e0098031002d 0x279c013846b0f6d 0x262430580551a8e) (w 0x2fb2010c2d300a2 0xe7400f802104b2 0x1c944ad803719e6 0x4ac044807d06fe))) (q (q (w 0x3400580170022 0x2e5118013000e 0x23cc13982590069 0x6ba005c00d0016) (w 0x772008c1b3014a 0x2ac022832b042a 0x7e4b9886c802f 0x11409880c70491)) (q (w 0x86005800d0216 0xd6428184eb07b9 0xdfc38c84a30f8a 0xb643280510d8a) (w 0x8600381430041 0x226c43282270059 0x11142e1840a805b 0x18e201ac49f0bc2)))) (q (q (q (w 0x5141ae8419181e 0x7cc14989d30952 0x1140d7800d006a 0x283422a8481000e) (w 0x3140158013005a 0xc00281b301fa 0x2c003800d0042 0x12c448885088043)) (q (w 0xb4c24884bf065a 0x1b7c57284b308de 0x34407b811d003a 0x244044812b01ba) (w 0x15ba00ec07d0126 0x34241849f0332 0x1084784801e8057 0xe7404f802b08fa))) (q (q (w 0x1c94003800d19e6 0xd143b0837f12b6 0x1fca00fc01300de 0x279c1138495034a) (w 0x262437380291d6e 0x1034012402980a2 0x4b4144865f08a6 0xa42da80310656)) (q (w 0x1b9c0098345053e 0xd244ed861700a2 0x13241498281066e 0x2342012c37f12b6) (w 0x92014c933097e 0x74049800b003e 0xb4c02889890082 0x244009806f0052))))) (q (q (q (q (w 0x84095800700fa 0xa84003400b801a 0xda00fc00b003b 0x4341bf8cf30e4a) (w 0x181c03e80911bae 0x2c003801f0043 0x76010801c8017 0x114085805d1145)) (q (w 0x1ebc23c87b0803f 0x3c13982d10f4a 0x4409c8015001f 0xdac530810b0262) (w 0x1c006801f0026 0x2600480068023 0x184456c86830c65 0x5615285db1462))) (q (q (w 0x1f4a004c0090021 0x463e087d108f2 0xbc00a81f3035d 0x211c003800b1446) (w 0x288c30980070012 0xc00680170016 0x1902001c009000a 0x18bc31587df0ce6)) (q (w 0xc002c46700b6 0x156c3b940038016 0x2b941bf87250066 0x4ac068882d0406) (w 0x1f404980910112 0xc000800a8013 0x22542bb889c8003 0xe443a40159122)))) (q (q (q (w 0x5e43487e110da 0x14cc68084bf1199 0x47c01f869b0b46 0x33cc27d84fd025a) (w 0x1cf400c80270022 0x96400b805f0692 0x9c0088cf3001e 0xdac53080130032)) (q (w 0x41bf8725002a 0x4ac005800d0012 0xc03e80930122 0x140054001800e) (w 0x7400340018002 0x11801b0002 0x0 0x0))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  intro h31 h48 h55 h59 h61 h71 h91 h94 h95 h97 h112 h123 h124 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u124 (R u123 Z3045 123) 124) 127)
  have u115 := (R u127 (R u124 (R u123 Z3049 123) 124) 127)
  have u107 := (R u127 (R u124 (R u123 Z3050 123) 124) 127)
  have good : Claims4 f s2524997 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3964 u91 91),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R u65 Z864 65) 82),(R u34 Z1801 34),Z2897⟩,⟨⟨Z317,Z4055,Z317,Z317⟩,Z1070,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3456⟩,⟨(R (R Z562 u91 91) u107 107),Z1227,(R u48 Z2228 48),Z3682⟩,⟨Z702,Z1447,Z2513,Z3868⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z3984 u91 91),(R u1 Z104 1),(R u1 Z104 1)⟩,Z924,Z1852,(R (R Z2991 u60 60) u62 62)⟩,⟨⟨(R Z401 u71 71),(R Z4076 u121 121),(R Z401 u71 71),(R Z401 u71 71)⟩,(R u82 Z1114 82),Z2047,Z3517⟩,⟨Z613,Z1254,(R Z2302 u61 61),Z3735⟩,⟨(R Z748 u31 31),Z1502,(R (R Z2620 u55 55) u59 59),Z3902⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4009,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 Z983 18),(R Z1900 u97 97),(R (R u126 (R (R Z3226 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z443 65),(R (R Z4118 u107 107) u115 115),(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),Z2089,Z3577⟩,⟨Z633,(R u82 Z1323 82),(R u126 Z2361 126),Z3791⟩,⟨Z783,(R Z1631 u31 31),(R (R Z2726 u55 55) u61 61),(R Z3923 u91 91)⟩⟩,⟨⟨⟨Z275,(R Z4031 u121 121),Z275,Z275⟩,Z1037,(R u98 Z1948 98),Z3331⟩,⟨⟨Z518,(R Z4147 u121 121),Z518,Z518⟩,Z1202,(R u98 Z2154 98),Z3614⟩,⟨Z657,Z1397,(R u63 Z2401 63),Z3826⟩,⟨Z809,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u126 Z2787 126),(R Z3944 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3969,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z901 82),(R u34 Z1813 34),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z322,Z4060,Z322,Z322⟩,Z1076,(R u48 Z2019 48),Z3464⟩,⟨Z571,Z1231,(R Z2247 u60 60),Z3690⟩,⟨(R Z718 u94 94),Z1464,(R u34 (R u18 Z2560 18) 34),Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3988,(R u65 Z128 65),(R u65 Z128 65)⟩,Z936,Z1867,(R u124 (R u123 Z3099 123) 124)⟩,⟨⟨Z405,(R Z4097 u121 121),Z405,Z405⟩,Z1129,(R Z2063 u112 112),Z3538⟩,⟨Z617,(R (R Z1283 u91 91) u121 121),Z2320,Z3749⟩,⟨(R (R Z771 u71 71) u95 95),Z1512,(R Z2671 u60 60),Z3908⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4017 u91 91),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z998 82),(R u34 Z1906 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨(R u65 Z450 65),Z4125,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1186,(R (R (R Z2116 u97 97) u107 107) u121 121),Z3582⟩,⟨Z640,(R Z1337 u94 94),(R u126 Z2365 126),Z3799⟩,⟨(R u48 Z790 48),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2750 u119 119) u125 125),(R Z3929 u107 107)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z4038 u91 91),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1044,Z1959,Z3339⟩,⟨⟨Z524,(R (R Z4155 u115 115) u121 121),Z524,Z524⟩,Z1212,(R u98 Z2161 98),Z3620⟩,⟨Z663,Z1406,(R u48 Z2450 48),Z3832⟩,⟨Z817,Z1763,Z2795,Z3949⟩⟩⟩,⟨⟨⟨⟨Z88,Z3974,Z88,Z88⟩,(R u82 Z907 82),(R u98 Z1827 98),(R Z2911 u128 128)⟩,⟨⟨Z363,Z4067,Z363,Z363⟩,(R u18 Z1087 18),(R u48 Z2028 48),Z3488⟩,⟨Z593,Z1235,Z2276,Z3716⟩,⟨(R Z722 u94 94),(R (R Z1473 u31 31) u61 61),(R u98 (R u82 Z2586 82) 98),Z3886⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z3996 u107 107),(R Z165 u2 2),(R Z165 u2 2)⟩,Z949,Z1877,(R u124 (R u123 Z3106 123) 124)⟩,⟨⟨(R u1 Z421 1),Z4107,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1141,Z2070,Z3543⟩,⟨Z621,(R u18 Z1290 18),(R (R Z2328 u111 111) u125 125),Z3763⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),Z1606,(R u124 Z2693 124),Z3913⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4022,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1008 82),(R u34 Z1917 34),Z3317⟩,⟨⟨Z497,Z4129,Z497,Z497⟩,Z1190,(R u34 Z2125 34),Z3591⟩,⟨Z647,Z1355,(R u63 (R u48 Z2385 48) 63),Z3806⟩,⟨(R u48 Z795 48),(R u34 (R u1 Z1666 1) 34),Z2756,(R Z3934 u115 115)⟩⟩,⟨⟨⟨Z303,(R Z4043 u91 91),Z303,Z303⟩,Z1052,(R Z1979 u55 55),Z3385⟩,⟨Z530,Z1216,Z2179,Z3637⟩,⟨Z669,Z1432,(R u48 Z2457 48),Z3842⟩,⟨(R Z828 u112 112),Z1768,Z2871,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3978 u121 121),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z914 82),(R u98 Z1837 98),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z391,Z4072,Z391,Z391⟩,(R u18 Z1095 18),Z2040,Z3495⟩,⟨Z598,Z1245,Z2294,Z3722⟩,⟨Z726,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2604,Z3898⟩⟩,⟨⟨⟨Z184,(R Z4005 u115 115),Z184,Z184⟩,(R u18 Z971 18),Z1892,(R (R u124 Z3123 124) u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z4111 u121 121),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1155 u31 31) u55 55),Z2080,Z3560⟩,⟨Z628,(R u18 Z1303 18),(R u48 Z2333 48),Z3774⟩,⟨Z779,Z1623,Z2719,Z3919⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4027,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1023,(R u98 Z1937 98),Z3323⟩,⟨⟨(R Z510 u66 66),Z4143,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1197,(R u98 Z2145 98),Z3601⟩,⟨Z652,(R (R Z1366 u31 31) u59 59),(R u63 Z2394 63),Z3813⟩,⟨Z804,(R u98 Z1735 98),(R Z2779 u62 62),Z3940⟩⟩,⟨⟨⟨Z310,(R (R Z4047 u91 91) u121 121),Z310,Z310⟩,Z1063,(R (R Z2005 u111 111) u119 119),Z3422⟩,⟨Z534,Z1223,(R Z2195 u59 59),Z3644⟩,⟨Z681,(R u124 Z1438 124),Z2488,Z3849⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R (R Z1793 u97 97) u107 107) u115 115),(R Z2880 u55 55),(R Z3958 u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3965,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),Z2898⟩,⟨⟨Z318,Z4057,Z318,Z318⟩,Z1071,Z2011,Z3460⟩,⟨(R (R Z563 u91 91) u107 107),Z1228,(R u48 Z2230 48),Z3683⟩,⟨Z704,Z1452,(R (R (R Z2538 u97 97) u115 115) u121 121),Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3985,(R u65 Z116 65),(R u65 Z116 65)⟩,Z926,Z1854,(R u126 (R u124 Z3003 124) 126)⟩,⟨⟨(R Z402 u71 71),(R Z4081 u107 107),(R Z402 u71 71),(R Z402 u71 71)⟩,(R u82 Z1115 82),Z2053,Z3521⟩,⟨Z614,Z1256,Z2307,Z3737⟩,⟨(R Z749 u31 31),Z1503,Z2647,Z3903⟩⟩,⟨⟨⟨Z194,Z4010,Z194,Z194⟩,(R u18 Z985 18),(R Z1901 u97 97),(R (R u126 (R (R Z3227 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z446 65),(R Z4119 u107 107),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1182,Z2097,Z3578⟩,⟨Z634,(R u82 Z1328 82),Z2362,Z3793⟩,⟨(R u48 Z784 48),(R (R Z1653 u94 94) u95 95),Z2736,Z3924⟩⟩,⟨⟨⟨Z276,(R Z4034 u91 91),Z276,Z276⟩,Z1038,(R u98 Z1949 98),Z3333⟩,⟨⟨Z519,(R Z4148 u121 121),Z519,Z519⟩,Z1208,(R u98 Z2157 98),Z3617⟩,⟨Z658,Z1399,(R u63 Z2402 63),Z3829⟩,⟨Z811,Z1746,(R u126 Z2788 126),Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3970 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z902 82),(R u34 Z1814 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z323,Z4061,Z323,Z323⟩,(R u18 Z1077 18),(R u48 Z2020 48),Z3465⟩,⟨Z574,Z1232,(R u124 Z2265 124),Z3697⟩,⟨Z719,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3883⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3993,(R u65 Z129 65),(R u65 Z129 65)⟩,Z937,Z1868,(R u124 (R u123 Z3100 123) 124)⟩,⟨⟨Z406,(R Z4103 u107 107),Z406,Z406⟩,Z1130,Z2064,Z3539⟩,⟨Z618,(R (R Z1285 u91 91) u121 121),(R (R Z2323 u111 111) u125 125),Z3756⟩,⟨(R (R Z772 u71 71) u111 111),Z1514,(R Z2673 u60 60),Z3910⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4018,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z999 82),(R u34 Z1910 34),(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u65 Z452 65),Z4126,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1187,Z2117,Z3585⟩,⟨Z643,Z1343,(R u126 Z2374 126),Z3800⟩,⟨Z791,(R (R Z1657 u95 95) u128 128),(R Z2751 u125 125),Z3930⟩⟩,⟨⟨⟨(R Z298 u66 66),(R (R Z4039 u91 91) u107 107),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1046,Z1962,Z3341⟩,⟨⟨Z525,Z4158,Z525,Z525⟩,Z1213,(R u98 Z2163 98),Z3632⟩,⟨Z664,Z1411,(R u48 Z2452 48),Z3835⟩,⟨Z820,Z1764,(R u126 Z2799 126),(R Z3950 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z3975 u115 115),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z909 82),(R u98 Z1828 98),Z2922⟩,⟨⟨Z377,(R Z4068 u107 107),Z377,Z377⟩,(R u18 Z1088 18),(R u48 Z2029 48),Z3489⟩,⟨Z594,Z1236,Z2281,Z3718⟩,⟨(R Z723 u94 94),Z1490,(R u98 (R u82 Z2587 82) 98),Z3895⟩⟩,⟨⟨⟨Z172,Z3997,Z172,Z172⟩,(R (R Z965 u91 91) u115 115),Z1880,(R u124 Z3111 124)⟩,⟨⟨(R u1 Z423 1),(R Z4108 u115 115),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1151 u31 31) u55 55),Z2074,Z3547⟩,⟨Z622,(R u18 Z1293 18),Z2329,Z3764⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),Z1617,(R Z2696 u115 115),Z3914⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4023 u107 107),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1009 82),(R u34 Z1922 34),Z3318⟩,⟨⟨Z498,(R Z4130 u121 121),Z498,Z498⟩,Z1191,(R u34 Z2128 34),Z3594⟩,⟨Z648,(R Z1362 u31 31),(R u63 (R u48 Z2388 48) 63),Z3808⟩,⟨(R u48 Z796 48),(R u34 (R u1 Z1668 1) 34),Z2757,Z3935⟩⟩,⟨⟨⟨Z306,(R (R Z4044 u91 91) u115 115),Z306,Z306⟩,Z1053,(R Z1982 u55 55),Z3392⟩,⟨Z531,Z1217,Z2185,Z3639⟩,⟨Z671,(R u124 Z1433 124),(R u48 Z2458 48),Z3843⟩,⟨(R Z829 u112 112),Z1769,Z2872,(R Z3955 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3981,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1838 98),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z396,(R Z4073 u115 115),Z396,Z396⟩,(R u82 Z1103 82),Z2041,Z3496⟩,⟨Z600,Z1247,(R Z2297 u61 61),Z3726⟩,⟨Z729,(R (R Z1498 u94 94) u125 125),(R (R Z2615 u55 55) u59 59),Z3899⟩⟩,⟨⟨⟨Z185,(R Z4006 u115 115),Z185,Z185⟩,(R u18 Z972 18),Z1893,(R u126 Z3220 126)⟩,⟨⟨(R u65 Z437 65),(R Z4114 u107 107),(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1177 u95 95) u119 119),Z2083,Z3572⟩,⟨Z630,(R u18 Z1306 18),(R u48 Z2342 48),Z3786⟩,⟨Z780,(R Z1628 u31 31),(R (R Z2721 u55 55) u61 61),Z3920⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4028 u115 115),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1025,(R u98 Z1938 98),Z3325⟩,⟨⟨Z512,Z4144,Z512,Z512⟩,Z1199,(R u98 Z2148 98),Z3602⟩,⟨Z653,(R (R Z1367 u31 31) u59 59),(R u63 Z2396 63),Z3816⟩,⟨Z805,(R u98 Z1736 98),(R u126 Z2781 126),Z3941⟩⟩,⟨⟨⟨Z314,Z4050,Z314,Z314⟩,Z1064,(R (R Z2006 u71 71) u111 111),Z3437⟩,⟨Z539,Z1224,(R Z2196 u59 59),Z3651⟩,⟨Z691,(R u124 Z1439 124),Z2499,Z3854⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R (R Z1796 u97 97) u107 107) u115 115),(R Z2881 u55 55),Z3961⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3966,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z894 18),(R u34 Z1810 34),Z2901⟩,⟨⟨Z319,Z4058,Z319,Z319⟩,Z1072,(R u48 Z2013 48),Z3462⟩,⟨(R (R Z564 u91 91) u107 107),Z1229,(R u48 Z2236 48),Z3684⟩,⟨Z706,Z1453,(R u34 (R u18 Z2551 18) 34),Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3986,(R u65 Z117 65),(R u65 Z117 65)⟩,Z934,Z1860,(R u126 (R u124 Z3004 124) 126)⟩,⟨⟨(R Z403 u71 71),Z4083,(R Z403 u71 71),(R Z403 u71 71)⟩,(R u82 Z1121 82),Z2056,Z3524⟩,⟨Z615,Z1259,Z2309,Z3739⟩,⟨(R Z750 u31 31),Z1506,Z2653,Z3906⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4011 u121 121),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z986 18),(R Z1903 u97 97),(R u126 (R (R Z3228 u94 94) u125 125) 126)⟩,⟨⟨(R u65 Z447 65),(R Z4120 u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1184,(R (R (R Z2114 u97 97) u107 107) u121 121),Z3579⟩,⟨Z637,(R u82 Z1329 82),(R u126 Z2363 126),Z3794⟩,⟨(R u48 Z786 48),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2747 u119 119) u125 125),Z3925⟩⟩,⟨⟨⟨Z287,(R Z4035 u91 91),Z287,Z287⟩,Z1039,(R u98 Z1950 98),Z3335⟩,⟨⟨Z520,(R Z4153 u115 115),Z520,Z520⟩,Z1210,(R u98 Z2158 98),Z3618⟩,⟨Z659,Z1400,(R u48 Z2446 48),Z3830⟩,⟨Z814,Z1751,(R u126 Z2793 126),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3971,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z903 82),(R u34 Z1815 34),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z353,(R Z4062 u121 121),Z353,Z353⟩,(R u18 Z1081 18),Z2021,Z3467⟩,⟨Z584,Z1233,(R u124 Z2269 124),Z3703⟩,⟨(R Z720 u94 94),(R (R Z1470 u31 31) u61 61),(R u98 (R u82 Z2577 82) 98),Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3994,(R u65 Z130 65),(R u65 Z130 65)⟩,Z940,Z1872,(R u124 (R u123 Z3101 123) 124)⟩,⟨⟨(R u1 Z417 1),Z4104,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1132,Z2065,Z3540⟩,⟨Z619,(R (R Z1287 u91 91) u121 121),(R (R Z2325 u111 111) u125 125),Z3758⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1525 u62 62),(R u124 Z2690 124),Z3911⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4019,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1000 82),(R u34 Z1911 34),(R u63 Z3273 63)⟩,⟨⟨Z455,(R Z4127 u115 115),Z455,Z455⟩,Z1188,(R u34 Z2119 34),Z3586⟩,⟨Z645,Z1344,(R u126 Z2375 126),Z3803⟩,⟨(R u48 Z792 48),(R (R Z1658 u94 94) u128 128),(R (R Z2752 u119 119) u125 125),Z3932⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4040 u91 91),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1048,Z1965,Z3359⟩,⟨⟨Z528,(R Z4159 u121 121),Z528,Z528⟩,Z1214,Z2172,Z3633⟩,⟨Z665,(R Z1418 u60 60),(R u48 Z2453 48),Z3837⟩,⟨(R Z825 u112 112),Z1765,Z2802,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3976,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z910 82),(R u98 Z1829 98),Z2932⟩,⟨⟨Z378,Z4069,Z378,Z378⟩,(R u18 Z1089 18),(R u48 Z2031 48),Z3491⟩,⟨Z595,Z1239,Z2283,Z3719⟩,⟨Z724,(R (R (R Z1495 u94 94) u95 95) u125 125),Z2597,Z3896⟩⟩,⟨⟨⟨Z175,Z3998,Z175,Z175⟩,(R (R Z967 u91 91) u115 115),Z1881,(R u124 Z3112 124)⟩,⟨⟨(R u1 Z424 1),Z4109,(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1153 u31 31) u55 55),Z2076,Z3553⟩,⟨Z624,(R u18 Z1297 18),(R u48 Z2330 48),Z3765⟩,⟨Z777,Z1618,Z2700,(R Z3915 u121 121)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4024,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1010 82),(R u98 Z1932 98),Z3319⟩,⟨⟨(R Z507 u66 66),(R Z4141 u115 115),(R Z507 u66 66),(R Z507 u66 66)⟩,Z1192,(R u34 Z2131 34),Z3595⟩,⟨Z650,(R (R Z1363 u31 31) u59 59),(R u63 (R u48 Z2390 48) 63),Z3809⟩,⟨(R u48 Z797 48),(R u34 (R u1 Z1669 1) 34),Z2769,Z3936⟩⟩,⟨⟨⟨Z308,(R Z4045 u91 91),Z308,Z308⟩,Z1057,(R Z1983 u55 55),Z3395⟩,⟨Z532,Z1218,(R Z2191 u59 59),Z3641⟩,⟨Z677,(R u124 Z1436 124),(R u48 Z2459 48),Z3847⟩,⟨(R u18 (R u1 Z833 1) 18),Z1770,Z2875,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3982,(R u1 Z102 1),(R u1 Z102 1)⟩,Z917,(R u98 Z1839 98),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z399,Z4074,Z399,Z399⟩,(R u82 Z1108 82),Z2043,Z3498⟩,⟨Z611,Z1248,(R Z2299 u61 61),Z3730⟩,⟨Z735,(R (R Z1499 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3900⟩⟩,⟨⟨⟨Z187,Z4007,Z187,Z187⟩,(R u18 Z974 18),Z1894,(R (R u126 (R Z3224 u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z440 65),(R Z4116 u107 107),(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),Z2086,Z3574⟩,⟨Z631,(R u82 Z1316 82),(R u48 Z2344 48),Z3787⟩,⟨(R u48 Z781 48),(R Z1629 u31 31),(R (R Z2722 u55 55) u61 61),Z3921⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4029,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1027,(R u98 Z1942 98),Z3327⟩,⟨⟨Z513,Z4145,Z513,Z513⟩,Z1200,(R u98 Z2151 98),Z3603⟩,⟨Z654,Z1394,(R u63 Z2398 63),Z3817⟩,⟨Z806,(R u98 Z1739 98),Z2782,Z3942⟩⟩,⟨⟨⟨Z315,Z4053,Z315,Z315⟩,Z1065,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3441⟩,⟨Z543,Z1225,Z2223,Z3661⟩,⟨Z695,(R u124 Z1440 124),Z2511,Z3861⟩,⟨(R u82 (R u65 Z859 65) 82),Z1799,(R Z2883 u55 55),Z3962⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3967,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1811 34),Z2904⟩,⟨⟨Z320,(R Z4059 u115 115),Z320,Z320⟩,Z1074,(R u48 Z2016 48),Z3463⟩,⟨Z565,Z1230,(R u48 Z2241 48),Z3686⟩,⟨Z715,Z1455,(R u34 (R u18 Z2557 18) 34),Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3987,(R u65 Z118 65),(R u65 Z118 65)⟩,Z935,Z1866,(R u126 Z3010 126)⟩,⟨⟨(R Z404 u71 71),(R Z4091 u115 115),(R Z404 u71 71),(R Z404 u71 71)⟩,(R Z1126 u94 94),(R Z2059 u112 112),Z3536⟩,⟨Z616,Z1267,Z2311,Z3745⟩,⟨Z751,Z1508,Z2654,(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4012 u121 121),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z997 82),Z1905,(R u63 Z3235 63)⟩,⟨⟨(R u65 Z449 65),(R (R Z4121 u107 107) u121 121),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1185,(R (R Z2115 u97 97) u121 121),Z3581⟩,⟨Z638,(R u82 Z1334 82),Z2364,Z3797⟩,⟨(R u48 Z787 48),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2748 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨Z288,(R Z4036 u91 91),Z288,Z288⟩,Z1043,Z1958,Z3337⟩,⟨⟨Z522,(R Z4154 u115 115),Z522,Z522⟩,Z1211,(R u98 Z2160 98),Z3619⟩,⟨Z660,Z1402,(R u48 Z2448 48),Z3831⟩,⟨Z815,Z1754,(R u126 Z2794 126),Z3947⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3973,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z906 82),(R u98 Z1826 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z362,Z4065,Z362,Z362⟩,(R u18 Z1083 18),(R u48 Z2025 48),Z3473⟩,⟨Z588,Z1234,(R (R Z2271 u107 107) u112 112),Z3706⟩,⟨(R Z721 u94 94),(R (R Z1471 u31 31) u61 61),(R u98 (R u82 Z2583 82) 98),Z3885⟩⟩,⟨⟨⟨(R Z139 u71 71),(R Z3995 u107 107),(R Z139 u71 71),(R Z139 u71 71)⟩,Z941,Z1875,(R u124 (R u123 Z3105 123) 124)⟩,⟨⟨(R u1 Z420 1),Z4106,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1135,Z2067,Z3542⟩,⟨Z620,Z1288,(R (R Z2326 u111 111) u125 125),Z3762⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R Z1526 u62 62),(R u124 Z2691 124),(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4020,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z1007 82),(R u34 Z1916 34),(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨Z486,Z4128,Z486,Z486⟩,Z1189,(R u34 Z2122 34),Z3589⟩,⟨Z646,Z1349,(R Z2377 u112 112),Z3805⟩,⟨(R u48 Z793 48),(R u34 (R u1 Z1663 1) 34),Z2753,Z3933⟩⟩,⟨⟨⟨Z302,(R Z4042 u91 91),Z302,Z302⟩,Z1051,Z1971,Z3384⟩,⟨⟨Z529,(R Z4162 u121 121),Z529,Z529⟩,Z1215,Z2174,Z3635⟩,⟨Z666,(R Z1420 u60 60),(R u48 Z2456 48),Z3840⟩,⟨(R Z827 u112 112),Z1766,Z2859,Z3953⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3977,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z912 82),(R u98 Z1836 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z379,Z4071,Z379,Z379⟩,(R u18 Z1094 18),Z2034,Z3493⟩,⟨Z597,Z1242,Z2285,Z3721⟩,⟨Z725,(R (R (R Z1496 u94 94) u95 95) u125 125),Z2598,Z3897⟩⟩,⟨⟨⟨Z176,Z4003,Z176,Z176⟩,Z970,Z1886,(R u124 Z3113 124)⟩,⟨⟨(R u1 Z426 1),Z4110,(R u1 Z426 1),(R u1 Z426 1)⟩,(R (R Z1154 u31 31) u55 55),Z2077,Z3559⟩,⟨Z626,(R u18 Z1299 18),(R u48 Z2331 48),Z3773⟩,⟨Z778,Z1620,Z2710,Z3918⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4026,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1021,(R u98 Z1936 98),Z3321⟩,⟨⟨(R Z509 u66 66),(R Z4142 u115 115),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1196,(R u34 Z2134 34),Z3596⟩,⟨Z651,(R (R Z1364 u31 31) u59 59),(R u63 (R u48 Z2392 48) 63),Z3810⟩,⟨Z798,(R u34 (R Z1729 u2 2) 34),(R Z2778 u62 62),(R Z3937 u121 121)⟩⟩,⟨⟨⟨Z309,(R Z4046 u91 91),Z309,Z309⟩,Z1058,(R Z1984 u55 55),Z3397⟩,⟨Z533,Z1222,(R Z2193 u59 59),Z3642⟩,⟨Z680,Z1437,(R u48 Z2460 48),Z3848⟩,⟨(R u18 (R u1 Z836 1) 18),Z1779,Z2878,Z3957⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z3983 u91 91),(R u1 Z103 1),(R u1 Z103 1)⟩,Z922,Z1850,Z2965⟩,⟨⟨(R Z400 u71 71),Z4075,(R Z400 u71 71),(R Z400 u71 71)⟩,(R u82 Z1109 82),Z2044,Z3505⟩,⟨Z612,Z1251,(R Z2300 u61 61),Z3733⟩,⟨(R Z747 u31 31),Z1501,(R (R Z2619 u55 55) u59 59),(R Z3901 u91 91)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4008,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z981 18),Z1898,(R (R u126 (R (R Z3225 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u65 Z441 65),(R Z4117 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),Z2088,Z3575⟩,⟨Z632,(R u82 Z1322 82),(R Z2354 u62 62),Z3789⟩,⟨Z782,(R Z1630 u31 31),(R (R Z2724 u55 55) u61 61),Z3922⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4030,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1032,(R u98 Z1943 98),Z3328⟩,⟨⟨Z515,Z4146,Z515,Z515⟩,Z1201,(R u98 Z2152 98),Z3613⟩,⟨Z656,Z1395,(R u63 Z2399 63),Z3823⟩,⟨Z808,(R u98 Z1742 98),Z2783,Z3943⟩⟩,⟨⟨⟨Z316,(R Z4054 u107 107),Z316,Z316⟩,Z1069,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3445⟩,⟨(R (R Z561 u91 91) u107 107),Z1226,(R u48 Z2224 48),Z3670⟩,⟨Z701,(R Z1441 u91 91),Z2512,Z3866⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1800 34),(R Z2884 u55 55),Z3963⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
