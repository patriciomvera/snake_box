import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2387273 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 9664413712) (lf 90119) (lf 90119)) (lf 127005338443943) (lf 5436416009) (lf 13429720636300764741676)) (node (node (lf 5301723143) (lf 868387) (lf 5301723143) (lf 5301723143)) (lf 62126769446953) (lf 62127843434513) (lf 2007229)) (node (node (lf 47832447000599) (lf 786499) (lf 47832447000599) (lf 47832447000599)) (lf 1396146124410372118) (lf 119311441649815) (lf 3506487)) (node (lf 8117414157133615939724) (lf 12953559221) (lf 53332287299617) (lf 3440993))) (node (node (node (lf 4765048839) (lf 113259898847256) (lf 4765048839) (lf 4765048839)) (lf 11879653543) (lf 50033081278475) (lf 132507057856721)) (node (node (lf 97316510998665) (lf 1425509) (lf 97316510998665) (lf 97316510998665)) (lf 132504104607913) (lf 1080978823360118984) (lf 3195139)) (node (node (lf 963853893275631750) (lf 14362083414) (lf 963853893275631750) (lf 963853893275631750)) (lf 66524279136281) (lf 53332287332377) (lf 3473729)) (node (lf 2214797329) (lf 106115557171377) (lf 958565) (lf 3342697))) (node (node (node (lf 1006739467) (lf 105563585773596) (lf 1006739467) (lf 1006739467)) (lf 95669055742114) (lf 7315628109) (lf 1666395090623021106)) (node (node (lf 3422773267) (lf 126456051843126) (lf 3422773267) (lf 3422773267)) (lf 92484965266054652776169490) (lf 14228807826) (lf 3375385)) (node (node (lf 119309428072601) (lf 827488) (lf 119309428072601) (lf 119309428072601)) (lf 101717107875993) (lf 51133398278219) (lf 3408207)) (node (lf 106113677893777) (lf 1745101) (lf 127008761233574) (lf 3424627))) (node (node (node (lf 13624500363) (lf 12215148598) (lf 13624500363) (lf 13624500363)) (lf 15906349229) (lf 12322848423588720623686) (lf 13872528070710125199448)) (node (node (lf 10182981059645284720658) (lf 933946) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12685058227) (lf 16443449557) (lf 3326245)) (node (node (lf 6107389979) (lf 16644874360) (lf 6107389979) (lf 6107389979)) (lf 33539064422427) (lf 14832803997) (lf 3178841)) (node (lf 1384611) (lf 127007486189767) (lf 136905372803273) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 126453501706256) (lf 1335431) (lf 1335431)) (lf 127005338427527) (lf 15638012103) (lf 132507057627309)) (node (node (lf 96216999387271) (lf 933923) (lf 96216999387271) (lf 96216999387271)) (lf 97318524526737) (lf 62128917192777) (lf 16443613373)) (node (node (lf 5838659591) (lf 16643981379) (lf 5838659591) (lf 5838659591)) (lf 101167352135846) (lf 972895731106496662) (lf 3326265)) (node (lf 2214813711) (lf 12685058205) (lf 106390194929471084095471648) (lf 3162467))) (node (node (node (lf 11208351879) (lf 10201374744) (lf 11208351879) (lf 11208351879)) (lf 12416589993) (lf 99740291233316286277107722) (lf 132506990739664)) (node (node (lf 6493974569610265067656) (lf 16107552880) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8855301943827497320616) (lf 50033618231379) (lf 3326211)) (node (node (lf 48932092846101) (lf 14362165334) (lf 48932092846101) (lf 48932092846101)) (lf 35737953443865) (lf 103971162662587912732344344) (lf 3178821)) (node (lf 6509830161) (lf 106115490054320) (lf 2007269) (lf 3506539))) (node (node (node (lf 2885902347) (lf 10469720092) (lf 2885902347) (lf 2885902347)) (lf 4094009387) (lf 13758980237) (lf 66528305913909)) (node (node (lf 10403094675) (lf 136351656640566) (lf 10403094675) (lf 10403094675)) (lf 100067571941522) (lf 6241820755) (lf 3522845)) (node (node (lf 7969822190145161576596) (lf 16107044960) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 136902151184565) (lf 12765570287955625001034) (lf 3539279)) (node (lf 105563922038928) (lf 1630279) (lf 62129454243881) (lf 3228021))) (node (node (node (lf 112710479093899) (lf 12886237248) (lf 112710479093899) (lf 112710479093899)) (lf 97318524510351) (lf 114912858267791) (lf 136905641238745)) (node (node (lf 117108525703317) (lf 117660629778496) (lf 117108525703317) (lf 117108525703317)) (lf 12416622741) (lf 9003002018649834406036) (lf 3162411)) (node (node (lf 10470252690) (lf 136354877866086) (lf 10470252690) (lf 10470252690)) (lf 1414163272303001626) (lf 6510338139) (lf 3391835)) (node (lf 1482921) (lf 118211393151111) (lf 9150634525732254580904) (lf 3506559)))) (node (node (node (node (lf 89070240874630) (lf 136349106503696) (lf 89070240874630) (lf 89070240874630)) (lf 8486322024707295297670) (lf 15638143177) (lf 62129722695761)) (node (node (lf 113811198697607) (lf 12215238710) (lf 113811198697607) (lf 113811198697607)) (lf 132503030849705) (lf 101553901283135817486237712) (lf 8658034801)) (node (node (lf 100615582834835) (lf 13825253454) (lf 100615582834835) (lf 100615582834835)) (lf 1515577) (lf 53332287348821) (lf 3506491)) (node (lf 1288081172622163982) (lf 35738222010401) (lf 106993846205060452603936802) (lf 3424615))) (node (node (node (lf 13356032135) (lf 131951596797976) (lf 13356032135) (lf 13356032135)) (lf 15637749897) (lf 13826089098) (lf 132506722107568)) (node (node (lf 7674638256168252850312) (lf 105565330604086) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 32439284441139) (lf 50033618214931) (lf 3514795)) (node (node (lf 101715094462613) (lf 786522) (lf 101715094462613) (lf 101715094462613)) (lf 94298575369917379513745432) (lf 136903762043081) (lf 3293509)) (node (lf 35736342732817) (lf 581699) (lf 1612345848116297798) (lf 3309933))) (node (node (node (lf 10403029131) (lf 126454307012636) (lf 10403029131) (lf 10403029131)) (lf 7315267629) (lf 15906611405) (lf 16712114357)) (node (node (lf 12013723795) (lf 14362001466) (lf 12013723795) (lf 12013723795)) (lf 7852171315) (lf 5973385237) (lf 3473695)) (node (node (lf 1269787) (lf 15436914790) (lf 1269787) (lf 1269787)) (lf 136902151184537) (lf 1810525) (lf 3293523)) (node (lf 811043) (lf 56630687948871) (lf 108807456308923179341512744) (lf 3252619))) (node (node (node (lf 918820095555379338) (lf 14362632278) (lf 918820095555379338) (lf 918820095555379338)) (lf 96768768688294) (lf 114363102445710) (lf 136905574121688)) (node (node (lf 954848893111279762) (lf 15369502784) (lf 954848893111279762) (lf 954848893111279762)) (lf 1499191) (lf 48934106488855) (lf 3162419)) (node (node (lf 85837127663781805736280084) (lf 16107061360) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738222026805) (lf 6376087639) (lf 3539291)) (node (lf 1876149) (lf 1035941177416278150) (lf 58830516477995) (lf 9663963152)))) (node (node (node (node (lf 2617368583) (lf 11678187544) (lf 2617368583) (lf 2617368583)) (lf 3825606697) (lf 1663051) (lf 13577380161132188991568)) (node (node (lf 44533509398543) (lf 13825851470) (lf 44533509398543) (lf 44533509398543)) (lf 106114751766673) (lf 114912858284177) (lf 8657969217)) (node (node (lf 118209782161559) (lf 131955220676686) (lf 118209782161559) (lf 118209782161559)) (lf 35737953558553) (lf 53332287348761) (lf 3277117)) (node (lf 2214830105) (lf 11806492703664571351088) (lf 15302680738) (lf 3178857))) (node (node (node (lf 110511187435657) (lf 10940022812) (lf 110511187435657) (lf 110511187435657)) (lf 58827831861259) (lf 7315497035) (lf 63228563054643)) (node (node (lf 5570207763) (lf 12214550582) (lf 5570207763) (lf 5570207763)) (lf 32439284424723) (lf 102158438002440724053245970) (lf 3244303)) (node (node (lf 101715094462601) (lf 868442) (lf 101715094462601) (lf 101715094462601)) (lf 136901614297269) (lf 136903761928345) (lf 3342663)) (node (lf 53330676293657) (lf 11953940565911115726914) (lf 128108608413863) (lf 3457393))) (node (node (node (lf 11476787339) (lf 136349911810076) (lf 11476787339) (lf 11476787339)) (lf 15906218155) (lf 44535523139655) (lf 66528306077785)) (node (node (lf 14161436819) (lf 1876026) (lf 14161436819) (lf 14161436819)) (lf 4094074901) (lf 14832804051) (lf 3195173)) (node (node (lf 3959644179) (lf 16108003440) (lf 3959644179) (lf 3959644179)) (lf 9150418326558640242840) (lf 53332555767837) (lf 3424599)) (node (lf 1859747) (lf 98530627489893313900199942) (lf 132506789404873) (lf 3187075))) (node (node (node (lf 1140973579) (lf 1335392) (lf 1140973579) (lf 1140973579)) (lf 96218677297294) (lf 53331750412361) (lf 136904768684216)) (node (node (lf 47830433718291) (lf 12885835840) (lf 47830433718291) (lf 47830433718291)) (lf 30239992635415) (lf 12617996333166656798742) (lf 3359031)) (node (lf 121506572181645) (lf 33539064438813) (lf 778327) (lf 3293533)) (node (lf 56628540137479) (lf 5973286983) (lf 1630361895557480490) (lf 9664151568))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 9664462864) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 127005875314855) (lf 7047159881) (lf 13429734148748914294828)) (node (node (lf 9961593089371192508422) (lf 1335402) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 62126769446929) (lf 62128917192781) (lf 1941725)) (node (node (lf 3691175955) (lf 15435874371) (lf 3691175955) (lf 3691175955)) (lf 101717107957927) (lf 118211661586583) (lf 3522871)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 106390194929471084095537232) (lf 3490145))) (node (node (node (lf 11208302727) (lf 117657945423896) (lf 11208302727) (lf 11208302727)) (lf 12416524455) (lf 58829174300683) (lf 132507057856689)) (node (node (lf 114908697043081) (lf 1876142) (lf 114908697043081) (lf 114908697043081)) (lf 132503030800529) (lf 941365585509941392) (lf 3227907)) (node (node (lf 963870385950048390) (lf 14362124374) (lf 963870385950048390) (lf 963870385950048390)) (lf 35737953542169) (lf 66526963769417) (lf 3506497)) (node (lf 4362346521) (lf 106115557105825) (lf 1876195) (lf 3391851))) (node (node (node (lf 1812062219) (lf 10469531676) (lf 1812062219) (lf 1812062219)) (lf 94569476931722) (lf 14027432139) (lf 2007157)) (node (node (lf 5570256915) (lf 12214681654) (lf 5570256915) (lf 5570256915)) (lf 92487031301390908245950482) (lf 14363025554) (lf 3490073)) (node (node (lf 119309428007049) (lf 1876064) (lf 119309428007049) (lf 119309428007049)) (lf 136901614297257) (lf 51133398278171) (lf 3440975)) (node (lf 106113677861009) (lf 1876173) (lf 1908841) (lf 3473779))) (node (node (node (lf 7453250302387237781643) (lf 475171) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906218125) (lf 12322848423588720623630) (lf 13872528070710125199416)) (node (node (lf 86321931657363) (lf 16643981370) (lf 86321931657363) (lf 86321931657363)) (lf 12148170901) (lf 14564368533) (lf 3162407)) (node (node (lf 50031738707987) (lf 15435907174) (lf 50031738707987) (lf 50031738707987)) (lf 32439015923739) (lf 14832738461) (lf 3211609)) (node (lf 1417379) (lf 127008023060679) (lf 136905372803241) (lf 3408255)))) (node (node (node (node (lf 1204363) (lf 9664544784) (lf 1204363) (lf 1204363)) (lf 6715398561535624495238) (lf 13490512009) (lf 15906480301)) (node (node (lf 113809185431687) (lf 1335410) (lf 113809185431687) (lf 113809185431687)) (lf 132503030849709) (lf 53331750363153) (lf 134156258083004)) (node (node (lf 5838921751) (lf 117661569302606) (lf 5838921751) (lf 5838921751)) (lf 101167352135830) (lf 118761685827734) (lf 3359035)) (node (lf 2214780943) (lf 12684992669) (lf 106390194929471083827036192) (lf 3309923))) (node (node (node (lf 13355835527) (lf 15369175064) (lf 13355835527) (lf 13355835527)) (lf 11879653513) (lf 113813212455051) (lf 132506990739632)) (node (node (lf 7674566190327676371080) (lf 1425522) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 8855234388183685070992) (lf 63227757764691) (lf 3350935)) (node (node (lf 84628054252200188107210772) (lf 131955757547606) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 66524816023593) (lf 103972048106303450790821912) (lf 3195205)) (node (lf 6510092321) (lf 106115490054304) (lf 1892455) (lf 3539307))) (node (node (node (lf 5033385995) (lf 10469769244) (lf 5033385995) (lf 5033385995)) (lf 7315234859) (lf 14832771277) (lf 13724904574675183108148)) (node (node (lf 12013707411) (lf 12885426234) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 7852433491) (lf 3359007)) (node (node (lf 7969822186296669536392) (lf 933984) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614280857) (lf 12765570287955625000986) (lf 3244369)) (node (lf 319523) (lf 47834058006599) (lf 66527500755017) (lf 3277173))) (node (node (node (lf 95118293082253) (lf 13825064995) (lf 95118293082253) (lf 95118293082253)) (lf 97318524477583) (lf 114363102478534) (lf 136905641238713)) (node (node (lf 117110136316053) (lf 12885639232) (lf 117110136316053) (lf 117110136316053)) (lf 16443187381) (lf 1761367) (lf 3244331)) (node (node (lf 10470252682) (lf 16107044970) (lf 10470252682) (lf 10470252682)) (lf 1414163272302936090) (lf 6510338135) (lf 3440987)) (node (lf 1876137) (lf 127007486173319) (lf 9150666052578913616040) (lf 3539327)))) (node (node (node (node (lf 1105927) (lf 85772107743256) (lf 1105927) (lf 1105927)) (lf 3288670247) (lf 14564270217) (lf 62129722695729)) (node (node (lf 783705509597364358) (lf 1425466) (lf 783705509597364358) (lf 783705509597364358)) (lf 106114751783057) (lf 132505178595533) (lf 8658034785)) (node (node (lf 118207768879251) (lf 15369617486) (lf 118207768879251) (lf 118207768879251)) (lf 35737953558581) (lf 66526426882133) (lf 3522875)) (node (lf 1288081172622131214) (lf 35738221944865) (lf 106994141352965631956762658) (lf 3457383))) (node (node (node (lf 84122371432583) (lf 10201481240) (lf 84122371432583) (lf 84122371432583)) (lf 8560118009301034123400) (lf 1679437) (lf 1085497268139327664)) (node (node (lf 7674638256168252833928) (lf 12214362166) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 63225610018867) (lf 63227757748243) (lf 3547567)) (node (node (lf 119307280507029) (lf 827482) (lf 119307280507029) (lf 119307280507029)) (lf 94300641405253634983526424) (lf 119311441666201) (lf 3342661)) (node (lf 53328528777233) (lf 614467) (lf 1612345848116297766) (lf 3342701))) (node (node (node (lf 11476770955) (lf 10469851164) (lf 11476770955) (lf 11476770955)) (lf 7315365933) (lf 15906480269) (lf 16443416757)) (node (node (lf 14161207443) (lf 737338) (lf 14161207443) (lf 14161207443)) (lf 4094107701) (lf 7852499029) (lf 3490079)) (node (node (lf 3959660571) (lf 868453) (lf 3959660571) (lf 3959660571)) (lf 136901614182553) (lf 53332555817045) (lf 3342675)) (node (lf 1368227) (lf 47834057990151) (lf 108807751456828358694338600) (lf 3375481))) (node (node (node (lf 918828891648401546) (lf 737315) (lf 918828891648401546) (lf 918828891648401546)) (lf 792729753094504590) (lf 113813011087502) (lf 136905574121656)) (node (node (lf 954862087250813074) (lf 126456722931776) (lf 954862087250813074) (lf 954862087250813074)) (lf 31339772796967) (lf 47834326425623) (lf 3309875)) (node (node (lf 85837127663781805736280076) (lf 136355548954736) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 35738222026797) (lf 6376087631) (lf 3178845)) (node (lf 1026919682631073954) (lf 1035945575462789254) (lf 1630362445917470794) (lf 10939924496)))) (node (node (node (node (lf 4764852231) (lf 100065759117336) (lf 4764852231) (lf 4764852231)) (lf 3288670217) (lf 50033081294923) (lf 13577380161132188991536)) (node (node (lf 97316511015053) (lf 14362722390) (lf 97316511015053) (lf 97316511015053)) (lf 132504104607917) (lf 132505178595473) (lf 8657838145)) (node (node (lf 118209782145171) (lf 13825359950) (lf 118209782145171) (lf 118209782145171)) (lf 66524816023607) (lf 66526426882121) (lf 3350935)) (node (lf 2214830097) (lf 11806492703664571351072) (lf 827491) (lf 3211625))) (node (node (node (lf 900812294115631238) (lf 11678220316) (lf 900812294115631238) (lf 900812294115631238)) (lf 10994520700901422022666) (lf 6241787981) (lf 1666395641519816786)) (node (node (lf 1812127763) (lf 12214599734) (lf 1812127763) (lf 1812127763)) (lf 63225878470707) (lf 118211795902611) (lf 3277077)) (node (node (lf 119307280507017) (lf 16107044954) (lf 119307280507017) (lf 119307280507017)) (lf 106115288719529) (lf 1117012018962530504) (lf 3162443)) (node (lf 53330676293649) (lf 1679561) (lf 127558852821190) (lf 3482023))) (node (node (node (lf 13624270987) (lf 1425443) (lf 13624270987) (lf 13624270987)) (lf 12685025453) (lf 44535523139599) (lf 66528306077753)) (node (node (lf 7748434236364146507923) (lf 15435874362) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852236853) (lf 16443416787) (lf 3227941)) (node (node (lf 6107127827) (lf 933989) (lf 6107127827) (lf 6107127827)) (lf 9150449853405299277976) (lf 53332555702301) (lf 3473751)) (node (lf 434217) (lf 98531217785703672605851654) (lf 132506789404841) (lf 3219847))) (node (node (node (lf 1140973575) (lf 1876131) (lf 1140973575) (lf 1140973575)) (lf 1450033) (lf 44535523123217) (lf 1121530463204868280)) (node (node (lf 1677910023) (lf 136352327729216) (lf 1677910023) (lf 1677910023)) (lf 1396146674501828646) (lf 12617996332616565440534) (lf 3408183)) (node (lf 6936696433977169445004) (lf 11658617006051033448476) (lf 778319) (lf 3342685)) (node (lf 10846928731713944436742) (lf 7047028807) (lf 1941613) (lf 105562780467216))))) (node (node (node (node (node (lf 1138823) (lf 9664503824) (lf 1138823) (lf 1138823)) (lf 100617059360903) (lf 14027399367) (lf 16175177933)) (node (node (lf 96216999387275) (lf 16107044899) (lf 96216999387275) (lf 96216999387275)) (lf 11216124826914660876304) (lf 53331750395921) (lf 1941693)) (node (node (lf 5838659603) (lf 16107044931) (lf 5838659603) (lf 5838659603)) (lf 101717107859607) (lf 118761685926086) (lf 3211577)) (node (lf 8117414157133615890572) (lf 12953559213) (lf 106389051217826615441096736) (lf 3514795))) (node (node (node (lf 13355786375) (lf 10201284632) (lf 13355786375) (lf 13355786375)) (lf 11342766217) (lf 58829979607051) (lf 132507057660081)) (node (node (lf 114910844559501) (lf 15436464230) (lf 114910844559501) (lf 114910844559501)) (lf 132504104607889) (lf 1080978823225868432) (lf 3260675)) (node (node (lf 1253401) (lf 15369683030) (lf 1253401) (lf 1253401)) (lf 66524816023605) (lf 53332287234073) (lf 3522881)) (node (lf 6509830169) (lf 106115288670369) (lf 1908965) (lf 3441003))) (node (node (node (lf 2885804043) (lf 113260167282716) (lf 2885804043) (lf 2885804043)) (lf 1417261) (lf 14832738507) (lf 66528306159701)) (node (node (lf 5570453523) (lf 131953610063926) (lf 5570453523) (lf 5570453523)) (lf 100617462112403) (lf 1744981) (lf 3244315)) (node (node (lf 6789122479188201341064) (lf 15435874400) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297241) (lf 51133398212635) (lf 3457359)) (node (lf 88521156264080) (lf 1876181) (lf 66528037642343) (lf 3539315))) (node (node (node (lf 86321394720907) (lf 1335354) (lf 86321394720907) (lf 86321394720907)) (lf 8707709976289488486540) (lf 12322848423588720590862) (lf 13872528070710125068344)) (node (node (lf 117108257235091) (lf 12885450816) (lf 117108257235091) (lf 117108257235091)) (lf 16443154611) (lf 14832803989) (lf 3211559)) (node (node (lf 50031738707979) (lf 131956831289446) (lf 50031738707979) (lf 50031738707979)) (lf 11584825526706189451290) (lf 121510263619740) (lf 3342681)) (node (lf 1482915) (lf 118210990497927) (lf 132506789159081) (lf 3441023)))) (node (node (node (node (lf 1335435) (lf 131951059927056) (lf 1335435) (lf 1335435)) (lf 8486285992611741450374) (lf 14564335817) (lf 1080994217999302828)) (node (node (lf 113811198713999) (lf 16643981347) (lf 113811198713999) (lf 113811198713999)) (lf 106114751783081) (lf 62127843385361) (lf 1056863)) (node (node (lf 47832446984199) (lf 13825163342) (lf 47832446984199) (lf 47832446984199)) (lf 101167352037526) (lf 118211594469526) (lf 3391803)) (node (lf 1812127759) (lf 1581121) (lf 1859683) (lf 3342691))) (node (node (node (lf 11208417415) (lf 126454038577176) (lf 11208417415) (lf 11208417415)) (lf 15637815465) (lf 113263389532298) (lf 1085497268139327664)) (node (node (lf 7674638247921714299016) (lf 16644423800) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8855301943827363070096) (lf 63228026200147) (lf 3449251)) (node (node (lf 84628054252200188107210760) (lf 14362230870) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 66524816023577) (lf 136903762043093) (lf 3227973)) (node (lf 35736342732825) (lf 106115489988768) (lf 57731273482311) (lf 3178861))) (node (node (node (lf 5033517067) (lf 10469810204) (lf 5033517067) (lf 5033517067)) (lf 4094042157) (lf 15906513101) (lf 13724918087123332661300)) (node (node (lf 14161191059) (lf 548922) (lf 14161191059) (lf 14161191059)) (lf 3825639475) (lf 6241853525) (lf 3408159)) (node (node (lf 7969822190145161576584) (lf 16643981408) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 106115288604825) (lf 12765570287955624935450) (lf 3162451)) (node (lf 352291) (lf 56630151028807) (lf 66527500754985) (lf 3309941))) (node (node (node (lf 112710479126669) (lf 13825761358) (lf 112710479126669) (lf 112710479126669)) (lf 96218744414351) (lf 936862535504150670) (lf 136905641107641)) (node (node (lf 117110136348821) (lf 12885688384) (lf 117110136348821) (lf 117110136348821)) (lf 16443154581) (lf 48934106587207) (lf 3309867)) (node (node (lf 10403070090) (lf 933994) (lf 10403070090) (lf 10403070090)) (lf 1414162721943142426) (lf 6510338127) (lf 3473755)) (node (lf 1482925) (lf 127008023044231) (lf 59930565173323) (lf 83572547584016)))) (node (node (node (node (lf 1006706695) (lf 10200834072) (lf 1006706695) (lf 1006706695)) (lf 3825541159) (lf 15638012041) (lf 62129722499121)) (node (node (lf 927820697673220230) (lf 12886327360) (lf 927820697673220230) (lf 927820697673220230)) (lf 132504104607919) (lf 114912858316945) (lf 8658034753)) (node (node (lf 100615582834823) (lf 126457662455886) (lf 100615582834823) (lf 100615582834823)) (lf 66524279136309) (lf 53332287348809) (lf 3178813)) (node (lf 1288081172219478030) (lf 35737953509409) (lf 106994141370980030466244642) (lf 3506535))) (node (node (node (lf 92919001325703) (lf 136349643374616) (lf 92919001325703) (lf 92919001325703)) (lf 1400875) (lf 5436448843) (lf 64329148555347)) (node (node (lf 1204243) (lf 113261912113206) (lf 1204243) (lf 1204243)) (lf 32439150206995) (lf 63228026183699) (lf 3383707)) (node (node (lf 101715631349911) (lf 1876058) (lf 101715631349911) (lf 101715631349911)) (lf 106115288719541) (lf 136903762043033) (lf 3162439)) (node (lf 53330676293661) (lf 680003) (lf 1612345848116068390) (lf 3285391))) (node (node (node (lf 13624254603) (lf 131951865233436) (lf 13624254603) (lf 13624254603)) (lf 11879686315) (lf 8707854109071898132620) (lf 1117027413064843444)) (node (node (lf 12013756563) (lf 786490) (lf 12013756563) (lf 12013756563)) (lf 3825639445) (lf 6241820693) (lf 3522847)) (node (node (lf 6107144219) (lf 1876074) (lf 6107144219) (lf 6107144219)) (lf 7084382990303170461848) (lf 53332555817037) (lf 3359063)) (node (lf 1400995) (lf 56630151012359) (lf 108807751488355205353373736) (lf 3424633))) (node (node (node (lf 918828892453707914) (lf 1335386) (lf 918828892453707914) (lf 918828892453707914)) (lf 96768768688270) (lf 1712209) (lf 136905573990584)) (node (node (lf 1237015) (lf 12885770304) (lf 1237015) (lf 1237015)) (lf 31339772796951) (lf 12617996333166656897094) (lf 3326259)) (node (node (lf 103914386186389) (lf 16643981426) (lf 103914386186389) (lf 103914386186389)) (lf 35738222026781) (lf 778331) (lf 3244381)) (node (lf 1368103) (lf 1646665) (lf 1630362445917470762) (lf 11678122000)))) (node (node (node (node (lf 2617434119) (lf 10201022488) (lf 2617434119) (lf 2617434119)) (lf 7046832169) (lf 58829979623499) (lf 13577380161132188794928)) (node (node (lf 97316511015049) (lf 1425498) (lf 97316511015049) (lf 97316511015049)) (lf 132503030833297) (lf 132505178579089) (lf 3162371)) (node (node (lf 118209782145159) (lf 136353267253326) (lf 118209782145159) (lf 118209782145159)) (lf 31339772715033) (lf 66526426882073) (lf 3375425)) (node (lf 4362346525) (lf 11806492703664571285536) (lf 860261) (lf 3260777))) (node (node (node (lf 900812294652502150) (lf 100066027552796) (lf 900812294652502150) (lf 900812294652502150)) (lf 10994736873683535806474) (lf 7315529805) (lf 1666395641519816754)) (node (node (lf 3422740499) (lf 12214640694) (lf 3422740499) (lf 3422740499)) (lf 63225610002451) (lf 14363033811) (lf 3162391)) (node (node (lf 119309428007063) (lf 933978) (lf 119309428007063) (lf 119309428007063)) (lf 106115288719513) (lf 977398781112287384) (lf 3342667)) (node (lf 88521223381137) (lf 1745097) (lf 127558852821158) (lf 3506545))) (node (node (node (lf 11476885643) (lf 1425571) (lf 11476885643) (lf 11476885643)) (lf 11879686285) (lf 44535523106831) (lf 66528305946681)) (node (node (lf 1220629) (lf 868410) (lf 1220629) (lf 1220629)) (lf 93091568025198314593337364) (lf 14295916693) (lf 3260709)) (node (node (lf 3959644171) (lf 1876082) (lf 3959644171) (lf 3959644171)) (lf 33539064487979) (lf 12839352759550854397980) (lf 3490135)) (node (lf 434221) (lf 98531217821732469624815622) (lf 136904835915977) (lf 3416479))) (node (node (node (lf 5301739535) (lf 15435874339) (lf 5301739535) (lf 5301739535)) (lf 62126769446957) (lf 62128917192783) (lf 2007277)) (node (node (lf 3691192343) (lf 14362001475) (lf 3691192343) (lf 3691192343)) (lf 1396146674501828630) (lf 119311441748167) (lf 3424567)) (node (lf 8117288054694580748428) (lf 11658630518499183001628) (lf 53332555800657) (lf 3318163)) (node (lf 10847144904496058220550) (lf 5973352521) (lf 62129722712141) (lf 113259361976336))))) (node (node (node (node (node (lf 1204359) (lf 15369109520) (lf 1204359) (lf 1204359)) (lf 127005875364007) (lf 14564270279) (lf 16175177901)) (node (node (lf 113809185431691) (lf 16107462768) (lf 113809185431691) (lf 113809185431691)) (lf 106114751783085) (lf 62127843418129) (lf 1810621)) (node (node (lf 3691175943) (lf 933955) (lf 3691175943) (lf 3691175943)) (lf 828762948696850582) (lf 118761685926038) (lf 3277113)) (node (lf 2214813719) (lf 12953559197) (lf 106390194929471084095537184) (lf 3539297))) (node (node (node (lf 10134610055) (lf 10201333784) (lf 10134610055) (lf 10134610055)) (lf 15637749927) (lf 99740291179273090748661770) (lf 132506789224625)) (node (node (lf 114910844690577) (lf 1425514) (lf 114910844690577) (lf 114910844690577)) (lf 7084346957107568115856) (lf 1728595) (lf 3293443)) (node (node (lf 48932092846103) (lf 126458199326806) (lf 48932092846103) (lf 48932092846103)) (lf 66524279119897) (lf 66526963769369) (lf 3547567)) (node (lf 4362346513) (lf 869298094524989600) (lf 1941733) (lf 3457387))) (node (node (node (lf 5033287691) (lf 117658213859356) (lf 5033287691) (lf 5033287691)) (lf 3288703019) (lf 15906480331) (lf 66528306159669)) (node (node (lf 10134659219) (lf 12214747190) (lf 10134659219) (lf 10134659219)) (lf 98968060313746) (lf 5973385299) (lf 3490077)) (node (node (lf 7969714099905612644488) (lf 868448) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288703129) (lf 50033349713947) (lf 3490127)) (node (lf 105563922071704) (lf 125358554317000) (lf 62129454243913) (lf 3178869))) (node (node (node (lf 95118293049483) (lf 12885426211) (lf 95118293049483) (lf 95118293049483)) (lf 97318524510375) (lf 12322848423038629232654) (lf 13872528070709319761976)) (node (node (lf 99516339658901) (lf 113262583201856) (lf 99516339658901) (lf 99516339658901)) (lf 12685090997) (lf 16443416725) (lf 3309863)) (node (node (lf 85232590957988797898440714) (lf 15435972710) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 1414163272303001642) (lf 53332690034767) (lf 3359067)) (node (lf 1417385) (lf 127008023109831) (lf 8855486620552901755048) (lf 3473791)))) (node (node (node (node (lf 1335443) (lf 9664610320) (lf 1335443) (lf 1335443)) (lf 8486322021408760414342) (lf 15638077641) (lf 1974385)) (node (node (lf 113811198697611) (lf 16644333688) (lf 113811198697611) (lf 113811198697611)) (lf 97318524493969) (lf 62128917192721) (lf 25636634718)) (node (node (lf 84023517546404981246148614) (lf 13825212494) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 100617260679318) (lf 1777753) (lf 3440955)) (node (lf 1288081172622163990) (lf 35738222010417) (lf 63229100089443) (lf 3408231))) (node (node (node (lf 13355901063) (lf 10201415704) (lf 13355901063) (lf 13355901063)) (lf 15637881001) (lf 13691871370) (lf 132506990543024)) (node (node (lf 7674638256168252850316) (lf 12214288438) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1466419) (lf 63228026216531) (lf 3482023)) (node (node (lf 84122774184073) (lf 136353804124246) (lf 84122774184073) (lf 84122774184073)) (lf 66524279021593) (lf 119311441764505) (lf 3260741)) (node (lf 53328528777241) (lf 106115221553312) (lf 57731273482279) (lf 3244397))) (node (node (node (lf 9597722763) (lf 15369207836) (lf 9597722763) (lf 9597722763)) (lf 3288702989) (lf 14027432077) (lf 16712114389)) (node (node (lf 10403111059) (lf 13825065018) (lf 10403111059) (lf 10403111059)) (lf 4094074931) (lf 7852466261) (lf 3440927)) (node (node (lf 7969822190145161560200) (lf 15435874405) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136902151184553) (lf 12765570287405265141786) (lf 3277139)) (node (lf 417827) (lf 56630687899719) (lf 66528037642281) (lf 3342709))) (node (node (node (lf 112711552966797) (lf 14362001443) (lf 112711552966797) (lf 112711552966797)) (lf 792729753094504590) (lf 114363102478478) (lf 136904835801273)) (node (node (lf 810733705035423890) (lf 12885729344) (lf 810733705035423890) (lf 810733705035423890)) (lf 9002857885867424759956) (lf 48934106587159) (lf 3211569)) (node (node (lf 1286173) (lf 16643981418) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 794719) (lf 3490139)) (node (lf 1876141) (lf 963883583378350214) (lf 59930565173291) (lf 85771570872336)))) (node (node (node (node (lf 1543626759) (lf 10939990040) (lf 1543626759) (lf 1543626759)) (lf 7046766631) (lf 8560262142083443769480) (lf 62129454063665)) (node (node (lf 1187857) (lf 1425475) (lf 1187857) (lf 1187857)) (lf 132503030849681) (lf 132505178595529) (lf 8657969249)) (node (node (lf 118207768879239) (lf 13825294414) (lf 118207768879239) (lf 118207768879239)) (lf 35737953558569) (lf 66526963769431) (lf 3244349)) (node (lf 1318945) (lf 11806208974138999439392) (lf 126459139874978) (lf 3539303))) (node (node (node (lf 92919001391241) (lf 10469269532) (lf 92919001391241) (lf 92919001391241)) (lf 58827831877675) (lf 6241755211) (lf 64329148424243)) (node (node (lf 1812111379) (lf 117659958689846) (lf 1812111379) (lf 1812111379)) (lf 63225878454323) (lf 102157552558725185994768402) (lf 3162383)) (node (node (lf 119307817394327) (lf 15435874394) (lf 119307817394327) (lf 119307817394327)) (lf 101717107974297) (lf 136903762026649) (lf 3211591)) (node (lf 53328528744465) (lf 811075) (lf 1612345298024710182) (lf 3375473))) (node (node (node (lf 10403045515) (lf 10469916700) (lf 10403045515) (lf 10403045515)) (lf 12684992683) (lf 1695823) (lf 2039929)) (node (node (lf 14161240211) (lf 827450) (lf 14161240211) (lf 14161240211)) (lf 7852204085) (lf 14564368595) (lf 3178789)) (node (node (lf 50031738724379) (lf 16107044965) (lf 50031738724379) (lf 50031738724379)) (lf 9150449853405433594024) (lf 53332555816989) (lf 3408215)) (node (lf 1466531) (lf 56630687883271) (lf 136905372803303) (lf 3449251))) (node (node (node (lf 1171471) (lf 786467) (lf 1171471) (lf 1171471)) (lf 96768768655502) (lf 53331750412365) (lf 1121530463204868280)) (node (node (lf 1677910035) (lf 131954281152576) (lf 1677910035) (lf 1677910035)) (lf 31339772698647) (lf 12617996333166656897046) (lf 3391797)) (node (lf 103914386137229) (lf 33539064504349) (lf 6376054863) (lf 3277149)) (node (lf 56628540153895) (lf 5436416071) (lf 1630362445917274154) (lf 100065222246416)))) (node (node (node (node (lf 4764917767) (lf 105563317338136) (lf 4764917767) (lf 4764917767)) (lf 7046897705) (lf 58829979639883) (lf 13577380161131920359472)) (node (node (lf 114909770817679) (lf 1425504) (lf 114909770817679) (lf 114909770817679)) (lf 106114751733905) (lf 132505178546321) (lf 3187075)) (node (node (lf 819738705199775878) (lf 14362034262) (lf 819738705199775878) (lf 819738705199775878)) (lf 66524279136297) (lf 66526963769429) (lf 3440961)) (node (lf 6509830173) (lf 11806492703664302850080) (lf 893029) (lf 3309929))) (node (node (node (lf 1138699) (lf 10469457948) (lf 1138699) (lf 1138699)) (lf 96218878664843) (lf 5436448781) (lf 1666395641519685682)) (node (node (lf 5570224147) (lf 15369420854) (lf 5570224147) (lf 5570224147)) (lf 63225878437907) (lf 117661972979858) (lf 3211543)) (node (node (lf 119307280490633) (lf 16643981402) (lf 119307280490633) (lf 119307280490633)) (lf 136902151184567) (lf 1117012018828214424) (lf 3359055)) (node (lf 106113677893785) (lf 1876169) (lf 1044962122311188646) (lf 3391859))) (node (node (node (lf 13624369291) (lf 12214255651) (lf 13624369291) (lf 13624369291)) (lf 15906250925) (lf 43435743043599) (lf 66527500640313)) (node (node (lf 46732801122323) (lf 16107044922) (lf 46732801122323) (lf 46732801122323)) (lf 12416622771) (lf 14832836821) (lf 3309861)) (node (node (lf 6107127819) (lf 16643981413) (lf 6107127819) (lf 6107127819)) (lf 33539064487963) (lf 12839366271999003951132) (lf 3539287)) (node (lf 10773348927599370633250) (lf 118211393167559) (lf 136904835915945) (lf 3359103))) (node (node (node (lf 5301723147) (lf 15436374118) (lf 5301723147) (lf 5301723147)) (lf 35737416572945) (lf 53331750412305) (lf 2007261)) (node (node (lf 5838675991) (lf 737347) (lf 5838675991) (lf 5838675991)) (lf 1396146674501730326) (lf 119311441748119) (lf 3473719)) (node (lf 8117414157133615939732) (lf 106115557138589) (lf 70925010313297) (lf 3375457)) (node (lf 100617059377319) (lf 7047094345) (lf 62129722712109) (lf 117657408552976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25de3fa82831129 0x24742b3847d08c1 0x159e4b9894d127e 0x25e623e856d08c1) (w 0x25ee1d883b70b61 0x25f60e581d10b65 0x11ba4bfc40d078d 0x1b2a4c0c473080a)) (q (w 0x260e38e86cb8fc2 0x17144a64985831e 0x149c4164987928a 0x262e3f0871c9313) (w 0x25cc4a485271061 0x263e0b0818e931b 0x24fc47185690356 0x1c9635987249323))) (q (q (w 0x26264b489891289 0x1b4c1cf86b10e45 0x26563eb87d49327 0x1c7e1cf86630e3e) (w 0xf1a4cbc16111a9 0x1f5c3c049998a66 0x1f56332858b0faa 0x6ac4cdc56f0b15)) (q (w 0x267e2e28660933b 0x268649b816111b5 0x1a3a4d1c6cb0efd 0x1f4a35ac6b50fbe) (w 0x1f843bf49a58fc2 0x26a63f087de934f 0x162c4d5c68f0efe 0x1c2e3f0870a935b)))) (q (q (q (w 0x26be4b2848f1011 0x77c398877d0dbd 0x1abc3c949b18772 0x1f4a4dac5b71367) (w 0x26de34789a99352 0x269437c49b9933e 0x26ee188830a934b 0x11c24dec2270bd5)) (q (w 0x110c4bf49bf804e 0x1eda4e1c4711383 0x12641e349c58fc2 0x1acc36a49c7892a) (w 0x1cb43e887ae9393 0x2152300c3b90c02 0x1a3a4e5c93b0aae 0x1acc3f549cd8fd2))) (q (q (w 0x1b5636a89cf8d1e 0x15ac0d5810b131d 0x274e1ba885493a3 0x21224eac3c908e1) (w 0xc2a4ebc39b06ea 0x45c28549d981ea 0x27760b0819093b7 0x270c23949df8356)) (q (w 0x259410188c49387 0x15bc2ba893093c3 0x6ac0d3880293c7 0x279e32f861e93cb) (w 0x1dfc3db839f0b16 0xf9c49b49e98e3a 0x1f6437849eb923e 0x1bc60ef82c30dae))))) (q (q (q (q (w 0x17a24f6c31b05f5 0x11aa4f7c4090b72 0x113431549f18856 0x8c01e49f38c62) (w 0x1014206850a8047 0xfc424983c693eb 0x3f40c949f7880a 0x1c2c38e49f9834a)) (q (w 0x27f60df88ec93f7 0x27024ffc5d70c55 0x81c2de4a0189ae 0x22c447985d71407) (w 0x281647d88f7112a 0x42503c5350cf1 0x1e143c14a0990e2 0x1624506c7231417))) (q (q (w 0x28463dd8744941f 0x209a509c2a1075d 0x1d1a50ac81f0d36 0x1ab437e47478f0a) (w 0x1bf64d185888d5b 0x1dfc3b3c7e10ecd 0x28663588710942f 0x1dba386c7dd0e19)) (q (w 0x1a6c46a4a199432 0x1a6c4754a1b9196 0x21d40084a1d9262 0x283e507839c90eb) (w 0x42434c8690021 0x21940084a1f90f2 0x1aec3da86dc90cb 0x11aa070c0e103be)))) (q (q (q (w 0x1f9434746bb87ce 0x273e4e787028fcb 0x5a24ccc52f1331 0x420b4c16b0016) (w 0x1be20b5c3c710f6 0x1ac4380487b8fc2 0x1d663eb87589443 0x289627c8a238d9e)) (q (w 0x1b3a3aac7e10ea9 0x21840084a278d5a 0x28a63dd87e690c3 0xeb2515c7590e85) (w 0x28be1c28a2d850e 0x1dfa518c207061d 0x1ac43694a338eaa 0x1b4e29a86748d63))) (q (q (w 0x22ec476831b1299 0x1c143ed86d8946b 0xa1c0f94a3783be 0x249443881f29473) (w 0x28ee39483b890e3 0x1b8251ec3850759 0x28e2355c1df0d56 0x75c18746e1851a)) (q (w 0xa541d44a3983a6 0x290638686fa947f 0x1da23f0c7e10e7d 0x29163ab8a438fba) (w 0x1194523ca110da1 0x1a4434b894c9493 0x23b434988fa9497 0x1a6c34a894c949b)))))) (q (q (q (q (q (w 0x1a4c4644a4d949a 0x1b8451e4a4f9176 0x21e44a1889f03e6 0xe1414d83ac8dc3) (w 0x2464524819290f3 0x28965128192947b 0x247a524c7d70e85 0x9e2528c5790aea)) (q (w 0xfcc0308a53840e 0x2956047847108de 0x295e4b384af126d 0x1a3c1ce898b0fbd) (w 0x236c1ba88509317 0x215c1ba88e094b3 0x23ac25788f894b7 0x297e2e285b494bb))) (q (q (w 0xcca4c9c9930325 0x4251bc95f146e 0x28e40084a6190ba 0x21b643680109473) (w 0x24c2531c58f128d 0x18c2532c84b02aa 0xe2c0c14a6793ee 0x12ec2834a698ac6)) (q (w 0x74c1064a6b8a5e 0x18ac20785e8841b 0xb941634a6d8c5e 0x29c60a9885094df) (w 0x1e143f44a7391b6 0x29d636a81928fd3 0x292c4a4869312e5 0x16942d486729497)))) (q (q (q (w 0xefc1e2853a94ef 0x1034208863094f3 0x103422184a494f7 0x1ee253ec47108e6) (w 0x145c4564a7f8d5e 0xf042524a819136 0x1f5c3e04a83877a 0x10ba543c70f150b)) (q (w 0x2a2623884730886 0xa9a545c5fb0c55 0x1f7437d4a8d8452 0x105e1178416951f) (w 0xe6a548c47508e1 0x27ec1b44a938e3a 0x1f6434e4a958736 0x77c00186d7152f))) (q (q (w 0x2a6e32286649533 0xea3dfc7dd0f7d 0xc6c47a4a9d8826 0x1a740014a9f92de) (w 0x10141f9469d8d3e 0x90a34fc47308de 0x2a8613c827704aa 0x2a840e981d504f1)) (q (w 0xc6418d88349543 0x224418d88949547 0x2a9e24b83c6954b 0x165a359c6b30e25) (w 0x1bfa2cbc1d90b46 0xc6c1cf47138d5e 0x1cfe4e2873e9553 0x1abe3dc86af0e41))))) (q (q (q (q (w 0x187a3dcc2bb11a9 0xbea4e2c5c5091e 0x196431d4a419482 0x2ab627086549557) (w 0x9d2557c7bb0f4d 0x9d2558c25704b6 0x1c4c3c94ab38442 0x2ad615d83688e27)) (q (w 0x18323d1c7dd0f45 0x1f5c3d24ab78c4a 0x1f0631d85f30f82 0x1d3255cc27b0c61) (w 0x2aee394874d8fb2 0x1cea55ec5c30b61 0x25dc454473b8fb2 0x2b06157830a957f))) (q (q (w 0xfc2561c32111f5 0x2b162868507080e 0x11ca3ebc7d70f21 0x137c1e34ac787ce) (w 0x112c4fa85071593 0x2b360f682ac9597 0x17a2500ca010a15 0x2b3e314862f045a)) (q (w 0x1da2568c3e90a19 0xabc1874a8f951e 0x2b560f3835a95a7 0x199256bc4d9078d) (w 0x163c47a4ad98a3a 0x170c33c4adb91e6 0x19d411785e695bb 0x190c3314adf8ce2)))) (q (q (q (w 0x2b8e55785f695c3 0xeb240bc8170021 0x1ca2572c3af05ce 0x1ca61dc8003152e) (w 0xac615882b91531 0x19e033838302f5 0x211a0f0c1e10021 0xfba15cc91f02ae)) (q (w 0x123c2c54a97880e 0x1ef63c287bc95cf 0x19d24edc99913b5 0x161a574c671045e) (w 0x3fc0c74aeb9346 0xb141854aed8af2 0x2bc63ee86cc95df 0x26a634789a90cc9))) (q (q (w 0x1f8a579c9ab0b0d 0x1a3c2a48af59486 0x152c54782fc95ef 0x1ca2547c4af0576) (w 0x190257cc41b0842 0x18aa57dc5f906c6 0x102c01e4afd8542 0x175c3184aff804a)) (q (w 0x13e4519858a9603 0x2c160df83aa9607 0x263c3b4caf10ed1 0x1ca2578c1610a9a) (w 0x18c2583c4b10952 0x199c13d8b098b86 0x1532585c32d073e 0x1db2586c41f02aa))))))) (q (q (q (q (q (q (w 0x17e42a487a70f76 0x8fc0f947a7883e 0x2c3e10482010022 0x29ec3158609078d) (w 0x2c4e0a9818e9623 0x9e258ac3e70a19 0x15c2374ab39566 0x285c2c34b1780be)) (q (w 0x1c6c39e4b198a96 0x2c6e00184270d52 0xbf23c1c7bd0f05 0x28843ae47bd939e) (w 0x1f9e3f3868e9443 0x1d1623387450f76 0xbf23ddc6d5031d 0x2c7e0c78b1d944e))) (q (q (w 0x2252590c07d14e9 0x11f430c4b23854a 0x80c2ed85bc964b 0x2ca623c858a964f) (w 0x2062595c29f075d 0x1fa43ae4b2d834a 0x2cbe27c87e98d1e 0xee23f1c7e30d1d)) (q (w 0xe1c58247338e66 0x2cbe0858b2e9663 0x16c43478a290f25 0x20623c9c8a90b8a) (w 0x269c37c4a298232 0x2cce31086708df3 0x2c0e08081b91605 0x1f7e3ef89a70b05)))) (q (q (q (w 0x1faa3aec7850eb9 0x1a3c1b689a78d66 0x1c0e3938702966b 0x141a59bcb0b1129) (w 0x2bca59cc505005e 0xac2354b3b8372 0xd1433a4b3d88de 0x2d060138472967f)) (q (w 0x14125a1c1ab1129 0xfca5a2cb3907e2 0x19e25a3c46b167a 0xb41064b498686) (w 0x16c25a5c3090616 0x5fc41d4b4d8fae 0x2d460d487f4969f 0x22525a9c10b031d))) (q (q (w 0x2d560cb81ab075a 0xc2a5abc5c50b61 0x88c33c4b5981a6 0x16f25adc5df0b7a) (w 0x2d7e2ef8b5d8406 0xfba396c72d0771 0x2d862dd85bd0062 0x26f62dd89bd0b81)) (q (w 0x2cb25b1c5d70ce1 0x217642e80110226 0x179a5b2c1bb0fe9 0x5842a64b67844e) (w 0x143408c853e96d3 0x1cc41dc4b6b8a0a 0x2db612886008e63 0x16c42db82170ba9))))) (q (q (q (q (w 0x1f7e3ef868e96df 0xee25b8c1611125 0xa943fa4abb9576 0x2dce0d581a9112a) (w 0x1a3a3b7c7850edd 0x42c17e49a7934e 0x2dde4dc88a896eb 0x22923c9c7931149)) (q (w 0x269c1b44b7796ee 0x2a941968a2896f3 0x29243c84a29912a 0x26ae4d585888f23) (w 0x152a524c36f0751 0xea257ac68f15ea 0xf442304b7b845e 0x2dfe1e8897896fb))) (q (q (w 0x18a25c0c3e70a09 0x1f40c84b838bae 0x8e1128022970b 0x82a163c1d7058d) (w 0x74c108420b83a6 0x19562d486548423 0x9022ccc1d90b31 0x754121424183aa)) (q (w 0x83e0e9820e8487 0x27ba164c1d70591 0x169c30649ef8b4a 0x179e2d285e68c1b) (w 0x17a22f5c5a50bd5 0x75c53745e98b4a 0x2afe1c68abe94df 0x8f2556c5a91559)))) (q (q (q (w 0x1a444cf423d839a 0x17462ce85d0933f 0x2672325c5a10c95 0xec41ee499d8d36) (w 0x10a61d9842887bb 0x174a213c3b3084d 0x16742ea45d38b3a 0x19362d0864c8bab)) (q (w 0xb02161c1cf0585 0x72c0fd42c1839e 0x180e2cf860283f7 0x12e225bc3b5096d) (w 0x73411d44b9876a 0x7f60e581fc8477 0xf621edc3b107b5 0x7442c943d98762))) (q (q (w 0x16460e885908b27 0x27e22cac1d10b29 0x44c53549f98ade 0x29a60378a6894d7) (w 0x263a55bc5a7156d 0x1a5c573498f8aea 0x277e2b789de95cf 0x28da378c1cf0de1)) (q (w 0x7545874a37911a 0x2c6e1d98b1a961f 0x2c1a57cc3b315f1 0x15a458c4b07876a) (w 0x2c0e28c8b029633 0x263a4f4c69513d1 0x1a9c0014b878342 0x1aa635480028d4f)))))) (q (q (q (q (q (w 0xa350c6a10005 0x1a9400146a38d46 0x1a9636b81de8007 0x77a36bc6d903bd) (w 0x1b740ef46d98db6 0x77e36f81de8db7 0xee216ec6f705b9 0x1cbc1dc46dd8e56)) (q (w 0x1a3e3f5868e8773 0x1b0a16ec7dd05b9 0x1e1436346c38f0a 0x1b2639386c88d8f) (w 0x1cd236fc7d90f11 0x1f6435b46f78fb2 0x1af63ec86bc8d6f 0x1ba2371c7d90dc5))) (q (q (w 0x1f6c35046e98fb2 0x1b5e3ed86d68d43 0x1f2236ec7db0db9 0x1f4435147278fa2) (w 0x1b663e886d88d47 0x1e72395c7d10e59 0x1ed4001472d8f6a 0x1b6e3da86da8007)) (q (w 0x1d421dcc7b50771 0x1df43bc472f8efa 0x1a9e3be86a68e6b 0x1bd2398c77d0e61) (w 0x1c6c38446f58e36 0x1aa638d86a88e13 0x420e9c1d30021 0x76400841e583ca)))) (q (q (q (w 0x7560ea801083b3 0x420ebc1d70021 0x21fc00841e383c6 0x1d4644580108e37) (w 0x423bcc8870021 0x223c008477d9072 0x1e2644180108f0b 0x7ca008c7f30021)) (q (w 0x340f940098012 0x3e00781f2801b 0x16420f9c3b70b25 0xedc2ca4591876e) (w 0x7ce2cd81f28b27 0x164a2c8c59b0b21 0x168c2cc45938b36 0x166611389ee8b2b))) (q (q (w 0x2d4a3cec44d156d 0x15d457847b58af2 0x1f460028a548f93 0x2a3a3ecc579165d) (w 0x63423347db8ae2 0x1d64508854f09f6 0x1f8c3f287e71486 0x1fae20f8b7c8fbb)) (q (w 0x1fce006800903ad 0x1f8a41cc3750735 0x107c57b487f9486 0x221e228862e9107) (w 0x2252445c605159d 0x17344d8488f8756 0x1ad438e49ef8b96 0x2a3e0aa87b494ab))))) (q (q (q (q (w 0x2ade2338a470321 0x11ac578c05b085d 0x4143544af788e2 0x1ca2597c1930212) (w 0xeb25a9c3d30796 0x8743554b7d8706 0x2e2e52a839e9713 0x22625c6c71d0739)) (q (w 0x2e3e20c841f0d76 0x34007800914c1 0xd341a3829b1723 0x2e4e45183ab075a) (w 0x153a5cac0770321 0x5545764b9782a2 0x2e6e15789ba9733 0x29225cec7a30be5))) (q (q (w 0x4745304a498622 0x12d457c4b9f8236 0x2e8e1e484609743 0x2e425d2c76f0f29) (w 0x2e9e4518349069e 0x11c25d4ca550735 0x2eae02d800507e6 0x2c7a5d6cb47085e)) (q (w 0x3d43dd4b1f8576 0x15045d18504975f 0x3d42854bb1894e 0x2ed608084f69767) (w 0x27625dbc02903a5 0x190c31d4bb9855e 0x2ef6398879e9777 0x17425dfc10515f1)))) (q (q (q (w 0x1d6a5e0c6d70f36 0x163c27a85f3155e 0x2f0e257841f07a2 0x27525e2c05b14c1) (w 0x229a4eac4f900ee 0x9ec30f4bc7883e 0x199c188865b075e 0x1f4c33087b70fa6)) (q (w 0x2f2e0a8817e9793 0x2f36354873907b5 0x187a5e7c4a70a0d 0x1daa357c39f0d5e) (w 0x3240794bd1950a 0x1432079c1850302 0x170c3144bd38056 0x12745b2839c97ab))) (q (q (w 0x2d96315862904f6 0x2f5e2f9824b0c05 0x228c5c84bd98bf2 0x2aee55d84b89723) (w 0x1245edc0bb0d51 0x2f7620f85f70a9e 0xf2c1e985550e66 0x1e8c27a84f70a92)) (q (w 0x1f943f187591486 0xf1c45384c5083e 0x228445185fb0c0a 0xf725efc85b112e) (w 0x118c4bc83dd8036 0x11f43ef4be188fa 0x174610f85d08fbf 0x163c31a89a90cc2)))))))) (q (q (q (q (q (q (q (w 0x1ebc5ec87e5132a 0x12b436e872b0f36 0x1f8c3d1841f1106 0x107c2c785f297c7) (w 0x1ce25f2c5fb114e 0x12d4021801b0d52 0x15344bc846317c2 0xf1a5f3c47d0a92)) (q (w 0x16225f4c5610ac6 0x282c2a684630312 0x1f8c4e68a430e8e 0x16b430c4189883e) (w 0x1edc2f98be112f2 0x273435a87a30e8e 0x1aac3d945ad8fc6 0x2f7e2578bde97d7))) (q (q (w 0x1ca25f6cafb0a9d 0x8e45f684ad096a 0xf3430c85f90bfa 0x26f445285c50b1e) (w 0x25e423183c90036 0x228445188a908fa 0x107c456885b112e 0x290c20f8b6897df)) (q (w 0x1cdc1ee4bf18fc6 0x15f436e846308c2 0x88431843dd8a46 0x11842ed84750b7a) (w 0x141407683c91722 0x2f2c2a74bf389d2 0x2f7a5e5c4a709ba 0x2f2c5f9889b1502)))) (q (q (q (w 0x22945f885571076 0x18143038be5078e 0x228c33e86850d06 0x1f9c53f8bef083e) (w 0x290c3d189cd0e8e 0x224c3f28a850fc6 0x2f2e45588a70b2a 0xf745d8858f17d9)) (q (w 0x154c2aa841f0afa 0x28a43334bb189d6 0x18a43fa82a50b86 0x118423a847f0c5e) (w 0x2f7e28385050792 0x129c5f9c1610a9d 0x225c4508bb117be 0x1f944ca8a85083e))) (q (q (w 0x1d1c3f187a31486 0x22744558bf1139a 0x226c2578bf297bf 0x2fbc5e58bde97e3) (w 0x27343a387e714fe 0x2fc42ca8a850f46 0x22b43f287e31486 0x22ac44988a7083e)) (q (w 0x55c5a74bcb913a 0xcb44474b4f82a2 0x153c31a89a90622 0x26642718819169e) (w 0x1a0c30285f3078e 0x229c45185fb0d0a 0x1f8c3d18a431126 0x2f8a31ac50f1156))))) (q (q (q (q (w 0x223e2c1847908ee 0xcb45a7c1b90735 0x20641b78387112a 0x2f7e270852f0d16) (w 0x6142e1844f0c51 0x190c55682ed0cc2 0x2b3a5f1c50f0d16 0x2d942c585db08ea)) (q (w 0xe2444a8b910356 0x2f8c1b7838b070e 0x155c41d8bdf078e 0x143c31a888f0aa2) (w 0x2fbc3078bf11796 0x1e8c3a38a0b14fe 0x1c9454289951486 0x1f943f189cd0fce))) (q (q (w 0x1654449841f0d1e 0x228445188ab114e 0x2264456889f112e 0x2d9622b8635913a) (w 0x6f444a897713d1 0x149c41d8819037e 0x65c2c4858b0aae 0x2f2e253850492ef)) (q (w 0x2f8e23e8189114d 0x8ec35484b517d9 0xf542c785f9008a 0x25e423183dd0bfe) (w 0x145c453841f0b5a 0x2a143b7874710b6 0x1ccc3f187a30fca 0x1cac37586dd0e6e)))) (q (q (q (w 0xfd444b88a10aaa 0x2734505897716ca 0x154c456847d0d6a 0x84c0ef43dd97c6) (w 0x16cc30f864717df 0x17fc2e2858f133e 0x1f5c23e85ad17c2 0x1f9c53f87e5132a)) (q (w 0x153c0218bda8b5b 0x6c2d684af09ee 0x229c20f897908c6 0x1cc4399873707ba) (w 0x2f8c2aa85530dba 0x282c4bb8b6507ea 0x1ad43a3875d0ede 0x225c450847d139a))) (q (q (w 0x13021eec8ad10b6 0x16b6285850501a6 0x25de0d58b931129 0xf8c5b2c5d90b75) (w 0x2f6e04086a89727 0x14141e4815f08ce 0x15343a3885b112e 0x129c4e6876f083e)) (q (w 0x11dc3998883096a 0x148c28f88a70312 0x225c450850f1502 0x223c4534189915a) (w 0x22844e68a0b0312 0x6261ee88ad112e 0xb4447c1190415 0x2f8e15283ac97c3)))))) (q (q (q (q (q (w 0x1fd441d8bf1870e 0x6e40db81af112a 0x2ec444941b7832e 0x1dbc54287a3114e) (w 0x27343f287e30e8e 0x62445688971142 0x20625d8ca810a1e 0x1fd40de81c1166e)) (q (w 0x65c2c5847508fe 0x16544528b930c6a 0x2734505845717ca 0xe1c44a4b37915a) (w 0x65c4bb81ab1727 0x18a420485ac92ef 0x6f431a83bd0a66 0x162c23a847f0fea))) (q (q (w 0x2c8a4bbc45712ee 0x1fd4591c62f1616 0x6dc2c5847508fe 0x282c59b89771032) (w 0x229a4bbc8ad139a 0x216c44b85fb17ba 0x2f762ca85ba966f 0x2c8c40c4be58bb2)) (q (w 0x11d423f87f5037a 0x2f9431a81970b16 0xf2c4528733166e 0x13d41e883d30792) (w 0x25dc44d84af09ee 0x282c39289950f46 0x1f943f1875d0ede 0x225c45089cd0d1e)))) (q (q (q (w 0x154c2aa88ad08ae 0x22a40c485571076 0x16ea0c4cbb107ba 0x62445543d387c6) (w 0xf761a38b908313 0x18d620484050c51 0x25de317840f0c55 0x7cc25c872f0f15)) (q (w 0x2c8e30283c68f17 0x198433382d70c95 0x2ec608c850a966f 0x2f9658280ff1031) (w 0x2fce21d843708c1 0x118402380170d51 0x111c2164bf588ca 0x19842e88664885b))) (q (q (w 0x2fde0e083ac8ba3 0x2fe636e879b0ba1 0x1dd639587750ab9 0x12da5f2c38717c9) (w 0x31631e863b018a 0xeba5fdc37f0019 0x2ffe0e08bfd854a 0x119423080470851)) (q (w 0x300622480aa8853 0x217642e81171659 0x2db2596c0f5031d 0x171430c861f0882) (w 0x300e1e4850a96db 0x10dc2f94c058b62 0x1aac3d04c078882 0x6260c4889c9813))))) (q (q (q (q (w 0x302e2e084090b79 0x142a5eacbd50b61 0x1bf40c74c0d87da 0x303e38e839e8dfb) (w 0x304608b811314c1 0x2be2609c0e301b5 0xf4427a4c158212 0xef420285ac982f)) (q (w 0xef41f185ac9833 0x307607a8bce9837 0x1f3a0c4c189113d 0x1bac11e4c1f8d56) (w 0xafc31f46eb8db2 0x2ef65de85d29843 0x82a611c33f0751 0x30962de85bb0062))) (q (q (w 0xc3c18682df058d 0xf8c298850a984f 0xc44287867487c7 0x12cc08284fa9853) (w 0x30b62f083c69857 0x30be298852d078d 0xf4a618c5dd0b75 0x101c5b043d38bba)) (q (w 0x14dc1e34c338b76 0xd441d745398a72 0x137c225897e986b 0x30de1a8867892ff) (w 0x100c5dec21d1779 0x19ca61cc6190c3a 0x1cca61dc6510672 0x1aa439e4c3d8992)))) (q (q (q (w 0x1194214807f0102 0x8ea214c3d11856 0x1cf635286e98dd2 0x30fe3f28a850c75) (w 0x25e2620c5c30b75 0x129c2a385050792 0x31165ad8b909887 0x1aa2623c4190a9d)) (q (w 0x153c399804302c6 0xf2e00d84af0796 0x31261c4838b1721 0x3124345864f0b59) (w 0x20ec44983cb1136 0x22842a885530aae 0xf24455885b112e 0x12bc1fc8be68797))) (q (q (w 0x17f41e588830fbe 0x25e430c84630bf6 0x175c2ef88a908fa 0x62442d88970b56) (w 0x1edc2e1889f083e 0x27343b787470d6a 0x2f9e455889d114e 0x2fb411c84b50d51)) (q (w 0x15542a987331126 0x17e442d88971142 0x1bb40b0823a9897 0x153425a80490d4e) (w 0xf341258c4b1106 0x16c42fc85f307aa 0x1e8c5f388a50b1e 0x1f8c3b787d7150a))))))) (q (q (q (q (q (q (w 0x216c44b89cd0fca 0x2274453841f1156 0x15225f3c5c3113e 0x3112621c54d1886) (w 0xfec5de4c458c0e 0x11f44bc861d0c32 0x22842fd8c451152 0x2ef62d58657112e)) (q (w 0x18a42dd84751745 0xf2c11185be9747 0x11f44bc84630792 0x19445de8ba31152) (w 0x154c2aa86710cf2 0x20645a788948797 0xaec4488345067e 0x190c188863d06ba))) (q (q (w 0x17e444986710cf2 0x1e8c1e588a50b1e 0x1edc3a3876f150a 0x27343f287e30e3a) (w 0x107c2ca88ab0d6a 0x62444f889d114e 0x2e8c45443cb97ce 0x10cc5de8c430b7f)) (q (w 0x12b444d83d3078e 0x1edc3a3876f095e 0x228c35a89cd1106 0x229c20f85951156) (w 0x193c1e5889f113a 0x6245f386710ca2 0x18f41b188929107 0x15342fc86710c86)))) (q (q (q (w 0x1f8c3b78a850f46 0x22942c789cd0fca 0x6245f383cb1106 0x2274453841f1156) (w 0x220e2568ba08797 0x20ec5d0cc490d15 0x18642a885570bf6 0x22a43db847d0fbe)) (q (w 0x19a42eb85df0d6a 0xf2c287889d0b86 0x182c2df4ba38312 0x2d7c1e48b9112f2) (w 0x228c6178c3b0b76 0x1d1c5d183cb0312 0x115c61945bf939a 0x2ef62ca8ba30796))) (q (q (w 0x118445484750c61 0x30941e4822112f2 0x2ef42df85bb0b7a 0x2e8c2ca89cd0e8e) (w 0x16fe44f889d178e 0x161c3ef81b71151 0x2e8e2578c16836f 0x1ad43bf81b7113d)) (q (w 0x2e8c44d85351032 0x16fc45289cd0eba 0xf2c455889d0a1e 0xf3462541898312) (w 0x6de2c7841f07aa 0x16dc23c80191895 0x6240db846108ce 0x1e8c453841f0b1e))))) (q (q (q (q (w 0x1d1c3b787d7150a 0x22944e687e50fc6 0x22ac44e889f0b7e 0x6de3f48ba28313) (w 0x30921e5c4750c5d 0xa7431945bf96b6 0x1fa607e818e8c67 0x152a5dec22d0bcd)) (q (w 0x1dbc27b8bc7830e 0x6945794be78eba 0x16ea60bc5351032 0x101c5a34c4387ce) (w 0x305c44f4c4588d6 0x2f9c5794c178a1e 0x226c5f3c4af139a 0x143c455889f182e))) (q (q (w 0x1dc4ee4c17913a 0x16c2627c46f189b 0xf244528c518b1e 0x315623586bb18a7) (w 0x129c5c08c530a09 0x315e0b0854a98a7 0x1b5c3774c59894e 0x26fc2854285850a)) (q (w 0x193c56f46ef87d2 0x10646298548937f 0x9143554c5398aa 0x171c1a187331722) (w 0xadc15d88a91122 0x228433e88930c52 0x19442e1885b112e 0xf1c10b84ad0866)))) (q (q (q (w 0xf7c2db863b0c7a 0x22942d6858f0792 0x19e462186430c9e 0x165462985c30ce2) (w 0x62444c88a3114e 0x2a143eb89cd0ede 0x26fa10bc8ab0fca 0x1d8429549bf877a)) (q (w 0x16b41ec84c50dee 0x16c401083c907f2 0x30dc5a147618b66 0x142c5f085c09687) (w 0x2f861f38c430bbe 0x2d0a3b0c4eb0ec1 0x22942c787610b86 0x22ac453859517c2))) (q (q (w 0x22640d288190cae 0x1dfc3eb85830b12 0x85c23a86b50fca 0x85e44f8c170312) (w 0x1d86045808714c1 0x109e51d873b084d 0x11ac1e4818709f5 0x1cec03b8b2e8e77)) (q (w 0x226442d889708de 0xf5c2d8473b8312 0x304338869d0b86 0x163c31d86410c86) (w 0x1904168864c965f 0x193c1e34b438c76 0x22a42498b63092e 0x22945a185ed1872)))))) (q (q (q (q (q (w 0x1f2c39d8475165e 0x107451d87330772 0x225c45088a3114e 0x195c0c4889910b6) (w 0x1ad43db85110a2a 0x2a143eb875d0d62 0x12c20c8be70fca 0x27343b785490a96)) (q (w 0x5ea39dc8ab095e 0x18ba597c1bd00d6 0x1cec44d4be1853a 0x85e60b889f042e) (w 0x16fa39dc5191769 0x1aa22dfc679068a 0x1904448803f057a 0x129c08c885d0e72))) (q (q (w 0x84282850b07b2 0x16c42d983c907f2 0xaf644d885b112e 0x11c210bc2171139) (w 0xf9c35d86ef178a 0x2ed63c1861c8e73 0xf6a5a8c49b16a1 0xf6e27b84f5003e)) (q (w 0xf9c39c80d30a15 0xf7c2d647399702 0x1642374bc5877a 0x142c6088818982f) (w 0x199a608c50f0a4e 0x15243b589951376 0x2e7c5b584a701b2 0x10bc530820b0782)))) (q (q (q (w 0x143c208805b0052 0x1ce435d8471171e 0x170c4538217115a 0x310c1f385c1044e) (w 0x22740c488990b2a 0x28a40e283ae8e73 0x2c544bf899917be 0xc4444f88a31702)) (q (w 0x62444c889318b2 0x1c943b389950cce 0x160c3c3877f0f02 0x22742e188ad113e) (w 0x126c313862108ea 0xf9c4de8493078e 0x310c39c840f042e 0x228c0c488990b2a))) (q (q (w 0x2064002888e8e73 0x143c2938c110a16 0x17041138739111f 0x22b444f83e71886) (w 0x62444c8595042e 0x28a65f3889c8e73 0x1ce454088ab1136 0xf6239cc217113e)) (q (w 0x16cc36e80210e6e 0x171424484830c8a 0x2284454879316ee 0x1f5c4528189112e) (w 0x129c2864a618fca 0x106402d854910ba 0x18c242ec46b08e2 0xf242d885c316e6))))) (q (q (q (q (w 0x298442ec8a510ba 0x62444c8af30b06 0x1dbc35a877f0b1e 0x22943f287d7139a) (w 0x314a530c4eb115a 0x62444c88a90b8a 0x1f943eb89cd0ede 0x143c44e88ab114a)) (q (w 0x2dce596850696d7 0x18ec2f984a70a8e 0x314c56786590bf6 0x143c5e28b6b10ba) (w 0x2264451889d14c2 0x1dbc358858f0312 0x1f9454287d7139a 0x22b445287e30f46))) (q (q (w 0x2d44454485d9156 0x149c40c82bd0b8a 0x11d42c185890a1e 0x62444c84eb10ba) (w 0x1f5c35a877f0b1e 0x22b445287e5150a 0x91c2fa42bd9156 0x8540ef85ff0c36)) (q (w 0x191c33385b30e62 0x171424484830c8a 0x225c45088a916ee 0x1f4c3db858f10b6) (w 0x1e8c3f287d70d6a 0x28a242ec8a50fc6 0x229c15e889b1502 0x1b7439b42bd9156)))) (q (q (q (w 0x227c39c82bc9453 0xe045c84217842e 0xa0435542bd870a 0x7dc2d9473984fa) (w 0x42c0c94a618b9a 0x2dae16686f096a3 0xea42e1827b0c35 0x7041d54b778ce6)) (q (w 0x2e7e19f83aa971f 0x11ba5efc4451591 0x111c3144be780ee 0x124c2eb86bb1823) (w 0x2a9e2498aa6986f 0x11c261cc2290c61 0x2bc61f386bb15e2 0x14ee1dd83c10a75))) (q (q (w 0x2bda629c10b131d 0x31342384c5987be 0x316e20c8472989b 0xf724dbc9b70ccd) (w 0x2d541d5829f0532 0x1fd40d28819032e 0xf760d588950352 0x162a5aac7310f99)) (q (w 0x310a3c1c6190f06 0x176c4474c5d8bae 0x22b41f38c430b82 0xffc5fc488f98ba) (w 0x1dfc3e9858b0cc2 0x317611c85f897f3 0x1ac42c584751899 0x224c35a89cd0efe))))))))) (q (q (q (q (q (q (q (q (w 0x1302626c1891132 0xf9c6264c5f89ae 0x62444c889f113a 0x142c0698b80989b) (w 0x313444d4c6187ce 0x35c0678b14989b 0x16cc01085b098c7 0x15042f98c4b0c22)) (q (w 0x22942c7885d1686 0x1efc3d189cd0ede 0x1f343f287d70fc6 0x228445484890e62) (w 0x227c2aa8553112e 0x1dfc2c588a7042e 0x1aa242ec89f0d6a 0x16c43d984b50042))) (q (q (w 0x180c5f682390b66 0x18a412588930b86 0x106430285f30bf2 0x216c44b846b15ee) (w 0x163c307889d0aaa 0x2e542374bed914e 0x17ec2f984190a8a 0xf242d885c30c52)) (q (w 0x1f5c2c5847517da 0x1ac43b787a30f7e 0x27343f187e50efe 0x2174453858f0d6a) (w 0x22744558c4d114a 0x62444c8217113e 0x82c182867490bb 0x136c4de8227005a)))) (q (q (q (w 0x16ec44785ad0a16 0xf9c5c08c1b0b82 0x2dca447c50f1146 0x190c31d84a70a86) (w 0x16c445685c30ce2 0x163c28782170f26 0x1f8c3df89cd0d62 0x1e4e45287e50fae)) (q (w 0x16cc2e28bcb1685 0x1bdc3e683d90042 0xf241fc8a3b0e62 0x225c45088a90f26) (w 0x227c10b85530aaa 0x163c28781891136 0x1f943eb87e30f7e 0x2ccc5d04793914a))) (q (q (w 0x312a5b9c64f15d2 0x2cb42a2819300f6 0x22b4291850b01ea 0x125c3fa83c716e6) (w 0x228c5f6849b0926 0x22742ab883b0aa2 0x2cb6453858f0a1e 0x196431d854117b1)) (q (w 0x1cc43cf87b116de 0x2cb41e485b10806 0x1efc3eb87930c1e 0x1f94358876f0f46) (w 0x22942c789cd0fc6 0x21744538595111e 0x226444b88a11136 0x22ac2a985550312))))) (q (q (q (q (w 0x1e4e44f8217113a 0x1e7e2dd84111379 0xf6a42ec2eb1721 0x1224447ca3b0dee) (w 0x27343bf875d0b16 0x225c45088a90d6a 0x30ec1054b2d8312 0x18a4110825f1722)) (q (w 0x1e042c584750c62 0xf241f584f50eb2 0xfae2eb85bb0b7a 0xbb43b38b970305) (w 0x1a2c321865517f2 0x181420c84491892 0x2bdc23585db0782 0x227444b88a10b76))) (q (q (w 0x22b430785ab0b2a 0x153c20c8c4e85db 0x1d5c4e48a4302c2 0xbb41e484f50ebe) (w 0x155c41d85511126 0x154c2d58b2d07d6 0x12bc2ca82170aaa 0x227c3c988ab113a)) (q (w 0x2e82176c1891132 0x17042dd82030c42 0xc443218be5154a 0xf241fd86670cc2) (w 0x265427b84f5111e 0x162c3bf87810eaa 0x16ac44b88a108ea 0xbb444c83eb115a)))) (q (q (q (w 0x15440c485ab165a 0x155c41d85530aaa 0x1e4c257889f042e 0x6262ca889d1156) (w 0x1ccc62584250d51 0x190400f83cf017a 0x1e8c3df84f709ea 0x27343f1875d0ede)) (q (w 0x229c0c488a50b1e 0x155442d88971142 0x12bc44f82170aa6 0x62644e88ab0f26) (w 0x153a176c3530cf1 0x18645a185ed16e2 0x1f8c3db876f0f7e 0x154c45486b5139a))) (q (q (w 0x170c453889f042e 0x22ac2ca85bf0bae 0x1f8c3df8b4287d7 0xfac45288a70b1e) (w 0x146439888190f9a 0x15f428b8a810a2a 0x13ac25781890a1e 0x22742aa85530f26)) (q (w 0x85c44f88971142 0xf8461841899156 0xfae110820a87c3 0xe7a2dfc44d078d) (w 0x1c742c586670c2e 0x1f9435a8a0b132a 0x11d44d6458b939a 0x1d5e25784f68eab)))))) (q (q (q (q (q (w 0x20ec0d58b9307b9 0x62410b889d0aae 0x12bc27a4189913e 0xf761bf817a842f) (w 0x1e061dd840715ed 0xb4416086f50e65 0x1bd634186288583 0x8b433782bd0755)) (q (w 0xeaa3c9c62f0c52 0x1e4c3038685174e 0xe8c334868a8f27 0xea21d1c62f0c52) (w 0x1a145d386730c46 0x153242dc67d0c0e 0x20ec3bf81570ece 0x137c1e385630b0a))) (q (q (w 0x65c1d184110aa2 0x224c451850f0f26 0x1a4c456885b0c52 0x1a5c454869b112a) (w 0x2a063288674911f 0x1fd423f888f174e 0x8b414d82a51722 0x107c42d862f0c52)) (q (w 0x22b434d8895114e 0x223e34b88a90d26 0x2e9c5c886510cf5 0x18a431886070542) (w 0x178c15e83a8954b 0x1a2a596c6270cde 0xa6c15e8b910ca2 0x25fc596862b15fa)))) (q (q (q (w 0x1f22596c85b1146 0x224440c855101fa 0x19ac19f83510d16 0xaf41d683a9032e) (w 0x224c42d86270bc6 0x1f2644c88a7083e 0x18ac33c829b174d 0x223c42d8b2d0f92)) (q (w 0x22b434d88951132 0x227c34b88a90d26 0x223e50b85848f93 0x1f260c487c91139) (w 0x1e4a50bc6b306d5 0x18a21d1c85b0746 0x1932228c3c708a2 0x122c31e83b90f96))) (q (q (w 0x152c2c282bb095a 0x1dbc50587bf1122 0x1e543c78157061a 0x315441d820d0a02) (w 0x158c59e846b188a 0xb2c2c78433088a 0x2e443fa88a5078e 0xa942e185d70bc2)) (q (w 0x65c11683a50536 0x22ac449862f0c52 0x137c453885b0f26 0x228445183a30aa2) (w 0x1a6c44a889d112e 0x1a5c4548693115a 0x1a6c44a8b2d0a1e 0x1a5c4548693115a))))) (q (q (q (q (w 0x2e9c5408b908747 0x216c2f1862f0536 0xaf434543a5954a 0x16c215ec85b15d2) (w 0xf2417e87138e26 0x1e4e565850501ea 0x226c3fac1010fb5 0x224440c82bb0f26)) (q (w 0xcfc1a8858f02ae 0x229c44985c30622 0x228c33886751156 0x158426c883b0aa2) (w 0x193c5b188a5057a 0xe942498497078e 0x225445688a90746 0x228c34d86930d2e))) (q (q (w 0x227c3e4889d0312 0xaf62eb85ba8313 0x1f321d1c34f0cf1 0x19a431443a58d4e) (w 0x123c5da8ae68f27 0x20660ab854a8f93 0x74a41dca350cc5 0x142a42dc02d01a6)) (q (w 0x2e4070489187d2 0x93c09484d105aa 0x5cc0b8854b0432 0x1b243b3839b073a) (w 0xdd43c3877f0e4a 0x38619688c88173 0x270a094c23504e9 0x2b441f4850b09ae)))) (q (q (q (w 0x5640ae86a8849f 0x56c0af86a685ab 0x224e21e86028d93 0x225e1b883230735) (w 0x227635a83751719 0x22fc007800d10c1 0xa413583ea9143 0x228e14a827087d7)) (q (w 0x2282452c5571631 0xa5c13a48a18012 0x22a61458274914f 0x9e2552c08f08e5) (w 0x2c6a58ccab3041e 0x90c1384b1b808e 0x289607f8a24965b 0x16f259ec29704ed))) (q (q (w 0x291427a4b6f8402 0x2d5459b4a458a9e 0x228645f88a0966f 0x2d5614f834d075d) (w 0xdfc5b8c3470755 0x2df614c8b7c96e7 0x9da5c6c69b1399 0xdfc4504b93811a)) (q (w 0x3240c24b958706 0x89c1074b978302 0x2ed610082709743 0x22825e5c25b0c5d) (w 0x6425ecc347069a 0x209a5f2c1550aea 0x2fb618c8a350a6a 0x2f525fcc1f504f1))))))) (q (q (q (q (q (q (w 0x1f5c2d94bd59366 0x216c2854c318f4a 0xa2c5364c498a0a 0x189c13a4c4b83ce) (w 0x30c60fa8c30989b 0x11c2627c0d103ad 0x81c1864a019402 0x7540e9827898ab)) (q (w 0xf9c0308b1898cb 0x82a633c47108de 0x82e2dd85c1044e 0x22ea634c1b91049) (w 0x135c2854bed97da 0xda21f4c3e915a2 0xf9c2e04a419482 0x82e1f3820a98d7))) (q (q (w 0x7a411182c70615 0x18fa636cc27041a 0x29dc4b04c6f8576 0xec451483d898e3) (w 0x129622584a49453 0xbea639c7bf0c7d 0x310c4a84c758576 0x2c5263bc5a30b4a)) (q (w 0x28061f38ac71402 0x13f626b84fd1385 0x31e620884090a15 0x1702601c50f1805) (w 0x25c263dc0290056 0x27d462c4c7d891e 0x175c2de4c598776 0x2c2623a8b0898ff)))) (q (q (q (w 0x10ba640c1f515a5 0x2af43384c83888a 0x321e20483f2990b 0x18f2644c40707e5) (w 0x17843144c8b8b1e 0x323e240861e991b 0x1e0e34b847d0f05 0x1fea648c10b09ed)) (q (w 0x2152649c8ed0352 0x324a64ac8df02a6 0x65c05989e593ca 0x325e23e84629927) (w 0x1bb2592c6971649 0x23e211dc23b0d4e 0x1d4264cc80f0526 0x326e4ae800d0012))) (q (q (w 0x327614682870011 0x327e14682870fe5 0x3400481d504e1 0x3286006800903a6) (w 0x2364006800910c9 0x9c402b8bb69947 0x3c6514bb784ea 0x32860078ca09947)) (q (w 0x21a2652c4d90981 0x23c4004800d001e 0x81408a830e994f 0x32ae20f88ea9953) (w 0x23a2656cc0b07dd 0x9c2657c8f307a2 0x312a658c2290446 0x123c48c4c4b8c0e))))) (q (q (q (q (w 0x81413c4cb388fe 0x21642938812996b 0x24fc2938824996f 0x32ee63c85e89973) (w 0x32f646a8557107d 0x230265fc41f08c1 0x113c03a4cc18b1e 0x2c1a661c0a90162)) (q (w 0x2d82662c4210836 0x331e2d183bf0b4a 0x47a664c34f075d 0x9da665c5071672) (w 0x16f2666cc7b0412 0xb413b4ccf8b2a 0x334e6278cd1804e 0x19cc33a841116cd))) (q (q (w 0x335e1e084a299ab 0x90a66cc47d0b11 0x79c658827700b2 0x186a66dc2290446) (w 0xe40a34cdd8b8a 0x13d4515846099bf 0x27343a384629457 0x9d2670c573083e)) (q (w 0x2a143204ce380ee 0x30e62f18c3899cb 0x194434582e70ce5 0x33a620f854c99cf) (w 0x16c2675c49f078d 0x1c1f84ced8f22 0x17aa677c4c10b5a 0x33c6337822f0822)))) (q (q (q (w 0x2e82679c5df0b79 0x33d600380d30616 0x11ba67bc05f02d9 0x111457b4cf9811a) (w 0x161267dcb4707e6 0x1a342ab8b991346 0xe2c345468d8a32 0xcfc18449a397d2)) (q (w 0x1a6c18c8b8a99fb 0x26d43f34cff8372 0xc462449b58b1e 0xe041d54d01800a) (w 0x14744134d03866a 0x14644a64d058a2e 0x208a683cd05106a 0xeba684c9210a4e))) (q (q (w 0x34361468d0b8676 0x343e17280d9058d 0x103e2078c4d0bcd 0x31366838d09125d) (w 0x141a683c2e50611 0x10245a24d1181ae 0x26cc2d94d138a0a 0x146441747c38f86)) (q (w 0x14644a54d15928e 0xe141d44d179066 0x1641384d19850e 0xc2406882c69a37) (w 0x1dc1374d1d861a 0x23c6334d1f846a 0x346e68d827698cf 0x3486116822704ed)))))) (q (q (q (q (q (w 0x103e643840f08e1 0x321e1dd842f1301 0x19c2691c1990fd1 0x16a41e285a50a7a) (w 0x11f445a4d25877e 0x15403a4d27918a 0x138c073853e9a53 0xdd40da8a0e9a57)) (q (w 0x1e7612f879c941f 0x2d9a652c0d71949 0x2343b04b678b4a 0x2f6619e8bd88ec3) (w 0x2d525b9c1bf16e5 0x34146844b558386 0x2da62ba8b689a0b 0x32323f9c00f0fe5))) (q (q (w 0x15e46484c8d892e 0x1d5e2b887569923 0x2c32625c1ef1895 0x15cc3f54b0d8ae6) (w 0x2e162bd8b848fd7 0x277260cc40d1831 0x15cc5d149dd8aea 0x30ae2bc8c2a9747)) (q (w 0x1e025ccc1991731 0x15e45a84781881a 0x2fb61c68bec96a3 0x1e0a5c6c56f1719) (w 0x1a5c66c47838ada 0x2d3e34d8b4e99b3 0x2aea581c56b1605 0xf144df4abb876a)))) (q (q (q (w 0x109e1d98426937f 0x319a0dbc573036d 0x73411d4c67800a 0x335653b8cd48477) (w 0x268a346c1990d19 0x1a444dc49a383de 0x1e9e2b987a69373 0x1f7a588c1ef1621)) (q (w 0x15c452247df8d2e 0x1f2634b87c8948b 0x28924f7c59d13dd 0x15dc51545798af2) (w 0x28ae34d8b3a944b 0x2f223eec57b0fb9 0x1a545854b3b8d22 0x10a62bd84289617))) (q (q (w 0x85a39dc56b0e75 0x14c45e242178ae2 0x325e2b68c969793 0x2c0a66cc56d19b1) (w 0x15b43ef4b038d36 0x2f0e2bb8bc28fbf 0x2db2207cab3081d 0x55c05c4ab38d22)) (q (w 0x2db612c860c8173 0x342635186b90105 0x328a696c05f085d 0x9c5e94ca391b2) (w 0x34be1028c2697a7 0x16ca698c2531361 0x16e45d04d338b1e 0x32845c84d358062))))) (q (q (q (q (w 0x34e601081fa9a6f 0xcd469dc3810751 0x211269fcca11a7b 0x90a6a0c7ef08fe) (w 0x35160308d4384b2 0x350e1388d1b1a85 0x32826a3c3350751 0x9da6a4c33b066a)) (q (w 0x164a6a5c07703ea 0x129c56245938f1a 0xb1c003820c9a9b 0x16942d3862a841b) (w 0x354623485c09a9f 0x29b26a9c3f10a15 0x33526aac20703fe 0x321c1f94d57840e))) (q (q (w 0x3566030869e990f 0x21026adcd570619 0x1745db4d5d835e 0x16f460585ea9abf) (w 0xcc26b0c5950bd7 0x2002382c6d70e0a 0x2342384d638aae 0x359e37281fa9acb)) (q (w 0x243a2e9cc090ba5 0xc22604c8030902 0xb141844d69989e 0x35b607381849ad7) (w 0x35826b7c207199d 0x17144ba4d61840e 0x3c6324d7192ce 0xa3464e800d1ae7)))) (q (q (q (w 0x3c3c24d75850e 0x35de4b08009001a 0x2482656ccad0b81 0x35e64a589310eae) (w 0x17e26bdc41f0a9d 0x11a404a4d7d883e 0x360626d85069aff 0x21926c1cd430c5d)) (q (w 0x2340564d859a36 0x362608c830a9b0f 0x4826c5c4af0c75 0x3c0ec4d8d805e) (w 0x363e2d18009001a 0x74a6c8c2070bd5 0x36560068d93801e 0xea238cc6db0e31))) (q (q (w 0x2d5a6cbc34f051a 0x17143314d998b1e 0x367607d86a89b37 0x4826cfc7390e65) (w 0x137c33a4da18a02 0x1b5c6b34da38c9e 0x369611685ea9acf 0xbf26d3c11b0615)) (q (w 0x27c04a4da98576 0x340078816812b 0x36ae41580091056 0x3c00680090f11) (w 0x240ea4dad92aa 0x244364daf801e 0x36c6489800f001a 0x27746d9c1531091)))))))) (q (q (q (q (q (q (q (w 0x278c0c44db58322 0x30926dcca3f1b6f 0x228c5c84dbb8bae 0x3400481d303aa) (w 0xe1432b8c71001e 0x2bf26decdb90702 0x163c49b46898d12 0x243c20f89309b7f)) (q (w 0x178c3448db89b83 0x36f42f186731b7a 0x36ce0b08db28d13 0x74c0ea88a3174d) (w 0x181c006800f0012 0x1a241a783490b4e 0xa546a78ca09147 0x1a241a783491722))) (q (q (w 0x9dc04f81c4974f 0x36e6003820f1346 0x36f60f1820f1a35 0x36f459c87f5124d) (w 0x21442b2815709b2 0x268c49b88c10aa2 0x212a2b2c967105a 0x1c040ab875d0e76)) (q (w 0x4042578da90fb6 0x7d411a82708fb7 0x26cc38685b306da 0xbf237dc6ff0df6) (w 0xae42c786fb01fa 0x161215cc2bb1252 0x24c438085191416 0xae408087db1b52)))) (q (q (q (w 0x223c2a542b993c6 0x22ec25781570a32 0xae445c883d116e 0x2f4432042b993c6) (w 0xaec2c781570a96 0x20bc4098823095e 0x278c15c88251036 0x24b434689aa8573)) (q (w 0x252c42b893d1066 0xf1c26c8b390572 0x278c2b28dbd1346 0x18ac2e1897703de) (w 0x18bc225855108ea 0x1d5c51985848573 0x2ce22b2c1010a32 0x83c6c246fb95ae))) (q (q (w 0x234c2b288d10df6 0x238446a881d115e 0xeb40cb8db90572 0x1a2c0c485510896) (w 0x19ac2eb866f08ea 0xc4431589770c5e 0x1a241a78351067e 0xe1414d81ef13c6)) (q (w 0x208a15cc8a3174e 0x21722b2c10b01fa 0x18ac34582950536 0x1a4c4d5468995fa) (w 0x1a4c2938af28df7 0x1f6e4f1894b1066 0x1df450f855710e9 0x1fd6006800f0012))))) (q (q (q (q (w 0x340078009143d 0x5fc028807290bb 0xa546db488f830a 0x2b5e34989ac9147) (w 0x1c0435881610fd1 0x20d446482bb05f6 0x65c4ba893f11c6 0x278c0cb89ac8fd3)) (q (w 0x278c18887e90d26 0x206c4e78c748fd3 0x1a4c293881d1066 0xf2465f891c939f) (w 0x83a57ec5bb1886 0x1bfc5088afd1a02 0x238c4b788c918ea 0x31344e78975127e))) (q (q (w 0xc442ca87e90a1e 0x11823f4c1f513c6 0x310c1e4890f1b82 0x340410789cf8b76) (w 0x2bf64f1850f189a 0x9d24e7c9e3139d 0x2ce600280290486 0x273c1e482171241)) (q (w 0x2bf459c820f0b76 0x1bfc3808a110eba 0x252c49888bb18ea 0xd1c3f488d5128e) (w 0x336c6a18ca103ea 0xc442ca8db71a92 0x15ec23246ff8b4e 0x273e0aa883e8fd3)))) (q (q (q (w 0x159440d80ff116d 0xeb423a86fe8acb 0x1a2430388a30c62 0x1a1431546898572) (w 0x200a1d0c3a10dff 0x4257ec1a1034a 0x250c42e4ba7801a 0x3c004871a90bb)) (q (w 0x18aa6a4c951001a 0xe8434486831146 0xe8437f83a88743 0x1a260078c9a8743) (w 0x2ada1d0c8a30741 0x54c69148a38af6 0x18b624d862c956f 0x326e18c81a30735))) (q (q (w 0x168410a82d703bd 0x36162ef83a29a47 0x35e26dcc6511499 0x12bc6374dc38eba) (w 0x16a42d2867098df 0x2e2e18d8b8a9b8b 0xeb26e3c2930759 0xf442324dc98532)) (q (w 0x2b560f68ad49b97 0x2c7e45b8565163d 0x211c6e6c5510301 0x278c34d889d1356) (w 0x2fa44234dcf88ea 0x1a6c4928551141e 0x2d3e1968b4e941f 0x187c30d84831a61)))))) (q (q (q (q (q (w 0x147c29187309a63 0x374e39c87ce9ba3 0x198c28f82db0c96 0x37426eac39b0cce) (w 0x29fc30c8ad70bfa 0xa3c4384dd18fce 0x148c5944dd78512 0x280c1038da49653)) (q (w 0x376600e81fc9b4b 0x34c428f86450cc1 0x16f469085ea9a63 0x37760ff88709bb7) (w 0x16ca6efc06502f5 0x34e62e28b571a72 0x378635286e303f9 0x17d2300c4410c01))) (q (q (w 0x1bea6f1c35d0c26 0x2abc2fa4de58aae 0x37a604782749bcf 0x30926f5cc7b1959) (w 0x2445504c258442 0x37be0ae869c9bdb 0x33ca6f8c5d70ce5 0x285c3474cf38402)) (q (w 0xa441458870942f 0x15bc0d58ba89be7 0x2a2e2e18a8a9753 0x24826fac70318e9) (w 0xa0c6474df78356 0x27164e287fe9bf3 0x6441b580770251 0xe0c1a688709bf7)))) (q (q (q (w 0x6fc5b983ad075e 0x1b544d38dfa9bfb 0x37ee0fa8270934f 0x2dcc146828710e1) (w 0x7d41374dfd9bfa 0x211c6fe88229bff 0x211a700c19f034a 0x6840cd882316e6)) (q (w 0xa4c14387ff10e2 0xd2433a4e03851a 0x381e083869c9c0b 0x2fda704c23504e5) (w 0x38c0914bf78526 0x38362418d9e9c17 0x26a2707c0291741 0x155c40c4e11989a))) (q (q (w 0x38560b0891e9c27 0xe7438e870b06d2 0xaec47489210d36 0x385e13d88b7125a) (w 0x1a9270cc4cb0c99 0x11434e4e1b8dc6 0x277459a8103020e 0x1a9448f8161131e)) (q (w 0x1ac4392839f062e 0x248434d8b8d0d1e 0x21bc49188fd13c6 0x9ec45b892d0576) (w 0x3876474837106e6 0x385a70fc69b1241 0x338c4ee4e179c3a 0x273459a86b1046a))))) (q (q (q (q (w 0x247c70f8ce382c2 0x22dc49682bb11d2 0x23444f18e1711a2 0x387630388709c2f) (w 0x1c3470fc9e30fc5 0x385458f4e2186d2 0x10434e4e15925a 0x2c4c0c88103020e)) (q (w 0x37dc70b404182a6 0x278c7084df791d2 0x1c743858ab49c23 0x2b9c37c8da88e17) (w 0x1594626892d0642 0x24bc45b8dfd1046 0xa4c3ff82951256 0x1be649089e31c06))) (q (q (w 0x1be44238de5123d 0x123c4f18e03125e 0x24ac14987ff1242 0x2e1c48f46f9852a) (w 0x2e1e6fe88230aca 0x12964c084a508dd 0x234258fcb1f1259 0x269a37ccdf70df2)) (q (w 0x336c70e49a793c6 0x247c15d8ce29bcb 0x22dc4688e01125a 0x1a4c4f186f91bee) (w 0x2e1237cc92f1242 0x1f2449046d58daa 0x65c33a850f13c6 0xd2434583ab0bf6)))) (q (q (q (w 0x1ffc43883810ca2 0x9ec1468293050e 0x269a3e4c2b91256 0x380415c892b0d2e) (w 0x54c37c836f1242 0x23446fb8387108e 0x269e6fb86f90f92 0xea418883511c29)) (q (w 0x23443e48e01134e 0x37dc37c892113c6 0x269e2ab89aa8f93 0x22dc4688ab51259) (w 0xe144384e0386de 0x10645b4891e9c2b 0x242c03b84a50aa2 0x211c0a98b850322))) (q (q (w 0x1dfc4e48767170e 0x1ffc24785890f0e 0x1a5c52885510526 0x248470082b91256) (w 0x10fc1fe8a3a894b 0x161c2c484d10082 0x1ac4505817102e6 0x380a020c1530d8e)) (q (w 0x211c0a980410e22 0x248c47e836f070e 0x29442a888b710de 0x380415c892b0d2e) (w 0x37dc37c87c91242 0x123c37e404191a2 0x70448f87ff02c2 0x5c634b8a510aa2))))))) (q (q (q (q (q (q (w 0x5c44238153163d 0xea418883510aca 0x38042528041075a 0xae449588d11242) (w 0x1f245288df70df2 0x5c63288e048083 0x16cc2db83fb0ba9 0x10fe0ac8dee82e7)) (q (w 0x40c70344a58d4a 0x17561a483aa89a3 0x2a9a020c0411135 0x386432046c78c9e) (w 0xe0470a46f98c7a 0x1f2634d8ba88dfb 0x22de19c834310e1 0x14ae36e87630a55))) (q (q (w 0x18bc31886091859 0x1d8e24e8cea8c13 0x3045b54a518c12 0x280a060c36b06ce) (w 0x346c6694b1f8b86 0x2dae1038c550612 0x31343aac7551615 0x1f4c38e892f1046)) (q (w 0x278c490869b0d6a 0x170c57089a2970f 0x21c46f2862b12ee 0x211c13d8b87066e) (w 0x1c743e98375073e 0xc4466d86b51752 0x248434d89e311a2 0x1902570c92f0082)))) (q (q (q (w 0x249c05f8b878b1e 0xc2c62a869d055e 0x277407a807900f6 0xcac352891f131e) (w 0xe7c3ff82cb06e6 0x9ec14b8df31316 0x104437892311fa 0x1a3c4e486b50e3a)) (q (w 0x2ea646887e30f7e 0x64c0c8801f087d 0x9d42e680770d4a 0x8d411b89b50b66) (w 0x17ec6a185f503ea 0x27240f482cb14da 0x1f5c3f187a30d1e 0x3472616c58f0fca))) (q (q (w 0x249c6258c2d1bba 0x24a44968ba916d6 0x249449188fd15c2 0x1a6c4f188d110de) (w 0x2b8649780411242 0x7fc596cd1b1659 0x23a4570892a9753 0x16242ab891e95c3)) (q (w 0xdd41cd87231416 0x19ac23a89a3108e 0x3794315862f12ee 0xc4419c88b71be6) (w 0x1c8e020869b11a2 0x30b62a8836f0d15 0x19d42878af31316 0x37cc61d86510c46))))) (q (q (q (q (w 0x104495869b04f6 0x338c5dc87ba99a7 0x2344669891f02c2 0x24ac39180410d36) (w 0x23a449089e315c2 0x1f4c6ea839e8e47 0x2822570c69b0e3a 0x336c6b04a098222)) (q (w 0x386c69c4cd38082 0x163c140827d06e2 0x2b843eb839f0736 0x171435a87e50e3a) (w 0xbc44378923124e 0x2344497869b0082 0xc444948cd315c3 0x183c49089e311d2))) (q (q (w 0x24b2669c89b0e46 0x262c4f484891a62 0x248c47e827b19c7 0x1ad43e987b710de) (w 0x4a40604ceb8d36 0x34e4485858f011a 0x1ffc6e886e508fa 0xa0c1c781df0dae)) (q (w 0x21bc49188fd04fa 0x1714020889b05e2 0x1a3c35983250656 0x23444f187e50fae) (w 0x33ac67189210d36 0xcac19287b70fa6 0x249c57085c50d6a 0x278c437892311fa)))) (q (q (q (w 0x30649789210d36 0x183c5b585951b49 0x334c49480c10082 0x30644d872311d2) (w 0x16cc2d880210d4d 0x17d42fc8613084a 0x1f3c37c82bf06ba 0x225c140873903be)) (q (w 0x1efc3eb839f0736 0x1f8c3f2871d0f46 0x24b448f858f0d6a 0x21bc49188fd124e) (w 0x24a446886570d36 0x9141a288230622 0x187a094c041116e 0x123c2ca8a7f163e))) (q (q (w 0x375c1cf87ff0e42 0x184e020869b04f6 0x1ffc141848f141d 0x19ac656868b011a) (w 0x16545018c0b18f6 0x9dc1388d4304ae 0x22dc09482070c26 0x10446883110672)) (q (w 0x179c20886748253 0x30f2309cc3b0ca2 0x1aac4d68af30906 0x30fc33c82b70a1e) (w 0x171c2e482450c7a 0x16cc43886430b86 0x34740fa81ff19aa 0x183c437892311fa)))))) (q (q (q (q (q (w 0x1f8c3df892d0082 0x234449387e50fae 0x1c840f486128e43 0x104493892d0b1e) (w 0x1c86307892113c6 0x14c3e880a71b9d 0x313c0468a5300ba 0xb8401783ef055a)) (q (w 0x2d7c60585c103da 0xc2413d85951a3a 0x1c841038c5516d6 0x183c06089290252) (w 0x104468889b0e46 0x23a4490869b13c6 0x4a61178b5c8183 0x198c33384cf0c95))) (q (q (w 0xfbe5f58602855b 0x18c2325c4390c05 0x11b22ecc5d9093e 0x1f3c37c47218832) (w 0x24840d580c08e47 0xb9c18440c191d2 0x7fc68e486f85c2 0x283e09d80aa916f)) (q (w 0x3722570c06b0309 0xcd419d88710dfa 0x1bf258fc0410182 0x2c7c1d583af053e) (w 0xc6c41e46fd8182 0x2d761458970963f 0x59e35186c502cd 0x1b1645085e31189)))) (q (q (q (w 0x1dc0fa82770311 0x178c3184b5f84f6 0x30f613f839e97d7 0x2c743da4cd3862e) (w 0x1c641bd4b1d8216 0x60a38cc2cf06f7 0xc4c3524ce380a6 0x98412d89fe99d7)) (q (w 0x23042eb88c484c3 0x105620a803a9a63 0x32cc3fe847d1019 0x123c28b89729967) (w 0x207a69cc5890b0e 0x11fc4864d618a32 0x178c15186309b4b 0x38440d4dcf8936))) (q (q (w 0x2b0c40f40e19546 0xd0c3f94aa39546 0xa3c0ff82769587 0x36be0068dae9ba3) (w 0x3756328834b0ce9 0x2bae547855715d5 0x375e3b784ef0a95 0x85a6eeca230ead)) (q (w 0x375c3dd4de58792 0x13da6ebcaf3139a 0x2bcc3dd875d0a86 0x25743444def939a) (w 0x17962f286308d13 0xc22216c0610859 0x1a743d64df383a6 0x156c2ac87329bef))))) (q (q (q (q (w 0x248434d88e88ab3 0x38060b08dd68ab7 0x3472701c1610f75 0x167433042038406) (w 0xdcc0ef4e058b42 0x381e39883250656 0x22e270ac5d70cf1 0x2f9270bc91f0216)) (q (w 0x10d42a64be58d62 0x15543f189ab1486 0x387603581809c33 0x2e9a711c0370151) (w 0x22ba5d3c009001e 0x1b40be4e2582c2 0x38a632786749c4f 0x33da70ec38b1c39))) (q (q (w 0x37ca715c455172e 0x1afc08741d783ae 0x37ce07381488d7f 0x38b61d883b31145) (w 0x5240a2841317d1 0x38c603280aa9c5f 0x2de2715ce2b0301 0x6ec3f74e338576)) (q (w 0x220c2a54e35836a 0x145c33348838a9a 0x51a71bc69b0636 0x16da71cc4df09ca) (w 0x2af433c4e3b87a2 0x2c7e58f8858957b 0x38f645a831b1239 0x38fe450831b1aed)))) (q (q (q (w 0x34004800f0ef9 0xe2c1c48ca29c83 0x145423c89ac9c87 0x2400787789c8b) (w 0x12bc3204e47801a 0x6d444e4e498576 0x23fc4d8489d8d36 0x26c2725c93310e6)) (q (w 0x39364428957120a 0x393e0b181650d4d 0x31061e48c411649 0x2102728c4ab0e51) (w 0x2a1c1b64e53833e 0x155c4204a878c82 0x395e3028b829cab 0x1d5a586c5571619))) (q (q (w 0x153a5e3c4af178e 0x396e0af8e59884a 0x20fa72ec2551b5d 0x20fa586c8dd161a) (w 0x2e8c4b14e5f833e 0xae44b74e61922e 0x238a732c96b1cc7 0x366e46d88df1b36)) (q (w 0x399e0cf81a90fdd 0x2dc2734c1c30759 0x7b41554b718702 0x70c5fe42ab83d2) (w 0x212c0a98b8497fb 0x2c4a735c197037e 0x66c4254e6d833e 0x2bae0cf8aea9cdf)))))))))) (w 0x207a738c29b0751 0x739c1ab034a 0x0 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(17,109962371203209),(32,14362787926),(51,58337054090517623562469515),(74,7711666852854114631814),(92,3936255768729775226597012765958295095372677149),(96,14362869846),(98,916177787583101432530488442964),(112,1116992773347090489),(121,544757697290793403921059741836),(148,1040455771153162409),(179,1825580289944514897476308764278790),(180,1278107),(181,7822338331537795268742),(184,136903694753973),(185,891425031574052344718489354278),(196,1425502),(219,38689869442725882091987023),(233,91819019944070),(234,94018043199622),(235,828762946549137542),(236,124804368777350),(239,14905419600110310195234),(240,92918531571846),(241,95117554827398),(242,99515601338502),(249,194621209362531),(253,1324087979945549830),(254,1324114368224616454),(257,1040432681274736809),(261,69823804979453883109982342),(262,8486313020257289437351),(263,1035927981128999046),(264,1035927981531652230),(267,12618090910408166268998),(285,19949416044135956002979846),(286,1342130966025822218),(288,11678351531),(289,11544125578),(295,8412683685340961161351),(304,1121528813870096557),(322,277328793864097631546246447120),(341,1080963428250927248),(342,931043344366741608341088698420),(344,16616688732438838669006218255830958086),(348,16712081601),(350,1121528813870399686),(352,19441987887311658655405553198144315410),(353,11289920813158069854226),(355,12081062034),(356,12215279762),(362,15089733922307694616582),(366,126034796609696959604080660),(374,1121523865060974745),(445,247606446115881701997610811420),(464,16175136961),(465,1121523865061171369),(466,13761568335255637671942),(476,14794739153262386675778),(485,132506990280785),(489,1121523315976626377),(492,12027664488512367419398),(493,6937391252185562137352696987500616),(494,58337349238422802915295372),(496,1121523315976560841),(497,1121523315238314134),(500,968391031765778567),(501,100067437764751),(503,277331515718200797126260490274),(519,576949579437753854169768378502),(522,1049431081818857606),(523,65289669010057027776749704),(531,262473514573395310948597170186),(532,3813882065300745560858799776979029577131638818),(534,130305953980587),(543,14351864159359312551942),(552,72846340947973834312122568),(594,2028404386283927211470834052063238),(603,12470404365078758055954),(604,12470512451469814947858),(616,14351864157160289263626),(638,8412692696942356586638),(661,2434136767347830231678982132613144),(668,1121521666105114777),(669,136354006221005),(684,123314123386407213708361757),(685,117660630130774),(690,117659959230487),(691,100954456603859264345817158),(700,3247018808625516978190),(709,2596448044912654372142095438118944),(712,194620672491619),(713,224308023345251),(714,227),(715,1884387),(716,136355079839911),(726,118761685942470),(735,1067478470241165512),(744,7627077366491404415415201427030088),(745,2434149150677748454006948261855266),(746,1121502422705283232),(748,1085494517279621265),(754,1085481872895901865),(755,1080992019110232232),(756,1117020816129196200),(757,9150666051479267508390),(768,269902968788200383292715319340),(769,1639371844329504812),(772,75264524628591471362441389),(774,131957301805228),(777,75264487744095128357609640),(790,8892393620597305114769),(793,8892393620597372199057),(794,132506990485703),(805,1639371844329496620),(806,1675405039931916340),(810,136355885252788),(836,98967590600818),(838,38991436760797490752757785),(839,28992077918),(846,14351864145614343323654),(847,8486466158039661658246),(848,14499438098204019736582),(849,14647012050793696149510),(850,14315123789751604543522),(851,14942159955973048975366),(852,15089733908562725388294),(853,15089887040847405711394),(854,3449143),(855,316946806048744554688024018976),(856,3514655),(857,3547451),(858,27717009502),(859,3186959),(861,1040449725382910154),(862,3186967),(863,118477903405421912725274630),(865,3514649),(866,75264229273503114548084790),(867,9187582063122516156623),(868,14942272563556993163270),(869,3383583),(873,1121530462063755417),(874,4722789864667475034129),(875,14499591230488700059682),(876,14647165183078376472610),(877,14794739135668052885538),(878,14499591248083033849922),(879,3187043),(880,869293695404605536),(881,3186983),(884,1751932143837470730),(885,262473513392650549699564290058),(887,972895730972352647),(888,282280554095039643588122443794),(890,132506722214096),(891,3187015),(892,112443752355270242096021554),(893,4464548966684787605536),(894,117658482778198),(895,132506721951920),(897,3547447),(898,2028399433919380983149711151349784),(900,3350841),(901,11843327642267988451354),(902,3416379),(905,1400676665629884486),(908,247606446115877198397983440924),(909,1035908187906162790),(911,316949224343213728106459562016),(912,936862535235256395),(913,123324084731801904668377138),(914,3547457),(915,3252597),(916,2028448957264014187361744988487686),(917,14647165200672710262850),(918,3285353),(919,3318099),(920,14942313105852063088706),(921,15052993570294320398402),(922,3318109),(924,123616834470152191827386402),(925,12618009843415447429145),(926,247605539200120032794440384522),(927,3023183),(930,4722789864670293966862),(931,3514703),(934,3187027),(936,80273610948722),(938,511837853857300509387526326461032374206489),(939,12618090910408166268950),(940,3449175),(942,3514711),(944,113809252556943),(945,1085492868750647441),(947,3383643),(948,2842911),(951,3514715),(954,247616118703174372530829410332),(956,1080944184179867760),(958,702641815480746012),(960,14564319433),(961,34156139369260888915304480),(962,1116972981198831736),(964,80273610948714),(965,34458149440711615975153682),(968,2941263),(969,9187582063123053093072),(974,15906513073),(975,74962256293719262833090758),(977,3416427),(979,32342381650910976496230442),(986,1288077325875019802),(988,63228361498675),(989,576512431497625622),(990,4722789852024635015190),(991,3416435),(992,35063092006408789468790858),(993,1670892643272114214),(996,53330676514872),(1000,64685206127272410331078795),(1002,2596448045819348736853068325781536),(1003,3449191),(1004,576509136654090295),(1005,684613671464960032),(1006,38688983926947801589170246),(1007,508960090381549647),(1008,3383631),(1009,27918336094),(1010,28186771550),(1011,28455207006),(1012,1504246261309030414),(1013,100949254004974105169363023),(1017,1026919683100868776),(1018,8412526040113757782109),(1035,684627416971264024),(1036,104575551798932480008347677),(1052,96718788228419618752167965),(1053,7626800087267668160892827654226016),(1069,116009685147786),(1070,98967590600800),(1072,819735405792378934),(1074,80273610948666),(1076,864771402066083904),(1078,927821796849270862),(1079,103916131229862),(1080,963869287847886934),(1082,80273610948698),(1084,132504104575136),(1085,3383607),(1087,23287824478),(1089,470969905499491962500187657180306317983750),(1091,1085489020191482032),(1093,74962293182703809416765640),(1095,544755279439118145865691332752),(1096,972895730904776839),(1097,1639371844329545772),(1099,96718788228419618550841369),(1102,3579091724402713559069),(1104,819754099772031030),(1105,2914918868503589240846),(1106,316941969865886788396133883930),(1107,1085463728873414798),(1108,1085463729074946190),(1115,828762948831142057),(1211,132506990485680),(1212,12322934001327489499206),(1213,196819561537603),(1214,196819561537571),(1215,125359158403281),(1216,113813011112078),(1217,2629919),(1218,1445707159580131350),(1219,1117019159009239136),(1220,1117019161626460249),(1221,4722789856972772868128),(1222,1117024659184681049),(1223,1288079525166710806),(1224,10552654568846659166230),(1225,316941062212147251711582584846),(1226,3449209),(1227,6443196443),(1228,1026940026482163865),(1229,12987084341976047943712),(1230,1585320401054597185),(1231,13872496542763753201752),(1232,15435874331),(1233,1099008064873668765),(1234,3088695),(1235,38689205319406831364472861),(1236,4722911482202540408888),(1237,4722803383716721328160),(1238,4722803383716452892704),(1239,8855473062466563088465),(1240,2028448957264014187371642338213922),(1241,3481959),(1242,38689869460746878073749542),(1243,4722911475605470642232),(1244,4464634545523806421080),(1245,100617260548153),(1246,74962256293719262832951494),(1247,1121528264047395029),(1248,1026940026280878283),(1249,8412692695292820635790),(1250,61148828598326733016084066016172884016),(1251,1026937277300465809),(1252,3547423),(1253,1080949679992873053),(1254,28723642462),(1255,85768014348315),(1256,86441775180671684853588023),(1257,8855139778499468304443),(1258,846813858651195502013163159567),(1259,792328777972380189047449387040),(1260,101167352135703),(1261,8412683683694915035271),(1262,1288079525166710798),(1263,10551974509357860085774),(1264,8855198355534348337206),(1265,95),(1266,12886081569),(1267,911162559004888571988586995760),(1268,8356652372349728772538716756770848),(1269,932354531118497878),(1270,11437526296992653131814),(1271,2454431560583041301546289728946210),(1272,936862535705477259),(1273,132506722082992),(1274,118211527385238),(1275,72846267160992591470190726),(1276,1288082823433101326),(1277,2629947),(1278,725165861937872960),(1279,1121528814205984944),(1280,8523422700980246069390),(1281,1044962122311065775),(1282,68311392898444387619962934),(1283,1121523864993988761),(1284,64684283546847403920375894),(1285,3514721),(1286,2892097),(1287,537328847096122237376208683148),(1288,3481935),(1289,1085473625417785504),(1290,105563317870616),(1291,4722789854223926640666),(1292,2842939),(1293,12885958714),(1294,12885958746),(1295,80273610948704),(1296,2810167),(1297,2810143),(1298,26599578134329822517215302),(1299,2547999),(1300,247614002861602096447494873094),(1301,3579091739248066830361),(1302,869298093920985248),(1303,106114617548960),(1304,1040432131183337622),(1305,2892119),(1306,1116998272918749241),(1307,614054529363309102598229131288),(1308,824241204979908742),(1309,14315123807345938333762),(1310,4868288370025977775842528279576590),(1311,1085473625686343855),(1312,18136064262251954405949466),(1313,3416411),(1314,27506309415048039130251290),(1315,2744607),(1316,106114683740217),(1317,16644964481),(1318,16644571265),(1319,136351656714294),(1320,75264524628591469214933137),(1321,1040432130981970062),(1322,21542994014),(1323,126450683011155),(1324,1035913683047817277),(1325,85769557909565),(1326,105558955417664),(1327,13208413754460270542886),(1328,13208413748962376736809),(1329,63228831621216),(1330,10469769243),(1331,596757225119620152176533700742),(1332,923333041904107668),(1333,118211795427475),(1334,74962293209726508034556072),(1335,16443138194),(1336,1035913683047768091),(1337,126454307012635),(1338,576512431497592846),(1339,16711983288),(1340,136354811551958),(1341,132505715417264),(1342,8855414550312466382990),(1343,3481969),(1344,136903694680245),(1345,131955691233424),(1346,3449203),(1347,34760233245086644238106650),(1348,113812742193290),(1349,132502963200105),(1350,7084382987553988771984),(1351,10551947485560401297437),(1352,113812742193233),(1353,15200693613227128848416),(1354,316932297315501120111107112986),(1355,977398780709625990),(1356,2028404384168011861222355525255174),(1357,113643749955256794804297784),(1358,977373487780929670),(1359,1116998267818156087),(1360,96218408665226),(1361,1116998270905163831),(1362,932356186829086859),(1363,1085492868750647503),(1364,96718788480624496352821280),(1365,111830102944390724457275474),(1366,136355885293748),(1367,3481963),(1368,103915594293390),(1369,500915750973232424705161973518060919259202),(1370,11585073225236054728730),(1371,10551960980966120595481),(1372,132506722107441),(1373,282280555275775397087943393298),(1374,108208048306936699987705926),(1375,1080959577744744497),(1376,101167351906355),(1377,75264044819574826139541676),(1378,8486470663288824971398),(1379,1040449725315760270),(1380,1026942225639637192),(1381,8412710711340798976150),(1382,8855301946026721869968),(1383,74962293209726508034818248),(1384,968389382498336903),(1385,100616455241779),(1386,1116998273120706712),(1387,4464548966684519170080),(1388,113643749955257344492765209),(1389,1035933475129811008),(1390,136903694680169),(1391,75264635363109006095352008),(1392,66497856833787026402869393),(1393,1914089222441615402),(1394,106115020226720),(1395,106389641527148872540094481),(1396,136905573990569),(1397,316941969976580766939499388957),(1398,1288077324331466777),(1399,828762948898046099),(1400,1040449725382910156),(1401,4722803383716721393696),(1402,4722789871818260496410),(1403,114363102494918),(1404,2028466290842674116885172300431366),(1405,7505387856700126030729720984199195),(1406,9663946777),(1407,109412682498185),(1408,1121528813870252208),(1409,29319661219450040407744537),(1410,869298094524833945),(1411,2028466291749516060052333485178886),(1412,132502963167313),(1413,7626978365443625745080110658355225),(1414,12765849513881301016634),(1415,69823878608786598065922194),(1416,8892375597952793968813),(1417,10551960980964577091606),(1418,1040449725517127830),(1419,114363102093451),(1420,8486322025257252274310),(1421,262466865186225991416331493382),(1422,3209985700644520198170),(1423,9150404801458388541468),(1424,4722789864667475001361),(1425,1085497817626738888),(1426,13577312604388730871887),(1427,1085494518957400233),(1428,871548477747684348346489184288),(1429,869295894494970001),(1430,96768768704678),(1431,56825896802486888877424785),(1432,106115221397657),(1433,9187577559523492823249),(1434,4722789853673566847002),(1435,511805949951477851509452113648690531991618),(1436,792729753228730503),(1437,1020120928945452853645913292880),(1438,1085463728604979342),(1439,1121530462130856089),(1440,932356186828890247),(1441,112443752355270242096283730),(1442,8486475169637500305608),(1443,8486466158589753508040),(1444,1121523865061089449),(1445,8486331036855090659496),(1446,1896072624640639046),(1447,11806461196059701379097),(1448,1288077325875019790),(1449,16617114724944771795730637837180223498),(1450,106114214731921),(1451,13208413754460270772294),(1452,950360688727310483),(1453,1121523315976634537),(1454,797233352922775664),(1455,51680335159311),(1456,8560329705974331457736),(1457,1121530463808970968),(1458,1085494518957547718),(1459,1080992019110232231),(1460,1558296054712582203),(1461,1040432681274704047),(1462,131957301805227),(1463,1044962122311000233),(1464,106115020095641),(1465,106115020071065),(1466,1396163716999209010),(1467,7464543302034975121872213387386988),(1468,4722789854223926706202),(1469,1049444828667314345),(1470,869289846577012881),(1471,100949475365906288218857546),(1472,1040450275608510671),(1473,1121528814205984976),(1474,1288072926284955665),(1475,13651108587333000773682),(1476,123616539322239865447612450),(1477,38690090763108074094198816),(1478,28723388481),(1479,869298094524833937),(1480,98967724851368),(1481,932341891634348177),(1482,7121294492848293650486),(1483,8117414157133615882380),(1484,1288079527045734425),(1485,100615380738099),(1486,1878060425422848074),(1487,1121502422705299616),(1488,1049465169229701254),(1489,103367400792108542938767439),(1490,2941275),(1491,8412526040113757683728),(1492,824255500577505449),(1493,69521130771167260804972683),(1494,8486466158589753524424),(1495,680113918785617946),(1496,972895730301067417),(1497,118761685827607),(1498,1040428282691272873),(1499,792729753094414482),(1500,101167351095319),(1501,1666466560019808338),(1502,1080992019110232241),(1503,16617195862012337906097615701350211590),(1504,2271889873848535090615370251567138),(1505,284758853980834210783664201807),(1506,118761685901513),(1507,7018560508610434882981425517879329),(1508,136903627759817),(1509,1085497266528559277),(1510,2068998919981883390543564107759622),(1511,118761685434451),(1512,3039579),(1513,118211594018951),(1514,128457260727661745998151750),(1515,901329760518984575619112189995),(1516,869296444452053046),(1517,123615579938415747535069194),(1518,15571148998),(1519,1026942225639629000),(1520,1085497266528428177),(1521,1085473625686147217),(1522,1932094270068727822),(1523,114363102478351),(1524,125359158263965),(1525,1121528812326486185),(1526,8006855301971831169081),(1527,122105197364106410166902818),(1528,1085473623807074449),(1529,12322848430735546228806),(1530,67963555842068352477073370509482319890),(1531,869298093920854161),(1532,96218677100583),(1533,68915893012521213693763723),(1534,1085473625417654417),(1535,1085473625417687185),(1536,62871706699349633019265160),(1537,118207567044679),(1538,108206830817305543899406434),(1539,1630361895557636173),(1540,927820695659610193),(1541,127008761258150),(1542,1040450275608019079),(1543,15200693613226860347424),(1544,1085495067505434827),(1545,63475173277808086433841299),(1546,16617195862012337906097615701350211602),(1547,936862535503929483),(1548,14430118089),(1549,127008090284233),(1550,118761684885527),(1551,13761721467540317995042),(1552,13651113095329265180691),(1553,1121502422705299632),(1554,70126220951324129169359015),(1555,100616455241874),(1556,136905572950073),(1557,1540294300318351379),(1558,134156257042493),(1559,1121521666105204940),(1560,1634898480936575074),(1561,8560329705974532849870),(1562,1121502421899804825),(1563,9187564043225576104141),(1564,1121528812326559913),(1565,136904768413877),(1566,96718788228417968478093329),(1567,4722888963654916227154),(1568,911193692718559914615343013959),(1569,1044962122311327951),(1570,8486479672687237652682),(1571,12766061181414520012826),(1572,972895730300936330),(1573,1117025214175502509),(1574,136353804386393),(1575,98416425255046),(1576,13208386729564038815814),(1577,10551947485560669921312),(1578,1040432681274695830),(1579,12765570287955625001019),(1580,118211393167510),(1581,113812742193227),(1582,13355924648406880313355),(1583,14564352146),(1584,1040450275608486035),(1585,1040449725315375251),(1586,788210208669253766),(1587,7933036814229268979851),(1588,684600475714592801),(1589,1040455773166624934),(1590,8486326528305781686406),(1591,111829918476942290041921591),(1592,15369437304),(1593,1878064824006098994),(1594,11437499272096421175334),(1595,125908511481958),(1596,128107534688406),(1597,127008760782983),(1598,1080926589241925649),(1599,1121528813870399654),(1600,100615380688935),(1601,14832722058),(1602,108208048433055081740124230),(1603,69521130766659259036942470),(1604,1035947225669755014),(1605,13651113095330943262770),(1606,1121528814205788361),(1607,111225898279992691517685777),(1608,1540279456911474743),(1609,7674710322558048206881),(1610,131951865233435),(1611,12322934001327489499150),(1612,797233348962942992),(1613,11806492703664571342873),(1614,8412584591307564245127),(1615,68915892971992665942253714),(1616,8412526042313250930856),(1617,98967590600762),(1618,14832787611),(1619,864790096045736000),(1620,824256600088977543),(1621,864749957629435968),(1622,8523413693231168536710),(1623,8486466149785069477952),(1624,101716571013289),(1625,1080977169931051089),(1626,824254950485901447),(1627,9150287705671201398812),(1628,1116976276981891161),(1629,9150634525731381903510),(1630,85768148836410),(1631,100949253964441708053258310),(1632,8486321992267675230262),(1633,435806883542358030672054009992),(1634,2028466291749516073564784185065478),(1635,127008962691278),(1636,1121502421899878560),(1637,7969961829223346929810),(1638,1040455770549117063),(1639,15571148966),(1640,96768768532615),(1641,96718788228417418722279441),(1642,9187577558973266985127),(1643,959381633421082768),(1644,12987016787981905813536),(1645,12416573609),(1646,111225898316026438285582384),(1647,65289410570967669760229521),(1648,4722848418062922276878),(1649,66497856824778177679360139),(1650,1896078671618916402),(1651,1121526065158389941),(1652,104576031423286146071388186),(1653,960671696029278924051612762146),(1654,1508763056686776390),(1655,69521204589671502350762184),(1656,131957033476281),(1657,1121523315976298665),(1658,70428415445186744212054163),(1659,13624369298),(1660,936862535503962257),(1661,69521389052606440527167622),(1662,1121502422369714342),(1663,3579091724402445123609),(1664,118761685573767),(1665,106115154485408),(1666,117657945710681),(1667,1103483076057931942),(1668,193138594659002634868287946758),(1669,869295345208991904),(1670,869295345141883040),(1671,16443400371),(1672,972895727415115923),(1673,8597218685024632193230),(1674,83569997979735),(1675,83570534850647),(1676,106115221545133),(1677,96768768655499),(1678,101167352152230),(1679,792729752825061391),(1680,128104850071694),(1681,14905496164052754554914),(1682,136904567341208),(1683,8855364996965891448886),(1684,918845935957803149),(1685,9150562451642387767445),(1686,13691871387),(1687,824254949143756935),(1688,9187527987483609186358),(1689,13208386729564038815782),(1690,128106460790951),(1691,1026919682899542184),(1692,58491062446367912084334588903823769617),(1693,106115221594288),(1694,106115154485424),(1695,68915892985501815422681256),(1696,7600761199081552486428),(1697,130303940485286),(1698,15906463915),(1699,869298094457921712),(1700,1035926881885814886),(1701,96768767614991),(1702,8486470661086043488339),(1703,16175112368),(1704,8523413690482456576143),(1705,69521204589668203077222534),(1706,614091105974070521880817033383),(1707,75264635363083714307678375),(1708,69521130766643865874161798),(1709,75264635363083714307678358),(1710,7084252339176946802713),(1711,792729752087707787),(1712,7084234324780115484736),(1713,648571678896660496),(1714,936862535235526801),(1715,247604330274300416515931127814),(1716,6789226069126523469958),(1717,828762948898177171),(1718,66497856869815823421874316),(1719,127558852468911),(1720,1117019159076413545),(1721,564555066033151200969620537478),(1722,8412584591307564245134),(1723,1116991675178483832),(1724,1540348726748053526),(1725,104576031423285595711594522),(1726,13355924648408021327914),(1727,7711635318310874202246),(1728,1103500670391722134),(1729,1085481871218172070),(1730,1121523315305357481),(1731,62871780364736984255660168),(1732,968375087236792473),(1733,13651113095330339184727),(1734,963879731866034322),(1735,124806650757288),(1736,74962256293718160435437736),(1737,68915413320611904489603206),(1738,8412526040113757872262),(1739,1121502422705234089),(1740,108203325485551235583762502),(1741,931005871798895127404382470200),(1742,123615100178949695544115210),(1743,18777373889419200718953653516160606242),(1744,8006783227888810475654),(1745,136904030462136),(1746,927794855592730641),(1747,968375087236792467),(1748,11437499272096421175318),(1749,810742502202212376),(1750,98967590600810),(1751,1026919682631098536),(1752,927840490828922958),(1753,10469466139),(1754,10552240223384739512334),(1755,174),(1756,134703060787329),(1757,75264524642109965081100456),(1758,569507430690109531080629567622),(1759,1035891143395270746),(1760,113256879095883),(1761,1932161894329286678),(1762,16711983320),(1763,869298093920878737),(1764,869298093786661009),(1765,100949106390486919353589774),(1766,6936696433977169379421),(1767,1121528812259319953),(1768,824254950418817166),(1769,112736502093620529255030818),(1770,136903694655641),(1771,316941969976585272188394012698),(1772,1324114368224616471),(1773,74962256293718159898493070),(1774,10588949062300115591190),(1775,56825417187140972093513867),(1776,252569993078367505851036745734),(1777,7342512083313423121744144143638577),(1778,12618469225971206258775),(1779,1914089222441812010),(1780,932341891634380939),(1781,8523413693231168536719),(1782,932341341274325127),(1783,316941969976580766939499200534),(1784,1121530463808970936),(1785,65288783476248604570755222),(1786,15975398314228970872870),(1787,13466420430076284846086),(1788,111225898279992691517825041),(1789,96768768688167),(1790,7896075754493575372886),(1791,792729753094307879),(1792,316941969976585272188394233888),(1793,4722789871266356789270),(1794,1693423836756484184),(1795,164713282643592123120496317047152742703138),(1796,792729752825872427),(1797,64684246671374755394920582),(1798,153824247165813226898073070772647151149090),(1799,1049465169229701263),(1800,74961296707188076745490488),(1801,104575662488404121520398365),(1802,1121528813870317752),(1803,117659958722583),(1804,38689205319406831163146266),(1805,10884029392041627942946),(1806,8117346603139205382289),(1807,3408000),(1808,576493741612089370),(1809,53198971783200660266270860),(1810,100061665476635),(1811,66498483964537087903039633),(1812,136903694917816),(1813,584374197137547170308611612812),(1814,355821206349496334),(1815,564567457854789595003329101972),(1816,62870046285209169762017416),(1817,38689869402176441069002778),(1818,702640713217089569),(1819,113643491624268673533354039),(1820,8154420235271450837128),(1821,13208332681419566997542),(1822,9150512902143969075257),(1823,74960116241692341310070841),(1824,8412526040113757782044),(1825,103915124400186),(1826,38689205319404632274444320),(1827,8855464075063215849584),(1828,111829881506892948957519927),(1829,27203930336646697224339496),(1830,594245071879327059109264850984),(1831,122407096840672632358789126),(1832,156546505898354161178027518096747805097990),(1833,864776896872185889),(1834,7084252339178893434944),(1835,1121528813870252237),(1836,104576031423285595711160331),(1837,12765628835850292445195),(1838,1026919682966642856),(1839,85768417001505),(1840,846820507706404479814253346903),(1841,132504104140906),(1842,106110926061674),(1843,85771571437601),(1844,869298093987930257),(1845,708160039082574618359302152209),(1846,10551974511006724628502),(1847,85768349687825),(1848,1085473625686343853),(1849,105563317608481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387273,get4 s2387273 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387273 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37be28c80ff1bdd 0x21d273ac389194d 0x39de007800d0012 0x39e60d2819f1025) (w 0x238a723c9591c8d 0x39da73dc93f02c2 0x149c4714e77926a 0x39fe19c8a809cfb)) (q (w 0x3902740c807174d 0x2072741cdab035e 0x7046644e7d9cfa 0x6943f64e85853e) (w 0xcec5094e878352 0x36ac0d7884e9427 0x21bc68e41af9d06 0x3a2663887f29d07))) (q (q (w 0x3a2e0e08299074d 0x2752746c37f0d11 0x27563f28a750eb2 0x11d44ea4e8f81fe) (w 0x39da748c9ad13ab 0x2e3a749c38306fe 0x134c59b4b8f870e 0x3a5e23e89ac9d2b)) (q (w 0x2df2745c3831d15 0xf0429f4e998382 0x2fee1c18bfa8a7f 0x3a6e48d847f101d) (w 0x31dc3cf8c1b1379 0x80a3cfc5ab07ce 0x26f619d820383d2 0xf9c5c084db0b59)))) (q (q (q (w 0x3a7e1f3850a9d3b 0x364a738c3851ce1 0x26da6c9c00d0012 0x3a5c7234ea18b8a) (w 0x32f44694ea39b62 0x2ab46c086549d4b 0x3a9e0e0817e9b03 0x1aec317844715ed)) (q (w 0x122474a4ea987ce 0x2bcc4dc87d30906 0x3a562e286b515ae 0x2a5e0178501152d) (w 0x399c4038b73174d 0x11f44104ba78352 0x3ab60aa88d29d57 0x4445774eaf907e))) (q (q (w 0x2d2c1068d1c95df 0x2c4c4c78848841b 0x3ac62c7882e9697 0x3902759c22d0b79) (w 0x123c42a4e41909e 0x34544944eb58fde 0x34b62228d2c9a2b 0x372a691c1cb1a45)) (q (w 0x15cc65f45778aee 0x372e34c8df8997f 0x39b26fcc5691c25 0x15d472d456f8ade) (w 0x15b62b68b288aeb 0x29b2594c69119b9 0x16742e94a6d9a9e 0x1cf60e6873c8ba7))))) (q (q (q (q (w 0x2baa300c59f0c01 0x167c1f745698ad2 0x299e6a78a6687df 0xac23eac6930fa9) (w 0x7bc30442b1839e 0x29460f78a508c13 0x36f22b5c56b1a71 0x15cc3a24aeb83ce)) (q (w 0x15ee2bd86d48e8b 0x2cda2b8c571178d 0x1a4c2b646d59c0a 0x2cde2b98ce88adb) (w 0x2e2a5e3c0d919e9 0xa745284b8b8d2a 0x15ce2b9888294a3 0x23f2441c3bd19ad))) (q (q (w 0x23f61d88907042e 0x1fba66bcb291275 0x36ba3f7c8010aae 0x123c6b14cdd84b2) (w 0x2bcc4d689cb1d6a 0x22960ab88a499d3 0x351a67ac6070c5d 0x342a155c3810556)) (q (w 0x17fc0ef4d0b853e 0x191439889471a73 0x121c2468327065e 0x186c30f89b70cc2) (w 0x26544a088771202 0xc9e3f38a7f0fca 0x2c4a6a3c0ff1625 0xdfc1d34d638332)))) (q (q (q (w 0x1d5c1e889369b7b 0x261c4db4e1389f2 0x145c46a4d059a0a 0x351c42a48d191a2) (w 0x39bc4014e5b9062 0x351c4284e6d9cce 0x39be49388db105a 0x396e4958e5b11bd)) (q (w 0x20d44718d4710b1 0x3fc4ea4d47925e 0x1236246873093ab 0x3ad646a8ae70ff1) (w 0x3a3e3ff8e8f0fd9 0x2cb2516c3831459 0x845144227844e 0x3ae65ab8eb78b66))) (q (q (w 0x2eca75dc1991095 0x171c4d84bb38792 0x37ec2d94ebd8b92 0x77c243848c9bf7) (w 0x123665b884a890f 0x32de293848f0fd9 0x277275fc1e9116d 0x54c1b44ec180ee)) (q (w 0x2f3e2878bce9d87 0x24fa762c33b1d7d 0x34ca66bc93719ae 0x252c4a28947130e) (w 0xa345d44ec79292 0x3ad675a88de9d93 0x36ac4d689d51d45 0x32ca4eac87110ba)))))) (q (q (q (q (q (w 0x26b457384751d1e 0x121a747c9cd1416 0x187c32284878bfe 0x261c4dc8b29065e) (w 0x251c4138d051006 0x25344a0890110ee 0x29fc747894b128a 0x32ca197cc4d0fce)) (q (w 0x20c44d680ff1d22 0x9ec197892b1292 0xb2c0e283870752 0x34647648c4d13aa) (w 0xea2197c189032e 0x275419783810526 0x34647648197189a 0x1c242ac432f8312))) (q (q (w 0x16cc10a83310912 0x26b42c3864712f6 0x38144cf85c51d42 0x35dc6a4885d0b1e) (w 0x39043448dad1c8e 0x1f5c4ca89cd1416 0x85424343318fca 0x3a84594861f0c8a)) (q (w 0x1f9c53f89871372 0x24044a0894d128a 0x3b1c401894910ee 0x9ec674894b128e) (w 0xcc416583810752 0x1f943eb838d05e2 0x121e0c48d191d92 0x21c46bb851710b9)))) (q (q (q (w 0x145c4e289268e13 0x271603c86a8924f 0x64408481050ab2 0x14540a9856f0ad6) (w 0x257c47188591022 0x15ae497888d1212 0x15ac28b89271255 0x2c4c27885b08ad7)) (q (w 0x251c42589870b1e 0x24844a4894b128a 0xea413d856b11aa 0x6fc24387090702) (w 0x65c19781250386 0x1f5c4e68a0b0d62 0x3b243f38a7f0fca 0x39ba197c1891a32))) (q (q (w 0x121e72d8d471d42 0x34147508ae71011 0x15ae62689cd1416 0x191c4d684851c99) (w 0x20342e585cd1536 0x15ac4b289711292 0x1f944ca8e11136e 0x2b9c408456b989a)) (q (w 0x7042b58973129a 0x31344ea8245090e 0x273450586b1032e 0xc4419a833d0676) (w 0x145c4a4432f865e 0x238a243c9731256 0x6944ea456b91a2 0xcc2493c85d1b56))))) (q (q (q (q (w 0xebc1c382931cce 0x249c18881250756 0x21746bb8d491d42 0x340c1c682f11d92) (w 0xcc60c4832f145e 0x391a493c28d075d 0x6245178d0d0662 0x340c384832f1a06)) (q (w 0x6241978d0d145e 0x3a841888d18865f 0x3ae2198c94510ba 0x17144cf858f0c8a) (w 0x1c266a486891b5a 0x191443e89031361 0x3a842e78d710c8e 0x346418889b71352))) (q (q (w 0x11f42448709048a 0xcc457989ad0876 0x1f943eb89951c0a 0x21642ab893e8663) (w 0x2bcc57388110382 0x27345058197129a 0x27560fa8ec6933f 0x263c2d8801f1451)) (q (w 0x20042e2858f0aa6 0x12244d78c991016 0x26b4573843b08fa 0x273450586b115e6) (w 0x1f944ca8e050fae 0x261c193894a9a0b 0xe3468288271006 0x282c1498eb504f6)))) (q (q (q (w 0x267c1988d3d139a 0x62427581971d8a 0x34144ea4327865e 0x3ad41938119061a) (w 0xcc419a8d3d0526 0x282c76284eb071a 0x267c3f287d7139a 0xc9e0c4832f032e)) (q (w 0x26a454d864713dd 0x91468c8311136e 0x3ec07b89c48663 0x154c4c789dd0e66) (w 0x122c0df893b1062 0x34f4149880d19d2 0x10ec35883311c8e 0x2bcc4d687d3139a))) (q (q (w 0x25c446f89490d6a 0x24144ab897312ca 0x6247628327110a 0x120c3844327832e) (w 0x1f5c59d847d0912 0x1f9435a85a1132a 0x35dc72385c51372 0x28bc68686e11a92)) (q (w 0xcbc27583271a06 0x1f0c32043278312 0xc3415784a703ea 0x46419e8d890a0e) (w 0x237440e858f0b8a 0x3012198c8e111b6 0x20bc589858f01ea 0x1236287848d1066))))))) (q (q (q (q (q (q (w 0x1c261e481f514bd 0x46419e850b061a 0x3d45908a288f87 0x8437d850b180e) (w 0x16cc65b87ed0792 0x12342c781c10b62 0x1f0c419882f1052 0x65c28784eb0b8a)) (q (w 0x1ac4291851f0a4e 0x1f5c3f187a3139a 0x269c49b448d8fca 0x70c0df89af10a2) (w 0x149c198848d1312 0xcbc0cb83270a1e 0x3d44c789308663 0x1f5c2d883c90a16))) (q (q (w 0x163c4e687e50d62 0x25144a389871296 0xc9c287833111aa 0x16da198c32f032e) (w 0x129c1e486411902 0x32e2246c5070a16 0x3d408c8829931e 0x1ac43df87d7091a)) (q (w 0x163c4e687e30fca 0x25d44b788e3129a 0x143c197833112d2 0x25c2198c197064e) (w 0xc341e481f5136a 0x263408c833d0a16 0xcf6287896512d6 0x36ac3f287d70f85)))) (q (q (q (w 0x1b846a48d770a4e 0xcc46818a2f1a1a 0xcbc193850f067a 0x7d469943278312) (w 0xcc60fa8aa0865f 0x22da19ec0f50919 0x353c69e8ca10676 0xc9c0c482951896)) (q (w 0x1b861c28dc8864f 0x6242ca8ec51b21 0x27c6bf47c3864e 0x9dc43c8cf50056) (w 0x34f465085c11a36 0x16940c48295040e 0x1f0c1d089bd0b2a 0x6a4573409f864e))) (q (q (w 0x1f0e14f83a6864f 0x123245bc3c916ad 0x7fc68d499f8b1e 0x2b403281c6938b) (w 0x6e440e49d58162 0x321c2384b3b9196 0x46451c4c05811a 0x267e08c899e9903)) (q (w 0x32de18780d9184d 0x2822674c47d197d 0x380c49b4a098232 0x380c4864d0591b6) (w 0x2fa470e4d0d919e 0x387473a817e9a8f 0x23c401b803917d2 0x38c0de81449aff))))) (q (q (q (q (w 0x5fc1c4800e9b93 0x2aca708cbe91c3a 0x152c2be86190bda 0x148c28f85c50a9e) (w 0x145c28380c08bdb 0x282440b4e4d8a1e 0x129c7264e6f819e 0x21544e58df915e6)) (q (w 0x3a3e35b8a3a9ceb 0x2b9c04184890aa6 0x1dfc74b8ad715e6 0x17b445b4ea38d6a) (w 0x393406084a70a16 0x3864751850f0a2e 0x27740b080f5002e 0x232c47788e51c06))) (q (q (w 0x1dbc35886b50f6e 0x23ac3f287d7139a 0x2ca22f6c03f11e6 0x1ce4355898b04a6) (w 0xcac19284d30e66 0x25ec4be8ea11372 0x1f943eb87b70b8a 0x22de35a87d31c0a)) (q (w 0x277475180171a09 0x22dc48188db126e 0x2bcc70284830912 0x1ac435a87d315ae) (w 0x20a473e4b29939a 0xab2414c0f50232 0x7d46134dd39ba6 0xdc41b44e7d94be)))) (q (q (q (w 0x1a744f480bd0e72 0x152c51d87330afa 0x27740b080171c32 0x253c46d89371a0a) (w 0xf2473e887d1206 0x20a4726850b094e 0x145c28f85230182 0x2c04f8b290a1e)) (q (w 0x1dbc35886b5007e 0x1f5c34786b3139a 0x17b604f85ed0fca 0x39f62448e8f0105) (w 0x2bcc2418489116d 0xcc452f48b795ae 0x1fec04684710792 0x3a5c573847511ce))) (q (q (w 0x1f5c35a877f15ae 0x1c2465b4e8f8fca 0x1c2608d8e4d0a16 0x3a3c28785170182) (w 0x3a3e3f287d710d2 0x1c2440bcc81102d 0x143c28b85270182 0x1f943eb8e8f116e)) (q (w 0xabc6098a588e13 0x6440228b3506d6 0x424416843f0d52 0x132451d873301fe) (w 0x13e427a80f5094e 0x245404684710792 0x11d42418489135e 0x3a5c358875d0d66)))))) (q (q (q (q (q (w 0x27343478ad715e6 0x253c481887d0182 0x304e05a88db11e6 0x43c31b832d1351) (w 0x11455d86bd166a 0x154c4ef854f1476 0x24dc682800102ca 0x236c4a789031652)) (q (w 0x27343b786b115e6 0x106456b84890906 0x26bc48a808d08de 0x2d456b8e9708ea) (w 0x23cc1788c1309d6 0x6f40bd4001813e 0xdbc5978808821f 0xe6c6a488510506))) (q (q (w 0xc4419b8df9073e 0x369c49b871d0ede 0x36435a89cd03fe 0x393465b84a7019a) (w 0x145c4c480c10232 0x23cc38d88db0002 0x17b40c4809f0e12 0x794092835a8003)) (q (w 0x78640b81d703c2 0x145c2938e6f1471 0xd6e434871b116e 0x245235ece5511d5) (w 0x3a5c23a89af180a 0x35c0678e4d15ae 0x17b4384800106b6 0x162a404c09f0312)))) (q (q (q (w 0x23cc4048da70622 0x33c06b8e4d0e12 0x62404f835b01aa 0x394a000c0010bda) (w 0x65c6ef835b8356 0x17b616382e105c6 0x145c27b81ab14b9 0x20260d588e68e13)) (q (w 0xc442f689d90e11 0x279406085171d42 0x3a8240bc9cd0eba 0x7d418885b51806) (w 0x17142f68c270616 0x329a2f6c7e50fae 0x6ac45bc8f11a8e 0x16d41e4850b0a66))) (q (q (w 0x27940cb81f503fe 0x26be739811906b6 0x39cc40b81190bd9 0x6ac47945ed93ca) (w 0x21a22f6c5ed102f 0x17b62f68a5d8356 0xdc01c8a791c21 0x3a841888dc90292)) (q (w 0x29e607180c10a2e 0x44457789af0619 0x32dc7264abb9ce6 0xc4419b8ea1135e) (w 0x1f943eb8a791576 0x4441ad89e50b8a 0x205c04f81971ce6 0x40c4809f0bda))))) (q (q (q (q (w 0x1d7407a87088bdb 0x612384c0c1139a 0x7c417082e31c5e 0x2c0cb830b058e) (w 0xc44384835b1ce6 0x1c2606085171d42 0x23d44758d7b11cd 0x11cc25381ab135f)) (q (w 0x7d42da83c90a1a 0x39cc08c8311061a 0x9ec6ff85b494f3 0x1604285861f0792) (w 0x46453c8ea10a1e 0x1edc3b787d70e12 0x171435a89cd0fca 0x15c02e88171ce6))) (q (q (w 0x1c260a8805f00a2 0x29e60a48a9d0289 0x393440b89bb1d41 0x297406a80cf01ae) (w 0x62404f85ed0e12 0x263c49d40018002 0x237c4e686b101ea 0x27343b78e748bdb)) (q (w 0x20a384c93b11be 0x1ccc35c8e450916 0x5c08286a90d46 0x26dc1b989ee9377) (w 0x1c741968b4f112e 0x381c1cf4a9d8d6a 0x1c7404c848b1316 0xa3c72340998d6a)))) (q (q (q (w 0x5f470e80af01ce 0x2644068065037a 0x154c23a8a9d1062 0x22145798ad70aa2) (w 0x2aee03b8957120a 0x8f44f785f10b61 0x2de41b6837306e2 0x142c2a780bd0792)) (q (w 0x1ccc25386ed0d52 0x148c2438e4d0e62 0x2aec2f8c50f0a3e 0x277c70c80170e12) (w 0x221449d8e0302c2 0x1ac401f8957120a 0x1a3c35989cd0ede 0x23dc46f87e50fae))) (q (q (w 0x17b64b285ed013e 0x391c18880371b91 0x5fc1b783890f92 0x203407181bd1c3a) (w 0x3d454e80991062 0x272c70189df0aa6 0x255c48288851276 0x10ec2a889cd0d62)) (q (w 0x109a384caf315ae 0x153c00b8af9008e 0x380c0b089df1c32 0x1234253858f1276) (w 0x121c50489711c9a 0x145c28f8523131a 0x1efc3eb87090a1e 0x1f8c3f286b10ede)))))))) (q (q (q (q (q (q (q (w 0x221404f88f7139a 0x237c3bc80b512ae 0x26645e283c6884f 0x17b4213470994d6) (w 0x109e00089650312 0x262c006836f1ad9 0x2bc01b827b0512 0x20c440681bd0156)) (q (w 0x154c23a8a9d0132 0x22145798ad70aa2 0x17c44ac8957120a 0x1f5c07a89df002e) (w 0x3864358876f0d66 0x273434787e50f76 0x2414442809f11ee 0x5a446f803f12ae))) (q (q (w 0x15c02881511276 0x109c00089650312 0x143c28384868bdb 0x153c2578970890f) (w 0x221449589bb008e 0x38643dd8957120a 0x1ac40c8876f1276 0x50c60045f1939a)) (q (w 0x2b14283846f0e12 0x20340de85f11b12 0x2a7403b80991062 0x1ac42a984750322) (w 0x273470c8af315ae 0x2414442893b02d2 0x3540a8895912ae 0x33c06b848711be)))) (q (q (q (w 0x259421385ed0ef2 0x6ac000809f11ee 0x604f800111ee 0xb346cf4427915a) (w 0x38645bc8489098e 0x269c6fc839b15e6 0xdd42ab889d02ae 0x27343b786b50e3a)) (q (w 0x49c2e48a36859b 0x1dfc2478ae70c3e 0x2fc2a741278f6e 0x1ae403186a30832) (w 0x49c408808300ca 0xc2c1578b35046a 0x5844ee80f5002e 0xbc422b808f1322))) (q (q (w 0x1dbc358803f084e 0x24fc1668859139a 0xdcc446890912be 0xe7c188898b06e2) (w 0x25cc4b486b50e3a 0x27c00088fb11c6 0x15542a98ebc80c7 0x247423e8cd90c3e)) (q (w 0x262c1b9837100c6 0x23ec4af8909111a 0x1ad43db877f013e 0x24fc471897312d2) (w 0xb2c6bb40638002 0x9d435c823f0db2 0x223422b80831ba2 0x2044042803f12be))))) (q (q (q (q (w 0x39145df8b7e824f 0x33642a989cd0e8e 0x2b2243c6b50efe 0x142c1f889f50816) (w 0x3a5c28784870182 0x3d400b8127123a 0x214032899113ba 0xa0c13e82811022)) (q (w 0xb3442c806304f6 0x257c484888d127e 0x1ac4213809f11f6 0x25cc4b488e3139a) (w 0x123c73e40638002 0xb361b986aa824f 0x10642a784af12e9 0x5844ee80770d3e))) (q (q (w 0x27343b786b1125e 0x109e00088e3127e 0x150457c801709f5 0x15dc5bf8cd90a22) (w 0x11f474b8e4507a2 0x223449f8427123a 0x18c3c280b512be 0x1d1c35a877f125e)) (q (w 0x25cc4b489cd0eba 0x2f3c2a544278002 0x121e4e6876f15e6 0x18e435585c90b61) (w 0x2cd425c837306e2 0x1143a6854f142e 0x1ccc51d8a29008e 0x27343b78489024e)))) (q (q (q (w 0x2c6a093c7e50fae 0x129c246854f0b1e 0x26b4287850712ea 0x5c2438553024e) (w 0x1dbc3df87d713ba 0x1f947018e190d62 0x242444689cd0fc6 0x2d404f88fb12be)) (q (w 0x49e0b0811b09d6 0x12e64b98457127e 0xfd42a5c08115f1 0xf241f884650ace) (w 0x143c266893f0b5a 0x11f474b8cd90976 0x1d1c25c891d158a 0x46c35a89cd0efe))) (q (q (w 0x18c3c280b5084e 0x25a44af888d11c6 0x121a031c00112e6 0x26b2213c7bb01ea) (w 0x1ca2232c4890a2a 0x380408481050aa6 0x223449f8e191322 0xfc0a8895f1212)) (q (w 0x238c23289cd0d62 0x54421344b9925e 0x27c47d80630972 0x159e000893f12e6) (w 0x3a5c4d683f71451 0x12340fa850f0b6e 0x257c4b7858f184e 0x1f8c3df897509d6)))))) (q (q (q (q (q (w 0x5c07a87e50fae 0x380c4e686b113ba 0x12e4005896911c6 0x154c4b9809f11f6) (w 0x18c49f85670aaa 0x3d45cd44b98002 0x159e3dd87c916f2 0xb0a2f6cdd7125d)) (q (w 0x285c59a84af06e2 0x1aa402380450a9e 0x154c39887330de6 0x26442f689dd0212) (w 0x386423286b10ede 0x2424446892f139a 0x238c05a815112be 0x115c09342c3927e))) (q (q (w 0xbc449f82c3158a 0x27c47d896912e6 0x12e43c280d7019e 0x6ac00088e300c6) (w 0x604f800111f6 0x13041de84d71aa5 0x73c0e8864080c7 0xf3c39986a9024f)) (q (w 0x1d5c10b8109020a 0x18460b42c3895e 0x12e604288a688cb 0x23e447a899f103d) (w 0x12bc5c344d791e6 0x23e44da88f48bdb 0x9ec53345f191e6 0x1a8e2f88a55073e)))) (q (q (q (w 0x2c1a35cce031195 0x13dc44483d707ee 0x1d5c4b3875709f2 0x18e0318ac48de7) (w 0x222444ec9bb13b9 0x1d7435882c311c2 0x154c3f28a85139a 0xfc482caf30aaa)) (q (w 0x21f444e88da9213 0x23f470286f31212 0x1d744ca85530aaa 0x1f945798ad70d62) (w 0x30428b803f139a 0x380c585881c913b 0x265407a81190d72 0x11d435a871d0fca))) (q (q (w 0x26d442846b995ae 0xb8c0c1885310ae 0xdbc188830b058e 0x9ec2f8898b073e) (w 0x11c413a80550792 0x23c23281f508de 0x11d435c8063184e 0x2bcc56b85510aae)) (q (w 0x1ad438e889d0016 0x1bec2aa89ee9213 0x11946d784750596 0x9ec1268275047e) (w 0xedc32f87c9073e 0x1f5c2db85b503a2 0x147c35a871d0fca 0xcac61e43b7811e))))) (q (q (q (q (w 0x1adc3558083131b 0x28ec399837306e2 0x277470c8567002e 0x253c46d8d0502c2) (w 0xf141db887d1206 0xf2422b81f503fe 0x135c0318c270982 0x148c41485070a16)) (q (w 0x242428785270a3e 0x1ac43eb8a850e3a 0x2c4e687e50d6a 0x27c000889d007e) (w 0x2cd443140838312 0xf1a0e7c1cd039e 0xa444e243b79116 0x30fc1fb82c089af))) (q (q (w 0x1d7425782170c82 0xb063f28a85139a 0x12bc73085750585 0x20a6760869e8d6f) (w 0x237405a858f0581 0xb0646d886511c2 0x21b41e48ec108e1 0x1c6c3a881b7042e)) (q (w 0x11d44e6875d0d62 0x2b3a3a8c517135a 0x11ac1dd83c3088e 0x381435b43c395ee) (w 0x21f42ba869c8d6f 0x28ec1e18e610d6e 0x85c1e4801f07ee 0x381423a84af0eae)))) (q (q (q (w 0x229c40746b7816a 0x22244ee80770132 0xb043a886b711f2 0x154c2aa8e0511fa) (w 0x1ac43ae876f150a 0x1f9457989ad0fa6 0x312c12186b5139a 0x30428b800105e2)) (q (w 0x26604f80830312 0x20745358533076d 0x2a1423a848d1616 0x26b438e87d30fae) (w 0x23742c786b50fca 0x232c46c88db11c2 0x404f81e10236 0x26d403b83308d6f))) (q (q (w 0x23d41e183c913ba 0x2bec4d74751813e 0x2b1447384a7083e 0x27c47a858f0ea2) (w 0x27343b786b10236 0x1f8c3d187e5150a 0x1664608842e8ea3 0x277403b8aa108de)) (q (w 0x2ae41cf486d8786 0x7fc1888cbb1117 0x2b1406c8cb71b4e 0x23e2436c11b10da) (w 0x11d443688f30ea2 0x27344d6871d0d62 0x27c0f086b70d6a 0x20c0c480990002))))))) (q (q (q (q (q (q (w 0xf0424983b68d6f 0x166418886a28ea3 0x32dc1e48da703ea 0x393428584bb01b2) (w 0x78408d86b70a1e 0x4041809f0132 0x2661968ad88107 0xb1c17282e10d15)) (q (w 0x122c3988d2283c3 0x27bc40089b70b66 0x17d411a82370972 0x190431e85fb0956) (w 0x24cc47f82af03c2 0x2a143eb851710e6 0x234c3f187a30fca 0x2432351c93d0b1e))) (q (q (w 0x1d7407a8e131d22 0xf0c48646b7939a 0x7d44da83c907a2 0xcdc35186b7060e) (w 0x39dc49c88250596 0x10ec23a8c4b1616 0x26b438e87d30aa2 0x27c47586b515e6)) (q (w 0x135c28b893d126e 0x27c060818910ea 0x7fc13843078002 0xcdc18544d78522) (w 0x44426b800f058a 0x312c5858243104a 0x26b438e87d308ea 0x145c49a88eb0d6a)))) (q (q (q (w 0xc1c005809f0182 0x1a8e04180010312 0x123462c87511331 0x1d5235bc11900c6) (w 0x163c35b88251972 0x1f4c3eb8a851272 0x435a87e50e3a 0x24dc49a809f11d6)) (q (w 0x2a7441246b7927a 0xc4419b8c071536 0xb14287830b15e6 0x135c2c78e77091a) (w 0x1e8c62582431272 0x1f8c3e987d7150a 0x27c47586b50fca 0x234c49b887311fe))) (q (q (w 0x62435b811b0016 0x20c000893d0d46 0x36606c8b588107 0x11aa351ccaf11cd) (w 0x107c48a4755954e 0x12bc73082c30a9e 0xb0c48289668587 0x1bcc2a988fd0d3e)) (q (w 0x33dc0a880c1060e 0x20c0b68057007e 0x2a144e6876f0eba 0x2bcc4d6843b0fca) (w 0x27c35a87d31c0a 0x11bc35c8062860f 0x5b402b8cf70002 0x27c4d684750106))))) (q (q (q (q (w 0x1a2a183c3070d6e 0x2edc006879d0712 0x309c63681ff1896 0x2c5c1e284db00ba) (w 0x39340318ca50982 0x145c0608151175e 0x20c183816d02d2 0x2002183c09f0002)) (q (w 0x10bc41446b79b4a 0x1ae61e183f30776 0x23cc47c81b711cd 0x398472c82c28de7) (w 0x1fc4dd42c3895e 0x1ae4161891b13ba 0x154c47e82c11c06 0x1dbc3ae86b1039e))) (q (q (w 0x11d43f28a85139a 0x381457989ad0876 0x30fa0e7c6b50fa6 0x7d432185b709e6) (w 0x1dc19b827905de 0x6442c78389104a 0x24e473b8b0b0f76 0x73c4758937127a)) (q (w 0x624625824309ae 0x1f4c35887d708ea 0x27343f289ad0e3a 0x2c0a882f10d6a) (w 0x5a406b8e4d0192 0x20c18380d5019e 0x32604f80c10002 0x7d42cc888b0be1)))) (q (q (q (w 0xf246d3830f0622 0x1ad44d6871d08ea 0x27c72680d50002 0x35c06480cf0a1a) (w 0x223a041c083060e 0x15c34f40c98392 0x6ac47441cf80be 0x6ac37988ea8583)) (q (w 0xb0628b82c08587 0x22da183c1ab194d 0x51c19b83410a66 0x38c08c8d7f1b92) (w 0xd062c78d7c866f 0x23ac47a85b791ce 0x1f8c3d181ab11f2 0x21411a80af0936))) (q (q (w 0xd6c0cb84b900ca 0x27c4f28297102e 0xb0c24d8c048d73 0x65c19b80c10582) (w 0xd6c7398a5d13ca 0x404181890d72 0xb0604181ab013e 0x38d442081b30ff5)) (q (w 0x1ae66af8a5c866f 0x27dc0a1808d0161 0x14342838ac514d6 0xfca0a1c2971b4e) (w 0x126c23880b10072 0x65c06082c3011a 0xb0e4f282971ce6 0xc3c2cc85a70c59)))))) (q (q (q (q (q (w 0xa5c2868ac50286 0x33c06b8e4d0586 0x279414b86b901aa 0x65c04f82c11ce6) (w 0x20e00081890106 0x22b20a1c1ab11e1 0x12cc72841898106 0x1a7c2578c468583)) (q (w 0xf244da42c3925e 0x309c27e81f50a1a 0x1f5c54282c3091a 0x27343f280f50ede) (w 0x23c4b7858f1c06 0x25d43c2896912c2 0x25ba1f9c8e302c2 0x204425c82350682))) (q (q (w 0x1f8c35887a3170a 0x5841f9891d139a 0x6ac4b4893f11c6 0x6243c2809f11f6) (w 0xfce04189750002 0x1dbc4ef80770585 0x238c5c681610d62 0x24fc4ba809f11f6)) (q (w 0x34ac06442c38106 0x1d446bb848d0e12 0x316426b88a70b1e 0x312c03b824312de) (w 0xdd42a889df10b2 0x1ac43eb8a8506de 0x27343f28567090e 0x46c00581ab12c2)))) (q (q (q (w 0x25d416188e302c2 0x23ec1f981890002 0x20c49f8969013e 0x1f7460a84fa8193) (w 0x6dc72283d10a22 0x6264e6875d095e 0x5842a7841f12dd 0x46c56284a711c6)) (q (w 0x27343b78189125e 0x22344ba80c9123a 0x23ec0d5896912be 0x24fc1f980b5013e) (w 0x8146f640c98106 0xb0e2ca85c08313 0xfa400384c115a1 0xfce0fa8d1a87d3))) (q (q (w 0x121e2d285a70c51 0x31aa204c40907e1 0xf9c6308c4903b2 0x4a6094820283b3) (w 0x77a101c005085d 0x372c462448d94c2 0x30ca25cc8b50fee 0x2a8c45844d78bae)) (q (w 0xac013850a8acf 0x29d403e88008c5b 0x20aa35cc9e31c06 0x3432379c8bf01fa) (w 0x315a35cc9e30d72 0x263c3b4870993c6 0x109e0b084268ea3 0x1e167438afd104d))))) (q (q (q (q (w 0x243a3f1cba710b9 0x6ac47a48099012 0x23aa414c9471023 0x6ec3fe486d8356) (w 0x21fa445c90f11ce 0x212243fcb3713c6 0x66440f488f833a 0x68c40941999082)) (q (w 0x22b663488ea913b 0x278c64d80fd1309 0x24163b48b36916f 0x242614b82071b05) (w 0x221a497c86d1261 0x178c5a448878896 0x267e1a28d88930b 0x1ad24ddcdc515bd))) (q (q (w 0x278c4d546b593c6 0x22760ce889c9357 0x2716486847d1275 0x276a493c34d124d) (w 0xdd454949db87ca 0x23b40ce884a93df 0xa5c4bb49f586b6 0x38c089814693ef)) (q (w 0x109e4f184269413 0x28de34b869b11ed 0x295648786931239 0x299e42e86931aed) (w 0x2a4e49f86931261 0x2a6e0cb8dc70f09 0x23da54ec16106d1 0x3841cf49d393a6)))) (q (q (q (w 0x66644e81989547 0x22764f189050321 0x8261f682090b81 0x2d121f6c1bf06b1) (w 0xdea482c4d909be 0x4c40bd4abb85b6 0x2b660d5894c95a3 0x2bd256fc1ab1175)) (q (w 0x24146774af593c6 0xabc54a4afd968a 0x81c62a830f0622 0x63e4f1818e952b) (w 0x13d20c9c9e30325 0x278c2c344f593c6 0x6464f181908b0f 0x15320cac9e30329))) (q (q (w 0x278c2a4454d93c6 0x16264f185888a93 0x160a2c2c9e30b09 0x278c27c458393c6) (w 0x13ee4f184fa89f3 0x153a27bc9e309ed 0x278c4f4454f93c6 0x118e4f1846293d3)) (q (w 0x119a230c9e308c1 0x278c53a446793c6 0x28f64f18a3c94eb 0x2bca4c9c9e31325) (w 0x278c5734af393c6 0x2c2e4f18b1295cf 0x26a23dec9e30f79 0x278c34749a993c6))))))))) (q (q (q (q (q (q (q (q (w 0x1f964f187e48d1f 0x1f9a4e6c9e31399 0x278c5fa47e793c6 0x2c5e4f18b349627) (w 0x2fca3ddc9e30f75 0x278c05c4b1b93c6 0xf6e4f183da8173 0x20624d6c9e31359)) (q (w 0x278c4da481993c6 0x2ca64f18c3e936b 0x28aa3eac9e30fa9 0x278c67f4a2b93c6) (w 0x26e64f189b8965f 0x2ada59ac9e31b69 0x278c5c54ab793c6 0x2b5e4f18ad69693))) (q (q (w 0x262a37dc9e30df5 0x278c4d3498b93c6 0x2d664f18e00934f 0x38625afc9e316bd) (w 0x278c50b4b7993c6 0x2c864f18b20942f 0x38ca5c3c9e31bdd 0x278c74a4b8b93c6)) (q (w 0x2e9e4f18ea09737 0x396a5a5c9e31695 0x278c6b14baf93c6 0x26de4f189b6976f) (w 0x20a04fc9e3013d 0x278c2f8408393c6 0x26be4f189ae8be3 0x3a5a000c9e30001)))) (q (q (q (w 0x278c2c54bbf93c6 0x2f164f18d0c8b17 0xc9a5e7c9e31c05 0x278c064432793c6) (w 0x278e0138cb48193 0x25c25f2cbe51399 0x231a5f9c6970572 0x9d46db4bf58616)) (q (w 0x30163ae84f89803 0x36da2bcc1a10af1 0x33b42334c118516 0x6843fd4c1387a2) (w 0x2d1c0028c82982f 0x288c27d4c3d99f6 0x9ce1398db69447 0x83a61fc3d11a91))) (q (q (w 0x2062623c2750052 0x328250cc36b1432 0x9d262bc34f0692 0x273a62cc2711c1e) (w 0x64a4e7c18f131e 0x2ecc3f44c6180fa 0x31a6032817c9767 0x31b629085250e65)) (q (w 0x36da640c2eb06a9 0xe6c188827b16d6 0x341c33a4c83873a 0x16546564c9b8672) (w 0x32d61628da6994b 0x71e056806b038d 0x1edc2c484410c39 0x2242241c4830efe))))) (q (q (q (q (w 0x15542c44891823a 0x31e42f34cbb88ee 0x33b60a9819098f3 0x3afa67bc0f70d51) (w 0x2c0904cfb8452 0x11b448d4cff800a 0x132406187289a0b 0x135405b87288187)) (q (w 0x2f2e3038bca89ab 0x2d8a0e3c1c70161 0x97c5804d078c9e 0x87c2e94d0d9706) (w 0x4ac05b818e8ba7 0x282c2c140b781ee 0x34ae3498517139a 0xeba6a3c2931155))) (q (q (w 0x23e464c80a90272 0xa7c3444d53901e 0x4c407380a91d16 0x354c4554d63825e) (w 0x203c419806500ae 0xd341a386889aa7 0x33c6a9816c9adb 0x35b41d74d5390ae)) (q (w 0x215c6a3806b1aef 0x1a2414f8e229a8f 0x358c0bd838306fe 0x246a6a3c8571a8e) (w 0x39c1ee4d6388d6 0x35dc04d829f0d12 0xe0c5688e8a8137 0x354c6a3809b00d6)))) (q (q (q (w 0x67c419880f10ae 0x23e40cb81a50352 0x2cac344409b8356 0xf765be8d6d01ce) (w 0x5140bd80371d19 0xf765be8d6d07ba 0x5dc3e1c7c30d11 0x1a220bbcd6d01ce)) (q (w 0x51401b80a11b7a 0x2df46b683dd02ee 0x6a40cf880f10ae 0x26c0d588f9032e) (w 0xdc5b986888143 0x1f0a0bbcd6d028a 0x35b40bb817501ce 0x67c40788571d32))) (q (q (w 0x6ac47c81970352 0x20ca04dc0a10136 0x61204dc09b034a 0x272434740a1814a) (w 0x252a0bbc195014b 0x21c718409b8136 0x1f0e0058d5e87bb 0xf2568c7250d1d)) (q (w 0x13843394b2b8826 0x16f41f08223078e 0x2fcc4ba4b7d8bbe 0x1d5c4754bf38d26) (w 0x4864f181209a8f 0x278e3208bd10a9d 0x23ea136c26d1511 0x81c2e04bd18106)))))) (q (q (q (q (q (w 0x357e2578af49aa7 0x36da511ca230329 0x54c58e4d6d8522 0xaec58e4d7b8576) (w 0x367e3ae82169aff 0x153a6d2c2711b6d 0x27dc6db4da7895e 0x314662888f893ef)) (q (w 0x3d4085830b1161 0x1da63b4854e9b6b 0x180a6dec5951865 0x27240c84dc99bee) (w 0x246b947498e92 0x1a6c42e4d73801a 0x36e46088dcb994e 0x19e46e8c6750bc6))) (q (q (w 0x19c46dc8dca9baf 0x32342f08ddf8c0e 0xe5c1ba884a991b 0x314447a43978d36) (w 0x1f5c38e839711e6 0x27d459a86cf0d96 0x16b42b180770792 0x83c633868b1542)) (q (w 0x372c19c82e71436 0xc4413d86ef151a 0x18a433585c3186e 0x8a464683c70c0a) (w 0x29346eb8dc5154e 0x178459143979822 0x2a9c1cb86310c5e 0x23b21cbca4d1b8a)))) (q (q (q (w 0x28de51b89490d32 0x31c0774397872e 0x3be28384e90262 0x36da591c4691801) (w 0x372c1aa811715d6 0xd541828da486ab 0x3bc25d8b230a16 0x2f2c12d82570d0e)) (q (w 0xb9c6e586071346 0x193c33a8ae9077a 0xe5c51b8a4d1a0e 0x83c68d8db681df) (w 0x372c377833903ca 0x1a2c30386230c42 0x2ba433884bb09b2 0x2934683864f0cea))) (q (q (w 0x1c4c6d44355946e 0x23e445884bb8b1e 0x22ea389c8f311ea 0x25144a3894b0976) (w 0x170c50d87130d36 0x3d433a83110ce2 0x1c4e5a686ce8977 0x23e4420856f0b1e)) (q (w 0x2bae47688f311ea 0x209c2c78713176d 0x25144a3894b1096 0x268c50d8aeb0d36) (w 0xd1419c8dcb0c0e 0x141407a83c90976 0x170c07783550a0e 0x341c3388ae90cea))))) (q (q (q (q (w 0xef451b8a4d0c9e 0x16c50f40ef872e 0x47408d89c30eaa 0x3a0a1cbc9430a02) (w 0x2f7c34584c1178e 0x2a9c31487550a1a 0x2f2c65a8dca8977 0x2cd2389ca370d16)) (q (w 0x11162b1844517ce 0x111438981e10615 0xf242d887971392 0x14c44a5858f0976) (w 0x170c6178c37128a 0x18a42f1866f0cd2 0x28dc1cb8943154e 0x289c6d443978a5a))) (q (q (w 0x3f450e894b131e 0x209c1cb8bed1176 0xe5e29a869b128e 0x12b4326831d183d) (w 0x18f46d4824905a6 0x1ab455a836d0c82 0x1b34367870d0f7e 0x5844c7858f0576)) (q (w 0x22c407e8a1d11f2 0x313a18ec86711de 0x14344f8830917a6 0x16cc1e481f51386) (w 0x7844ec44bb8b62 0x1e5c4e48445131e 0x372c65a84c10976 0x23e42c78db70516)))) (q (q (q (w 0x178c33785c3143a 0x30dc4798629063a 0x28dc2968aa70c5e 0x14d440f88f1185e) (w 0x3bc4f2839711ea 0x2f2c15341e18cae 0x7ac0f78dca854f 0x18140f0431d83e2)) (q (w 0x3bc18e8a37185e 0x19c2077ca4d1436 0x7863138aa70c9e 0x9541cbc4650485) (w 0x28dc18e81e084ab 0x28620f0ca4d04aa 0x212c257837502ae 0x3582222c69b1296))) (q (q (w 0x1dfc4588585068a 0x206454387670576 0x163c0ab81b3095e 0x23d4479884111f2) (w 0x368c22288ed0ff6 0x11162a882351436 0x90c002808f1ab1 0x2fa422244bb8482)) (q (w 0x3bc2ad849708ea 0x353c5538d07143a 0x11165268a3703c2 0x16164a2869b11e5) (w 0x1c4e30382570d15 0x193c68384450976 0x3bc51b8d4f154e 0x2d1a222c1e1149a))))))) (q (q (q (q (q (q (w 0x119430285e1085e 0x28dc580862f0c62 0x293407781e1088a 0xd4c1a58dae83c3) (w 0x1d563138670888b 0x1d9e4a3869b11e9 0x22c23cbcc591b6d 0x22ea4ecc8f91afe)) (q (w 0x276434d894b1afe 0x27c66fd8db693b3 0x163c5cc86cf0fae 0x28664a5884b104e) (w 0x1a6c420868d103d 0x5844ec83451432 0x27c24ecc31113ca 0x163c6fc876d1366))) (q (q (w 0x23b447c8841095e 0x372c4d189d88edb 0x178c50d867505ce 0x11d40f0862b0b86) (w 0x161450e80ef0ab6 0xf1c32787551a0e 0x293418e84970926 0x32c46db49d98ece)) (q (w 0x188433d82e71b96 0x193c0f089d90c0e 0xc7424b8493078e 0x311c13849d9949a) (w 0x5a406d81d293e3 0xa41828303011e 0x36dc138827518b2 0x1a2c5f484d909ca)))) (q (q (q (w 0x276433a8b330ce2 0x341c32781e10eaa 0xc7424b8493078e 0x17845d640db949a) (w 0x18bc58086310c0a 0x2f2c1738dca83a7 0x19ac61e868a83c3 0x74c2f085d70c46)) (q (w 0x13966dc86708607 0x7841818ddf0c51 0x293406d8c3901de 0x22ec34d88b08eab) (w 0x19446b68dca93b3 0x2a1e30386230cf6 0x1d545438dd10c51 0x293407780db03a6))) (q (q (w 0x1da454740db946e 0x294c6db475582aa 0x2bae1038db6950f 0x19ee6dc834b0cf5) (w 0x2c8e4a5869b11f1 0x7865268c3903c1 0x36da5a6c78101b5 0x23c6db4b9984f2)) (q (w 0x2a341358cce975b 0x18141e384e11be2 0x74c2eb8b831a1a 0xc745268b4708de) (w 0x2d1e07780db169a 0x28125e3c5d717b9 0x286c63a88bb0d36 0x16ac32b860f0672))))) (q (q (q (q (w 0x9843454bcb8622 0x1c0c5e58dcb0c0e 0x16f410b81f50ebe 0xf242ca8b2316fa) (w 0x143c2eb8df1178e 0x25fc50e80ef0ab6 0xc7455384e10926 0x1a6c50c4b7d81b6)) (q (w 0x18ac2e1876d8eda 0x1a2c4d1825b1436 0x156c5a686070e26 0x36c2708a1d01de) (w 0xe9250cc5850ece 0x12ec3b64bc7803e 0x372c34583891436 0x170c2f186210c4e))) (q (q (w 0x16143b3855b0ce6 0x372c11486fe8edb 0xce410746ff85ce 0x350c13a8dcb0052) (w 0x189425d8db719b6 0x1db433786ff0d16 0x14e44bf8a1d1432 0x2df455384e10926)) (q (w 0x3bc06d831d168e 0x1a2a014ca37149a 0x18a433485e3054e 0x3bc249860503a6) (w 0x36d43a842a781b6 0x12bc42085570366 0x286c591838905c2 0x36e4673868b0cde)))) (q (q (q (w 0xa442178dcb0c0a 0x23a40e98bab0516 0x2f7c47587fb01de 0x36dc5a680db0052) (w 0x6ce4768a3711e2 0x724346817d1081 0x1540e7881f11da 0x138c29b842f000a)) (q (w 0x6cc23a89c10926 0x23ac07788e9146e 0x2d3406d802917be 0x2f1a0d9ca4d11e2) (w 0x1d5c10b8b4301f2 0x3e62578759150a 0x1a2c3b6866f0dfd 0x3e43d285f30bf6))) (q (q (w 0xfc5918a190b1e 0x138429b842f104e 0x143c4e08493098a 0x28dc52686950832) (w 0x161450e80ef0ab6 0xa45ef88771202 0xc744a38b4d01b6 0x75a07cc1b30d36)) (q (w 0x1d5445d8aef1952 0xe24170884b13ca 0x19bc6e584af0d16 0xa2c1488b230cd2) (w 0x111c153853d0c52 0x2eac0e9842f0782 0x156c50e8bdf01f2 0x1a6c5268a37063a)))))) (q (q (q (q (q (w 0x2d3406d80ef0366 0x291207cc0290832 0x2c8c50d84af02c2 0x2e0c3028af70792) (w 0x28dc2ad8a1d16fa 0x36c28780ef149a 0xa607c80290832 0x36e014849b146d)) (q (w 0x18bc077c2971b6d 0x36c014868301f3 0x78434541b3946e 0xa746e58db90cea) (w 0x6cc5268dcf0c5e 0x73e51b802901b6 0xc0c174835509d1 0x372c1e386710cea))) (q (q (w 0x181c30286850cfa 0x29346e78c8d039e 0xc7406d80290366 0x3bc0e941b3946e) (w 0xc7406d8605185e 0x28dc0148a4d0366 0x32241018c448367 0x3e20e7caf7185e)) (q (w 0x28dc06d80290366 0x239c34d890e8053 0x2f543ad40db8052 0xf445e18ba30bf6) (w 0x11ec40140f98b1e 0x13242bf83b50e56 0x1be41b18b370a9e 0xa2c3938dcb0596)))) (q (q (q (w 0x180c6db87af052e 0x1efc65f8d7d046e 0x1e3c3a3876f0f46 0x293432b85b10f2a) (w 0x36c20f8a370c1e 0x153a0d9c59f0b1e 0x1ec434e8e4f096a 0x8e411b86030f5a)) (q (w 0x1dbc3d18d7d039a 0x74e20f87950f1e 0x78625a82bf13c5 0x80e11c82371b91) (w 0xa9e1b58c2d166d 0x1eac3d486b30ede 0x107c0f082031afa 0x2a14269863a86ab))) (q (q (w 0x35f425687a50f4e 0x58c34e82031476 0x74c4be835502ca 0x6cc1d883cd07aa) (w 0x36c51b860f0b3e 0x134c3e041b38b1e 0x1e9454285431686 0x1a6c47741d38be6)) (q (w 0x8e415343559282 0x58c0f0416582ca 0x153c0e9854882c7 0x1aa43e78733095a) (w 0x841e6816502c6 0x25ec4be85b30b62 0x1ea435987d70ede 0x6cc2f987ab0f4a))))) (q (q (q (q (w 0x18a42e186690bc6 0x30bc21986050c5e 0x143c2c780f90ab6 0x293432b831d146e) (w 0x2c8c06d841f06aa 0x1a6c42040f9943a 0x161407c876682cb 0x30bc6de40f99436)) (q (w 0x3e42eb8b830c0a 0xc7451b8a4d0052 0x1a2c33489f281f3 0xf4415e85848367) (w 0x2c8c2578a250792 0x14b42ad84750a1e 0x1d8c50e841f149a 0x28dc18e80f90ece))) (q (q (w 0x372a0e9c59501b6 0x27fc6798ce70516 0x78651b8a4d0bae 0xa2c1488ce71b95) (w 0xa9e51b8a4d0c4e 0x7d423187910b65 0x2ac415ec27100ee 0xaf413a43558e26)) (q (w 0x35f46188d1a857b 0xd5415e82350486 0x1d9c2c78a1d083e 0x6cc31585c30cd2) (w 0x16540f08585054e 0x74c251844d1646 0x11d44bf840d1b6e 0x28dc18e80db01f2)))) (q (q (q (w 0x118a07cc029149a 0x1f5c3a385b31a96 0x163c6be87a50f52 0x8d415e41b3883e) (w 0x6ce20f858f0366 0x74e40f81011161 0xdaa0f0caeb0b81 0x159a15ec2530496)) (q (w 0xaec52040e181c2 0x2d8c689867086ab 0x18ac1538db686c7 0x33bc25e42a78c52) (w 0x393a23dc64f0763 0x25f44bd854f07aa 0x1f5c3b787cd0b62 0x1f043d287a90c9a))) (q (q (w 0x286c591858f0be6 0x372c2c284c50596 0x17842f185d7078e 0x195c18e8a370b86) (w 0x12ee3b3841f149a 0x12f62d88ba50a9d 0x13862318a471709 0x13ea274c74908c5)) (q (w 0x290c3ac854f031a 0xf443f587410e86 0x1a6c3fd4537883e 0x163c25e453d9006) (w 0x286c0b08b23095e 0x170c3b383d1083e 0x28dc58086310b0a 0x12bc59144bd949a)))))))) (q (q (q (q (q (q (w 0x341c2c287670a6e 0xa5c25e84750ec6 0x287403e8db70a7a 0x293451b80f9063a) (w 0x170c0d98b22897b 0x341c33885850ece 0x3e423a87630c9e 0x28dc14b8a4d063a)) (q (w 0x181425384ba8367 0x18bc68985fb0c0e 0x3e40148b010c62 0xa5c0d98a4d146e) (w 0x156c03e8db70a7a 0x6ce25e8a37143a 0x23b225dc5e10c61 0x285425ece730346))) (q (q (w 0x5340168e0a8a6f 0xdc5038233029e 0x178c4c282a306a6 0x6cc5a889d88467) (w 0x293451b80f9130a 0x287420f87668a7b 0x14f43688a1108ce 0x2d6a29ec1b307a2)) (q (w 0x14f42c245678b2a 0x3e452685670182 0x64c52384668a7b 0x27643b380fd083e) (w 0x16b450a83c9143a 0x2ba433c864f06a6 0x178c4c281b30a7a 0xd4e52680f9146e)))) (q (q (q (w 0x27944fa82330a6d 0x65c5268a3701f2 0xa74315435386a6 0x3e433d8dcb0c0e) (w 0x27941a98a4d146e 0x193c528453d8a6e 0x372a2bfc6071346 0x14f42f0857f1baa)) (q (w 0x3e44f289f50a6e 0x14de1a98a4d146e 0x17ec366858f1739 0x1a2c20f89dd1646) (w 0x36e41c487671436 0x3e4272453d9b96 0x372c30382a689cb 0xd4c5268a3709ca))) (q (q (w 0x344c609855a854f 0x11ec591841f0b1e 0xa430389a30ece 0x170c50e81b301f2) (w 0xa9c2eb85850bc2 0x161429e8a4d146e 0x293451b82a70bae 0x287429b83530366)) (q (w 0x301c4be82028053 0xf540b185f30bf2 0x228c2c787a30fae 0x1b343678e2d113a) (w 0x107c59a81611646 0x6cc30787671436 0x170c0148a1d0a6e 0x293451b85d70b0a))))) (q (q (q (q (w 0x5540b28a648053 0xa41534163943a 0x293407c86708053 0x58c44e876681f3) (w 0x28dc07c85e117d2 0xc7429b81b3149a 0x19fc0148551143a 0x304431840298052)) (q (w 0x58e599868a81f3 0x2262014c02901b5 0x36c430389ff0516 0x36e5b186510ace) (w 0x2430283e102d5 0x2e0c6c7800f001a 0x194406d8aa71a1a 0x2d8c68385670b52))) (q (q (w 0x59635a8c0e81b7 0x5ae314867d0ce1 0x121c30386231a6d 0xe7a0d9c16b0bc6) (w 0x16cc31e82f3034e 0x1f9438e87d7150a 0x190c0eb86c50d6a 0x329c2e180290cea)) (q (w 0x243c486890b1e 0x121c2f1800d001e 0x6ec42e42a78c1e 0x44153831102ca) (w 0x329c6a48b91052e 0xa4007800d0012 0x9ec0b585e3090e 0x18bc60881b30c5e)))) (q (q (q (w 0x304431741b38366 0x188c6c18db6854f 0x19d419c85e3041e 0xc760b581b30ca2) (w 0x232c475842711d9 0x2fa40cc802902ca 0x18bc345827b0aa2 0x375418186ef063a)) (q (w 0x194433a82e70622 0x121c0b585e10366 0x66625784fa82d7 0x23b20b5c0db02d5) (w 0xe6c4758841134e 0x279423a802915a2 0x6ce1b7816b0936 0x21741cd8a0d0b11))) (q (q (w 0x11d40d9838b194e 0x5ac24d89e506de 0xa435a41b38052 0x38a455343038efe) (w 0x11d41818588863b 0xc0e014849b13ca 0xc4418189430639 0x212a0d9c16b0366)) (q (w 0xa447688d51072 0x2b4418889ab0607 0x7bc553864f0cea 0x126c4f284750052) (w 0xc744d5885c863b 0x126c4f284750052 0x2fa43278162863b 0x37141a9c497154e)))))) (q (q (q (w 0x6ce0b581b3063a 0x7ac553864f15d1 0x234a0d9c16b0366 0xb9c33a431d939e) (w 0x2d2c18e44278ca2 0x16243c389c9063b 0x2b2c2b244e588ea 0xdd446a453781ea)) (q (w 0x22ec4138a65116e 0x14dc27288ed1096 0x19d426c834b0672 0x2a9c213835302c6) (w 0xa40d981f10ca2 0x6ce0b5849b13ca 0x19c21a9c5a90d8d 0x1fd412b825b0f2e))) (q (q (w 0x1396568839a884f 0x109c1c58537994e 0x2794574836f0052 0x19d424d82e70622) (w 0x109e2a8835302c6 0x1af229bc0290a6d 0x2b4401483030736 0x109c4c285370716)) (w 0xdbc24d89e50052 0x58c33a82e70622 0x6cc6e2855106a6 0xb1c16b01b6))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,74962256289190918019350625),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(17,109962371203209),(20,1572993),(32,14362787926),(49,8486470661086043586694),(51,58337054090517623562469515),(65,74961887142613322904313953),(74,7711666852854114631814),(76,113643749955257344492838937),(77,933921),(79,136352395354240),(80,544756790596415182150296567953),(82,2351232),(91,86448526675474819022266387),(92,480499971768766437902993168416275446366237),(96,14362869846),(97,16617236416925606785221221818539524102),(98,916177787583101432530488442964),(100,9150620989088540393569),(108,116010826260627),(109,1121528813870317646),(112,1116998272919207993),(119,16174686353),(121,544757697290793403921059741836),(124,132506722107565),(135,56825306493165181198278796),(144,64684283645937042022654098),(147,203417369329699),(148,127008761110697),(161,125906967076897),(177,9187564034978701901902),(178,576496490189815840),(179,1825580289944514897476308764278790),(180,1278107),(184,136903694753973),(185,891425031574052344718489354278),(187,70370489188366),(196,932345739924816007),(199,157232310468630),(200,157232310468622),(201,157232310435854),(202,157231907782670),(204,12618090910408099020822),(215,54408008319310178454085665),(219,38689869442725882091987023),(227,515041091276092816812334497928),(231,75264118800224598531629260),(233,7084369463005371957271),(234,94018043199622),(235,828762946549137542),(236,8523368657784717525126),(239,14905419600110310195234),(240,127008761233591),(241,95117554827398),(242,99515601338502),(249,194621209362531),(253,1324087979945549830),(254,1324114368224616454),(257,18611402988577760685609519626504519686),(260,1040455773166362759),(261,69823804979453883109982342),(262,8486331036855224877224),(263,1035927981128999046),(264,1035927981531652230),(267,12618090910408166268998),(275,1049435481946030249),(281,616566985314505794458559389841),(285,19949416044135956002979846),(286,1342130966025822218),(288,11678351531),(289,11544125578),(295,8412683685340961161351),(298,114363102273707),(304,1121528813870096557),(310,7637843855460718141578),(313,96768433111182),(322,277328793864097631546246447120),(339,132506990543021),(341,8855306450726129352848),(342,931043344366741608341088698420),(344,2028404386284037923462673126735878),(348,16712081601),(350,1414190210337841178),(352,19109680895795185690677187267669344262),(353,15503769766),(355,12081062034),(356,12215279762),(358,1012665177679282912195445588002),(362,15089733922307694616582),(366,126034796609696959604080660),(374,1121523865060974745),(385,11806780984070918045728),(387,7084360466806669582369),(398,157240632016918),(403,1585329197751664657),(407,13208620921142909927527),(408,96216798019623),(411,864776900026572833),(414,7505377983709173572500941930512407),(416,109412029908202684592807978),(425,1121531013564604623),(426,34758831188952601950732314),(429,105563586043937),(433,75264635367604908268863694),(445,247606446115881701997610811420),(459,114363102232747),(464,16175136961),(465,1121523865061171369),(466,13761568335255637671942),(472,8486475167988299972808),(475,74962293182703809685225672),(476,14794739153262386675778),(481,9150670554527931424966),(485,132506990280785),(489,1121523315976626377),(492,12027664488512367419398),(493,846849518089030855946956030024),(494,62871780292669494613074056),(496,1121523315976560841),(497,1121523315238314134),(500,118211392749703),(501,100067437764751),(502,614076596982460083579682824349),(503,33853944681719847509622818),(505,96768768434215),(516,1049465170840576134),(519,576949579437753854169768378502),(522,1049431081818857606),(523,65289669010057027776749704),(532,3813882065300745560858799776979029577131638818),(534,130305953980587),(543,14351864159359312551942),(546,9187505471138766872729),(552,72846340947973834312122568),(560,1504246261309063238),(561,1504246261309063182),(562,114363102224523),(563,1504245711217672206),(573,75264672211553459518423240),(577,124524082295749764014538784),(579,16175112400),(582,67133275189388981916361330632406958114),(594,2028404386283927211470834052063238),(603,12470404365078758055954),(604,911196412064095052748571549750),(605,1121528812326690992),(606,105563317084185),(616,14351864157160289263626),(618,16617236399593237087901235419493253126),(619,75264524642109967430238414),(624,24181431311140195959709710),(626,576496490458316832),(628,2951834876848168452110),(634,1540279456911474758),(635,1540279456911474710),(636,1540279456911376406),(637,1540278906820018198),(638,8412692696942356586638),(661,2434136767347830231678982132613144),(668,1121521666105114777),(669,136354006221005),(671,1117012018358452376),(676,1558296054712647754),(677,2028466290842674116885172300431375),(678,1558296054712582170),(679,1558295504352788506),(684,123314123386407213708361757),(690,117659959230487),(691,136904701575337),(692,38689205305894383684870173),(693,136353803870266),(694,12987052816778052313120),(695,1288082823701569558),(696,856757874586225719177231654945),(697,57491443542417847953778846112267059206),(698,1558304301049856011),(699,12322888959833724805134),(700,3247018808625047150606),(701,576504185160417297),(703,9187564026180326891665),(705,12987084341976316444752),(707,12987084341976316444704),(708,12987084341976316379168),(709,316949224232501751111798423584),(712,194620672491619),(713,224308023345251),(714,227),(715,1884387),(716,136355079839911),(726,118761685942470),(731,7342742365850772844723108072390698),(735,1067478470241165512),(744,7627077366491404415415201427030088),(745,297137347494716231541116469282),(746,1121502422705283232),(748,1085494517279621265),(754,1085481872895901865),(755,1080992019110232232),(756,1117020816129196200),(757,9150666051479267508390),(758,111829881547431942942285874),(760,8486367035408291201062),(768,32947139713123221101887532),(772,9187564032779745624237),(774,131957301805228),(777,75264487744095128357609640),(790,118761685377159),(793,8892393620597372199057),(794,132506990485703),(805,1639371844329496620),(806,1675405039931916340),(810,136355885252788),(836,98967590600818),(839,3539072),(846,14351864145614343323654),(847,8486466158039661658246),(848,14499438098204019736582),(849,8486466157489234174016),(850,14315123789751604543522),(851,14942159955973048975366),(852,15089733908562725388294),(853,15089887040847405711394),(854,3449143),(855,316946806048744554688024018976),(856,3514655),(857,3547451),(858,3383424),(859,927820694585819217),(860,7600707147087380480022),(861,1040449725382910154),(862,864776896872423488),(863,118477903405421912725274630),(865,3514649),(868,14942272563556993163270),(869,3383583),(873,1121530462063755417),(874,62476312249936261170533370821792563266),(875,14499591230488700059682),(876,14647165183078376472610),(877,14794739135668052885538),(878,14499591248083033849922),(879,3187043),(880,106114483224721),(881,3186983),(884,1751932143837470730),(885,262473513392650549699564290058),(888,282280554095039643588122443794),(889,125906296438807),(890,132506722214096),(891,3187015),(892,112443752355270242096021554),(893,544988887400448032),(894,117658482778198),(897,3547447),(898,2028399433919380983149711151349784),(900,1558296054712647739),(901,11843327642267988451354),(902,3416379),(908,247606446115877198397983440924),(909,1035908187906162790),(911,316949224343213728106459562016),(912,936862535235256395),(913,123324084731801904668377138),(914,3547457),(916,2028448957264014187361744988487686),(917,14647165200672710262850),(918,3285353),(919,3318099),(920,14942313105852063088706),(921,15052993570294320398402),(922,3318109),(924,123616834470152191827386402),(925,12618009843415447429145),(926,30225285546889652440727562),(927,3023183),(930,4722776353871411855374),(931,3514703),(934,3187027),(939,12618090910408166268950),(940,3449175),(942,3514711),(944,113809252556943),(945,1085492868750647441),(948,1292583126337929242),(951,3514715),(954,247616118703174372530829410332),(956,1080944184179867760),(958,702641815480746012),(960,14564319433),(961,34156139369260888915304480),(962,10201727009),(964,80273610948714),(965,34458149440711615975153682),(969,9187582063123053093072),(974,15906513073),(975,9150666051479267893455),(977,3416427),(986,1288077325875019802),(988,63228361498675),(989,70370891874326),(990,576491542320398358),(991,3416435),(993,96768768565387),(996,53330676514872),(1000,64685206127272410331078795),(1002,36574286124865180886564896),(1003,3449191),(1004,576509136654090295),(1005,684613671464960032),(1006,38688983926947801589170246),(1007,508960090381549647),(1008,3383631),(1009,58337312398983898271449121),(1010,3440768),(1011,3473536),(1012,1504246261309030414),(1013,100949254004974105169363023),(1015,702640713217318928),(1017,1026919683100868776),(1028,113262583201825),(1032,105560230600737),(1035,1035933474257379361),(1036,12765561280206010277917),(1044,12885770273),(1052,96718788228419618752167965),(1053,7626800087267668160892827654226016),(1069,116009685147786),(1070,98967590600800),(1072,819735405792378934),(1074,80273610948666),(1076,864771402066083904),(1078,105559626563617),(1079,103916131229862),(1080,963869287847886934),(1082,80273610948698),(1084,132504104575136),(1085,3383607),(1087,4722848418613416288282),(1089,117112015798416),(1091,132505983885488),(1093,927847086018904097),(1095,85767947296801),(1096,972895730905047175),(1097,1639371844329545772),(1099,96718788228419618550841369),(1104,819754099772031030),(1106,316941969865886788397945847837),(1107,1085463728873414798),(1108,1085463729074946190),(1110,864774697849143329),(1128,117655865073722),(1150,1540348726412509251),(1154,8486497687635838484680),(1156,8892371089403418108049),(1171,869290946692645017),(1175,12885639201),(1211,132506990485680),(1212,12322934001327489499206),(1215,125359158403281),(1216,113813011112078),(1217,2629919),(1218,1121528812863414441),(1219,1117019159009239136),(1220,1117019161626460249),(1221,576496490458251296),(1222,96718788480624495413166097),(1223,1288079525166710806),(1224,10552654568846659166230),(1225,38688024556625685391785998),(1226,3449209),(1227,6443196443),(1228,1026940026482163865),(1229,12987084341976047943712),(1230,1585320401054597185),(1231,1121514516997619865),(1232,15435874331),(1233,1099008064873668765),(1234,3088695),(1235,4722803382066648186909),(1236,576527280542253112),(1237,576514084792041504),(1238,576514084523606048),(1239,12766074746088867758106),(1240,2028448957264014187371642338213922),(1241,3481959),(1242,4722884455657577693222),(1243,576527279736946744),(1244,544999334170386520),(1245,9187577558973267247304),(1246,127006546518185),(1247,1121528264047395029),(1249,8412692695292820635790),(1250,1080977166776877137),(1251,1026937277300465809),(1252,3547423),(1253,1080949679992873053),(1254,3506304),(1256,86441775180671684853588023),(1257,8855301932278463569979),(1258,515041091275998237371667669128),(1259,792328777972380189047449387040),(1261,8412683683695116361863),(1262,1288079525166710798),(1263,10551974509357860085774),(1264,8855198355534348337206),(1266,12886081569),(1267,911162559004888571988586995760),(1268,1020099166546597742856454406176),(1269,932354531118497878),(1270,11437526296992653131814),(1271,124524082079556089770410013),(1272,8486322025807343861928),(1274,12886179873),(1275,132506990485649),(1276,1288082823433101326),(1277,2629947),(1278,725165861937872960),(1279,1121528814205984944),(1280,8523422700980246069390),(1281,1044962122311065775),(1282,68311392898444387619962934),(1283,1121523864993988761),(1284,65289927079803932852248712),(1285,3514721),(1286,2892097),(1287,537328847096122237376208683148),(1288,3481935),(1289,1085473625350676640),(1291,576493741612023834),(1295,80273610948704),(1296,2810167),(1297,3210102802479558344718),(1299,2547999),(1300,247614002861602096447494873094),(1301,436899747295928345),(1302,869290946961080477),(1303,106114617548960),(1304,1040432131183337622),(1305,2892119),(1306,1116998272918749241),(1308,824241204979908742),(1309,14315123807345938333762),(1310,594273482669123684320260833294),(1311,1085473625686343855),(1313,3416411),(1316,106114683740217),(1317,16644964481),(1319,136351656714294),(1320,1121528812594897041),(1321,1040432130981970062),(1322,136353267327054),(1323,126450683011155),(1324,1035913683047817277),(1325,85769557909565),(1326,7084207325725359611937),(1327,13208413754460270542886),(1328,13208413748962376736809),(1329,63228831621216),(1331,1116991675178483841),(1332,923333041904107668),(1333,118211795427475),(1334,9150670557827942449320),(1335,16443138194),(1336,1035913683047768091),(1337,126454307012635),(1338,70370891841550),(1339,16711983288),(1340,455612715245090992391564951686),(1341,132505715417264),(1342,8855414550312466382990),(1343,3481969),(1344,136903694680245),(1345,131955691233424),(1346,3449203),(1347,127005875323022),(1348,113812742193290),(1349,132502963200105),(1350,7084382987553988771984),(1351,10551947485560401297437),(1352,113812742193233),(1353,16644055130),(1354,38385170492571267276562905856058064922),(1355,119310837670039),(1356,2028404384168011861222355525255174),(1357,869298093920813089),(1358,1414180314800414770),(1359,1116998267818156087),(1360,96218408665226),(1361,792356585258758943291015036960),(1362,932356186829086859),(1363,1085492868750647503),(1364,96718788480624496352821280),(1365,111830102944390724457275474),(1366,136355885293748),(1367,3481963),(1368,103915594293390),(1369,500915750973232424705161973518060919259202),(1370,11585073225236054728730),(1371,1288061932712206361),(1372,132506722107441),(1373,289708194589033360018655952924),(1374,108208048306936699987705926),(1375,1080959577744744497),(1376,101167351906355),(1377,75264044819574826139541676),(1378,8486470663288824971398),(1379,1040449725315760270),(1380,1026942225639637192),(1382,8855301946026721869968),(1383,74962293209726508034818248),(1385,100616455241779),(1386,1116998273120706712),(1387,544988887132012576),(1388,136347495440417),(1389,1035933475129811008),(1390,136903694680169),(1391,100059920646177),(1392,66497856833787026402869393),(1393,1914089222441615402),(1394,106115020226720),(1395,12987016787981636993041),(1396,136905573990569),(1397,15503646887),(1398,1288077324331466777),(1400,1040449725382910156),(1401,576514084792107040),(1402,576511335945879578),(1403,114363102494918),(1404,2028466290842674116885172300431366),(1405,7505387856700126030729720984199195),(1406,8486497688185728516296),(1407,109412682498185),(1408,1121528813870252208),(1409,29319661219450040407744537),(1410,869298094524833945),(1411,2028466291749516060052333485178886),(1412,132502963167313),(1413,1288061931168702486),(1414,12765849513881301016634),(1415,69823878608786598065922194),(1416,8892375597952793968813),(1417,8296332496021207130562548075782162),(1418,1040449725517127830),(1419,576493191252230170),(1420,8486322025257252274310),(1421,1504253408134668358),(1422,3209985700644520198170),(1423,9150404801458388541468),(1424,576504185160384529),(1426,13577312604388730871887),(1427,1085494518957400233),(1428,576524531696156754),(1429,977373488317800582),(1430,96768768704678),(1431,436884901674221593),(1432,106115221397657),(1434,1288115259294613518),(1435,12765628834750780792858),(1436,792729753228730503),(1437,864774697848881185),(1438,1085463728604979342),(1439,1121530462130856089),(1440,932356186828890247),(1441,112443752355270242096283730),(1442,8486475169637500305608),(1444,544971292731113504),(1447,11806461196059701379097),(1448,1288077325875019790),(1449,16617114724944771795730637837180223498),(1450,106114214731921),(1451,13208413754460270772294),(1452,38689205310399632579715104),(1454,797233352922775664),(1455,3288653839),(1456,8560329705974331457736),(1457,1121530463808970968),(1458,1085494518957547718),(1459,1080992019110232231),(1460,1558296054712582203),(1461,1040432681274704047),(1462,131957301805227),(1463,1044962122311000233),(1464,106115020095641),(1465,106115020071065),(1466,1396163716999209010),(1467,7464543302034975121872213387386988),(1468,4722803382066446860314),(1469,1049444828667314345),(1471,100949475365906288218857546),(1472,1040450275608510671),(1474,1288072926284955665),(1475,4722803382067117948953),(1476,123616539322239865447612450),(1477,4722884429816101527578),(1478,28723388481),(1479,106115221397649),(1481,932341891634348177),(1482,7121294492848293650486),(1483,8117414157133615882380),(1484,11409866894),(1485,21270102386405180730532719012201644064),(1487,1121502422705299616),(1488,1049465169229701254),(1489,103367400792108542938767439),(1491,4722911480553876947000),(1492,824255500577505449),(1494,13892706443),(1495,86447051503457458941984800),(1496,972895730301067417),(1497,100953275899579284265820174),(1498,1040428282691272873),(1499,1288061930967343126),(1500,101167351095319),(1501,1666466560019808338),(1502,1080992019110232241),(1503,4722875442959758254112),(1504,2271889873848535090615370251567138),(1506,927811897217253398),(1508,136903627759817),(1510,2068998919981883390543564107759622),(1511,576510784042172438),(1512,614087779804550414239657631808),(1515,901329760518984575619112189995),(1516,869296444452053046),(1517,123615579938415747535069194),(1520,1085497266528428177),(1521,1085473625686147217),(1522,576510782230208526),(1524,125359158263965),(1525,1121528812326486185),(1526,8006855301971831169081),(1527,122105197364106410166902818),(1528,1085473623807074449),(1529,106111530057825),(1530,828760198038306870),(1531,869298093920854161),(1532,96218677100583),(1533,8412584596254762442891),(1534,1085473625417654417),(1535,1085473625417687185),(1537,118207567044679),(1538,1932092624492609558),(1539,1630361895557636173),(1540,927820695659610193),(1541,127008761258150),(1542,1040450275608019079),(1544,16174686381),(1546,16617195862012337906097615701350211602),(1547,864770297587572761),(1548,14430118089),(1549,127008090284233),(1550,118761684885527),(1552,13651113095329265180691),(1553,1121502422705299632),(1554,70126220951324129169359015),(1555,100616455241874),(1556,136905572950073),(1557,1540294300318351379),(1559,1121521666105204940),(1561,8560329705974532849870),(1562,1121502421899804825),(1563,9187564043225576104141),(1565,136904768413877),(1567,69519876230419213707763783),(1568,911193692718559914615343013959),(1569,1044962122311327951),(1572,972895730300936330),(1573,1117025214175502509),(1574,136353804386393),(1577,10551947485560669921312),(1578,1040432681274695830),(1579,75264044855604722401665196),(1580,8597218666330316988586),(1581,113812742193227),(1582,13355924648406880313355),(1583,14564352146),(1584,1288072926284922897),(1585,1040449725315375251),(1586,788210208669253766),(1587,7933036814229268979851),(1588,66496823744058005491163275),(1589,1040455773166624934),(1590,123314123386405014953541657),(1591,111829918476942290041921591),(1592,15369437304),(1593,1878064824006098994),(1594,11437499272096421175334),(1595,125908511481958),(1596,8855486620552029077654),(1597,127008760782983),(1598,1080926589241925649),(1599,1121528813870399654),(1600,9039769388963176186008),(1601,96722588789161492704886816),(1602,108208048433055081740124230),(1603,69521130766659259036942470),(1604,1035947225669755014),(1605,13651113095330943262770),(1607,111225898279992691517685777),(1608,1540279456911474743),(1609,7674710322558048206881),(1610,131951865233435),(1611,12322934001327489499150),(1612,797233348962942992),(1613,1121515066753458342),(1614,8412584591307564245127),(1615,68915892971992665942253714),(1616,8412526042313250930856),(1617,98967590600762),(1618,1040449175492542598),(1619,864790096045736000),(1621,864749957629435968),(1622,8523413693231168536710),(1623,8486466149785069477952),(1625,1080977169931051089),(1626,968375087236817043),(1627,116010759012502),(1628,1116976276981891161),(1629,106390194929469433955590176),(1630,85768148836410),(1631,12322906976431257542726),(1632,8486321992267675230262),(1633,435806883542358030672054009992),(1634,2028466291749516073564784185065478),(1635,127008962691278),(1636,1121502421899878560),(1637,7969961829223346929810),(1638,1040455770549117063),(1640,96768768532615),(1641,96718788228417418722279441),(1642,9187577558973266985127),(1643,111230326070596805665177648),(1644,12987016787981905813536),(1645,12416573609),(1646,1067478468093370536),(1647,65289410570967669760229521),(1648,4722848418062922276878),(1649,66497856824778177679360139),(1650,1896078671618916402),(1651,1121526065158389941),(1652,100949475383920686996774982),(1653,960671696029278924051612762146),(1654,1288061931168702478),(1656,131957033476281),(1657,1121523315976298665),(1658,132505111232685),(1659,123615100178949695544049670),(1660,936862535503962257),(1661,100617193644201),(1662,1121502422369714342),(1663,117657945956491),(1664,118761685573767),(1665,106115154485408),(1666,7674755370649083854926),(1667,1121528813870317781),(1668,193138594659002634868287946758),(1669,869295344739156113),(1670,1121528813870252205),(1671,16443400371),(1672,972895727415115923),(1673,8597218685024632193230),(1674,117657945587801),(1675,83570534850647),(1676,106115221545133),(1677,96768768655499),(1678,101167352152230),(1679,792729752825061391),(1680,128104850071694),(1681,1819518574713471015),(1682,136904567341208),(1683,8855364996965891448886),(1684,918845935957803149),(1685,544988887400505424),(1686,14832722075),(1687,824254949143756935),(1688,9187527987483609186358),(1689,13208386729564038815782),(1690,128106460790951),(1692,1000289707918863523600560095266),(1693,106115221594288),(1694,106115154485424),(1695,68915892985501815422681256),(1696,7600761199081552486428),(1697,130303940485286),(1698,15906463915),(1699,103370241644737440403423254),(1700,1035926881885814886),(1702,8486470661086043488339),(1703,16175112368),(1704,8523413690482456576143),(1705,1040455772025577647),(1706,614091105974070521880817033383),(1707,75264635363083714307678375),(1709,75264635363083714307678358),(1710,7084252339176946802713),(1711,4722884447410435317786),(1713,936859786455957582),(1714,936862535235526801),(1715,247604330274300416515931127814),(1716,6789226069126523469958),(1717,828762948898177171),(1719,127558852468911),(1720,1117019159076413545),(1721,8412526041763293757582),(1722,8412584591307564245134),(1723,7121235940555042791538),(1724,1540348726748053526),(1725,34759827313132582266470429),(1726,13355924648408021327914),(1728,1117027412192166038),(1729,1085481871218172070),(1730,1121523315305357481),(1731,62871780364736984255660168),(1732,968375087236792473),(1733,13651113095330339184727),(1734,963879731866034322),(1735,124806650757288),(1736,74962256293718160435437736),(1737,1026919682631073959),(1738,8412526040113757872262),(1739,1121502422705234089),(1740,108203325485551235583762502),(1741,931005871798895127404382470200),(1742,123615100178949695544115210),(1743,15827824379233628250182),(1744,8006783227888810475654),(1747,12765664862997775466522),(1748,11437499272096421175318),(1749,810742502202212376),(1750,98967590600810),(1752,927840490828922958),(1753,10469466139),(1755,174),(1757,75264524642109965081100456),(1759,1035891143395270746),(1760,113256879095883),(1761,1932161894329286678),(1762,16711983320),(1763,869298093920878737),(1766,6936696433977169379421),(1769,4192714342002506581849561790602810795084881954),(1770,136903694655641),(1772,1324114368224616471),(1773,74962256293718159898493070),(1774,10588949062300115591190),(1776,252569993078367505851036745734),(1777,7342512083313423121744144143638577),(1778,12618469225971206258775),(1779,1914089222441812010),(1780,932341891634380939),(1781,8523413693231168536719),(1784,1121530463808970936),(1785,65288783476248604570755222),(1786,15975398314228970872870),(1788,12765583798204147130397),(1790,7896075754493575372886),(1794,1693423836756484184),(1796,792729752825872427),(1798,153824247165813226898073070772647151149090),(1802,1121528813870317752),(1803,117659958722583),(1805,10884029392041627942946),(1807,3408000),(1808,576493741612089370),(1810,100061665476635),(1811,66498483964537087903039633),(1813,584374197137547170308611612812),(1819,113643491624268673533354039),(1820,8154420235271450837128),(1821,13208332681419566997542),(1822,9150512902143969075257),(1823,74960116241692341310070841),(1824,810742502202245148),(1825,103915124400186),(1827,1080962878159519856),(1828,111829881506892948957519927),(1829,27203930336646697224339496),(1830,7748497284557959864409),(1835,1121528813870252237),(1838,1026919682966642856),(1839,85768417001505),(1841,132504104140906),(1842,106110926061674),(1843,85771571437601),(1844,869298093987930257),(1845,708160039082574618359302152209),(1846,10470162465),(1848,132504104665261),(1849,105563317608481),(1851,98967590600794),(1852,85772108308513),(1853,16643981339),(1855,136903694672053),(1856,810742502202146832),(1857,103916198355110),(1858,1121502421430018193),(1860,6789212565475876470904),(1861,869295894763380881),(1865,869298643206905946),(1868,106114483200145),(1869,927820695726727249),(1870,1103508916796055759),(1871,1040450275608486038),(1874,10469744698),(1875,66498041368780108440174737),(1876,8892371093253386789040),(1877,7600743167640612773912),(1878,3892551707),(1879,10469457947),(1880,684610372191936536),(1881,1040455770616176806),(1883,487301631484064890391735115939970007236679),(1885,85768349687833),(1887,101167352111273),(1889,1414163272303001629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387273 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6b446786b513dd 0xd144d18821108a 0x19c433a85e10622 0x261473f8db10c0e) (w 0x18f454287e482d7 0x242c19e8bc48367 0x2ca43eb8a85095e 0x2434445858f0fca)) (q (w 0x193c48d8a51122e 0x39fc6d8816b0c86 0x24544738029130a 0x242a0b5c0db02c6) (w 0x392432184a706c6 0x1f94542863d0c82 0x243448d82bb0b1e 0x22d448a88cf122e))) (q (q (w 0xa406d816302d6 0x2d8420285ba81b7 0x187c35a87b682d7 0x10161e785b0867b) (w 0x279a213ce3d11cd 0x14de3f3816514fe 0x2bb229ec1a114e9 0xa0c684455b8346)) (q (w 0xe7c0af815b07ae 0x68c2ad84fb0326 0x1d7427d43d781fe 0x178e6398e1e8b0b) (w 0x180e0e681d10bf1 0x153c0ca845f09f5 0x189662a8db688bf 0x1bf233dc49b0c5d)))) (q (q (q (w 0x2b8c3f3468d832e 0x23a46fe889a8d8b 0x1b1e34687ff034e 0x1ffc363819b108d) (w 0x684411419b8d1a 0x66e34687ff0336 0x5f22edc5db0c61 0x7b4154468d81c6)) (q (w 0x320433c42a983d2 0x2abc3f346c78ce2 0x8047598bb48da3 0x16cc4d987e68ddf) (w 0x1bfe24785888dfb 0x1532389c47d1335 0x8745e047278aae 0x1d0e17981728e83))) (q (q (w 0x1c7a3a4c7471399 0x18bc314827b0b86 0xfae1f584708e3f 0x28fa362c41f0d89) (w 0x12e44584751868e 0x1d5620f854e8973 0x22e445a88c3095e 0x36a432e8c6e8eb7)) (q (w 0x1dc4381810b1922 0x12bc3b58a850eb2 0xa44eb88ea8cbb 0x131c02387288ecf) (w 0x2de440c8b69017e 0x1ac40c880170ede 0xff40a987bb139a 0x23ca263c9ab15e6))))) (q (q (q (q (w 0x8dc54c476b96ae 0x6441b58045002e 0x1c344e686b10f76 0x1454399436b9c3e) (w 0x1f4270476d8a22 0x1dc63a487ea89c3 0xeb41d582291cb9 0x266c51987568f0f)) (q (w 0x55c393478f8a32 0x1e4660289cc8e4f 0xb6454c479587a2 0x4ac10d8015049a) (w 0x64c096839f016e 0x12142458a3a816f 0x32cc20f84e08437 0xb66406896b1232))) (q (q (w 0x294a3cbc19d1071 0x2dc1cd47a598f6 0x1e9e2878abc816f 0x1de608d811d0ef1) (w 0x23aa3d4c0291c3d 0x1b442fc47ab911e 0x85c70b84f88bf3 0x238c18d88ca8da3)) (q (w 0x234c3d587668f5f 0x231c04d8b508ecf 0x24ec0b088de8f57 0x1fd673988ec8f83) (w 0x1a723ffc31118e9 0x181c536480d808e 0xea451a481983ce 0xaec58b48238622)))) (q (q (q (w 0x13e45108da89117 0x4043c7488f8202 0x234c46a881d11c2 0x2266500892c8f1f) (w 0xc5c1b984a50321 0x262c4e481070626 0xa43478a7502ca 0xdc4352489b871a)) (q (w 0x22760c684d106d2 0x1eec3de843f19d5 0x1a3c35982b1113a 0x204158c38d0052) (w 0x226c1b9831700fe 0x1ad438e839d073e 0xe6a44ec38d0052 0x84c10c82fb06ba))) (q (q (w 0x8f2451c38d0052 0x3f45e748b78dda 0x25ee0de8cde9217 0x5140a484131591) (w 0x28605380a08827 0x1fca053c1c30165 0x163c0d9497d8516 0x25140d2882c8367)) (q (w 0x39cc25e88269383 0x273e5318944897b 0x34a20ccc3d10331 0x351c47444498892) (w 0x2766645893893af 0x278e31f84af127a 0x19d44f3c4db0981 0x50c4a149ef98be)))))) (q (q (q (q (q (w 0x32cc604894893e7 0x65c05489e4942b 0x29dc1a28d249433 0x287605289dc9437) (w 0x128a512c2211a39 0xae452a44a3910e 0x29061448db6946f 0x174a240c4810fd1)) (q (w 0x31ec55045d387fe 0x29161038cad000a 0x13e2523c293075d 0x29f228cc5190202) (w 0x3222526c1371b42 0x34647444a518a02 0xc2c6ad81ff05ca 0x27c19f8657061a))) (q (q (w 0x27c19f8d1894ab 0x355c3288db094c7 0x298c04f833f03fe 0x299616185e694c7) (w 0xb9454b86730822 0x29dc1468c9f1936 0x27c67e80d1067e 0xb9474183a885cb)) (q (w 0x295404f833f14c6 0x298e5d48ca085cb 0xea474186811aad 0x293254cc09f067e) (w 0x3632526ca7d005e 0x10442f385c118d6 0x2e7c64d8c3b026e 0x33f47418d1d01a2)))) (q (q (q (w 0x3462ca809f067e 0x355c13586511ae9 0x27c19f8a7701a2 0x29541728a99051a) (w 0x11cc221847081a3 0xebc12d8d9485cb 0x96c74444439a16 0x2e7c1d78d0b05c2)) (q (w 0x5f2170c33f0cae 0x3446db4a5582a2 0x340c2218b9e81a3 0x3c2221c33f14ee) (w 0x2a0417784e3018e 0x3652063c6510702 0x36da078c29f0532 0xe146ca81ff83fe))) (q (q (w 0x70c06380f10752 0xc2c0168b8f0886 0x31e19f8a7719fa 0x34f4078c2931b6d) (w 0xe1414c8c228887 0x29dc22187f294fb 0x292c0638a7d067e 0x322c4b8444381a2)) (q (w 0x28044f08cd50c86 0x2edc03b80f5061a 0x1ac45428baf0322 0xda44b587110e1e) (w 0x237c4188855192a 0xabc53b82f11232 0xb840e081c3032e 0xa7c1d4836f018e))))) (q (q (q (q (w 0x344525833f0886 0x252c4e7863c8fe7 0xc345008cd50c86 0x2edc03b892101ea) (w 0x1ac4542819115da 0x54c1b487110e1e 0x243c46a884b104e 0xea41b787f30d2e)) (q (w 0x70c0e08443053e 0x31c15782e1032e 0x344525833f14ee 0x7a40ff8d1c818f) (w 0x292c06842e18676 0x31ac134812081a3 0x4dc6b585e7149a 0x2a046ad8d570822))) (q (q (w 0x340c3288c3b1a7a 0x4862ca833f0556 0x355c2088a9714c9 0x194461d8a811ab6) (w 0x4de19f8d191b62 0xcfc10381211a39 0x246ca8d1c8243 0x346409b81210c26)) (q (w 0x29dc17080c71b6e 0x299a063c0d1067e 0xae450988791a06 0x1eec5dc8e2081a3) (w 0x28dc15c809e8243 0x3d43dd4137818e 0x16546a882768557 0x328440c8cf5040e)))) (q (q (q (w 0x353c19a833f0676 0x346469f42e1852a 0xb8614a82e11a9e 0xb840f481e714c5) (w 0x36dc09b82951a9e 0x17b447540c7818e 0x23d447988e911f2 0x23cc0d988f8826f)) (q (w 0x252a0d9c02911ea 0x145c2c342e18a2e 0x115c6178162866b 0x110e2d38cdc8677) (w 0xa7e14f834d074d 0x36a3f9cbf30051 0x70c14f40db8572 0x1bfe34b86fe853f))) (q (q (w 0x1c4a068c0d10051 0x1a4c04147138d2e 0x24861dd89da8107 0x2632241c6970905) (w 0x121c567498d8d2a 0x24161de8904890f 0x1baa4edc02917a1 0x16743a046eb839a)) (q (w 0x27860d28b868e83 0x8ca357c6990d5d 0x1a646414233837a 0x30e1da80c28d33) (w 0xb02368c4eb0da1 0x1a6c2c542c1876a 0x80e0e682028b17 0x1c7a23dc66908f5))))))) (q (q (q (q (q (q (w 0xa41ce46958d2a 0xbc528439d871a 0x20e32b80828d37 0x2e9a1dfc3bf1241) (w 0xa42f8471f8d22 0x184e19c86128be3 0x22490c697177d 0x13ea509c34d068e)) (q (w 0x249c6db44fb8792 0x26042df846e946f 0x346c10480948b7f 0x312c1038a4504ee) (w 0xa5469e8a6319ea 0x3442ca85a51b6e 0x115c04f8a4b0742 0x3fc4124095818e))) (q (q (w 0x15240a88dcc813f 0x36cc75640d18a9e 0x26065178db68413 0x7a404a833f1449) (w 0x291619f8d1c944b 0x31c47448d930611 0x293604a833f0cae 0x2912528ca970585)) (q (w 0x29340ff80951a7a 0x7fe6118d3d070a 0x184a522c2871b6d 0x115c0f48a8114a2) (w 0x25419f830d018e 0x7fe0ff8094818f 0x184c5268d190419 0x7fc04a833f144a)))) (q (q (q (w 0x81c0638a4c83ff 0xcfc5128db71a32 0x2932063c1ff012a 0x308c69e8385137a) (w 0x31e04a81ff018e 0x24c46e0816109c1 0xae406341ff88ae 0x273c37e4095812a)) (q (w 0x200a063c9451296 0x278c52b41ff83fe 0x2352106c5e30f7e 0x46c0f1433f9676) (w 0x3aec41346fd823a 0x3f445c49bd9cf2 0x3f43de49e3904a 0x22ec413894d0642))) (q (q (w 0x5a40288184944b 0x70c01d405182da 0x28b20a5c14b0292 0x5844674169837e) (w 0x5843aa4a4d921a 0x209c48588d48eab 0x642528c9311176 0x5b252bcb351d5e)) (q (w 0x7fc46a4a6580ae 0x10c20ffc90f128e 0x11fc4d54a7d80b6 0x263c4754a998352) (w 0x27344c586b11196 0x65c0c089f4957b 0x25344c3883a9593 0x23ea41dca4b1292))))) (q (q (q (q (w 0x1ebc4574acb95b2 0x23dc18d89728f5f 0x155c2634acf918a 0x200c60484e0898f) (w 0x251c20f890f1292 0x2822270c931121e 0x1dc4fc4ad19332 0x13c532818295b3)) (q (w 0x146028817e809f 0x13d20bfc29112f9 0xca41cf44f587a2 0x1cc439981df0e72) (w 0x2dcc736497d8a56 0x1bdc3cc4ae38f0a 0xabc518479987b6 0x165e2c685970c82))) (q (q (w 0x2bb614983491a75 0x114626f897f08a1 0x30606080950081 0x13dc46081011059) (w 0x6c44014aef89ea 0x6c619b884b11da 0xcde47b847d11cd 0x2792591c47d11bd)) (q (w 0x2faa599c197124e 0x91c3754b358522 0x2cee1b483670092 0x1a2a599cb330f09) (w 0x234a3c9c6050f26 0x22e4475890d113a 0x2d1e43988ff1266 0x23d44618aa912dd)))) (q (q (q (w 0xa40b288ea9553 0x1f9c50884669697 0x2d6e20f8462969b 0x2d860a682e9028d) (w 0x239a5becdb31d5d 0x2ad25c1c84506ea 0x1b343868da91492 0xee2524c6cf0d5a)) (q (w 0xc6447543b98866 0x389445c4b87904a 0x24fc04c88249723 0x266014891f11d6) (w 0x24ec4b585ed12c9 0xdf248fc92b12e2 0x9ec38b80771136 0x85413886d904f2))) (q (q (w 0x8d411b8db703ea 0xdb46d4830105a6 0x1b3c38686ad153a 0x2134421831d0d9a) (w 0x214c5be8849106e 0x1b6641f88570576 0x210238bceb70b61 0xc84196883d012a)) (q (w 0x2a760da894c9257 0x2e760ab8375142d 0x26b46a085570d6d 0x24ac40946b795e6) (w 0x2e7e1fc87329257 0x10f621a843d0be5 0x87e10f82150b65 0x2e964ff844d1601)))))) (q (q (q (q (q (w 0x12ee1e38aa70975 0x207a5d3ca2b1ab9 0x2ea64098827036a 0x2e9e5d381b90d79) (w 0x2e9c47681ad1095 0x163c46d41ad9752 0x33044614ba791ba 0x2eae28b89ac9753)) (q (w 0x119a200c40109a9 0x32bc5a644d58e8e 0x23ac47a841f0052 0x8c61188414969b) (w 0x1056257865d0e11 0x11ca5d7cd5504ed 0xbc6134bb5885e 0x2ee60b0854e976f))) (q (q (w 0x2f0620c8bbf895e 0x156e496855b1065 0x24cc4ad8d8b1245 0x387a491c5a10b36) (w 0x26b46e1420d841a 0x140c44bc3939a 0x34ba5e2cdb70313 0x2b9c47b4bc7800e)) (q (w 0x39925e5c8ed0ff6 0x27d25e8c0290d26 0x2346db4bd3812a 0x2b360f48acc97ab) (w 0x2f762de822f0bd5 0x1b625efc115178d 0x23d236cc81301fa 0x31fa5f3c80b0506)))) (q (q (q (w 0xfaa5f5cd931b1e 0xf9c6218c6b0c4e 0x2fce17283c687d7 0x2fca600c0fd131d) (w 0x214a5f9c3e718ee 0x1c5db4c059bf2 0xb0e2ca82c3195a 0x316239fc73f191d)) (q (w 0x2202130c25704c2 0x2ede0e681d11afa 0x9b663583e704d9 0x243a604c0611549) (w 0x9d243fc94710fe 0x1f0c027818300a6 0x1ec21f404f8016 0x1292607c193031e))) (q (q (w 0x17543c344a5912e 0x1e1e3f9894a8bab 0x1cca393c72710ad 0x2bcc4d6855308f2) (w 0x27345058cbb18da 0x1eec05f854e9827 0x307e4e6876f02b6 0x171418d8dd31691)) (q (w 0x1f4c47c895b1112 0x374a611c0290d6a 0x30b64ad8889071e 0x3f43dd835f05f9) (w 0x20ca618c68f0e06 0xc6c19688c7022a 0x30f65e7893c9873 0xdc4352821d0559))))) (q (q (q (q (w 0x2d242728995049a 0xa44ad88890fca 0xbba622c7c711f2 0x1dc0c84c478696) (w 0x31465c2891a989f 0x2a9c5f486530d15 0x2f40c74497892e 0x30ec4ba898d0de2)) (q (w 0x194e407895b118e 0x20cc32880e7188d 0x316618d831912ea 0x316414b86230ca5) (w 0x23e4148828b0d12 0x194e15788ab052a 0x19444ba82e10cc1 0x3624177892d0c86))) (q (q (w 0x1a2a170c5c301ce 0x25d432885e117d2 0x25741708833065a 0xb8662c88c70622) (w 0xb84314849718a1 0xdcc52d81650ca6 0xa4447c880f0d12 0x9ec14a82970516)) (q (w 0x273435888ab12ba 0x26541b7868f0e4a 0xb8616782af0fca 0xabc07a82f517e9) (w 0x1ac4177c18f0622 0x1fac4964497939a 0x11ec06d89671a26 0x25d42eb83530cd2)))) (q (q (q (w 0x190c49e84970cc6 0x2fa423a896d0d16 0x18ac4bb862f0b86 0x26544e6874712ba) (w 0x31b441943538fca 0x266c13f80e90d56 0x14c4a5880f0306 0x90c23a849b0f86)) (q (w 0x313c2df827508de 0x24f4362841d1236 0x256c48388890d06 0x181c2fd88ab12ba) (w 0x282c358841912da 0x17ec4b685f7139a 0xb841b98a5b06a6 0x2c5c50b836f059e))) (q (q (w 0x59213fc7e7155e 0x2734358827f05de 0x16ac0f9427f962e 0x350c2fa8b39041e) (w 0x25b445585fb0c0e 0x15444d5894a85df 0xbbc317868b08ea 0xab432187c70dbe)) (q (w 0x26541d085c30cc6 0x2543f38aaf0fca 0x336c18882b912ea 0x20ca156c8ab147e) (w 0xab447c43539862 0xdbc16782e104fe 0x89a13fca17162e 0x1e1c13f422783ce)))))))) (q (q (q (q (q (q (q (w 0x2c5c24b816484ff 0x9ec156c8f90052 0x25d42e781de85c3 0x17ec15e8ce70e62) (w 0x187c30e85c30806 0x120c3598551099a 0x1a3c4d689ab0f6e 0x252c3f9848f0d6a)) (q (w 0x25c44ad89071112 0xe3464c827b04fe 0xa3414386890596 0x187a15ec8ab05c2) (w 0x131c42b42e19ae2 0x24f41b783ad037e 0x256c4838889142e 0x30c223dc94b057a))) (q (q (w 0x285c1b783a90622 0x254463847b1066 0x149c5cd447b857a 0x71a241c95b120e) (w 0x156c1ef82430046 0x203c23a847108ca 0x23e44a58ae7135a 0x9d413b86b50efe)) (q (w 0x22ac4e686b1189e 0x25f45bc893c8047 0x8c68b85210a4a 0x252c4ad89071112) (w 0x25c435a871d11f2 0x259c4a58483024a 0xd14185402392e2 0x2e84176820e838f)))) (q (q (q (w 0x1ed44968535049e 0x63c07a81c7118e 0x592127cc4f12ba 0x308c61686f10656) (w 0x2f412789751ae2 0x9dc0118833031e 0x265415786b1189e 0x2c5c4e6837306e2)) (q (w 0xaf44ad8a170fca 0x22ac13f897112ce 0x8e3c3847b11f2 0x93e35887871399) (w 0xea4188835106a5 0xbb615e836f0f0e 0xa04083807f0561 0xdcc44e87bb0322))) (q (q (w 0x22243c382ed11f2 0x9fc4b8895b120e 0x71a176c0231236 0xaae04a80290556) (w 0xab407b82810de1 0x9fc4b8895b0f76 0x231c04a88f90052 0x23e41b982ab1066)) (q (w 0xb3c17688c7012a 0x285a127c24f055e 0x2c5a127c24f0f0e 0x2c5a127c24f0f0e) (w 0x25c412789750d22 0x11f44a542ab84fe 0x26543db8c2d05c2 0x285c3f286b5059e))))) (q (q (q (q (w 0x25c448d89751ae2 0x9fc011824f0556 0x117a127c8f90052 0x93a13fc4b1020a) (w 0x231c13b8095040e 0x22ac0c887b500ee 0x13c43f4424f857a 0x326414a8c7c8557)) (q (w 0x25c2156c8ab11f2 0xb862e182bd8c62 0xbb668685d702d5 0x269a1a9c2df1461) (w 0x307c35441b5836a 0x107c5ad807f0102 0x32fc5cf87e71422 0x2a221efc7e71422))) (q (q (w 0x287222fc47300c2 0x26c455827500ee 0x3d444c447b8fe6 0x8d403b824f0046) (w 0x11ec50e8161179e 0x26c4e686b112ba 0xf7c48d88e10fe6 0x13344ad89071112)) (q (w 0x26c4d58555135a 0x31b2011c96d0fe6 0x8c49e424f99ee 0xf7e1ae89ec8047) (w 0x312449684f114e9 0x26c0fa85b50792 0x143c3f987e50fae 0x120e0df892688f7)))) (q (q (q (w 0x315418680310105 0x231c18881190a16 0x143c4558b4902ca 0x145c496802304f6) (w 0x1fcc4d685271066 0x269c49e40318136 0xa343448b7310ae 0x20cc01888f9050e)) (q (w 0x26b445589750a4e 0xc6011809b0fe6 0x1a2430f834915b9 0xa54143828d12e2) (w 0x143c35a87b71156 0x9ec04d87f3135a 0x1a2224bc0310046 0x170c116861f16ba))) (q (q (w 0x9ec4558a810cf2 0x125c47c81650622 0x143c011827b0062 0x1ad43db809b135a) (w 0x12ec4b840238fe6 0x203c74d864f15ce 0x974131806b0d16 0x3540658a690306)) (q (w 0x26c4ae81ed058e 0x188c02781d68063 0x184c17182c50d16 0xc434486511876) (w 0x3afc62a8bc70616 0x26c61e40319156 0x1ad43bf803101ea 0x594188836f0046)))))) (q (q (q (q (q (w 0x238452d8af30aa2 0xc604d87f31316 0x281c6338d351541 0x11c41e487d9125a) (w 0x226c44e80771236 0xc44638b2f1066 0x22ac4ad89071112 0x594188802308ea)) (q (w 0xc604d87f311c2 0x24b42ae84c909ed 0x315407a8119179e 0x77c39a8bdf0106) (w 0xcb419588c71066 0xdcc01889751692 0x2bcc21d88e106ea 0x1d64455895b1112))) (q (q (w 0x262c16980230fca 0x26c3f981650622 0x145c08c892c8063 0x8c2be809b0fb6) (w 0x238407a8c3c809f 0x341212ec09b0fe6 0x29a403b845d085e 0x35406583c908f6)) (q (w 0x7d453785b50016 0x347418585c30d12 0x39fc33c86751d7e 0x11d43f987e50fae) (w 0x31544b3850f0046 0x2f7c04140cb9156 0x315406589750fb6 0x59418888ab04ba)))) (q (q (q (w 0x296c01180310afa 0x32e04d87f31316 0x11bc20c8b691279 0x226c44e80771236) (w 0x222447080cb118e 0x387c521895b120e 0x15f404d87f308ea 0x20a018c0230062)) (q (w 0x32e5b5830d040a 0x199c2c583ff0e81 0x16ac1038cb71c9a 0x9761c68bc70106) (w 0x13c333858b05c1 0xe6c126837104ba 0x265404d88ab1112 0x1fcc35a871d0fca))) (q (q (w 0xc413d802308ea 0x30e4041404f91c2 0x13c1888b6b0196 0x25d4018827b1156) (w 0x32e30b8c2c809f 0x89c0fa83df05dd 0x25c431786311b06 0x31141b886df0196)) (q (w 0x1ab44ca88ab11c2 0x11d43f38aaf0fca 0xc6c1cd827b071a 0x1ad438e809b118e) (w 0xc401187f3009e 0x11646b1404f92ea 0x32e20c84750792 0xff428f82db1361))))) (q (q (q (q (w 0xe6c4db8663049a 0x1ad438e87e5132a 0x246c5c9880e84bb 0x360c4b8847d091e) (w 0x203a131c4751156 0x11f4247891b1aca 0x24b2163c4751156 0x39fc48d8c2f07a2)) (q (w 0x181c3028a6315ee 0xf2416389710c5e 0x7d410389670b6a 0x1f5c455895d04c6) (w 0x8c23a87f30fca 0x16d40fa8d8284c7 0x27c411a85f70196 0x2c042fd896d12ce))) (q (q (w 0x1f5c4558b350c5e 0x1fcc3f38aaf0fca 0x9ec131802308ea 0x10642fb896c8197) (w 0x23413a846f046a 0x123c30a891b101e 0x22ac065897108fa 0x11d43f987e7155e)) (q (w 0xaf2065c27b0046 0x13c06585c30c2e 0xc413d802308ea 0x3a142248d868063) (w 0x24f2027c1e7044a 0x10643448e990e4e 0x2bb413b846f009e 0x123c48d880f011a)))) (q (q (q (w 0xae44b888e108fa 0x1fcc70f8a431156 0x23e401182ad08ea 0x149c4db404f8062) (w 0xea43a883111066 0x22ac30386890702 0x18bc02789750fe6 0x23e415686310b86)) (q (w 0x25c401184750062 0x32e011891b08fa 0x2ff4131c9f91065 0x32c690822f00ee) (w 0x3a6c23e89710c62 0x273435888ab1236 0x231c15684750fe6 0x8c01888f9012a))) (q (q (w 0x24b428b87d88197 0x25c452f896707ce 0x7d41e485990c62 0x22ac046827708e2) (w 0x11d43f987e50fae 0x23e404a88c7055a 0x8c02789750062 0x34d4238404f8196)) (q (w 0x111c4cc422f84ee 0x34d45d0846b03b2 0x215c0aa893c83b3 0x9c412c8d77037e) (w 0x313c317895d03b2 0x8bc048808f0136 0x98c45580950c62 0x8bc03b87ab125a))))))) (q (q (q (q (q (q (w 0x203c24789710c62 0x25446380cb009e 0x11d401888f9055a 0x22ac4e686b10046) (w 0x8bc31840238fe6 0x13e6048de88063 0x1eec272835f0f79 0x252a048c38d0052)) (q (w 0x181424340238046 0x196c272409b8776 0x64a065c38d0052 0x11a431741d98342) (w 0x2dac1038bdd1aa6 0x28441e587e8845f 0x2f7411788e70fce 0x354c1e482070052))) (q (q (w 0x22545b5859500ee 0x32ac233422f812a 0x354c1e488f511ce 0x762131c095112a) (w 0x31ac3fd88e901fe 0x27245088263011a 0xd1440f868f0fce 0x1dc1038029045e)) (q (w 0x25444a8b6b0b2a 0x225410382691a86 0x2a5c64d41d9812a 0x326a117cd53040e) (w 0x31ac47487910a1e 0x354c1e48029045e 0x25444a82070b2a 0x684630422f81ea)))) (q (q (q (w 0x1a3c08c89c9103e 0x1fec23788e7195a 0x8bc2f582970c4e 0x2c0308c2701ea) (w 0x9dc5508e5d000a 0x23c4014812903b2 0x22542ca8a03040e 0x44456a41a1812a)) (q (w 0x76604a824303c6 0x8be53a808d182d 0x32b459081190f09 0x294c014808f11ce) (w 0xa5c3fd80f50f4a 0x9c42ca86ef0bd6 0x25444a82070342 0x207c28e857884c7))) (q (q (w 0x79408d811111d2 0xa2c3fd8ca704c6 0xf2447d85eb052e 0x1bbc10382711aa6) (w 0x294c03b85950f4a 0x79604a88950342 0x444656822f103d 0x81c04a80290236)) (q (w 0x120208dc0f500ee 0x239c3fd822f8e7e 0x46c434808f010a 0xbc40f28657140a) (w 0x280c2e185ab0052 0x16543d28d530792 0x9c413d8a5300ee 0x25444a82070342))))) (q (q (q (q (w 0x23a407f853c8237 0x207c11788e718d6 0x23dc5ee87fb068a 0xb7c653817f0512) (w 0x9ec08d8c551462 0x294c13886ef00ee 0x354c2e183c90342 0x23c401485951406)) (q (w 0x46e04a8895040e 0x32fa0bfc26b1b6d 0xe5430f41a18e92 0x2ecc63041e58cc6) (w 0x155451d422f80fa 0x11dc2c142638aa6 0x6ac41342698aaa 0x20d415c883084d7))) (q (q (w 0x22d2156c6930d2e 0x22ea15ec7f700fa 0x209a163c8c50d2e 0x1a5c49842ad855a) (w 0x1a4c4cd42df9276 0x2b9c3f7858685c3 0x209c0808d7885df 0xcb634b8bd08617)) (q (w 0xa21e5c87b0d81 0xcb44a342ad855a 0xf7e6878506865b 0x112646a869311c5) (w 0x79c73883ed10f1 0xfb615c809503da 0xa41c2838114cd 0xa845bd83a088b3)))) (q (q (q (w 0x1a5c46a44678052 0x1a5c425447b91be 0x1a5c42e448190aa 0xeb41c284979c8e) (w 0x259225dc0291992 0x16f228ec9450d2e 0x29246004521984a 0x14f601480fd02c2)) (q (w 0xda22adc6810ce5 0x125a1b4c377056e 0xdde014834f0692 0x293c3a8853d0559) (w 0x8c1d68197012a 0x15e614a8a930892 0x160e0148db71496 0x360474f84a30d15))) (q (q (w 0x5046d98b1d0082 0xd641f681350386 0x112415d85831942 0x25dc23385e90046) (w 0x254527862b0c5e 0x65c51f83111a9e 0x36dc5258295075a 0x15e453344a38052)) (q (w 0x36dc01484a30c0e 0x119e52584671496 0x138450a86971479 0x170435d80770792) (w 0x8d40fa804104f2 0x111c1b683010eae 0x1ab43ac879d0c1a 0x1b34367868b0e1a)))))) (q (q (q (q (q (w 0x71407e8c0117d2 0xa4c5718595055a 0x179c28783ab03e2 0xddc32886730822) (w 0x11ec15d816102e2 0x36dc1438d97092e 0x119c15c82c70046 0x2a3a0e2c029012a)) (q (w 0x104240810b1bba 0x143c0e28535160a 0xb1c1bb8ae302e2 0xa1c1498023092e) (w 0xae46db8d97012a 0x11ea0e2c02908ce 0x25415c82c70a7a 0xd4415680230052))) (q (q (w 0xeb40cb84670752 0xae416f8029038a 0x125a0e2c02908ce 0xe146db8295051a) (w 0xb7e01481c50702 0x292c22c82270741 0xb7c01481c51b6e 0x10436982ac888f)) (q (w 0xa404a87b5156e 0x1ac4542863d0c86 0xdbc55a87110e1e 0x65c1c3848106ee) (w 0x163c15d82df0976 0x36dc2ca8cf30a3a 0xe1424b8023065a 0x7141c084470572)))) (q (q (q (w 0xae424081530052 0xa40e28387088e 0x293c15c82c6838b 0x7160e28029012a) (w 0xa40e282b908f5 0x294014c1c50892 0x1fd451689bc814b 0x9ac0e941c5832e)) (q (w 0xa4c61a41d38202 0xa24147830684d7 0xb1e01489cc855b 0x1fb216fc0290679) (w 0x153a0d1c1a70346 0x9fa183c15f0842 0x1dac47b427f82b6 0xaec1898b3a865b))) (q (q (w 0xa41cf433d8432 0xe66014839886ef 0x161a1cfc0291335 0xa433244478052) (w 0x116601486668893 0x198a233c0290cc1 0xa430e447b8052 0x125e01486188903)) (q (w 0x1622251c0290c35 0xa41cd44bb8052 0x1386014861e8737 0x264a28ec02914e9) (w 0xa4579453d8052 0x160e01487bc8af3 0x1f722c3c0290fb1 0xa435a45898052))))) (q (q (q (q (w 0x173e01489a88b33 0x1a3a2e8c0290ba1 0xa43f245e98052 0x18560148e1e8bef) (w 0x2c5a30cc0290fcd 0xa43dd461b8052 0x6de01481b68c3b 0x225a05cc0290171)) (q (w 0xa44d6461f8052 0x198601486d48ca7 0x26d2331c02919c1 0xa459446658052) (w 0x1a0601489aa8ccf 0x1d12344c0291c41 0xa44c5468f8052 0x1a4e01489a68d23))) (q (q (w 0x2d622bdc0290af5 0xa42b446978052 0x1ad60148e048ad3 0x285a35dc02916f1) (w 0xa466946c18052 0x1b3e0148b208d9b 0x366a36ac02913c1 0xa45c546ef8052)) (q (w 0x1c9e01488a48de3 0x239ac029136d 0xa45e740018052 0x32601480c88e7f) (w 0x2a8a3a2c0291529 0xa457a47498052 0x1ae601486b88ea3 0x357a3b5c0291975)))) (q (q (q (w 0xa40b247878052 0x1e5e014879682cb 0xdaa3d2c0291115 0xa4485436b8052) (w 0x1e3e014878e8f57 0x2da3ddc0291071 0xa429b40b78052 0x1e5601487948a6f)) (q (w 0x2f921ebc02907ad 0xa42fc47bd8052 0x1b1601486c48bf3 0x2dda263c029098d) (w 0xa43b847c38052 0xcd601483348ee3 0x1e420bbc02902ed 0xa409047918052))) (q (q (w 0x31e01480c68243 0x1ada2f1c0290bc5 0xa45ce46b78052 0x139601484e48fb3) (w 0x28723edc0291449 0xa455e47dd8052 0x1f9e0148a508fcb 0x21fa3f5c0291551)) (q (w 0xa454c47ef8052 0x836014820c8fe7 0x12923fac0291825 0xa45e144a58052) (w 0x203e0148c1e8ff7 0x9720dac0290369 0xa45d5425d8052 0x68601481a09067))))))))) (q (q (q (q (q (q (q (q (w 0x9a20f2c02903c9 0xa417742698052 0xd94123839c8053 0xc4c17a86a506e6) (w 0xbbe3598725062e 0xf7a1b2c9d311bd 0x1b4c4cf81190a6a 0xdd427243df868a)) (q (w 0x23cc2db88ea8da7 0x20e628786768b6f 0x215e14782890019 0x21fe63a87030bd1) (w 0x22d2444c05d19c5 0x2256563888b8d8a 0x9dc45a879d18cd 0x7a444a820f0d8a))) (q (q (w 0x225646180050bf6 0x1043c385571175 0x22e441e8157112a 0x81c1614895915e) (w 0x18642c78de68587 0x226648a8917112f 0x2abc3628dbf0be9 0x145c49f48a58c32)) (q (w 0x17ec45248ab9262 0x17ec11a8899046a 0x231e1d88b44914b 0x11142218e7f0ac9) (w 0x66433e867515d2 0x30412c85a71272 0x41460a85888acb 0x15944b7851b0a26)))) (q (q (q (w 0x6dc25781990a1e 0x254c06083d11272 0x1596163875d1102 0x65c461818117a5) (w 0x3d40b0873f0f4a 0x24e403186850d06 0x2c02e80530aca 0x258c12188dd000a)) (q (w 0x8d42fd8899114a 0x8d43d2456584b2 0x326c6c8458991ba 0x309c28084430c46) (w 0x280c6a9812904ee 0x1640058595040e 0x230a44cc2590482 0x15940b088990b12))) (q (q (w 0x5842c448a591ba 0x229416188c311ba 0xb0e12c82410aca 0x24e22c4c1610f49) (w 0xb0e12c82430586 0x229646786c511a5 0xba4444887f1129 0x10b411a8a3f0622)) (q (w 0x1a1412c824100b2 0x1b14473442d8d06 0x2c3c452842d11d6 0x8d42fd85a703ea) (w 0x159408d800b0586 0x16f2216c2590482 0x31d2311cd430c46 0x24fc45c87030636))))) (q (q (q (q (w 0x60a470c6c50bd2 0x38f443f40ed81da 0x10b445288e1116a 0x7d416182350bf6) (w 0x9042ca8623040e 0x5aa216c56504b2 0x175c5808b63185e 0x18143118267085a)) (q (w 0x9042b285950b4e 0x7fa216c67d04b2 0x27d435bca150d6e 0x143c5958889015a) (w 0x19c42228c5705d2 0x14c00285a70ce6 0x110c33e868500b2 0x99c2b2859519e6))) (q (q (w 0x113434182590482 0x22ea43fc42d16da 0x1e0e45a8d310f06 0x16b42868535023d) (w 0x1304002887f1a6a 0x2c2168b6d0782 0x9641208565040e 0xaec085830090ff)) (q (w 0x222e44588b891d3 0x22942f4870311d2 0x7d4103887f0182 0xb0c2b282350bf6) (w 0x7fa43fc2590482 0x65c28788f98ca6 0x2bb42ea8171142a 0x110c21686850b4e)))) (q (q (q (w 0x9042b2859519e6 0x162445245d584b2 0x375466545898f06 0x2b245a385890a1e) (w 0x32b413d88990baa 0x110c43f8d430b7a 0x165411a85fb19e6 0x1416185650b56)) (q (w 0x964120805300ba 0xf0426086830d0a 0x110e005842d16da 0x162648688e111d5) (w 0x1b1445a842718e9 0x31d444545898b12 0x1c0c2c483a90622 0x99c2c4c8a50bd2))) (q (q (w 0x110c6ed81f5040e 0x165411a85fb085a 0x90402c82c30aca 0x1622216c68504b2) (w 0x17ec2d383a918ae 0x280c34282c3046a 0x16542de826703ea 0x110e12c82410aca)) (q (w 0x11344ea8ac90d6d 0x30cc57f8c2f0c0a 0x162433884450a1e 0x8d42fd82e91112) (w 0x1a0c02c80530586 0x7d45b785bb0cfa 0x110c00585a7161e 0x159450185bd04ce)))))) (q (q (q (q (q (w 0x96412086850b2a 0x110e21685c300ba 0x99c22186730b11 0x170c50185bd03ea) (w 0x904342867d085a 0x165412c82350bf6 0x96412182c30aca 0xb0e28580c084cf)) (q (w 0x1c72216c4a70ea9 0x99c01144438b32 0x3d45188e1684cf 0x311c4f6893e888b) (w 0x209438780eb0d5a 0xdd415d8b0306ce 0x212449888eb1172 0x2e425d40eb91a6))) (q (q (w 0x23ec42c85570e4e 0x238c4af888d129a 0xcd451982168173 0xd5219ac5570a2e) (w 0x23b445d815706ea 0xcd619a88d51046 0x145c4f68a21042d 0x20f442588410576)) (q (w 0x12bc05c8335107e 0x1d7c6fa878e8173 0x14e41888217112a 0x2e406d8df10a1e) (w 0xb2407681b101d6 0x2b1c1038b0f0182 0x1a140118457046a 0x2c302867d0d06)))) (q (q (q (w 0x169c2df805300ba 0x11cc1e4849b08ea 0x18841d08d4500b2 0x11943ce8d1b03ea) (w 0x964120824304ce 0x23543ec884a8173 0x214c332885081d7 0x3ae2f880eb036a)) (q (w 0xb2646e866511b5 0x149c19ac3cb0255 0x230c4a3882f05fe 0xcd417f435592de) (w 0x1994460882d1312 0x141c07080f506aa 0x138c26e80e9032e 0x60c0c08a6301ba))) (q (q (w 0x19944f540dd81da 0xcec06e80eb1272 0x7d405c869f09d6 0x1e741e483a11a36) (w 0x11cc2df84750c42 0x174029805908ca 0x90c1208d45000a 0x8c34286830c0a)) (q (w 0x99c12c82350b4e 0x2db4226839680a7 0x14e12c826700a6 0x60202cc5990f6d) (w 0x291a05ccb9702da 0x171449b40dd8386 0x9ec14684e10bd6 0x374400848f165a))))) (q (q (q (q (w 0x29fc49d85951a32 0x36dc498893f0c32 0xc6c0fa882511d6 0x160c18083110642) (w 0x17a438188b90576 0x3ae4698023127e 0x143c27685050181 0x129c725832b08b2)) (q (w 0xabc4ec86410c8a 0x23ac68e83090596 0x24e4011858f012a 0x160449840ed8792) (w 0x3b418884591696 0x34cc27083f703ea 0x17142ff85fd16ae 0x364449b8cd70b1e))) (q (q (w 0x24e42ca827b19f6 0x18644d98a7f1276 0x17dc4ca86150f7e 0x3b604a8023127e) (w 0xc1468d81d904e1 0x346c6b4418199a2 0x24dc2e28d3303ea 0x3b4668818116d6)) (q (w 0x18644d9893b1272 0x3d40758023127e 0x2b4c07540ed9b6e 0x30427684f10c82) (w 0x2d5c28783c90a16 0x2f7449b858f0e3e 0x26cc49d89390b2a 0x24fc30a87bf0c32)))) (q (q (q (w 0x60618880ed0046 0x24dc0c1c5c51a65 0x31d445c8db71b22 0xc440c081f50446) (w 0x1c0c49d89390b2a 0x24fc30c89b30bd2 0x13820c0c8d30046 0x9ec2478ad70cbe)) (q (w 0xeac1d48931032e 0x8046c988010702 0x20946db8d1901ba 0x31d44f6832111d6) (w 0x24dc57588b90576 0x24e449a81f50306 0x29fc2f487031276 0x8c49f86191366))) (q (q (w 0x36da06ec18111a6 0x16f40f3822d165a 0x60c0ecc9370bd6 0x26cc49d89390b2a) (w 0x8c06e893f0c32 0x13bc1e482c28447 0x1c7c5ab86410a1e 0x36da120c0230b1e)) (q (w 0x762113c22d044e 0xaec11182f70482 0x37418688b901d6 0x26cc3df80ed0302) (w 0x165449f86190c2a 0x234c49d89390046 0x1e940ae86a081bb 0x78c11a86e5016a))))))) (q (q (q (q (q (q (w 0x346c1388ccd03fa 0x165413d8213165a 0x16ac011887311fe 0x3ae4698db703ea) (w 0x2d444f589c51261 0x17a44e4818d030e 0x24ec30c8a7f09c2 0x2fc1d2864c81db)) (q (w 0x18f432084cb05b6 0x1e9437885ef0472 0x170c07584a301da 0x7d400e85bd0b82) (w 0x23fc2ca8c7505fa 0x195c49d893910e6 0x17a438182bb01ba 0x18543df861914fe))) (q (q (w 0x3ae2d588d30046 0x190437c80bf0749 0x12042e984a281db 0x4343a684b68303) (w 0x132c05f810d8f8e 0x18f432086f901da 0x8dc16981810bde 0xaec3d286f10472)) (q (w 0x18543df861914fe 0x3b4265810c830f 0x17bc31e86410df2 0x346447540ed8302) (w 0xc4416583131cee 0x8e411b80ec821b 0x1efc30c8a7f0576 0x2ee0c380bb0c2a)))) (q (q (q (w 0x17745f480291261 0x5c4339868b0a1e 0xeac73b81970ca2 0x24d468c83a90526) (w 0x226a014c59519e6 0x21cc47f88eb0722 0x19f43e140ed9266 0xdbc07680290bf6)) (q (w 0x61c0c680bb06ce 0x195c49c887311fe 0x282c2f486b30576 0x234c30c8a7f058e) (w 0x33cc08683110b56 0x39da05dc0230b2a 0x3b668c83a90702 0x1a941b3823909a1))) (q (q (w 0x3b4475827d071e 0x43405d827b0432 0x21cc47f859519e6 0x1acc15d89391266) (w 0xc4446980230bd2 0xe3c1b340bb9b6e 0x3b413888eb046a 0x3b618888d304f6)) (q (w 0x23ac1c880191135 0x17bc1b3836f0052 0x1b8c3e781fd0df2 0x17ec2ff86a50d56) (w 0x36dc08680ed0946 0x8542de85c30bbe 0xc4405d830103ea 0x23fc2ca85ab01d6))))) (q (q (q (q (w 0x24ec49c893310e6 0x1c0c15d80dd0cae 0xb1c50585e90d66 0x18543df861914fe) (w 0x179a014c8d30046 0x19d405dc411044e 0x276432180dd0ce6 0x1efc15d8029126e)) (q (w 0x3ae01188d30c2a 0x31e42d884f30181 0x302076c0f50b86 0x129c1e484f30a1a) (w 0xee43a7410d81ea 0x1b4406084b7185e 0x143c08685b10b8e 0x36dc66d80ed0ce2))) (q (q (w 0x3ac18882fd017e 0x276432086430996 0x1efc01489370b1e 0x1854381875d1366) (w 0xaec2f482c70c32 0x23fc49a802305e2 0x234c49d89391266 0x1ce4391402981ba)) (q (w 0x24c2075c3770c3e 0x209407580ed915a 0x190c3398311068a 0x234c499887313b2) (w 0x163c04a88eb0cae 0x1392086c9390046 0x186455783771bc6 0x27d433f80508303)))) (q (q (q (w 0x19cc2ad81110266 0x3b41a281c70cf2 0x1dd2088c095032e 0x194c21d84c90ab2) (w 0x1c1c19989311456 0x39dc12286db0d56 0x190c3338db71d7e 0xc4433c86730a1e)) (q (w 0xabc15b81110302 0x17242e38c3b021a 0x24cc43988ff0b86 0x23ac06e86571276) (w 0x163c01488b9012a 0x1efc2cc871d1272 0x43646980230c2a 0x359a088c1e90c25))) (q (q (w 0x91430f83770426 0xd1473b882501da 0x44468e83110686 0x34cc2d881f50042) (w 0x186438e89b3021a 0x8c2d585990b1e 0x234c49c893310e6 0x22e404a88eb01ba)) (q (w 0x268c424410d8052 0x9ec1ba8db71a86 0x19ac469816509ca 0xd140768c0b0b7a) (w 0x4a406e83391cee 0x22e404a88eb0622 0x43449b85950052 0x24dc01488b915d6)))))) (q (q (q (q (q (w 0x2bac45c40ed821a 0x60608689370052 0x143c28087910181 0x34741e480f51936) (w 0x3b40c085c1061a 0xa445c810d126e 0x1a2a014c59501ba 0x1d7416340dd92fe)) (q (w 0x17041e4821701db 0x304011850f0b2a 0x2e9c333410d8052 0xaec5d44181895e) (w 0x60468e8667041a 0x8c25786430ca2 0x61e03b8a908303 0x60405dc0bb0ce5))) (q (q (w 0x4360608029021a 0x6062578c91115d 0x12bc163875d1921 0x766060850f0046) (w 0x15d460384d30e51 0xf3c33382bf0e12 0x217c4608ba90bda 0x17dc542876f1186)) (q (w 0x85c00f8619155e 0x1d740c084af09ee 0x23f40ec8023058e 0x143c01482c70eba) (w 0x3042fb8a851246 0x3fe07f882c8303 0x163c0db83d7105d 0xabc32081d101fe)))) (q (q (q (w 0x12bc27b80f5061e 0xabc48f81370046 0x60404a8345061e 0x1c9447e84f701ea) (w 0x17a4358875d150a 0x12bc28782c70bee 0x16f418880290182 0x8c2ca810d19e2)) (q (w 0x4362448e0c81ff 0x2cbc329861f0aa6 0x17a439281b91456 0x1c940d68302826f) (w 0x182c4d141818bd2 0x6e666d8db6835b 0xaec0c2819701d5 0xba467388bb08a6))) (q (q (w 0x6e442e861305ce 0xf1c0c08be9035a 0x21dc4a089cf104e 0x8c4a188d51292) (w 0x17dc54283110cae 0x3ae1c685e90e4a 0x15443458d431b6d 0x13942bc827b06de)) (q (w 0x14c428780eb02ca 0x19b467883110a5a 0x3fc29a838d097a 0x22840d6883c81d7) (w 0x3f40d68daa8303 0x1bcc1e381810db2 0x15e42ab81818e7e 0x2541a783490fce))))) (q (q (q (q (w 0x44456141b98052 0x2104458830f035a 0x131c3d583c701ea 0x219c40f88ed0e7e) (w 0x6e447888ef11ca 0x19b429685310a1e 0xa407f853501d6 0x32f40d68ca28373)) (q (w 0xf1c2bc834f0692 0x6e446c88d51196 0x19b429685310a1e 0x3ae01480ff01d6) (w 0xd246d581a510b9 0x12f43c286e1069e 0x3fc29a80eb032e 0xebc5de855a81d7))) (q (q (w 0xaec0d941ad8756 0x6b425e41b99162 0x6b629a8531032e 0x34742a085790fcd) (w 0x8c32186510cce 0x259409b88c083b3 0x21f44a78903105a 0x2354752857883c7)) (q (w 0x2134421813683d3 0x272c4098837107a 0x44468e41378aae 0x2cbc30b87168447) (w 0x232c45789210912 0x237c46d8ba7103a 0x10ec2fb87d711ae 0x3ac2113c5790ca6)))) (q (q (q (w 0x8b615d863d0f56 0x248424486110e2d 0x2ea446281d90be6 0x78c11688c3117a) (w 0x10ec2a982270372 0x190c3f386530af2 0x14d4275850f0052 0x2a143eb80ff035a)) (q (w 0x88c30c8aaf0bee 0x3ac05d802301d6 0x1fdc5c7883c8373 0x194c2bc848f0aae) (w 0x76601488c51176 0x78e5c787ab0fd9 0x78c57387ab1061 0xa42bc85570db2))) (q (q (w 0x2ea0f1c2c71416 0x78c4e7863d0c86 0x2a1428781d90576 0x1fe205dc0230bee) (w 0x23540f48ae7171e 0xb1c50580bb11be 0x6b411181b90a1e 0x2ee07f853501d6)) (q (w 0x237c46a8921119d 0x231449088b481d7 0x22ea0dcc1e3035b 0x6e40ecc8270f56) (w 0x21720dcc02901d6 0xe041c28387035e 0x6be0dc81970756 0x12f407581d90051)))))))) (q (q (q (q (q (q (w 0xaa405641b98a1e 0x1e9403b823504f2 0x1b40b087dd0302 0xcdc6598557026e) (w 0x8c329857908ea 0x3ac0dc81ad0052 0xf1c18681af097a 0x33c43348aff152e)) (q (w 0x170463585a50bbe 0x14d429680bb0b7a 0x165428780ff0a62 0x2ee15d8582815b) (w 0x15e207fc19f10a5 0x155c45c4137833e 0xeec29f4181907a 0x6be49088c4835b))) (q (q (w 0x60441e850f026d 0x3b43ab41379176 0x6060238da681db 0x98c34e815f0322) (w 0x42456b857907ee 0x1dbc35880ed020a 0x4fc05541b9858e 0x14cc2b88040827f)) (q (w 0x69440d8be91172 0xb1c2bc875d0ede 0x4dc28788bf0aa2 0x6b430641d99176) (w 0xe841d6825f17b2 0x1cd432185c30d16 0xe1c1d583110b9e 0x4dc45881e38a1e)))) (q (q (q (w 0x1e7c06042239192 0x132433383db0b1a 0x1b5c35587370e66 0x230445a839d06e6) (w 0x23144dc87130c2e 0x22bc459885f117a 0x1d742cc877f0e3a 0x22ec2bc843b058e)) (q (w 0xcac19283ff0a1e 0xe72113c8c90cb6 0x12240868733059a 0x1b040b088b8845b) (w 0x2662120c23706e6 0x3d40608a010136 0x1cfc45a86d100ee 0x157423c83f713be))) (q (q (w 0x1b6c35587770e66 0x8b446288c30482 0x384192832b0c8a 0x217c45e845908ce) (w 0x4dc0b788bf1166 0x1f4c38e88c9115e 0xe34163875d0d62 0x26742bc843b08ea)) (q (w 0x6ac2cc877f0a1e 0x2e240b2409b9176 0x32c32d873306e6 0x199a065c6450c8e) (w 0x174426485ab1752 0x1b5c355879b0e66 0x143c459885f117a 0x8b630785990fa6))))) (q (q (q (q (w 0x8b41b98ab90739 0x173c192832b044e 0x26c2e183ff0196 0x26742bc84750876) (w 0x1c743bf82230356 0x217c45e88c90b32 0x22bc45d850f1166 0x69445d409b83b2)) (q (w 0x67c45d41d99036 0x89e0d488ba8447 0xe1c1d58e9917b1 0x89c3fb8adf1162) (w 0x65c0ec8223107a 0x88e221839883b3 0x8ba113c2991cd1 0x12e2116c6cb0fc2))) (q (q (w 0x3ca120c5c30bae 0x3a94340424380de 0x312c6db425991aa 0x3e62f080f884cf) (w 0x25da14cc49f0c65 0x23442e742a99822 0x3d42c182bb11c6 0xbc40f683570292)) (q (w 0x1d5c04c42af83ce 0x1c0443d875d0fa6 0xcfc62681d31b52 0xbc40208197055e) (w 0x74e30382a88133 0x2660cb88790131 0x268c0d8849d17c1 0x7bc0f68655078e)))) (q (q (q (w 0x6c60cb88790c0e 0xaa647d8a9d10b1 0x139c157c9a313e9 0x181c04c81d30362) (w 0xaba04cc19710f2 0x190c0cb88790c0e 0x1a2a04cc1d30132 0xe2c208840d0dea)) (q (w 0x7b455686071346 0xf1c20886f483a7 0x7bc4bf84df0a76 0x18ac2e18734855f) (w 0xaa4157868b04b6 0x2642878aad03a6 0x65c43c860703da 0xaa61c589f48133))) (q (q (w 0xaa204cc0990045 0x18d42d642a9870a 0xb0e14e89e4855f 0x3a744418ae113e9) (w 0x7b43458aad09ce 0x15844fa42cd832e 0x25dc40c81b1059a 0x6c630382c319ea)) (q (w 0x65c04c82a910f2 0x107c0f985f88133 0x8d43ca86df01da 0x23bc43386a511ea) (w 0xc5428b8265084e 0x19ec0d5810b063e 0x2b2c436806b053a 0x181c12289f513ca)))))) (q (q (q (q (w 0x26451a81b10082 0xaa4178819710f2 0x26415c89f48133 0x15fc2f082988363) (w 0x6c44f281f38c0e 0x2c420d8c0990572 0x1a2c32786691822 0x306446342458c0e)) (q (w 0x234c3b888da8533 0x10410682bb11ba 0x11d422b82f10532 0x27fc1458dba841b) (w 0x834153429983ce 0x165412280db0532 0xbc434586430c9e 0x8361c586070046))) (q (q (w 0x8340f780f917d1 0x2d6c03e880281f3 0x2844498894703e6 0x36c2a886190d02) (w 0x8340d880f908ea 0x15e43ac830a81f3 0x30bc29c80410bee 0x15442b180f90a1e)) (q (w 0x6c40f782f1041a 0x2d920e9c1d301f3 0x7bc5f441f38c6a 0x7ce303859503e6) (w 0x682106c0f50e7d 0x2374467869508ea 0xbc410688cb0f5e 0xc6c2c142459702)))) (q (q (q (w 0x91446988eb0576 0x1f52122c50701ea 0x1a5423a88d50ad6 0x178a153c8cb0f5e) (w 0xbc425782a70576 0x3e432183ed0362 0x181c1c581f30d16 0x145c3ea42a789d6)) (q (w 0xc6c34a84751262 0xfb40d882a711d6 0xe2c0f9868b0c86 0xf2412242a78c0e) (w 0xbc415380410a0a 0x190c0e983ed0362 0x3e40f6865509b6 0x181c1c581f30d16))) (w 0x48b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9150666050926625734753),(1,14794586003383372562438),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(17,114),(20,1966170),(24,72845455409661261185933454),(32,14362787926),(39,932353986329436299),(40,8117414157133615890578),(41,1941675),(44,369),(49,8486470661086043586694),(51,58337054090517623562469515),(65,1035928528602734689),(72,2398342472750273396758),(74,1581239),(76,1117025210349314081),(77,9150562441745373487158),(79,83568924221463),(80,66498631664601462463430801),(82,287),(83,62871263855890825760309384),(86,136905305563302),(91,29233222134314316329596799643072931738253458063370),(92,8117414157133615825034),(93,517946396499173398),(96,1753174),(97,2028471242300489109506482273075206),(98,916177787583101432530488442964),(99,126450817302566),(100,1117019163707097185),(101,1349354355768604039291341017475397753363513376),(104,856711332602670283501880361034),(108,116010826260627),(109,136905372663886),(110,9003074082841210527932),(112,1116998272919207993),(117,1080977166172635168),(118,517963990832963606),(119,16174686353),(120,12953460881),(121,544757697290793403921059741836),(124,1121528809977520183),(127,85769021300769),(134,18777373921608059924054163248659177506),(135,56825306493165181198278796),(136,1121528264047124661),(141,15503646784),(144,6789226010846232313882),(147,203417369329699),(148,127008761110697),(155,119309226704950),(159,537328847096122236276697055372),(161,125906967076897),(165,4381495708741934918596408827347078),(177,9187564034978701901902),(178,35737886392352),(179,1825580289944514897476308764278790),(180,869290946961055897),(181,8560329705974331482318),(184,136903694753973),(185,891425031574052344718489354278),(187,1745010702),(191,11879637135),(192,104576326557677773400432651),(193,108203325485551235583762470),(195,113812741693455),(196,113811735830663),(199,157232310468630),(200,157232310468622),(201,157232310435854),(202,157231907782670),(204,103367400792108542871592982),(205,14362001441),(208,481935193277063238),(209,83572547919905),(214,136354006147224),(215,72542264228618128427761696),(216,132502761431073),(217,1035933475196633138),(218,436899197003243549),(219,4243215057748501389391),(220,164715775270654772721044123433514182131744),(226,788225052746711073),(227,1121496924475826326),(231,75264118800224598531629260),(233,1085486818819022903),(234,94018043199622),(235,828762946549137542),(236,12214255649),(239,14905419600110310195234),(240,127008761233591),(241,614084758412383631644069666870),(242,7627097171416228316218063256559649),(244,85767813021728),(249,1085494518621773981),(253,1324087979945549830),(254,1324114368224616454),(255,927820694518628384),(257,2271899778879121177442568313651206),(260,10469220379),(261,69823804979453883109982342),(262,83019235287072),(263,1035927981128999046),(264,1035927981531652230),(267,12618090910408166268998),(269,117269494288329120636485649),(271,1612345298024603689),(273,35738154893360),(275,869298093786603665),(278,124829560836968210466340881),(279,827030392408698227366784401425),(280,128102769434758),(281,75264524574524632911257745),(285,19949416044135956002979846),(286,1342130966025822218),(288,7464543298711831151550780046180406),(289,4462655061344409536269463927890072),(290,72846303806752516907884599),(295,16617317561419301641822431885672923142),(298,114363102273707),(300,85767276150816),(302,11053765907194342212206368626506904425254982271008),(304,616566985941785177053134708909),(305,117269494288334069109948482),(307,136355616964781),(308,12986944727089064566861),(309,9187347839653445312657),(310,69823804979453882640195722),(313,96768433111182),(319,104584702257691367991533587),(322,277328793864097631546246447120),(332,75264524664630714949877933),(335,869298093518168209),(341,100948589850123809736286222),(342,58035080966602086868066337),(343,8892393611801749258441),(344,1115127105272572548936901141727482351823437830),(348,16712081601),(350,927841588460568591),(352,2332724718724998253256490438705158),(355,428),(356,1035891140911906854),(362,15089733922307694616582),(364,594273483849859435073114472474),(366,126034796609696959604080660),(367,62129386946608),(368,12987052816778656350240),(370,113813212414094),(374,75264524642109967228846253),(375,589433529093262897542433812401564720250903),(385,11806780984070918045728),(387,1558295504352829451),(398,157240632016918),(403,1585329197751664657),(406,886437612163876186140134916160),(407,13208620921142909927527),(408,96216798019623),(411,8855365002463449587776),(413,75264524628593120563003584),(414,52174531574135881825911143057186021425),(416,109412029908202684592807978),(425,8523229028602338467990),(429,105563586043937),(433,75264635367604908268863694),(434,1080969474155085885),(436,11585073224685896048666),(437,145657469730896578290034604044681839067154),(443,1441187618644951072),(445,247606446115881701997610811420),(461,1441187618913452064),(463,1585320401054597152),(464,16175136961),(465,1121523865061171369),(472,8486475167988299972808),(475,74962293182703809685225672),(479,118210990121095),(481,9150670554527931424966),(489,1121523315976626377),(492,12027664488512367419398),(493,846849518089030855946956030024),(494,62871780292669494613074056),(495,136903627563161),(496,1121523315976560841),(497,1121523315238314134),(500,118211392749703),(501,72846304045475188767637681),(503,33853944681719847509622818),(505,96768768434215),(512,136128400686889749762659555718424179056646),(514,13208337187768711700553),(516,1049465170840576134),(519,576949579437753854169768378502),(521,564567458592767445992035500180),(522,36574249208860685067837495),(523,65289669010057027776749704),(531,9150512907648506642489),(532,3813882065300745560858799776979029577131638818),(534,12766097217358364532795),(542,1630361895557537869),(543,14351864159359312551942),(546,8523359630242349793303),(547,1585320401323098144),(548,1693419988130136120),(552,8892375604000712237256),(556,1693419987324829752),(559,113812742430862),(560,1504246261309063238),(561,1504246261309063182),(562,114363102224523),(573,1693419988130267192),(577,869290946692620441),(579,9150670557827942711496),(582,67133275189388981916361330632406958114),(587,1657386792527921232),(594,3568255355679117545971117879083974603999223814),(603,12470404365078758055954),(605,1585320401323032608),(606,12886147105),(611,247617327665806401165731299357),(616,14351864157160289263626),(618,1932087675817869326),(619,75264524642109967430238414),(624,1657386792259289136),(626,35738154893344),(628,2951834876848168452110),(634,12618036865563303231567),(635,1540279456911474710),(636,1540279456911376406),(637,1540340479806816278),(638,8412692696942356586638),(652,12618009843414642122777),(654,2147663886),(656,8560329705972183736494),(661,2434136767347830231678982132613144),(667,36574175408367542557081632),(668,1121521666105114777),(670,2398328957551801188366),(676,1558296054712647754),(677,2028466290842674116885172300431375),(678,1558296054712582170),(679,1558295504352788506),(684,123314123386407213708361757),(691,136904701575337),(692,3579078226250094272541),(693,136353803870266),(694,12987052816778052313120),(695,1288082823701569558),(697,57491443542417847953778846112267059206),(698,1558304301049856011),(699,12322888959833724805134),(700,53332488683552),(701,43432856993809),(705,30790016974870),(706,1932092074401251350),(707,48384350666807),(709,36574175444400737622622240),(712,194620672491619),(713,224308023345251),(714,227),(715,111834013960417611940257874),(716,413),(726,118761685942470),(731,896338109278166472930401714218),(743,66528238829624),(744,931039717331005828323848421448),(748,1085494517279621265),(749,1085494517749383337),(753,63779392602162),(754,1085481872895901865),(756,432),(758,111829881547431942942285874),(763,420),(764,58830449360938),(768,32947139713123221101887532),(769,199018785882147),(772,9187564032779745624237),(778,416),(780,424),(781,32438948806682),(782,2147696662),(785,8892398123648451731622),(786,127005942538390),(790,118761685377159),(805,1639371844329496620),(806,1675405039931916340),(809,53332220182560),(810,136355885252788),(814,104878779481598909382877239),(816,7626485626920758319577906935300162),(817,481935193277063182),(818,517972787932479526),(819,63779392733266),(829,1085497266461343889),(832,53332488618016),(836,32989308665882),(838,66496823744058005826723980),(839,409871001766641678),(840,35738154827808),(841,436899197002973213),(843,3579082731498989117472),(844,96722588789153246367678496),(845,126458401448087),(846,14351864145614343323654),(847,8486466158039661658246),(848,14499438098204019736582),(849,8486466157489234174016),(850,14315123789751604543522),(851,14942159955973048975366),(852,15089733908562725388294),(853,15089887040847405711394),(854,3449143),(855,34155991687204313848217632),(856,3514655),(857,3547451),(858,206716307021912),(860,927820692035207190),(861,436899196801646618),(862,864776896872423488),(863,118477903405421912725274630),(864,32989308600346),(865,3514649),(867,75264192533143952200892568),(868,14942272563556993163270),(869,3383583),(870,11806208971389213605905),(871,43432856961041),(872,12618392664777339625542),(873,292766415130460189),(874,53332421566489),(875,14499591230488700059682),(877,14794739135668052885538),(878,14499591248083033849922),(880,106114483224721),(881,3186983),(884,1751932143837470730),(885,32040223802813787805122570),(887,113648177709826064551198776),(888,517946946456313882),(890,132506722214096),(891,3187015),(892,112443752355270242096021554),(893,544988887400448032),(894,968374536809668746),(895,12987016787981905428497),(897,3547447),(898,2028399433919380983149711151349784),(901,11843327642267988451354),(902,3416379),(905,12987016787981637378080),(907,59485062437019639940397353020015870024),(908,247606446115877198397983440924),(909,1035908187906162790),(911,544997684231733304),(912,936862535235256395),(914,3547457),(916,2028448957264014187361744988487686),(917,14647165200672710262850),(918,3285353),(919,3318099),(920,14942313105852063088706),(921,15052993570294320398402),(922,66527433523256),(924,123616834470152191827386402),(925,12618009843415447429145),(926,30225285546889652440727562),(927,50031738748950),(928,277330306866150144393750085666),(929,59822521210098784730594229708680224808),(930,4685689757393953241241532473016346),(931,3514703),(932,96723215973969593341706272),(936,50583642456090),(938,12765628834200420999227),(939,12618090910408166268950),(940,3449175),(941,104579684274942151886290970),(942,3514711),(944,113809252556943),(945,1085492868750647441),(947,1441257444344545336),(948,1292583126337929242),(949,12986944727088460570656),(950,123314123386405015691821122),(951,3514715),(954,247616118703174372530829410332),(956,8855405529915917942896),(958,702641815480746012),(960,14564319433),(962,10201727009),(963,517964540790104090),(964,80273610948714),(965,34458149440711615975153682),(968,48384350666774),(969,75264524592565423122784444),(970,463919145969901590),(971,1441187618846343197),(972,893896075285153764909821575240),(975,9150666051479267893455),(977,3416427),(978,517946396431958042),(979,108208048162776981355307078),(980,3408064),(981,409860005374984217),(983,1116998272918437945),(986,1288077325875019802),(988,63228361498675),(989,11806208973589243494429),(990,50029926785038),(991,3416435),(992,16107044891),(996,53330676514872),(1000,64685206127272410331078795),(1003,3449191),(1005,1116992773347344434),(1006,50031738748942),(1007,508960090381549647),(1009,58337312398983898271449121),(1010,864724117025456150),(1011,100065759461408),(1012,1504246261309030414),(1013,96723216019022085041291296),(1015,927794305971216410),(1017,53332488609809),(1018,1010189298781438891347935494169),(1021,963818704137879574),(1023,11437814554856864014374),(1028,113262583201825),(1030,117570803266390011985125382),(1031,50032745381907),(1032,105560230600737),(1035,1035933474257379361),(1036,1117025214175510701),(1044,12885770273),(1049,544988887064903712),(1052,1121530463204606041),(1053,931005871798895162593184219232),(1067,8412526042863006523531),(1069,116009685147786),(1070,98967590600800),(1072,819735405792378934),(1074,80273610948666),(1076,864771402066083904),(1079,103916131229862),(1080,963869287847886934),(1082,80273610948698),(1084,132504104575136),(1085,3383607),(1091,132505983885488),(1095,284752808613717738307371589657),(1096,972895730905047175),(1097,1639371844329545772),(1099,517973337956999210),(1102,2028436574841048498591740620718112),(1104,819754099772031030),(1105,6491138615640113003696900110884896),(1107,1085463728873414798),(1108,1085463729074946190),(1109,136345482371159),(1115,1819512526527094794),(1128,117655865073722),(1140,11437499287489785290790),(1148,927820693981757472),(1154,1035949424760234190),(1156,8892371089403418108049),(1168,508960090113040416),(1169,24832032869),(1171,869290946692645017),(1173,702645112874147868),(1175,12885639201),(1211,132506990485680),(1212,12322934001327489499206),(1213,65289410557456870878118033),(1215,125359158403281),(1216,12953428128),(1217,2629919),(1218,1121528812863414441),(1219,1117019159009239136),(1222,11806461178465904492561),(1223,1288079525166710806),(1224,10552654568846659166230),(1226,3449209),(1227,6443196443),(1228,1026940026482163865),(1232,15435874331),(1233,1099008064873668765),(1234,3088695),(1239,12766074746088867758106),(1241,3481959),(1245,9187577558973267247304),(1246,10470228001),(1247,1121528264047395029),(1248,126454038577185),(1249,8412692695292820635790),(1250,1080977166776877137),(1251,1026937277300465809),(1252,3547423),(1255,126451555524704),(1256,86441775180671684853588023),(1259,103371053648268698405306390),(1260,13651113095330674720818),(1261,74961887183172657987985472),(1262,1288079525166710798),(1263,10551974509357860085774),(1265,100065759412247),(1266,12886081569),(1267,16443400338),(1268,1020099166546597742856454406176),(1270,11437526296992653131814),(1271,136903359135890),(1272,8486322025807343861928),(1273,15369502753),(1274,12886179873),(1275,132506990485649),(1276,1288082823433101326),(1277,2629947),(1278,725165861937872960),(1279,1121528814205984944),(1280,8523422700980246069390),(1281,1044962122311065775),(1283,1121523864993988761),(1284,65289927079803932852248712),(1285,3514721),(1286,2892097),(1287,537328847096122237376208683148),(1288,3481935),(1289,8412584594056007590023),(1290,131955220938833),(1292,7084342435913606955041),(1293,136904567341239),(1295,80273610948704),(1296,2810167),(1297,3210102802479558344718),(1299,2547999),(1300,247614002861602096447494873094),(1302,869290946961080477),(1303,106114617548960),(1304,1040432131183337622),(1306,1116998272918749241),(1307,106114214789273),(1308,824241204979908742),(1309,14315123807345938333762),(1311,1085473625686343855),(1312,11879686289),(1313,3416411),(1314,12953460909),(1315,869295894897623185),(1318,13825064987),(1321,1040432130981970062),(1322,8117288054694178029595),(1323,157240632016910),(1324,1035913683047817277),(1326,7084207325725359611937),(1327,13208413754460270542886),(1328,13208413748962376736809),(1330,10403070095),(1333,118211795427475),(1334,9150670557827942449320),(1335,16443138194),(1336,1035913683047768091),(1337,126454307012635),(1339,16711983288),(1340,455612715245090992391564951686),(1341,132505715417264),(1342,13826089103),(1345,131955691233424),(1346,3449203),(1347,127005875323022),(1348,113812742193290),(1349,132502963200105),(1350,7084382987553988771984),(1357,869298093920813089),(1359,1116998267818156087),(1360,96218408665226),(1362,932356186829086859),(1363,1085492868750647503),(1365,111830102944390724457275474),(1367,3481963),(1368,103915594293390),(1369,500915750973232424705161973518060919259202),(1370,11585073225236054728730),(1373,289708194589033360018655952924),(1375,1080959577744744497),(1376,101167351906355),(1378,8486470663288824971398),(1380,8117432186925086769185),(1381,136352327729185),(1382,1080969475833340048),(1383,9150666030035837517881),(1384,564565645203929936007949082760),(1387,544988887132012576),(1388,1288108115019358233),(1389,1035933475129811008),(1393,106115019964449),(1394,106115020226720),(1395,12987016787981636993041),(1397,15503646887),(1399,846820506821127387566534443087),(1400,1040449725382910156),(1403,114363102494918),(1404,2028466290842674116885172300431366),(1405,7505387856700126030729720984199195),(1406,8486497688185728516296),(1407,109412682498185),(1408,1121528813870252208),(1410,869298094524833945),(1411,2028466291749516060052333485178886),(1412,132502963167313),(1413,1288061931168702486),(1414,12765849513881301016634),(1417,8296332496021207130562548075782162),(1418,1040449725517127830),(1420,8486322025257252274310),(1421,1504253408134668358),(1422,3209985700644520198170),(1423,9150404801458388541468),(1425,1080917242319331386),(1426,13577312604388730871887),(1427,1085494518957400233),(1430,96768768704678),(1432,106115221397657),(1433,96218610008097),(1434,1121528812326477993),(1435,12765628834750780792858),(1438,1085463728604979342),(1439,1121530462130856089),(1440,932356186828890247),(1441,112443752355270242096283730),(1444,544971292731113504),(1446,8486466149785069420558),(1447,11806461196059701379097),(1448,1288077325875019790),(1449,16617114724944771795730637837180223498),(1450,106114214731921),(1451,13208413754460270772294),(1455,3288653839),(1456,7969808679346279465096),(1457,1121530463808970968),(1459,1080992019110232231),(1460,1558296054712582203),(1461,1040432681274704047),(1463,1044962122311000233),(1464,106115020095641),(1465,106115020071065),(1466,1396163716999209010),(1470,1277979),(1471,100949475365906288218857546),(1472,1040450275608510671),(1473,7600923335263932358715),(1474,1288072926284955665),(1475,864774697379110967),(1478,28723388481),(1480,12214255643),(1482,7121294492848293650486),(1484,11409866894),(1488,1049465169229701254),(1489,103367400792108542938767439),(1490,1121528813870227632),(1491,126451555524666),(1492,1035927977571672118),(1494,13892706443),(1495,614091105974070521880817033358),(1496,972895730301067417),(1498,932357286340444298),(1499,199017712181283),(1500,1558295504352788539),(1501,1666466560019808338),(1503,12765664862997775466555),(1504,12766061192959392145467),(1506,13893034119),(1507,100617059221639),(1508,136903627759817),(1509,106394327428013047157358624),(1510,2068998919981883390543564107759622),(1514,13892722831),(1515,901329760518984575619112189995),(1517,123615579938415747535069194),(1521,1085473625686147217),(1523,864770300876505137),(1524,125359158263965),(1525,75264524642111064458494120),(1526,8006855301971831169081),(1527,122105197364106410166902818),(1528,1085473623807074449),(1529,69823399137573463825432678),(1531,869298093920854161),(1532,96218677100583),(1533,8412584596254762442891),(1534,1085473625417654417),(1535,1085473625417687185),(1537,118207567044679),(1538,104577839258251313914986555),(1539,1630361895557636173),(1541,127008761258150),(1542,1040450275608019079),(1543,963203791195364248659031146513),(1544,16174686381),(1549,127008090284233),(1550,118761684885527),(1552,13651113095329265180691),(1556,136905572950073),(1557,1540294300318351379),(1559,1121521666105204940),(1563,9187564043225576104141),(1565,136904768413877),(1567,69519876230419213707763783),(1568,911193692718559914615343013959),(1569,1044962122311327951),(1572,972895730300936330),(1577,10551947485560669921312),(1578,1040432681274695830),(1581,113812742193227),(1582,13355924648406880313355),(1583,14564352146),(1584,1288072926284922897),(1585,1040449725315375251),(1586,788210208669253766),(1588,66496823744058005491163275),(1589,1040455773166624934),(1591,111829918476942290041921591),(1594,11437499272096421175334),(1595,125908511481958),(1599,1121528813870399654),(1602,108208048433055081740124230),(1603,69521130766659259036942470),(1604,1035947225669755014),(1608,1540279456911474743),(1609,7674710322558048206881),(1611,12322934001327489499150),(1613,1121515066753458342),(1614,8412584591307564245127),(1616,8412526042313250930856),(1617,98967590600762),(1618,1040449175492542598),(1619,864790096045736000),(1626,968375087236817043),(1627,116010759012502),(1628,1116976276981891161),(1630,85768148836410),(1631,12322906976431257542726),(1633,435806883542358030672054009992),(1634,2028466291749516073564784185065478),(1635,127008962691278),(1644,12987016787981905813536),(1645,12416573609),(1650,1896078671618916402),(1651,1121526065158389941),(1652,100949475383920686996774982),(1654,1288061931168702478),(1657,1121523315976298665),(1660,936862535503962257),(1661,100617193644201),(1663,117657945956491),(1664,118761685573767),(1667,1121528813870317781),(1668,193138594659002634868287946758),(1670,1121528813870252205),(1672,972895727415115923),(1673,8597218685024632193230),(1674,117657945587801),(1676,106115221545133),(1678,101167352152230),(1679,792729752825061391),(1680,128104850071694),(1681,1819518574713471015),(1683,8855364996965891448886),(1685,544988887400505424),(1686,14832722075),(1689,13208386729564038815782),(1692,1000289707918863523600560095266),(1697,130303940485286),(1698,15906463915),(1700,1035926881885814886),(1702,8486470661086043488339),(1703,16175112368),(1705,1040455772025577647),(1707,75264635363083714307678375),(1717,828762948898177171),(1719,127558852468911),(1721,8412526041763293757582),(1722,8412584591307564245134),(1725,34759827313132582266470429),(1726,13355924648408021327914),(1728,1117027412192166038),(1729,1085481871218172070),(1730,1121523315305357481),(1731,62871780364736984255660168),(1736,74962256293718160435437736),(1737,1026919682631073959),(1740,108203325485551235583762502),(1742,123615100178949695544115210),(1743,15827824379233628250182),(1747,12765664862997775466522),(1748,11437499272096421175318),(1749,810742502202212376),(1750,98967590600810),(1752,927840490828922958),(1753,10469466139),(1755,174),(1757,75264524642109965081100456),(1760,113256879095883),(1762,16711983320),(1763,869298093920878737),(1772,1324114368224616471),(1776,252569993078367505851036745734),(1778,12618469225971206258775),(1780,932341891634380939),(1781,8523413693231168536719),(1784,1121530463808970936),(1785,65288783476248604570755222),(1788,12765583798204147130397),(1796,792729752825872427),(1802,1121528813870317752),(1803,117659958722583),(1805,10884029392041627942946),(1811,66498483964537087903039633),(1813,584374197137547170308611612812),(1819,113643491624268673533354039),(1820,8154420235271450837128),(1821,13208332681419566997542),(1823,74960116241692341310070841),(1824,810742502202245148),(1825,103915124400186),(1827,1080962878159519856),(1828,111829881506892948957519927),(1830,7748497284557959864409),(1835,1121528813870252237),(1838,1026919682966642856),(1839,85768417001505),(1841,132504104140906),(1842,106110926061674),(1843,85771571437601),(1844,869298093987930257),(1845,708160039082574618359302152209),(1846,10470162465),(1848,132504104665261),(1852,85772108308513),(1853,16643981339),(1855,136903694672053),(1856,810742502202146832),(1857,103916198355110),(1858,1121502421430018193),(1861,869295894763380881),(1865,869298643206905946),(1868,106114483200145),(1871,1040450275608486038),(1874,10469744698),(1875,66498041368780108440174737),(1876,8892371093253386789040),(1877,7600743167640612773912),(1887,101167352111273),(1889,1414163272303001629)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387273 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x314a106c20d0a0d 0x10463787c51392 0x91449f88e3041a 0x1a2c321865509b6) (w 0x6c40f682f103e6 0x74c07c838b0c0e 0x3e601180f904ce 0x19541e388870d15)) (q (w 0x181c4bb81ef03da 0x238c6bd885883a7 0xaec6d98b1c83e7 0x23544688568841b) (w 0xbc4020883f11a6 0x1040f9820d048b 0x13640e941f385e2 0x7cc6c085070d16))) (q (q (w 0xc441ac8141026a 0xa6c43c80231ce2 0x7b417882b9070a 0x3e40d8860703ce) (w 0x36cc085861c826b 0x211436988ce8283 0xdd438541d391ce 0x23d446e81570f76)) (q (w 0x9620f6c93910a6 0x5920f9c62f08ea 0x232c3d781f304f6 0x3e40d8860705e2) (w 0x2d7c33141f3826a 0x1c0c1ba8c751092 0x17a4272816503a6 0x210434988ec841b)))) (q (q (q (w 0x6d44a6425991d6 0x83418d8b1f127e 0x3e40d882f104b2 0x8360f98023026a) (w 0x99413681410081 0x1c62ca82f100e2 0x295a0a0c23f1bd1 0x2ad403b87110d62)) (q (w 0x504038836f1562 0x19ec2498db31b6e 0x20643178475041a 0x6c430381f31822) (w 0x7b2038c02301f2 0x3e40d88071153e 0x1bc2038c023026a 0x23d446e815706ea))) (q (q (w 0x4d407c893910a6 0x35f442441418046 0xd9c2db858f06ea 0x1e943598aaf14e2) (w 0xaec22b85e90c32 0x36c33480dc8363 0x27c413082350362 0x4d407c81ef03ce)) (q (w 0x8c2ca80710532 0x18ac317814105e2 0x1c66088db70c0e 0x1f2c3d087430df1) (w 0xc4c18b86db0d56 0x11d40da88d481bb 0x20fc4698c110c5e 0x3e430380711196))))) (q (q (q (q (w 0x28d41814071826a 0xbf46ec82fa81f3 0x50640b8944826b 0x6c630284930c5d) (w 0x6d645787dd1171 0x2fa20f6cae313c9 0x27d434181f113ee 0x7b40cb868717c6)) (q (w 0xa7403580b283e7 0x3c15185e4841b 0x1d8c01c81f3041a 0x27944f984bd17d2) (w 0x3a11fc561032e 0x9662098347069a 0x33c12c85a50741 0x1e1403980e302f6))) (q (q (w 0xe1c0ec809917e2 0x158c11f80950572 0x213a11fc00b032e 0x29a130c943033e) (w 0xa943b183c70072 0x99620a8022814f 0x21640898847107e 0x39412c42678572)) (q (w 0x1d4053884904ce 0x221a133c00b0aa2 0x994122426d854a 0x253412c81130336) (w 0x29c0cf80e51262 0x9842a889bd04ce 0x65c736826d00ea 0x76415c80990016)))) (q (q (q (w 0x39611f89f5012a 0x8fe5098033029d 0x9161a3834d0019 0x67c3be4259875e) (w 0x9c6614265943e 0x99401980a71c72 0x2644de825900ea 0xae4152826d03b2)) (q (w 0x27d47368261012a 0x36da03ac0e5032e 0x6a400840a79b8e 0xa841d34011943e) (w 0x39c0088a130012 0x5b4053807302f6 0xe1c2b180e5032e 0x76415c809900ea))) (q (q (w 0x9141d54073812a 0x1d41c3819700e6 0x2540ec82b90132 0xe1c54d8db680e7) (w 0x1ce03980750133 0x20244bd85331699 0x1dc52e808b004e 0x324c058817900ca)) (q (w 0x1d407281970bb2 0x6ac4f284bd0072 0x2172045c9e501de 0xe410682a303e6) (w 0x287a0b6c19700ea 0x5e40328147004e 0x65c0b68c930162 0x1d8c04584bd0072)))))) (q (q (q (q (q (w 0x158c07283c713ca 0x22e03980750ac2 0xf1c04580ef14f5 0x158c2b0807313ca) (w 0xe840a1407380ea 0x1ce03985a51286 0x6a41c380a7100d 0x1d60cb894304c2)) (q (w 0x2172045c5170e3d 0x11d432940a78702 0x22ec28781d901cb 0x2e8c255877481df) (w 0x22cc45e88c115de 0x11e4462859509ae 0x5bc287845708fa 0x14e421d88bb026e))) (q (q (w 0x50e45f8c2f0082 0x228418886511be1 0x9ec2908b6f06ee 0x34342eb88b10b2a) (w 0x1c7407782b91602 0x2bda0b6c1d90b32 0x3bc0b680291bca 0x22d445f8c2f0082)) (q (w 0x194c2fb87590286 0x76428788bb0af2 0x10436a88ba8287 0x22fc29c881b185e) (w 0x12ac269866682db 0x7ce1ff840482f3 0x5b45d481790eea 0x30bc02081431182)))) (q (q (q (w 0x5bc45f88b3117a 0x194c2bc843b026e 0x1f5c45d850f03b2 0x12bc1ed41438bee) (w 0x22d4578804102db 0x1e642e8420d8b56 0x83212cc4d30992 0x9643ba8a3b0dee)) (q (w 0x1d6421d8af10082 0x17dc32980ef132a 0x22f42d5850f0af2 0x4dc0b781d91166) (w 0x232430788b51176 0x98c37b816c841b 0x22cc45e80411172 0x12242fb87590af2))) (q (q (w 0x231428781d90ca6 0x16543cf42599176 0x22d42d5814304b2 0x10410b88b884b3) (w 0x1d6410683f715e2 0x194c077814304b2 0x76428788b50bee 0x640fd420d9176)) (q (w 0xf240da85cd0cca 0x2ea446183c30e2e 0x22d410686e31182 0x11fc245821b118a) (w 0x206c3fb86d5091e 0x22f40f181bf0382 0x3bc32981371166 0x15e42aa85530aa2))))) (q (q (q (q (w 0x50c46485f70fae 0x76428788b91176 0x7060dc86d081df 0x9341ff80cb1575) (w 0x2d3c39a85cf043a 0x266440d80e10e92 0x3bc45881c10082 0x15543ac871d1192)) (q (w 0x17dc2cc86530286 0x22f428788b90af2 0x22fc0ec88b310be 0x32e45d813702de) (w 0x6b409b81bd0135 0x20346d3409b8196 0xfdc00f81051476 0x3b43ee855302c2))) (q (q (w 0x1d6452188b90da2 0x15e42fb86150ca6 0x217c45e850f0082 0x10cc45d81d91166) (w 0x230a00fc8af0196 0xdb42a786390bf2 0x1c340b08045008e 0x7643ee86151486)) (q (w 0x1fd410d8d088197 0x3dc06586a90d3a 0x1f7439f855301f6 0x217c45e85790ca6) (w 0x22ec28781d91166 0x7c29a881b115e 0x11bc15e401f9172 0x1dc32984750136)))) (q (q (q (w 0x22ec45c88af0fba 0x3860ec850f003e 0x106410d880f0d39 0x5c04d80e10fee) (w 0x1f7439f80cb0aa6 0x7c2bc86531172 0x217c45e850f115e 0x7e45d81d91166)) (q (w 0x76445a81af1175 0x24c463788ba8137 0xd601a81448197 0x38545b182eb17d5) (w 0xe6a070c2910516 0x161416340ef8636 0x50e61f81a0826f 0x1a420d6ca0d06ed))) (q (q (w 0x9ec14b88070376 0x7ac6538db71a9e 0x6be4a181ef03e2 0x1bd423a89f30d01) (w 0x6bc1b7868b0aa2 0x250c2d385a50b52 0xc6c28b858a835f 0x47608e8bc68383)) (q (w 0x16942d18a030002 0x1a020f1c1af1286 0xf246cc410d821a 0x37142d68c7712c2) (w 0x15e466c850f1226 0x1f5c4a183c513e6 0x8360d789590bee 0x83443881610f0d))))))) (q (q (q (q (q (q (w 0x7ac2cc877f0aa2 0x2106c1ef03e2 0x168c5018a1b0312 0x86e0d789430b4a) (w 0x272410d89d1117d 0x7c40f58ca70bd2 0x13ac46c894303de 0x50a10dc1af0052)) (q (w 0x86c4898cc708fa 0x7bc0f581f109d6 0x6bc01489591286 0x78c71f414392aa) (w 0x27cc1cd831114ee 0x1a2c1b78143124a 0x16a42cc871d041a 0x7c40f58ca70b4e))) (q (q (w 0xa401188d903de 0x50e6db81af12aa 0x6fc0fa87ff0755 0x20ac42785bd070e) (w 0x17b439d8df912a2 0x1c0c3ac8a851486 0x18544aa84af0576 0xa401185e90bee)) (q (w 0x16942d188710742 0x2540f788d9117e 0x6be0f581f10286 0x16ec48983c919d1) (w 0x16942d1895118ee 0xf245ab896083c7 0x7ae1e285ad1b8a 0x1a2c2a880750af1)))) (q (q (q (w 0x7ac28785a70b52 0x186450881e30b1e 0x17dc3eb802912aa 0x8c2d283a112b2) (w 0x213a03ac143035e 0xdbc1c386f102ae 0xe84014802300ea 0x236404a88bf0b4a)) (q (w 0x287a03ac9430286 0x2a946db414394ba 0x34c3b0847282af 0xc4413d853c835f) (w 0x68c0f1c1d704e2 0x216c0ea88690126 0x34c07a807702ae 0x46427f8891012a))) (q (q (w 0x1da20abc473035e 0x20043fc898f02c2 0x6be52187a88347 0x72406841eb812a) (w 0x7ac253854f16fa 0x1ec25240d1812a 0xddc0c9818f0652 0xdcc2f487251392)) (q (w 0x24cc41288eb11a6 0xdbc06888ff10e6 0x1f9203dc09513ca 0x15403d809513ca) (w 0x18413a827b0346 0x34c27f889118ca 0x25408c89e51b6e 0x3d425381570832))))) (q (q (q (q (w 0x21a40f1809280ab 0x1dc02d885b03aa 0x34c07a89e500aa 0x55c27f8891012a) (w 0x22446328db680ab 0x34c3b080d309fe 0xc145cc405b80aa 0x18402d8055010e)) (q (w 0x31a02dc15700b6 0x25344a489450b8a 0x7d45b386770192 0x13fc4488b99150e) (w 0x271c24d849909b6 0x154043805b08e2 0x75c03a815700c2 0x34c27f889100b6))) (q (q (w 0x16e5be861c80ab 0x15606980550985 0x30203dc1291b21 0xf2425380f5026e) (w 0x31a202ac0550a06 0x145da40c7837a 0x1540918027005e 0xbe06984bf0782)) (q (w 0x2072068c99111f5 0x117c13c4129834a 0x82c1f5804e82af 0x117c58c404f8b2a) (w 0x31240278211011e 0x68e1058210809f 0x16c4fa82931bd1 0x18402f80c70346)))) (q (q (q (w 0x13c541808708e6 0x3124016811f15ee 0x1654069805501ea 0x16b426c84dd0782) (w 0xb601784ff0a06 0x140c6db808f02ad 0x3392027c02f005a 0x21942c785f70576)) (q (w 0x2d0443087890e36 0x34c253804f085e 0x13fc28185ad0782 0x1654017802d18d6) (w 0x232a016c02300aa 0x14bc4e1402f89ca 0x36da027c0750a02 0x15c1d78b731aea))) (q (q (w 0x3202ac075037e 0x5ec1bf8383146e 0x1d44cc8069037e 0x48c099813d00aa) (w 0x15604a8005023e 0x4e40df822b075d 0x16e04a8005023e 0x2c1402fc07517f5)) (q (w 0x1408f813900b6 0x19c122405b812a 0x47c0df805b029e 0x1d402a8095000a) (w 0x6fc52283a680b7 0x341468db680cf 0x4c40df83a700ce 0x1408f805b01ce)))))) (q (q (q (q (q (w 0x28da02dc075012a 0x254002811f037e 0x9ca02dc05b00be 0x9140a782250456) (w 0x6fc1c1805f02ea 0x17e03a805d00ae 0x9d414382451609 0x17402f8db700ea)) (q (w 0x47c02a805b00ae 0x328202ac095000a 0xf1a02bc07502d2 0x1d44cc405b80ea) (w 0x3e03a800e80bf 0x22006c0750019 0x1d4617400980ea 0x1a603a897e80cf))) (q (q (w 0x2fa2043c0750a71 0x1d450040c780ea 0x47e03a8c9c81a7 0x2a9a098c07509f9) (w 0x1d4650413980ea 0x53e03a8d74827b 0x1d8a0bac075076d 0x1d46b941a380ea)) (q (w 0x73e03a81ce83ab 0x271a0f1c0751cb9 0x1d46c941eb80ea 0x7c603a833a83df) (w 0x1142105c0751425 0x1d45f5420d80ea 0x86e03a8bae8423 0x2b42112c07510ad)))) (q (q (q (w 0x1d411f422b80ea 0x1d603a80e0847f 0x29a070c0e702f5 0x34641d783ab051a) (w 0xd241a7885c814f 0x8a0bdc0a7145e 0x1f6c04a88bb0f72 0x5ee0bd8095068e)) (q (w 0x336c0bd8a2f10b9 0x1cfc49840a7814e 0x22ec020810b02f7 0x29c46a8197012a) (w 0x23540cb817a848b 0xde424686f882f7 0xaec1b486f1139e 0x251446a894110ee))) (q (q (w 0x134435387c70046 0x33b403b807901a6 0x70c425880302a6 0x40c07e882713fa) (w 0x1acc0bd80f5020e 0x17a435887d7150a 0x240443b82c70bee 0x65c04a88bb071a)) (q (w 0x91612280a711aa 0x209c0e18e6b1005 0xb1c0bd86b101fa 0x243c46a80951176) (w 0x4b2053c0a7048a 0x4ae21d812b0802 0xb65c0802d1d3d 0x15a0bdcc3700ce))))) (q (q (q (q (w 0x91614a848316e6 0x1dbc1da83b31771 0x96647f88cd058e 0x14f2130c3751d85) (w 0x57c0c8426580ee 0x3dc6ce426780fe 0x56c5ed426d84b2 0x99c136818f0a3a)) (q (w 0x23bc40f84bd0fea 0x17a44e488ed10ce 0x190c614427384b2 0xa462f1858301da) (w 0x187214ccadb0bf1 0x59214dc82701fa 0x14220d3c283034e 0x16c432083c9094e))) (q (q (w 0x6444c18376853b 0x112432387408543 0x30c27b42a788b2 0x6ec0d686fe8553) (w 0x9641c9810c835b 0xa041bd8557021b 0x161c02041bb84fa 0x34a161c3c907ce)) (q (w 0x11d439042cd81ea 0x6c5e642e98a9a 0x4dc28a804302b6 0x12bc076851d0c3a) (w 0x87c17e42eb84b2 0x92c11d873d020e 0x18dc2a385f90be6 0x1ab430a87a30b1e)))) (q (q (q (w 0x56c0af85f70fae 0x2c6c39442f784b2 0x1a3c2a4854f0086 0x12bc28d851315f2) (w 0x38ec43e430384b2 0xb820e8c1cb03a2 0x70c13542e18a2e 0x99c268826284d7)) (q (w 0x194c2bc86b108f2 0x682182c259058e 0x9642be826307f2 0xc3e12c8b528617) (w 0x63a194cd6b1a39 0x2522195c2fd144e 0x1e7a199c8f70356 0x23da19ac02d0a6a))) (q (q (w 0x1174329433b8526 0x7e4353433f8f22 0x42c5ba83011a46 0xd1c72341f984b2) (w 0x71c0004355869a 0xaec19541c79462 0x35f21abc8df0f82 0x12421acc41f17ae)) (q (w 0x13443a5826700f2 0x9642a982630e56 0xe12c800286d3 0x1aa21c0c2590d4d) (w 0x964559438584b2 0xe6612c8774872f 0x28ea1cdc2590e61 0x964399439d84b2)))))))) (q (q (q (q (q (q (q (w 0xe9612c86dc8743 0x1a821d5c2590d39 0x96458943b384b2 0xede12c8428876b) (w 0xb521dcc2590d91 0x96411d42d584b2 0xf0e12c86608477 0x10fa1e2c25909a1)) (q (w 0x96430043c784b2 0xf5e12c85588797 0x80a0b3c25902cd 0x9641b5420384b2) (w 0xac612c82b086d7 0x227205bc259016d 0x96429543db84b2 0x100612c876c87db))) (q (q (w 0x3422202c259098d 0x9643fa440d84b2 0x104e12c84a48823 0x97220ac259181d) (w 0x964131425d84b2 0x93e12c824e84c7 0x4aa0dcc2590371 0x6ac47b412b84b2)) (q (w 0x10a604a8b9484b3 0x152104c16f0411 0xae40f840558016 0x15e241805683e3) (w 0x1012217c0951c99 0x317c58a4405833e 0x1bc4458443f805a 0x1a423644439196)))) (q (q (q (w 0x170c197444d9912 0xe72197c6790652 0x2246db44518756 0x114e5588db68113) (w 0x117638f8c0314bd 0x117e69989b30c31 0x30a102c2051b6d 0xbf2061c3f70876)) (q (w 0x112618d84490c6e 0x2cf219fc33f0a39 0x119e6db8207011a 0xb72236c42318b9) (w 0xc9432480df056a 0xecc1d286d706e2 0x187206fc1fb0dca 0x37215ac68905ea))) (q (q (w 0x163c1b989b3150a 0x1a4430c85f702ca 0x22144ab896b1692 0xc6407e835685bb) (w 0x3d406980c085eb 0x237c15d8357163a 0x11437543258f82 0x1a243d287dd06e6)) (q (w 0xe9618983170576 0x1c0c11c88a30561 0x17a43d287dd0e3a 0x259416e84818b32) (w 0x120e4b5888512ae 0xcd448c848107b5 0x25ac44289570906 0xdcc27244818b2a))))) (q (q (q (q (w 0xbd4418893b0902 0x2c740608357020e 0xbd646f82bb0f82 0xe7c00a815f0255) (w 0x4b40c789f9088e 0x69436186b11416 0x65c572401581fa 0x4b614b833a8257)) (q (w 0x2dcc51689271d01 0x36dc3c281970352 0x6ac465433b9cce 0xab41c480a086af) (w 0x7d433240a186b6 0xf4426a82c6855b 0xe7e07e832a86b7 0xe7a240c6cb031d))) (q (q (w 0xd4c62a439f8642 0x1226022840c86a7 0xc4452980770541 0x33ec13d8d1d03c6) (w 0xaec1cf448d840e 0x2ad44fd80ee873f 0x12761e282628923 0x11c256852308a1)) (q (w 0x37e422384bb086a 0x1dbc505819116d2 0xbea21ac5570d62 0xea4138831103ea) (w 0x2ad41b6836f046a 0x9c615d87010e22 0x12d41d084250709 0x1d4435d854d002e)))) (q (q (q (w 0x1dbc0aa87bd0c3a 0x10dc3404155858e 0xb1c3a3847708c6 0x2040ad83aa85f7) (w 0x99c136851d0c3a 0x176a136c2c70d62 0x2042b9436d8546 0x3dc1c043a98322)) (q (w 0x23ac0b088ca888f 0x6441b483a8893f 0xeac13143698c3a 0x1184231801b07f2) (w 0xea6133815b0a8a 0x204230c3b30d7d 0x118e13389dd131e 0x128e1ce851f0af1))) (q (q (w 0xf14182851f0739 0x129616386b104ce 0x11dc23c847d06d1 0xda6163876f0d62) (w 0xdc41b982130509 0x11de0778b4913da 0xa26144828713c9 0x12ae08b803316c1)) (q (w 0x39e225ac1a51069 0x291c6db40998132 0x12ee5fb8db68973 0x29a25fc0f1074d) (w 0x36da04ccdb70132 0x15c6db44c3810a 0x131e734809880af 0x264263837f00ad)))))) (q (q (q (q (q (w 0x67c42e405781e2 0x29c6db44c79c82 0xd3437084c689a3 0x15e02b8099032e) (w 0x15e02b81970971 0x15a25cc19f10a9 0x12e44a440578256 0x15e07880568257)) (q (w 0x13e069804f0059 0x22078c05715c5 0xd608b820b006a 0x82e0cb8b3314f1) (w 0x26408980550021 0x1f8a02ac0571cda 0x12e67368383069a 0x15402b820b0131))) (q (q (w 0x14cc205850a8417 0xd341058db68817 0x15c04c840b0076 0x12e41d6403b80aa) (w 0x3c402a803b028a 0x82e0cb809900ae 0x2174144c2891b6d 0xec0a2834d0416)) (q (w 0x3c404c819700aa 0x36da01dc0570676 0xeb401d80f1023e 0x3c401d80350706) (w 0x15c04c81971cda 0x240068010806b 0x142c01282308023 0xa241d34025829a)))) (q (q (q (w 0x3c40cb80110706 0x264736803501c6 0x65c51b403b80ae 0x36da01dc03b0132) (w 0xec1a6801102d2 0x39b404c803501c6 0x2a201ac05701e2 0x2aa01dc0b1089e)) (q (w 0x105a02ac06d0112 0x1ac02d800907ca 0x18b4055405780da 0xd44f281970066) (w 0x12f2044c035097a 0x3a402b4099806a 0xcc255814d028e 0x22404c811713ca))) (q (q (w 0xd44fa8035032e 0x2261ab88d480af 0x27d44f2803300a9 0x15c01a819700be) (w 0x279202ac035097a 0xcc25e4057806a 0x78a054c03500ae 0x2c613b82790452)) (q (w 0xa2400440f19b6e 0xec255814d0452 0x3a431683bf00b6 0x12f40548117028e) (w 0x65c01a89e513ea 0x241478db6823f 0x12f40cb814501ce 0x220a3c9e513ea))))) (q (q (q (q (w 0x96c0a382e70452 0x2a40cb802b0076 0x12f408f805f022e 0x1432004c03513ca) (w 0x317c01a84bd022e 0x2e408f80070012 0x47c034805f089e 0x1402a84bd13ea)) (q (w 0x36da002c035032e 0x143c0164007844a 0x1bc41c880ba8013 0x113c34684c08057) (w 0x3201dc3c10896 0x130202ac38b0712 0x20a201dc03b01ae 0x11d4054c3c90342))) (q (q (w 0x2e601a892f1012 0x27d40cb803b0a19 0xd425e805f0a5e 0x88c13d8a188077) (w 0x5f418d836f14ca 0x44c09981d900a2 0x65c01d813b0232 0x14d456580b913ea)) (q (w 0x12f402f844f00d2 0x2954015403b806a 0x142c28280f509b2 0x45e0748023032e) (w 0x2e401d84c10a09 0x140a18065022e 0x76404489e513ea 0x12f405c803b1762)))) (q (q (q (w 0x44c2854117806a 0x12f405c803b022e 0x34440be403b806a 0x25ec051805b0896) (w 0x38c08981971412 0x35c05c850c822f 0x17c034844f02fa 0x65c08980e3022e)) (q (w 0xd44f289f5097a 0x47e0d789ae822f 0x36dc03b80a11431 0x3d409d813302ee) (w 0x23b408f84a70a1a 0x50c032803b093e 0x27944fa8005022e 0x2a401a84bd00d2))) (q (q (w 0xd4404892f08ea 0xec24f811e8143 0x28428284a7006a 0xa8c50c403b8172) (w 0x5f45328055006e 0x19425e819700a2 0x27944fa80050286 0x3a45358073006a)) (q (w 0x128401a89f5097a 0xee01d83bd0782 0x1440c280a30455 0x4221836f018e) (w 0x23b424f8023137e 0x126424d8005032e 0xb44fa81eb01d2 0x12f44f2849500be))))))) (q (q (q (q (q (q (w 0x26fa050c0350076 0xfe452f40a3805a 0x9bc3b281f50a52 0x1cd416882350e72) (w 0xe4c1ca86890d82 0x13840f2808d04f6 0x28c56589871b6e 0x17dc3db87d30fae)) (q (w 0x25044a481610b32 0x50405081ab10ee 0x7ac02f84c5005a 0x24bc09284950936) (w 0x13ac25e89e50112 0xee01d8475006a 0x2342438d45114d 0x9dc12a82788143))) (q (q (w 0x7d401d8057011a 0xf24050833314be 0x1f5c046846f08e2 0x2b2c01d80570bee) (w 0x2866db80350282 0xe41ee822b0285 0x65c4fa80a10776 0xec02b8005006a)) (q (w 0xaba02bc035097a 0x2fe2050c487077a 0xccc22a818314fa 0x17c0ba80c700da) (w 0x28e01a852f0a66 0x142c04281130285 0x2d5c0fa83c904f2 0x28c05083330306)))) (q (q (q (w 0x17cc11a85fb1b6e 0x20a42c7841f0682 0x24bc4f289f5000a 0x1f5c3d487a31596) (w 0xd440481410bee 0x8c04c80570076 0x4bc00380b280af 0x2ac01b8054800f)) (q (w 0x5f40c28a650133 0x27d45e480c68143 0x2ec0ec40a3806a 0x19e407a81190622) (w 0x16b4115840900c6 0x2bf448283bb0072 0x27d400280230146 0x65c25e853513ca))) (q (q (w 0x344c50340a3806a 0x76405d831113de 0x1403180f50232 0x25ec1d840a98a6a) (w 0x44c0718a6b158a 0x27944fa80050152 0x2a601a84bd0a6a 0x141c02d80d71c4d)) (q (w 0x2e608980e314d6 0x142c4f383c91909 0x15402840d78a0e 0x17dc3eb80d7025e) (w 0xf7441480370b1e 0x2a45e480b90286 0x5044f289f5000a 0x22405184bd0a6a))))) (q (q (q (q (w 0xec02b8035032e 0x14cc4bd40578046 0x17cc264878a8147 0x1dbc3d1854d0a9e) (w 0x11542fd82c70f52 0x16ac4148431083e 0x24bc0a880b50016 0x1bc40ec40a99012)) (q (w 0x2240548db71462 0x54406a8c6306de 0x31c036817d030a 0x65c27580a300b6) (w 0x29ac089803b006a 0xd44f280e300ae 0x31a036c03513ea 0x15c01a89f51836))) (q (q (w 0xec0cb80a080af 0x14036814300ca 0x15c01a89e513ea 0xec0cb80068143) (w 0x14036814300ca 0x27d405080e713ca 0x8a40a64007806a 0x1c02a80370166)) (q (w 0x50c032803b032e 0x27d44f2800500da 0x97c7154007806a 0xdc01c800d00b6) (w 0x2b2453280ab015e 0x28407380e9000e 0x27940a1806500ae 0x1401a819713ea)))) (q (q (q (w 0x4fa003c06d0076 0x65c564818514ca 0x31a006c9e513ea 0x3401a89f50a66) (w 0x1b40a180650076 0x1c4f289f5000a 0x130c0a14007806a 0xd44f2800500da)) (q (w 0x50c03280070132 0x65c03689f513ca 0x12f401d8005006a 0x4c42864005806a) (w 0x2d546d640078a16 0x9e0138122801b 0x20441c1837f0019 0x36b41a384be801b))) (q (q (w 0x3414f819700d6 0x9c50740359022 0x11341618470804f 0x9c0a28033013a) (w 0x9e69680951186 0x25411f81230291 0x1f7c48b40339d16 0xcc2878069004e)) (q (w 0x25ac08781850aa2 0xe9c6d682a501ce 0xa7c00281971d16 0x9e01a8811001a) (w 0x9c1a38e991b59 0x9e408800d053e 0xa7c1a382271b59 0x143c07680228067)))))) (q (q (q (q (q (w 0x24e408580330292 0x9c071810f019e 0x66c0cb800d006a 0x204404a88c3000a) (w 0x340d2882e801b 0x340d4880a801b 0x30743a8400d81fe 0xe0445b40278c3a)) (q (w 0x1bc402283790067 0x54c08381030f4a 0x36b201ac56f19da 0x2cc41a683471302) (w 0x237401a8853037e 0x254461800d1102 0xd601185e91392 0x1dfc39f876b0949))) (q (q (w 0x20416a40378b32 0x1dc19883008073 0xee2f4851d0e06 0x1563298b090e69) (w 0x230c0068e650642 0x25ac01a882f012a 0x202c247896b052a 0x155c429838717ee)) (q (w 0x24e400685790ca6 0x25456c88c280af 0x98a034c035105e 0x11f4208868104da) (w 0x344a98881122e 0x398c4b585251272 0x15c01a882f0a4e 0x2e841d1820e80d7)))) (q (q (q (w 0x53a036c0951a02 0x1a4036827702e2 0x1ac01682c70d62 0x143c68a852712de) (w 0x36dc01a882f00ae 0x31d41cd8bee806b 0x191c49c88dd0aaa 0x17a438189531102)) (q (w 0x164202bc51f0a46 0xdec0628c750b5e 0xe6c3c683d70aaa 0x1a60ef86ab0e5e) (w 0xacc17e8c1d0c7d 0x15c23d821d00d2 0x16643e989531102 0x17a438186150f7e))) (q (q (w 0x24a428f85230a1e 0x25aa02bc24d0a2e 0x11ec2e186170c62 0x2372034c47504f6) (w 0x1ae2f4870318ea 0x84c12e84850509 0x1964323810d00d6 0x93402b868100d2)) (q (w 0x147c47a87eb09ca 0xbc44a98881006a 0x195c2cc87d30e3a 0x1a60ad861c80af) (w 0x1ae00c801b0cc9 0x126024804b0bf1 0x1b608284f10769 0x24fa04ccc110c11))))) (q (q (q (q (w 0x10c05b409d8eae 0x28e25a894c8143 0x2cb2054c3c91aa5 0x164c0f940ab84f6) (w 0x13da057ccc5070a 0x265435687590892 0x2e340dc8d9e8167 0x10c21d82a8816f)) (q (w 0x15e43ae83f70036 0xb1c3c8861d0a3a 0x21cc49987fb1262 0x21ac06140c581da) (w 0xcfc2bc86531222 0x187428e80430036 0x30e163875d09ee 0x1b0c358871d0141))) (q (q (w 0x166430e851d170e 0x24cc47588b9058e 0x30c27c40a190e6 0xb1c3ca875d121e) (w 0x245419f89448187 0x2cd46db40c38186 0x5b437b8262819f 0x194c3ae821707ee)) (q (w 0x251a06ac2c70af2 0x22a46db4035806a 0x38e2ba83aa81af 0x1fc0c8804b06b5) (w 0x2c6c23c84f50582 0x4244e487591422 0x17dc30c85790ca6 0x39e1e887950bd2)))) (q (q (q (w 0x3a60fe83810dcd 0x3fe15d84af11a5 0xcf2086c9971261 0x44e6d4810f871e) (w 0xecc03f815d02ed 0xc0418f81fd0dca 0x17a438182bb1b52 0x47e1a58df2822f)) (q (w 0x275c3ac80b30139 0x269463a409d8eb2 0xeda059c5c308b2 0x2dfc66c847d086e) (w 0x42c08983da8247 0x250448788d51176 0x185438688ed10ee 0xe12089c5e90e06))) (q (q (w 0x1aec20081050212 0x259206ac0d505d6 0x39a092c9151242 0x4be2fb87d703a2) (w 0x98c082810901c5 0x25bc44684af0d2e 0x145c2b588ab01a2 0x24ea068c0c10a2a)) (q (w 0x38e47b8885016e 0x16c41d5859d0739 0x108c2bb858f0102 0x11f40918b1b1856) (w 0x74466c83d116fe 0x3540c087dc8247 0x1dbc45d88af1722 0x18543df8127058e))))))))) (q (q (q (q (q (q (q (q (w 0xbac08640d5895e 0x49c06a810b0f6a 0x185435887bf1246 0x35602084af058e) (w 0x1d6a008c00f0021 0x95c09e41318f6a 0x1c7407a84808267 0x25241ba86990e8a)) (q (w 0x2c462a413b9096 0x50e70d8134827f 0x4fa0a2c6b512bd 0x22e209fc20706a6) (w 0x217c457883d080a 0x116c2a64147917a 0x11dc42c41498d02 0x155c15d8837109a))) (q (q (w 0x1c940a486bd1d4a 0x12420a6c5e90e06 0x23ac49f884906ea 0x3e40a3814d11a6) (w 0x6445c28077027e 0x3d452186b10e4a 0x1ea416385e91b6e 0x2df44fa860f0c3a)) (q (w 0x51e0a388ba829b 0x1fe20a6c14d0045 0x68423a847f1212 0x546086816111ba) (w 0x64407a8077027d 0x5b616386b10c3a 0x5b42ca80a902a1 0x11fc48488008153)))) (q (q (q (w 0x2c6c1cc415188ea 0x54456b86fb0a3e 0x1d1c2ca8d530792 0xb1c505856d1266) (w 0x5b408680a9127e 0x147c04084508153 0x9ec25280550a3a 0x1ebc47181650ada)) (q (w 0x2e443b588d710c6 0x43424f816102b6 0xb1c35882671416 0x22bc2b684a482a3) (w 0x282c3b588d711c6 0xf14185415b858e 0x257c464896f060a 0x5c616386b104ce))) (q (q (w 0x7c461842d0a0d 0x166c1ac895282eb 0xf14252817d8f5a 0x56c0b8856d02ea) (w 0x99c505876b0292 0x3d416386b10322 0x11da0c0cbb70c3a 0x23544a688bb0576)) (q (w 0x3040c0894111da 0x5445c28131176e 0x1e8c52184570c1e 0x1c9416386b10f52) (w 0x5bc05485e90e06 0x143c1174151829a 0xa9c70b847f0303 0x3bc12680bb08ee))))) (q (q (q (q (w 0xf6c18d856d0576 0x234c475893f1172 0x54443989331262 0x5bc30785ab0152) (w 0x282c3a386b1029a 0x17a43818725058e 0x20a2054c5990fa6 0x24bc04484af0eaa)) (q (w 0x290c05480050336 0x2352054cdb70f52 0x203c1d540bb82b6 0x22f4461839d083e) (w 0x53616386b104ce 0x53401b83c502f9 0x5240b885530ada 0x99c5db8a0b0ed6))) (q (q (w 0x1ac40c880810c3a 0x2a4011414d858e 0x54665b842e8153 0x36da0adc0770599) (w 0x2a4526817182da 0x5842b5821682fb 0x304163816d0eba 0x81c6a98c6b0792)) (q (w 0x5f62ca817d1b6e 0xdcc10982390561 0x2d243d28c75020e 0x109c39f87dd0922) (w 0x293448e8917116a 0x239c488886b119e 0xa6a0c2c5e90e06 0x124c329810d00be)))) (q (q (q (w 0x143c00f8ea908ea 0x16ac06a802d07d6 0x2a40be81850b2a 0x2600480c080bf) (w 0x56e39f815b0fb9 0x86c550862708c9 0x8a0bec20714a6 0x994550405f80be)) (q (w 0x6be6c187d104f6 0x6e61f3859503c1 0xc441628445035d 0x21d41458329001e) (w 0x5f4234808f1b06 0x354c50186231816 0x81c0c48595164e 0x24344758db70372))) (q (q (w 0x2ca007c0a900be 0x31ac621850f03ea 0xffc153408f805a 0x24c44558e3705c2) (w 0xdcc49f831b10e6 0x1c743e980ef06ee 0x2dd4380887b1416 0x16ac2ca808f0182)) (q (w 0xc6c054890d0c1e 0x22e415d88eb127e 0x8c02f88d3001e 0x202423389e4801f) (w 0x33e202fc0a9001e 0x19746d3889f0832 0x24bc0448acb021a 0x2a440489e50936)))))) (q (q (q (q (q (w 0x140cd805f03b2 0x288a047c00f0356 0x11bc23580770792 0x23ec32e8da70832) (w 0x12bc047849f1196 0x2a4404849b125e 0x17c0ec810b13ca 0x8c00780050336)) (q (w 0x36dc1d4816c801f 0xb1c34086b10e8e 0x235446f847d1242 0x234c46b8863119e) (w 0x464103815080bf 0x20cc65c8db70182 0x24ec498847d1242 0x5b2047c90d127e))) (q (q (w 0x23c054cdb702c2 0x6ea02fc00f00be 0x2ec27285830566 0x235446f851f1692) (w 0x233c47188af0f5e 0x23e46b886301d6 0xa04059c3c50d49 0x1cfc1b98371008a)) (q (w 0x1a2430d83db0fba 0x223446489730576 0xc1208cc16112be 0x14201bc0370a46) (w 0x306c05c84c109ba 0xbd205cc1bd0a0e 0x3c0a8c8c5159e 0x19646108af882db)))) (q (q (q (w 0x49c1e58b250b3a 0xf2425381a112f2 0x30413e850b0a0e 0x1edc3df808101ea) (w 0x148c28f85370e8e 0x1cfc34088330a1e 0xb1c2cc87a90fba 0x4640b6847d1242)) (q (w 0x1e424e416d801e 0x1ff414182a1035a 0x3d460d80c70172 0x2e0c060850f0a46) (w 0x162c195882106de 0xaec1cf84910382 0x21ac48e88b5084e 0x5840b689191222))) (q (q (w 0x5b6007805f011e 0x2d2403f82810561 0xcac1b981070fba 0x25344a482bb0922) (w 0x22ec51a88771282 0x23c0b0816d121e 0x2e2047c05f001e 0x154407a816d86de)) (q (w 0x13943b380c11002 0x1a042878cb90b06 0xc6c0e087250506 0x2d2423e89210576) (w 0x24ec49888b90bd2 0x23c48688d3127e 0x27a202fc00f00be 0x3472047c283091e))))) (q (q (q (q (w 0xc441038b6b159a 0x237c3fc81a71b6e 0x36dc2ca807a82fb 0x1dc3ee4189801e) (w 0x231446f8acf064a 0x6b60c4805f001e 0x238c3d7858b11a9 0xb4287815b035f)) (q (w 0x17c22b85ab01aa 0x162a0adc1ad0312 0x22e40e0831b0012 0x56c49f893b1262) (w 0x260c4805f001e 0x5e407a830f026d 0x66c03d858d0b2e 0x250443b8db7000a))) (q (q (w 0x42c015405f8356 0xc1c20d805f03b2 0x1dbc3df827f0a9e 0x1ea43c389c90eba) (w 0x43425785e9058e 0x3c4048089125e 0x2400281ab0336 0x6c02383aa8057)) (q (w 0xafc09b81950ee6 0x5e432080f50abe 0x272403d858d0b2e 0x153c21b81270bd2) (w 0x1e1c25782c70ede 0x1ea43df8db702c2 0x3a0c17180508037 0x14619483091a3a)))) (q (q (q (w 0x66c0ce81ab0035 0x11ca00dc089000a 0x10643ae808d09f6 0x36a42a787011b6e) (w 0x76451a810b0cba 0x279408684af0036 0x3c0448acb125e 0x2400281ab0336)) (q (w 0xdc47640098056 0x239c39f81711162 0x127c47588ef10ce 0x1dc027400f9196) (w 0x115c2d580d50fba 0x2a4458839f103e 0x3c465849f11d6 0x6e004811a801f))) (q (q (w 0x66c476851701d9 0x6c0ec810b000a 0x23ec00780050336 0x1cfa004c00911d6) (w 0x24011400f806e 0x33fc43780e08013 0x4fc112805d00ca 0x81c13b8aa114a6)) (q (w 0x65c4f28db7011a 0x1d1c0c0401b800a 0x17a416386531392 0x1fc04082b08057) (w 0xf6c28e827d0502 0x13e5e38db6806f 0x98202ec503196d 0x238c46488590576))))))) (q (q (q (q (q (q (w 0xae23f802a80bf 0x1962208c411635 0x1ee2ce859f1649 0x33b4585807f0789) (w 0xd9a054c399073a 0xca40eb40e1846e 0x6e00d89f481db 0x54c1ba82b50f2d)) (q (w 0x64a09bc5990e3a 0xe430e413f820e 0x40c1c240398a3a 0x1b3a0adc039020e) (w 0x233c3fc807d0556 0x23520c0c2c70e8e 0x62646988cf161a 0x251a0d6c7ef1261))) (q (q (w 0x74a0dcc939180a 0x166438e87670eaa 0x18a0e0c2c70ede 0xc446db8bc701b2) (w 0x141c25381b90382 0x624358831d01ea 0x369a0dcc2c70ede 0x1eb20e0c9311b82)) (q (w 0xd6440780130756 0x1dac20f82670106 0x235446e88af174e 0x234c43188cf11c6) (w 0xb1c35885990efe 0x20c07a804e8027 0x24e44a3896f0e7e 0x75e08e808283a7)))) (q (q (q (w 0x24fc49881e19b6e 0x13c06441e3931e 0x17cc04082028193 0x301c3ee8d7d101e) (w 0x4346e0890f035a 0x3d406489cf1262 0x1ac430781d303c6 0x263c45541e3858e)) (q (w 0x30e16386b10186 0x30406180f50191 0x4340e040c38012 0xb1c3b781d30186) (w 0x1e8c0f180c10012 0x532061c0090f52 0x22e445d88b51722 0x1dbc3d180130186))) (q (q (w 0x183c00482c70f52 0x2124426800e8027 0x1e9409b8b83039a 0x62407c805f156a) (w 0x166438e82f116fa 0x17a435982c70ede 0x160c1238718801f 0x2d24077834114c2)) (q (w 0x1ebc46d8ba70176 0x218c46788e311ba 0x1c7417888d311ae 0x1e8c2fb87d70b32) (w 0x3c0b780090f52 0x1dbc0b0814c801f 0xbec054405f858e 0x15b4322807d0fe6))))) (q (q (q (q (w 0x24fc49b89d908ee 0xbc402f88731266 0x1ac42cc877f0e3a 0x17dc54286ad058e) (w 0x614486405f8576 0x25345c284768153 0x17c08688771282 0xbc400782bb0152)) (q (w 0xb1c35885990e3a 0x1ea43d185f70d5a 0xb3c31e405f8012 0x4a061c37b0c8e) (w 0x20a009c60f00be 0x3e647180c9978a 0x235c7528155107d 0x53646988d510c6))) (q (q (w 0x148c0a6816f0185 0x9ec12680550a3e 0x1ebc5a48a6101de 0x235c00980f9115e) (w 0x236c46e88d510c6 0x238c2f48725174e 0x242fb8a850fae 0x17cc40782028187)) (q (w 0x1cfc3ee80170bf2 0x100c27583ec81f3 0x13142d880d1049e 0x11d409c83c90ca6) (w 0x1064212846f08e6 0x1dbc3eb87a301f2 0x1aec03b80170d62 0xb1c2c785f70f52)))) (q (q (q (w 0x25bc0b087dd0e7e 0x257c446893f12d2 0x324068c60f0012 0x32606180130012) (w 0x17cc5b4844101f1 0x7ec371839c829b 0x19942d8898d0b96 0x4e41e48803098a)) (q (w 0x107423784730936 0x1f5c3d1814d0832 0x1dbc3928077002e 0x1f7439f85f70f52) (w 0x25344a282c70bd2 0x273c49889471282 0x150455541558c1e 0xf2437d8ad70b62))) (q (q (w 0x1064237847308ea 0x1f5c54287a301f2 0x1dc2fb87a90d76 0x2e444618ba9036a) (w 0x34406488c11172 0x4c307800902aa 0x38246db40c98186 0x5843ee87a500ee)) (q (w 0x163c32c829c81f3 0x15c07c893713b2 0x15406081f50a1e 0x9ec07a810b13da) (w 0x24435687d7150a 0xc6c15d85f71692 0x324009800901a2 0x263420640558186)))))) (q (q (q (q (q (w 0x8dc11c871d0562 0x1e942cc806b0206 0x25344a287dd0e7e 0x4344a388771282) (w 0x2406480551262 0x4e061801308ae 0x1bbc28f86470375 0x1ebc0d78b4901de)) (q (w 0x2f1c0004055915e 0x26444648db701ea 0x2da061c2c70d62 0x2714071892110d6) (w 0x30449188330a2e 0xe5a05bc5f7150a 0x33642b6851f08fa 0x22d445e809b118a))) (q (q (w 0x36dc05b81d71182 0x1edc3bf80130186 0x247204dc0090b32 0x1a92064c93f0232) (w 0x29343e083c700f6 0x64468f87a481a3 0x72c00e821301a2 0x2441b8837303ea)) (q (w 0xc6c07789ed04f6 0xaec6db80c91692 0x1c74009809b05e2 0xb1c35885990f6e) (w 0x117200ec5f70d5a 0x32dc06c81f50622 0x26e08e8ac500c6 0x12bc27a83d10605)))) (q (q (q (w 0x228c37540d1820a 0x1e945a48647048e 0x30404d88bb1076 0x36dc04080f501a2) (w 0x25243ee873f04ce 0x25044a68945121e 0x74498810d10ee 0x16643e9871d0026)) (q (w 0x1dbc3ae87470d62 0x17dc3eb86ad058e 0x24cc352401d8012 0x378204dc161078e) (w 0x9f4140810706e2 0x2d2401b80ef13da 0x253c43e88c10576 0x1ab42cc871d122a))) (q (q (w 0x78405b40d18bee 0x4c00482f10186 0x30e06488e2816f 0x2312007c00f115d) (w 0xe202fc01300be 0xe741d080df078a 0x11b42d88c0707aa 0x163c0e5827d0502)) (q (w 0x60c29b851f0b8a 0x11f44908cd901a2 0x3c00e805f00f6 0x2dc05480c30ada) (w 0x1f5c2cc87b70efe 0x4c3d487a30bee 0x2f14000400f8012 0x600780090026))))) (q (q (q (q (w 0x238c46f805511a5 0x1f4c38e88d710c6 0x1b34158401d8b32 0x1e9411b8239081a) (w 0x5843ee81070206 0x24fc4b789911192 0x166438e895f111a 0x103201cc2c70d62)) (q (w 0x11cc01f8419101e 0xf2403b84571512 0x2ea40da8b5700d6 0x230c460885f1172) (w 0x54404785f70fae 0x115c000801d0072 0x4c0048599001e 0x64411c840c80ab))) (q (q (w 0x40c02b809b0f4a 0x162c1b881cb020e 0x27b417e827d0502 0xaec5a4831b01de) (w 0xe40a8808f00aa 0x3c22b8001003a 0xb1c35885990e3a 0x2400985f70d5a)) (q (w 0xeac256839c8003 0x1d541e68c07101e 0x243c0d68dc108da 0x251c49882c70ede) (w 0x36da007c94110ee 0x7d4007801d82ae 0x60c1e4802100ee 0x25144a48b570fba)))) (q (q (q (w 0x4344a388d5129a 0x1f5c00089cf1262 0x4c3d487a30bee 0xf1c35240018012) (w 0x17d432585f8801f 0x1ecc3e786f906ba 0x2a141b883730d56 0x9442fa40138bee)) (q (w 0x84c22f4039846e 0x13940b28013043a 0x11c1c040558b1e 0x18740c885f9002e) (w 0x1be415f835f06ba 0xdcc35581df0f9e 0x2a1416386b106e2 0x1e40c840578bee))) (q (q (w 0x3ec07b84130702 0x77c3528285082a 0x10f42fe849680bf 0x864191805e811f) (w 0x1874059870480bf 0x225c02683610492 0x17dc3eb821f0be6 0x3ec223409b85a6)) (q (w 0xd84124861d03be 0x17cc44b809b009a 0xb4c2fb87d7043e 0x10e45b488ea8137) (w 0x26c12983ef0882 0x1dbc477886705a6 0x87c3d487a3058e 0xdaa04dc5f70fae)))))))) (q (q (q (q (q (w 0x187434480bd056e 0x87c04d849f0153 0x23bc4338adb11ea 0x1f5c30788f31196) (w 0x26e00480010bee 0x1734458842f08b1 0x2fc1c081df14c2 0x3d400b8647094e)) (q (w 0x18740c881b30c82 0x1341b0824906ba 0x23bc43385f3112e 0x16643e988f31196) (w 0x2a143eb82c70d62 0x2b6c3d487a30bee 0xe6c3d840b391ea 0x10f41fe88930a3e))) (q (q (w 0x53205bc6810af2 0x190c47586670a82 0x94c05b85510d16 0x23bc1b780b30bf6) (w 0xb1c3b7860f1196 0x23d456d87a90f46 0x20c07a8bc68167 0x36dc24f84430c3a)) (q (w 0x2404d88fb0166 0x20e00088ed0002 0x12946db81d71161 0x219c47386a30ada) (w 0x26e2cc877f11de 0x98c2068523064d 0x203c5b482390756 0x1dfc47788670532)))) (q (q (q (w 0x316c163876f0b32 0x23c465809b08ae 0x1edc3d487a311ea 0x16cc01083c90b32) (w 0x1f5c47985c515b6 0xcb447580770bee 0x18742fb87d711ee 0x1ac456d849f0322)) (q (w 0x23ec04188ed058e 0x3362000c0090002 0x8a010c47d0752 0x155c0a440018002) (w 0x1aba041c2c70ede 0xac2047c48f0506 0xf6c03f828104fa 0x1e41e282ee8137))) (q (q (w 0x2ce30e85e9034e 0x2de27283110241 0x9fc0cc81090605 0x1d1c35881b707a2) (w 0x2f6163876f0eba 0xeac03581090329 0x5e415f855f0ee6 0x251c4e785ed0aea)) (q (w 0x1dbc5428da7086e 0xb1c2fb87870d62 0x23540048141033a 0x66c25781ab10ee) (w 0x24bc0868001000a 0x2c1a05fc0010356 0x20403f87950a36 0x66c2a7835b0316))))) (q (q (q (q (w 0x107c58d80c3800a 0x140cd83d1166e 0x2fe05f80228193 0x62c08480af0aed) (w 0x74406487950842 0x1f5c163876f0e8e 0x140cd84b10bee 0x2f413484f50186)) (q (w 0x1dfc002819b0a2e 0xb1c3b7875d0b32 0x23b45e289da815f 0x30e1748d2a817b) (w 0x36dc24d812d0c61 0xf0c2e185c504b2 0xf3c25480c30aaa 0x161c64880770792))) (q (q (w 0x22c4085809d02ee 0x1dbc0578809017a 0xb1c2fb87d30eba 0x219c475849f0b32) (w 0x279400488f311de 0x2fc47d88ed0a2e 0x600080050336 0x2760338d0700b5)) (q (w 0x8846738c1103dd 0x2e9472b86050896 0x31fc2eb83d3013a 0x1d4546409d8002) (w 0xbb426b8b011c2a 0x165404e85d702d6 0x30ec6dd409d8002 0x2c041b68211052e)))) (w 0x57c5d71a1a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2031808),(1,1805962143481282566),(2,1761313),(3,968387732626915470),(4,16644890816),(6,7114334241),(7,247605841431574934802063908870),(8,810742502202146849),(9,4036598235580089173313597255656979784693776418),(10,8701401337294232517352080477011993),(13,1040445326262460449),(14,113812742389902),(15,119309226369078),(16,3925385819705789055910756245440643864077795355),(17,114),(18,576945348234175100076168495248),(19,7969961764346053001242),(20,1966170),(21,968327251500466193),(22,127008090284239),(23,864724117696741408),(24,72845455409661261185933454),(25,32038157726939636452900870),(26,1581162),(27,2292159897099179113822144528908310),(28,13355924648405873598509),(29,6456981952786845663254),(32,14362787926),(36,58830448975883),(39,12282151047),(40,8117396155380094206109),(41,1941675),(42,4036598235580089173314504023808665951700008992),(43,163354645944955315847759547251088553164832),(44,369),(45,14228750536),(46,968389931717550246),(47,3568508533403877599147143277958609846225076249),(49,8486470661086043586694),(50,7464753747913861870062463093432397),(51,136903762043084),(52,50029926727699),(53,517972787932028935),(54,1012735900725291188677219991575),(56,16174653495),(57,16175046689),(58,9187564043225642967215),(61,1657386792058101839),(65,29319808788878137319702543),(67,136903761952921),(68,12885377057),(69,4464621029226963460152),(71,34155991763765507513384977),(72,2398342472750273396758),(74,1581239),(76,1121528812595183789),(77,18777373877036475300431007980816818182),(78,1085494517615296656),(79,83568924221463),(80,475423986818594061943539179542),(81,136349643374625),(82,287),(83,12953444448),(84,2332742053813708535521707353702426),(85,96218811514929),(86,136905305563302),(87,9187564043226314309777),(88,833264898855452814),(89,18777373842372340664042409058113822735),(91,6751801097942783492122),(92,4685781377350748641157493080375441),(93,614073268968004319651234578455),(96,1753174),(98,7895724425889186054166),(99,14832697501),(101,111832353451676814073847867),(103,136905372598441),(105,1040449725315334286),(106,64684246482195529471737888),(107,132502762373262),(109,136905372663886),(110,33801217360022313011377338762068873468206637219874),(112,11585037196439035723821),(114,114905475383328),(115,2332732150294759442171193404440608),(116,30829084315358019092299782),(117,1080977166172635168),(118,828762947891314822),(120,101716906524814),(121,544757697290793403921059741836),(127,517961791473901619),(134,786459),(135,6368961373795884011951493940174897),(136,1121528264047124661),(137,510089331340050990526808907808),(139,20106906165914918995887318096666574854),(141,15503646784),(142,118209782341767),(143,75263602079690012673384598),(145,2194797043434361205291775286313058707076159469035077566496),(146,72544035606949261717733408),(147,203417369329699),(148,83569393745953),(149,131951865233441),(151,4665238966182449475760085959041056),(152,856740952982463872944459481114),(153,6973680004563905896616),(154,93702598165047054264844328),(155,292766415063351325),(156,132505379938511),(157,39881525563304870361855996562625527834),(158,810744701695393960),(159,1288059732145324039),(160,126456722931745),(161,51509653890049997393332488773183012898),(162,206724829847640),(163,12215091254),(164,856683827031219585549185794063),(165,4381495708741934918596408827347078),(167,869293696008708238),(173,123615579906902096089448458),(177,9187564034978701901902),(178,35737886392352),(179,222846737750257574251306500102),(180,869290946961055897),(181,8560329705974331482318),(182,4685781377350748501543705407266877),(184,127005874192410),(185,891425031574052344718489354278),(186,7018246092092030013855686111748150),(189,1121528813870309583),(190,72544072437431547728502842),(191,11879637135),(192,62264992773314831809200160),(195,113812741693455),(199,157232310468630),(200,157232310468622),(201,157232310435854),(205,14362001441),(208,481935193277063238),(209,132505379938449),(211,62126769504273),(216,132505044361392),(217,1035933475196633138),(218,100059182268430),(220,569517707998561915212775260192),(221,153824247165830558965059153868589258645538),(224,104579683973196579410206746),(226,788225052746711073),(227,594266533781059005534419599457),(231,9187514495932623872204),(234,810744151738220686),(236,12214255649),(244,85767813021728),(245,116562259992721),(246,12147884065),(247,98967590600871),(248,1121528812796502220),(252,51509958133631061579194132508990128138),(255,927820694518628384),(258,12282290311),(260,237595),(262,1085495068377948360),(264,9187564043223227007144),(267,12618090910408166268998),(271,1612345298024603689),(278,124829560836968210466340881),(281,75264524574524632911257745),(285,2140020494574620327942),(286,1342130966025822218),(288,7464543298711831151550780046180406),(289,4462655061344409536269463927890072),(290,1085473624813707417),(295,2028481147634191950828891317288966),(305,14315123814493904920648),(307,1288079526508888075),(309,1121502421832638609),(312,1059735010793124028277760385050),(313,864774697446400064),(319,104584702257691367991533587),(328,616528899539132577154924429334),(333,684599923609698330),(342,752164366870962246),(344,136123747942639491146247041674997001175046),(348,16712081601),(350,927841588460568591),(353,8523328116590300037175),(355,428),(356,1035891140911906854),(362,1842004685469474822),(364,594273483849859435073114472474),(366,4868063064939159810465783230103584),(367,62129386946608),(370,113813212414094),(373,2332729673507765141262236760932374),(378,72539792432453599831187488),(379,159271257541911482531857003821347266527259),(381,436892599731879950),(386,2028481148239097785172451578347543),(389,960673812940915499691307376719),(398,157240632016918),(403,1585329197751664657),(404,101167352037523),(407,7261719197535645616398669905223783),(410,8855477611153751400601),(411,8855365002463449587776),(426,8855306451825036828784),(428,901329760518984575620118863948),(433,75264635367604908268863694),(434,1080969474155085885),(436,19109680920556404512522981911174578202),(443,1441187618644951072),(448,1823976541990764550),(450,1841990940500246534),(460,30226576990133590396829724),(462,1747451636638908488),(464,1837523629186318408),(466,19109802622441666067871925993744891930),(468,3724613747799689189566023328769629919654445083),(469,1751918947952836614),(472,8486475167988299972808),(473,1769933346462318598),(476,1824007879146037254),(482,1751930493898776586),(483,1751932692922064902),(489,1121523315976626377),(491,15052993577442286829597),(492,12027664488512367419398),(493,247611886540355916106073128992),(495,136903627563161),(496,1121523315976560841),(497,1121523315238314134),(500,118211392749703),(502,297135835857889432578000748568),(505,96768768434215),(512,15052993577442018517068),(514,3689785713937504026653),(518,23575307942155871548686342),(519,576949579437753854169768378502),(520,123314123386406114666217497),(532,869298643206905910),(538,39187862002565851698234421603996783074103015915526),(543,1040449725315334290),(552,247613398103517339262421909510),(553,12684992654),(560,212942008510136900825406062598),(561,47521746761534239977301491585189609490),(566,13355924648407215857675),(577,2676402502711166334979181528907819815511736326),(580,23575640055607891937320966),(582,571983613147718156169251127322),(591,12885426203),(593,960678044181284150342656262176),(603,12470404365078758055954),(605,106115489833105),(606,12886147105),(616,1581152),(624,1657386792259289136),(626,35738154893344),(628,2951834876848168452110),(652,12618009843414642122777),(654,2147663886),(670,2398328957551801188366),(677,2028466290842674116885172300431375),(679,1558295504352788506),(691,136904701575337),(694,12987052816778052313120),(698,1558304301049856011),(700,53332488683552),(701,43432856993809),(705,30790016974870),(714,227),(716,413),(726,118761685942470),(756,432),(758,111829881547431942942285874),(763,420),(764,58830449360938),(769,199018785882147),(778,416),(780,424),(781,32438948806682),(782,2147696662),(786,127005942538390),(806,1675405039931916340),(809,53332220182560),(818,517972787932479526),(819,63779392733266),(832,53332488618016),(840,35738154827808),(843,3579082731498989117472),(845,126458401448087),(847,8486466158039661658246),(849,8486466157489234174016),(850,14315123789751604543522),(854,3449143),(855,34155991687204313848217632),(856,3514655),(857,3547451),(860,927820692035207190),(861,436899196801646618),(864,32989308600346),(867,75264192533143952200892568),(874,53332421566489),(877,14794739135668052885538),(884,1751932143837470730),(888,517946946456313882),(892,112443752355270242096021554),(894,968374536809668746),(895,12987016787981905428497),(897,3547447),(905,12987016787981637378080),(918,3285353),(927,50031738748950),(931,3514703),(938,12765628834200420999227),(942,3514711),(949,12986944727088460570656),(951,3514715),(956,8855405529915917942896),(960,14564319433),(969,75264524592565423122784444),(970,463919145969901590),(977,3416427),(978,517946396431958042),(979,108208048162776981355307078),(980,3408064),(981,409860005374984217),(986,1288077325875019802),(992,16107044891),(996,53330676514872),(1003,3449191),(1006,50031738748942),(1011,100065759461408),(1012,1504246261309030414),(1028,113262583201825),(1031,50032745381907),(1044,12885770273),(1052,1121530463204606041),(1070,98967590600800),(1095,284752808613717738307371589657),(1099,517973337956999210),(1104,819754099772031030),(1108,1085463729074946190),(1140,11437499287489785290790),(1148,927820693981757472),(1169,24832032869),(1171,869290946692645017),(1173,702645112874147868),(1175,12885639201),(1218,1121528812863414441),(1223,1288079525166710806),(1232,15435874331),(1233,1099008064873668765),(1241,3481959),(1245,9187577558973267247304),(1247,1121528264047395029),(1248,126454038577185),(1250,1080977166776877137),(1252,3547423),(1260,13651113095330674720818),(1262,1288079525166710798),(1263,10551974509357860085774),(1265,100065759412247),(1266,12886081569),(1267,16443400338),(1271,136903359135890),(1272,8486322025807343861928),(1274,12886179873),(1279,1121528814205984944),(1283,1121523864993988761),(1290,131955220938833),(1296,2810167),(1300,247614002861602096447494873094),(1302,869290946961080477),(1303,106114617548960),(1308,824241204979908742),(1311,1085473625686343855),(1312,11879686289),(1318,13825064987),(1323,157240632016910),(1324,1035913683047817277),(1334,9150670557827942449320),(1335,16443138194),(1337,126454307012635),(1346,3449203),(1348,113812742193290),(1349,132502963200105),(1360,96218408665226),(1370,11585073225236054728730),(1375,1080959577744744497),(1376,101167351906355),(1378,8486470663288824971398),(1388,1288108115019358233),(1389,1035933475129811008),(1394,106115020226720),(1395,12987016787981636993041),(1397,15503646887),(1405,7505387856700126030729720984199195),(1407,109412682498185),(1418,1040449725517127830),(1425,1080917242319331386),(1430,96768768704678),(1432,106115221397657),(1438,1085463728604979342),(1439,1121530462130856089),(1441,112443752355270242096283730),(1448,1288077325875019790),(1457,1121530463808970968),(1463,1044962122311000233),(1464,106115020095641),(1465,106115020071065),(1466,1396163716999209010),(1470,1277979),(1474,1288072926284955665),(1475,864774697379110967),(1480,12214255643),(1488,1049465169229701254),(1491,126451555524666),(1492,1035927977571672118),(1494,13892706443),(1499,199017712181283),(1501,1666466560019808338),(1503,12765664862997775466555),(1504,12766061192959392145467),(1506,13893034119),(1507,100617059221639),(1508,136903627759817),(1509,106394327428013047157358624),(1514,13892722831),(1523,864770300876505137),(1526,8006855301971831169081),(1529,69823399137573463825432678),(1531,869298093920854161),(1534,1085473625417654417),(1535,1085473625417687185),(1539,1630361895557636173),(1542,1040450275608019079),(1549,127008090284233),(1565,136904768413877),(1577,10551947485560669921312),(1584,1288072926284922897),(1585,1040449725315375251),(1594,11437499272096421175334),(1599,1121528813870399654),(1603,69521130766659259036942470),(1604,1035947225669755014),(1608,1540279456911474743),(1611,12322934001327489499150),(1613,1121515066753458342),(1617,98967590600762),(1618,1040449175492542598),(1619,864790096045736000),(1626,968375087236817043),(1630,85768148836410),(1631,12322906976431257542726),(1644,12987016787981905813536),(1645,12416573609),(1651,1121526065158389941),(1657,1121523315976298665),(1664,118761685573767),(1667,1121528813870317781),(1678,101167352152230),(1680,128104850071694),(1683,8855364996965891448886),(1689,13208386729564038815782),(1692,1000289707918863523600560095266),(1697,130303940485286),(1700,1035926881885814886),(1702,8486470661086043488339),(1705,1040455772025577647),(1707,75264635363083714307678375),(1719,127558852468911),(1730,1121523315305357481),(1731,62871780364736984255660168),(1743,15827824379233628250182),(1747,12765664862997775466522),(1748,11437499272096421175318),(1749,810742502202212376),(1752,927840490828922958),(1755,174),(1781,8523413693231168536719),(1784,1121530463808970936),(1802,1121528813870317752),(1825,103915124400186),(1828,111829881506892948957519927),(1839,85768417001505),(1853,16643981339),(1855,136903694672053),(1858,1121502421430018193),(1865,869298643206905946),(1875,66498041368780108440174737),(1877,7600743167640612773912),(1887,101167352111273)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2387273 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x68c0b5852d1a0d 0x274057c5d7015e 0x1eda04ec0010b2a 0x9043fb88b5045a) (w 0x1f0416c893a817b 0x20040d087fc817f 0x1edc270828317ce 0x16b41e480c38b32)) (q (w 0x13c435c40c98b86 0x30e32980c30302 0x433a864f0191 0x39fc10380b08193) (w 0x34415880bc81a3 0x13a403b807f0102 0x20143f8841f02c2 0x2f9c3fc88010ffa))) (q (q (w 0x23c55f828104fa 0x30406483110d5e 0x2fc00085c30186 0x200465f87fc811f) (w 0x5940d3874717ce 0xc442d683c9058e 0x263c03683a0817b 0x20043fe87f10ed6)) (q (w 0x1d1c28885150302 0x69c2ce877f0d62 0x30c2cc82c70ca6 0xc4432780bd0182) (w 0x2fc04786790ce2 0x404e8a1503fe 0x23e086829a80db 0x285447c40bd8ca6)))) (q (q (q (w 0x1b6036850f013a 0x36c205ec0bd003d 0x141c3bc86fd08fa 0x354c068805d010a) (w 0x39fc10385951a3a 0x22144ab8368817f 0x30e4e287c11232 0x2114410855102d9)) (q (w 0x9c37880c981ea 0x293439f81370f56 0x2714061847d119e 0x349c05f8db6804f) (w 0x177c036809d004e 0x19ac4d140bf8002 0x4ec2468d1d1a86 0x217446a85dd040e))) (q (q (w 0x43473f8db70bbe 0x1f7400b809a81b3 0x36406fc8bb006e 0x250448789311292) (w 0x405f88d510ee 0x2c468e40bf813a 0x39fc10385951bd6 0x349c23e80c281b3)) (q (w 0x27146db80d901aa 0x5c408940e38b56 0x1dbc071810d0382 0x405f80c1058e) (w 0x81c05640bf813a 0x27407bcdb701df 0x3ee05f800101f3 0x271406187ab1d55))))) (q (q (q (q (w 0x23e00f80eb011e 0x274000853501f6 0x7a061c0bf0a1e 0x31407a810b0c4a) (w 0x143c33780c30182 0x36da05fc001017e 0x3ee05f80c39ade 0x2522013c0271a4d)) (q (w 0x2504487893101be 0x9c084c8d510ee 0x9e036809d01f6 0x14d4047800101f2) (w 0x27400080270a1e 0x190c06588d4804f 0x17dc542867101c6 0x312047c0c30182))) (q (q (w 0x23c287801f0216 0x2fc01380c10186 0x14f2013c09d0002 0x141c07a86fd0156) (w 0x1741888077010a 0x165468e80b10b82 0x3dc73f8db7040e 0x36dc07780d880bb)) (q (w 0xe3c17a405d80ba 0x255c46286f107b6 0x1f0448c88df110a 0x3f405c881c810b) (w 0xea40c78e4301ea 0x1ac43a38551197a 0x22bc07582c70d02 0x23e46b886311a6)))) (q (q (q (w 0x6343bd82fb0ab9 0x1a0401b815b099a 0x58443989330ca6 0x2ae1048b9102ba) (w 0x9ec28585b904ed 0x1cfc16f807701ea 0x1ea058c5c30fba 0x2e44f1405980b2)) (q (w 0x21241b7855101ea 0x4dc3788681006e 0x16405888731172 0x1742ef808f0156) (w 0x8041478b2c806f 0x1ee02e808f03ce 0x118428380b513cd 0x26c12784eb01ea))) (q (q (w 0x1fc04084a7024e 0x2a1407a81910a0e 0x17dc329861d0d62 0x1ec0558059058e) (w 0x19c4327805b0866 0x1740428c1b006e 0x274000806d004e 0x1a04064861c806f)) (q (w 0x22d409b87ab0de2 0xdc48688cf149a 0x274036802700ba 0x37c49840378002) (w 0x235443b8941121e 0x1ec01b8db680f7 0x274036805d010a 0x14d405e40378002)))))) (q (q (q (q (q (w 0x9c02e80370a1e 0xde000809d00da 0x237c45780210f69 0x1f7203dc86311a6) (w 0x217c13f8bbf0a96 0x1dbc3ae86b11172 0x2ac3e04085858e 0x1dfc03d80850f6a)) (q (w 0xb1c3a386b10b32 0x1ee32985150a22 0x422042c0d51219 0x2a14491808500f6) (w 0x17401b80c10bee 0x2742d58001004e 0xa041bb402780da 0x17659188ce806f))) (q (q (w 0x4fa01bc317006d 0x9c011406d8102 0x92c37487ac80f7 0x1dac13385f306b2) (w 0x1dfc35885f90f46 0x1664163841f0f52 0x2064678ba711ba 0x2165e38d4d0181)) (q (w 0x116c6db8bbf0a9e 0x1cfc3ee876f01ea 0x2a2047c161058e 0x1e8c02a821f0026) (w 0x17dc3d4858f0fae 0x2454488886b122e 0x186a04ec0010cae 0x18ac11a866b1582)))) (q (q (q (w 0xa2c30388a90d16 0x261405b81d506de 0x36dc28785511cfe 0x194c34080f500ee) (w 0x274047873f0fba 0x4307808102c2 0x2c619c8cb4811f 0x23e03d808f0045)) (q (w 0x183c02f83df1049 0x17e499887311a6 0x30409783d10f4d 0x4c348803900be) (w 0x163c02a821f0622 0x234c30786571272 0x1c74486893310e6 0x1f5c16386b10b32))) (q (q (w 0x1ea43d189370bee 0x8c047807b0002 0x203c13383aa80bf 0x107c358830b07aa) (w 0xb1c32981a10d02 0x236c467805d11ba 0x16b2047c8d710c6 0x2f61fa83f1137e)) (q (w 0xe143aa89530821 0x2b1405a84a708c6 0x5c03f8bb700c6 0x1ac43b787a301ea) (w 0xb1c3d4873f0fba 0x18e04782f109d6 0x15c140821f02c9 0x17dc05b858f0fae))))) (q (q (q (q (w 0x244448c886b122e 0x195c08e8063122a 0x18e000808f02c2 0x36da05ac58f00ad) (w 0x18e02f807b00c6 0x100409283cf042d 0x5c08283850742 0x1f7435d8553008e)) (q (w 0x58434b8bbf0e7e 0x2a144918127011e 0xb1c2fb875d0ede 0x1ec03180c1095e) (w 0x2f41cc404780be 0x4740dc816f1266 0x145409140638002 0x163c60380630182))) (q (q (w 0x1f5c3d18db71272 0x143c26687470eba 0xb1c2fb87a90efe 0x24ec2cc86530d02) (w 0x11c49b89c5121a 0x11e011805f00f6 0x36dc0e080850ea9 0xb1c30e876f01ea)) (q (w 0x434498890f11aa 0x1ec0238023128e 0x26fc1fa83b0808f 0x3d407e850707da) (w 0x143c266861d0182 0x843b58cd90f6a 0x233c46f88af01d6 0x195c46b886311a6)))) (q (q (q (w 0x1d1c35885990efe 0x2ac0c84021858e 0x22e449d806d0136 0x21cc49989c5121a) (w 0x234a02fc2c70d62 0xc12031c60f0102 0x1be411e859b0616 0xdc41b987cf0dda)) (q (w 0x40c0ad83c50702 0x52415d87a5156a 0x2740ba8267176e 0x4c407a80170182) (w 0x195c0b0873f0fba 0x2a14163876f0d62 0x1e8c2f486b30bee 0x18c30780010f52))) (q (q (w 0x40c05088248103 0xd8c25b850f0a6a 0x21625388b909d6 0x21406084b303f1) (w 0x56c32184cb0ea6 0x11b401c89d90c82 0x24e41ed82bb0b1e 0x21cc499890d1172)) (q (w 0x1ab40318081126e 0x1ea43d185f7150a 0x16404d40398002 0x2edc55a83730906) (w 0x1acc163876f02ea 0x5c07a81610bd2 0x2ad202cc7dd0e7e 0x22d448b8037016a))))))) (q (q (q (q (q (q (w 0x2454488891910d6 0x58409880c100b2 0x1ac42cc871d0cae 0x17a435982c70ede) (w 0x1e8c01c802100be 0x11c03d80010f52 0x1c442e40218046 0x25240de8233023e)) (q (w 0x30404d88030a6a 0x42c083807d1096 0x1cfc3ee813701ea 0x243c49888bb0fce) (w 0x8446a88771282 0x3afa010c001008e 0x172402b40398686 0x165405740478b62))) (q (q (w 0x27fc30388a080b3 0x385403a86c70696 0x17e2eb801f0ace 0x18e4dd84a71775) (w 0x1d610a81cb01d1 0x20045fb8e851d25 0x25c6db898f063a 0x1ee16386b10d72)) (q (w 0x1c540a782cb06f9 0x29c1e282750106 0x36dc0e682350492 0x99c3d286f100ee) (w 0x1ac41c681610fba 0xae4014807d858e 0x6fc05c80248103 0x281c422836f018e)))) (q (q (q (w 0x101437883510a6a 0x243c4358a4d1042 0xf8c040890d1222 0x3d408580fd0182) (w 0x2072012c02300f6 0xe143fc841104d6 0x235c0348c611b6e 0xb1c358826710c6)) (q (w 0x52c06689ee80f7 0xd446c28507181a 0x30440e850f07c6 0x3d408580fd060a) (w 0x234c467806d00f6 0x9446b886311aa 0x45a012c2c70d62 0x29340ac88730032))) (q (q (w 0x187439f83011cf6 0xaec2fb86ad0a3a 0x76c18a813480f7 0x2444487840506fa) (w 0x1c54372807d123a 0x92402283c50766 0x1f743d286f1039a 0x1ab42d5838d02c2)) (q (w 0x41c08182bb0bee 0xa4c5b8813c80fb 0x2060e18927145e 0x278c01588011b6e) (w 0x30403e8931121a 0x16ac04a807b0216 0x128a015c0250046 0x2ec03483ab04c6))))) (q (q (q (q (w 0x15b43b5806d04ce 0x238c46a88d3119e 0x9401588d710c6 0x1664163877f0d62) (w 0x12ec15e4025812a 0x22e40a387dd070e 0x960128095115e 0x221441b82451029)) (q (w 0x56403a83008057 0x64036c2bb1b52 0x2fda03dc04300eb 0x91419a407d8852) (w 0x1f7432089e30b1a 0x2c5425380950576 0x2a1407a80d300ee 0x122c22840838bee))) (q (q (w 0x234c3fc815f0aa6 0x41c081808d0106 0x129c2fb8a85024e 0x194c2bc843b162a) (w 0x1ac40c88a57021a 0x3d40698077058e 0x42c060802d0a1e 0xe1c7534083804a)) (q (w 0x15e42a880830126 0x5140c88a57021a 0x318c06687d30d62 0xfa42cc82c70016) (w 0xb458a850f087e 0x42c06080d300ee 0x432005c02501ea 0xf9c287847101ca)))) (q (q (q (w 0x145c0624083805a 0x20c060861d021a 0x147430e80771cf6 0x194a005c00b004a) (w 0x2072042c51d030e 0x14d403b89e313ba 0x3f4060802d01a6 0x23a2046c0f50216)) (q (w 0x30406a88d300ea 0x187403b80430106 0x16ac04a808d0a3a 0xb1c358802508ae) (w 0x2e00585f70d5a 0x16ac016852d17e5 0x1d606a88b88087 0xb422b85ab012a))) (q (q (w 0x2c04a8025003e 0x9145be400b8046 0xa1c0f68010804b 0x65c1d7828d0526) (w 0xaec2c183110107 0x66c04a81d90216 0xa4c09e408d800a 0x28b45b989270022)) (q (w 0x2043fc4011832e 0x23446a81a90252 0x251a005cdb70016 0x2c011400d801a) (w 0x2dcc0a783ac8017 0x1e4127881b037e 0xe1c5fb87f7064e 0x1aec3bf8077002e)))))) (q (q (q (q (q (w 0x16640a381b50e7e 0x217c45e8db7014e 0x2545c888b9118a 0x18f426584b680f3) (w 0x58401440818c82 0x6fc4938d48811b 0x24e4288b7302d2 0x21f449b882d080a)) (q (w 0x10d40404097929e 0x1f1c3a786f906fa 0xc2d082db0e2a 0x73411c863d078a) (w 0xaec3d2858f0492 0x1ed42fb8a850de2 0x41c08182c70d62 0x25c011809b8c3a))) (q (q (w 0x1e4046861d01fa 0x29c01a800b071a 0x24c4e040799b6e 0xd240e28daa811b) (w 0x20c1c68351069e 0x28c00888588127 0x20c188808b0126 0x6940cf80050336)) (q (w 0x20c451683548023 0x4404181970256 0x29c0cf808d034a 0x460058db700f2) (w 0x73402282490065 0x5c37887a50206 0x29cc122882c8067 0xb543a980810b1e)))) (q (q (q (w 0x42c08380fd0056 0x54c15d800b0c1e 0xc02015c15902c2 0x2a14015803b07e6) (w 0xaec14a85f70d5a 0x186a015c011006a 0x64403b8275046a 0xaec01582710d62)) (q (w 0x2e42015c011052a 0x13c4514403b812a 0x194c262843907f6 0x225c2fc86651a66) (w 0x8d40fa84750272 0xaf413a82770062 0x6445c28077002e 0x1ac43eb803b0c3a))) (q (q (w 0x2ea43fb82c70bee 0x25401588c1117a 0x4414a80350016 0x25401289e28057) (w 0xae0158022804b 0x28fc680866f14d9 0x18ac1b78ba11a42 0x9dc11a80530d82)) (q (w 0x644060807704ea 0xb1c30e86b10216 0xc60058295012a 0xd65ff8cdb00f9) (w 0x216201dca8b112d 0x2ffc5fe892b0572 0x2cf40fa82ff0622 0x17dc28e86ad00ee))))) (q (q (q (q (w 0xc40a98161004a 0xd404a8146804b 0x36dc008802b004a 0xae0198190804b) (w 0x27c2012c02509a1 0xeb45728cdb0266 0x2c04a82950106 0x44018cdb7032e)) (q (w 0xfe41eb4011804a 0x3ac66c81670fd2 0x235c467808f00ba 0x1d1c2cc877f11aa) (w 0xe140c688df058e 0x1244578103020e 0x9643188dd174e 0xb2469983fb07b1))) (q (q (w 0x17e2019c8dd11b6 0xbdc2a381dd0476 0xbe431e86410102 0x1cdc01284570066) (w 0x40c00183b30e9e 0x218c46b810b020e 0x2a143eb88af11b6 0x23745d380490bee)) (q (w 0x235404780288007 0x2d0a012c00b0022 0x150c2a982630a46 0x10341d583270dfe) (w 0x234c1dc80690f9a 0x1474035802508ae 0x235c5d380490006 0x237446a88db10c6)))) (q (q (q (w 0x17dc54285990efe 0x4446f800b012a 0x15b447140038046 0x301c1e2826b073a) (w 0x336403f87f9099a 0x235c46780eb0af6 0x1dfc46e88d510c6 0x237c30a87a30b32)) (q (w 0x207416386b10322 0x22bc001861d01fa 0x440058ba7012a 0xb241e48006804b) (w 0x225c1c08d388067 0x53c11a803f0596 0x7dc13b82791542 0x235c012803303ea))) (q (q (w 0x237c46e88db10c6 0x1874081810701ea 0x1dc45787b50182 0xb1c35880030322) (w 0x8c00580950022 0xc4459840039b6e 0x36dc13588e30116 0x6a472f81290ff2)) (q (w 0x237c00180050336 0x2c00888d511b6 0x960388b2c8007 0x17cc1eb804d0709) (w 0x11d42fd8681112e 0xfec2e186310c56 0x940fa82c91a66 0x36dc14a8245107e)))))))) (q (q (q (q (q (q (q (w 0x41c07e8103103a 0x22bc46d886311ae 0x17dc3eb88dd11aa 0xc04a86150f46) (w 0x440058023174e 0x8d401d8d32804b 0xa5413b827503ea 0x9428e80771b6e)) (q (w 0x1f5c46e88db0046 0xc00580110bee 0x325a001c0030062 0x2e03f81910096) (w 0x36da008cd871b6d 0x103c6db40259aae 0xce6798db68063 0x36da01ac1d51b6d))) (q (q (w 0x71c6db403b96de 0xe601c8db6807f 0x36da022c0d11b6d 0x140cd404980be) (w 0x13625782908097 0x16a029c0030041 0x16e5e48067137e 0x1762d0859b0c79)) (q (w 0x1ed400c81cb001d 0xaa007cb5111d2 0xdc408386a5078e 0x1f240b28091049a) (w 0x2a1402e85e91392 0x50a015c2bb0bee 0xdcc1b882130396 0x1c0c272816518ea)))) (q (q (q (w 0x17dc542805d0bd2 0x288417f405f8576 0x18f407f866680d3 0x232a03cc5f7150a) (w 0x22403ec0030042 0x2c0ad407f8006 0xb1c3a385e91392 0x20e00180888103)) (q (w 0x1be2044c0030001 0x1b418987c70b1e 0x1ed45ba83c702ba 0x17a438189c90216) (w 0x1b62fb8a850576 0x23b447a849f0135 0x52045c00311e6 0x143c29a881d0632))) (q (q (w 0xc46588d710c6 0xbc0dd8164802b 0x199c17982b3095a 0xf2432186650c7a) (w 0xf0400a85ad1376 0x2a14163805b1792 0x236c46b88630bee 0xc46588dd174e)) (q (w 0x193200ac8d311be 0x133c03583b90f9a 0x2d443da82b31922 0x1042f684af00f2) (w 0x17a44e482f1002a 0x17dc54282c70eba 0x2e9c46d88630cae 0x22446a88d311ba))))) (q (q (q (q (w 0x24e40b083a4802b 0xaec02e88810056 0x2e1a017c5f7150a 0x13944dd81610a6a) (w 0x18f402b86430152 0xaec02e86570b1e 0x1c7401b85f7150a 0x41c24440798b32)) (q (w 0x277c3d280b30206 0x1e449b89a1131e 0x1742f489c90006 0xbc2fb8a850576) (w 0x2362cc871d006e 0x180c43985470f49 0xbc04681cd024e 0x2a142cc871d006e))) (q (q (w 0xbe30a87a30bee 0x1f0402a838f0de1 0x22144b2896b05ba 0xaec02e86150f46) (w 0x251a01bc5f7150a 0xbc43b894500f2 0xdc22b80031792 0x24e2017c6570116)) (q (w 0x314c00c81cb00da 0xbc0208b5111d2 0x1c0c4e482f10116 0x5404486570bd2) (w 0xc010808a802b 0x24ba00ac01500fe 0x504041858f1c92 0xc00a804b1052)))) (q (q (q (w 0x10200ac5f7150a 0x2400a400f801e 0x2f545e540198006 0xbe01680430a1e) (w 0x42c5a8807b0f69 0x1b6020803791d2 0x16ac17883e1005e 0x1c0c4e485990efe)) (q (w 0x684014402f8bd2 0x2041d0407987f2 0x3364266806500f2 0xbc47383370e26) (w 0x1dfc477886711da 0xb1c3a385990f6e 0x542ca801911ee 0xbe00188f51196))) (q (q (w 0xa2004c0030011 0x12c15d810b009a 0xc465802f0012 0x2b6440e402f802a) (w 0x165403e83350086 0x23542f489c9002a 0x6400a859507a6 0x115c175802880cb)) (q (w 0x542d5807d0216 0xbc402088d510c6 0x2b9c3f6406580ca 0x143c5f6883117aa) (w 0xf4c01683350086 0x10c00180268087 0xc642cc877f05e2 0x242ca85ab00be)))))) (q (q (q (q (q (w 0x1b400a802f00ca 0x17a438189c905e2 0x2600a80650b56 0x64497810b0099) (w 0x20c15d804b0006 0x73a004c0230012 0x390c328868b0c0a 0x11d42a880cf1946)) (q (w 0x58c28786530af2 0x224038800308ae 0x5646a807d0012 0x104161810b0109) (w 0x115c0b1817b0a1e 0x22400482f10042 0x5446a80031196 0x58c28781e8802b))) (q (q (w 0xc465805308ae 0x5604480150012 0xac4a340198116 0x17c0e581f700aa) (w 0x1e8c2f4870318ea 0x2a1415d805d0c2a 0x14d400740278bee 0xf6c348816306e6)) (q (w 0x2204087882f0042 0x1c0c4e482f10006 0xaec02e85e90d66 0xc6418985f7150a) (w 0x195c00a8027062e 0x3e004860f0112 0x15c015c0e101b9 0x1f5c2f486b30b1e)))) (q (q (q (w 0x17dc54282bb00ba 0x115c0b1402f862e 0xdc02080210a6a 0x27241788003105a) (w 0x9c18c85e90e06 0x183c0448657002a 0x5ca01bc0190012 0x1be40e587cb0e5a)) (q (w 0x3c01b858f005e 0x183c0138313062e 0x17dc54287d70cae 0x5415d80890012) (w 0x4c015400f8032 0x1f5c2f486b30b1e 0xaec02e86150f46 0x4e18b85f7150a))) (q (q (w 0x37c2007c00f0045 0x7d43288c750622 0x165401985bd0422 0x8c00cc5d700e2) (w 0x542f48703001e 0x1462007c0890012 0x235440e810100d2 0x1c046cf8824802b)) (q (w 0x10400a8019111e 0x834673860500ce 0x143c20383110696 0x8443288b631be2) (w 0x16ec01d81f50792 0x1c417885950b7a 0x5600480890bae 0x8dc44b825306cd))))) (q (q (q (q (w 0x1be410f87cb0db6 0x6cc4798adb05ae 0x17a4359886711ea 0x17dc542805d0fae) (w 0x9e041800e8033 0x12c2f4870316e9 0xae01382bb001e 0xd9c0e680130281)) (q (w 0xaec01580190722 0xc2f486b3004e 0x22432b80090c1e 0x54011800f001a) (w 0xe143e740098046 0x4142a985751686 0x17dc5428697095e 0x18c283400f8e7e))) (q (q (w 0x3d400780411792 0x6d445c806b0e7e 0x22ec42f88af0cae 0x1dbc5d488c3003e) (w 0x17dc54288c1058e 0x42009c0090112 0x3cc0e481eb1482 0xf040378aff0023)) (q (w 0x16c00383df018e 0x3c22980c11792 0x3d400b80771082 0x329c39f87dd080a) (w 0x23bc47a88ed15b6 0x195c00188cb10ce 0x4c01481110072 0x3e04482c70ede)))) (q (q (q (w 0xb240fa80f11a39 0x90a00ac2e50792 0x295c0e4838b018e 0xf0400a807717aa) (w 0xc5e4805b07be 0x4c08880391946 0x9468e40158112 0x18ec40e8643068a)) (q (w 0x5406084af0daa 0xa408888d5174e 0x2a142f489c90026 0x4200ac0890bee) (w 0x461e080c700de 0xd944268837008d 0x444298a590b1e 0xf7c003803d0792))) (q (q (w 0x195c0018bc900b6 0x3d42fb87d7178a 0x1dc01a84530e7e 0xdd401c81110fba) (w 0x4c0148161016e 0x1e00a800f0112 0x1c0608bc10d3d 0x2f1400a87dd00ee)) (q (w 0xb1c3b780130052 0x1dbc57d8da6800f 0x1e8c2fb8a85058e 0x8a007c4af0c2a) (w 0xb403a4007800e 0x16ac22b8009003e 0xc0be4011800e 0x11403b8bd50fba))))))) (q (q (q (q (q (w 0xa40568e7f1a3a 0x4408d8aeb0112 0x24ba003c023000e 0x163c34f8419001e) (w 0x144f2814117aa 0x8c007c04b178a 0x7640418003001a 0x762006c009000e)) (q (w 0x3400180090036 0x321c5444007800e 0x64c4ee809e801b 0x2400f80da8023) (w 0x115c01180030002 0x31c3c94013800e 0x11d40f481cf1c86 0x143c01c88d50ca6))) (q (q (w 0x115c00181630f02 0x5600380130112 0x35c0188c3b03dd 0x346448061003a) (w 0x360038bc50d3e 0xd421580b11471 0xb9404c846f0d36 0x340f8852d0926)) (q (w 0x42006cbc5000e 0x7c404380c1014a 0x58c0068077002a 0xe422b80070006) (w 0x3b2008c0130112 0x124c314817f0cde 0x2eb400886050362 0x4c01c8bc5001a)))) (q (q (q (w 0x224003800302c6 0x165463f400d88ae 0x2bac00380890023 0x20a2006c013001a) (w 0x7640018083001e 0x42007c009001a 0x1c044800f15d6 0x8c004800d03b2)) (q (w 0xc01088b0800f 0x29ba006c0070012 0xd1459f803f065e 0x5c027824f103e) (w 0x127c30e819101ea 0x143c00088ef10ce 0x46c47985f70fae 0x1e8c603800b0006))) (q (q (w 0x1ea434086b10e8e 0x46c56d82c70ca6 0xcdc47a88e711ee 0xc4768003000e) (w 0xc0038021001a 0x20e43ca40018046 0xca42e180f514de 0x7d42d8830d0612)) (q (w 0xd1441486650b1e 0x26cc40483d1097a 0x12c00181410c32 0x40ec8089000e) (w 0x814186400b8012 0x2c011400d822a 0x3e00189e48017 0x1c575800d1949))))) (q (q (q (w 0x12f41a2800b000a 0x2400081d90006 0xc25e40018112 0x7d464d8d1c800b) (w 0x143c33c85c30b6a 0x8c30c89b301ce 0xd141ef80c10d46 0x239c45888ed11e6)) (q (w 0x24001886711de 0x1c029400b800e 0x2e044800b001b 0x2c473827311d5) (w 0x2e0068003000e 0x2400180c30091 0x2c04480010bae 0xab4414400b8046))) (q (q (w 0x65c000807300a2 0xc4fa800903b2 0x141a2814107a2 0x12c044800903b2) (w 0xc00580071012 0x22400380588007 0x3c01180010006 0x16)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h23 h31 h55 h59 h61 h79 h95 h97 h112 h119 h125 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have good : Claims4 f s2387273 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3908 u109 109),(R u1 Z8 1),(R u1 Z8 1)⟩,Z950,(R u34 Z1812 34),(R Z2778 u62 62)⟩,⟨⟨(R u15 Z318 15),(R Z4007 u117 117),(R u15 Z318 15),(R u15 Z318 15)⟩,Z1200,Z2021,(R u126 (R u125 Z3210 125) 126)⟩,⟨⟨Z522,(R Z4085 u112 112),Z522,Z522⟩,(R (R Z1367 u31 31) u59 59),Z2205,Z3578⟩,⟨Z721,(R u126 Z1539 126),Z2453,Z3760⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3928,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z997 82),Z1867,Z2897⟩,⟨⟨Z391,(R Z4026 u23 23),Z391,Z391⟩,Z1226,(R Z2058 u112 112),Z3319⟩,⟨⟨(R Z560 u79 79),(R Z4115 u112 112),(R Z560 u79 79),(R Z560 u79 79)⟩,Z1404,Z2236,Z3617⟩,⟨(R u15 Z782 15),Z1643,(R u34 (R u18 Z2561 18) 34),Z3800⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3946,(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R Z1071 u93 93) u117 117),(R u34 Z1922 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u1 Z423 1),Z4044,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1256,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3432⟩,⟨⟨Z610,(R Z4133 u112 112),Z610,Z610⟩,Z1428,Z2281,Z3682⟩,⟨Z817,(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z3837⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3984,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1120 82),(R Z1979 u55 55),(R Z3092 u59 59)⟩,⟨⟨(R Z483 u2 2),(R (R Z4062 u93 93) u121 121),(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1319 82),(R u98 Z2157 98),Z3496⟩,⟨⟨(R u15 Z634 15),Z4150,(R u15 Z634 15),(R u15 Z634 15)⟩,Z1455,(R u126 Z2374 126),Z3725⟩,⟨(R u82 Z901 82),Z1778,Z2690,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3912,(R u65 Z26 65),(R u65 Z26 65)⟩,Z962,(R u98 Z1828 98),Z2795⟩,⟨⟨Z332,(R Z4011 u121 121),Z332,Z332⟩,Z1211,Z2028,(R u126 Z3221 126)⟩,⟨⟨(R u15 Z530 15),Z4099,(R u15 Z530 15),(R u15 Z530 15)⟩,(R (R Z1389 u95 95) u123 123),(R Z2220 u123 123),Z3587⟩,⟨(R u15 Z726 15),(R u126 Z1545 126),Z2459,Z3765⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3932,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1007 82),Z1877,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z400,(R Z4030 u23 23),Z400,Z400⟩,Z1230,Z2065,Z3327⟩,⟨⟨Z581,(R Z4119 u117 117),Z581,Z581⟩,Z1411,Z2245,Z3632⟩,⟨(R u15 Z786 15),(R (R Z1654 u95 95) u128 128),(R u98 (R u82 Z2587 82) 98),Z3808⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z3951 u109 109),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1081 18),(R u98 Z1938 98),Z2981⟩,⟨⟨(R u65 Z437 65),Z4048,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1287 u93 93) u121 121),(R u34 Z2122 34),Z3458⟩,⟨⟨Z614,(R Z4137 u112 112),Z614,Z614⟩,Z1433,(R Z2297 u61 61),Z3688⟩,⟨(R (R Z828 u79 79) u112 112),Z1746,Z2654,Z3845⟩⟩,⟨⟨⟨Z282,Z3988,Z282,Z282⟩,Z1158,Z1991,Z3111⟩,⟨⟨Z498,Z4068,Z498,Z498⟩,(R u82 Z1328 82),Z2166,Z3517⟩,⟨⟨(R (R (R Z667 u79 79) u93 93) u109 109),Z4156,(R (R (R Z667 u79 79) u93 93) u109 109),(R (R (R Z667 u79 79) u93 93) u109 109)⟩,(R (R Z1470 u31 31) u61 61),(R u63 Z2385 63),Z3735⟩,⟨(R u82 Z907 82),Z1790,Z2697,Z3885⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3916,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z969,(R u98 Z1839 98),Z2871⟩,⟨⟨Z345,(R Z4017 u23 23),Z345,Z345⟩,Z1215,Z2034,(R u63 Z3269 63)⟩,⟨⟨Z541,Z4106,Z541,Z541⟩,Z1394,Z2224,Z3595⟩,⟨(R (R u15 Z748 15) u31 31),Z1618,Z2511,Z3787⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3936,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1012 82),(R (R (R Z1904 u97 97) u109 109) u117 117),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z404,Z4035,Z404,Z404⟩,Z1236,Z2077,Z3337⟩,⟨⟨Z594,(R (R Z4124 u109 109) u112 112),Z594,Z594⟩,Z1415,Z2257,Z3639⟩,⟨Z791,(R u34 (R u1 Z1663 1) 34),(R (R Z2615 u55 55) u59 59),Z3816⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3955,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1089 18),(R u98 Z1948 98),(R u126 Z3004 126)⟩,⟨⟨(R u65 Z446 65),(R Z4054 u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1297 18),(R u34 Z2132 34),Z3464⟩,⟨⟨Z618,Z4142,Z618,Z618⟩,Z1439,Z2329,Z3704⟩,⟨(R u18 (R u1 Z840 1) 18),Z1763,Z2670,Z3854⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3996,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1177 u95 95) u119 119),(R (R Z2009 u111 111) u119 119),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R Z507 u66 66),Z4072,(R Z507 u66 66),(R Z507 u66 66)⟩,Z1341,Z2179,Z3553⟩,⟨⟨Z694,(R Z4162 u121 121),Z694,Z694⟩,Z1501,(R u63 Z2394 63),Z3741⟩,⟨(R u82 Z914 82),(R Z1795 u97 97),Z2719,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z3922 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z981 18),Z1852,(R Z2880 u55 55)⟩,⟨⟨Z363,(R Z4022 u23 23),Z363,Z363⟩,Z1222,Z2044,(R u63 Z3273 63)⟩,⟨⟨Z548,Z4110,Z548,Z548⟩,Z1400,Z2230,Z3602⟩,⟨(R u15 Z778 15),(R Z1628 u31 31),(R (R (R Z2539 u97 97) u117 117) u121 121),Z3793⟩⟩,⟨⟨⟨Z185,Z3942,Z185,Z185⟩,Z1043,(R u34 Z1911 34),Z2932⟩,⟨⟨(R u1 Z415 1),(R Z4040 u109 109),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1247,Z2088,Z3385⟩,⟨⟨Z599,(R (R Z4128 u109 109) u117 117),Z599,Z599⟩,Z1424,Z2269,Z3651⟩,⟨Z796,(R u34 (R Z1729 u2 2) 34),Z2630,Z3829⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3959,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1109 82),Z1959,Z3085⟩,⟨⟨(R u65 Z452 65),(R Z4058 u93 93),(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1305 18),(R u98 Z2148 98),Z3489⟩,⟨⟨(R u15 Z630 15),Z4146,(R u15 Z630 15),(R u15 Z630 15)⟩,Z1444,Z2342,Z3719⟩,⟨(R u82 (R u65 Z866 65) 82),Z1768,Z2679,Z3866⟩⟩,⟨⟨⟨(R u15 Z302 15),(R Z4000 u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,(R (R Z1181 u95 95) u119 119),Z2016,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z516,(R Z4076 u121 121),Z516,Z516⟩,Z1355,(R Z2195 u59 59),Z3572⟩,⟨Z715,Z1508,(R u63 (R u15 Z2401 15) 63),Z3747⟩,⟨Z937,(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61),(R Z3902 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3909 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z952,(R u34 Z1813 34),(R Z2779 u62 62)⟩,⟨⟨(R Z323 u23 23),(R Z4008 u117 117),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1202,Z2025,(R u126 (R u125 Z3211 125) 126)⟩,⟨⟨(R u15 Z524 15),Z4091,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1369,Z2211,Z3579⟩,⟨Z722,Z1540,Z2456,Z3762⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3929,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z998 82),Z1868,Z2898⟩,⟨⟨Z392,(R Z4027 u23 23),Z392,Z392⟩,Z1227,(R Z2059 u112 112),Z3321⟩,⟨⟨(R Z564 u79 79),Z4116,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1406,Z2240,Z3618⟩,⟨(R u15 Z783 15),Z1646,(R u98 (R u82 Z2577 82) 98),Z3803⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3947,(R u1 Z205 1),(R u1 Z205 1)⟩,(R (R Z1074 u93 93) u117 117),(R u98 Z1932 98),Z2965⟩,⟨⟨(R u1 Z424 1),(R Z4045 u117 117),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1259,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3437⟩,⟨⟨Z611,(R Z4134 u112 112),Z611,Z611⟩,Z1429,Z2283,Z3683⟩,⟨Z820,(R u98 Z1740 98),Z2647,Z3839⟩⟩,⟨⟨⟨Z244,(R Z3985 u93 93),Z244,Z244⟩,(R u82 Z1121 82),(R Z1982 u55 55),(R Z3093 u59 59)⟩,⟨⟨Z486,(R Z4063 u93 93),Z486,Z486⟩,(R u82 Z1322 82),(R u98 Z2158 98),Z3498⟩,⟨⟨Z637,(R Z4153 u117 117),Z637,Z637⟩,Z1464,(R u126 Z2375 126),Z3726⟩,⟨(R u82 Z902 82),Z1780,Z2691,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3913 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,Z964,(R u98 Z1829 98),(R u126 Z2799 126)⟩,⟨⟨Z333,(R Z4012 u121 121),Z333,Z333⟩,Z1212,Z2029,(R (R u126 Z3229 126) u128 128)⟩,⟨⟨(R u15 Z531 15),Z4103,(R u15 Z531 15),(R u15 Z531 15)⟩,(R (R Z1390 u95 95) u123 123),(R (R Z2221 u111 111) u123 123),Z3589⟩,⟨(R u15 Z729 15),(R u126 Z1546 126),Z2460,Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3933,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1008 82),Z1882,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z401,(R (R Z4031 u23 23) u121 121),Z401,Z401⟩,Z1231,Z2067,Z3328⟩,⟨⟨Z588,Z4120,Z588,Z588⟩,Z1412,Z2247,Z3633⟩,⟨(R u15 Z787 15),(R (R Z1655 u95 95) u128 128),Z2594,Z3809⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3952 u112 112),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1083 18),(R u98 Z1942 98),(R Z2990 u62 62)⟩,⟨⟨(R u65 Z440 65),(R Z4050 u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,(R u34 Z2125 34),Z3460⟩,⟨⟨Z615,(R (R Z4138 u112 112) u121 121),Z615,Z615⟩,Z1436,(R Z2299 u61 61),Z3691⟩,⟨(R u18 (R u1 Z833 1) 18),Z1751,Z2655,Z3847⟩⟩,⟨⟨⟨Z287,Z3993,Z287,Z287⟩,Z1161,(R (R Z2005 u111 111) u119 119),Z3112⟩,⟨⟨Z501,(R Z4069 u109 109),Z501,Z501⟩,(R u82 Z1329 82),Z2170,Z3521⟩,⟨⟨(R (R (R Z668 u79 79) u93 93) u109 109),(R Z4158 u117 117),(R (R (R Z668 u79 79) u93 93) u109 109),(R (R (R Z668 u79 79) u93 93) u109 109)⟩,(R (R Z1471 u31 31) u61 61),(R u63 Z2388 63),Z3737⟩,⟨(R u82 Z909 82),Z1791,Z2699,Z3886⟩⟩⟩,⟨⟨⟨⟨Z88,Z3918,Z88,Z88⟩,(R u18 Z971 18),(R u98 Z1840 98),Z2872⟩,⟨⟨(R Z347 u79 79),(R (R Z4018 u23 23) u93 93),(R Z347 u79 79),(R Z347 u79 79)⟩,Z1216,Z2040,(R u63 Z3270 63)⟩,⟨⟨Z542,Z4107,Z542,Z542⟩,Z1395,Z2226,Z3596⟩,⟨(R (R u15 Z749 15) u31 31),Z1620,Z2512,Z3789⟩⟩,⟨⟨⟨Z172,(R Z3937 u121 121),Z172,Z172⟩,Z1021,Z1905,(R Z2911 u128 128)⟩,⟨⟨Z405,Z4036,Z405,Z405⟩,Z1239,Z2080,Z3339⟩,⟨⟨Z595,(R Z4125 u109 109),Z595,Z595⟩,Z1418,Z2258,Z3641⟩,⟨Z792,(R u34 (R u1 Z1666 1) 34),(R (R Z2616 u55 55) u59 59),Z3817⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3956 u117 117),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1094 18),(R u98 Z1950 98),(R u126 Z3010 126)⟩,⟨⟨(R u65 Z447 65),(R (R Z4055 u93 93) u109 109),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1299 18),(R u34 Z2134 34),Z3465⟩,⟨⟨(R u15 Z621 15),(R Z4143 u117 117),(R u15 Z621 15),(R u15 Z621 15)⟩,Z1440,Z2330,Z3706⟩,⟨(R u82 (R u65 Z859 65) 82),Z1764,Z2671,Z3858⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z3997 u109 109),(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1178 u119 119),(R (R Z2010 u111 111) u119 119),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z509 u66 66),Z4073,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1343,Z2185,Z3560⟩,⟨⟨Z695,Z4163,Z695,Z695⟩,Z1502,(R u63 Z2396 63),Z3742⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1796 u97 97),(R (R Z2721 u55 55) u61 61),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3923,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z982 18),Z1854,(R Z2881 u55 55)⟩,⟨⟨Z382,(R Z4023 u23 23),Z382,Z382⟩,Z1223,Z2047,(R u63 Z3274 63)⟩,⟨⟨Z554,(R Z4111 u121 121),Z554,Z554⟩,Z1401,Z2231,Z3613⟩,⟨(R u15 Z779 15),(R Z1629 u31 31),(R u34 (R u18 Z2551 18) 34),Z3794⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3943 u23 23),(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1044 u23 23),(R u34 Z1916 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u1 Z417 1),(R Z4041 u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1248,Z2094,Z3417⟩,⟨⟨Z600,(R Z4129 u109 109),Z600,Z600⟩,Z1425,(R Z2270 u112 112),Z3661⟩,⟨Z797,(R u98 Z1735 98),(R (R Z2641 u119 119) u123 123),Z3830⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3981 u23 23),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1113 82),Z1962,Z3086⟩,⟨⟨Z455,(R Z4059 u93 93),Z455,Z455⟩,(R u18 Z1306 18),(R u98 Z2151 98),Z3491⟩,⟨⟨(R u15 Z631 15),(R Z4147 u121 121),(R u15 Z631 15),(R u15 Z631 15)⟩,Z1446,Z2344,Z3721⟩,⟨(R u18 Z891 18),Z1769,Z2680,Z3868⟩⟩,⟨⟨⟨(R u15 Z305 15),Z4004,(R u15 Z305 15),(R u15 Z305 15)⟩,Z1182,Z2018,(R Z3123 u128 128)⟩,⟨⟨(R u15 Z517 15),Z4077,(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1363 u31 31) u59 59),(R Z2196 u59 59),Z3574⟩,⟨Z718,(R Z1525 u62 62),(R u63 (R u15 Z2402 15) 63),Z3749⟩,⟨(R Z938 u23 23),(R u34 Z1802 34),Z2753,Z3903⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3910,(R u65 Z24 65),(R u65 Z24 65)⟩,Z960,(R u98 Z1826 98),(R u126 Z2793 126)⟩,⟨⟨Z329,Z4009,Z329,Z329⟩,(R Z1205 u23 23),Z2026,(R u126 (R u125 Z3212 125) 126)⟩,⟨⟨(R u15 Z525 15),Z4095,(R u15 Z525 15),(R u15 Z525 15)⟩,Z1375,(R (R Z2217 u111 111) u123 123),Z3582⟩,⟨Z723,(R u126 Z1541 126),Z2457,Z3763⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3930 u109 109),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z999 82),Z1872,Z2901⟩,⟨⟨Z395,(R Z4028 u23 23),Z395,Z395⟩,Z1228,(R Z2063 u112 112),Z3323⟩,⟨⟨Z565,Z4117,Z565,Z565⟩,Z1407,Z2241,Z3619⟩,⟨(R u15 Z784 15),Z1649,(R u98 (R u82 Z2583 82) 98),Z3805⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3949,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1076,(R u98 Z1936 98),Z2968⟩,⟨⟨(R u1 Z426 1),Z4046,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1264,Z2117,Z3445⟩,⟨⟨Z612,(R Z4135 u112 112),Z612,Z612⟩,Z1430,Z2285,Z3684⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1742 98),Z2652,Z3841⟩⟩,⟨⟨⟨Z275,(R Z3986 u93 93),Z275,Z275⟩,Z1126,(R Z1983 u55 55),(R Z3094 u59 59)⟩,⟨⟨Z489,Z4065,Z489,Z489⟩,(R u82 Z1323 82),(R u98 Z2161 98),Z3500⟩,⟨⟨Z638,Z4154,Z638,Z638⟩,(R Z1468 u31 31),(R (R Z2377 u109 109) u112 112),Z3732⟩,⟨(R u82 Z903 82),Z1781,Z2692,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3914,(R u65 Z29 65),(R u65 Z29 65)⟩,Z966,(R u98 Z1836 98),(R Z2802 u117 117)⟩,⟨⟨Z336,Z4013,Z336,Z336⟩,Z1213,Z2030,(R u63 Z3235 63)⟩,⟨⟨Z532,(R Z4104 u109 109),Z532,Z532⟩,(R (R Z1392 u95 95) u123 123),(R (R Z2222 u111 111) u123 123),Z3591⟩,⟨(R u15 Z735 15),Z1606,Z2488,Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3934,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1009 82),(R (R Z1901 u97 97) u117 117),(R Z2908 u119 119)⟩,⟨⟨Z402,(R Z4032 u23 23),Z402,Z402⟩,Z1234,Z2070,Z3333⟩,⟨⟨Z590,(R Z4121 u121 121),Z590,Z590⟩,Z1413,Z2252,Z3635⟩,⟨Z789,(R (R Z1656 u95 95) u128 128),Z2597,Z3810⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3953,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1087 18),(R u98 Z1943 98),(R Z2991 u62 62)⟩,⟨⟨(R u65 Z441 65),(R Z4051 u93 93),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u18 Z1290 18),(R u34 Z2128 34),Z3462⟩,⟨⟨Z616,(R Z4139 u112 112),Z616,Z616⟩,Z1437,(R Z2300 u61 61),Z3697⟩,⟨(R u18 (R u1 Z836 1) 18),Z1752,Z2656,Z3848⟩⟩,⟨⟨⟨Z288,Z3994,Z288,Z288⟩,Z1167,(R Z2007 u119 119),Z3113⟩,⟨⟨Z504,(R Z4070 u112 112),Z504,Z504⟩,(R u82 Z1334 82),Z2172,Z3524⟩,⟨⟨(R (R (R Z670 u79 79) u93 93) u109 109),(R (R Z4159 u117 117) u121 121),(R (R (R Z670 u79 79) u93 93) u109 109),(R (R (R Z670 u79 79) u93 93) u109 109)⟩,(R (R Z1473 u31 31) u61 61),(R u63 Z2390 63),Z3738⟩,⟨(R u82 Z910 82),Z1792,Z2706,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3920,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z972 18),(R u98 Z1841 98),Z2875⟩,⟨⟨(R Z348 u79 79),(R Z4019 u23 23),(R Z348 u79 79),(R Z348 u79 79)⟩,Z1217,Z2041,(R u63 Z3271 63)⟩,⟨⟨Z546,Z4108,Z546,Z546⟩,Z1398,Z2228,Z3598⟩,⟨(R (R u15 Z750 15) u31 31),Z1623,Z2513,Z3791⟩⟩,⟨⟨⟨Z175,Z3938,Z175,Z175⟩,Z1023,(R u34 Z1906 34),Z2920⟩,⟨⟨Z406,Z4038,Z406,Z406⟩,Z1241,Z2083,Z3341⟩,⟨⟨Z597,(R Z4126 u109 109),Z597,Z597⟩,Z1421,Z2259,Z3642⟩,⟨Z793,(R u34 (R u1 Z1668 1) 34),(R (R Z2619 u55 55) u59 59),Z3823⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3957,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1103 82),Z1955,(R Z3015 u121 121)⟩,⟨⟨(R u65 Z449 65),(R (R Z4056 u93 93) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1302 18),(R u34 Z2135 34),Z3467⟩,⟨⟨(R u15 Z622 15),(R Z4144 u117 117),(R u15 Z622 15),(R u15 Z622 15)⟩,Z1441,Z2331,Z3716⟩,⟨(R u82 (R u65 Z862 65) 82),Z1765,Z2673,Z3860⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z3998 u109 109),(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1179 u95 95) u119 119),Z2011,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z512,(R Z4074 u117 117),Z512,Z512⟩,Z1344,(R Z2191 u59 59),Z3561⟩,⟨⟨Z703,(R Z4165 u121 121),Z703,Z703⟩,Z1503,(R u63 (R u15 Z2398 15) 63),Z3745⟩,⟨Z917,Z1799,(R (R Z2722 u55 55) u61 61),(R Z3900 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z3924 u93 93),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z983 18),Z1860,(R Z2883 u55 55)⟩,⟨⟨Z385,(R (R Z4024 u23 23) u109 109),Z385,Z385⟩,Z1224,Z2053,Z3317⟩,⟨⟨Z558,Z4112,Z558,Z558⟩,Z1402,Z2233,Z3614⟩,⟨(R u15 Z780 15),(R Z1630 u31 31),(R u34 (R u18 Z2557 18) 34),Z3797⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3944,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1046 u23 23),(R u34 Z1917 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u1 Z420 1),Z4042,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1251,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3422⟩,⟨⟨Z601,(R (R Z4130 u109 109) u121 121),Z601,Z601⟩,Z1426,(R Z2271 u112 112),Z3670⟩,⟨Z814,(R u98 Z1736 98),(R (R Z2642 u119 119) u123 123),Z3831⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z3982 u23 23),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1114 82),Z1965,Z3087⟩,⟨⟨Z459,(R (R Z4060 u93 93) u117 117),Z459,Z459⟩,Z1311,(R u98 Z2152 98),Z3493⟩,⟨⟨(R u15 Z632 15),(R Z4148 u121 121),(R u15 Z632 15),(R u15 Z632 15)⟩,Z1452,(R Z2354 u62 62),Z3722⟩,⟨(R u18 Z894 18),Z1770,Z2681,Z3875⟩⟩,⟨⟨⟨(R u15 Z309 15),Z4005,(R u15 Z309 15),(R u15 Z309 15)⟩,Z1197,Z2019,(R u126 (R u125 Z3208 125) 126)⟩,⟨⟨(R u15 Z518 15),Z4081,(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1364 u31 31) u59 59),Z2198,Z3575⟩,⟨Z719,(R Z1526 u62 62),Z2446,Z3756⟩,⟨(R Z940 u23 23),(R u34 Z1810 34),Z2756,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3911,(R u65 Z25 65),(R u65 Z25 65)⟩,Z961,(R u98 Z1827 98),(R u126 Z2794 126)⟩,⟨⟨Z330,Z4010,Z330,Z330⟩,Z1210,Z2027,(R u126 (R u125 Z3213 125) 126)⟩,⟨⟨(R u15 Z529 15),(R Z4097 u121 121),(R u15 Z529 15),(R u15 Z529 15)⟩,(R Z1388 u95 95),(R (R Z2219 u111 111) u123 123),Z3585⟩,⟨(R u15 Z725 15),(R u126 Z1542 126),Z2458,Z3764⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3931 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1000 82),Z1875,Z2904⟩,⟨⟨Z399,(R (R Z4029 u23 23) u117 117),Z399,Z399⟩,Z1229,Z2064,Z3325⟩,⟨⟨Z575,Z4118,Z575,Z575⟩,Z1410,Z2242,Z3620⟩,⟨(R u15 Z785 15),(R Z1653 u95 95),(R u98 (R u82 Z2586 82) 98),Z3806⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3950,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1077 18),(R u98 Z1937 98),Z2969⟩,⟨⟨(R u65 Z434 65),(R Z4047 u121 121),(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1286 u93 93) u121 121),(R u34 Z2119 34),Z3456⟩,⟨⟨Z613,(R (R Z4136 u112 112) u117 117),Z613,Z613⟩,Z1432,Z2294,Z3686⟩,⟨(R (R Z826 u79 79) u112 112),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2653,Z3842⟩⟩,⟨⟨⟨Z281,Z3987,Z281,Z281⟩,Z1156,(R Z1984 u55 55),(R Z3096 u59 59)⟩,⟨⟨Z497,Z4067,Z497,Z497⟩,(R u82 Z1325 82),(R u98 Z2163 98),Z3505⟩,⟨⟨Z643,(R Z4155 u121 121),Z643,Z643⟩,(R (R Z1469 u31 31) u61 61),Z2384,Z3733⟩,⟨(R u82 Z906 82),Z1789,Z2696,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3915 u121 121),(R u65 Z31 65),(R u65 Z31 65)⟩,Z967,(R u98 Z1837 98),Z2859⟩,⟨⟨Z342,Z4014,Z342,Z342⟩,Z1214,Z2031,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z536,(R Z4105 u112 112),Z536,Z536⟩,(R (R Z1393 u95 95) u123 123),Z2223,Z3593⟩,⟨(R (R u15 Z747 15) u31 31),Z1617,Z2499,Z3786⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3935 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1011 82),(R (R (R Z1903 u97 97) u109 109) u117 117),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z403,(R Z4034 u93 93),Z403,Z403⟩,Z1235,Z2076,Z3335⟩,⟨⟨Z593,Z4122,Z593,Z593⟩,Z1414,Z2253,Z3637⟩,⟨Z790,(R (R Z1657 u95 95) u128 128),Z2598,Z3813⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3954,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1088 18),(R u98 Z1944 98),(R u126 Z3003 126)⟩,⟨⟨(R u65 Z443 65),(R Z4053 u93 93),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1293 18),(R u34 Z2131 34),Z3463⟩,⟨⟨Z617,Z4141,Z617,Z617⟩,Z1438,(R Z2302 u61 61),Z3703⟩,⟨(R u18 (R u1 Z838 1) 18),Z1754,Z2665,Z3849⟩⟩,⟨⟨⟨Z293,Z3995,Z293,Z293⟩,(R Z1176 u95 95),(R (R Z2008 u111 111) u119 119),Z3117⟩,⟨⟨(R Z506 u66 66),Z4071,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1337,Z2174,Z3546⟩,⟨⟨Z671,(R Z4160 u117 117),Z671,Z671⟩,Z1500,(R u63 (R u15 Z2392 15) 63),Z3739⟩,⟨(R u82 Z912 82),(R Z1794 u97 97),Z2707,Z3896⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3921,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z974 18),Z1850,Z2878⟩,⟨⟨Z353,(R Z4020 u23 23),Z353,Z353⟩,Z1218,Z2043,(R u63 Z3272 63)⟩,⟨⟨Z547,(R Z4109 u117 117),Z547,Z547⟩,Z1399,Z2229,Z3601⟩,⟨Z777,(R Z1627 u31 31),(R (R Z2538 u97 97) u121 121),Z3792⟩⟩,⟨⟨⟨Z184,Z3941,Z184,Z184⟩,Z1032,(R u34 Z1910 34),Z2922⟩,⟨⟨(R u1 Z411 1),Z4039,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1242,Z2086,Z3382⟩,⟨⟨Z598,(R Z4127 u109 109),Z598,Z598⟩,Z1423,Z2265,Z3644⟩,⟨Z795,(R u34 (R u1 Z1669 1) 34),(R (R Z2620 u55 55) u59 59),Z3826⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3958 u121 121),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1107 82),Z1958,Z3071⟩,⟨⟨(R u65 Z450 65),(R Z4057 u93 93),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1303 18),(R u98 Z2145 98),Z3488⟩,⟨⟨Z628,Z4145,Z628,Z628⟩,Z1442,Z2333,Z3718⟩,⟨(R u82 (R u65 Z864 65) 82),Z1766,Z2678,Z3861⟩⟩,⟨⟨⟨Z300,(R Z3999 u112 112),Z300,Z300⟩,(R (R Z1180 u95 95) u119 119),Z2013,(R Z3121 u123 123)⟩,⟨⟨(R u15 Z513 15),Z4075,(R u15 Z513 15),(R u15 Z513 15)⟩,Z1349,(R Z2193 u59 59),Z3564⟩,⟨Z714,Z1506,(R u63 Z2399 63),Z3746⟩,⟨Z926,(R u34 Z1800 34),(R (R Z2724 u55 55) u61 61),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3925,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u18 Z985 18),Z1866,(R Z2884 u55 55)⟩,⟨⟨Z388,(R (R Z4025 u23 23) u112 112),Z388,Z388⟩,Z1225,Z2056,Z3318⟩,⟨⟨(R Z559 u79 79),(R Z4114 u109 109),(R Z559 u79 79),(R Z559 u79 79)⟩,Z1403,Z2235,Z3616⟩,⟨(R u15 Z781 15),(R Z1631 u31 31),(R u34 (R u18 Z2560 18) 34),Z3799⟩⟩,⟨⟨⟨Z194,(R Z3945 u93 93),Z194,Z194⟩,Z1052,(R u34 Z1918 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u1 Z421 1),Z4043,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1254,(R (R Z2112 u97 97) u109 109),Z3424⟩,⟨⟨Z606,(R Z4131 u109 109),Z606,Z606⟩,Z1427,(R Z2275 u112 112),Z3680⟩,⟨Z815,(R u98 Z1737 98),(R Z2644 u123 123),Z3835⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3983,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1115 82),Z1971,Z3091⟩,⟨⟨Z469,(R Z4061 u93 93),Z469,Z469⟩,(R u82 Z1316 82),(R u98 Z2154 98),Z3495⟩,⟨⟨(R u15 Z633 15),Z4149,(R u15 Z633 15),(R u15 Z633 15)⟩,Z1453,(R Z2355 u62 62),Z3724⟩,⟨(R u18 (R Z900 u2 2) 18),Z1777,Z2682,Z3880⟩⟩,⟨⟨⟨(R u15 Z315 15),Z4006,(R u15 Z315 15),(R u15 Z315 15)⟩,Z1199,Z2020,(R u126 (R u125 Z3209 125) 126)⟩,⟨⟨(R u15 Z519 15),(R Z4083 u109 109),(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1366 u31 31) u59 59),Z2200,Z3577⟩,⟨Z720,Z1538,Z2449,Z3758⟩,⟨Z948,(R u34 Z1811 34),Z2757,Z3907⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
