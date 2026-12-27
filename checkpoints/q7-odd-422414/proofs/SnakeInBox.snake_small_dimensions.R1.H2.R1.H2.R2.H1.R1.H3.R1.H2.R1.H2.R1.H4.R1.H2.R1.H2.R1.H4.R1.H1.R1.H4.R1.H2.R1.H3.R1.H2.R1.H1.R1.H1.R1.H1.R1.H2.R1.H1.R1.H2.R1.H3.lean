import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s1871702 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 136351925076026) (lf 548871) (lf 548871)) (lf 96218744414351) (lf 1089988771796639890) (lf 139104664527069)) (node (node (lf 7600842263877932630150) (lf 133056342933606) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 94300641436780481776877608) (lf 1810525) (lf 3359055)) (node (lf 102814874558611) (lf 106115557171377) (lf 1612345848116297766) (lf 3449251)) (node (lf 88858040197222780681601030) (lf 981897982156300426) (lf 7315726417) (lf 136349911810076))) (node (node (node (lf 10134610055) (lf 14630469699) (lf 10134610055) (lf 10134610055)) (lf 106114751783057) (lf 14832803989) (lf 3350935)) (node (lf 936845489248239752) (lf 103916399648923) (lf 139103322218715) (lf 3391835)) (node (lf 51131384569869) (lf 1876173) (lf 7047274537) (lf 9663963152)) (node (lf 7046766601) (lf 14027432077) (lf 134156727894226) (lf 1876131))) (node (node (node (lf 5033287691) (lf 119861129461846) (lf 5033287691) (lf 5033287691)) (lf 6863008549520194945170) (lf 48934106603545) (lf 3391773)) (node (lf 98966516703378) (lf 68723839311901) (lf 9298154428528259072156) (lf 3359079)) (node (lf 18143888220177) (lf 118211393151111) (lf 1630362445917274154) (lf 138548129792016)) (node (lf 129205167022219) (lf 6510223439) (lf 139104933028083) (lf 11677769774))) (node (node (node (lf 918820095555379338) (lf 138553095848026) (lf 918820095555379338) (lf 918820095555379338)) (lf 3825655847) (lf 1117015867454570696) (lf 3522875)) (node (lf 48930482233367) (lf 139101174472861) (lf 106994141370980030466244642) (lf 3408241)) (node (lf 1400995) (lf 15638143177) (lf 8389501005) (lf 16912449560)) (node (lf 15906250925) (lf 47834460741651) (lf 1693419988130136120) (lf 126456051843126)))) (node (node (node (node (lf 1138823) (lf 117660629778496) (lf 1138823) (lf 1138823)) (lf 792729753094504590) (lf 6241820755) (lf 139104597410012)) (node (node (lf 44531361898509) (lf 136355146301546) (lf 44531361898509) (lf 44531361898509)) (lf 136902151184567) (lf 68725718605901) (lf 3490127)) (node (lf 120409073885339) (lf 12953551024) (lf 128108608643271) (lf 3187075)) (node (lf 127005875314855) (lf 5436448843) (lf 202317387923504) (lf 12214255651))) (node (node (node (lf 13355901063) (lf 15704342595) (lf 13355901063) (lf 13355901063)) (lf 864788446912544912) (lf 1540279456911474758) (lf 3383707)) (node (lf 5570256915) (lf 103366643826858) (lf 139103053766813) (lf 3539291)) (node (lf 85837127663781805736280076) (lf 47834058006599) (lf 7047028777) (lf 102264245534736)) (node (lf 12416589993) (lf 1695823) (lf 1099011914909499570) (lf 16241680498))) (node (node (node (lf 10403045515) (lf 126458199326806) (lf 10403045515) (lf 10403045515)) (lf 7852171315) (lf 66526426882073) (lf 3227941)) (node (lf 47830433718279) (lf 106115557187757) (lf 1585320401323032608) (lf 3506535)) (node (lf 53328528777233) (lf 1035941177416278150) (lf 15906726059) (lf 12214255640)) (node (lf 8633913990596238000266) (lf 6510223377) (lf 139104664576181) (lf 133052584837166))) (node (node (node (lf 43431850270727) (lf 133055940280416) (lf 43431850270727) (lf 43431850270727)) (lf 101717107859607) (lf 1558296054712647706) (lf 3522881)) (node (lf 84628054252200188107210772) (lf 9298010295745849426076) (lf 1089999767986790562) (lf 3506545)) (node (lf 1384611) (lf 50033081294923) (lf 139104127639725) (lf 100066027552796)) (node (lf 8707709976289488486540) (lf 50033618214931) (lf 136904835801273) (lf 138550679928886)))) (node (node (node (node (lf 1335435) (lf 15369502784) (lf 1335435) (lf 1335435)) (lf 4362477615) (lf 14564368595) (lf 1139544861982818492)) (node (node (lf 82209907429036952849072136) (lf 138555109113976) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 864792845495992488) (lf 53332555767837) (lf 3424597)) (node (lf 14698111115) (lf 680003) (lf 15504007367) (lf 3416479)) (node (lf 127005875298439) (lf 7315529805) (lf 1666395641519816786) (lf 12885426211))) (node (node (node (lf 22541666230281) (lf 119860592590926) (lf 22541666230281) (lf 22541666230281)) (lf 102816619602099) (lf 119311441748119) (lf 3457297)) (node (lf 14161207443) (lf 1548349) (lf 123709890863261) (lf 3440993)) (node (lf 990895282651873428) (lf 47834057990151) (lf 136904835670185) (lf 119856431841296)) (node (lf 1400875) (lf 1504245711217672206) (lf 66528306159701) (lf 100067235512366))) (node (node (node (lf 13624369291) (lf 138552827412566) (lf 13624369291) (lf 13624369291)) (lf 12685058227) (lf 123709622509769) (lf 3309863)) (node (lf 118209782145171) (lf 139100906021045) (lf 123709823844560) (lf 3441003)) (node (lf 53330676293657) (lf 7047028745) (lf 15772246187) (lf 13825064984)) (node (lf 4094042157) (lf 123709085556881) (lf 9150688575524852891828) (lf 105565330604086))) (node (node (node (lf 9731956871) (lf 15704342629) (lf 9731956871) (lf 9731956871)) (lf 101167352135830) (lf 121510733439131) (lf 3293509)) (node (lf 50029725442067) (lf 532527) (lf 958565) (lf 3424627)) (node (lf 1482921) (lf 58829174300683) (lf 1135037413527748780) (lf 113260167282716)) (node (lf 3154468903) (lf 120410953392339) (lf 1121530463204868280) (lf 117660227125306)))) (node (node (node (node (lf 1543626759) (lf 136352327729216) (lf 1543626759) (lf 1543626759)) (lf 106114751783085) (lf 14832836821) (lf 3227907)) (node (lf 792713258540826760) (lf 4094124075) (lf 68725718556701) (lf 3473751)) (node (lf 8043618171440365453450) (lf 1679561) (lf 1044962122311188646) (lf 3539325)) (node (lf 1384489) (lf 15906480331) (lf 134706483716307) (lf 14362632278))) (node (node (node (lf 1138699) (lf 128656685744206) (lf 1138699) (lf 1138699)) (lf 102816619585683) (lf 118761685827734) (lf 3408153)) (node (lf 15944596496403) (lf 33539064438813) (lf 9298167940976811344076) (lf 3539297)) (node (lf 1261718) (lf 127008023060679) (lf 59930565173323) (lf 126453501706256)) (node (lf 102815948431499) (lf 936862535504150670) (lf 68727597867093) (lf 113261375242286))) (node (node (node (lf 24740957921293) (lf 126458467762266) (lf 24740957921293) (lf 24740957921293)) (lf 12685058197) (lf 136904298930377) (lf 3162419)) (node (lf 118209782145159) (lf 106115557138589) (lf 1859683) (lf 3178861)) (node (lf 352291) (lf 15638012103) (lf 8389501035) (lf 1875992)) (node (lf 12684992683) (lf 1008921229322158224) (lf 66528306077785) (lf 119858981978166))) (node (node (node (lf 13892706443) (lf 16644874360) (lf 13892706443) (lf 13892706443)) (lf 66524279136281) (lf 990912328639266970) (lf 3162443)) (node (lf 10537361555) (lf 1432179869768663086) (lf 2007269) (lf 3252619)) (node (lf 1876149) (lf 129206375243915) (lf 1892559) (lf 15369207836)) (node (lf 11879702699) (lf 120410953375891) (lf 1711436585663037532) (lf 15369453626))))) (node (node (node (node (node (lf 548875) (lf 138550948364346) (lf 548875) (lf 548875)) (lf 11745452199) (lf 1089990970819895442) (lf 139104664527037)) (node (node (lf 1187857) (lf 136354877866086) (lf 1187857) (lf 1187857)) (lf 106115288719541) (lf 68725987057755) (lf 3408207)) (node (lf 120407060603027) (lf 106115490054320) (lf 1612345848116068390) (lf 3473785)) (node (lf 88859811120682653817520134) (lf 1053955576194228362) (lf 7315726385) (lf 138548935098396))) (node (node (node (lf 11208351879) (lf 15033172035) (lf 11208351879) (lf 11208351879)) (lf 106114751766673) (lf 9003002018649834406036) (lf 3449251)) (node (lf 1204243) (lf 103916399583387) (lf 123709890977949) (lf 3440987)) (node (lf 85835946946058649289785356) (lf 1876181) (lf 66527500755017) (lf 10939924496)) (node (lf 11879653543) (lf 15906611405) (lf 134156727894194) (lf 15436374118))) (node (node (node (lf 9597722763) (lf 123159664394326) (lf 9597722763) (lf 9597722763)) (lf 8929043885775664726162) (lf 66526963769431) (lf 3522845)) (node (lf 116560313360530) (lf 68723570810909) (lf 1843297) (lf 3408231)) (node (lf 35736342732825) (lf 127008023044231) (lf 1630361895557480490) (lf 10469212184)) (node (lf 6862972516324592599178) (lf 53331750412305) (lf 136905641320661) (lf 15369355310))) (node (node (node (lf 918828892453707914) (lf 15369764960) (lf 918828892453707914) (lf 918828892453707914)) (lf 3691307031) (lf 1117015867454554312) (lf 3162431)) (node (lf 31337759301641) (lf 139100905971869) (lf 133606435250403) (lf 3441009)) (node (lf 1466531) (lf 14564270217) (lf 8389500973) (lf 10469269532)) (node (lf 12684992653) (lf 63228026200147) (lf 1693419987324829752) (lf 128655075131446)))) (node (node (node (node (lf 1204359) (lf 119859653066816) (lf 1204359) (lf 1204359)) (lf 1450033) (lf 7852433491) (lf 139104597409980)) (node (node (lf 26940249612303) (lf 138554169589866) (lf 26940249612303) (lf 26940249612303)) (lf 136901614297257) (lf 51133398229021) (lf 3539279)) (node (lf 12550627475) (lf 12953518256) (lf 15638257863) (lf 3219847)) (node (lf 100617059360903) (lf 6241755211) (lf 202317119488048) (lf 12215148598))) (node (node (node (lf 13356032135) (lf 16643981379) (lf 13356032135) (lf 13356032135)) (lf 864788446912512144) (lf 1540279456911474710) (lf 3522823)) (node (lf 10134659219) (lf 103366643826842) (lf 139103322218709) (lf 3318163)) (node (lf 121508719730843) (lf 56630151028807) (lf 108807751456828358694338600) (lf 105562780467216)) (node (lf 15637815465) (lf 1504246261309063238) (lf 133605831098546) (lf 16644333688))) (node (node (node (lf 11476787339) (lf 128657222615126) (lf 11476787339) (lf 11476787339)) (lf 3825639445) (lf 66526963769369) (lf 3309861)) (node (lf 47832447000599) (lf 106115557187741) (lf 1585320401054597152) (lf 3309929)) (node (lf 53330676293661) (lf 1646665) (lf 130307900334251) (lf 12482723864)) (node (lf 8633913991695749628042) (lf 123709085573325) (lf 139104933028053) (lf 136351119769646))) (node (node (node (lf 43433863553039) (lf 136354475212896) (lf 43433863553039) (lf 43433863553039)) (lf 100617327796375) (lf 1558296054712582170) (lf 3547567)) (node (lf 84628054252200188107210760) (lf 9298023808193998979228) (lf 827491) (lf 3539313)) (node (lf 1417379) (lf 58829174317131) (lf 130307900154029) (lf 102265050841116)) (node (lf 1433647) (lf 63227757748243) (lf 136905574121688) (lf 105565599039546)))) (node (node (node (node (lf 1335443) (lf 126456722931776) (lf 1335443) (lf 1335443)) (lf 3288719377) (lf 14832804051) (lf 3162371)) (node (lf 82209907429036952849055752) (lf 1116994424628740264) (lf 68725987057741) (lf 3359063)) (node (lf 14698373275) (lf 811075) (lf 15504007335) (lf 3441021)) (node (lf 6715398561535624495238) (lf 100344827939109294114947084) (lf 1666395641519816754) (lf 12886237248))) (node (node (node (lf 40133852274697) (lf 123159127523406) (lf 40133852274697) (lf 40133852274697)) (lf 100617462112403) (lf 119311441649815) (lf 3490065)) (node (lf 12013756563) (lf 35738222026781) (lf 139103322218653) (lf 3473761)) (node (lf 990895282651873420) (lf 56630151012359) (lf 1049465172316979368) (lf 123154966773776)) (node (lf 90067113590792198824411146) (lf 14027448523) (lf 66528306159669) (lf 102266258800686))) (node (node (node (lf 13624500363) (lf 123159932829786) (lf 13624500363) (lf 13624500363)) (lf 16443154611) (lf 136904298930391) (lf 3326247)) (node (lf 12282159239) (lf 103916399599773) (lf 15101296856) (lf 3457387)) (node (lf 53330676293649) (lf 99135754527527676485877768) (lf 129207851638955) (lf 14362001432)) (node (lf 7315267629) (lf 123709085524113) (lf 9298262528114529304756) (lf 12214362166))) (node (node (node (lf 11745239183) (lf 15705350250) (lf 11745239183) (lf 11745239183)) (lf 101167352037526) (lf 121510733373595) (lf 3342661)) (node (lf 50029725442059) (lf 483383) (lf 1876195) (lf 3473779)) (node (lf 1876137) (lf 99740291233316286277107722) (lf 1925351) (lf 117658213859356)) (node (lf 11142049619144025096206) (lf 133605092925651) (lf 136904768684216) (lf 119859250413626)))) (node (node (node (node (lf 79187223900077411688054791) (lf 138551351017536) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 97318524526737) (lf 16443449557) (lf 3260675)) (node (lf 936828446616682632) (lf 3959840795) (lf 68725718491165) (lf 3490135)) (node (lf 1286173) (lf 1745097) (lf 1908841) (lf 3383707)) (node (lf 7046766631) (lf 13758980237) (lf 134706483716275) (lf 14630469667))) (node (node (node (lf 5033271307) (lf 133054732320846) (lf 5033271307) (lf 5033271307)) (lf 133603213631667) (lf 118211594469526) (lf 3473689)) (node (lf 46731190509587) (lf 68723570860061) (lf 8265136760400524181660) (lf 3162467)) (node (lf 1261710) (lf 118210990497927) (lf 59930564976683) (lf 128652524994576)) (node (lf 129205167038635) (lf 1712209) (lf 68727597867061) (lf 117659421818926))) (node (node (node (lf 42333143965709) (lf 128657491050586) (lf 42333143965709) (lf 42333143965709)) (lf 16443220149) (lf 1008925627905638600) (lf 3195187)) (node (lf 963870385950048390) (lf 139101174472885) (lf 63229100089443) (lf 3244397)) (node (lf 417827) (lf 14564335817) (lf 7315742797) (lf 15704342552)) (node (lf 15906218155) (lf 1728595) (lf 66528306077753) (lf 123157516910646))) (node (node (node (lf 11745222791) (lf 16912449637) (lf 11745222791) (lf 11745222791)) (lf 66524279119897) (lf 120960977617050) (lf 3342667)) (node (lf 10537361547) (lf 1581121) (lf 1892455) (lf 3375481)) (node (lf 1026919682631073954) (lf 129207314800843) (lf 1892527) (lf 126454307012636)) (node (lf 97318524477583) (lf 133605092909203) (lf 1711436585663037500) (lf 126456320278586))))) (node (node (node (node (node (lf 548883) (lf 12885450816) (lf 548883) (lf 548883)) (lf 11745452175) (lf 1089990970954113170) (lf 139104664395965)) (node (node (lf 9346855575561) (lf 138553901154406) (lf 9346855575561) (lf 9346855575561)) (lf 136901614297269) (lf 53332555816989) (lf 3440975)) (node (lf 102814874558603) (lf 106115490054320) (lf 1612345298024710182) (lf 3506553)) (node (lf 100617059377319) (lf 1053962173263995018) (lf 202317388120144) (lf 11677319203))) (node (node (node (lf 13355835527) (lf 827459) (lf 13355835527) (lf 13355835527)) (lf 106114751733905) (lf 1761367) (lf 3482023)) (node (lf 3422740499) (lf 102816351084699) (lf 139103053766869) (lf 3473755)) (node (lf 85837127537679366701088780) (lf 125358554317000) (lf 8121032777) (lf 95667175669776)) (node (lf 12416524455) (lf 14832738445) (lf 134156727763122) (lf 15704342563))) (node (node (node (lf 10403029131) (lf 14362124374) (lf 10403029131) (lf 10403029131)) (lf 8929061900174174208146) (lf 53332287348761) (lf 3178789)) (node (lf 1237015) (lf 68723570745373) (lf 1585320401323098192) (lf 3424615)) (node (lf 53328528777241) (lf 1035945575865450695) (lf 15906726115) (lf 1335320)) (node (lf 8633913991695816810658) (lf 5436465169) (lf 136905641320629) (lf 126455514972206))) (node (node (node (lf 1171471) (lf 126458870415456) (lf 1171471) (lf 1171471)) (lf 101717107957927) (lf 1794139) (lf 3350935)) (node (lf 48929945346057) (lf 139100905906333) (lf 1053968771944571042) (lf 3457393)) (node (lf 1859747) (lf 8560262142083443769480) (lf 110016824868412175078228012) (lf 10940022812)) (node (lf 15906349229) (lf 63227623530515) (lf 136905641238745) (lf 133053121708086)))) (node (node (node (node (lf 1335431) (lf 123158187999296) (lf 1335431) (lf 1335431)) (lf 3288719405) (lf 7852433429) (lf 139104597278908)) (node (node (lf 82209907356971112272592904) (lf 136355683172466) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 136902151184565) (lf 68725718605853) (lf 3162451)) (node (lf 14698111123) (lf 581699) (lf 15638257831) (lf 3375485)) (node (lf 127005875364007) (lf 7315497035) (lf 1990771) (lf 12482723875))) (node (node (node (lf 7305658333200028598407) (lf 16912449603) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1466419) (lf 1540279456911376406) (lf 3293455)) (node (lf 10403111059) (lf 103366643761306) (lf 123709890928797) (lf 3375457)) (node (lf 846763051944411276) (lf 56630687899719) (lf 136904835915977) (lf 113259361976336)) (node (lf 12416524425) (lf 1504246261309063182) (lf 2007157) (lf 16912449571))) (node (node (node (lf 13624270987) (lf 133055269191766) (lf 13624270987) (lf 13624270987)) (lf 7852236853) (lf 123709622509781) (lf 3326245)) (node (lf 12282159251) (lf 139101174472891) (lf 12986944727638820388896) (lf 3359083)) (node (lf 35736342700049) (lf 7047028807) (lf 15772442827) (lf 12885426200)) (node (lf 1417261) (lf 123709085573321) (lf 139104933028021) (lf 138550143057966))) (node (node (node (lf 9961448974183116652550) (lf 138553498501216) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 828762948696850582) (lf 1558295504352788506) (lf 3178821)) (node (lf 1269787) (lf 532539) (lf 860261) (lf 3359091)) (node (lf 1482915) (lf 58829979639883) (lf 139104127393965) (lf 105563585773596)) (node (lf 3288719403) (lf 63228026183699) (lf 136905574121656) (lf 12482797626)))) (node (node (node (node (lf 89070240874630) (lf 128655746220096) (lf 89070240874630) (lf 89070240874630)) (lf 4362477609) (lf 16443416787) (lf 3187075)) (node (lf 97316511015053) (lf 1116998273120764072) (lf 53332555702301) (lf 3408215)) (node (lf 120409073868947) (lf 696397) (lf 127008828350631) (lf 3473789)) (node (lf 8486285992611741450374) (lf 14027432139) (lf 1666395641519685682) (lf 1335363))) (node (node (node (lf 109962438189190) (lf 15369617486) (lf 109962438189190) (lf 109962438189190)) (lf 133602945179827) (lf 118761685926086) (lf 3522833)) (node (lf 14161240211) (lf 68723839311931) (lf 139103053717661) (lf 3490145)) (node (lf 990895282651824268) (lf 56630687883271) (lf 1117020815994978472) (lf 9664503824)) (node (lf 102816082665643) (lf 14027448519) (lf 68727329415253) (lf 105564793733166))) (node (node (node (lf 15944059559947) (lf 14630559834) (lf 15944059559947) (lf 15944059559947)) (lf 12685090997) (lf 136903762043081) (lf 3162411)) (node (lf 14429642887) (lf 139100906021037) (lf 15101296848) (lf 3506539)) (node (lf 1335331) (lf 14027399367) (lf 1062978719843958954) (lf 14630469656)) (node (lf 7315234829) (lf 941365585509941392) (lf 9298276040562678857908) (lf 113261912113206))) (node (node (node (lf 13892722831) (lf 16241279077) (lf 13892722831) (lf 13892722831)) (lf 100617260679318) (lf 120410684874907) (lf 3375433)) (node (lf 50031738724379) (lf 483375) (lf 1908965) (lf 3506547)) (node (lf 1482925) (lf 129207314784459) (lf 1925327) (lf 119857237147676)) (node (lf 97318524510375) (lf 133605361361107) (lf 1121530463204868280) (lf 123157785346106)))) (node (node (node (node (lf 9597689991) (lf 13825065027) (lf 9597689991) (lf 9597689991)) (lf 106114751783081) (lf 14564368533) (lf 3293443)) (node (lf 936845489248256140) (lf 11584825526706189451290) (lf 123709890978005) (lf 3539287)) (node (lf 51129505521691) (lf 1876169) (lf 8121032807) (lf 9663873040)) (node (lf 3825606697) (lf 14832771277) (lf 134706483585203) (lf 14631067738))) (node (node (node (lf 1812062219) (lf 136353267253326) (lf 1812062219) (lf 1812062219)) (lf 133602945163411) (lf 1777753) (lf 3522841)) (node (lf 29139004497941) (lf 35738221977629) (lf 9298167940976811344028) (lf 3309923)) (node (lf 1228942) (lf 127007083520135) (lf 1630362445917470794) (lf 133050571571216)) (node (lf 102816082649227) (lf 5436465225) (lf 66528305913909) (lf 119858445107246))) (node (node (node (lf 112709673787531) (lf 133055537627226) (lf 112709673787531) (lf 112709673787531)) (lf 1499191) (lf 1117015867454570708) (lf 3277107)) (node (lf 48929945346069) (lf 106115557073053) (lf 106993846205060452603936802) (lf 3285391)) (node (lf 811043) (lf 15638077641) (lf 7315742765) (lf 16241279000)) (node (lf 12685025453) (lf 50033618231379) (lf 1693419988130267224) (lf 12214640694))) (node (node (node (lf 13892706439) (lf 16913309820) (lf 13892706439) (lf 13892706439)) (lf 66524816023577) (lf 120960977551514) (lf 3440973)) (node (lf 12550643867) (lf 35738221944865) (lf 57731273482311) (lf 3408249)) (node (lf 1368103) (lf 120410416439435) (lf 1695919) (lf 128653330300956)) (node (lf 11879702695) (lf 133605361344659) (lf 1711436585662906428) (lf 128655343566906))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 113262583201856) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11745419407) (lf 1744981) (lf 139104127525053)) (node (node (lf 26939175854093) (lf 133056611369066) (lf 26939175854093) (lf 26939175854093)) (lf 106115288719529) (lf 51133398294557) (lf 3457359)) (node (lf 120407060603019) (lf 12953551032) (lf 15638257891) (lf 3539321)) (node (lf 100616656707719) (lf 1679437) (lf 202317388120112) (lf 11678277678))) (node (node (node (lf 11208417415) (lf 15435874371) (lf 11208417415) (lf 11208417415)) (lf 797232803100295312) (lf 48934106587159) (lf 3547567)) (node (lf 5570224147) (lf 846779546229620890) (lf 139103053766861) (lf 3490139)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 8121032745) (lf 100065222246416)) (node (lf 15637749927) (lf 15906480269) (lf 1099011914909499570) (lf 15704809578))) (node (node (node (lf 13624254603) (lf 15369683030) (lf 13624254603) (lf 13624254603)) (lf 1482805) (lf 48934106505241) (lf 3195173)) (node (lf 47830433718291) (lf 106115557187765) (lf 1585320401323098144) (lf 3457383)) (node (lf 35736342732817) (lf 963883583378350214) (lf 15906726091) (lf 11677319192)) (node (lf 8633859947400709554314) (lf 6510223433) (lf 139104664576213) (lf 128654538260526))) (node (node (node (lf 43431850270731) (lf 128657893703776) (lf 43431850270731) (lf 43431850270731)) (lf 101717107957911) (lf 1558296054712647754) (lf 3375425)) (node (lf 84628054144109948558278664) (lf 7084401006900703232156) (lf 1089997568963535010) (lf 3482023)) (node (lf 10773348927599370633250) (lf 1663051) (lf 139104127639757) (lf 95667980976156)) (node (lf 15906218125) (lf 63228026216531) (lf 136905641107641) (lf 136351656640566)))) (node (node (node (node (lf 1204363) (lf 12885729344) (lf 1204363) (lf 1204363)) (lf 3288719401) (lf 102762974726248130400632852) (lf 139104060407996)) (node (node (lf 82209907429036952849072140) (lf 138554706460786) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 136902151184553) (lf 68725987057749) (lf 3342675)) (node (lf 12550627467) (lf 614467) (lf 128108608413863) (lf 3391869)) (node (lf 127005338427527) (lf 6241787981) (lf 64329148555347) (lf 12483584058))) (node (node (node (lf 13745036271623) (lf 117661569302606) (lf 13745036271623) (lf 13745036271623)) (lf 92484965266054652776169490) (lf 1540278906820018198) (lf 3375377)) (node (lf 12013723795) (lf 102816283967642) (lf 139103322218701) (lf 3408225)) (node (lf 990878240020267148) (lf 56630687948871) (lf 136904835915945) (lf 117657408552976)) (node (lf 15637881001) (lf 1504246261309030414) (lf 68727597867123) (lf 16912769148))) (node (node (node (lf 11476885643) (lf 136353804124246) (lf 11476885643) (lf 11476885643)) (lf 12416622771) (lf 136903762043093) (lf 3211559)) (node (lf 14429642899) (lf 103916399665309) (lf 123709890961617) (lf 3391851)) (node (lf 53328528744465) (lf 4899528713) (lf 15772442795) (lf 548888)) (node (lf 7315234859) (lf 123709085573265) (lf 9298276040563618513076) (lf 102266795671606))) (node (node (node (lf 9731956875) (lf 15436914790) (lf 9731956875) (lf 9731956875)) (lf 101167352135846) (lf 121510733439179) (lf 3195205)) (node (lf 32437539397651) (lf 532535) (lf 893029) (lf 3391859)) (node (lf 1417385) (lf 50033081278475) (lf 1067481769849749676) (lf 10469531676)) (node (lf 26941189316623) (lf 102158438020455122562727954) (lf 136905573990584) (lf 113262180548666)))) (node (node (node (node (lf 1105927) (lf 133053792796736) (lf 1105927) (lf 1105927)) (lf 4362477585) (lf 14295916693) (lf 3195139)) (node (lf 114910844559503) (lf 1531963) (lf 68725987057693) (lf 3424599)) (node (lf 120409073868939) (lf 11953940565911115726914) (lf 15503777959) (lf 3506557)) (node (lf 8486322021408760414342) (lf 14832738507) (lf 1666395090623021106) (lf 13825761358))) (node (node (node (lf 109962438246537) (lf 126457662455886) (lf 109962438246537) (lf 109962438246537)) (lf 133603213615283) (lf 118761685926038) (lf 3375385)) (node (lf 14161436819) (lf 68723570860085) (lf 139103053652125) (lf 3514795)) (node (lf 10403111055) (lf 113812943986823) (lf 1925227) (lf 15369109520)) (node (lf 96218878664843) (lf 14027448463) (lf 68727329415221) (lf 11677491246))) (node (node (node (lf 24740957888523) (lf 15369715802) (lf 24740957888523) (lf 24740957888523)) (lf 16443187381) (lf 136904298930389) (lf 3522863)) (node (lf 14429905047) (lf 139100906021021) (lf 15101264080) (lf 3539307)) (node (lf 319523) (lf 14564270279) (lf 1941613) (lf 15033171992)) (node (lf 11879686315) (lf 1008921229322190992) (lf 2039929) (lf 117659958689846))) (node (node (node (lf 11745222795) (lf 16242221170) (lf 11745222795) (lf 11745222795)) (lf 1515577) (lf 120960977617098) (lf 3490121)) (node (lf 10404224881745549475850) (lf 450607) (lf 1941733) (lf 3539315)) (node (lf 1876141) (lf 120410282221707) (lf 1925295) (lf 123155772080156)) (node (lf 97318524510351) (lf 133605361377491) (lf 2072701) (lf 12483076154)))) (node (node (node (node (lf 10134560903) (lf 14362001475) (lf 10134560903) (lf 10134560903)) (lf 97318524493969) (lf 16443482325) (lf 3326211)) (node (lf 936845489248256136) (lf 103916399648939) (lf 123709890977997) (lf 3359067)) (node (lf 51129237069837) (lf 1745101) (lf 7047274569) (lf 85771570872336)) (node (lf 7046897705) (lf 15906513101) (lf 133605898215603) (lf 15033720928))) (node (node (node (lf 2885804043) (lf 138552290541646) (lf 2885804043) (lf 2885804043)) (lf 133603213598867) (lf 53332287348821) (lf 3244315)) (node (lf 46731190542357) (lf 68723839311917) (lf 9298167940976811278492) (lf 3342691)) (node (lf 10335993998) (lf 127008023109831) (lf 1630362445917470762) (lf 136349106503696)) (node (lf 129205167055019) (lf 44535523123217) (lf 68727329169461) (lf 123156980039726))) (node (node (node (lf 112710479093899) (lf 136354072559706) (lf 112710479093899) (lf 112710479093899)) (lf 3825655859) (lf 1117012018962530504) (lf 3211577)) (node (lf 31338296188951) (lf 139101174472877) (lf 106994141352965631956762658) (lf 3375473)) (node (lf 1368227) (lf 14027399305) (lf 59930564993069) (lf 16643981336)) (node (lf 11879686285) (lf 63227757764691) (lf 1693419988130267192) (lf 15369420854))) (node (node (node (lf 13892968591) (lf 128658296356966) (lf 13892968591) (lf 13892968591)) (lf 66524279021593) (lf 120410617757850) (lf 3539277)) (node (lf 14698127515) (lf 11806208974138999439392) (lf 1612345848116297798) (lf 3424633)) (node (lf 56628540137479) (lf 129207314768011) (lf 128658297176238) (lf 133051376877596)) (node (lf 11879702671) (lf 981902380739747986) (lf 1711436585126035516) (lf 133053390143546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1efa449c3f70869 0x159244ac7330426 0x85c3da489789de 0x84439548998426) (w 0xeaa44cc8990e4a 0xc4c27f489b8782 0xd6c192489d861a 0x228644c858a913f)) (q (w 0x21aa451c71b0d81 0x19a2452c8650a3a 0x1c0437f46698c4e 0x1bfc38086e2914f) (w 0x1ec2455c58b1153 0x1ac2456c2f105de 0x22c637f88af8e02 0x22d62f088b38996))) (q (q (w 0x1bea45bc51d0bb9 0x228c37d48b98e36 0x147445b84ff1177 0x22fe1e48738917b) (w 0x1414460c6250d8d 0x23160d282709187 0x11da3a9c44b0ea5 0xe5444f48c786f6)) (q (w 0x232e38d86de9193 0x1d5a319c6b70c65 0x8ec15448cd8892 0xf240a784ca919f) (w 0x234e17a87b491a3 0x235617682ef0f9d 0x1eca450c51d1141 0x5246bc2f105da)))) (q (q (q (w 0x196246cc163047e 0x35c09f46598e12 0x237612b85d491b7 0xade2dd82b70bf5) (w 0x237e1aa835b0871 0x23862f188a90b0d 0x902471c5590a3a 0x76c30548e5849e)) (q (w 0x104446448e783b2 0x11f423d84d309aa 0x206c165880291d3 0xb8416b87ea91d7) (w 0x1c4435748eb91d6 0x1e6400a48ed8e1e 0x1ec403f87d491df 0x1e2c03b801491e3))) (q (q (w 0x18a438648f38f62 0x23de35b86b491eb 0x1a22343c6e70d0d 0x41c00a46898d6e) (w 0x1c6c34f41038206 0x1fca47cc6ad020f 0x52081c78f0206 0x404082879d8f3a)) (q (w 0x1c32081c1030212 0x1ebc00a48fb820e 0x1e4e3c9801491fb 0x523cfc79f0029) (w 0x774174478f8f1e 0x19ca47fc3070616 0x240632683170c42 0x12bc25583cd0649))))) (q (q (q (q (w 0xc92481c4d309ae 0xc22482c4af0956 0x241e16f860f03c2 0x20c2484c37d100d) (w 0x182a485c79d00f2 0x5e427b84f905ce 0x15f43da42e782ee 0xf2c192490d900e)) (q (w 0x1e863d08014921f 0x244608681110029 0x244e27b84f90c11 0x1a4a48ac7010d2d) (w 0x246637d89178e36 0xc942e8839f0c11 0x24763c580149237 0x1a1232bc6270cad))) (q (q (w 0x2486216891f922a 0x8641844923875e 0x9d2493c2df124b 0x129c1924929831a) (w 0x24b648b86ac9257 0x5ea497c7110e1d 0x1fc09f4931834e 0x24d603c813a9267)) (q (w 0x8640bd4937821e 0x21f43d787cd1273 0x1f5449b80149277 0x8743e6478b8f16) (w 0x1e640bd493b9276 0x19b418b4799908e 0x13dc27c860a927b 0x21f43d7817a927f)))) (q (q (q (w 0x250616f83088f5f 0x250e3f482f71275 0x19324a2c10f11b1 0x4ea310c1670c42) (w 0x17042f7464d80ee 0x24e610e8938928f 0xb2418281d70551 0x13e42e289309293)) (q (w 0x24c60af85ef0be6 0xaba4a5c4f90b45 0x44c09f494d8096 0x254603c8792929f) (w 0x254e03c80770f71 0x25560af816304e9 0x44c087810b0f39 0x43c03b813e92af))) (q (q (w 0x25464a8880692b3 0x24724adc2f70f69 0x43c085879305de 0x43c085801492bb) (w 0x203417787da92bf 0x124059801492c3 0x35c09e813904e2 0x259647684cc92c7)) (q (w 0x1a024b3c5c10b45 0x43409c496991ea 0x1a024b6c0cd12d7 0x25c6356896f8e36) (w 0x1c443504973875e 0x11a44bac6950d43 0x25e61f3846892ef 0x9ba4bdc39709a9)))))) (q (q (q (q (q (w 0x9ba4bec15f02c6 0x24e40fe897f84a2 0x1c04342498192fa 0x6344bf89389307) (w 0xdf423b493992fa 0xad4159878292fb 0x1fec159877a92ff 0x1d9c16087cc8567)) (q (w 0x261e28e8502930b 0x524c4c7870029 0x1e5c00a495592aa 0x13cc27c85a08f2f) (w 0x26360af81949317 0x263e16382310551 0x264627a84f90bd9 0x1f2a312c6250dc9))) (q (q (w 0x214a372c7bb0886 0x264e3bb886d091a 0x178a366c71b0d99 0x5d414949959152) (w 0x1c04378499782de 0x266638d86ec8de3 0x11ec23f83970705 0x1c324cec07f1337)) (q (w 0x266436f499f8d9a 0x1bb647a86ec9343 0x178a47ac25505d1 0x188c38949a38df6) (w 0x52311c6ff0bfa 0xaaa4d2c0d5019e 0x1bf24d3c24f04aa 0x7640e349a9925e)))) (q (q (q (w 0x184a4d5c2ab055e 0x1c32289ad8e12 0x1d439449af82ce 0x1c439849b18fde) (w 0x1bba4d9c11312ae 0x1c4436149b58e22 0x165c28286ef8dde 0x18543098006936f)) (q (w 0x34c06680148c27 0x26e607f813a8c2b 0x71c16481d70609 0x24bc37041cb8396) (w 0x26f6086879e9377 0x19824dfc2e90609 0x16bc2fe46278c4e 0x2706062813e8cc3))) (q (q (w 0x139e0b284f309cd 0x17e24e1c07d0279 0x14742f149c5892e 0x232e4658680938f) (w 0x4ea4e4c9950b15 0x129449549cb8096 0x24ae488847e894b 0x17424e6c0b10271)) (q (w 0x146c1b249cf8836 0x274623882ac86cb 0x1b4a4e9c11508f5 0x96c2e849d58dce) (w 0x1b3a4ebc60f0c12 0x44c15746cf8e22 0x276e20f860e93b3 0x19e2346c7090d19))))) (q (q (q (q (w 0x1fc4c446798e12 0xdec23f49dd80fa 0xabc0b089aa93bf 0x27861b180a09357) (w 0x17fa4f1c2cd0c19 0x9c09e49e58ab2 0x27a648b86de93cf 0xd224f5c5591035)) (q (w 0x10ec21b89ed86ae 0x27c612b861093df 0x11fa4f9c0230279 0x15642c449f587ee) (w 0x27e638086c493ef 0x11da462c8c51319 0xac21d49fb893e 0x1f44a849fd804e))) (q (q (w 0xac21c4951900e 0x22e645c868093ff 0x10ea500c39708f5 0x43409f4a03819e) (w 0x281e20d84d2940b 0x282622684510649 0xc921a0c3410875 0x5bc14a4a0b88b2)) (q (w 0x15542b984e6941b 0x28463888694941f 0x1782509c0b50271 0x285e2d78a158892) (w 0x8a6115816f0451 0x8ae28d85ad0bd5 0x14ca50cc24f0521 0x286e2f585ef035e)))) (q (q (q (w 0x243a50ec1ab0be5 0x1d41dc490f879a 0x6944c643cf879e 0x28864628274943f) (w 0x288e06681390166 0x10d23a2c7450029 0xc221dac4d7076a 0x89c512c30b04aa)) (q (w 0x162a513c17102ea 0x1c342ff4a298dc6 0xd404d46298c52 0x28ae037809d044a) (w 0xc5c00389ad0cd9 0x2e4019802f0cdb 0x50407480eb017e 0x28b61288306935b))) (q (q (w 0x1392517c8e50482 0x1752518c57b0aee 0x168a519c60504b6 0x28d651382511462) (w 0x28de16682cb0981 0x5251cc41309a5 0x6a4149416982d2 0x28f618483071477)) (q (w 0x9d251fc06f0275 0xe742694a418476 0x291622f8a4389ae 0x1822523c319063e) (w 0x2926192841b0ade 0x15d41c283b312f5 0x4f24bdc3b9070b 0x134a525c13b015a))))))) (q (q (q (q (q (q (w 0xaba526c4d51192 0xa1c1834a4f8476 0x294e0bd82e914a3 0x5c4141819504dd) (w 0x295e16482ac94ab 0xc1a480c90102cd 0x296e1858a5983ba 0xd6e26a835b09a5)) (q (w 0x297652d81ab044d 0x182252fc30b0bda 0x13cc2724a618b82 0x27d405880da89cb) (w 0xd5c1a34a6388fe 0x12f418f84be94cb 0x12fe1e484ca897b 0x1ba2533c0790279))) (q (q (w 0x107c2d04a698d6e 0x124011898894d7 0x29b609c813d0166 0x29be29884550bd5) (w 0x29c62f581af0bdd 0x11fa539c60d0f99 0x8ec2d54a019402 0x29de119827094eb)) (q (w 0x3aa53cc3d109a9 0x19b253dc03104fe 0xe0a53ec36906de 0x29fe23d847700a2) (w 0x2a06129859d0ba1 0x1a7a541c1130555 0xaba314c4670c52 0x1a7e089847f0aa6)))) (q (q (q (w 0x132a542c5590a79 0x19b2543c42d125a 0x282a544c3e907ba 0x1b9c3524a0b88ae) (w 0x1b4e2a184670da6 0x16842d585c50481 0x94c12d82a89517 0x112c45985e2951b)) (q (w 0x7401a48b38a3a 0x10ea547c0a1013a 0x120c2354a91867e 0x11a447c84c69527) (w 0x29a653486b4952b 0x168a10ac2150b0d 0x149c10a4a978476 0x132c4b883aa842b))) (q (q (w 0x1ed4147817a9533 0x1a5c45784c69537 0x2a760e08a4e915f 0xc2a54fc44b098d) (w 0x68c4c64aa1844a 0x2a960a787469547 0x2a9e35e84e109fd 0x1942554c2e1060d)) (q (w 0x66c0c0861d0d56 0x2aae28284ff000e 0xc5a556c44b0e8d 0x37c3a346738ce6) (w 0x1a542f084c7085a 0x1c3c38886fd0d5e 0x171c3e684830bf2 0x284421640df8b5a))))) (q (q (q (q (w 0x10b2508c0c50e1e 0x1b24349850504c6 0x1ad435686b70e36 0x2abe224874684c7) (w 0x178a558c3bb09a1 0x1f1428e84ff1176 0x2ad62a285a09567 0x2ae621a8ab78836)) (q (w 0x2ad255dc4450e8d 0x1adc34d4abd8b86 0xcbc06f8ab4957f 0x70446c4ac18aae) (w 0x1eec3728ac09587 0x107c2694ac58f96 0x1efc55a8ac78836 0xd2455c8abd158a))) (q (q (w 0x1f143de85750f72 0x24ae2a387871256 0x147445b88a90b09 0xb343d948a98f8a) (w 0x1ec445687b505e6 0x2af6026813a9573 0x2b1621a8029086d 0x15d43dc4ab7956e)) (q (w 0x170c3e58ac11593 0x2b0456387be9583 0x2adc3dd8ab50f8a 0x1f2a560c7bd1256) (w 0x2b0455a85c3155e 0x24ae4958ab70f76 0x24ac23b841f1569 0x2ad61e088a89257)))) (q (q (q (w 0x1312495c5471255 0x1ed255bc58514d2 0x9dc1854ac1915a 0x2b360d7830a9597) (w 0x11ac37f87010d45 0xaec15487b2959f 0x15cc4954ad18562 0x146c21e85f29257)) (q (w 0x1ee41e08585098a 0x22b43da828f0aea 0x2b141a4843495a7 0xf04262843d15ab) (w 0x1c9256bc5750f72 0x194045820b013a 0xebc26485890117 0x15d43dc832f0782))) (q (q (w 0x1a0c3708ad70f76 0x17e438787110d5e 0x1f143e685a10b5a 0x2b6606b843a95af) (w 0x2b5a56dc28b0be5 0xe9c1cf85570a8a 0xc942b387cd0906 0x162256bc7c31256)) (q (w 0x22b454d4add8782 0x2adc28d85ed049e 0x1f0c3c38a1b087a 0x10f428d8ab69537) (w 0x2b7e50d828b0bda 0x1342570c4531435 0x13543df4ae388a6 0xc941d1839f15ae)))))) (q (q (q (q (q (w 0x263256bc92b0f86 0x9bc1388ae5804e 0x9c40b88ae495cf 0x11dc3de4ae584de) (w 0xc941d1839915ae 0x24ae2b987c31256 0x2b4a54dc59d1535 0x1c3c38886af0dc2)) (q (w 0x16b42e285f902f6 0x168a569c7c30f0e 0xf0456985451536 0x24ac2ab85750f72) (w 0x8d456f817a9537 0x10f42624ad38b3a 0x1c4413789310d5e 0x17e40bd870f0516))) (q (q (w 0x2b4c2d185ad0b8a 0x15142ba87b90782 0x24ac2ab87c30f0e 0x24c647c84c88e1f) (w 0x1f34241870f1535 0x286a387c5670ad6 0xc942088a9b882a 0x1c3e49587c30e1e)) (q (w 0x1ee41e08aad156d 0x1f3424187cb0aea 0x1f2c28e85570ace 0x2b4e3e287bf0e1e) (w 0xcbc2c289e90851 0x1eec3728ac90782 0x1474569832507e6 0x155c3e1870f0f96)))) (q (q (q (w 0x1efc3e2892b07b6 0x162404583ae8e1f 0x1ab436f86850996 0x1a4c34b871b0e02) (w 0xcbc55d83c10852 0xf6c2ab85750f72 0xe7c1d387c51256 0x1f0c1fa83250f7e)) (q (w 0x1c3c3de83f70f76 0xe7c268408b9256 0x44c3d9470f8746 0x2b5e1cf84d495a7) (w 0x282c54d4adf8746 0x1c44af4a9b864a 0x2b7e56f808a95d3 0xc9451cc4111471))) (q (q (w 0x22c49587c315be 0x24ae55784288117 0x13fa56fc3090f69 0xa1c1374aeb8a3a) (w 0x2bbe058827095db 0x2bc62e282350b45 0xaaa045c5730115 0xa241394af384b6)) (q (w 0xd2401580290f6a 0x8ec3d98ad9056a 0x2b0c1bc8554856b 0xa942aa4379802a) (w 0x9444d813f06ce 0xde406a843b064e 0x1a042fe82b51516 0x1ab435b871b0e2e))))) (q (q (q (q (w 0x16ac04587870d6a 0x17043e684830b5a 0xad62ba87b90b42 0x2c05783490875) (w 0x2b5421e84c5056a 0x16ac2ba87b90782 0x16842e087cd0906 0xde64d68724856b)) (q (w 0x17b4545c1ab0615 0x251452b817b051e 0xbcc3da87b3046e 0x1e1c3e187b1115a) (w 0x4b24a2c59b15b2 0x2b443b380fb00be 0x17142fe80c30562 0x1c5c4a285a50b5a))) (q (q (w 0x120c26286b50d6e 0x2ae202fc787002a 0x1f342e0860b15b2 0x153c045834900be) (w 0x10f43e18325056a 0x15d43dc83c115aa 0xad6012813c80bf 0x243c389a50876)) (q (w 0xd24501405f80be 0x17e2ba805f0016 0x1ed24a2c2f315a5 0x9cc520828911ae) (w 0x1ec448889fd01b2 0x1ef45008787128a 0x17e3e1832500be 0x114c488c57515a9)))) (q (q (q (w 0x9c202fc05f0f7e 0x640034a038bce 0x10b430e836f07d2 0x1aac44d83af0852) (w 0x1c6c35e86810d26 0x131413186ad09c2 0x1ee455d83c1065e 0x1f043c287b70aea)) (q (w 0x1eec3d887c50a6e 0x251450042638906 0x1f0c19282630f7a 0x10f452142638f62) (w 0x4e4574813c95a7 0x26c00f895e95b3 0x16aa00fcad90276 0x1bc46c82af0a9e))) (q (q (w 0x2b6400f8021026e 0xf1426a8725074a 0xd4a56cc7870776 0x5c544851f0066) (w 0x3b44af872508d2 0x1941b7813b003e 0x1a1435183af0756 0x1a5c38d87010cea)) (q (w 0x1d1c065842d0d26 0x1edc24083a5073a 0xe1c3e087870f0a 0x147c281401f865e) (w 0x26b423482611512 0x3b407e8767091a 0x19403380690276 0x1b2434286a3075e)))))))) (q (q (q (q (q (q (q (w 0x1c6c35b87010c6e 0x10b4349869b0d2e 0x29e439287470196 0x1f043c287b7003e) (w 0xbcc3d9832f070e 0xbcc3d98ad915a6 0x1ec43dd83250f8a 0x98c3df85750f72)) (q (w 0x7e02f87c30b1a 0x18de3de837513f5 0x163413187bf003e 0x7e02f87c3064a) (w 0x1f342e08ab90c15 0x2a9a00fc08b003e 0x2a2430e851f0d56 0xdbc1f48019000e))) (q (q (w 0x226c1d78429085a 0x1c6c36486810d26 0x131435a86ad0d6e 0x14ca131c3c1065e) (w 0x2aec131461d834e 0x1e143db85750f72 0xe1c29b858d0f82 0x1a5e24187bb0f8a)) (q (w 0x9cc30e845b0be5 0x235c30a87b50512 0x28043c381130222 0x1ef426187c3064a) (w 0x17c3e183250d2e 0x31409e4697803e 0x1352553c42d13f7 0x18541384abb8776)))) (q (q (q (w 0x169415785e7021e 0x2b4e53a823b0a9e 0x2b662e282350b49 0x1ed41448a5b14a5) (w 0x1e1c26b8ad311ae 0x12c41ce8ad90f86 0x28441394a538bee 0xac42d681a30bfa)) (q (w 0xc1c52d8a5f044e 0x235c3da82890616 0x135421e8ad307a2 0x2846529878709a6) (w 0x33407d80c3025d 0x89c0d182730c2a 0x1ed4144830b14b6 0x2b4c1e883a111ae))) (q (q (w 0x12343b384d309aa 0xc943c38a110902 0x1ee4197801f15b2 0x1f0c34b87bf0aea) (w 0x18dc3e2805f0f76 0x1f0c19286970f7e 0x1efc13187b8803f 0x12bc21e85750f7a)) (q (w 0x298450d8481094a 0x1edc00f87cd0b82 0x14dc2c687c10f0a 0x1f0c19283870f8a) (w 0x7e045805f0f76 0x17e216892d0989 0xc5a252c4630869 0x1aac19586158ce2))))) (q (q (q (q (w 0x59c26c864b09fe 0x16e42dd819d0b42 0x22dc2f1858b0b5a 0x1adc38286c90dd2) (w 0x2adc26285630d6a 0x168231bc3c10a3a 0x1a5e2d6867189b2 0x16842d582530ba9)) (q (w 0x35c4fe82728d6b 0x9dc13c87b112c6 0x13643e587871566 0x258e3e185f70d6a) (w 0x1c9416589ad0ecd 0x257c0e08a3f055a 0x22b417987b50f66 0x178c383866b0c7a))) (q (q (w 0x35c01c87b104f2 0x10ec06280d5134a 0x1e143db8963064e 0x1f2c28e87c10f0e) (w 0x2b5421e87470f8a 0x1f0c19283870aea 0x18dc564495f803e 0x1e143db86e50906)) (q (w 0x1f143e583870f82 0x258c52287be92c7 0x257c3e1801f064a 0x1ee4372863692c7) (w 0x120424f85750f7e 0x258c3de837508ee 0x1f043c287b712be 0x1f0c19283870f8a)))) (q (q (q (w 0x28a24afc01f0f96 0x1bfc2b2870103a6 0x1c242ee8ab50db2 0x13842d086bb0b5a) (w 0x1f043c287b709b2 0x1f1428e85370b1a 0x120430445658782 0x16b438d86ad098a)) (q (w 0x147427f88bd0d82 0x2b52360c3c10f8a 0x7c2ba88bd88c6 0x10ec15a834892c7) (w 0x183c2ba8ab901ae 0x1f0c0458963120a 0x1b0215ac95f0f9a 0x15d43dc832f0aca))) (q (q (w 0xe1c3e2808b0dca 0x15963e687bb0f96 0xad42b28a470f7d 0x7c3e1832512be) (w 0xad645885dc803f 0x24422b2c9730995 0x1a0444d46c1889e 0x98c35683690e36)) (q (w 0x29843e68483098a 0xcbc1e0843d0832 0x1edc2ba87b91436 0x16343e187c10f0a) (w 0x170c3e2808b0a6e 0x257e35b86a68d03 0x1a063df86810f75 0x1b043408a0b1435)))))) (q (q (q (q (q (w 0x7c2e1831f0f86 0x286c20c84768d03 0x45c23f46c18a9a 0x1a0436087bc92c7) (w 0x7c2e185a10f86 0x120c2b082628d03 0x15d43dc832f01be 0x1edc48887bb0dca)) (q (w 0x14dc2c687c10f0a 0x106c3e286810f96 0x37e00f85c70f9a 0xcbc44d88b9116d) (w 0x1ee456a87bb0dca 0x1ef423b836706f6 0x1f1434087cb01be 0x7c20f841b0b5a))) (q (q (w 0x37c26987be81bf 0x37e00f841f0836 0x120c31b8561156d 0x11dc1e0851d0f7a) (w 0x1f043c287b70a9a 0x11343df85750f72 0x16843e286810f96 0x106430487cd087a)) (q (w 0x7e04580df003e 0x10b40628a6d04e5 0x1b9c13c86990f62 0x13fc13b86c70e8e) (w 0xcbc31bc51d1566 0x16943e285750f72 0x1eec21e85a109b2 0x37c34087cb003e)))) (q (q (q (w 0x18de31b87c4803f 0x18da360c2f30f65 0x1f143dd832f155e 0x168426c85a50f96) (w 0x131231bc5750f72 0x2b5431b46e58782 0x7c06f86810aea 0x235c11d88ac803f)) (q (w 0x18de059813881bf 0x1f12340c0d71159 0x44c46b491195d6 0x1b164c186c492e7) (w 0x260e26a841909ad 0xaaa463c49d118d 0x14024d2c0fd0596 0x1b2438285e304c2))) (q (q (w 0x2846057813884c3 0xeaa514c9050c11 0x7640e14a45865e 0xcfc21a4a53853e) (w 0x7e2b9801e9567 0x2c45094ab59472 0x9843d84ad387fe 0x1a9c01186b704ea)) (q (w 0x1ef40768469027a 0x147409c8787002a 0x135c21e843104c3 0xe7424087c507b6) (w 0xc9424f8ad307f6 0x13642cf87c3156a 0x12409e46a7803e 0x10c4574c13915b3))))) (q (q (q (q (w 0x2b4c35384d715eb 0xc9400f839d093e 0x982353c7c3156a 0x1ecc4d28767091a) (w 0x1ec445682f30f6a 0x1ef409e802304ea 0x13641ed8787002a 0x166451487cd0b3e)) (q (w 0x10f41fd87c30116 0x1f14269801f0862 0x7c55a8ad30d4e 0x98457a84d284c3) (w 0x1a9c55a801f15a6 0x1b9c34c892a84c3 0x1eec19789110d8e 0x1f141ed826107ee))) (q (q (w 0x7c26c85750f72 0xa244b987b484c3 0x11f4353c9450f62 0x146c2f68ad3093e) (w 0x1a6c35b86c909fe 0x10443dd832f0852 0x286c5708a9b087a 0x16642a682610f96)) (q (w 0x7c1ed87c309b2 0x9862ba87b90f8a 0x135a2a6c3971499 0x6940ca469b873a) (w 0x2b4a0cac27104ea 0x10a2363c01f156a 0x15342aa49119232 0xfcc19282610116)))) (q (q (q (w 0x15363e1801f0d8e 0x2ba409c82a50231 0xfec34d84311233 0x1f0c1f983250962) (w 0x24ae52183248d37 0x7c36387c307e6 0xc1c1388ac09537 0x10c42298a3311ba)) (q (w 0x12bc34d85a31536 0x1b1c1f9832504c2 0x1a6e2a687c3003e 0x30c1d08a530269) (w 0x289c26a891915d2 0x1e1c06f87b514f2 0xc941fd8a430862 0x9d248cc7c307e6))) (q (q (w 0x2ae40bd8195030e 0x289c18485d503b2 0xf442c588a10416 0x1f0c3c384d50776) (w 0x1b8c3e287cb0a3a 0x1f2c45b86ff0e02 0x10f43e285ad08a6 0x168c269843109a6)) (q (w 0xc942a6869b1232 0x7c3e186c707e6 0x37c56f419584c2 0xa9452981c303ae) (w 0x134a0e1c04f0f0e 0x9c137454d893e 0x22dc3e585e704e2 0x10a4349871b0df6))))))) (q (q (q (q (q (q (w 0x25143d8854d087a 0x70c2d185ad065e 0x155423e804f002a 0x1eec1928375093e) (w 0x6541fb83f507fa 0xf6c04587c30f0e 0x15d43dc87c5003e 0x1441c0408b84c2)) (q (w 0x70e14485ee832b 0x912130c16509c9 0x57c0c9424582c6 0x139627c85d08327) (w 0x13a22a6c4f90ba5 0x58c12144e982ca 0x7160b081c48487 0x71a0e4c1610391))) (q (q (w 0x57c0cb41c782c2 0x173e27c85ce832f 0x2372120c1630481 0x13e42ea45d189f2) (w 0x15be27b856e8ba7 0x14d2299c4f50a65 0x13dc2b8453589ea 0x17560b188e48ae3)) (q (w 0x2772349c2fb1131 0x13e44e7469b80f2 0x1bfe0b28a308d8f 0x28ca38dc4f91501) (w 0xbdc4a24787883e 0xdce18783729143 0x8ba295c4ed0a55 0x55c0c0415b82b6)))) (q (q (q (w 0x8be18883ee8303 0x60a0d9c1590365 0x57426f418382ae 0x13760ae84dc87df) (w 0x72a26fc15d09c1 0x58c51741cb82c2 0x2376180893889c3 0x29f2472c16d14a9)) (q (w 0xc445444919861e 0x246e489891a9273 0x1a4a2c16d1469 0x185c003461f8c3e) (w 0x186630c80068c2f 0x6a003c61b000d 0x19140b3401b8c56 0x18ae32381668c37))) (q (q (w 0x59a322c64902cd 0x198c17c41678c96 0xc5e337831685f3 0xd4a323c67706a5) (w 0x19fc1c943538cea 0xe4e33e83928c93 0x1902207c691081d 0x1c0420746418e22)) (q (w 0x18c63738630881f 0x18d2323c6b70c8d 0x19ac31e46358cd6 0x190e33586428c7b) (w 0x1aea00dc66b0035 0x1c2432a464b8e12 0xbe638482f88cab 0x185a32dc70b0cb5))))) (q (q (q (q (w 0x1c2c31546178e16 0xc5e38583168c57 0x191230cc6f90c31 0x1b7400346458df2) (w 0x18b6355862c800f 0x194a30ac6ab0c29 0x199430f46538cca 0x57e0af80148c3f)) (q (w 0x520b6c16d0029 0x55400a416582ca 0x5860b0801482ab 0x520b1c1630029) (w 0x1e5400a416b82d6 0x19963d180148cc7 0x52335c7a90029 0x1eac00a466f8eca))) (q (q (w 0x19de3d380148ceb 0x5ea00ac7230029 0x440bd400d801a 0x4e009817a8023) (w 0x13720bdc31307dd 0xc4c26f43ef8626 0x5ee275817a89bb 0x13721f7c4eb07dd)) (q (w 0x13cc27444dd89d6 0x13a627986fe89bf 0x1e1a33ec4150e35 0xe7c2b7467f89f2) (w 0x1aae18089808d23 0x22da35bc25b1289 0x15cc04546bb9222 0x1b761b68a448117)))) (q (q (q (w 0x22c1308ac70b41 0x1be620884d28dcf 0x1f0c1928a390dcd 0x1bfe35086828dcf) (w 0xbcc3da82890f61 0xbcc06b87b08e03 0x1c2e13385d48e13 0x1c4604582610b41)) (q (w 0x15fa38dc0b70b45 0x290c218813d0d36 0xc7c130871b07fe 0x1d9601182748e47) (w 0x22c37387230e21 0x4400681628e23 0x168438d83fe8e47 0x1e1e52186e68e37))) (q (q (w 0x13543cac3cb0afd 0x1f0c35a84af0f47 0x22c373831f04c2 0x235c18387b48f4f) (w 0x4e401080da8f53 0x8ec11f82a10276 0x12c452d830705d2 0x1e8c22985e70f6a)) (q (w 0x17042e28a4301be 0x22c37382610b56 0x2a8a3d3c7110f4e 0x1eae138826f01a6) (w 0xbcc3da87b10616 0x71a488c7b311ae 0xaa40ba8945809e 0x241433f85d30556)))))) (q (q (q (q (q (w 0x2c0588a209303 0x26042e88910939f 0x260626a87c3120a 0x26aa4eec1d9038d) (w 0x2444517c00f016a 0x260422985e707fe 0xc7c04587950f0e 0x1c443d3859d0dce)) (q (w 0x1e1e1bb847c8e23 0x22c3d147958226 0x1b9e38886e7093e 0x1ee41978aaf0d75) (w 0xf2e1e584d48e23 0xabc155837713b9 0x25cc06f88d708fa 0xb2c07e81308f47))) (q (q (w 0x9dc45385e28263 0xa8423583070d46 0x247c1d847a781da 0x1f0c45088e89223) (w 0x104c53548e98f62 0x168c20a85aa9303 0x28c64ba846c93bb 0x194519c0ed0275)) (q (w 0x1a244af83ad08d6 0x1ee41b68a850daa 0x28d626b85790776 0x10d251cc5790f71) (w 0x28d43e34a458a22 0x13643e687bd0902 0x106424e84ab1302 0x99c15084e0946b)))) (q (q (q (w 0x4f418583090166 0x1624032820b0276 0x1b3c34486e1075a 0x294e2ac8a850daa) (w 0x1f3452ac9071491 0x135426983bb14a6 0x28d43e380df0f6a 0x1b9c04587c3064a)) (q (w 0x294c50385a494a7 0xea453f87bd06da 0x1b9c3e18325146a 0x28e426c808b0f8e) (w 0x28d45034a538dce 0xc943738a530b42 0x28d437c808b0f86 0x22c37387c3064a))) (q (q (w 0x18340f2856e8df3 0x28d607e82aa940f 0x17fc529c8fb08d5 0x29ae15d848d01ea) (w 0x12407c819102bd 0x29e609e813904ea 0x3ec09d8043025d 0x34c066816494fb)) (q (w 0x2a2616e83089503 0xf6c3384a9b801a 0x2abe52186f88ce3 0x1ad436684d90a79) (w 0x18a42ff83db0e1a 0x1f0c24084b1130a 0xffa55ac5f7063e 0x1a5c2fc4ac18162))))) (q (q (q (q (w 0x1564367892f150a 0xef419889388d2f 0x1a5c34183ad0762 0x3b4079813b00ca) (w 0x1f04233846b07b6 0xffa1dec36d0f0a 0x16b456885a1016e 0x17fc2fc84d90362)) (q (w 0x27543868a850a82 0xef434bc6a5020e 0x11941c3831f0f76 0x1d9c240836d0ab2) (w 0x18f41bc4ac78962 0x262436b8279147e 0x35c0678a850f62 0x4e426c8021018a))) (q (q (w 0x3b407986b50276 0x1f0c233846b07b6 0xc7c3c287b70f82 0xde63e585f7070e) (w 0x185431085290f4d 0x1afc56882ad0a53 0xb1412685b90d7a 0x17e40bd81b10562)) (q (w 0x1c3454285410bfe 0xde4352810713aa 0x1f2c55a87470f6a 0x29ac3d98ac708a6) (w 0x1f0424084b10ece 0x13ec2c687850f6e 0x2abc21e86f9070e 0x15e43dc836d0ab2)))) (q (q (q (w 0x1b5e04587c70dce 0x1e9e37c831f08bd 0x1a5c24683bd0f8d 0x11941c3831f0f76) (w 0x1ee41b6848d0df2 0x1f1c2ac86e70af2 0x12341bc43bd8116 0xab429487b486f3)) (q (w 0x16e435e86bf15a2 0xac416082c5049a 0x17fc2fc817b0362 0x27543868a850a82) (w 0x1d1c1bc86a5020e 0x1ecc1de84530f96 0x1edc3e0848d14d6 0xe1c27d858d0f0a))) (q (q (w 0xdb42ac8aaf087a 0x1be437385790f72 0x30a126c08b0f8e 0x4bc09980ab04b2) (w 0x64413940ab8272 0x1ed43d8828901a6 0x1ecc46b898905e6 0x2ac07e80fb01f2)) (q (w 0x9cc0d7853484b3 0x10ec536859f0a32 0xd0c06a87b114f2 0x3e43d9898905e6) (w 0x1e9c05580fd01f6 0x1d9c26a83a104b2 0xc7c37386d7049a 0x71a126caaf0df2))))))))) (q (q (q (q (q (q (q (q (w 0xabc16483798096 0x2aba1dec13b0556 0x26ec2fd45298f4e 0x344c446978b12) (w 0x169235ec0110026 0x2b5c53046d787b6 0x1ee2294c4af0a52 0x1f323d3c579078a)) (q (w 0x14a637c824d0a52 0x64421d859d04e9 0x4f457480810686 0x28a43078ab901ae) (w 0x12bc3e183d1073e 0x12bc26a86e70af2 0x29ae00581189453 0x14a2536c0650279))) (q (q (w 0x1be412687cd1452 0x14a60668270849b 0x5c41744a29847a 0xe741d08259044e) (w 0x9660ee831f07a2 0x127c23b83f7148d 0x9bc0c889888743 0xc2a53cc23b022e)) (q (w 0xa2453c87a904b2 0x11f41fe83a114c2 0x23a41ca839f08ee 0x1e8c3da84d5093e) (w 0x22e24f86e70116 0x11ea12cc2cd0c1d 0x22c3de439587b6 0x10ea045c6f9049a)))) (q (q (q (w 0xe7e06a824d8686 0x15642c886ed0bf1 0x1c421d0c5af09b6 0xe843e387c50aea) (w 0xe863e285af07ce 0xe843dd83b515a9 0x1f3420984190902 0xc9424e87bd0956)) (q (w 0xe8604587c90f86 0x24621dac2b10611 0x1bfc23343ed87da 0xe861d087ca8ddb) (w 0x10aa37cc8fb08d1 0x119a388c46912ea 0x15641b685f911f6 0x15cc2bc87c70f72))) (q (q (w 0x17e44b483aa8f47 0x1f1a3d4c55906da 0xc9c3d488e98ae6 0x1eec55984350f72) (w 0x1f3424087a307ce 0x1ef420984190776 0x1f243e585af093a 0xc9425587cd0116)) (q (w 0x106426b83a10f86 0x90a1d0c7c3064a 0x1ea615682a90216 0xc9420f84191435) (w 0x1ba247dc3a10f86 0xdb42c2846712be 0x15e43e387b90ab2 0xf9c1dd84810ae6))))) (q (q (q (q (w 0x15641b6862892d3 0x25a64b487cc94f3 0x25a43dd850b0869 0x23ec2f584d70a36) (w 0x107c20984ab0832 0x1f0c192849d0f7a 0xe861d0808b0f92 0x1f0c146828f0d79)) (q (w 0x23ee1058aca893b 0xaec07a86f90bf9 0x164429c85f892d3 0x1eca29cc92f08ce) (w 0x1a1c1d84aaf8e12 0x1ecc46b87009567 0x2ad633482fe8e03 0x2ae606980cd1311))) (q (q (w 0x134a563c0fd0f65 0x155c2c24ad18742 0x1a643e686250c12 0xcbc35d84290b5e) (w 0x12343d146bb8a3a 0x7444804ad38b5e 0x17ec15b85250a4e 0x1b7c38685850b12)) (q (w 0x11b414d859483a3 0x1ecc0e881071332 0x1e8c3b384890262 0x1f342d7855915a6) (w 0x15cc3e3836d14aa 0x1f043dc86bb0f8a 0x10f420387850f6e 0x1f0c192841b083a)))) (q (q (q (w 0x22a2098c3bb07ce 0x29543e685af0ab2 0x4c42ba85790f8e 0x22c3e484d50776) (w 0x11343dd843d0742 0x57a098c7c3064a 0x2ba413a810b0046 0x314116813d0272)) (q (w 0x245c4cc842b0b2a 0x1ee20e8c5e10df6 0x15cc2ba87c50d76 0x183430481e51492) (w 0x235c0e885af0f9a 0xeec3da827d115a 0x10f41d084d50262 0x1eec1f387470836))) (q (q (w 0x1f243e18325089a 0x4c656887cb0116 0x1f120e8c6230bc1 0xa6e2b988a7138e) (w 0xeaa203c6150d95 0x122619788b71172 0x1224311c5730f89 0x11dc1b387b914fe)) (q (w 0xeec23b85af0766 0x1226038813c8767 0x262446380d307aa 0x1824483810d0ade) (w 0x1f2426a83b30f9a 0x1eec20d843d0116 0x1ec423b8051089a 0x11ec4b987b51142)))))) (q (q (q (q (q (w 0x1f0c1928ad10822 0x4c43de87cb0742 0x2b1405689888263 0x34c09e43a1886e) (w 0x1aee24689688767 0x1b2e2b185611201 0x176c185820b0b15 0x77411345db84ee)) (q (w 0x178a3d1c30b060e 0x177436f86fb0bb6 0xac418345db8df6 0x22e62ac85849153) (w 0xc94098845715a1 0x281c30441318f86 0x89a2e5c5cb118f 0x2dc4e74969850e))) (q (q (w 0x273e12d84e4938f 0x26b2503c6f10d45 0x9421d4a498c7a 0x18244e7860e94ab) (w 0xc9c1ed8434939f 0x1941d84ad188ce 0x1af256bc13b15a7 0x12dc19246bd8f86)) (q (w 0x15642fc44b5896a 0x2b46568889a95bf 0x10e421a80b10805 0x2ab655687ca95eb) (w 0x168257bc36d0f8d 0x168a57cc5c707e6 0xe2c1d54afb8b92 0x6430f438b871e)))) (q (q (q (w 0xe3e1d783ab0082 0x10a421680a7045d 0x8bc1c7868e95fb 0x8be214842d014e) (w 0xdca1c7c1450e8d 0x1a3e1d783ab0082 0x118a126c0d90499 0x10ec20d8aff86ae)) (q (w 0x10d2580c0d10b4a 0x23b42634b038672 0x16bc56f48ed8bfa 0x2c1e1c78766960b) (w 0x2622584c19104e9 0xb341564b0b8042 0x174c2e88ae4961b 0xab4128824295cb))) (q (q (w 0x23641574b0f855e 0x2c4e08282ac9623 0x2d42004b158382 0x2cc1384b1788fa) (w 0x2c6e240835a9633 0x28ba58ec32f0851 0xcbc2164a2f816e 0x2c86325817a963f)) (q (w 0x2c8e16481bb0559 0x2c9618d833915e9 0x2d4593c38308f9 0x2ca653f8401001e) (w 0x1af2595c23b04dd 0x19e449e4b2d85aa 0xcec21c4b2f8d1e 0x101e203852a8677))))) (q (q (q (q (w 0xc12295c0ff0271 0xf042644b318512 0x2c40268b0a9667 0x14ac23d847d0276) (w 0x93c122452b81fe 0x644585c27504e6 0x113c1924b3581a6 0x10fc262444f88aa)) (q (w 0xe7444f443f891e 0x15342f7489f8832 0x2c5e58b8476966f 0x9c0d282690325) (w 0x17b259cc4390a32 0x183a59dc5cd050a 0x19ea59ec56905aa 0x19540d94b3f8c3e))) (q (q (w 0x8e413a41b38c36 0x17e411585848cab 0x1abc49786b30c4a 0x2d0612d854c8457) (w 0xe8623483db0741 0x2d0e2b482e50c1d 0x4c25a2c52f15b5 0x15525a3c31b063e)) (q (w 0x1b345424b4986ce 0x2d3648284d29697 0x29921f1c3e307d9 0xf9c58e43ed8052) (w 0x280e50185a2969f 0x2d4611d81bb0551 0x2b425a9c1e50c19 0x11da568c96f020e)))) (q (q (q (w 0x29821ccc3a30732 0xe6422744a7894e 0x8ec155439987ee 0x22e61e088b896ab) (w 0x2d5e2e282370b49 0xe662278399094d 0xdca253c32f0c45 0x6418a83e1167e)) (q (w 0xebc11784290082 0x1ab44b789171136 0x188e1e084c500be 0xc12596c2551659) (w 0x8ec5734b3f8592 0x2d6e1aa84d696b3 0x17b25aec1ab0a65 0x15a43054b5f8b5a))) (q (q (w 0x172e2e5832496c3 0x13225b1c35d0bd5 0x16225b2c3c90292 0x5243924b6794d2) (w 0xc942b389ce96d3 0x22c645884c696d7 0x2db616f82db0d79 0xc1a5b7c31b0975)) (q (w 0x34421b4b718512 0x45423f4b7387f6 0xfec21b43fd87fa 0x2dde11f82ae96eb) (w 0x132a32ec65d02b5 0x100a5bcc58514d2 0x2b45484b7b8822 0xad42654a91816a))))))) (q (q (q (q (q (q (w 0x2df655f86f4856b 0x15ba0c9c1a30325 0x29a42c54b7f863e 0x2e0e1e484bf1703) (w 0x10a25c2c3e70855 0x23641554b8787ce 0x2e2e06681389713 0x2e362338975085d)) (q (w 0x13525c7c69b0279 0x2daa5c8c459120a 0x2db41834b6b920a 0x2e562e685ee9727) (w 0x135a5cbc41f0649 0x1bb436e4b919722 0x1a2436a4b9986da 0x282c48283ca9737))) (q (q (w 0xa3c2f943cb88b2 0x2e7e0f0860a973b 0x9ba5d0c2570c15 0x1ecc17987b10a1a) (w 0x14cc35e82c704a2 0xc2c18381ab03ba 0x2b325d1c5e906c2 0x2e8c1b085350356)) (q (w 0x2e8e20d854c959b 0x2d9c25f4ba58bda 0x96c2f64b678792 0x9cc0668244974f) (w 0xbcc3d88ba984de 0x147c3654bab8f66 0x15cc2db85b50f8a 0x24bc3e3858b0bfa)))) (q (q (q (w 0x1acc35785590c4a 0x125c0a484c716ce 0x1c9416583c90ece 0x6640d182251756) (w 0xc2c10581dd0d7a 0x1e143db87c10f92 0x2e9c158843d0f9a 0x16d624b88ec8a3f)) (q (w 0x23b624b814911d9 0x2a1c3e384a712a5 0x3ec0a785590276 0x1eec4c487470d2e) (w 0x9cc38480c501a6 0x1ecc17987b11452 0xf2447687670596 0x1af40d182250e4a))) (q (q (w 0x16b4185820b03ba 0xac45d3851f0bda 0x10f43df87cd060e 0x11543dd451f959a) (w 0xda41ed8263003e 0x90c5498a950b1a 0x42c3e287b90f7a 0xaa42ba80ed0d4e)) (q (w 0x14dc0dd82ad0ae6 0x10f43c287b70f82 0x1c0424e82c9051a 0x1a9c3de401f8512) (w 0x1f1c00f8b230906 0x2d9c3568559020e 0x88c392814f11a2 0xb243a383090416))))) (q (q (q (q (w 0x1f3428f8701093a 0x131a00fc43d0f7e 0x147e47b838f871e 0x14ac3b347098e2e) (w 0x120424184970f7a 0x162c37488f7098a 0x1ee43e283c10a3a 0x82c21e85750ae6)) (q (w 0x2a945b3452b8616 0xb6435e82250e4a 0x1f1238bc1dd0416 0x162428e83c11472) (w 0x17fc38a86250b0e 0x156438b8767092e 0xc2c105852b0f8e 0x13fa295c2b1087a))) (q (q (w 0x188419586bf09ba 0x1efc295830689bb 0x97c0ad452b8f96 0xfbc2c8859307ca) (w 0x188430d86bf0cb2 0x9fc3a3425f8d96 0x1eca1f2c3c70d96 0x93c3d882f3134a)) (q (w 0x23443a343ef8506 0xfbc35e82230e4a 0xc240d4843d07df 0x196414d86b08cb3) (w 0x28e214dc277087a 0x1acc31285890782 0x196647187c50ab2 0x10f414d87c707de)))) (q (q (q (w 0xc240d4820b04ee 0x178c28f87048537 0xe3a1f7c277087a 0x1f142b987c70cb2) (w 0x1d9c24b83ef0a3a 0x10f4184820b0536 0xa1c3d8429b84ee 0xb743d986bd05e6)) (q (w 0x74228fc2550596 0x125c1f747178b5e 0x156438485fe87df 0x14743e285730f8e) (w 0x147c3b3849707de 0xa6e21e829b0562 0xfbe2ff85830bc5 0x7c3e5829b0a55))) (q (q (w 0x1b2a00fc7bf0f9a 0x97a14dc5bb0b72 0xb0c15d85270a4a 0x17842ee88b7058a) (w 0x16bc2fe8b050bf2 0x1abc49786ad1332 0x178a12fc6b1114e 0x1f042c5858707ca)) (q (w 0x178c0ce87850f6e 0x9fc2f1419d8a4e 0x14942c5427f8a4e 0x67414d42c5878e) (w 0x1f2c2dd85b9058a 0x17f42ff85ad0bde 0x1ac4312892f114e 0x1edc3e086b30d5e)))))) (q (q (q (q (q (w 0xac4185820b0f0a 0xb64583419d860e 0xf2439282250d7a 0x7740ce84c7098a) (w 0x11e20cec3070616 0x29f402680c3082e 0x4e45c580211312 0xbcc4dc80ff0f62)) (q (w 0x1d9c16582d90f66 0x120424184970f7a 0x96c50e86bc858b 0xc1c18581dd0bde) (w 0xc1c162819d155a 0xf1e56487c6833b 0x1eea1f2c0f508d1 0x6743e64417888a))) (q (q (w 0x15520cec01f0f7e 0x11ac1b385eb0b36 0x1a9c08587bd0486 0x2c8c28d82a901da) (w 0x41c31287c70b16 0x2d9c35686b30ab2 0x1c940a783c911a2 0x78411181d70e8e)) (q (w 0x1c04144849d051a 0x19643e344798416 0x178c28e87c50ae6 0x1d9a295c6b1114e) (w 0x1ec40a282f3158e 0x4ec35e82830e8e 0x1ee439280750446 0x131c26283c10792)))) (q (q (q (w 0x6a423c87cb0a56 0x11e613b83090416 0x160e38082c90939 0x14ac49788a707dd) (w 0x1f2c1c786af0d62 0xac428f87670b06 0x4ca1c7c27708f2 0xfbe24e86a703be)) (q (w 0x4cc0ef8095044d 0xc240d480ff1372 0x125c16287bd0ece 0xb161c784810906) (w 0x1a9c08783a10f79 0x15643e38b2301da 0x1324356822b020e 0x11141e4814f0f76))) (q (q (w 0x127411187470e4a 0xfbc3b3422b8e02 0x120424184970f7a 0x2ab42c183090456) (w 0x1efc3e6819d058a 0x2c40af401f803e 0x35409f419d804e 0xb1622287488457)) (q (w 0xab21c7c69f0b55 0x112c3a443a1837a 0x3e448e43ef8fce 0x1d2228fc04908f3) (w 0x1d22295c7e70892 0x2ad43454659829e 0x1c264b783ae8d4f 0x1b2a4ccc04f02c1))))) (q (q (q (q (w 0x11e2549c5250a4e 0x704157447981f6 0x12c42568324954b 0x4c008891c955b) (w 0x7ec0c94ac78fbe 0x121454a41938046 0x2b1e0068ac69593 0x2b3620d84110b41)) (q (w 0x2eae5c383e712ed 0x4ea5d6c8a70bb9 0x10445604baf81fa 0x268e48b89a29583) (w 0x131c47cc8f908cd 0x2ece30687e89763 0x24461978911169d 0x28c61f38a31169d))) (q (q (w 0x2ed623689750851 0x2eca5dbc2370551 0x24725d9c481091a 0x11825dcc10f0216) (w 0x8ba22ec45d0636 0x118648b896f0dba 0x2a22563c7df158d 0x8fc1554a898446)) (q (w 0x2ef616c83069777 0x2efe16e82d9158d 0x22ee2f188bb0a05 0x183a5e0c27d0a3a) (w 0x168a5e1c1dd03c2 0x17e211bc2370b8a 0xdac2a045d98bb2 0x16e40b3861503da)))) (q (q (q (w 0x17e43d8820d0586 0x24bc2bd85890bfe 0x1abc3f086cd0c4a 0x149c29286ad0d66) (w 0xfbc55b84c50a3a 0x1f743c487d30ab2 0x178a0f6c3c10fce 0x229c3e8858b11f6)) (q (w 0x1acc35888ad0c4a 0x1f8428e83ef098a 0x7b43f185730aee 0x2a120f6c7e70782) (w 0x1f541b686290ce2 0x178c28e87e10af2 0x1c3438986cd114e 0xa6a106c55913ca))) (q (q (w 0x24bc2ff856309ba 0x178c37d86fd1146 0x15d43f087d50a3a 0x66410687e30ae6) (w 0x1f743c487d30526 0x1f9c2d787e50b76 0xb1c563420d84aa 0x2cc15443ef8592)) (q (w 0x3c06d44dd855a 0x19c61e287268c53 0x11ac1b685790fa9 0xb1426286ad020e) (w 0x1f8a162c13b01da 0xda162c2c50ae6 0x25944f24037835a 0x1bbc2c848fb8792)))))))) (q (q (q (q (q (q (q (w 0x10d40ce84388ddf 0x2bc010816292cb 0xc9420c847a956f 0x10ec21b83571402) (w 0x28160678a04978b 0x7745e3c25105d5 0x2f2e13582ae9793 0x58a5e6cb7b0871)) (q (w 0x94c1204bcf815e 0x25aa5e8c5ab0b42 0xfdc2d54bd3819e 0x168412985aa97ab) (w 0x9042d54bd787ee 0x2c3a5ebc3f717ae 0xe3c1c14bd9837a 0xe0e0898a0111b2))) (q (q (w 0x219a1c7c1510ea9 0x4444de4a018aea 0xabc1638242937b 0xa0c1224bdb855a) (w 0x4e25eec27504e6 0x44409d4bdf819e 0x2f8e122827097c3 0x2c2c4c68171034a)) (q (w 0x27dc53484cc97cb 0x182c1d184ba899b 0x84c3944be78c1a 0x2fae13085aa97d3) (w 0x162a5f6c99110f1 0x155c2aa4bef9376 0xd841ac843897e3 0x2fd63028b4097e7)))) (q (q (q (w 0x10ec21b802513d9 0x2f940118b0a93db 0x16c42d9890097cb 0x2fde200847e8b63) (w 0x11f25fcc5c10b41 0x23ba5fdc0ff0952 0x18a25fec0d3019a 0x15e413046298012)) (q (w 0x1004209847c97ff 0x34c5e7496392c6 0x17ea600c27304de 0x68c4df49a99352) (w 0x34c4c6817102de 0x9c24dfc27104de 0x183a601c0cd0c6e 0xf2c481456d8ada))) (q (q (w 0x15402c89ae8797 0x3c405c812680ab 0x301626d859281e3 0x902603c5c1152d) (w 0xe5c1288555053e 0x159e2b386090c16 0x182c237829f0aa9 0x181c4e8446f8c12)) (q (w 0x1834150847c8c0f 0x11bc2a385490c0e 0xd8438d85ed0baa 0x2dc2b38325089e) (w 0x2b342e085a30b42 0x182c166829088df 0x5cc27b8bed0482 0x2dc2eb846f02f2))))) (q (q (q (q (w 0x11be2e085a30b42 0x1c8c2b482d50c15 0x17ac2ea824f09ea 0x2dc23785ef14e2) (w 0x11be2e085a30b42 0x1cb22a3c32f075d 0x162a2b3c3c90782 0x127c22d4607878a)) (q (w 0xc9406a8ac108fa 0x2b3409c84f506c2 0x256c3e849d18b42 0x15444e848ad915a) (w 0x5c412082a51586 0x168405b83610a66 0xf045bc45518b46 0x4bc18582ea92b7))) (q (q (w 0xe9e1d183a7025f 0x15541cb839b025d 0x11bc15680c3074e 0x9040d5816f0bd2) (w 0x168c05b853302e2 0x16845668361064a 0xc14456412f89ea 0x5c4120812f0542)) (q (w 0x14cc0d585a3016e 0xd842a885770bd2 0x127c23e412f8b42 0xbdc3ef437586ea) (w 0x282c08983748737 0x11642bb86e70736 0x2dc09785ed0baa 0x2b5a1bac5a10b46)))) (q (q (q (w 0x1eea1cdc6990d0e 0x1f821d3c7d705ee 0x1f522a8c7c505ee 0x1ee2373c7b905ee) (w 0x1f542ba857705ee 0x22b417b801e93a3 0x10fc2498b2e95af 0x1f6c3f483c10c46)) (q (w 0x2b5c3c487d30fba 0x1a6448b86870d5a 0x10fe21e832f0852 0x274421f8ad70fad) (w 0xd2c2bb85750aa2 0x11941fb837508b6 0xf6c237858d0a6e 0x4f21bac5a1159a))) (q (q (w 0x1d5446881391366 0x124e07e8138887f 0x10fc24184850f06 0x1c8a21fc3c1098a) (w 0x15461278b23051e 0x41c23480ed115a 0x1fa4241843f0d5a 0x1f7c3ea87d90fb6)) (q (w 0x15d42bb8ad70baa 0xdd438d84530862 0xf6c237812f0bda 0x10f42d185a1016e) (w 0x58a097c573159a 0x794156810f01aa 0xb2414843758baa 0x286c5f9837503d2)))))) (q (q (q (q (q (w 0x1c8c2ea81bb0ae6 0x2dc53885ef049e 0x17ac27a85a30b42 0x6541564375825e) (w 0x6ec0f081dd0aaa 0x15540238380832b 0xfdc0ca837503ce 0x15cc50d83190aea)) (q (w 0x93c39185d50376 0x168405b8a710bde 0x4bc2f584f50b46 0x11d42a88290808f) (w 0x2dc2ea84f5049e 0x79e08982ac832b 0x1c6c0ca855503ca 0x15cc50d831b008e))) (q (q (w 0x93c27a87230376 0x17bc53885eb0baa 0x168c2d080b7025e 0x1214498846a808f) (w 0x44006866a825f 0x864006419590ee 0x7640e44375843a 0x44006878e887f)) (q (w 0xbcc3c744758ff2 0x188e03d813c8aa3 0x1f622a8c5511239 0x1b02498c7f305e6) (w 0x15ec0cb46c185ee 0x1bfc1d641978412 0x2a524d9c46b0dff 0x15f453f49d18886)))) (q (q (q (w 0x2c8e1f38a9495af 0xfbc16482f70d79 0x2de60098474965f 0x1204246860f0fd1) (w 0x302e08782ac9813 0x11c4606c4130805 0x304646583ac981f 0x304e1e2836d13ee)) (q (w 0x3056305841f09c9 0x294c4f24c178c1e 0x4c3c94a5386da 0x3066408800d0022) (w 0x306e2d189dd0ba1 0x4ba60ec07b0f25 0x5b260fc36d0786 0x3072610c07700f6))) (q (q (w 0x1ec0b04c1d80ee 0x4f405a8c1c9847 0x22c42f04c258272 0x270c03f898c9163) (w 0x43c3c94c27827a 0xbd43f54c298216 0x6340c887b51852 0xbcc61487ea9857)) (q (w 0x30ac45687d1031e 0x234e46987ea831f 0x30ae409832f1011 0xaa2616c3e70d75) (w 0x305459e4c2f84aa 0x274259ec2d50ad2 0x230c35249d187ce 0x305612182a89187))))) (q (q (q (q (w 0x1392618c2d50f51 0xe8c2b749db93b6 0x30d6306860b1867 0x9d25a9cb530c11) (w 0x6ec5174c378166 0x93c6174c39855e 0x6a40d28208985f 0x276e4ed85ce9877)) (q (w 0x30f624184850f05 0x1fd4087810b0f3d 0x310612689ec987f 0x310e08587f90025) (w 0xd22622c07b12a9 0x2cc13a818d0afa 0x2d421d843706ae 0x2d9a623c0d712aa))) (q (q (w 0x145c5104c498426 0x10ec0598275188e 0x311e06b8955016a 0x312e3a581450ed5) (w 0x1d52626c4e90b45 0x27ba627c85f0896 0x235c4694c518afa 0x35c56c8c4691a7)) (q (w 0x311e1e1856495b3 0x4e2629c3c91165 0x14d256cc0d715b2 0x167c28c81af17e6) (w 0x644126834304ea 0x14d600580d7166a 0xa540c5824f04e9 0x15dc0e44c5591a6)))) (q (q (q (w 0x694469807b0412 0x240b782870352 0x314e0a78c5298af 0x1d1c39287c50f7e) (w 0xc7454d4c598f96 0xb7423a4a9b88c6 0x1144045830905ea 0x4d254dc00b1536)) (q (w 0x11d450481df0962 0x114404582f50ff2 0x7842aa857e826b 0xc741c0800d03ae) (w 0xc0409a84630632 0xfcc08c80c31536 0x310421c859f07ee 0x4f409c807b004a))) (q (q (w 0x2413a8bdd1386 0x315414185350016 0x27cc06b8ad918ae 0x234a09acad901ae) (w 0x2b6409a82890c46 0x2ba42a8413581ae 0x1f4229ac1350c46 0x2a6e46a87eb05e6)) (q (w 0x2b6603d80770aa1 0x11d623a82f3158d 0x6dc2a880d50a69 0x2b6423a82190412) (w 0x4d454d828d051e 0x2d42bd8c508a6b 0x2f76067800b027e 0x4c56382f30ff1))))))) (q (q (q (q (q (q (w 0x15ec50989ec98a3 0x14d40678bdd00fe 0x10f41938c468a6b 0x1f6c509c4370876) (w 0x1da421b814108a6 0x1c9c09c851f016a 0x65c032807311e2 0xbcc0f5800b019e)) (q (w 0x2b644f381968a3f 0x8643a485350a3e 0xa3414782f3158e 0x14d410181351536) (w 0x284c2298c3e8a3f 0x1dac05a8141086e 0x33c62882dd0272 0x2b6418487ef0e52))) (q (q (w 0x1ec0c9807f00e6 0x65a509ca9b00ca 0x11d42a88219036e 0x284c09e80cf004e) (w 0xa3c29a851f0e96 0x147e09a8a9b051a 0x1b0438082f50f9d 0x302228fc1350a3e)) (q (w 0x1b34235853d0aae 0xf142c586df020e 0x1f941b684db0a3a 0x31343f187e10faa) (w 0x1c9c2bb857b0afa 0x82c180822104ae 0x30ec0cb89310526 0x15443b4804f0222)))) (q (q (q (w 0x35407684790baa 0x2a6c09e813b019e 0xbd43d8851f0fce 0x27ba29ac2f3026a) (w 0x33c09c80b50af6 0x14d403d88f300fe 0xbcc09a82f50f62 0x188435f817a8a6b)) (q (w 0x284e1b683ac8d7f 0x30ec62682570525 0x1e3c09d804f181e 0x33c06a85d515b2) (w 0xf541aa88df086a 0x147c2698a4309ae 0x1f3c360857d0106 0x7225eec1350a6a))) (q (q (w 0x72609d8c3b009e 0x2b6406783fb13dd 0xa4c4e781c900f6 0xc244018255120a) (w 0x161410585570ab2 0x178c38186250b16 0x2f7421e8451089a 0x1fe44cb8a9b04ee)) (q (w 0x1fec28e85770ffa 0xf1428f88010af6 0x1f3c360857d0fde 0x1fd20e4c535026a) (w 0x15ec3fd81c918a6 0x147c400874b04ee 0x4d429a87cf0d82 0x147e61d81968393))))) (q (q (q (q (w 0x33c06a878f009e 0x884039813d0276 0x1f3c36081c90e52 0x72609a8a9b0a6a) (w 0x30a411081610a3d 0x43c5dc801505de 0x4f409d80cf01aa 0x42c5ef45358392)) (q (w 0x1cc03b8014939f 0x35c29a4bdd80f6 0x7244e78bdd027a 0x2f7e10082ae8a6b) (w 0x303e06a807b027d 0x5841fc899d1409 0x6fc0de8113181e 0x205417787e287f3))) (q (q (w 0x281655986a4933b 0x9d2559c0d712a9 0x307c4314c0f8316 0xa3c0064c1f8ef2) (w 0xbbc4794c5b851a 0x23ce0f5807b183a 0x4f409d80d512b9 0x4f24aec9cf11e6)) (q (w 0x308a622c0d7188a 0x582611c1bd139e 0x273c611813d01aa 0xaa2611c1c9037a) (w 0x43c0cb8301179e 0x4ec61d80d501ae 0x65e0e48c23027a 0xb344d9848d11f9)))) (q (q (q (w 0x1940ff8309078a 0x15dc33b8c5d86da 0x3b407e89570cde 0x1ec03f87970a6a) (w 0x7244e7819700ee 0x4e45e782ae8a6b 0x65c03d80770a6a 0x4e20cbc1c91846)) (q (w 0x257406b8c45021e 0x65e0e489cf032e 0x14d660c82f10d79 0x43c08589f312a9) (w 0x35c0e48265055e 0x25524f9c197115a 0x308e06b806f00e2 0x1f40128bcd1881))) (q (q (w 0x3106087811312aa 0x27cc32a8a410272 0x7240cb88ad01ae 0x65c45680d7027a) (w 0x311606b813c93e7 0x317e025802512a9 0xa944aa89fd04e9 0x10ec62f88db021e)) (q (w 0x14d24fec9cf01ae 0x22b411c8c39134e 0x35c0858655034a 0x65c45689f313fa) (w 0x35c09c4c398392 0x168a62fc197115a 0x5d412b81c70a9e 0x6ec1304c61852a)))))) (q (w 0x31841428a030a6a 0xac21c84110806 0x255413a8191034a 0x317c0878113054a) (w 0x35c4f989fd1872 0x27ce0cb81c9115a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(13,130868802688602808906743815),(15,1135030264353112110),(27,109963579097225),(35,9187577560622870315190),(42,16616688715103144019930474951534026758),(47,29319845722928921377816598),(69,1094498417932353582),(85,990908476791406732),(111,133602676686913),(120,703177750965524787600633831443),(129,707150362641645626),(131,3383643),(151,29319808793404826892607514),(152,1013422079767593006),(154,118209983750327),(170,80273610948643),(173,11289668611578937106450),(175,91819019944070),(176,94018043199622),(177,98416089710726),(178,124804368777350),(179,14905419600110310195234),(180,92918531571846),(181,95117554827398),(182,99515601338502),(189,194621209362531),(192,10846928735012546469894),(193,10847144912192706764806),(199,1040437078247301184),(201,100067437764751),(202,8929034874177625145458),(203,14429921455),(206,116009685147786),(217,2028384577127457100133599765872650),(225,1121530462130938039),(226,1053944579064430763),(227,1053937981860438154),(228,14429929657),(229,8633945522390900760714),(232,37783396497491139636985912),(243,120409141239978),(246,614073270222464000151494508573),(262,22655996326827427449520455061503950401995496947766),(266,1657391190574112809),(276,105564995960976),(277,118207835914375),(279,3813882065134267505692918882532686877061300258),(283,1121529913046163637),(288,837769598330101906),(289,1089971177462849682),(290,1089973376486105234),(294,1040449725516931207),(300,1139540462862344379),(303,58654720914826119164822621346211315741),(304,15705358563),(305,10414381245691157904223254249243558868205154353186),(319,1693419986250702873),(333,2535600817311067929355453626384418),(345,8486340029205837258813),(346,36574286156395326617550880),(347,14020088512500382261301),(354,4685687271538281425402713019646006),(371,1139536612692541596),(380,1751935443311968302),(395,14499591248083033849922),(413,972895730502123655),(416,968389382498336903),(425,124523196739434889154707464),(429,15101296841),(434,7969930299079226622057),(441,12175328519691929477130),(442,8412584591307564245127),(444,1053937981860438159),(449,601705055529879078642520244358),(450,1013429776818987146),(453,1504253408134668358),(455,981838051121045537),(457,126941195970631135958482956),(458,120960977158227),(460,76473745663674071132086487),(461,1544819339885625414),(463,127008023134343),(464,846779546028163211),(467,117659959410774),(473,12282085511),(474,12953452605),(478,8633945524040436662426),(483,95664625795118),(485,1139547610225057999),(487,1013423729169449105),(497,2332724719933924086383570313297926),(498,12765561280206010277917),(502,977398780709626007),(503,7121294495598012334134),(508,986406528444915883),(510,1094495119531794579),(515,2434149150677748508063339809095720),(519,127243722573444371188432916),(523,7895990143215137570841),(543,1053946229137170570),(551,1121521666105204940),(558,136354476007638),(560,4605259070036403376382635194481843891018940450),(567,9335174031210683580598),(570,6863008549519725232274),(572,819741454247182390),(580,10067517575),(585,12550643862),(590,9187347845151943131182),(594,74961665925842512922607814),(595,8670753388812709716014),(602,1139536064882999453),(606,1135030266232520860),(607,1585320401054203921),(614,309517352166102489904456269856),(622,103366643761299),(623,16242262243),(624,869296994879168658),(626,1117027414004367540),(627,16242229475),(628,1859759),(655,55919534564749182701256838),(660,101167352135827),(661,1116992769119412278),(665,128108541313192),(666,864790096179986600),(668,69293514628534381390676508779802746962),(675,12322888959833724805134),(678,1135041812513849524),(680,837769596048064646),(690,29319698112943135964528654),(691,113259362132049),(694,1139531665762648237),(695,130307833036972),(696,138554371571884),(705,9187347847351704600622),(728,20106946762926914808466907235166257186),(730,37783211944479808718897181),(741,76473745623141674552754376),(743,1135043461982863540),(744,1135043461982617785),(745,1135043461982617780),(746,837771247731761298),(748,114852565094403134571905113),(749,15200986377992186560592),(771,1657381842778980369),(777,14351864145614343323654),(778,14942313105852063088706),(779,14499438098204019736582),(780,14647012050793696149510),(781,14315123789751604543522),(782,1049465172316979367),(783,15089733908562725388294),(784,15089887040847405711394),(785,11745280135),(786,3481969),(787,3547451),(788,117659959222411),(789,14499591230488700059682),(790,3318031),(792,3481873),(793,3514641),(794,3547409),(795,12013715603),(798,3547417),(800,3416349),(801,3547421),(802,14647165183078376472610),(803,129661131472797063147208712),(804,130567973429475023482601484),(805,3187043),(806,11745312907),(809,3350823),(810,842273746773524627),(811,3547439),(812,819708462119526417),(813,3219763),(814,14757656497436332810258),(816,14020088512500852293692),(817,80273610948675),(818,1035908187906162790),(820,3547457),(821,1089951383434608754),(822,2028448957264014187361744988487686),(823,702641815480746012),(824,819734302455095350),(825,15052993570294320398402),(826,1116972981198831736),(827,1053922586415644778),(828,3187019),(830,136355885244595),(831,136355885326525),(832,118209178165313),(835,3481935),(836,3514703),(838,3187027),(839,827043686533867342118183862342),(840,130307833077932),(841,95667175825457),(843,4612208495363159982128),(845,113809252540462),(847,8670992152169519997106),(848,3416411),(851,12359611296350285987872),(853,8412584596255769239727),(858,76171477315282266889027794),(859,8966144546653439697040),(861,4612208486017445355549),(862,810743601982406702),(863,282281160255261575416230772770),(864,12483674167),(866,2941263),(867,1117027414004408500),(869,2535571101611267883558907536539682),(870,3383659),(871,3416427),(873,32342381650910976496189482),(875,134156727500883),(878,100949254004974105169363023),(882,1585320401323098191),(883,113261912899662),(886,1508756458811572298),(887,1616856045618741330),(888,3449203),(892,1715922041670615066),(895,1562793056464879630),(896,1121498574213201966),(900,1860030631871299598),(901,837771247530205330),(903,130307229155533),(904,27808651554922487624187926),(907,37783396492987540009615416),(909,9003105606939157643476),(913,8412526043962317013138),(930,80273610948632),(937,963836847221055574),(946,824256598411174023),(963,990912328303329419),(965,6899902018972895789110),(967,837749804301860922),(969,864771402066083904),(970,990912328303599755),(971,927821796849270862),(972,963869287847886934),(974,981864992377716826),(975,1008886590141939808),(976,125903880405126),(977,869295894830579856),(979,1040427176870395921),(980,8929070911221921120426),(981,8486331036855090684078),(983,1135006073687965820),(1097,1094495120471548102),(1098,1008901983707070513),(1099,13429788191944845393964),(1100,105564794388529),(1101,1504255607157899334),(1102,196819561537603),(1103,125359158403281),(1104,120408201453623),(1105,3383655),(1106,1117019166458323040),(1107,3449209),(1108,12953518141),(1109,207264921813040),(1110,12886393006),(1111,1544788004676763680),(1112,36574286124867380446691360),(1113,36573806509514864780902425),(1114,36574286124865180886564896),(1115,1693419988130259032),(1116,13577366647034503503951),(1117,36573843430029008950460454),(1118,614087780985286193031602094280),(1119,1035907085978312785),(1120,3481959),(1121,1562805702123634726),(1122,69519986937908557633470598),(1123,1139544861848600780),(1124,1026940026280878283),(1125,3023183),(1126,1008872843427651671),(1127,1094478076094898346),(1128,1585320401054146577),(1129,12886425774),(1130,12483739713),(1131,12483674177),(1132,1094477525801844870),(1133,118209782169742),(1134,69823878667341090608521391),(1135,118211527385238),(1136,4464598511777978187824),(1137,37783396456964790304571440),(1138,69520355895311878990446726),(1139,139104596893867),(1140,127005270818862),(1141,851266649557827642),(1142,37783211944479808718872593),(1143,963850593868234838),(1144,819733752497750062),(1145,864791195758510223),(1146,9298010295746184970396),(1147,3514721),(1148,1589821252104241226),(1149,309517352166102489903113961489),(1150,1134987379708313724),(1151,9298028310144627409052),(1152,2028448957264014187371642338213922),(1153,1139536065151566031),(1154,1139536065151606984),(1155,139102986444973),(1156,8080588240571584856128),(1157,8043438020307035308110),(1158,105558351282222),(1159,1026944424327389391),(1160,284757342233196325944452268046),(1161,16980418780),(1162,3449175),(1163,3383639),(1164,2028466290842674116885172300431366),(1165,626472622208433566263493066932),(1166,819735405792378934),(1167,2810191),(1168,1508754259519782934),(1169,26599578125322072902254606),(1170,106115489980589),(1171,139101174358189),(1172,1040432131183337622),(1173,1026944424595849416),(1174,2892119),(1175,3416445),(1176,119859251167322),(1177,113811198787734),(1178,13892796555),(1179,13893066891),(1180,2028466291749516060052333485178886),(1181,9298028306845622304814),(1182,14315123807345938333762),(1183,16980418748),(1184,139101174366381),(1185,9298028307945335693436),(1186,1053937981860438171),(1187,1139547611231617208),(1188,869297544769192109),(1189,133606032556210),(1190,842270997189091467),(1191,120409073827982),(1192,864771402401169472),(1193,78624410157102),(1194,824241204979908742),(1195,102814740168794),(1196,102816082477195),(1197,3984965147614729855008),(1198,968379485551771823),(1199,3514715),(1200,123158188703840),(1201,599229175598864247485581377675),(1202,972895730300936330),(1203,1139547611231699122),(1204,58337496915969180479881360),(1205,14698070163),(1206,14698340499),(1207,3383631),(1208,2892111),(1209,120408201453633),(1210,2842967),(1211,1544785255830536218),(1212,12765664863547799822362),(1213,68010121070601563676983434),(1214,990912328639307915),(1215,1134992872366907451),(1216,133605831188693),(1217,15101239504),(1218,9297942725251046023214),(1219,1612355193964904486),(1220,783706608773414958),(1221,16309330130),(1222,1035923583082487942),(1223,869297544702107818),(1224,16711983288),(1225,9298167939323382202461),(1226,1661894789933236280),(1227,136351858475181),(1228,94018647244934),(1229,8634062630277010899082),(1230,128655746842730),(1231,3121515),(1232,3039601),(1233,1544801199621603384),(1234,106115422896285),(1235,102816753819802),(1236,1697925786780926012),(1237,8633918497494601515146),(1238,3122240455364105195389349438561857214248787978),(1239,2028404384168011861222355525255174),(1240,837748151007264784),(1241,27808651518889292021841934),(1242,3416435),(1243,34760417784597621097512998),(1244,14698127502),(1245,3121521),(1246,1008926723457204320),(1247,5111736730875826035725387250909340),(1248,10335928343),(1249,13892763783),(1250,14020088509751603503133),(1251,1035943925054292115),(1252,4464580488582838812720),(1253,11476877451),(1254,14161232019),(1255,14429937811),(1256,299616249703458678613349761050),(1257,990912328639144083),(1258,3481963),(1259,76473708765686722736128212),(1260,120409074057386),(1261,9150688575525389566132),(1262,133605831123122),(1263,1058466323049865370),(1264,8006823787225169404044),(1265,1139544860908855483),(1266,1711436585058926652),(1267,11208343687),(1268,3023191),(1269,1135012666529374272),(1270,8486470663288824971407),(1271,8486470663288824971398),(1272,9335115471767989592245),(1273,14429978809),(1274,1094495120404332698),(1275,1657393389530382384),(1276,3449191),(1277,1163287),(1279,972895728220422279),(1280,123159194714208),(1281,75264598406563314047271062),(1282,1562792506373488654),(1283,3039579),(1284,1026944424662982860),(1285,1121521666642092236),(1286,1116998273120764077),(1287,1090000867967975594),(1288,12013748371),(1289,12322906976431257542670),(1290,13872496542762007986201),(1291,113643639274792352479641625),(1292,864792845495984296),(1293,9187577553475574890696),(1294,1121515066820534441),(1295,1035929630799093894),(1296,8486326530506415587462),(1297,1035928531287302278),(1298,12953493680),(1299,106115020210320),(1300,133603012305043),(1301,62871522186864652977266822),(1302,106115221594291),(1303,1053958323832209555),(1304,284757342233196325944452268058),(1305,1163291),(1306,103366643826845),(1307,66801195268999683409158331),(1308,127005270589486),(1309,1116994424628740273),(1310,1116998823077920948),(1311,10335953035),(1312,1094477526070509718),(1313,15101264077),(1314,1040456322989613266),(1315,136354543091917),(1316,4828247463051697865716831886419456869456289802),(1317,1204366),(1318,1026944424864284875),(1319,1094477526070542490),(1320,106115490046121),(1321,37782879880570134352855066),(1322,968389378673074311),(1323,869297544030929050),(1324,106115221561517),(1325,12953518253),(1326,8597052034243683008656),(1327,9187577533131656642704),(1328,1139547611231781084),(1329,73450324125320197769977990),(1330,977398780709625990),(1331,13892763787),(1332,3023201),(1333,8043618171440365387911),(1334,1228815),(1335,1121530462063894697),(1336,136905573990569),(1337,9003002003254053666862),(1338,1094498968359362743),(1339,828762948898046099),(1340,37782879880570134554337340),(1341,693282995252667918627511648273),(1342,120956816359563),(1343,8634067138824709456076),(1344,124806851911818),(1345,120409141239986),(1346,1630371791766306890),(1347,29319698144468883111936022),(1348,106114483200145),(1349,128106058154153),(1350,134702725243050),(1351,7674746351356946292876),(1352,1040449725315375251),(1353,2535600814893068716180202670424098),(1354,29319845736440270149648410),(1355,1099011914909311159),(1356,29319698112943136233275424),(1357,12886425782),(1358,8966176068551893532811),(1359,12987052816778924392473),(1360,106115221495953),(1361,1035925232752582790),(1362,1058448728715903115),(1363,1540309143792574534),(1364,139101174431901),(1365,487301465229079083184048208329127470645254),(1366,1026944424931295389),(1367,968376186144219182),(1368,123709823844433),(1369,968374534997622918),(1370,15975173134797358104608),(1371,98416425296010),(1372,824254399454986286),(1373,15101296721),(1374,13624361099),(1375,3514711),(1376,981904030141407383),(1377,8966176068551625236614),(1378,118761685926023),(1379,819754099772031030),(1380,29319808829438021958082586),(1381,12953452601),(1382,133605831155925),(1383,1697907643161067546),(1384,1022603762376520148484715307082),(1385,1504280895925338182),(1386,8486475169637500305608),(1387,8634067138824709439663),(1388,837769597994287247),(1389,1121523865061089449),(1390,1657384043010449456),(1391,1711436585663029340),(1392,75264635318071910108684488),(1393,1121520017039089872),(1394,623996742240588306150480822446),(1395,8486331036855090659496),(1396,1228939),(1397,1612355193965133894),(1398,869295345343209638),(1399,950360688727310483),(1400,1121529913046130869),(1401,1103484725191131290),(1402,8929206035155875692742),(1403,8633859902864313901102),(1404,1139544311555875029),(1405,1139544311555596466),(1406,846853145309220565352855535686),(1407,1117015867454554311),(1408,5030639288272559713689123910205587),(1409,1040450275608510665),(1410,14020088512500852416604),(1411,783712103579369505),(1412,1040432131183132807),(1413,8929061901822569136274),(1414,1139516821147566234),(1415,8929066404872709161106),(1416,8965959886421984624774),(1417,846779545692643467),(1418,1058449279075721355),(1419,8929215044004330766538),(1420,828762947153215635),(1421,15101141085),(1422,12618036865563303231567),(1423,12618036865563303206934),(1424,213862662848611),(1425,284755528881373903497283764250),(1426,8929264583050610270409),(1427,70730278001249820706291850),(1428,599233709292125307270466224332),(1429,1094477526137757862),(1430,76471531802160004332847150),(1431,58337644507938917847515304),(1432,1121502422705299632),(1433,1585320401323024416),(1434,8929264565456209068167),(1435,76171514204260216671240372),(1436,574474002033400409435051335854),(1437,1139547610493149365),(1438,76473708765686170228523181),(1439,869297544769175725),(1440,1135041812513849533),(1441,1139539913106366621),(1442,1121523315305275561),(1443,123709353738286),(1444,1062978719843696715),(1445,1860055372762202186),(1446,1139536065151566024),(1447,103367400792108542938767439),(1448,8966176069101918019757),(1449,139104597278893),(1450,1094478076094898330),(1451,1121529911972421813),(1452,73450729886136926427529384),(1453,123709555286215),(1454,128108541313201),(1455,136904768422005),(1456,1139544861915447469),(1457,1121530462131069129),(1458,1585320401322614801),(1459,3984933617466851196945),(1460,6420115509326666539037),(1461,626472622208501129055070486728),(1462,9334921799940642766894),(1463,8265136760399987286172),(1464,136902151209143),(1465,1094493471136735379),(1466,1094493471136465043),(1467,1094477525197996179),(1468,8412553066109837049914),(1469,1089990971155439762),(1470,3039575),(1471,130307833110700),(1472,194070782279728),(1473,3837359664877174784017),(1474,12618090910408166268950),(1475,12618090910408166268998),(1476,8965964399367460831366),(1477,12282183827),(1478,27808651550416138681237526),(1479,113809521000494),(1480,1139547610225058000),(1481,9334921797191863697454),(1482,1139547609419415733),(1483,1103507267864068296),(1484,264950301641537240492568870991),(1485,2974031),(1486,1121523865061171369),(1487,1139544858761240749),(1488,1139540460714795189),(1489,1135041812513890484),(1490,76171514204269013099806900),(1491,1121523863249158325),(1492,8929061902373466046630),(1493,34760011924706101771681818),(1494,1896081971361939544),(1495,12550643854),(1496,29319845736440270149992480),(1497,73751411791970360027955229),(1498,27506309415048039130251290),(1499,1094478076094881962),(1500,842273196279382070),(1501,1094478076094660755),(1502,106115221594269),(1503,7121294492848293650486),(1504,36573806468976971180458009),(1505,139102986313901),(1506,8412701704141543784598),(1507,9298023808193931870364),(1508,9298023808193931911324),(1509,6899906535768877908119),(1510,73148055835491134084399250),(1511,98416425255046),(1512,8966135548799832473746),(1513,14698602643),(1514,1094498968963571890),(1515,73450582456316567458594962),(1516,73146911988719982226849931),(1517,73147133372170714242826386),(1518,96217066496016),(1519,6899884020519520125071),(1520,14698004619),(1521,73146875104243433853862034),(1522,599232499111764944048062873743),(1523,76473561110659443088392348),(1524,837748699420827695),(1525,1094503367748239538),(1526,15369437304),(1527,209463945068592),(1528,1058470170803388525),(1529,128107534688406),(1530,1103514964445528253),(1531,73148092724476231900414098),(1532,1139547611231699154),(1533,139102919409821),(1534,963870935705796694),(1535,15705333967),(1536,101167352037514),(1537,12349530259),(1538,13651113095330943262770),(1539,9335174031210079281335),(1540,71333560152741101678542877),(1541,103366643761291),(1542,1089992620489990290),(1543,824256600088952967),(1544,1661872248267030542),(1545,37782879876059935574990862),(1546,73146948904729977818529938),(1547,9335169527061367193780),(1548,864790096045736000),(1549,9298276039463032791218),(1550,864787345521631296),(1551,4645226443525887355520385957445649),(1552,99517547561103),(1553,968374534997680271),(1554,950365086236721216),(1555,1035941725024346262),(1556,864793943195304000),(1557,8486466149785069477952),(1558,37783212025546253091168285),(1559,102816753819818),(1560,76473487157030168680571050),(1561,130307833176236),(1562,1139544861848338604),(1563,824250001677009043),(1565,833262149740863630),(1566,1134992874514653275),(1567,1008891537675518010),(1568,599227965676834866890716364943),(1569,6641602578040726118458),(1570,14429905038),(1571,29319698108434585984573454),(1572,3984933617466784088081),(1573,837755299107913761),(1574,134156727500975),(1575,1117012560865607769),(1576,6863008549519725232275),(1577,4464575989929402900497),(1578,614076294787912180517957714055),(1579,837771247798788231),(1580,74961887327282898932269102),(1581,9187505475537685807239),(1582,17631448858201997220401966299335982000667395047441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1871702,get4 s1871702 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1871702 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2456382f70939 0x15fa4fec28f051a 0xaa42cf80470a32 0x10442f385e90806) (w 0x64c012843b0872 0x273c06a89c3027a 0xbdc4c4404783ce 0xab408780471772)) (q (w 0xa244e7830903ae 0x7240cb89fd0592 0x1bb41d8404793e6 0x1ef417b87d88327) (w 0x262417b891c8ddb 0x1efc17b87da9873 0x6442a7826098bf 0x8ec52082a91836))) (q (q (w 0x1dd424b886098c3 0x16bc4434c3d987a 0x1d042d7873c98c7 0x319e4cb822698cb) (w 0x10e420884031482 0x9401181130876 0x35409e813900e2 0x30e2634c1a9139e)) (q (w 0x12c1564ab39566 0x89a635c10f0276 0x2aca636c1a903ae 0xb341848c6b18d2) (w 0x273c02389f3032e 0x31845bd4c698392 0x30bc51e843b0872 0x31a44e7804713e6)))) (q (q (q (w 0x4e4089813d004a 0xc225bdc1c901aa 0x27cc0cb8b7b18da 0x2dee06a813d00e2) (w 0x318600f84510115 0x1fa4246820d03a1 0x318417b87690fce 0x104437685d10806)) (q (w 0x10ec21c8275087a 0x1c5a636c2b104ee 0x1f2c3e48c6f891a 0x31b2638c7670f9a) (w 0x44c07e8b7b0542 0x4f409c80250046 0x11c4f9819701aa 0x2dee63481c9139e))) (q (q (w 0x31b62698a430981 0x317a639c01f168e 0x1bb43b4848d03da 0x2b520f6c2f70fd2) (w 0x260463ac4350a22 0x134c636831b0826 0x31cc17b878b03da 0x298c63582cb00f2)) (q (w 0x4e406b813b009a 0x7b64e78ab3021e 0x12340e885ad0419 0x9dc3b487e70fd2) (w 0xbdc630420d8562 0x1bb40f6843d041a 0xabc165824314c6 0x11c4f98c6b134e))))) (q (q (q (q (w 0x4ec025804d18d2 0x2acc087813901ae 0x7244e7819716f6 0x1f2417b87e483db) (w 0x153c1ed83e70b52 0x27ce37683a70f17 0x1c44240848d14e5 0x1d9c3e5844913e6)) (q (w 0x27ce37683a70e8e 0x11245d9878b0e21 0xbdc3a487690fce 0x3141d381c713e6) (w 0x1bb407e80ed0c52 0xa344d382a90226 0x22b40ba824f04ae 0x10f4388478b83da))) (q (q (w 0x3f43b38c6d091a 0x2d1c3e6846501da 0x4ec55b82a693e7 0x4ec55b82aa854f) (w 0x11144f98c5e94c7 0x1f3424680ed0e22 0x31b2539c0fd0ece 0x7c5a3808b08b2)) (q (w 0x22b418481a90526 0x17045cf4ab388ca 0xc240d482930d7a 0x1af2559c8ad1566) (w 0xaa418481a903ae 0x2b407e8ab30486 0x7b431488ad14c6 0x44c5314ab78f16)))) (q (q (q (w 0x7b43148ab70dda 0x2dee2e0860a956f 0x31b4283831b1435 0x98c3ea4c698bd6) (w 0x15843f187e10aea 0xf245b384cd058a 0x1e243ee87d3088a 0xf14035892284c7)) (q (w 0x170c48742c5865e 0xe1413083b90b42 0x1f8416287d50aea 0x304a1c2c2f70fbe) (w 0x1f8c3ea8c7380d6 0x31de17b85730af2 0xe1638883db0709 0x31b418d85c31435))) (q (q (w 0x317c63b8385087a 0x16345bd87e904c6 0x1f7c06282431812 0x1bb445683090416) (w 0xa409b80ad01da 0x3f43b481411772 0x1c9c15382a905ee 0x75c0f0822303ce)) (q (w 0xc240d48293158e 0x1e2c55b82f70e92 0x7b431483a7115a 0xa4e4578b8484c7) (w 0x24423480331271 0x1a2c34186350d42 0x26cc1d7836f06d2 0x1e240f08c09078a)))))) (q (q (q (q (q (w 0xa9e0a0820b0fba 0x148c1d7896f06a5 0x11aa1a9c3bf0066 0x25dc2144385940a) (w 0xe141b783691272 0x1f9c5d9844906a6 0xa9c0068c5b04ae 0x1e243ef8749065e)) (q (w 0xa9e0d480170fba 0x265c0f08b7b0fd1 0x82c3d8822718ee 0x30521a9c7270352) (w 0xe1662d828d03ae 0xa9c3f0835318ce 0x1f7c0f683a7115a 0x1da45dc810b01da))) (q (q (w 0x6a408987d901fa 0x19403887d50e4e 0x98c184813d1386 0x832153cbb9115a) (w 0xb2462d87e70892 0x44c3ec82a7059a 0xe9c4568bb901fa 0xa9e3ef874903da)) (q (w 0x112416682cb0419 0x98c16489fd0fce 0x1d2445682a70272 0x1f92106c1ed074e) (w 0x19fc2a987170b52 0x11fc15783bd0902 0x112410686ed13a6 0x1fa44fe80b10fce)))) (q (q (q (w 0xb3416480db179e 0x18a413180210562 0x22b415381390276 0x1d240f683a704ee) (w 0x98c166801e841b 0xd3c48c87b91386 0x41c075842d08d6 0x1ae4356863d122e)) (q (w 0x1c4426383e907ba 0x22b42618445160e 0x32c3c287c104ee 0x3b40f683a70e8e) (w 0x5c45086ed01fa 0x83417b810f1312 0x5d411342a78216 0x6a40388ab3069f))) (q (q (w 0x28dc1318309027a 0x3f4045831906b6 0x1bb4085810f1312 0xbdc5a388ad1142) (w 0xe143e54353841a 0x1c4416684490612 0xd4c3e483e713e6 0xe9c3a380cb0f86)) (q (w 0x43c4c480ed03da 0x2284376810b05ee 0xa9c62f88ad041a 0x127412b86c6854f) (w 0x241c30684d306a6 0x12143e68c5f059a 0x1d9c1538481091a 0x22b445080fd0dda))))) (q (q (q (q (w 0x16a2153c20d05ee 0x2ddc2d683bd0a9e 0x11242468c7103a2 0x1f2c3b387cd0162) (w 0xb2c16680db179e 0x98c01082b10b06 0x22b409c813b0c52 0x1d1c0f683a704ee)) (q (w 0xd4e153820d05ee 0x19fc38b85a90f91 0x11244e9869f0902 0x1f2c3e680b1077a) (w 0x160c16680db179e 0x18a413180210562 0xd4c3de81390276 0x83417b8747054e))) (q (q (w 0x22b413b81ed074e 0x30e40258bda841b 0x2a840404263915a 0x2bc23f83bd06f6) (w 0x834131800f0162 0x1af409c813b0042 0xa9e45682c70592 0xff41de837b0705)) (q (w 0x8400780b1047e 0xa9c06d81390276 0x4e409d8021115a 0x31ac53142a7884a) (w 0x98c02689f486a7 0x4ec01089cf1872 0x4e431482638272 0x2c44ef83bc86f7)))) (q (q (q (w 0xdec48e8bcf0102 0xbdc1f7830b044a 0xd4c13183a7054e 0x22b409c813b0042) (w 0xb1c5974263841a 0x15d404042a7915a 0xc2c15388ad044a 0x8344568353077a)) (q (w 0xdee09d8139179e 0xe0e09c80210275 0x16b41c2c5ed0fcd 0x24bc2c585fd0a3a) (w 0xef635986af0c4a 0x1f9c2cd845318d1 0x162c2ab851d0aaa 0xefe2b987e10b12))) (q (q (w 0x15430f85bf0ce5 0xebc02d83330656 0x23c07885fd0d12 0x1b8431a8643125e) (w 0x1f6c1df86eb0dd2 0xe9c3a481410992 0x12343ee87890fa6 0x15cc3f083c50ed2)) (q (w 0x1943768c130fc6 0x109406d43338276 0x15cc3f083bd0666 0xf143f182af0486) (w 0x1c9c3ea848d1826 0xac401c800f0ed2 0x6ac0cc81730596 0x1e4026804b00ca))))))) (q (q (q (q (q (q (w 0x250c15382250276 0xc2c10582c7059a 0x98c37688ad041a 0x36a199c38306f6) (w 0x31b4157824318c2 0xccc17b801f168e 0x3c131813b0096 0xb34165838306f6)) (q (w 0x22b418388ad058e 0x27b2131c139041a 0xf6c49c83a70ae6 0xda41b787dd0f12) (w 0x297c3f343338faa 0x17f42d6829b06f7 0x41c312870d0b12 0x1f4c19984690d4a))) (q (q (w 0x304c3f187dd0f12 0x26cc456830b0416 0x1943ea8727078a 0x15cc3f04333827a) (w 0x14941bd432b8656 0x1b7c2fe858b0b5a 0xebc341896f125e 0xf143f183330656)) (q (w 0x1c9c3ea848d1826 0x22b4185820b0ed2 0x162a195c13d00ca 0x25bc37483af069a) (w 0xcc048862f0c66 0x31841d34333878a 0x22b41f189390f92 0xda41b787850f82)))) (q (q (q (w 0x17f4206891886f7 0x190c38680f1024e 0xdec23486a9020e 0x26cc3a381410666) (w 0x12345a383c518da 0x1d9c00f87250f72 0xcac17b87c10f0a 0x1bb409e89c300ca)) (q (w 0xc2c4a1820b002e 0x24644d9432b915a 0x29cc24683e907ba 0x1f043c287670e8e) (w 0x44c37680fd01da 0x43c0858c39002e 0x504393437b84c6 0x1104321891901e2))) (q (q (w 0x24e423487110d52 0x12344d9836f06d2 0x1e243ee87690e92 0x250c00b837b05ee) (w 0xcac06a83a7018a 0x66418582250dda 0x22b416682c7054e 0x3b407e81130562)) (q (w 0x43c0858c39041a 0x1ac393437b84c6 0x190c094438385ee 0x24642b0805b0c92) (w 0x5041f483dd1272 0x1d1c539848d00ce 0x1f043c287670e4a 0x250c00b837b0706))))) (q (q (q (q (w 0xcac06a83a7018a 0x66418582250dda 0x22b416682c7054e 0x3b407e81130562) (w 0x43c0858c39041a 0xbdc393437b84c6 0xf141bd43838e4a 0x83418582250706)) (q (w 0xcca1bdc8ad054e 0x1ac3b487490282 0xf9c3e4433385ee 0x7c3a38a730116) (w 0xdec1a58333077b 0x3541d380c50416 0xb1c0cc86ed0656 0x3f408982b1059a))) (q (q (w 0x43c0858c3901da 0xc2c112838304c6 0xcce45682a7041a 0x44c37683bd1159) (w 0x13041ad437b84c6 0x7c1bd8b470632 0x98c08980fd115a 0x15d45ff85aa86f7)) (q (w 0x1c441ed83e70fca 0x123419986e70542 0xe9c1bd82f70ed2 0x66419580c501aa) (w 0x30e411280ed0562 0x3f4153810f0216 0xb34106830b1286 0x44c37688ad058e)))) (q (q (q (w 0x107c2fa433384c6 0x317c3f38c6d09a6 0xccc21e84450892 0x3541d3837b05ee) (w 0x6640d5832b018a 0x89407682b1058e 0x43c0858c390226 0x834185826301fa)) (q (w 0x1d2445682cd054e 0x3541d3837b05ee 0xc2c112832b018a 0x30e407e80ed041a) (w 0xac4089810f0216 0x98c45682c7059a 0x83418382a70332 0xa8c104420d915a))) (q (q (w 0xb1c18342638612 0xc1c0fc8c2e854f 0x9c1318375058e 0x4f43a687590657) (w 0xbbc106807b0276 0x182c0df8c328667 0xccc3a4437b8c1a 0xe0e087813a8667)) (q (w 0x15f433b8a530f2d 0xb1c49d848d0aee 0xc1c0f582b1059a 0xc2c09d895701da) (w 0xe9e10683830f26 0x7dc1dec163055d 0x81415743bf80ee 0x2f3c09c43dd8216)))))) (q (q (q (q (q (w 0x1dc3a2810b07ba 0x4ea1f1c333041a 0xe0c3a243ef8216 0xf8c1f783e30666) (w 0xe0e1978c468667 0x8341f1c8f30275 0x7dc15643fd81fa 0xff4165813b0612)) (q (w 0xc2a0fbc20d01fa 0x4e406d8197077e 0xefe09d820d00f6 0xff640982ef0fc1) (w 0x103660c82ef158d 0x12763b482ef0ed9 0xefe10683bf07c5 0x25841f1c43d09ad))) (q (q (w 0xeac44d842d0776 0x1a943518687122a 0x1f54197836d08d6 0x3142bd857d07fa) (w 0x1f6409e8577133a 0x3b44ae87d70226 0x248436e4523841a 0x1f541fe832f0aa7)) (q (w 0x10f41dd857d0af6 0x12144b084d309aa 0x15dc4ce85230902 0x1f5c3ec813d018a) (w 0x148e106895d0226 0x135421e83bb0aa5 0x1204242880d09a6 0xf8c4064553865e)))) (q (q (q (w 0xeac44d842d0776 0x1a943518687122a 0xdb4197855308d6 0x7ac2bd890d07fa) (w 0x44c40583330196 0x148c177895d1012 0x26721fec20d01da 0x23cc24e83fd0aee)) (q (w 0xff61df81f7041a 0xdd41638c2f060d 0x98a24ec07b0412 0x16b436b452383f2) (w 0x1ec195813c8b07 0x8342bb867710e6 0xcae1fe83bf021e 0xaa2151c2a30611))) (q (q (w 0x307c26a8243146e 0x20d41ea871b0282 0xc8c3bc873710ae 0x5e418e84f90642) (w 0x98c2918221093a 0x15f409e80d5004e 0xccc106807b09d2 0xefc08980ed03ee)) (q (w 0x36a121c32b07fa 0x7fc09e83a703da 0x19bc1fe82fb041a 0xefc08781f70486) (w 0x2f7462e879684c7 0x44c3ce80ed00fe 0xa8c28f4333821e 0x19bc1318333074e))))) (q (q (q (q (w 0xff417d832b0486 0x8340fb83bf021e 0x1f64177880a83ef 0x1c9c177872a8487) (w 0xa8e1f781f684c7 0x202c40b83e71731 0xf740fb432b9012 0x266a106c20d0546)) (q (w 0x1302151c00f139a 0x832199c3190636 0x7de0fb810b1422 0xd6a106cc3d1325) (w 0xf544c143a78666 0xf76147830a877f 0x23442dc8a931701 0x5041e488ed16ce))) (q (q (w 0xff612b8c3487df 0x2d9a1f1c3bb07c5 0xc9224ec44b029e 0x18721e8c3d107a6) (w 0x13062f685ef06c2 0x106c18d861d0be5 0x135a28fc4c10a9a 0xc641ec45238776)) (q (w 0x14742c343d787ae 0x10a448f83aa87b3 0x16fe16683048b53 0xdb423545f5851e) (w 0x18ce37784fe8c5f 0xc92324c4810c1d 0xa24137469f8a5a 0x1b9e1f38b8c8daf)))) (q (q (q (w 0x1bb640084490e95 0xa345df8925158d 0xc941ae85f3051e 0x4a2377c7df095a) (w 0x194043813b01da 0x1f844fb832f075e 0x190c4b786250fc6 0x1c3438a85770af6)) (q (w 0x18143f485fd0e32 0x2b1c10c83090562 0xa3c14685ad0fae 0x17cc2f58141008e) (w 0xf341ae87270faa 0x1da424083bb07a6 0x290c26b84d30dde 0x21e2bd8a1a808f))) (q (q (w 0xf3603f807307a9 0x11c192841f010d 0x11e3ef8a4309a6 0x96c0d581dd158d) (w 0x17bc2f983070616 0x1f6c22287d70392 0xbb43e8843d008e 0xbcc14b82f50f62)) (q (w 0x11c456c813a810f 0x237c1998435019e 0x15f41ea46ef86aa 0x2b1c16d86ef0f17) (w 0x8740ee8221177e 0x135c26983070616 0x1f5c3ed81c91486 0x21c3f3852b0896)))))))) (q (q (q (q (q (q (q (w 0x10f43e887b10e92 0xbcc17a82ed052e 0x9cc0fd830a810f 0x4d606b8135027a) (w 0x72618582690411 0x13c0e4822107a9 0x4ec5fe857d0a57 0xa5c09a83cd027a)) (q (w 0xa24355830a8ddf 0x1d143d084490cea 0x334069857d0a56 0x290c26b813d0276) (w 0x112433a452b887a 0xf3429547d18e8a 0xf3621e8a4309ae 0xf3418482210f15))) (q (q (w 0x290c26b80870dde 0x6dc0e443cd887a 0x14ae35583068393 0x17ca377c31d0506) (w 0x4c3e8478b8512 0x1bbc1ba80110f32 0xc74183830b03ba 0x34c0c5802c9143)) (q (w 0x25041d3402d80f6 0x4c07c810d0432 0x722457c31d1716 0x1dc008813d0432) (w 0x7243e888ee8393 0x2284141802d115e 0xd541af81350f16 0x135c1e6831d06ba)))) (q (q (q (w 0xf360438297087a 0x4c450c15f1801 0x96c0ee83750022 0x26442f783070616) (w 0x110c46648af8512 0x1d7c222886a919b 0x4d4427475f919a 0x1d4e3a98842919b)) (q (w 0x22bc3af88cd026a 0x21c14b843d079a 0x2336143830a879b 0x21c1e688ed843a) (w 0x170c298892a879b 0x206440685ef15b6 0x9144048449088a 0x9cc13780cd01ae))) (q (q (w 0x23ce0b88811087a 0xa2c40484491031 0x23ce0c288f3032e 0x44419583ff0b55) (w 0x4ec40a826104ce 0x1e4c60e8577027a 0x2e2a48ec813032e 0x2472490c0cd186e)) (q (w 0x15ec10d83d50636 0x6dc104857d121a 0x307409e80d30f26 0x6a0dbc3bb1242) (w 0x246434580c9005e 0x202c19789b3075e 0x43440380a30e56 0x19460e807301da))))) (q (q (q (q (w 0x204c09e8139184e 0x6dc0be818d04d2 0x290c26983bb0902 0x20341428c1909ae) (w 0x110422284471032 0x10f40cb88090892 0x2e5a00dc80f0f22 0x135c52184d306ba)) (q (w 0x35c6128436832f 0x17bc0cb85f2836f 0x11242228819101a 0x23cc00d81b71012) (w 0x10f41e688110e9a 0x21c17a82ed052e 0x167405b82448037 0x294c40a41b784a6))) (q (q (w 0x15dc486848d0576 0x1704076880b1036 0x57c122813f0222 0xbb417a8297183a) (w 0x4440af421b84a6 0xf6c2d543cd821a 0x20241958b9911e7 0x1d4c427432b9016)) (q (w 0x94c13747538ebe 0x10dc0db82708ebf 0x24ae0fe8304923b 0x250643384450eb5) (w 0x57a495c25b1255 0xb7c18249438022 0x35c46f495d8432 0x1e2c3e584490f76)))) (q (q (q (w 0x290c26b832506ba 0x237e3e1843d168e 0x1c040e180d71239 0x112c22287cb0f76) (w 0x234c3a388df0f7e 0xa5c21e80870036 0x2df42cb401b85ea 0x2552043c3e7170a)) (q (w 0x35c46d810f0216 0x10d41ac85f291bf 0x8e45ef813e86b3 0xcbc543491d819a) (w 0x10f42f9875292c3 0x57c085813e92ef 0x265e087813e9327 0x264a4cec10b02bd))) (q (q (w 0x43c4ce4993932e 0x136c461846c932f 0x116c2f548c386da 0xc7427c832309ea) (w 0xab40de8bce933b 0xca420349cd8556 0x89a203c4ed061a 0x78434844ed87a2)) (q (w 0x10c62188ac08d23 0x18724e9c41f17e9 0x35c5fe461d89ea 0x1c8e009872293bf) (w 0x11d24f9c0d9181d 0x5d459e447598a2 0xd6622a835893fb 0x2cd235ac98b0d69)))))) (q (q (q (q (q (w 0x13d40cb4a058016 0x13064c884c0832f 0x2b5a151c10d0545 0xcbc2034a118aee) (w 0x1ade0bc86b6880f 0x1b2a515c0091455 0x13bc14d46cb89de 0x13be0078bd88537)) (q (w 0x15f43f08b1f0fa9 0x1ac1d74a378af6 0x2de2521c32f0786 0x174c2d14a5f8ff2) (w 0x8452a45d393ba 0x24c4062896a94ab 0x1a1448a8b87085a 0x1264365496b875e))) (q (q (w 0xb6c3b487e90cc2 0xcbc2bd87e094c7 0x6c4b5c96b14e7 0x1ec456c88f100ca) (w 0x2a4e14b82f305ea 0x1f5c22980470e91 0xbcc17a87b11526 0x1982549c2971536)) (q (w 0x1da416d87e9091a 0x87415884790026 0xc1c3ec81390432 0x7b45e980cf0616) (w 0x25ac3eb4aa18fbe 0x6c54987e71542 0x23c40328a9b0e1a 0x1ec414b807b15b2)))) (q (q (q (w 0x132a4b5c2f305ea 0x1cc393801b0cb2 0x196617982f50f62 0x10b42d580c50c6d) (w 0x1a142d4891507b6 0xcbc3ec83af06da 0x13a43f087e30546 0x1ec400d857b0aee)) (q (w 0x7b43eb82f305ea 0x25ac3f281ff0616 0x23c456c86590fb6 0xbd43d8806500fe) (w 0xa5c54d86ad05e6 0x82c1da85fa8c6f 0x17043f489f70ab2 0x168c2d688b70fce))) (q (q (w 0x13a427087e10fc6 0x1ec400d857b0aee 0x1bec36f82f305ea 0x4f409d80ad0e1a) (w 0xed631b82971536 0x1f4c15882d914c5 0x1fa23f0c2470f12 0x95c2f0860b0b5e)) (q (w 0x149c3f0830704ee 0xa5c54d801b0a4a 0x8223f0c55705e6 0x18a40138577087e) (w 0xc2c18481ed01b6 0x36e09e813b015a 0x17343f4443f9536 0x1f9c4fb828d0bda))))) (q (q (q (q (w 0x1bec2bb87e10fc6 0x16241da87e50e1a 0x146c10c821d08ea 0x18dc21f820b0b16) (w 0xa5c54d82f50f62 0xe121dac6df05e6 0xb6c3b487e907de 0xac41808bbf04b6)) (q (w 0x91c3ee87890fa6 0x1d2410c821d08ea 0x884393801b0416 0xa5c54d82f50f62) (w 0x182c3f4438585e6 0x149429385e10536 0x9dc12b828d0fce 0x162c28d8385060e))) (q (q (w 0x1ac42ab8625114e 0x53c4688b670d66 0x87439384750e92 0x6c10582210432) (w 0x1f4c17a87b11536 0x36c17982970f12 0xa5c17a87b11536 0xf9c56440db85e6)) (q (w 0x7b453987d6870b 0x1ec41d78a9b0616 0x23c41da896f00ca 0x1f6c06d829705ea) (w 0x7544d743ef85e6 0xbc01dc1a10076 0x91c0a78091011e 0x11d43a485890b16)))) (q (q (q (w 0xfbc1058219043a 0x1ae435986350c4a 0x19641d680a30e4e 0x1944788ad900e6) (w 0xa5c54d87db01b6 0x1e243e982f50f62 0xed44b782f30fba 0x24401d808e8147)) (q (w 0xbd40ff87b08077 0xf5206dca4b05e6 0xd6c26a893d070e 0x48c0198481017e) (w 0x18d432180930252 0x2e8418341d58282 0x155c2b187e905b6 0xae40ea86eb0b12))) (q (q (w 0x1e243e9861b00aa 0x884393820b0fba 0x86410e8475048e 0x4ec07683a91536) (w 0xbd43d880db15b2 0x75614b80a305e6 0xa3415ccba7060d 0x162c13f851b0fce)) (q (w 0x82c00d86eb0e0e 0x1ec410c821d08ea 0xa5c54d82f305ea 0x1f5c229804687df) (w 0x24f437486470652 0x67c3f380bf0c0e 0x3ac53d80e700b6 0xfbc31a863d0126))))))) (q (q (q (q (q (q (w 0x6c30981d50062 0x82c3ee87890fa6 0x36c56c813d018a 0x50403380690146) (w 0xa5c54d82210e4e 0x11e17982f50f62 0xc41f7863d01cd 0x2a6c11087270036)) (q (w 0xbcc17a87b1052e 0x9dc45481228063 0x190c07380e9010a 0xa02033c1410c7a) (w 0x126432f85fd0536 0x1fa42b186cb0c56 0x9dc18382b105b6 0x1f743c487d305da))) (q (q (w 0x86410e8475048e 0x2a6c17982f50f62 0x27c43f440a3852e 0x120415882bb060e) (w 0x18e432081250246 0xcc04280a301d2 0x50410c821d08ea 0x88439380670e32)) (q (w 0x2a6c17982f50f62 0xce2ab801b052e 0x10ac29283e10c29 0x7b414687d70fce) (w 0x11d43ee87d30036 0xbd43d88219043a 0x21614b8a9b05e6 0x1264347834d0ce5)))) (q (q (q (w 0x49c3f489f7091a 0x21418382b105b6 0x186c0b386210cf2 0x1904049805b00b2) (w 0x39c31d86390c62 0x1bac2c4858b0066 0x11c05c803100ce 0x1e243e9801b0282)) (q (w 0xed448b896f0fba 0x91c11087270416 0x31410c821d08ea 0x4ec0768a9b027a) (w 0xbd43d880db15b2 0x1f5a018c29705e6 0x6c23c80d5146e 0x4ec17982f50f62))) (q (q (w 0x28da019c13d018a 0x2b6409e80c50036 0x1ec41da891701b6 0x11e179829705ea) (w 0x1f641b685770fc5 0x1f5c06a85510222 0xeb409d813d008e 0x2b6401987690062)) (q (w 0x245c3a480db12de 0xa5c17a87b1076a 0x15f43ea403185e6 0xbd43d880310067) (w 0x29cc1d7403185e6 0x23c41da896f00ca 0xc2c0f687d7087e 0x1ec414b8a9b0062))))) (q (q (q (q (w 0xeba018c2f305ea 0x2702023c0690662 0x154094405980ca 0x4fc0048a6a810b) (w 0x10fc11086708147 0x1ec454d857d0faa 0xc4179829705ea 0x23c4039867081ab)) (q (w 0xbd43d8803101aa 0xb6c182403185e6 0xf0c3a040d58506 0x282c0e140db907e) (w 0x48e0668a7681cf 0x202c094c36d1221 0x19403f88071336 0x1f2a0cfc815027e))) (q (q (w 0x75613b82890bc6 0x91e14382830d79 0xa06185830905ba 0xbce122800b1319) (w 0x10e2198c25104e1 0x84139434d8692 0xfbe07c8b8a876b 0x9d221fc18d0981)) (q (w 0xc2a23cc0cd047a 0x154601884998512 0x205a2b1c2070279 0x9ca0cfc0b3033e) (w 0xf9c4614629887e 0x3b41e688171016 0x62c132813f0b46 0x13a4018817d040e)))) (q (q (q (w 0x20241978577102a 0x234c2bd881303da 0xbb417a890d052e 0x8f405b819e8c63) (w 0x202a0cfcc1d00ee 0xaec1b6876d01fe 0x189c4ea829d0a82 0xf6c214869d0d32)) (q (w 0x91440d85a10ab2 0x3b405981b111ce 0x8b40cf813f0412 0x202460c8275065e) (w 0x7b4142828b0c62 0x2434018801b0c52 0x15ec40984e905ea 0xa5c4698577102a))) (q (q (w 0x4f207fc2ed0aa2 0x9d40f68809033e 0x204c018801b04e6 0xa5c46985770af6) (w 0x1db214ec2ed0aa2 0x2cc0b1821b01f6 0xa5c46980310316 0x23cc40b421b85da)) (q (w 0x20241978a31176a 0xdb410d827103da 0x4fc07683cd1016 0x3fc14e82070316) (w 0xbd448680310036 0x20542bd881309d2 0x154414b88d30aee 0x154c23540ff85da)))))) (q (q (q (q (q (w 0x4443b6880b06da 0x4ec06280ed01f6 0xcbc21686950d42 0x3344048c1d0f26) (w 0x3fc06280d301ae 0x15ec2bb8813102a 0xa5c2a888d3121a 0xc4176801b05ea)) (q (w 0x9dc3268c0081ff 0x1bec28185e302fa 0x10a434c89171182 0xc400d847f07b6) (w 0x15ec409832f0a3a 0x20541b6880b06ce 0x243414b88d30aee 0x315210dc2ed05ea))) (q (q (w 0x62c0698c0118ae 0xa76088810d0f26 0xc41b6880b0436 0x205417a890d1032) (w 0xbb414b88d30aee 0xc4176829c8437 0x2a9a14ec29711a6 0x22dc60e86fb122e)) (q (w 0x16842d585ad0166 0x28c45da881707b6 0x6c076829d1016 0x204c19784e91032) (w 0x243414b88d30af6 0x86e10d82ed05ea 0xc40668c1d0275 0xa76176829711a6)))) (q (q (q (w 0x4fc103819f04e9 0xc400d821b053a 0x234c2bd88130aee 0x9ca0cfc2ed052e) (w 0x20240f680d70ac6 0xa5c4698031033e 0x5143b6419f85da 0x11fe07f819e8437)) (q (w 0x582281c57b11a5 0xe0c39f4541819a 0x154602782088707 0x10b2313c0770276) (w 0x18c6197851d1346 0x277c3cb86750cca 0xc400d80c501a6 0x4f403d81628c6f))) (q (q (w 0x9dc313863704ea 0x3fc018830b1242 0x189e2be857b08fe 0x2aea31bc3c112c1) (w 0x48c00946398902 0x221428e88908247 0x1906185847e8c77 0x189c32082690ac5)) (q (w 0x15f441945638062 0x1cb2313c733078a 0xcbc57e46418afa 0x24f42ba868d0f72) (w 0x27942dc85610f8e 0x120433081d10bfe 0xd2c1d3835b08ca 0xac43dd8a470262))))) (q (q (q (q (w 0xc2c184828103da 0x1edc3e0847f0062 0x24bc37d89170bee 0x1f2c28e85e30dfa) (w 0x6c17a80ff0ac6 0xbd42b1847f003e 0x7c23f42818bee 0x15862b182f50bee)) (q (w 0x19cc0bd836b0a79 0x9fc30d86210c96 0x1c3438986cd114e 0x15e42ac89e50f72) (w 0x16ec2dc85730f8e 0xd6c24081d10e2e 0x73452381310696 0x91c0f682b10e8e))) (q (q (w 0x1f142b0830b0612 0x11fc018801b0502 0x1f2c3db87c10f0a 0x3fe17a80ff0ac6) (w 0xc2c18482df048d 0x11fc01880ff0f9a 0x24a07fc2f50ac6 0x193c0c0405580aa)) (q (w 0x11fc56580fe8127 0xbd44fb88e881ff 0x22a20bdc0ff0416 0xbd417687b504ee) (w 0x92c05f890084ff 0x1c940a481270e8e 0xb845b68767044a 0x1edc3e08785060e)))) (q (q (q (w 0x9ec01d424b84ee 0xeb40778725008e 0x1eec4a98747160e 0x2ae40328767044a) (w 0x4ec1708b6d155e 0x82c01883070272 0x1f043c2829701fe 0xbb43da82770f6e)) (q (w 0x24201dc0ed05ea 0xec12540ef80d2 0xbb43da855b0aba 0x1f3435c86430c6a) (w 0x14940bd827f05ea 0x1acc31285890a4e 0x1ab44b780ff0416 0xbd4474801b098a))) (q (q (w 0x1d1c01c89ac8077 0x1c9413980c51572 0x2db42ad82250346 0x1e142b9860b0f8e) (w 0x1d9c2ab87b70f82 0x5ec180860a82f7 0x155c35c863d0062 0x178414d87cd0b5a)) (q (w 0x18942c486b1114e 0x82c00d84c50d66 0x1ed43db878501fe 0x182a0bdc2f505da) (w 0xa6c3e6817b05c2 0x149401d85e10b5a 0x1e1417687b50a4e 0x1ac445382f50f6e))))))))) (q (q (q (q (q (q (q (q (w 0x1acc31285890aae 0x3fc105801b098a 0x2ea40c48b928077 0x17b400f8b3b0b82) (w 0xa5c01d87cb0e02 0xc417a82ed0f6a 0xc1a01dc4c30a36 0x8941118b6d048e)) (q (w 0x1c94125c01f02f7 0x92a13dc4c30792 0x182400f424b8986 0x155c19385190b36) (w 0x1d1c0a78b67150e 0x9bc0628aaf0f76 0x5c40d18ba904e6 0x82c00d8247044e))) (q (q (w 0xbb43da827b0986 0x1c9401880ff052e 0x192400f427f85ea 0x92c13f81dd03c2) (w 0x130c13d803b0902 0xbb43da80ff0062 0x14fa01dc51b05ea 0x2c1414c861b1642)) (q (w 0x1b3449785ff056e 0x15644fb86df0dc2 0x1f043c280ff0416 0x15cc3e387a705ea) (w 0xd6c24087cb09f6 0xa240f68a470262 0xbd417687b50062 0x17841b68ace84ff)))) (q (q (q (w 0x182c2bc85ad0f72 0x9dc00d85730f8e 0x1ef407a84810f96 0xd6c25987670942) (w 0xa240f68a470262 0xbb43da8031060e 0x149c13f87cd05ea 0xc1c39282890f96)) (q (w 0x7340ee822303c2 0xbb43da803101fe 0x9fe17a803b0f7e 0x1a432180bd0109) (w 0x11ac4d986a900ce 0x1c441e2836d07d2 0x15e43de87b901ea 0x1f1c3dd84810942))) (q (q (w 0x314557814106b6 0x9cc3a3808b0ae6 0x68c3b387251752 0xb6c5548199044a) (w 0x1e1407f801b16da 0xac401887b70f82 0xbb43da8297060e 0x144c2d1406785ea)) (q (w 0x1af4128826f010b 0x1ee41e28725044a 0x116433f82470af2 0x135c12383070116) (w 0x26a140c3bb09aa 0x1bc14cca3f008a 0xf1422f872506c6 0x15e457487b9155e))))) (q (q (q (q (w 0x28145a089890bda 0x16241dd84d70502 0x15644f287150c4a 0x2d1c07f820b0f8e) (w 0xa5c18382b11806 0x1ed412380670f9a 0x15cc17a803105da 0xa6e0d18ba88503)) (q (w 0xd6c04584ed02e2 0x91c140848109aa 0xec3df8b4704fe 0xbb43da829701fe) (w 0x146c01882f50f86 0xd840228a2a8077 0xba213fc281147e 0x3fc18381dd00ce))) (q (q (w 0xbd417687b5052e 0xc413d858a80cf 0xbb43da80ff0416 0x75215bc03b05ea) (w 0xbb43da80310036 0x92c5b441d585ea 0xadc37488f70996 0x3fc018801b04f6)) (q (w 0x1efc17a82ed0f6a 0xbd43b380670497 0xbd4125876680cf 0x120413f82268497) (w 0x2ae427684d709aa 0x2d1c183825104e2 0x19c0b881750496 0x1f0c17687b501fe)))) (q (q (q (w 0x28e2033c03105ea 0x1c0c39286250c0e 0x92e12381d50446 0x1ed407f820b00ce) (w 0xbd401d803105da 0x1b8c45381d480cf 0x1efc00f82b71552 0x19c01d82ed0f6a)) (q (w 0x29f455c427b85ea 0xa0413980c30902 0x77435e81ab0346 0x3fc5de8c03060e) (w 0xbb43da80670062 0x92c17a827b168e 0xec07f820b0062 0xee17a82ed0f6a))) (q (q (w 0x2e4c1838251137d 0x19e0b88283177a 0x129c36f88a315d5 0x15d428e87b90c0e) (w 0x17b426c82610f96 0x22c1ad86050e36 0x6ac3e2820b168e 0x2abc3dd82250e4a)) (q (w 0x68c5d4830704e6 0xbb43da803b00ce 0xa5c17a803101fe 0xcd419689388497) (w 0x2d9c097805f071a 0x6c1e48485152a 0x1f043c280ff0416 0x3d417a803b0f8a)))))) (q (q (q (q (q (w 0x22c12583a680bf 0x1d1c0a0805f0f7e 0x31455780390f76 0x1c945d482731802) (w 0x19c3de82250346 0x3fc17687b50076 0xbd43b382970062 0x17c52c86bc80bf)) (q (w 0xbb43da803b00ce 0xa5c17a803101fe 0xf14197892280bf 0x1eec09d806512a6) (w 0x30040628aaf01f6 0x8940d1872504e6 0x17c18381dd0d7a 0xec03387c50036))) (q (q (w 0xc407f82ed0f6a 0x1a6a02fc29705ea 0xd9c2d583b9047a 0x3d41f2846b07b6) (w 0x182c25989db0ece 0x1f1c13085590f9a 0x1ee426b83570aea 0x161c30384810776)) (q (w 0x41c312835b0b16 0x291c37d87030262 0x14743928c5903aa 0x7b43e5822303c2) (w 0x9dc1808289048e 0x82c018806700be 0xbb43da829701fe 0xbd43de803b0f8a)))) (q (q (q (w 0x9dc1448c5880bf 0xbd417687b50062 0x34c5f1412f8076 0x2ea40d1898d0016) (w 0x1f2c59d85ed0b82 0x18942c5851b0a3a 0x1d9c0a484bf0d66 0x1c941e4812f1552)) (q (w 0x6c3df801f02f6 0xa5c07f820b0062 0xec3e282ed0f6a 0x114c58b412f85ea) (w 0x134c464808b1236 0x128416d84d506b6 0x29f4600417b8f86 0xba406181a30946))) (q (q (w 0x7740338c030d7a 0xf1a033c30702f6 0x1f3431288e30c0e 0xd6c0ea84a10e06) (w 0x88c098851d0e4a 0x91c0f68a470f96 0x2d1c03382770512 0xc400d805f025e)) (q (w 0x1ed414b80ff0416 0xbd401d87c505da 0x17e06988a08077 0x19e600818b02bd) (w 0x4be17682f51219 0xf0409782210c81 0x5ee01d80ff0792 0x4f452580d30029))))) (q (q (q (q (w 0x2f740fd8920802b 0x24843cb4015802a 0x75603d807f03f6 0x4f452580d30f2d) (w 0x48c033424b8afa 0xf140ea824a84f7 0xec07f8031002a 0x3340698792802b)) (q (w 0x541108073027a 0xec07f803105da 0xd41b184d6802b 0xf14395821f0136) (w 0x4ec022857d100e 0x203403b80090776 0xec0bd80ff05da 0x14cc5d3845e83ab))) (q (q (w 0x87414186ef060e 0xf1439b421f8832 0x15ec10f81c9106a 0x135c26a81350afa) (w 0x8841dd8031052e 0xec00a81d5043a 0x754110862701fe 0x5ec01d80ff002a)) (q (w 0x1ccc1e28832802b 0x5ee039813c826b 0x22320e4cbad0dc5 0x162a0eac8810a3a) (w 0x3fc105801b0392 0x4c33241c9802a 0x87410c83750022 0x82c00d89c8843f)))) (q (q (q (w 0x87a125c01501fe 0x87e43788130506 0x3400880130ce9 0xa0c144827f90f2) (w 0x17e2140c1a90432 0x24bc214840b0812 0x1b7c370891708c2 0x205440d89f70ab2)) (q (w 0x15dc2c68b7b065e 0x62c0698b0b121a 0x6c17a82970f26 0x1e4400a820b0062) (w 0x3fc0f081dd100a 0x205215bc2ed0076 0x12344f2832d8aee 0x4443b6880b0576))) (q (q (w 0xdae370892f01f6 0x243214ec29d027d 0x206c5bd8817169e 0xa74088836b1016) (w 0x6c17a86df122e 0x87c15b81e103ba 0x306401d8c1d0af6 0x3fc0d48031050a)) (q (w 0xdae17681ed1012 0x2c2c40a8b7b13d5 0xec14b81fd0aee 0xa1460c81e103ba) (w 0x162417681a90062 0x3fc105801506d6 0x202c2a9832a86d7 0xa7407d81110eda))))))) (q (q (q (q (q (q (w 0x15dc48684e9102a 0xadc1b580c504ce 0xbd460e857b043e 0x7b440480150076) (w 0x6a401882851832 0x4fa14ec0ff05da 0x3340ff81fd186e 0xa7401880ff0076)) (q (w 0xc417682811032 0x2c6214ec03b01fe 0x170431442b7819a 0x10b44fb80c51036) (w 0xf9c48a86df102e 0x1b742d4868512de 0xc4176801b065e 0x5401d80ff0416))) (q (q (w 0x6dc21f401586da 0x9c4139818b13de 0xec018829701ae 0x202400a832c85eb) (w 0x13ec09783a905ea 0x56176880b0076 0xbb400a857b1025 0x33409f40158076)) (q (w 0x57c0fd83cd025f 0x2c03342f59802 0x1dc5f042f585ea 0x5417a832b8076) (w 0x3fc01882ed1032 0x9ea00ac29d0076 0x264413d42f590f2 0xc4195827b85ea)))) (q (q (q (w 0x5410e8219053a 0xc217ac0ff0076 0x87410c829d04f6 0x9ee07f803b002a) (w 0xae429988dd060d 0x9ec10c89910022 0x5414e80ff043a 0x2e9a15cc0310076)) (q (w 0xae4457830706c2 0xa7401889910022 0xec00a821d0432 0x223215cc27b01fe) (w 0x1c441ed83e70b4a 0xb6c07a8891091a 0xc1c3c0825b04a2 0x31414e801b177a))) (q (q (w 0x35c42782f510be 0xae443c80110062 0x5410e827b0432 0x4200dc0ff0076) (w 0x87410c8879145a 0xec13d80ff002a 0xa74018801b04e2 0x10fc12980108573)) (q (w 0x9cc13882b91322 0x86410e827b0036 0x3fc018829d002a 0x1dc09e40158076) (w 0x15ec10f401b8076 0xbb413b824b0a3a 0x3fc01d80150062 0x7ec15b813e84f7))))) (q (q (q (q (w 0xc413d827300ce 0x6e00d80ff0076 0x67a0fdc36d08d9 0x3fa0cfc0150bae) (w 0x214213dc03b03fa 0x1c6a14ec84d0b5e 0x91419187a10222 0xc1c09d82510d56)) (q (w 0x9dc13781ff09d2 0xa5c0e4824b0b5a 0x33400a803b01fe 0xc400d80d701a6) (w 0x14aa00dc27b033e 0xbb42bd821f10de 0x3fc01d819f0062 0x5600a801b0a3a))) (q (q (w 0x9c200dc36d0a85 0x112c458403183da 0x3fe13282a88077 0xaaa0cfc0ad0555) (w 0x5d44c781c9928a 0x8ec60d41ff858e 0x174c0c48260848b 0x9ee1f385908497)) (q (w 0xae622584971161 0x162a176c4b11411 0x68c59542f58c72 0x16bc43e432b96b2) (w 0x6521b5c87910ee 0x4c33a88fd0b5e 0xdae1b5800d0022 0x59207fc0ff0411)))) (q (q (q (w 0x13cc00680110026 0xee61188722871b 0x441e3c01302bd 0xf9610c8b3e879b) (w 0xfa639e83c51075 0x10263c0848d10bd 0xb1c4c781f50609 0xa3c10e830483eb)) (q (w 0x11fe28e85de88c3 0x2b12253c3f70b41 0x26ec4fb455387ee 0xee22b1c9e50ac3) (w 0x161e15782ad05a6 0xaba304c25f098d 0x75c18440ad815a 0x2cac01382708c37))) (q (q (w 0xee413846218476 0x27da013c027030e 0x189e1e484c914d2 0x27f21fec17507f9) (w 0x190616481bb119e 0x1392323c4491709 0x192661a8c1716fe 0x192e22583c91169)) (q (w 0x15321dac0230769 0x19822a6c23b0462 0x19661f3848d0df2 0x305a32fc3c50ac5) (w 0x24a338c64903c2 0x34413840938c56 0x1a360c6826e8cf3 0x2e12347c9170c8d)))))) (q (q (q (q (q (w 0x38c02a46ab922e 0x229c2ee85e30b66 0x162c37586e30c6a 0x9cc0c483b880ab) (w 0x160c2fe40e384e2 0x2e943c5458388d2 0x8be197822e8d97 0x1ba62f68ba30be5)) (q (w 0x1bbe142828b0719 0x2a5a380c2d10555 0x7dc3a5470795e6 0x34c3a24711802a) (w 0x4c3a24715819a 0x1d6400687590022 0x4400686768e2f 0x582393c8730026))) (q (q (w 0x174a396c013001a 0x1cde1448287071a 0x2d7a3a4c0150f65 0x17042f647698a36) (w 0x1fcc09487f08f13 0x4a63fe87ff0ff6 0x543d3c2f70f9d 0x1f5e1b68a308fab)) (q (w 0x1e723ecc2cd0551 0x1f6e337879f090a 0x44009800d0f3d 0x5240a2871c8fbb) (w 0x1f7643187dc8293 0x44009800d0cc9 0xb6c18347e190de 0x65600981948fc7)))) (q (q (q (w 0x2e723f3c3f71789 0x13d42f547e98a5e 0x884184483589f2 0xb240dc88ce907f) (w 0x540fb87ee9153 0x232611d85a4915f 0x300403382b71239 0x13a42a781c691a3)) (q (w 0x23a6111830891bb 0x25ea478c1751419 0xcde487807d066e 0x3f41a9c3530271) (w 0x16e62dc861491e7 0x1afa30ac58d1751 0x13122ddc5af0b76 0x3ec51f45d98bb2))) (q (q (w 0x24060118a408d7f 0x23ca2dac1450b69 0x8044c9490f8596 0x246e10b86069223) (w 0xffa491c0150fe1 0x27da4a2c5ab13ba 0x1a842c149539576 0xa342f74583925e)) (q (w 0xa345de496b8b8a 0x263e2e0860c92f7 0x282a4d1c28d060d 0x26be26a84d70962) (w 0x134a4d9c4e308dd 0x137c28c49bb8bce 0x8d457349c18ae6 0x1304129851e9393))))) (q (q (q (q (w 0x95c12a860a93d7 0x27f626d859693e3 0x251c3c4836116b9 0x263c1b084b4941b) (w 0x17ba516c9470f12 0x2cec2e6853306c2 0x28de11a8afa8b9b 0x28e6128825504dd)) (q (w 0x134a525c1851751 0x6f45894a599416 0xabc0ec82ea94c7 0xf6c4644a6b8556) (w 0xc34188842e94e7 0x2cfc0eb8a5694ef 0x125c12f8b6494af 0x120c1e1883094f7))) (q (q (w 0x116a549c4c70996 0x17bc2f6841906c2 0x1d3417887469543 0x1cb6008872c954f) (w 0x6520e4c1c90551 0x84456e419590ee 0x201c035872a955f 0xc8c25d89129567)) (q (w 0xbc43df4ab78642 0xbc43c94abb901a 0x2cca562c9891583 0x2cca534caaf14d2) (w 0x1cc2557c3c11702 0x19ca563c7410906 0x2ea2248c4950922 0xee438044958312)))) (q (q (q (w 0x241a446738022 0x15362a685ee9593 0x2a430c863f01ed 0x3de52188828153) (w 0x8be4b78917045d 0x19ba30cc32f0a09 0x18fe008800d0026 0xb8e17282e314bd)) (q (w 0x26da172c3970c1d 0x17b2307c32f09b6 0xf7c33645c58b8a 0x19b62cd85ec87bf) (w 0x2a124dbc4850ed9 0x75c3964a439736 0x2b3e16686489597 0x11fe3fd847f1001))) (q (q (w 0x2b5e16f82db0719 0x2b760ba82db1869 0x162a1a7c171069d 0xb244744407880e) (w 0x44006879c95d3 0x112c41e4af38026 0x215c57947518ea2 0x2bf6225880095e7)) (q (w 0xf0c39f844b0e39 0x1d4626384c90ea2 0x1f62583c2851729 0x24fc1dc8b138e5a) (w 0x1d0c0a7871e962f 0x51431f41498292 0xb7c4744b198e2e 0x1d842258890963f)))))))) (q (q (q (q (q (w 0x2bf657e874a9643 0x132c263848301b5 0x1d442418b2081b7 0x8941ee40db81b6) (w 0x6ac59586ca9643 0x2cbe14381710346 0x23ee39f88fb1111 0x1cc2266c4cd1111)) (q (w 0x1de259ac83100d6 0x2c6658c8717028a 0xeb259dca391751 0x2cd62358831166a) (w 0x1dc441883851075 0x97c42e4771905e 0x217c3ba88610f36 0x3dc4274b3d9042))) (q (q (w 0xa742fe40f78e7e 0x30a14ec851109e 0x4b609681330842 0xc0a099cbed0e45) (w 0x1c8c4b344218446 0x2b34298845a967f 0x2b32298c789128e 0xd844c7845b15ae)) (q (w 0x17043c489471542 0x2d761648b509543 0x9cc21d802b13dd 0x2d7e28985aa8057) (w 0x141c3364b698dae 0x1e2c28588928cdb 0x145e28b843a8f17 0x179413584330a31)))) (q (q (q (w 0x2da433684a70f16 0x2d7c13744a787ee 0x21846278a928cdb 0x36e3a880db158e) (w 0x1d4614187230e6d 0x169a3c5c2dd0841 0xf24563441b8836 0x250a2d3c4cb098e)) (q (w 0x1e2e3c5830705b2 0x92e0b8824b15d9 0x200239bc2830e6d 0x6444aa4893802a) (w 0x5c424a49439616 0x2a4e11881fe892b 0x14cc18d8361166d 0xa2457382310d96))) (q (q (w 0x22fc63288b6958f 0x3451048bf8e7e 0x341e34b378e46 0x129c21843c78022) (w 0x141c55082730b42 0x1e244a3852f0a1a 0x2be423144a78b82 0x10dc21d83570a22)) (q (w 0x141e5cf8c3486af 0x17044a384310b41 0x2be616f8b609543 0x2bfe21b8aff0875) (w 0xb7c2b489db15f1 0xa1c310816093b7 0x28dc53a872d138e 0x24fc2bf8b5d0a9e))))) (q (q (q (q (w 0x233c11d82ab009e 0x68c1dc49c7859a 0x24fc2df827104e6 0xa1c59b4b5d859a) (w 0x2d441308244966f 0xa42198a6496bf 0x17b42cd85790a32 0x1fa429782730dae)) (q (w 0x78411340298312 0xd3c12d8b308867 0x8944e482e88b37 0x1fa6183830b14b6) (w 0xbce57382f31751 0x1fea4e4c0150e51 0x15646314b61802a 0x2db61098b8296d3))) (q (q (w 0x6725bcc2250c7d 0x2524549866d0022 0x8ec138857317da 0x174a0cecb2b0312) (w 0x8ec5958a930a26 0x22a41c6466d8ae6 0x92c0ff815f0ba6 0x7fe11d85731656)) (q (w 0x19bc33b84971609 0x18fa4a4c8fd0cd6 0xf2445f463f8ef2 0x10861648420917f) (w 0xc2c16382c916f1 0x4625bcc779060e 0x156424e4b7d8012 0x1ca43fe8801093b)))) (q (q (w 0xa400a874b1006 0x15cc18587a30416 0x2504425402983d6 0x84c24b86269283) (w 0x200c39487fd0ed6 0xb143f74627802a 0x5439487fb0fe2 0x25dc06280290aea)) (q (w 0x130c0d1827301ae 0x7ac3d1830b0356 0x300407d893492ef 0x1e8c0d189770afe) (w 0xa60f580290616 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,59),(13,13355924648408021327914),(15,1135030264353112110),(19,68915671629080378624761991),(20,41875610970659614356377872126830190639),(21,69521167673662056447795350),(22,891813343278465159),(24,118209782366358),(25,100067302817846),(27,109963579097225),(29,36574286124867378299011097),(35,12322816898391328563207),(42,49782288430156020444682778975541917315759867632011795797003870214),(44,10334953487),(47,828762946884747402),(51,828762948495360138),(66,1099011915244781735),(67,34760233285634986286137366),(69,1094498417932353582),(73,2028374673607142817089751238328326),(81,8043618171440029876359),(84,205517995937372217347250667526),(85,990908476791406732),(86,842270998262898835),(106,1139516820879220912),(109,871585959134110393705056444448),(111,133602676686913),(113,69823878640316744065187990),(115,75264635309063060177035447),(119,673463562802440916150167601159),(120,703177750965524787600633831443),(123,6774938895400273953103780678066223),(127,465521978879489530049099808910),(129,707150362641645626),(131,3383643),(145,8412544060559849750675),(148,40213893525859272070707472436092682254),(150,6936786505969716838540),(151,100615649910926),(152,1013422079767593006),(153,6789212565475876470904),(154,1008919575893114961),(164,85771571437601),(170,80273610948643),(173,11289668611578937106450),(175,91819019944070),(176,94018043199622),(177,98416089710726),(178,124804368777350),(179,14905419600110310195234),(180,92918531571846),(181,95117554827398),(182,99515601338502),(189,11745280145),(192,10846928735012546469894),(193,10847144912192706764806),(199,1040437078247301184),(201,27808651527896491276943374),(202,1089970077414260850),(203,134705812611288),(206,601708681680063045185370964088),(207,846779546229465235),(217,2028384577127457100133599765872650),(219,134704335896755),(225,1121530462130938039),(226,1053944579064430763),(227,1053937981860438154),(228,8633923006042299809964),(229,8633945522390900760714),(232,37783396497491139636985912),(234,1117025763930816617),(243,120409141239978),(246,1761465),(250,58337570707452373950128295),(251,1532086),(253,12765628834200420999194),(255,343045836853372823886218088468649985851526),(262,1135030266030686301),(266,1657391190574112809),(269,7084252339176946802713),(271,69520060747404500412448832),(276,105564995960976),(277,118207835914375),(279,562165413741641321675455296180960576946210),(283,1121529913046163637),(288,837769598330101906),(289,119859653820506),(290,76171477315281164759933111),(291,7121276478999942758446),(293,623996742166819333808791634089),(294,1040449725516931207),(300,1139540462862344379),(303,58654720914826119164822621346211315741),(304,15705358563),(305,105565331259408),(317,13651113095330339184727),(319,1116991675178483832),(320,7121276479000144109688),(329,284755528881373903497283764246),(332,936828446616674440),(333,73146875104243433854083241),(334,940910601334199779885021052988),(337,128657558978707),(339,106115422945461),(345,8486340029205837258813),(346,36574286156395326617550880),(347,101167351947411),(348,309521584107469916310260129817),(354,31133086873890275574595601),(369,9334903783892463099962),(370,1139540461855793340),(371,1139536612692541596),(374,8412728729038313152669),(377,599232499111769452597506064552),(378,1657448364910551088),(380,1751935443311968302),(395,14499591248083033849922),(405,73450729886136926427553966),(406,105564861186112),(408,851281496925184150),(409,1135028616763613340),(411,564568668035222021316388405383),(413,972895730502123655),(416,968389382498336903),(422,69521204589668203077222534),(423,99517682008208),(425,12617998490),(427,626472622245376600604285747350),(428,1121514518809747640),(429,15101296841),(434,7969930299079226622057),(437,76171477310752275358351477),(441,12175328519691929477130),(442,8412584591307564245127),(444,1053937981860438159),(445,76473560948512811589664939),(449,41208988833452060747970124850833653774),(450,284755528844466903997535723546),(453,1504253408134668358),(454,124806650757288),(455,981838051121045537),(457,126941195970631135958482956),(458,120960977158227),(460,76473745663674071132086487),(461,1544819339885625414),(463,127008023134343),(464,846779546028163211),(467,1135030815786868892),(473,12282085511),(474,101167351849095),(476,8412557571359201657000),(478,6899847980176219652230),(479,8301994213153317650576),(483,1026919682631073959),(485,1139547610225057999),(486,8412526040113757872262),(487,1013423729169449105),(488,1026944424327389329),(491,123159329751184),(492,1657391190574424112),(494,136902151110825),(495,156546505898354161178027518096747805097990),(497,15100223569),(498,869297544769167533),(500,1089984369185931345),(502,977398780709626007),(503,12282208403),(508,986406528444915883),(510,1139539361203167413),(515,61146921910685525583728951438464122920),(516,9150566931049000927325),(518,864791196094267560),(519,127243722573444371188432916),(523,7895990143215137570841),(525,8966135552649935339698),(528,869297544769151121),(536,119861331779735),(537,1067450430144184464),(543,9187577528183787217063),(551,1121521666105204940),(558,136354476007638),(560,1121502422705234089),(567,9335174031210683580598),(570,837769598330044584),(572,133602945056915),(575,113648177664765879021682744),(580,10067517575),(584,123314123386407213708361757),(585,12550643862),(586,8929264565456276480169),(588,136902151168176),(590,37783396456961489085079569),(594,74961665925842512922607814),(595,626472924476831504260102815927),(602,1139536064882999453),(606,1135030266232520860),(607,1585320401054203921),(608,1121530463070388391),(614,41210814262700927725913459974765674528),(622,103366643761299),(623,16242262243),(624,869296994879168658),(626,1117027414004367540),(627,16242229475),(628,1859759),(630,564568667813847565138505597096),(631,8929066404873044705419),(641,15503720634),(643,1139544861848338609),(651,1040449725516800150),(655,623997044361362754161677336743),(657,15101263953),(660,101167352135827),(661,8412584593506990170287),(664,626472924476808986263375249577),(665,128108541313192),(666,864790096179986600),(668,69293514628534381390676508779802746962),(672,824252750187544710),(675,12322888959833724805134),(678,623997043402050974995499638963),(680,6494042135150420148363),(681,1094495120471548039),(688,1715940184686198832),(689,4612167954170420625456),(690,29319698112943135964528654),(691,113259362132049),(694,1139531665762648237),(695,130307833036972),(696,138554371571884),(705,1032515441575152628765896966170),(707,68915671624569631903293594),(717,75264672044902129350328464),(723,106394770266964407102406688),(724,26599578134329822517215302),(728,20106946762926914808466907235166257186),(730,37783211944479808718872601),(732,1002769215217660021804796280898),(733,2535600817310809674953263623241762),(735,1139516821147680944),(738,1121529913448792245),(741,76473745623141674552754376),(742,76473745605103084304244904),(743,1135043461982863540),(744,1135043461982617785),(745,9298276039463032750258),(746,837771247731761298),(748,7708187196958688130282974519984208),(749,15200986377992186560592),(762,9335174003719671251113),(771,1657381842778980369),(772,170161290366630200331909871523957987082269),(775,284758551601733291994249576486),(777,14351864145614343323654),(778,6863017558368784269427),(779,14499438098204019736582),(780,13208332681419566997542),(781,106115489964203),(782,128108541313191),(783,15089733908562725388294),(784,1094477526137757831),(785,11745280135),(786,3481969),(787,623992508823170550489049063456),(788,9187577528183787217046),(789,14499591230488700059682),(790,3318031),(791,12765628834750780792858),(792,36573806468986317968965654),(793,35063091988392191936053318),(794,3547409),(795,31133418919791602167971862),(796,15100256337),(797,1135043460975263849),(798,3547417),(799,810742502202245148),(800,76473708734137883092770989),(801,3547421),(802,14647165183078376472610),(803,103367622207080622914215958),(804,76473708765685620539818156),(805,36574286124847585479041041),(806,11745312907),(809,3350823),(810,842273746773524627),(811,3547439),(812,309521584070549423609386082330),(813,3219763),(814,14757656497436332810258),(815,37782879880563536007921681),(816,14020088512500852293692),(817,80273610948675),(818,1035908187906162790),(820,3547457),(821,1089951383434608754),(822,5111781311830473302099378235170990),(823,702641815480746012),(824,76473708765685620539818161),(825,626466575550026989830371754123),(826,1116972981198831736),(827,1053922586415644778),(828,968375087236792467),(830,136355885244595),(831,136355885326525),(832,118209178165313),(835,3481935),(836,3514703),(838,1040432681274720431),(839,124826055505240290765250582),(840,130307833077937),(841,95667175825457),(843,4612208495363159982128),(845,113809252540462),(847,9187528014429429596364),(848,3416411),(851,12359611296350285987872),(853,15237528568874922598422),(858,9298276039463033012434),(859,1094480825008169104),(861,4612208486017445355549),(862,810743601982406702),(863,10537279627),(864,12483674167),(866,2941263),(867,1117027414004408500),(869,623997044361371742119478616244),(870,3383659),(871,3416427),(873,32342381650910976496189482),(875,1121502422369714342),(878,100949254004974105169363023),(882,1585320401323098191),(883,34760011924705551143452694),(884,9298280542513306992820),(886,1116994968142667834),(887,1121521114201645228),(888,3449203),(892,1715922041670615066),(895,1562793056464879630),(896,1139513522210095258),(899,73450582312183786861117594),(900,1860030631871299598),(901,837771247530205330),(903,130307229155533),(904,1490968),(906,100615448510488),(907,98967590600728),(909,9003105606939157643476),(913,1026919683100868776),(915,1053941280395296874),(918,1026919682631098536),(923,76171292622637906039029932),(930,80273610948632),(932,12483674158),(936,623995230455957841328267952296),(937,136354475982937),(943,1103483076057931942),(946,824256598411174023),(948,136901546647657),(952,40213568967687903469166543678564728858),(963,990912328303329419),(964,1139547611231748280),(965,4624867290104531573915252033724550),(967,837749804301860922),(969,864771402066083904),(970,990912328303599755),(971,927821796849270862),(972,963869287847886934),(974,981864992377716826),(975,1008886590141939808),(976,125903880405126),(977,869295894830579856),(979,102266795671599),(980,8929070911221921120426),(981,8486331036855090684078),(983,1135006073687965820),(1000,9150242661980829327447),(1002,12483739695),(1003,284758551601751309691831050266),(1004,1139516821147631786),(1005,67707889381477186628796509),(1006,1008905284121591904),(1008,1035926881885814886),(1009,139101174431925),(1011,8966144560948835467414),(1012,41875611062269292957471832260551606417),(1050,16711983320),(1055,106115489980561),(1097,16644522104),(1098,1008901983707070513),(1099,13429788191944845393964),(1100,105564794388529),(1101,1504255607157899334),(1102,196819561537603),(1103,125359158403281),(1104,828762946549137542),(1105,3383655),(1106,1117019166458323040),(1107,3449209),(1108,8965986917367544127627),(1109,207264921813040),(1110,12886393006),(1111,13825917006),(1112,36574286124867380446691360),(1113,36573806509514864780902425),(1114,36574286124865180886564896),(1115,1693419988130259032),(1116,13577366647034503503951),(1117,36573843430029008950460454),(1118,614087780985286193031602094280),(1119,7626810007715157987208485539610705),(1120,3481959),(1121,2332742054721546701969483549163546),(1122,69519986937908557633470598),(1123,1139544861848600780),(1124,1099011913835569335),(1125,3023183),(1126,106115154444457),(1127,1094478076094898346),(1128,842274297670393994),(1129,12886425774),(1130,12483739713),(1131,12483674177),(1132,1094477525801844870),(1133,118209782169742),(1134,124806113878154),(1135,968376736503939206),(1136,4464598511777978187824),(1137,37783396456964790304571440),(1138,69520355895311878990446726),(1139,139104596893867),(1140,106115489964177),(1141,851266649557827642),(1142,106115154436265),(1143,963850593868234838),(1144,136352328261805),(1145,12617998493),(1146,9298010295746184970396),(1147,3514721),(1148,1589821252104241226),(1149,41210814309744161224605176295737229344),(1150,1134987379708313724),(1151,9298028310144627409052),(1152,8965959893568541810823),(1153,1139536065151566031),(1154,1139536065151606984),(1155,139102986444973),(1156,8080588240571584856128),(1157,8043438020307035308110),(1158,105558351282222),(1159,12953542813),(1160,6899870507521614725254),(1161,16980418780),(1162,3449175),(1163,3383639),(1164,2028466290842674116885172300431366),(1165,1657381842779119633),(1166,6899906538517656977555),(1167,2810191),(1168,12282282131),(1169,14362820694),(1170,106115489980589),(1171,139101174358189),(1172,1040432131183337622),(1173,9039773892012980691111),(1174,2892119),(1175,3416445),(1176,119859251167322),(1177,113811198787734),(1178,13892796555),(1179,13893066891),(1180,2028466291749516060052333485178886),(1181,9298028306845622304814),(1182,14315123807345938333762),(1183,16980418748),(1184,1053965472469172313),(1185,73148535320217264954949770),(1186,8966135553199758000274),(1187,1139547611231617208),(1188,63143441566237331114490931346808971361),(1189,133606032556210),(1190,842270997189091467),(1191,120409073827982),(1192,864771402401169472),(1193,13577817069121056890928),(1194,824241204979908742),(1195,102814740168794),(1196,102816082477195),(1197,3984965147614729855008),(1198,1139516820946280621),(1199,3514715),(1200,255044967790932805512935505942),(1201,599229175598864247485581377675),(1202,972895730300936330),(1203,1139547611231699122),(1204,58337496915969180479881360),(1205,1121529912375124149),(1206,14698340499),(1207,3383631),(1208,2892111),(1209,120408201453633),(1210,2842967),(1211,41875611074648693350325635007529099311),(1212,12765664863547799822362),(1213,136902151151773),(1214,990912328639307915),(1215,1134992872366907451),(1216,133605831188693),(1217,15101239504),(1218,9297942725251046023214),(1219,1612355193964904486),(1220,783706608773414958),(1221,16309330130),(1222,1035923583082487942),(1223,1139547611231649980),(1224,16711983288),(1225,842264949606695046),(1226,1661894789933236280),(1227,102815545647238),(1228,94018647244934),(1229,8634062630277010899082),(1230,136904567423190),(1231,3121515),(1232,3039601),(1233,136902151209141),(1234,106115422896285),(1235,102816753819802),(1236,1697925786780926012),(1237,8633918497494601515146),(1238,3122240455364105195389349438561857214248787978),(1239,1121521666642018461),(1240,837748151007264784),(1241,9335174031210683621558),(1242,3416435),(1243,7084252339178893434944),(1244,14698127502),(1245,1121531012490952889),(1246,1008926723457204320),(1247,5111736730875826035725387250909340),(1248,1089998668676251814),(1249,13892763783),(1250,14020088509751603503133),(1251,626471110608374129366375260334),(1252,12483428368),(1253,11476877451),(1254,6936818041062713122950),(1255,14429937811),(1256,299616249703458678613349761050),(1257,134706416558269),(1258,3481963),(1259,76473708765686722736128212),(1260,120409074057386),(1261,76473708765686170631176365),(1262,133605831123122),(1263,100615448510550),(1264,8006823787225169404044),(1265,1139544860908855483),(1266,1711436585058926652),(1267,11208343687),(1268,3023191),(1269,623997044361362754161677328551),(1270,8486470663288824971407),(1271,8486470663288824971398),(1272,139104060121269),(1273,968374537145409671),(1274,1094495120404332698),(1275,1657393389530382384),(1276,3449191),(1277,1163287),(1278,13651108587333000773682),(1279,972895728220422279),(1280,123159194714208),(1281,75264598406563314047271062),(1282,1089998115900416135),(1283,3039579),(1284,1026944424662982860),(1285,1121521666642092236),(1286,9335174031210347692209),(1287,1090000867967975594),(1288,990912328639283375),(1289,12322906976431257542670),(1290,13872496542762007986201),(1291,113643639274792352479641625),(1292,864792845495984296),(1293,9187577553475574890696),(1294,1121515066820534441),(1295,1035929630799093894),(1296,8486326530506415587462),(1297,1035928531287302278),(1298,12953493680),(1299,106115020210320),(1300,133603012305043),(1301,7674746360701251584139),(1302,76473745663674069051441309),(1303,1053958323832209555),(1304,284757342233196325944452268058),(1305,1163291),(1306,103366643826845),(1307,1139544311555612853),(1308,103916131229862),(1309,1116994424628740273),(1310,1116998823077920948),(1311,10335953035),(1312,1094477526070509718),(1313,1508774601827303498),(1314,1040456322989613266),(1315,136354543091917),(1316,4828247463051697865716831886419456869456289802),(1317,73146875104243433854066857),(1318,1026944424864284875),(1319,1094477526070542490),(1320,106115490046121),(1321,37782879880570134352855066),(1322,118211594018951),(1323,869297544769151130),(1324,1121521666642116812),(1325,12953518253),(1326,8597052034243683008656),(1327,837768498281513018),(1328,1139547611231781084),(1329,846779546028187787),(1330,977398780709625990),(1331,13892763787),(1332,32644576212319888159924256),(1333,76169411027718040785748122),(1334,1228815),(1335,1121530462063894697),(1336,136905573990569),(1337,1099011912292032595),(1338,1094498968359362743),(1339,188022327369750),(1340,37782879880570134554337340),(1341,20771641890457788126435815243479490577),(1342,120956816359563),(1343,8634067138824709456076),(1344,124806851911818),(1345,120409141239986),(1346,1630371791766306890),(1347,29319698144468883111936022),(1348,106114483200145),(1349,128106058154153),(1350,134702725243050),(1351,7674746351356946292876),(1352,1040449725315375251),(1353,8633945524040772264110),(1354,29319845736440270149648410),(1355,1099011914909311159),(1356,29319698112943136233275424),(1357,12886425782),(1358,8966176068551893532811),(1359,12987052816778924392473),(1360,76473745663672971553079447),(1361,1035925232752582790),(1362,1058448728715903115),(1363,12886327320),(1364,139101174431901),(1365,487301465229079083184048208329127470645254),(1366,1026944424931295389),(1367,3837359667078278545440),(1368,123709823844433),(1369,7600923328665922953231),(1370,15975173134797358104608),(1371,1139536614840287388),(1372,824254399454986286),(1373,123158188638304),(1374,13624361099),(1375,3514711),(1376,864771402066083887),(1377,8966176068551625236614),(1378,864786795765776518),(1379,5111783787408283524468123253457064),(1380,1035941177416278155),(1381,1026919682966642856),(1382,133605831155925),(1383,626472622208496606211439231148),(1384,1022603762376520148484715307082),(1385,1504280895925338182),(1386,8486475169637500305608),(1387,1139535513248047272),(1388,837769597994287247),(1389,1121523865061089449),(1390,1139544861848379573),(1391,1711436585663029340),(1392,75264635318071910108684488),(1393,1121520017039089872),(1394,623996742240588306150480822446),(1395,8486331036855090659496),(1396,106115422855313),(1397,1612355193965133894),(1398,869295345343209638),(1399,950360688727310483),(1400,1121529913046130869),(1401,981883686357368922),(1402,8929206035155875692742),(1403,8633859902864313901102),(1404,1139544861915488429),(1405,1139544311555596466),(1406,1116994968679555130),(1407,9150593985088197378198),(1408,5030639288272559713689123910205587),(1409,1040450275608510665),(1410,14020088512500852416604),(1411,1139547609419407541),(1412,1040432131183132807),(1413,8929061901822569136274),(1414,1139516821147566234),(1415,8929066404872709161106),(1416,8965959886421984624774),(1417,626466575771405937512113602728),(1418,1058449279075721355),(1419,626455997486016870419141066920),(1420,6641602578040792817697),(1421,15101141085),(1422,12618036865563303231567),(1423,139101174341777),(1424,136902151053457),(1425,284755528881373903497283764250),(1426,8929264583050610270409),(1427,70730278001249820706291850),(1428,599233709292125307270466224332),(1429,1094477526137757862),(1430,76471531802160004332847150),(1431,76171513983567890065268905),(1432,1121502422705299632),(1433,1585320401323024416),(1434,57495885682309353282223875377070465050),(1435,4665518767835295246884051543752854),(1436,574474002033400409435051335854),(1437,8929075414271926919334),(1438,58657297095320940653945655318220062808),(1439,626472924476817994559859818664),(1440,1135041812513849533),(1441,1139539913106366621),(1442,1121523315305275561),(1443,123709353738286),(1444,1062978719843696715),(1445,1860055372762202186),(1446,1139536065151566024),(1447,103367400792108542938767439),(1448,8966176069101918019757),(1449,139104597278893),(1450,1094478076094898330),(1451,1121529911972421813),(1452,73450729886136926427529384),(1453,123709555286215),(1454,76471679376112044857458838),(1455,5111781311830436386093232746324141),(1456,15436562534),(1457,1121530462131069129),(1458,1585320401322614801),(1459,3984933617466851196945),(1460,8929278042715825545325),(1461,626472622208501129055070486728),(1462,3837359664877107675153),(1463,8265136760399987286172),(1464,136902151209143),(1465,1094493471136735379),(1466,1094493471136465043),(1467,1094477525197996179),(1468,7121285486747745132572),(1469,1139547611231781052),(1470,8043618171440365453447),(1473,3837359664877174784017),(1474,12618090910408166268950),(1475,12618090910408166268998),(1476,8965964399367460831366),(1477,12282183827),(1478,27808651550416138681237526),(1479,113809521000494),(1480,1139547610225058000),(1491,1121523863249158325),(1492,8929061902373466046630),(1493,34760011924706101771681818),(1495,12550643854),(1496,29319845736440270149992480),(1498,27506309415048039130251290),(1499,1094478076094881962),(1501,1094478076094660755),(1502,106115221594269),(1504,36573806468976971180458009),(1505,139102986313901),(1507,9298023808193931870364),(1508,9298023808193931911324),(1509,6899906535768877908119),(1510,73148055835491134084399250),(1512,8966135548799832473746),(1514,1094498968963571890),(1515,73450582456316567458594962),(1518,96217066496016),(1520,14698004619),(1522,599232499111764944048062873743),(1523,76473561110659443088392348),(1524,837748699420827695),(1525,1094503367748239538),(1526,15369437304),(1527,209463945068592),(1528,1058470170803388525),(1529,128107534688406),(1531,73148092724476231900414098),(1532,1139547611231699154),(1533,139102919409821),(1536,101167352037514),(1537,12349530259),(1538,13651113095330943262770),(1539,9335174031210079281335),(1541,103366643761291),(1542,1089992620489990290),(1544,1661872248267030542),(1545,37782879876059935574990862),(1547,9335169527061367193780),(1550,864787345521631296),(1552,99517547561103),(1553,968374534997680271),(1556,864793943195304000),(1557,8486466149785069477952),(1558,37783212025546253091168285),(1559,102816753819818),(1560,76473487157030168680571050),(1562,1139544861848338604),(1565,833262149740863630),(1567,1008891537675518010),(1568,599227965676834866890716364943),(1569,6641602578040726118458),(1570,14429905038),(1572,3984933617466784088081),(1573,837755299107913761),(1574,134156727500975),(1577,4464575989929402900497),(1580,74961887327282898932269102),(1586,9298248963432396005392),(1589,12617998475),(1590,9298172442927037055132),(1591,309521584070549424159142117405),(1593,37782879876059935575236625),(1594,8375794705195242995912)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1871702 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2dfe3a584450fe1 0x1ff440082130939 0x189a24ec74b0e52 0xa6014814912ee) (w 0x2ef4185829b0f45 0x17b2313c02903d6 0x29ea2cdc6cb0b36 0x1fdc3c6880115fa)) (q (w 0x146c2cd80150fda 0x2d9435986250b16 0x1ffc24b83c90426 0x5440187290ed6) (w 0x2db43a0497783d6 0xa4313897696cb 0x3ec1da88a08053 0x2d92313c139027a))) (q (q (w 0x17c31349778c76 0x189e35f805f9452 0x28e412d8085137d 0xc2c11182e9046a) (w 0xa431381eb060e 0x2e060378be096cb 0x2e4e45081911801 0x22825cac0d30911)) (q (w 0xa41f78b950d7e 0x26fc28685ec972f 0xba41288a3904b6 0x14365b8830b0446) (w 0x1fca4dfc0150f1d 0x20043f8876b0cb2 0x3b400a88030ffe 0x26fc0378b810276)))) (q (q (q (w 0x88c174833101ae 0x2e54183830b0562 0x2d945cb850d1806 0x3112014c1eb0052) (w 0x15cc3fd450d9846 0x1ca4400849d18a6 0x9dc00a874b1006 0x106a24ec0290512)) (q (w 0x106e21d8aff0a2a 0x1d0c3c088b30ef5 0x20454889548a2b 0x26344904a918092) (w 0x12408c4b658016 0xa1c0b58750972f 0xfbc35f87518f42 0x25b43a84b99972a))) (q (q (w 0x22c25cdcb951702 0x1d2c400876b028a 0x2d42d285ad002a 0x9dc3a8823d1716) (w 0x2e645cd820d172a 0xa242618753093a 0xd7c01a48b18052 0x88c01ac099013a)) (q (w 0x4ec13380450e6e 0xa1c458806f027a 0x26624e8b950052 0xfec5b9841b1241) (w 0x26406b850d047a 0x127401482890986 0x27600a8a5e8133 0x4ec02280350446))))) (q (q (q (q (w 0x2645b289bf00de 0xa0c0f5849d172a 0xae204cc029050e 0x1ffc400876b0b5e) (w 0xd7e00a874b1006 0x4f220dc04d0101 0x22c606b81391522 0x4b45ccc2dd0139)) (q (w 0x26fc07d813b0086 0x2f9409e4b9d87de 0xd7a5cfc0d716ca 0x26fa1afc0151896) (w 0x2e725d0c3ef0d7e 0x26424e835f172a 0x9dc1418289050e 0xa4c3ce40298052))) (q (q (w 0x334062866b13be 0x9fc1b5803a8133 0x35c018403b8e2e 0x12760f588988063) (w 0xbe2171c2d705c5 0x9541fe42f9802a 0x276e0ba89da87fb 0x1c1a0cfc0af033d)) (q (w 0x95419847078462 0x6ce0ac81b28663 0xae248ec10b1239 0x5742dd42b9828a) (w 0x192e0a7864a8b77 0x147a365c2890d95 0xc6c19b451f9322 0x27ae4c889ea866f)))) (q (q (q (w 0x16ea59ec8551679 0xa0c0fa45bb89e2 0xcde004833683eb 0xeb207bc0f71079) (w 0x1344b14ba38786 0x4e4620813c974b 0x34c2a04bad939e 0x17f45b485fe8a83)) (q (w 0xf2426645fd91f6 0x147443f44cd8e7e 0x133445f89f70b16 0x104c18f8b26899b) (w 0x1f4200c99b0802 0x2e940e582af02c6 0x10cc5a4846a80fb 0x1ab459e81a3020e))) (q (q (w 0x27ac06d83050ea6 0x9cc2ba82a1054a 0x130c10680ed04e2 0x133206dc57309ce) (w 0x17f415883050416 0x1ac4312892f114e 0x131c4bb86b30d5e 0x72e261820d0ea6)) (q (w 0x1cd439f872104bd 0x133410985150e7a 0x229c3598625117e 0x130c3a989770d62) (w 0x222c53d888684bf 0x22243be87a510e2 0x15e43b8862f0e76 0x41c54a831104be)))))) (q (q (q (q (q (w 0x8342d386ad167a 0x130c3a980ed0226 0xa745c2888e84bf 0x245c49782b10bfa) (w 0x1ab43578b3d18d6 0x3143a985a70132 0x83409d81390042 0x2e4c0e544cd8986)) (q (w 0xa4266810f0216 0xab40eb83788397 0x3f4165813b0606 0x4ec5c5807c8607) (w 0x5240e5407d8226 0xa40f5830300fa 0x166c52e830a8397 0x72e0f581cb0a2b))) (q (q (w 0x4e403787530131 0x166e5ca84c30276 0x19d447789d10cd5 0x3b4087810b12ae) (w 0x166e5ca859b0b4f 0x1bc38a81450cdd 0x2e5409d81391716 0x25241f386f88bfb)) (q (w 0x255c33a88ef0cd6 0x17f4076810f0216 0x1f437cc20d0b36 0x1f65ca84c30606) (w 0x2b1c390c0111725 0x300c18582c7165e 0x108403e899116e2 0x1f601481eb0396)))) (q (q (q (w 0x155c14985ff111d 0x283c158829d167a 0x7040268c6b125e 0x1d4c26380990d5e) (w 0x4ec09c8021018a 0x36a04cc4c3041a 0x8340f585a701a6 0xa403e80990986)) (q (w 0x2e942a083bc81b7 0x4ec09c8b8b0042 0x145406d41cb8226 0x72c48781eb0292) (w 0x22dc33240db8052 0x1c5435180e3114e 0x16bc1f3814508d2 0x19ac33787a10886))) (q (q (w 0x255c33a88ef11fa 0x17f4076810f0216 0x2e54261820d0b36 0xc2c5978ac6877b) (w 0x36c21083bd0ae6 0x7ac03e890f0396 0x2a74125407d8052 0x7fc4508b59021e)) (q (w 0x36e51486210476 0x175c0ce832b0615 0xa40f5807d01b6 0x52412f84cc80fb) (w 0x77c113419d84ee 0xb2c1f7812d0612 0x7fe141828701fa 0x1f414481eb033a))))) (q (q (q (q (w 0x1be20cec0290396 0x92e5ca81cb0986 0x4ec09680950611 0x92c07e82cb07de) (w 0xa241418029033a 0xd94192409580fa 0x283c2ab856b0b0a 0xec1b381770376)) (q (w 0xf5c00e8025166a 0x1894211813d0ace 0x34c4e1896f020e 0x1ab435984050182) (w 0x131c076810b0b4e 0x52410684bd0132 0xa1c13b81eb03fe 0x173c261875308ba))) (q (q (w 0x72c03e82890506 0x5aa00ec029012a 0x17f458c810f0216 0xa1c261820d0b36) (w 0x72c03e82890506 0x7600e8b950052 0x269401dc2670271 0x1f4014801d01fa)) (q (w 0xb2430d88ce803b 0x1f400e823b0e6e 0x945e6401d8052 0x2eb4014407d94aa) (w 0x1d4204ac01d01ae 0x2d7c15581910216 0x1cdc14482c91152 0x25411d8a4104e2)))) (q (q (q (w 0x76014801d01ae 0x2a4c60b81e1159d 0x76c3964029859a 0x23bc591866a812b) (w 0x3b426189570fb6 0x1c8c5894099821e 0xa1c14186410183 0xc1c1848b710052)) (q (w 0x740f582cd127e 0x6761a786708053 0xa6a106cb670e51 0x14745c1424b869e) (w 0x2004394825f8426 0x2721b2c0150ff6 0x16c21dec365092a 0x7342ad85250a4e))) (q (q (w 0x84c6248b830c96 0x2004394874b14be 0x1fb43ff878d0fee 0xef21ebc0150ffa) (w 0xb6c1858029044a 0x27400e830705be 0xc1c16f82db0052 0x8940a443bd803a)) (q (w 0xef458c830b1552 0xc1c16d82df0ea6 0xef600e84c31552 0xf5c211cb1f0139) (w 0x1d2a1ebc4c30ea6 0xc2222ec729029e 0x108c0a482e1033a 0x9dc143828307ae))))))) (q (q (q (q (q (q (w 0xa400e81eb077a 0xf5e141809c833b 0x6744ed83bd050e 0x1c820cec029003a) (w 0x2ea40d182f30246 0x2dc418582db05be 0xa40ce82891322 0x2e8a014c01d03d6)) (q (w 0x67639487ef00d6 0x83639482130419 0xc2463581d7038d 0xd941dec2cd119e) (w 0x108e0f5801d0052 0x2ec1f085bd081d 0xc5c30b862b0922 0x2fec32786530ed6))) (q (q (w 0xdc40f987f30306 0x14ec035836706da 0x1494293855b0aba 0x6740238b6d0426) (w 0x20043fe820d0fde 0x1fb43c687f70e52 0x195c35880150fe2 0x132c356896f0d72)) (q (w 0x108c27d85790ace 0x7401483bd04ba 0x894466404783d6 0x60e14187e28177) (w 0x1172106caa90291 0x130c3a98047002a 0x7ac00e8029077a 0x2c7c05d809c808f)))) (q (q (q (w 0x7ac1de804707c3 0x11e00e81830052 0x25bc45385e101ed 0x16b426286ad0d62) (w 0x89c5a18af90902 0xa1c0a482e10612 0x159c1b2820d04ee 0x1d4c2b98575138e)) (q (w 0x130c00e8029008e 0x15d44e383e103d6 0xa40f580470ae6 0x2832023c01d0306) (w 0x11c144830b094e 0xa600e84c30052 0x24fc3208b3716b9 0x28c4f74047859a))) (q (q (w 0x308c4b440a393da 0x273c183830903c2 0x3de0c182cd182e 0x2e7c5f282871805) (w 0x4a0a4c0d7027a 0x2c7c05d8aff0646 0x28144a18a91016a 0x1240c180f70292)) (q (w 0x3de06b8139027a 0x35c1de8573008d 0xed44aa40478306 0x4e409e80491806) (w 0xc221b2c0d7041b 0x1674170860b0866 0x8c1fb82750232 0x124611895514aa))))) (q (q (q (q (w 0xa1c06b8139027a 0xd5c5b243bd86ca 0x3dc02383bd07f6 0xa241b2828701ae) (w 0x130c00e802906ca 0x2804419402983d6 0x18941ec86070ab2 0x229443285dd0e06)) (q (w 0x484582404790d6 0x1b8431a892f011e 0x1ac2c486970dd6 0x22543998833026a) (w 0x15e42ac85af03d6 0x1ddc023857310ce 0x16bc0f588950e66 0x2e92023c86b10da))) (q (q (w 0x26d429c40f7801e 0x13f42c841218d42 0x1a8c45386f10bba 0x4d61f384691756) (w 0x1d521abc8cb0a8d 0x128438d43e1985a 0xd5e1ab8606881f 0x1402211c4a109a1)) (q (w 0x7c626d853f03e2 0x7c2248c0150fe9 0xf6436f88a30d9a 0x50402341f18ab2) (w 0xc1a023c7330eee 0x7ac02382cb03fe 0x300c5c940478052 0x1d4c0238756894f)))) (q (q (q (w 0x11e01488690052 0x1242263c4950f45 0x1e7a023c029008e 0x2e5409d8b8b00de) (w 0xfbc35f879e899b 0x214c1f386bb0eee 0x2e542668c3f137a 0xa9e14182a6899b)) (q (w 0x21b42d784cd008d 0xa4435884310d2 0x21e26d8086808f 0x242c3e886650cee) (w 0x13362bf83a900f2 0x13342ba841b141d 0xa8406280d30276 0x9bc139822d053e))) (q (q (w 0x14740f8441b9806 0x15c40f5841a899b 0x158c2ba88868837 0x12344c183bb07aa) (w 0x106c3bf885d064a 0xe9c10582b1148e 0x31c02a441b8396 0x245c5c38b85066a)) (q (w 0x11244c183bb0bb6 0x18ec4428141064a 0x223c3a0876110c2 0x1e0c3d6887b1122) (w 0x68c1d3841b105a 0xb2c10581730332 0xc1c18587a30592 0x11c52381eb0396)))))) (q (q (q (q (q (w 0x1f44471867480ab 0x99c4e186770cca 0x9dc63582a90afe 0xc24105822703ae) (w 0x7ac02a828716ca 0x2bcc2248c6e866b 0xb2438b863f04fe 0x31ac1c0441b8562)) (q (w 0xcd427ec575141e 0xc2411381d70866 0x11c52381cb0836 0x7fc141828704ee) (w 0x22aa19ac1eb00aa 0x14564c185e30776 0x18ec19282130892 0x21f444887410ec2))) (q (q (w 0x84c0ea85148a73 0x223439e83250892 0x14e419a88770eba 0x15413b81ff074e) (w 0x11c52381eb0396 0xa741dd8bee80ab 0x1dcc192848d1306 0xc1c48782b1074e)) (q (w 0xa76420884710a2 0xe9c1928575077d 0x7c4425829d03fe 0x1cbc42482130a3a) (w 0x2144423884f109a 0x72c0238a4700aa 0x34c1a3405583d6 0x6ac1d380e30a32)))) (q (q (q (w 0xc0c16481730312 0xc1c18587a30af2 0x7c62b984df0396 0xa7626b898308bd) (w 0xe9c14e857907a9 0x72c02a81f103fe 0x15602381eb148e 0x7c633284cd0ced)) (q (w 0xc0e52383d50539 0x1c343a5868f0fe5 0x5a219ac661002a 0xd6c22f841d14fa) (w 0x54401434789a6 0x212a19ac335077f 0x10764288849099a 0x154185824b0f45))) (q (q (w 0x1584582424b83d6 0x216c22481348a2b 0x16bc28a887f0eb6 0x1b8c4fb87fc826b) (w 0x10f42f088a7002a 0x16bc09a848109a6 0xedc09d80ed026b 0xeec52383d51126)) (q (w 0x2fa21dbc3a7053a 0x4a43f74515802a 0x135c032843d002a 0x34c1dd813d1386) (w 0x3b407d81f1026a 0x1e42bf413587de 0x4ec09c802103e2 0x10741db83ef026a))))) (q (q (q (q (w 0x11c12582770a2a 0xefc02a81eb1126 0x15d41ea407980aa 0x4d652383a7053a) (w 0xede50785750701 0x77c0eb812d01f6 0x2e6418482270866 0x291c03c813507de)) (q (w 0xa1c0f58055008e 0x1ff203cc24b0506 0xefc00a87fb099a 0x5aa09ac8930a2a) (w 0x4e45c583d58042 0x283c239837f0276 0x1076113843303ae 0x4e2266c6ed0fe1))) (q (q (w 0xdfc5b2813b07aa 0x7640f2855508e6 0x128c20e830911ea 0x4d42ba830306b6) (w 0x1540f5804700f2 0x1e6125828709ce 0x1e409ac0150ffd 0x1345fb407980aa)) (q (w 0x15e418180810636 0x4444df424b8276 0x25b40f58a050496 0xc0c5ce83a68497) (w 0xa1c502824b0af2 0x92e0f584c70506 0x112437683e10e85 0x41c246897887ab)))) (q (q (q (w 0x5437d876b0fe6 0xf521f0c5af0bc2 0xf5644983e10b5e 0x11c02a824b00f1) (w 0x4ec076865880ab 0x2bcc3cc829d012e 0x2de40ca87af04fe 0xac416582c7074e)) (q (w 0x1e621083070616 0x21bc008801303e1 0x1e64393844911c6 0x82c3d7871704fe) (w 0x1e6204bc30911d2 0xb2416587af0836 0xedc085816083e3 0x25c2b88c6b06a6))) (q (q (w 0x254a04bc1f111d2 0x484312820b0902 0x1bf438187270612 0x28541f3857303e2) (w 0x9fc5798799012e 0x6543d7871706d6 0x291c03c82770506 0x2ba40e580bb172a)) (q (w 0x239203cc04700aa 0x2e540f582f304a2 0x15418380790176 0xba435f84a6812f) (w 0x1fcc246876a8243 0x92e19a801503e3 0x92c20485631111 0xac44918573077e)))))))) (q (q (q (q (q (q (q (w 0xa7406283bb026a 0x2ef412883a704e2 0x15403c80970242 0xc1c18581dd0416) (w 0x25b44df4047808e 0x2e5402380979702 0x272023c05500f2 0xf541df412191d2)) (q (w 0x1bc4df8b8b01da 0x27454481e3006a 0x4844918301172a 0x2ec02382770506) (w 0x25a023c05500f2 0x11c09a4097972a 0x11e02a8079012e 0x15606983b50279))) (q (q (w 0x27203cca0f110d 0xb1c13f4097850e 0x2cbc3ee41218592 0xa424881dd058e) (w 0x11c5b882890616 0x4c0af86d68497 0x2cbc099800d0022 0xa244c885d7058e)) (q (w 0x6ac365415f83ba 0x4c3c5433582e2 0xd4e1748ba9001a 0x39c1e8805d1455) (w 0x17bc22b89910f1e 0x92c60180150512 0x17b451c852d0322 0xd4c1288ae704b6)))) (q (q (q (w 0x26440ee815f0f46 0xa24185833516e2 0xc2a023c04703d6 0xc1c16681830536) (w 0x2e14197885880bb 0x17402340e7885a 0xc1c16682df013a 0x1f6202ec0470306)) (q (w 0x19c42b480950772 0x183204ac93f182e 0x141a125c4d30d8e 0x12ac272809d13b6) (w 0xc2404a84910496 0x60c014805d050e 0xb7c04e424b808e 0xa1c12582cd0537))) (q (q (w 0x176023818300ba 0xb7c5d481a3078d 0x26445b8830b059a 0x11c0c1805d0512) (w 0x233c0eb8736808f 0x15e43f7405d8476 0x1fec3fe87f318e6 0x16c2dc424b802a)) (q (w 0x24bc0b3808f0bf2 0x1b8416181410c6a 0x27dc2b1876b0dd6 0xf1403584810946) (w 0x15e418187ef06b6 0x1fec29385250496 0x1ff42ac88e311c2 0x1fb43fb88010e96))))) (q (q (q (q (w 0x1ca43f886ed0f1a 0x26543034167802a 0x92e3fd87ef0a3a 0x1ca40b385730aea) (w 0x1fc440088030dda 0x92c3944167802a 0x92e3f888010dda 0x59a161c3c50a8d)) (q (w 0x82c1eb81cd0446 0xc1c13b805d0922 0xa40238a510612 0xcae336832a82cf) (w 0x279402a8481068d 0x15641ec86e1125e 0x5415888030ffa 0x5c4174820b16c2))) (q (q (w 0x1244449823d03ba 0xc0419581a315da 0xa40b381eb008e 0x1ff432f87ee80ab) (w 0x120400a83479006 0x1542bc830306b6 0x124405d89c90416 0x7ac02383010656)) (q (w 0x15601481670562 0xe9c2b183bb0539 0x2b9a14ec80303e2 0x8d412d8a39010a) (w 0xc0419581dd14be 0x540f5804702ce 0xf141ab405580aa 0x1fec3f7851d00d6)))) (q (q (q (w 0xd4e3f888010e52 0xd4a1abca77103d 0x15d405d8353802a 0xc0419580550ae6) (w 0x82c0f5804702ce 0x1e8c31387e8877f 0xcac02a8573077e 0x59c02381eb0602)) (q (w 0x8ec164873680ab 0xc0c58d83468603 0x1fec2bc8b9b0e52 0x9dc158829d11c6) (w 0x200c40080290fea 0xb743f886ed0ffa 0xc04512828714be 0x11c0b380550616))) (q (q (w 0x24bc0f889e4853b 0x9dc2f186fd1736 0xdb45a5432b9006 0x7444d8870d0b76) (w 0x1fcc0f8803513ca 0xa1c13b8b9b172a 0x83c195851d1006 0x78c14e8be90426)) (q (w 0x1ff437681cd05ba 0xac43f8880114be 0xc2c1808287144a 0x54023816700aa) (w 0x1ad456684d6806b 0x162c1ed84d90776 0x228c312842915d6 0x178c37d8703122e)))))) (q (q (q (q (q (w 0x1fec3f7851d065e 0x1fc43fa88010dda 0x135c4f08a8e83a3 0xa400a81d0841f) (w 0x154185830104ee 0xd42b9857502ce 0x7bc38441d1808e 0x178c45d83bb0df6)) (q (w 0x78c28e832f041e 0x1bb43fd87ef17d2 0x1fc43fa880114be 0x289401481d1002a) (w 0xc2c180828704ee 0x15cc2ba816700aa 0x1d6a01ac047006a 0x1c6a02ac84b0892))) (q (q (w 0xc941ad84a10cfe 0x15fc4818a47159a 0x24e20b3c1eb04c2 0x23c233802f00b6) (w 0xe431a86a10122 0xeb4253868b0d06 0x120425087f306da 0xc0c0a0834b06b6)) (q (w 0x1e343fb87f10e96 0x1ca43f7806b0ffa 0x1ca43b587ef078a 0x15e410582e10176) (w 0xa4166849102ce 0x5cc14383070616 0xe600a8047006a 0x233c18481d7162d)))) (q (q (q (w 0x299a02dc183059a 0xcdc4a2816b04ce 0x23e130857f16ca 0x1fbc1e2806b1425) (w 0x25bc3f9808f0af2 0x241c37d87290942 0x1d2c50a83250446 0x1fc440087fd14be)) (q (w 0x13e42d6827703d6 0x124452385070b8e 0x60c01c805b0612 0xd41838029008e) (w 0xe402d829b002a 0xe602380350306 0x2ec185820b06a5 0x15cc2ba89c7050e))) (q (q (w 0x7ac01a80470072 0x297c111824a811f 0xc2413b80150416 0x15d44e38183060e) (w 0xd402380390ae6 0x244a0b3c08f03d6 0x74627c8323081e 0x180c33f8a4d0aa9)) (q (w 0x1cb439189dd0b46 0xb7c56b87dd03a2 0xa401c808f02ce 0xd601a8183008e) (w 0x58a01cc9a9116d 0x16bc0ea40478472 0x22d445385e30c76 0x23e25f83c90d62))))) (q (q (q (q (w 0x1ebc38b82b90c7d 0x1c32e416786d6 0x1ca453d876a800f 0x1fdc3f6878d0fea) (w 0x74600a88030ffe 0x1c4c45388b70fc1 0x1c5c2ac84490bf6 0x1c9c3cc836b0f5e)) (q (w 0x75615882c70592 0x156437685af0071 0x1fc440187ff0ff6 0xd7c3fa40398ffa) (w 0x16bc2da41ef802a 0x1f343df87470ece 0x59c3ee42138f92 0xc1c13b82830502))) (q (q (w 0x482125c219043a 0x92c090c57703aa 0x59c13f424b843a 0xb2413b82870fba) (w 0x92c51283090616 0x238c3934167803e 0x87c3a9893b0aee 0x6a4140820b0432)) (q (w 0xc1c18482770506 0xbec2bd81670596 0xf5a0b3c035003e 0x224a125c219043a) (w 0x7463a9822103a2 0x744185827703dd 0xc1c16c809c83a3 0x86410e81d10496)))) (q (q (q (w 0xc2c16e809683df 0x7440f78a250612 0x25e01a801f02ce 0x4c609881cb074d) (w 0x59e04b8a47006a 0x1c5c3cc844911c5 0xa0410f87271276 0xc1c2bb82770506)) (q (w 0x86410e820b05f6 0x59c10e81210397 0x15ec0984121806a 0x25c01a8a470242) (w 0x1af411181fe8243 0x72a098c1a90506 0xb2c18381310af6 0x752090c0350242))) (q (q (w 0x91c13f857b0aee 0xc2418582c9050e 0x48601a8121144a 0x24bc31282f50cc1) (w 0x147445b86fd0e06 0x1ffc3fd86ed0b5e 0x25c00a87f11006 0x92c18382b10416)) (q (w 0xd409087490af6 0xe204bc1211126 0x224c15880150aee 0xc2401a81210e92) (w 0x4843a4857b012e 0x1741844039806a 0xc0406d405d860e 0x7d4595405d80ba))))))) (q (q (q (q (q (q (w 0x17427482450ba6 0x15f43f7405d8476 0x1ff42ac895b012f 0x14ac18540db8aee) (w 0x18e42c241218ff2 0x24bc31282b113ca 0x82c37e87030612 0x14742ac88e30bc6)) (q (w 0x4c413b81208263 0x1ff426688031002 0x48600a87fb0aee 0x1dac51282dd14bd) (w 0x51411080bb0612 0x4843fa80db08ba 0x20043a487fb0a3a 0x54266874b1006))) (q (q (w 0x15ec01a803900ba 0xd401c805d0e92 0x86435b82e88073 0x17618583070442) (w 0xe206dc2dd1249 0xe601c81ed06ca 0x1652090c1ed0615 0x237a098c6071342)) (q (w 0x9cc033818b00ee 0x35c01881ed0472 0x72e2bb874882cf 0x147422583c90569) (w 0x1d2c3fa87290b5e 0x292a0e8c7ff0ff6 0x86418241d582e2 0x7b41b241ef85ba)))) (q (q (q (w 0x7fe143849483eb 0x22c210fcb030649 0x260435a4247940a 0xc1c14380948497) (w 0xe41668309054e 0x71c0b7805a812b 0x271c155804f0aea 0xb3404a823b119e)) (q (w 0xa9c33840958072 0x2542bb82cd0612 0x2bb458b427f8072 0x98457d8203036a) (w 0x9fc2bb823b119e 0x25601c82cd012a 0x2543a481490069 0x13dc39185a28293))) (q (q (w 0x9fe57c860b071a 0x2543a483650069 0xa1c5b283bc8503 0x2543a480350502) (w 0xc2a0a4c0390292 0xf0404b4281843a 0x23b404e40979166 0x25404ec183124e)) (q (w 0x16a04ac0390292 0xc241838671050e 0x310a02dc183059a 0x4e42868b1f002a) (w 0xd40c180d7048e 0x2540ff80390e92 0xe404a857300b6 0xfec28b89208293))))) (q (q (q (q (w 0xd40a480d7077a 0x2542b9805b0e92 0xd604a857b0072 0x182202dc2390cf1) (w 0x6d43964095892e 0x20040e888028293 0x2dcc11e8b0083a3 0x9f43a2424787f6)) (q (w 0x97c39542878f26 0x316212fc2f11026 0x130c12f87b504fa 0x2543b6425f954e) (w 0x203c3c8881b102e 0x2614109429b900a 0x97c35f829b05e2 0x1bc39542138986))) (q (q (w 0x84c0a781510276 0x84e5628aa7021e 0xa6e2618753006a 0xa6c14ec10b1715) (w 0x26214dc03511a6 0x2474136409981fa 0x3192153c239019a 0x1cc2b388b5011e)) (q (w 0x42c13b813f1266 0x2f7215ac2a7019a 0x1d1215ccc1d02a6 0x4ec0878c2902a2) (w 0x23a15cc29d0572 0x1d4c03b8bdd050e 0xa6c15c813b0986 0x44c04c408f806a)))) (q (q (q (w 0xae42618753011e 0x1d4c15a80350536 0xd414d82b90986 0x2545d0876a811f) (w 0x1fb43c687ff03a2 0x1d4c00a88030fee 0x1d2a04ac08f0986 0x540e8c7eb02a2)) (q (w 0xd404780950537 0x98438382ea811f 0x293c54e82ab0372 0x25611d810f0d7e) (w 0x28a40668a1f1481 0xd412f8095158a 0x25604784c30ea6 0x174c59582031519))) (q (q (w 0x8ec2748c4d048a 0x98438385d28407 0x290215ac23b153a 0xad2164c23b118a) (w 0x80c04a42d9821e 0x9f404b4095811e 0x234c3f587fb0e96 0xbd601a8015012f)) (q (w 0x5443c94095812a 0xb2406682d90e2a 0x23c04a829b0572 0x8e4109408f806a) (w 0xd4553844b0062 0x2560478167011e 0x84e11c80d11441 0x8ec10180d71441)))))) (q (q (q (q (q (w 0xbd2047c08f012a 0x23c01a801503a2 0x59412288a0811f 0xa4c35f89b6812b) (w 0x35c06688091582 0x231432a4293818a 0x1bc562829b8472 0x24244b142f5827e)) (q (w 0x2024560880b0c6e 0x31406b80cd0526 0x204c3da825f05ea 0xa4e01a8c29102e) (w 0x4ec395806f1589 0x30a4149814f1446 0x1d320a7c035154e 0x53e01a814f0896))) (q (q (w 0x10ac08783950f79 0xa4e0628ab90c8e 0x4fc4b9810b0131 0x120446f87bb0526) (w 0x23dc3dc8a9f00ea 0x1bec38283c1122e 0x9f412f85e31166 0x1f2401a8aa702a2)) (q (w 0x53c17887c50a3a 0x1d42258aa680eb 0x181423e4075806a 0x9840298a97128a) (w 0x43c54e82ab055e 0xb2401880cd158a 0x23c01a80750476 0xab416a867280eb)))) (q (q (q (w 0x266087864c811f 0x22cc1e0857d0f2d 0xa743a282870cca 0xd403a82b90132) (w 0xd400a809700eb 0x5401a807503a2 0x23c0dc867280eb 0x25e16b88f2811f)) (q (w 0xab4155823902c1 0x42c07e866e829f 0x4344ef895484bf 0xa4e1f985a4850f) (w 0x22840b4816d0529 0x202c0fd880682d3 0xbc43e5416d902a 0x7ee03a80351032))) (q (q (w 0x1cc1c142958132 0x4fc3a9883d00ca 0x59c066884f1266 0x220c14a86750986) (w 0x236a0fdc1fb00ea 0x7ec449429580ee 0x224c08781fb80ea 0x42c33a429d80ea)) (q (w 0x224c0fd8075053a 0x43c33a41fb80ea 0x1afc33a429d8216 0x54c3c0873f07de) (w 0x1d440c81fb0296 0xcbc41d4075806a 0xc6c208834c83f7 0xf9c4fe42b98806))))) (q (q (q (q (w 0x10b40fd888085eb 0xae44f741fb970a 0x53e1d0814e8573 0xc06007837f12c5) (w 0x252181c0b715dd 0x4441434095856a 0x2d42d54287884a 0x54438e42b58166)) (q (w 0x136c00d415382a6 0x205c4058815100e 0xcae1f583de864b 0xaba03ec00b00f9) (w 0x35c4f74337837a 0xa4e2e38292868f 0x16aa1a6c5c315c1 0x258a1a9c23d07f6))) (q (q (w 0x11da1adc00f022e 0x4443c3435f86ee 0xd7e1af8a7e86cb 0x237c11d810f1299) (w 0xdde28688b086d7 0x1d620a3c1470e39 0x53438f437f8286 0x33c5ba43838286)) (q (w 0x51e0a38742819f 0x26c04f81df00c5 0x26e16089e480c7 0x17bc5388a190b45) (w 0x1ca448d87ee813f 0x1ff404d880283bf 0x142c21c43958ed6 0xef60e081608743)))) (q (q (q (w 0x1daa0a3c383028d 0x10e21c1c74b0286 0xd241dfc0250042 0xf2606b88db0872) (w 0xf563aa81430ee9 0x12e21c7c38f1015 0x1cca1ebc3190636 0x54e0a98757029a)) (q (w 0x87a1ecc4d90495 0x2df41a4421f9316 0x35c21c83330792 0xf4e1e984d68693) (w 0xf7e0bc84f30ba5 0x17aa120c3fb0481 0x12b425888350d3e 0x2b845b189ae87c3))) (q (q (w 0xfce2bd874887d7 0x100e2f9857b1671 0xd2421c8b5b1559 0x2bc385434981ae) (w 0xd6621b83590b56 0x1682204c8351435 0xf72207c5eb0a12 0x10d2208c28f143a)) (q (w 0x103e209841f081e 0x10e220dc36d1509 0xf2406b81191592 0x2f4405785aa8233) (w 0xc645b743c9886e 0xcee06c833a883b 0x9842d18267013d 0x251c482852d17e6))))))))) (q (q (q (q (q (q (q (q (w 0x27e2e085eb106a 0xa421d0c0d70741 0x17541498be704aa 0x29c42f589470742) (w 0x168a148c0cf0b82 0xa4413081190baa 0x33e4a385c1019e 0x98462682410b41)) (q (w 0x87c13041198af6 0xc6c18c85a10483 0x90612083c88523 0xb9c149c4511209) (w 0x93c2a285a285cf 0x2aa451e85c913e2 0x2a8431443a185c2 0x4642bd828904c2))) (q (q (w 0x2b9208cc5c115ba 0x106a1e4ca970476 0xf6c36686b509b2 0xb041ca8a790e1a) (w 0x1ff4401876b0fd6 0x35c58443958fde 0x22b411d89cf06ee 0x120400a83950af6)) (q (w 0x7dc10183c886ef 0x541ca837704c2 0x113463a42038902 0xccc10184131302) (w 0xfec5cb4203897a 0x35c09e80a30272 0x28e10185731536 0xdde52089ff0591)))) (q (q (q (w 0xb6409e890102d1 0x28c4e781f701ae 0x7da051c2030ae6 0xbc4045820382ce) (w 0x543f984bd0666 0x172045c0a31016 0xe43e786c103da 0x92a02ec08b002a)) (q (w 0x7da051c4350a22 0xe6045805d0072 0x1f3c02ec5770d81 0xdb403583b08117) (w 0x92e40388150e56 0xb6606b836b12a9 0x114c41a840f0699 0xe4229833318da))) (q (q (w 0x298c5c44039897a 0xf403480a88667 0x41c1d684670c5e 0xf0c26486ad12de) (w 0x13a4122403d86da 0x26aa034c18d1656 0x36452040a991b2 0x4040b042458322)) (q (w 0xd364678b55009e 0x914081836b1355 0x7443fa41038476 0xe562188a0286d7) (w 0x16ea207c90f0fe5 0x1c3420d85f9042a 0x1a94083862513aa 0xdb453c8467057e))))) (q (q (q (q (w 0xbb410f42158ab2 0x22e215fc4ad0962 0x23dc36f870d0bb2 0xf042ac86d50d9a) (w 0x10841ec841a8843 0x8541ed82bf0fea 0x1ff440187eb1002 0x13ec24087f90fde)) (q (w 0x10e406b88ac842b 0x13cc1768aad0672 0x15ec45642bf8af6 0x2a5c33f834c87b3) (w 0xafc1ec8421848a 0x10e60808164857f 0xb4c15783790275 0x28c2cf8a350256))) (q (q (w 0x5401c82150af6 0x28c20c84628147 0xe410a82bf07ae 0x1afc3a240a3802a) (w 0x28c21088ac857f 0xe400a82150af6 0x14b419c84028147 0x87c41a8599155a)) (q (w 0x12b4258845307c2 0x2ccc17e89f6842b 0x1b5436688f70dbe 0x267c4f2421f8782) (w 0x4040b082a885fb 0xcce531833311b2 0x8441e0821f0ac5 0x1fac3fa87490836)))) (q (q (q (w 0x8463f787fd1006 0x4b60b281050259 0x40609681011775 0x402082c1050871) (w 0x13cc22783a516ae 0x13641088a45073e 0xe405182150af6 0x28d2080c481002a)) (q (w 0x136410881010b3e 0xe405182150af6 0x1ee2080c481002a 0x9ba096c80705e2) (w 0x87e11d86ef0312 0xb4c167838d115a 0x85426c82110202 0x28c24080150072))) (q (q (w 0x74453441018af6 0x1fac3fa87490ab2 0x8463f787fd1006 0xce6240821511e6) (w 0x22b40548b450021 0x1462008c2d3046e 0xd0c00689650a5e 0x4ac16980110012)) (q (w 0x84411b83210672 0x29d2008c481042a 0x22b4169c23b072a 0x260425c82110022) (w 0x28c10a857b0202 0x4601c80150902 0x1fcc12180690205 0x1ef41c78a6880d3)))))) (q (q (q (q (q (w 0x1a410a88530af6 0x2184405885b0ab2 0x5424080111062 0x1f543a440118072) (w 0x15ec051c1f700d3 0x7da080c011006a 0x25bc0ce4103806a 0x27dc52f86df1512)) (q (w 0xc24183820b0352 0x6763f783c112f6 0x158c52f8b2117d1 0x25ec0ce82b105ba) (w 0xdb41e0857b003e 0x1fbc3fe88030fea 0x103c10a8481121e 0xe400a80110202))) (q (q (w 0xeec17684d68023 0x189445c85850fea 0x156428e84670d4a 0x200c40087fb06da) (w 0x12043fc87ef0ffa 0x19fc54b81f68203 0xf6c08088f304c2 0x4413089810d6a)) (q (w 0x8aa080c039002a 0x2a5c121419d81fa 0x98408188f30cfe 0xe400a81010fe6) (w 0x99c5f941018022 0x168c2f785eb0baa 0x41c38685f90b5a 0xd641ed83fb08ce)))) (q (q (q (w 0x40e2408453155a 0x31140e8803d17b9 0x1fb43c6811b0902 0x1fac10888d506a6) (w 0x1fd43f787fd0902 0xc2c10e8a5e807b 0x7b4360897b03de 0x23b452f411b8f9e)) (q (w 0x2bc400e874903de 0x1fd401e811b0512 0x200c1b685590206 0x9843fc87ef0ffa) (w 0x1ec1028b10807b 0x15fc07e8baf0c9a 0x440808015007a 0x6f40b0403d8072))) (q (q (w 0xd340958103855e 0xc2208dc23b13e6 0x846165833306ea 0x84412183530235) (w 0x1fcc11b88570072 0x9840808015007a 0x46008857f0022 0x406469803d8aee)) (q (w 0x1d2400a80350f4d 0x2b5208dc03d0202 0x22b2108c4130832 0x289c51d422b807a) (w 0xb2c1e98309060e 0x46c1768aad0456 0x1f0a11bc039007a 0xf411b87df05ee))))) (q (q (q (q (w 0xcec0828094846f 0xf241768aad16e6 0x8dc11d857307be 0x46c0088039095a) (w 0xefc0ce4095807a 0xb3c2a785d2820b 0x2b0a0cec2ab055e 0x6742cf8555020a)) (q (w 0x84407e846315aa 0x84425c83a3072e 0x15cc1eb811b0072 0xdda04ac0950022) (w 0x107c464410588c6 0x54045411b8826 0xaba0cec0110117 0x20421a81c10b3a))) (q (q (w 0xf4c09c802106aa 0x3f45d783eb135e 0x114c41a8aad042a 0x4404a819d007a) (w 0x20d41a4403d8072 0xf45b98039042a 0x582040c09508a6 0xd340958a4f153a)) (q (w 0xf45b9833b0102 0xe42298835155a 0x102201ec0950022 0x672040cad50b32) (w 0x67601c822b121e 0x234a10ac41f0811 0xef42aa422b8aee 0xddc0408b7301b2)))) (q (q (q (w 0x233c0958a4e8103 0xe404082d30a9e 0x15dc1cb83a307ae 0x15cc0ce811b0972) (w 0xe60088095007a 0x740e540818202 0x67404080390fea 0x460088015007a)) (q (w 0x763de82f11015 0x1474303820b0241 0xeb201cc57b0ff6 0x1ca43a4806b0a46) (w 0x46401c8800807b 0x2a6c1e98729007a 0x119c35286250d0e 0x9043fe83db06da))) (q (q (w 0x12ac25787f30902 0x1743fc8293120a 0x543e787ef0022 0xf60a2874a8073) (w 0x1763e7857b0d81 0x41c3568afd0dc9 0x84445e83db08ce 0x1ff41b6848100ba)) (q (w 0x543fa87ef0fe6 0x2aa202ec039083a 0x2a6c02e808183da 0x464360405d8022) (w 0x1f3c54d805d0022 0x6b4050405d802a 0x2c7c16d8a5f0616 0x2561058be90612))))))) (q (q (q (q (q (q (w 0x147404a803d155d 0x12ec3a4839d074a 0x1fbc24082110aee 0x1dac20e87f51002) (w 0x5400885730ff6 0xf654d803900ba 0x2a6c01e83a100b9 0x2f4093403d8022)) (q (w 0x1b6c309864501e6 0x74c44b817f0db2 0x146c557895b0a02 0x3c40cc828f0f12) (w 0x2b5c0a286431146 0xe1c35c86ad0562 0x113c2628be70e96 0x1dac204843d0832))) (q (q (w 0x1fe42fb8481083a 0x1fb43fb87f30f1a 0xf043fd84d90b82 0xa3413f40958fea) (w 0x12d41708a6f145a 0x11bc4d98a9b012a 0x17429b803d0b82 0x1fe43f787cf0072)) (q (w 0xe60fb8011002a 0x27a01ec37f0ef1 0x6a4506405d88a6 0x27e1c68b3e812b) (w 0x1fec28e83d303bd 0x189417887490af6 0xa441ed84670d4a 0x1ff440087eb06da)))) (q (q (q (w 0x15ec46b40a18fde 0x234c076829481e3 0x11fc37d81070c5e 0x9f405085ad01e2) (w 0x1ff440087eb0e96 0xcec5b9878f0fde 0x1fe424082e7120a 0xc9c1ed84a48143)) (q (w 0x2b4444d84670832 0x2ccc356896f020e 0x52c3f7836d0902 0x28420e87eb0fea) (w 0x1fcc01c80110ed6 0x1fea050c0150ffa 0x9f445982f107e6 0x20041e0874b03a2))) (q (q (w 0x28425987f50fd6 0x28600880150fde 0x2d54467833b1331 0x13e433f89050526) (w 0x119a078c353152e 0xb62080c36d0dfe 0x984149824516e6 0xe400880f109e6)) (q (w 0x23c431041198142 0x2d5402788ce8243 0x28412282d8809f 0x13c0b4412b8072) (w 0x15fc54b89f30cfe 0x28411d812b04c2 0xe408c82470072 0xb6208cc22b0143))))) (q (q (q (q (w 0x24141498b730676 0x46400880f109e6 0x35c08240f18072 0x4ae16a8b50820b) (w 0x10742b985770209 0x464050811b01e2 0x3f45aa40a18072 0xe408c80a105ae)) (q (w 0x28601c80350022 0xf6c5d8843d019d 0x52c28182610b42 0x1704240876b083a) (w 0x1fcc3fe836d0fd6 0x28402e87f50fde 0x259a02ec0150022 0x14b45f9826104ce))) (q (q (w 0x12d422789470bd6 0x170401c805d096e 0x543fc80110142 0x87c1c6405d8456) (w 0x59402782d105aa 0x23241fd8c07048a 0x10c413840cf8b82 0x98409586ef128e)) (q (w 0x301c11d88c9019e 0x15dc13040cf8b82 0x1d24314857b1542 0x70c14987f50052) (w 0x33c3fc805d0512 0x4401c80a10b82 0x8d40994011802a 0xb3414687a88073)))) (q (q (q (w 0x24fc0a4405d8b7e 0xb342fa805d051a 0x8403e405d8b7e 0xa143af85ee8043) (w 0x286166815e80fb 0x14bc5a28a650a31 0x3c610b873c819f 0x1f22082c1090b0d)) (q (w 0x7dc3ff410985ee 0x43c5524119802a 0x5161e085648237 0x5b4076836d0735) (w 0xcbc21786950d42 0x52629b83a908ca 0x24f4343824b05f1 0x2ed406584470d4a))) (q (q (w 0x4fc076874d02da 0x3142328805101e 0x1d34072808c82d3 0x47c21e84d10776) (w 0x24540b68429023a 0x1a0c34286350d42 0x5a403283b10d16 0x12041d4848b090e)) (q (w 0x1db2046c4650106 0x543f5808d0926 0x263c192408d818a 0xab440c86cf0362) (w 0xb5c07e84430d06 0x206c3b685a90dba 0x203424184850786 0xea400a87eb011a)))))) (q (q (q (q (q (w 0xcbc232853706da 0x30a2046c4810292 0x23439581390912 0x52406280150fd6) (w 0x1944fd8148811b 0xcbc1b6808d0326 0x64c04483aa811b 0x31c06e8919024a)) (q (w 0x190c3438915085e 0x11a435486a50d46 0x242044c4470882 0xeac559868b0c6a) (w 0x15dc1dd87b5093a 0x394070891909a2 0x1e4440780c70192 0x110421e80830752))) (q (q (w 0x246222880d088e 0x205403585770f69 0x160c40d40c986da 0x233c2e080ed0562) (w 0x283c2f5823b149e 0x16242c585570a36 0xb0c341896f0dbe 0x112440c849d078a)) (q (w 0x15cc40987b50106 0x10f42bb88ad0e9a 0x16c606843681c3 0x16e00880d703da) (w 0x9d403e8adb0e45 0x7cc2c5817d0a36 0x1a2c4b786570dbe 0x150424e83c50586)))) (q (q (q (w 0x6c40e081bb1032 0x16c40480e10892 0x22b42b988130e9a 0x119440885770f6a) (w 0x10f404183a90902 0xdb440a83670192 0x201c24e813080b7 0x15d428d85ad0e56)) (q (w 0x20642f985ef147e 0x8b43a6843d0892 0x46c2bb87b504ce 0x2024180880b07ce) (w 0x30a454e881701ae 0x1f606680d30f26 0x15cc40382c51025 0x31451f872b0aea))) (q (q (w 0x1ed461480d71012 0x33406987930aee 0x1d94510407d80fa 0xf9c0448baa8107) (w 0x2b611c80ac8113 0x32608a80b11335 0x16aa070c48d0ac5 0x23419640e589d2)) (q (w 0x2baa08ec80707ce 0x128c175411f9182 0x4c65e48208824b 0x22b4409857d0239) (w 0x205c456857b1016 0x6fc2be80c88293 0x3c0728149055e 0x22b405880af0216))))) (q (q (q (q (w 0x32600a87eb019a 0x1faa072c45f0e1d 0x119a0a4c01503ee 0x10ba0b4c6950d42) (w 0x121c2458647080e 0x1db448a86df0332 0x23ac342896f011e 0x304c08083ad1036)) (q (w 0xdb41f3849d078a 0x2e943da872b1016 0x19403b895100de 0x1e4c06284251022) (w 0x1f440a874d0192 0x30a45278817055a 0x543f5814901a6 0x5240698c290276))) (q (q (w 0x1e4c4e580150fd6 0x3240a480d31852 0x14d203ec0150fd6 0x6340c4833103b2) (w 0x3265208a4f16aa 0x44c0a4c07d0271 0x5b640580150fd6 0x5fe2a3891f169d)) (q (w 0x1fac09c8b951851 0x4744094199802a 0x24341d4811d82da 0x4f20cec1eb0af6) (w 0x30a409c41ad80fa 0x74600a87eb0397 0x5fc48a8091085d 0x1d3416183c50d0a)))) (q (q (q (w 0x20540e880710e56 0x8e44a88c2b011a 0x204c0d680650106 0x1f421280150fd6) (w 0x674456816d07ce 0xf14608858a811b 0x1cac24e836d0a36 0x9403889510a32)) (q (w 0x96032800b0046 0x72a048c189019d 0x1ed42b98815004a 0x1f400a87eb02da) (w 0x674046857309be 0x9603e813d0b1a 0x8ec041818f0191 0x543f588ad1482))) (q (q (w 0x264a046c07d035a 0x1f40fb8a410316 0x1fac0128817011a 0x29040fb40c9802a) (w 0x30740858b770402 0x1f400a87eb0192 0x960128817011a 0x4e452080231851)) (q (w 0x543f581f7027a 0x1274303402380fa 0x14642bd851b0f6a 0x50426c8089064e) (w 0x9d4116874d0b2e 0x1f43c8880f031e 0x1bc43528625002e 0x205c1f384690d46)))))))) (q (q (q (q (q (w 0x120461481f701da 0x52407e876d004a 0x543f5802302da 0x16c1d840898e56) (w 0x30ac5a787b51566 0x1cac0448813023a 0x1a1c21280150fd6 0x11a435189150d4a)) (q (w 0x3b4011881707ce 0x5b401284810292 0x1f40fb81990752 0x201a011c0150fd6) (w 0x52461480231386 0x8e00a87eb00fa 0x960e782490365 0x202402dc1f503ed))) (q (q (w 0x8e00a87eb0046 0xe0203ec3e708d9 0x15f41144089872e 0x32661787a8811b) (w 0x5260e3805306b5 0x13520b6c1131355 0xf4c5a6418f87a2 0x165450384688333)) (q (w 0x7120cec22d01da 0x43c04741498292 0x6b61f3842e811f 0x6ce00580d31615) (w 0x15b20e2c48d0b05 0xfb42f941c785aa 0x9545d341cb84e6 0x74614685c4839f)))) (q (q (q (w 0x3220e9c2cd0611 0x77e0eb81e116f6 0x248a0f9c3c10995 0x1184396421183ee) (w 0x6d461a82530c92 0x11c405a83fe843f 0x7dc3e742298826 0x6a4565422b802a)) (q (w 0x2e120d4c309060e 0x8de22284cb125a 0x90636e89710989 0x5a2121c3fd0c91) (w 0xc2a0b4cb8707ce 0x57e1448b7102be 0xc3c189853d1051 0x91e6088588848b))) (q (q (w 0x3c08a8a2f1335 0x92e0e08c0a822b 0x14cc18d83610a99 0x15ec118823b0dd2) (w 0xcbc0d6427f84ce 0x24140e385ca835b 0x2704297852d001a 0x71e25781c68523)) (q (w 0x216a149c0d3008d 0x1ef214ac85d180a 0x1eec3e387c5010e 0xbc401142c38f92) (w 0x2a9c55d8417058b 0xb3e49b82928597 0x99c1188a570e45 0x15fa169c293021e))))) (q (q (q (q (w 0x43c0af82cd139a 0xa4c00482d30122 0x24606b823b09be 0x1efc1e08151046d) (w 0x1f243dd87bd0f6a 0x31416287b90e8e 0x8ec167809101ae 0x8de149810f0c9a)) (q (w 0xc8c27a845b0be1 0x99c11b831d09f2 0x27a448d423781ae 0x20dc39c8b8505a7) (w 0xb5e409888110b2 0x246c27f84db0e75 0x1a6408e86251182 0x20e208ec0e7065e))) (q (q (w 0x21e08e8831010e 0x205c39e82d303f5 0xb5c043883b10ba 0x16541f38294810f) (w 0x2704326857e823b 0x9fa0e5c10f0396 0x6f410481ab011e 0x99c4c8829304d6)) (q (w 0x72c2f281968357 0xa4c06b82cf046e 0x65e11d826704d6 0x10f404382c50585) (w 0x72c28d81970bde 0x2644048826b01ae 0xb3c149810f147e 0x8b411d80c504ce)))) (q (q (q (w 0x205c17887c8810f 0x1d9c1e280e0832f 0x1c943e387bd0f9a 0xac40968899058a) (w 0x1c8c0dc8587055a 0x21c067857b011e 0x43c51f84df0012 0x35c16789910122)) (q (w 0x8c4133826b0526 0x6ac3dd40878476 0x25bc1d6806500d6 0xdb448d83c50dbe) (w 0x202441788410e5e 0x72c28d80871096 0xb3c51f89910122 0x35c13582670476))) (q (q (w 0x1652035c293021e 0x18944da858b0ed2 0xcbc21786990d2a 0x1c941e285730f8a) (w 0x28fc3dc83e71132 0x1f243dd87bd0aea 0x57a043c2c5021e 0x7042bb8087161a)) (q (w 0x31411d822d00d6 0xa4c08780d704ce 0x1ac5d2813a80d7 0x8e411d80d7021e) (w 0x6e40f4406b8526 0x68c04a8ba8810f 0x33e1e283ae8123 0x3860d289a70e59))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1338782651207984607975840436797446),(6,1026919682631073927),(8,1094496220117393614),(9,1026919682631073939),(10,59),(13,13355924648408021327914),(14,119859653754970),(15,1135030264353112110),(16,1089990971020664967),(17,1572928),(18,2373311824781095194888908734529546),(19,68915671629080378624761991),(20,106115153797167),(21,69521167673662056447795350),(22,891813343278465159),(24,14429905074),(25,100067302817846),(26,16644579511),(27,109963579097225),(28,73449032767664997121982584),(29,101717107957914),(30,125904550895649),(35,842273747645841542),(39,1094478076094898315),(42,1053959968669909081),(44,10334953487),(45,1761467),(46,626472924439766858985140256943),(47,1094475876802994314),(49,62871669594184056575180936),(51,828762948495360138),(52,12483739822),(53,1121499123834839191),(58,1117019163707097185),(60,8929287092249566265450),(62,12765664862997775466522),(64,139102650900637),(65,8486326530506415587471),(66,1099011915244781735),(67,71333560175304735051579531),(68,995415378242396298),(69,15772106934),(70,113812339826832),(71,9335079424828693086347),(72,5132066193383534382035100669190313),(73,2028374673607142817089751238328326),(74,9335174031210347634857),(75,16980074653),(76,12550791307),(77,14020088504802727174173),(78,1139516821080563887),(79,76473745663674068514472104),(80,9187347847351838892209),(81,1491118),(84,73450877460084016599351430),(85,990908476791406732),(86,842273747041968275),(93,106115154387089),(96,76472970675220451356410024),(100,8929070911222122463402),(103,1504245710948802574),(106,1139516820879220912),(109,106114617548957),(111,133602676686913),(112,68915671633577930871070874),(113,69823878640316744065187990),(114,74962145586225525290541256),(115,846820508149126327687409426454),(119,673463562802440916150167601159),(120,1089950282311802929),(123,73148092724462484783751307),(127,465521978879489530049099808910),(128,32342160285473544417697806),(129,6899884020518647644294),(130,68916852234211894783967389),(131,3383643),(132,133052584837175),(138,8634062628076712738963),(140,16241836146),(141,129205167079563),(142,7505090787060335931266263843266610),(143,1914096368998957126),(144,74962366798520776748540039),(145,8412544060559849750675),(146,623989790031632255904053100716),(148,40213893525859272070707472436092682254),(149,9335147005211651268781),(151,100615649910926),(152,5111642646223656232253289531670670),(153,6789212565475876470904),(154,16241868914),(162,3579064710502268796942),(163,85771571175457),(164,73148646149317538956542123),(167,6936818045462168944774),(169,123154966519841),(170,80273610948643),(173,11289668611578937106450),(175,1135044008248565943),(176,94018043199622),(177,98416089710726),(178,124804368777350),(179,118210050842799),(180,34760011924706101771714630),(181,95117554827398),(182,8634062617630748295306),(189,11745280145),(191,284757342233196325944519417870),(192,10846928735012546469894),(193,139101174423733),(199,1026944424864284817),(201,27808651527896491276943374),(202,1089970077414260850),(203,133053793288306),(204,1139536065151565969),(206,54105149440898290397438034),(207,103366643605651),(212,1026926830530494635),(214,103367400792108542871592982),(217,1089973376687325319),(219,134704335896755),(225,1121530462130938039),(226,1032515441575152628214060523546),(227,1139534414541709485),(228,8633923006042299809964),(231,136904768463029),(232,1121529913448865973),(233,139101174456496),(234,8929061902373466005673),(239,626472922447491476327232839853),(243,120409141239978),(246,1761465),(247,869295894897729693),(248,8043618171438351753274),(249,1585320401054588960),(250,1761463),(251,1532086),(255,8929264569304701395113),(257,14429937839),(262,12349530262),(263,8301971678660090011788),(264,14362787926),(265,69521167570066619963170950),(266,9187514498132184047816),(269,7084252339176946802713),(271,42041744289246902463391488030109196459),(276,121510397894811),(277,1490998),(279,562165413741641321675455296180960576946210),(288,2170472872558667260139255592779855),(289,76473708765685620539859116),(290,199027308986435),(291,3984857051327128535054),(293,129205234262155),(294,1040449725516931207),(300,1139540462862344379),(303,842258351731556380),(304,15705358563),(305,105565331259408),(317,13651113095330339184727),(320,106115221545129),(323,986406528176316550),(328,2821383229065470610452052752308756580215865479),(332,936828446616674440),(333,69520134534379144305860742),(334,1116995522328051832),(337,128657558978707),(339,842274297670394003),(345,8486340029205837258813),(346,133605830647955),(347,101167351947411),(348,599232500292500697545736077446),(351,707145415577878552),(354,1572911),(356,73450729886136376067539078),(357,1008923977161490521),(369,1139514620849135674),(370,1139540461855793340),(377,599232499111769452597506064552),(378,111829881547431942942285874),(382,1634875391393628220),(384,73148683042805687247913099),(385,116010826260627),(395,14499591248083033849922),(405,19109680895795185690677187267669344262),(410,76171514204247570341306537),(411,842270998598467723),(416,968389382498336903),(419,8486470663288825241734),(423,99517682008208),(427,188030850195478),(429,8929210537655118815371),(431,8634067138824709456011),(434,120960977576075),(437,1008911882129981473),(441,12175328519691929477130),(445,76473560948512811589664939),(449,837755296960430113),(450,284755528844466903997535723546),(453,1504253408134668358),(454,124806650757288),(457,126941195970631135958482956),(460,76473745663674071132086487),(467,1135030815786868892),(473,12282085511),(474,101167351849095),(475,73148720008353628869181578),(476,8412557571359201657000),(483,1026919682631073959),(485,1139547610225057999),(486,8412526040113757872262),(487,1013423729169449105),(488,1026944424327389329),(489,123709555286161),(490,981870486714064929),(492,15503720630),(494,136902151110825),(497,15100223569),(498,869297544769167533),(500,1089984369185931345),(503,12282208403),(508,986406528444915883),(510,139103925903541),(512,599233709255209296722970951818),(516,1121530463070650568),(518,864791196094267560),(520,136903694753961),(525,13356005718149586182223),(529,1139534415481471184),(536,119861331779735),(537,1067450430144184464),(543,9187577528183787217063),(558,837748702038147105),(567,9335174031210683580598),(570,837769598330044584),(572,133602945056915),(584,15033909344),(585,12550643862),(588,136902151168176),(595,127005942538378),(608,1121530463070388391),(614,1117010367815032890),(622,103366643761299),(624,869296994879168658),(626,1117027414004367540),(627,16242229475),(628,1859759),(630,564568667813847565138505597096),(631,8929066404873044705419),(638,599234314308432927697543848106),(641,15503720634),(655,76171514204267911373553831),(660,101167352135827),(664,626472924476808986263375249577),(665,128108541313192),(666,864790096179986600),(672,100616790794378),(675,12322888959833724805134),(680,6494042135150420148363),(681,1094495120471548039),(689,4612167954170420625456),(695,130307833036972),(724,26599578134329822517215302),(735,1139516821147680944),(742,76473745605103084304244904),(744,1135043461982617785),(762,9335174003719671251113),(771,1657381842778980369),(775,284758551601733291994249576486),(778,6863017558368784269427),(779,14499438098204019736582),(780,13208332681419566997542),(782,128108541313191),(783,15089733908562725388294),(784,1094477526137757831),(785,11745280135),(786,3481969),(788,9187577528183787217046),(789,14499591230488700059682),(790,3318031),(791,12765628834750780792858),(792,36573806468986317968965654),(793,35063091988392191936053318),(794,3547409),(795,31133418919791602167971862),(796,15100256337),(798,3547417),(801,3547421),(804,76473708765685620539818156),(806,11745312907),(810,842273746773524627),(813,3219763),(815,37782879880563536007921681),(816,14020088512500852293692),(817,80273610948675),(818,1035908187906162790),(820,3547457),(821,1089951383434608754),(823,702641815480746012),(826,1116972981198831736),(827,1053922586415644778),(830,136355885244595),(832,118209178165313),(835,3481935),(836,3514703),(838,1040432681274720431),(840,130307833077937),(841,95667175825457),(843,4612208495363159982128),(845,113809252540462),(847,9187528014429429596364),(848,3416411),(851,12359611296350285987872),(853,15237528568874922598422),(862,810743601982406702),(864,12483674167),(866,2941263),(867,1117027414004408500),(870,3383659),(871,3416427),(873,32342381650910976496189482),(875,1121502422369714342),(883,34760011924705551143452694),(887,1121521114201645228),(888,3449203),(896,1139513522210095258),(904,1490968),(906,100615448510488),(913,1026919683100868776),(918,1026919682631098536),(930,80273610948632),(932,12483674158),(964,1139547611231748280),(967,837749804301860922),(970,990912328303599755),(971,927821796849270862),(972,963869287847886934),(974,981864992377716826),(975,1008886590141939808),(977,869295894830579856),(980,8929070911221921120426),(981,8486331036855090684078),(1003,284758551601751309691831050266),(1008,1035926881885814886),(1011,8966144560948835467414),(1050,16711983320),(1055,106115489980561),(1101,1504255607157899334),(1102,196819561537603),(1103,125359158403281),(1105,3383655),(1107,3449209),(1110,12886393006),(1111,13825917006),(1117,36573843430029008950460454),(1120,3481959),(1121,2332742054721546701969483549163546),(1123,1139544861848600780),(1124,1099011913835569335),(1127,1094478076094898346),(1128,842274297670393994),(1129,12886425774),(1130,12483739713),(1131,12483674177),(1133,118209782169742),(1134,124806113878154),(1139,139104596893867),(1143,963850593868234838),(1144,136352328261805),(1148,1589821252104241226),(1151,9298028310144627409052),(1154,1139536065151606984),(1160,6899870507521614725254),(1161,16980418780),(1162,3449175),(1163,3383639),(1164,2028466290842674116885172300431366),(1165,1657381842779119633),(1168,12282282131),(1169,14362820694),(1171,139101174358189),(1172,1040432131183337622),(1173,9039773892012980691111),(1174,2892119),(1175,3416445),(1176,119859251167322),(1178,13892796555),(1183,16980418748),(1184,1053965472469172313),(1186,8966135553199758000274),(1187,1139547611231617208),(1189,133606032556210),(1191,120409073827982),(1195,102814740168794),(1196,102816082477195),(1198,1139516820946280621),(1199,3514715),(1200,255044967790932805512935505942),(1205,1121529912375124149),(1207,3383631),(1210,2842967),(1213,136902151151773),(1214,990912328639307915),(1215,1134992872366907451),(1218,9297942725251046023214),(1219,1612355193964904486),(1220,783706608773414958),(1222,1035923583082487942),(1223,1139547611231649980),(1224,16711983288),(1227,102815545647238),(1229,8634062630277010899082),(1230,136904567423190),(1233,136902151209141),(1235,102816753819802),(1237,8633918497494601515146),(1238,3122240455364105195389349438561857214248787978),(1241,9335174031210683621558),(1242,3416435),(1244,14698127502),(1245,1121531012490952889),(1248,1089998668676251814),(1250,14020088509751603503133),(1253,11476877451),(1257,134706416558269),(1258,3481963),(1259,76473708765686722736128212),(1260,120409074057386),(1263,100615448510550),(1265,1139544860908855483),(1266,1711436585058926652),(1267,11208343687),(1269,76171514204267911373545639),(1272,139104060121269),(1274,1094495120404332698),(1275,1657393389530382384),(1276,3449191),(1283,3039579),(1284,1026944424662982860),(1285,1121521666642092236),(1286,9335174031210347692209),(1287,1090000867967975594),(1288,990912328639283375),(1291,113643639274792352479641625),(1296,8486326530506415587462),(1300,133603012305043),(1301,7674746360701251584139),(1304,284757342233196325944452268058),(1305,1163291),(1307,1139544311555612853),(1308,103916131229862),(1310,1116998823077920948),(1311,10335953035),(1312,1094477526070509718),(1313,1508774601827303498),(1316,4828247463051697865716831886419456869456289802),(1319,1094477526070542490),(1321,37782879880570134352855066),(1324,1121521666642116812),(1325,12953518253),(1327,837768498281513018),(1328,1139547611231781084),(1333,76169411027718040785748122),(1334,1228815),(1336,136905573990569),(1337,1099011912292032595),(1338,1094498968359362743),(1339,188022327369750),(1340,37782879880570134554337340),(1342,120956816359563),(1344,124806851911818),(1345,120409141239986),(1346,1630371791766306890),(1347,29319698144468883111936022),(1349,128106058154153),(1350,134702725243050),(1353,8633945524040772264110),(1355,1099011914909311159),(1356,29319698112943136233275424),(1357,12886425782),(1360,76473745663672971553079447),(1361,1035925232752582790),(1363,12886327320),(1365,487301465229079083184048208329127470645254),(1366,1026944424931295389),(1368,123709823844433),(1370,15975173134797358104608),(1371,1139536614840287388),(1372,824254399454986286),(1373,123158188638304),(1374,13624361099),(1375,3514711),(1378,864786795765776518),(1381,1026919682966642856),(1385,1504280895925338182),(1388,837769597994287247),(1391,1711436585663029340),(1393,1121520017039089872),(1395,8486331036855090659496),(1397,1612355193965133894),(1402,8929206035155875692742),(1403,8633859902864313901102),(1411,1139547609419407541),(1413,8929061901822569136274),(1414,1139516821147566234),(1415,8929066404872709161106),(1418,1058449279075721355),(1422,12618036865563303231567),(1423,139101174341777),(1426,8929264583050610270409),(1428,599233709292125307270466224332),(1429,1094477526137757862),(1430,76471531802160004332847150),(1432,1121502422705299632),(1437,8929075414271926919334),(1440,1135041812513849533),(1443,123709353738286),(1447,103367400792108542938767439),(1449,139104597278893),(1450,1094478076094898330),(1452,73450729886136926427529384),(1453,123709555286215),(1461,626472622208501129055070486728),(1464,136902151209143),(1469,1139547611231781052),(1471,963872581348958266),(1475,12618090910408166268998),(1477,12282183827),(1478,27808651550416138681237526),(1479,113809521000494),(1480,1139547610225058000),(1481,1040432681274458250),(1482,12282110087),(1492,8929061902373466046630),(1493,34760011924706101771681818),(1495,12550643854),(1496,29319845736440270149992480),(1499,1094478076094881962),(1502,106115221594269),(1504,36573806468976971180458009),(1505,139102986313901),(1507,9298023808193931870364),(1509,6899906535768877908119),(1512,8966135548799832473746),(1514,1094498968963571890),(1515,73450582456316567458594962),(1518,96217066496016),(1525,1094503367748239538),(1526,15369437304),(1528,1058470170803388525),(1532,1139547611231699154),(1536,101167352037514),(1537,12349530259),(1545,37782879876059935574990862),(1547,9335169527061367193780),(1550,864787345521631296),(1552,99517547561103),(1559,102816753819818),(1560,76473487157030168680571050),(1562,1139544861848338604),(1565,833262149740863630),(1567,1008891537675518010),(1590,9298172442927037055132)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1871702 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22ba096c2210615 0x1eca0d5c57d04ba 0x97417b81ab03ee 0x2ae45c741ab802a) (w 0x1ecc3d8810f0216 0x1a6c09d41cb802a 0x72c09c87b1019a 0x1e3a0e5c1ab0f72)) (q (w 0xed40248b710542 0x4f414482b7002a 0x12601a828904e2 0x26341a7850f079d) (w 0x23fc0b88a39039e 0x1e3c1e580fb00a2 0x2dc418580a10fde 0xadc02480d3187e))) (q (q (w 0xa242eb8bed002a 0x24d43c74049806a 0xb340af40518fde 0x33402880a196e2) (w 0x12401a801501a6 0xb1401480490272 0x1260d581cb0456 0xce02481ab0065)) (q (w 0x1e5a028c57d0091 0x57e03d82070caa 0x12400a87ef027a 0x1244ac80510066) (w 0x6ae00a80510fde 0x1e5c00a80990fdd 0xcc0d580d3019a 0xf32019c0510092)))) (q (q (q (w 0x12605d830b03ba 0x88c5b880391675 0xa242eb830b044a 0x60c09940518dae) (w 0x2dc204cc0bb163e 0xa244c881830092 0xb7c1118b308093 0x1b5c1b0861c8177)) (q (w 0x60e11a896b03a2 0x6ae1418a39060d 0xa0c54985730f55 0x9ca0e8c0d50462) (w 0xa2436b81fb80d6 0xfec068843a840f 0x7640cf40d1867e 0xe344a54223815a))) (q (q (w 0x293c0ec80e1044b 0x8ae12a81a50476 0x67e467819f02c1 0x2c411188dd14e9) (w 0x2d52007c00f015a 0x8ec13882750456 0x13a428982c8815b 0x3c13a80ad056a)) (q (w 0x30c2007c23b0016 0x19f4157422382ea 0x11f43ca8053118e 0x8ae08b84a108f6) (w 0x4fa0fdc1fb04dd 0x44c03d823581a6 0x61c14581fa846f 0x896112872c84ff))))) (q (q (q (q (w 0x1d2212fc10f04bd 0x2c1094283965a 0xa4e24f83648427 0xca0cfc04f033d) (w 0x2c14d41938326 0xa6e4be835e852b 0x142150c1130601 0x304c01940518142)) (q (w 0xb0e4b08032856f 0xca164c6310065 0x7740ef42cf8c6e 0xb4e461803283bf) (w 0x57a16bc3110655 0x6fc10f415f8afa 0x1d62eb8074843f 0x1732024c04900a1))) (q (q (w 0x45c07b4051850a 0x57e03b815e81ef 0x169216cc52f04c1 0xb3415589e30452) (w 0xb54168838c85bb 0x45e08b833685a3 0x306166893f0181 0x5c401a82890121)) (q (w 0x14bc3c481fe8123 0x9ba0ffc0350512 0x175c5f68133078e 0x242099c0350512) (w 0x10cc5bd409183fe 0x257405d8ba9060a 0xa240ba816f05be 0x14205dc035040e)))) (q (q (q (w 0xb9e01a81710af6 0x13b450583a51455 0x175c5f6818f094e 0x70c22b81cf06c2) (w 0xc2c0ee813304b6 0x1e8c01a8b710512 0x6ac12d84c1087e 0xa2418581dd0266)) (q (w 0x17a0e1c03516e2 0x2ab401a828914fa 0x116447f85d717da 0x115c0b880af0186) (w 0x68c13983350dae 0x70c20882890616 0xd202fc0350142 0x257417940c38932))) (q (q (w 0x283404880510266 0x30c05080350512 0xd2028c03500be 0x1243d141c38142) (w 0x14401a82890322 0x12602f81c30122 0x1b5c05d8099044d 0xd414485d70092)) (q (w 0x12602f81c30122 0x1244ae82e70265 0xd414481c30122 0x7fc099404980be) (w 0x2cc406a85bf05be 0xa2402f80510092 0xa42484049806a 0x12404e874900a3)))))) (q (q (q (q (q (w 0x175c5f6808e80bf 0x30c14481fb0346 0x2622048c05f006a 0x644048879f0052) (w 0x7f40e88acb09ba 0x68c2eb8bed0092 0x30c01a828903f6 0x222048c05f059a)) (q (w 0x15fc507824b08e6 0x233c0f082590122 0x7445658133161a 0x7ec16681a303fa) (w 0xcc1d480c300be 0xd414485d717da 0x147c5ac849080bf 0x7c014817502de))) (q (q (w 0xd4144804900be 0x2b9c01c89ea8123 0x17c01a82890bae 0x147c514879e8073) (w 0x24401c8171030e 0x7c01480350512 0xa24600804900be 0xa246004039806a)) (q (w 0x296c0094091806a 0xa242eb8bed0466 0x6443cf8529006a 0xa401c80910312) (w 0x12401a8289003e 0xf9447f401380be 0xa240c1813303de 0x2440c2805f006a)))) (q (q (q (w 0x1302014c0130af6 0x15ec014851f1256 0xa2402f80910026 0x14400f4013806a) (w 0x12407d864d003f 0x2a8a014c01300be 0xba201cc00903fa 0x77401c81ab0052)) (q (w 0xa240508b710616 0x4e009805f006a 0x81c02f8049003d 0xa6009857b006a) (w 0x4c014818d003d 0x4e0e1805f0092 0x7e3a5827d1001 0xa61fd823f0b55))) (q (q (w 0xd64c781e514c1 0x25fc3b582c11005 0xebc36289868073 0x14620c82148093) (w 0x2c7202fc11f0d31 0x2faa048c1f3125a 0x26611e83fb01a2 0x14ca04ec9bb0c21)) (q (w 0x5dc34f40a186ba 0x2ee5e184af0956 0x5bc05d80a109ad 0x3d415687fc8143) (w 0xdb403c40bb81da 0xfa41d5407986ce 0x11ac352868707a6 0x30e1d482ad01da))))) (q (q (q (q (w 0x30a068c25d0f51 0x1ffc019832f00f2 0x12040eb8881002a 0x2dec48284a110ba) (w 0x2f0c0bb81dd03c2 0xcf4047816a80f3 0x137415482651382 0x5bc0ba80d10fca)) (q (w 0x7845bd81d702ee 0x1e42f9813503ba 0x2845e18177120a 0x1e60ee81e116f6) (w 0x141415e819b0125 0x189446082ff1236 0x136c37b86f30cd2 0x15ec42c811d065e))) (q (q (w 0xbc450787bd10b6 0x23439888310112 0x23c4ab8199002e 0xab40a182a9045a) (w 0x21543f987551016 0x5dc0b7820b0f36 0x16b425081d7039a 0x7845bd8bc30c16)) (q (w 0x9dc009825d03ba 0x1ff2044c0a10be6 0x15ec2bb82b309b6 0x164411682a911a6) (w 0x23600980230b2a 0xd9c1b68a0f0175 0xe0a049c46908ce 0x23411682ff0552)))) (q (q (q (w 0x1a8c33486f10b2a 0xcc01180930d52 0x2241f38b7b0026 0x12cc24081d70416) (w 0x7845e1860b0b5a 0x2842f9827703ba 0xaa41f3819c8113 0x2243b58775055a)) (q (w 0x1284259848103ae 0x7845e1860b0b5a 0x75c111408983ba 0x2360ee81e116f6) (w 0x1f3c36089271535 0x1e400a8089011a 0x18bc503859280f3 0x15dc424884b09b6))) (q (q (w 0xcc16287bb0af6 0x4c15480ed045a 0x21044268211055a 0x12040eb80791246) (w 0x182c2d684a116f6 0x1e65e181e103ba 0x1e457a8b5b1209 0x7740f0817716f6)) (q (w 0x1e65e184a10956 0x22625987791209 0x2962046c5c114e1 0x134a049c1c702ee) (w 0x2d4c0ba80930d8e 0x2861d480328127 0x71c2b481bb09f9 0x2ee04984a105aa))))))) (q (q (q (q (q (q (w 0x1145058079010d 0x11616a81c702ee 0x1e40fe85e703f5 0x1140bd806103d2) (w 0x6d415482ad00d6 0x5d460b860b0afe 0x24c25982d5038e 0x91a022c0a10176)) (q (w 0xf1433b879d06da 0x57c5ee807b042e 0x18a407f8065183a 0xaa4009806b0afe) (w 0x4c478406189ba 0x1374030857f00ce 0x18040f081db011e 0x5dc0b780450aae))) (q (q (w 0x2ec04984a105aa 0x282459240458142 0xf14536810080c3 0x66455c87c70e4a) (w 0x5bc1f382c5011e 0x2ec019857b0902 0x1140e38a0b0026 0x12ac0ba84e502ee)) (q (w 0xb143dd40878126 0x4c022857b010e 0xcf414888f0810f 0x23c5c9816304ca) (w 0x21c47382a909ba 0x11416a816f02ea 0x5dc48280130176 0x1142bd81970126)))) (q (q (q (w 0x15ec250801d0026 0x760098093008a 0x11400e80611209 0x24c25081c702ee) (w 0x5845bd8120803b 0x233c027800f03b6 0x3e00982d5003a 0x29d200ec01303ed)) (q (w 0x1b3439e8a8509b2 0x29e438683db07ce 0x1c940b3872f0136 0x5416282630e52) (w 0x1cac160848d06da 0x3d45294045803a 0x123402287290576 0xe241c8853c808b))) (q (q (w 0x20d412a809e80c3 0x21e4c78947011a 0x1d0c3ab814b0e99 0x24e0a18776811b) (w 0x27e5e381e50aa9 0x2eda043c035010d 0x2542fa40a1858e 0x170416e80a10e46)) (q (w 0x2ee03d8664812b 0x256409c813d0216 0x543fd82c50f8a 0x21d413d88448187) (w 0x34627884eb10aa 0x924052c0a5000d 0x3d6355866681ab 0x2b206cc0d90681))))) (q (q (q (q (w 0x29d44a280b50162 0x13c01c40b58476 0x34c33740ff8562 0x19843e5411d819a) (w 0x43c51c8a6a823f 0x29040698ab9033e 0x486469823b058a 0x6c412d8a730da5)) (q (w 0x13c0878a4f14d6 0x4ce019836d0476 0x4cc4c4810b0151 0x138c3e381210322) (w 0x1d9c46987c9091a 0xb142fb84d90af6 0xc405a40a987b2 0xb1446987c90476))) (q (q (w 0xf64054857b0243 0x29e43e340a988ca 0x12343dd83e70ae6 0x15ec01189850ece) (w 0xcc16285f70152 0x2a402d88d28153 0x7dc54d40a98af6 0x26ac0258bae8267)) (q (w 0x3f401180df149e 0xb2c5d8413591a6 0xf8c215415f9576 0x4e403280c50202) (w 0x57a080c0fd175e 0x24540808abb02a2 0x1eec1f384670d46 0xb143a388d30046)))) (q (q (q (w 0x1f2402d803306da 0xb142b987c7026a 0x234a02dc57b11a6 0x16c05441018926) (w 0x10c55c405b8266 0x2d1c5d781390156 0xb1446987bf01fa 0x193403d878e8087)) (q (w 0x1ec1d940ab8276 0x120c2bd8042826b 0x2a4099805b0902 0x2a62bb87fc80b7) (w 0x5407d81350f1d 0x8d43c740f981f2 0x3ee07c8015025e 0x3ec03d83ef0f1d))) (q (q (w 0x193401188d5002a 0x3e601188d501f2 0x3e207dc077175d 0x2b4c5d7412f8926) (w 0xf9c21786990d0e 0xcbc33b866b06da 0x2a044ef8577016a 0x4bc06280cd01a6)) (q (w 0x3e407d81670066 0x2444157412f88ca 0x58e0fb80f882bf 0x4bc5d783ef0175) (w 0x16c07c816301f6 0x64c02c8b8c8177 0xb042468a7880b3 0x106a07cc0330046)))))) (q (q (q (q (q (w 0x1941d886830d9e 0xdb419784db027e 0x62c4cb40fb8066 0xcbc373412f84ea) (w 0x19ac1f380f882c7 0x277c2bb80b50cee 0x3340b384651502 0x9ac09840f981a6)) (q (w 0x6f4087814f055e 0x472098c0d300ee 0x2ec2fb813101f2 0x1bd44af846681f3) (w 0x19dc17a83e706da 0x8e433288ef0cd6 0x80409f411d845a 0xabc53589a704da))) (q (q (w 0xcc0568577023a 0x474097413182ce 0x4c44cb8a410aee 0x59c05d805b0066) (w 0x188c24680f90bee 0x3ec3be411d81f2 0x1dcc056877f0aee 0x292098c77b02ce)) (q (w 0x16442cb803f0b6e 0x1bc41d8801b085e 0x1a8c34389d5122a 0xdb426d846d0d4a) (w 0x15dc3bf877d07ce 0x97c00b818b1482 0x1dcc197813101da 0x4743bd87630ede)))) (q (q (q (w 0x540b380f912b2 0x16c01182ef0066 0x2aa052c1f70176 0x294c05440f99716) (w 0x5407c80ed0066 0x49c06e842e823b 0x1aa43518643122a 0x3761f38bab08d2)) (q (w 0xe423281f10239 0x8c46a85f70176 0x1eea01cc015014a 0xea41ed83e70056) (w 0x92c3e3402b8066 0x5bc3dd82eb0c1e 0x5f44c689890572 0xa541da822d0462))) (q (q (w 0x4fc015827104e6 0x22b401983a908ca 0x163446982c50f8a 0x7045f885fe8057) (w 0xdb434a87c7125e 0xf9c02c842f06ce 0x1a0455c87bb065e 0x1f144568033018a)) (q (w 0x17dc011898511a6 0xe41628767091a 0x29602d858d09ce 0x27e025809f0495) (w 0x1c9434986a7019d 0x1f1c04f898900e2 0xf9c02c80fb06ce 0x9dc0f687bb065e))))) (q (q (q (q (w 0x4fc01580650106 0x163427380a5052a 0x16c3e288ad0066 0x12342fb898511a6) (w 0x1d9c01187470286 0x1502015c039058a 0x293c05682610382 0xb1445687c90242)) (q (w 0x1194015807191a6 0x1862015c03900b6 0x7140be87bb0d86 0x37c52084d90062) (w 0xcc23287c90242 0x26143b3805b0f8a 0x43c55c80ed0046 0x22b42fb88d30056))) (q (q (w 0x372018c2c50072 0x1eea041c033065e 0x3b4018808303ea 0x12343a381430056) (w 0x8c2fb8767130a 0x16c16287c5115a 0x8446d402b8072 0x1eec06b82130572)) (q (w 0xb1445680330752 0x86038858d11a6 0x22b424084830085 0x47a018c02b0072) (w 0x2c5408d82b100d6 0x1a541b6892f0f8e 0x31455c842f02c6 0xb143e2832f115a)))) (q (q (q (w 0x1c401083e70066 0xe4469802b01fa 0x404018846500b6 0x28a010c0390056) (w 0xc6010802b8026 0x107c2f540398aee 0x1c62021c4d318da 0x294c4f280f31492)) (q (w 0x227c107805b808a 0x1fb43fb878d0066 0x32c13b80390ffa 0x1f3c3a581ed0422) (w 0x78c15881f10ed6 0x10c5058387087a 0x11d406d82190612 0xc4009828f051a))) (q (q (w 0x1fe42fb84650042 0x63c02d4071802a 0x115c505838700e2 0x1e340198043087a) (w 0x1ff43fc87ed0fee 0x84406582770072 0x1dac3e7874b03da 0x119400a80db03e2)) (q (w 0x8642fb83090562 0xc4147828d08ea 0x142021c0210026 0x17a42698c6d0af6) (w 0x119406d83a70086 0xa3c14684750bee 0x10e01080310026 0x904028c57b0ff5)))))))) (q (q (q (q (q (q (q (w 0x1fd42418b7f0782 0xc40f682110086 0x5401c87fd0026 0x23fa021c0210066) (w 0xc42fb817503de 0x11d202dc0430042 0x197a038c0130502 0xc1c022820b0562)) (q (w 0x1ff4019812d0616 0x1c44bd876b0072 0x84018804300b6 0x1c44bd81f1002a) (w 0x8400a846500b6 0x82021c0430062 0x28cc23540458616 0x1b7c0838bbd03e2))) (q (q (w 0xf1415b89f700ca 0x8641108a5f0e52 0x1194022820b043a 0x1ff41b680310042) (w 0xe601980150072 0x32c022c2c900a1 0x7b410884cd0e96 0x10c400803904ee)) (q (w 0x8400980150f9e 0xbc07740318062 0x4c0fb8030805f 0x6c3d240218042) (w 0x53a01cc15902ba 0x53433482ff0562 0x9dc2a3875d0d16 0x59c1538881109a)))) (q (q (q (w 0x42c17787e50af6 0x20ec335873d07d2 0x1fc03d807700e6 0x53a021c81700ca) (w 0x205c17787e5046a 0x9f422482c880a3 0x1cc078804280b7 0x45c3f28541027e)) (q (w 0xabc40b819705de 0x8442e80150ffe 0x4c08c4043911e 0x9d2021c04300e3) (w 0x1f940de81850a82 0x205c16282ef0f92 0x10c38082cd0e5a 0x21dc15582af03b2))) (q (q (w 0x142021c0150ffe 0x1f243f2814f00f6 0x1ffc40b82c505de 0x87c0844051802a) (w 0xa7c02880130fca 0x10c00a87ff10ee 0x1ec03b866a80a3 0x223402d875c80ff)) (q (w 0x4fc0fd80c50107 0x15ec440807f1876 0x59c11c8185109a 0x65417787c90fca) (w 0x94416a8817058a 0x1ffc02882ad161a 0x2202028c043002a 0x15ec062806b0106))))) (q (q (q (q (w 0x8e4426807f027e 0xbbc3e487e502ce 0x543ff8817058a 0xfe420040838086) (w 0x13bc4cd80b7161e 0x1f9417b87c90aee 0x8442e80830026 0xea40218051111e)) (q (w 0x10e00a87ff0066 0x1f94335807f0765 0xb14177810f0f92 0x1ffc0598071102e) (w 0x4ba028c043002a 0x1f243f2866b01a6 0xb14177810f0216 0x10c00a87ff102e))) (q (q (w 0xc1a021c07100a2 0x268c0d44051849e 0x6d4007822280e3 0x20e149806680ff) (w 0x1c445ca83ef057d 0x2360a982fb011a 0x39204fcbd50085 0xdea052c56f0632)) (q (w 0x86406080a10b92 0x28616681d3043a 0x2b616685771869 0x30405681f91519) (w 0x6fc12140ad843a 0xc14009805d0192 0x17616680a1015a 0x28402e81b50445)))) (q (q (q (w 0x77c51e405d8026 0xb3400983070612 0x152c04a40a182ea 0x2dec61a89b308de) (w 0xb3449f80130b82 0x1c415440958142 0x1ea2038c2cd127e 0xb3449f80130352)) (q (w 0x254166807100a2 0x30bc2a48c3480a3 0xc1c51e825713e2 0x14405082cd0026) (w 0x19241298c3480a3 0x133c04e40718392 0x1e2416c8bf8812b 0x28607b8400813b))) (q (q (w 0x200a056c08d0e99 0x5449880318062 0x2ee1fb8042816f 0x10a060c5a30085) (w 0x163420240c987ea 0x36e11d8042819f 0x10a06fc9f50085 0x290402140e594c2)) (q (w 0x3c62c689d681df 0x2ca2079ca290085 0xe6402140fb8b1a 0x41e2c68b6a8203) (w 0x2c2a084cbd70085 0x16345a041178b1a 0x4762c689d28233 0x10a08fc5530085)))))) (q (q (q (q (q (w 0x2a5c02141218c42 0x4b64678042824f 0x10a098cb2b0085 0x1e2402141539192) (w 0x5765e8804282b3 0x10a094c58d0251 0x1634507416b8fce 0x60e51b804282e3)) (q (w 0xeda042c0850085 0x2a8402141878b1a 0x64e2988042831b 0x3da0cac58d03a9) (w 0x16341ad40f78b1a 0x67615a8042832f 0x10a008c0110085 0x4ac021404f809e))) (q (q (w 0x68e2c682a08257 0x27020d4c58d0365 0x293c02141ab8b1a 0x5262c681488363) (w 0x10a0d9cbf90085 0x89402141bf96aa 0x67e0cf80428387 0x10a0e2c58d161d)) (q (w 0x2640214035806a 0xa601480428133 0x34207fc0ff0085 0x21c02140d18b1a) (w 0x2d605a8042810f 0x1fa0e3c4790085 0x1634121407f8b1a 0x1c62c680708393)))) (q (q (q (w 0x282021c09d0085 0xbbc011409d8b1a 0x216c010888a8143 0x73e55a86ea839b) (w 0x7463e680210f79 0xc600a80310fe5 0x2a62046c1510119 0x92400341d38782)) (q (w 0x229c28d85e2800f 0x75e35684c883ab 0x17600a805d0ff5 0x28c41f845d0fe9) (w 0xb840288013002a 0x541b540a38966 0x25c25980a303b7 0x25c0ed40818102))) (q (q (w 0x24a040c4b30102 0x86c406409382a2 0x1d9a049c0ad0126 0x18a04bc073058a) (w 0x50c55340638532 0xf440318073012e 0x24c01e819906c6 0x8c01e8905028e)) (q (w 0x20404984ab095e 0x8bc2058b1c807b 0x5aa031c9170782 0x42404f819d015e) (w 0x2e1c08987bc80e7 0x1940628917027e 0x7cc0a28a870d5a 0x2060e581510782))))) (q (q (q (q (w 0x12843de836d02d1 0x1f1c05280f10902 0x2043df8b470ae6 0x1f2c0d58449064e) (w 0x1ed41458189035e 0x22b43dd81cb0f86 0x2b12049c051154e 0x2ae408582750322)) (q (w 0x1af41dc808f134e 0x14445687c30126 0x1ac40ea81aa8127 0x54404081f3064e) (w 0x20613e84490396 0xac43de80f505fd 0x1a4c038822b029a 0x1efc51f85730e4a))) (q (q (w 0x1f2c224827d0102 0x23c087818903f6 0x38c0628ab9154e 0x1ed43e187bb0126) (w 0x1e5a038c051115a 0x255c03e867706da 0x1c2040c0ed0216 0x2ebc5e340718af6)) (q (w 0x276404e81c50026 0xea40a4811503ce 0x15ec0e881130396 0x1e3a038c57300e2) (w 0x23fa049c10d0222 0x11d204bc30704b6 0x5cc0bc80a1003a 0x244a04ec7df02ee)))) (q (q (q (w 0x4940a7409f8942 0x182a051c23701f6 0x8443e8ab705c6 0x13dc27c817310ae) (w 0x267443c40a5802a 0x218c052823700ea 0x15ec00a87f902ce 0x27c08980a2814b)) (q (w 0xcc1d483230642 0x15dc0b384f9024e 0x29400a87f909e6 0x5e40b9840d0a6a) (w 0x3b406e409f82ee 0x182c24082b100b2 0x21f44898089007a 0x215c01083e706da))) (q (q (w 0xcbc0528759013e 0x15dc3f0879910e6 0x1fe4093857b02ce 0x54019840d0a6a) (w 0x13dc27c831d09e6 0xf60bb817902e6 0xf601e80130139 0x102202cc8f90991)) (q (w 0x10c41ff831b082a 0xf450540898162 0x3601e800c813b 0x41a04fc03d0201) (w 0xf45c840a3807a 0x2b601e83b8814b 0x9a057c03d0245 0xf43964027807a))))))) (q (q (q (q (q (q (w 0x37601e818e8163 0x23a071c03d0209 0xf41e3408f807a 0x38601e80e081e3) (w 0x7ea01ec03d00e5 0x1ce0ba8285004e 0x1d3a07ac0150fd9 0x15d440e40fb888a)) (q (w 0x52c4b781d68203 0x208c3b7889b0782 0xc3424084a10952 0x9740fb4105861e) (w 0xeec211410781ea 0xc3444d83ab1046 0xbf45424109861e 0x1284251882d01fe))) (q (q (w 0x2014189830f0902 0x20a408387d30026 0x14c0d880f481ff 0x1f4c07f811108fa) (w 0x3d2029c573020e 0x36c0b640ff852e 0x41c3e980ff0fda 0x14e2bd80530ae6)) (q (w 0x10f42f1827d0e9d 0x20b42be881d0212 0x1a2436786fb150a 0x147436486c31146) (w 0xc4c187830d15d6 0x41c3e98013100a 0x3942ab824481ff 0xc3c542882d0942)))) (q (q (q (w 0x1b2072c8290626 0x14840c086510c5a 0xc4c18684ff0a0a 0xf1408380030002) (w 0x27e434483ab0762 0x207407286d10daa 0x20a407f882b0afa 0x209c0f5830f061a)) (q (w 0xb12029c57700a6 0x1edc08387d30026 0x16a2029c05300db 0xc3c18683c101f6) (w 0xcc072c81f0622 0xd1a07dc0531046 0x3fe08387d30176 0x10f43a7815103a5))) (q (q (w 0x2014187830d023e 0x208c08387d30026 0x3ea084c0fb00a6 0x3fe08483a901fe) (w 0x20b404f8105010d 0x3fc2b98829150a 0x1f4c00988050626 0x1a0c36780fb020e)) (q (w 0xc3c02988231136 0xa1c23d409f861a 0x20a4542882d020a 0x1a0c3678013100a) (w 0x20ac5758827049a 0x226c34289f9013e 0xc3418780531046 0x2ec08387d30626))))) (q (q (q (q (w 0x2bac413857301f6 0x1a144fc809f1056 0xc4c187830d1136 0x404029c0531046) (w 0xdf414380de813f 0x27c04c80d90cc6 0x3ec05d8053103a 0x162029c1070fa6)) (q (w 0xeaa02cc311061e 0x21c1dd882d1486 0xc3c186845315c6 0x14c1d480110626) (w 0x120c043882c8133 0x23454c8059087a 0x4404c88230782 0x4c402830f061a))) (q (q (w 0x20a401983a91042 0x16602981070fa6 0x13a4043c2c50f6d 0x14c0098059016a) (w 0x21a02cc1070fa6 0x1f4c00980590aee 0x844104059820e 0x1f4a010c82d00a6)) (q (w 0x1eda043c10701ae 0x4c40282f10af6 0x29da046c1070fa6 0xc4c186882700be) (w 0x21c046881f1056 0x3ba02fc059018a 0xb5402740878a26 0xa40c1866301e2)))) (q (q (q (w 0x6940108191010e 0x17c07780db04e2 0x208a014c1070fa6 0x10f444d83ab1562) (w 0x147436488bb0d12 0x44014882715d6 0x14c189830f061a 0x3bc0be80591056)) (q (w 0x36c02f827104ee 0x461d481070fa6 0x13c411800f11b9 0x2d416880e5025a) (w 0x69401080530022 0x17c07780db04e2 0x3d401981070fa6 0x193c32d815a8023))) (q (q (w 0x165c0cd81810b66 0x26d4282889d0b22 0x10a434c86951182 0x59c40f874f0892) (w 0xc3441380150fda 0xc4400280010626 0x1b40f581070fa6 0x604680111056)) (q (w 0x27541d585810489 0x18cc2c886f30d0e 0xc44189830f061a 0x66c01240058022) (w 0x227412285430b2e 0x23044ea89b50a0a 0xc3c18686990d2a 0xc4400188250626)))))) (q (q (q (q (q (w 0x20a403681eb0022 0x194097813e8007 0x1a242cb83b1045a 0x13fc46086c90de6) (w 0x31421e85eb0a36 0x16b400183570852 0x209c40f8577000a 0xc3c186808d02ce)) (q (w 0x1b400883110626 0x3d414b81070fa6 0x1b2000c81d0002 0x32000c0010afa) (w 0xb640ac400384fe 0x80c01540058326 0x8610e84748023 0x4c183830b05b6))) (q (q (w 0x7b4015802592ba 0xfc450840298022 0x14ca027c119063e 0x17bc22a85ed1516) (w 0x1ca2029c57b03da 0xcc10582210c0e 0x1c0c312830b002a 0x16bc28e82790bbe)) (q (w 0x1d2c00987cf1002 0x13a02cc0150ff6 0x15ec02c8053023a 0x54014880303da) (w 0x7b4183802b0022 0x7b401280b68023 0x7dc008801300d2 0x14404540118026)))) (q (q (q (w 0x82014c0130022 0x8600980690432 0x11d2015c57b00b9 0x4c03483dd124e) (w 0x13e00880510042 0x9e406582c90055 0x13c400874b099a 0x1443e780690422)) (q (w 0xae00980150022 0x94015802907f9 0x44028801300d2 0x2a141b882d68053) (w 0x10ac216858f0652 0x1fd401784d3087a 0x125c31a89170d9a 0x1bac36f84810936))) (q (q (w 0x15644fb85630d2e 0xa440187f70f1a 0x1f3c00882110196 0x5401983c50026) (w 0x2ef43b580a90282 0x82c11080210e52 0x1a4183830b0562 0xae00980150e96)) (q (w 0x1fec017c57b00d1 0x200413c84cd0592 0x44108874b0196 0x4600a80130f9e) (w 0x2b6404989e70411 0xc240ec82a30156 0xa34147802108ea 0x1a401983a90022))))) (q (q (q (q (w 0xa400980b7002a 0x4c03485770056 0xba008c01303ee 0x2aa010c013003a) (w 0x74034800b002a 0x26ec3fa40298026 0x16b404b89c50ba2 0x1a5449784e10182)) (q (w 0xf6c0648471085e 0xcbc40187fd0ab2 0x1dac00580330ff6 0xa4034807b1372) (w 0x543e7874b0196 0x84130803d0422 0x4c008801d016e 0x44010826102ba))) (q (q (w 0x2e00e80130016 0xea400a82a30155 0x4c00e80690066 0x4c05b800b0126) (w 0xb22005c015003a 0x15dc0054011899a 0x2e009801d00d2 0x32c13b80111001)) (q (w 0x1f3c01281ed0422 0x15ec02e80150e96 0x2c009801d00d2 0xa3414784748043) (w 0x2c49380250042 0x2e009801d00d2 0x4e01a82290365 0x45c3c781370aa1)))) (q (q (q (w 0x14140be89210352 0x1ff4130801309b6 0x8c46b80f90aee 0x7d4491832f09f6) (w 0x2c05080150f9e 0xdac167401d8066 0x8600580150fea 0x1a440ee809500f1)) (q (w 0x840528577003a 0x235c21686991182 0x7d4491832f0046 0x2c05080150f9e) (w 0xdb40b1401d8066 0x1ff413081b30fe6 0x15dc24082290942 0x2dfc3fa84d301f2))) (q (q (w 0x235c019801d087a 0x1f3c0fa89230046 0x13ec00580a1002a 0x109c0be82d2803b) (w 0x1e3c09487f31242 0x1ec03b80130126 0x3b43fe826100ca 0x235c07c8577027a)) (q (w 0x248c19784fb0046 0x28400a87cf03ea 0x7406280330016 0x860058502803b) (w 0x1fcc0be83e705a5 0x19c00981110c2a 0x300c07687fd04c2 0xcbc00e80f90aee))))))))) (q (q (q (q (q (q (q (w 0xcc52f80210ff6 0x7d4491802311ae 0x2c05080150f9e 0x1fcc3eb818c8027) (w 0x4443fe82610ff6 0x15dc010813d01da 0x8c46b803301f2 0x543e781f51246)) (q (w 0x19c610800b0142 0x2c1c14280af087a 0x8c46b801302ea 0x2c05080150f9e) (w 0x3e409a80928027 0x235c05080150f9e 0x11200ec00b0046 0x4f400f84cd018a))) (q (q (w 0x1f3c40081f51246 0x5401188d70142 0x7d426640218016 0x2c00a80a10f9e) (w 0x2eac31c817e804b 0x13a40ce4029865e 0x1d43fa80250052 0x1e3c05989290ff6)) (q (w 0x19403d8077026e 0xcc07c80ed0042 0x7d4491802311ae 0x1fcc00580a10f9e) (w 0x8600a8801003a 0x4e00e80310026 0x123c33d8adf06e5 0x8bc497861f062a)))) (q (q (q (w 0x104053801900c6 0x74c16186ad0d5e 0xf040a2809103e6 0x2dfc0008033065e) (w 0x54401878d1246 0x27da012c03108ca 0x740184029839e 0xa2c0ca85770086)) (q (w 0x235c05087cf0026 0x7600a800b0046 0x35c00f80111245 0x4c0c28273018a) (w 0x8c46b80a10f9e 0x4600a88010016 0x8200ec01d0041 0x2c05087cf0516))) (q (q (w 0x4400fc0150026 0x224041809c8023 0x92010c0d714e2 0x843fa836b000a) (w 0xc0c06b8577036e 0x440ca827304de 0x235c00981850ff6 0x28400a87cf0046)) (q (w 0x15ec00e801f0016 0x16005802311ae 0x6e40e1825b0109 0x36c09881b10312) (w 0xc0c5c9810f037e 0x2af40cb4011800a 0x2e4c0878011019e 0x285a008c0050606))))) (q (q (q (q (w 0x2a9c3e588a704fa 0x253c04d806b0e26 0x3dc3e384810ece 0x1f340d1829b01c6) (w 0x2e4c0dc808f03a2 0x5bc00880230472 0xb143dd800500e2 0x27640e840138016)) (q (w 0x9c455c81b9011e 0xb14038816f0026 0x4e2bd80050016 0x96c5e581b901e1) (w 0x6244c4819f021e 0x3cc09082710d1a 0x4c0a980db0262 0x1400582c50022))) (q (q (w 0x3dc4a7401183ea 0x1243e54013800a 0x5c41e286030bda 0x194037804d0e4a) (w 0x92c0e082c50066 0x1f1c09f80050016 0x4c3de83e70c1e 0x1f140fa87bb065e)) (q (w 0x140878033058a 0x44510822d0016 0x4c0e8401d8012 0x7d400582c5003a) (w 0x1ef40a489d88027 0x14143648abf035a 0x9ac08d87c709b6 0x5bc0d38013018a)))) (q (q (q (w 0xcbc0028009131a 0xb143e281f50f76 0x5f401980110016 0x4e4a780048013) (w 0x15a40c382e502e1 0xf9c30787c70376 0x4c0e887bd05aa 0x9c41da8027045a)) (q (w 0x5f40048ab9158a 0x7d43dd80050066 0x4400582c50f8a 0x31402d8aa68013) (w 0x240fd82730f96 0x7d43dd80050046 0x4400582c50f8a 0x43c4e581b08013))) (q (q (w 0x2c16281211312 0xa52004c009000a 0x440028009019a 0x4e00288d10013) (w 0x9ac0048005066e 0x43c033401d841a 0x1400482a7003a 0x1c5402d8664803b)) (q (w 0x8c087829d13be 0x31400482a70022 0x7ec005820d01a6 0x4a008c01d000a) (w 0x2600480110c9a 0x2d40d689750101 0x34c54089570aee 0x7b401983a9018a)))))) (q (q (q (q (q (w 0x14089810f0012 0xfc06380068023 0x10bc17a85910032 0x245437883b10036) (w 0x1a94351868713aa 0x2041f3836d09b6 0x255c0aa87450cee 0x43c05083a9002a)) (q (w 0xcbc00580050216 0x352003c0010066 0xbd41d88591007e 0x541b684db0036) (w 0xcc197800b0142 0xa009c00107ce 0x1540078889160e 0x7b400281cd1282))) (q (q (w 0x4a00ac43d0012 0x1a8c34389d50de2 0xb4c03e81570d4a 0xf9c019832f06da) (w 0xd1401b802c8027 0x121c48c834b02f6 0x540638bab1462 0x21c43d2875b0efa)) (q (w 0x3f407681ed0026 0x1c00b8011065e 0x1408984fb0aee 0x4e00480330752) (w 0x544d6817b0e75 0xdb41b7875b0efa 0xe423680d106d2 0x18f44ea86a1136a)))) (q (q (q (w 0x6b434e86990d2a 0x7b413b83e70026 0x1c00880fd01da 0xcc00281130aee) (w 0xe4a009c0010012 0xdc41c580610abe 0x185c18b862b00ae 0x2e41a881810c9e)) (q (w 0x13fc0d080bd017e 0x275407580e90a0a 0x245431e86871182 0x284073869d0d32) (w 0xcbc27d800b058a 0x5600084db0066 0x82c1e282c10051 0xa9403f820910c2))) (q (q (w 0x5ec097800d0e62 0x217c429827f00e6 0x9dc0198449088a 0x1d543ba818b00f6) (w 0x8c00480fd07aa 0x36002800b0226 0x6600582170045 0x6e00280ad04e9)) (q (w 0x3c00d827f0391 0xbfc15882c110c2 0x8c0bd87310032 0x140c5800904ee) (w 0x228c55540198016 0x132c54c86ad06e2 0x284019801910a6 0x1e6c00b800b058a))))) (q (q (q (q (w 0x66000885b09b6 0x640bd83c50e61 0xfc2a140198066 0x193c30b83710762) (w 0x141427f819b0302 0x199c4b788a30d9a 0x3400a80c70032 0x1d541ea885b09b6)) (q (w 0x4c3cd88550eea 0x2842bb8007002e 0x2413b8023058a 0x2c00280fd0226) (w 0x40088033065e 0x1c06d812e800f 0x2f02003c0050022 0x4ac37787cb0892))) (q (q (w 0x3bc05a817d04c2 0xcbc27d81ed0046 0x7440048aa70066 0x36002800b058a) (w 0x28c001c0730005 0x26b406389190696 0x3c31e80dd0e4a 0xdbc3df869d168e)) (q (w 0x2d3c240848b090e 0x145d58a31070a 0x1f04019832f04ee 0x50c00b82c50f0a) (w 0x2c0118009154e 0xc3e540018002 0xb141658449001e 0x2455381ed000a)))) (q (q (q (w 0x457b40038016 0x1d9c00680031462 0x2ae456281d10f7a 0x3b41628033000e) (w 0x3f40858113021e 0x2aea000c00b000a 0xc0a1800f070a 0x7443de876700e2)) (q (w 0xb143e28aa7158a 0x3b400481ed0046 0x3f40858113021e 0xe000800b000a) (w 0x2c069857b0185 0x43c2bd8664800f 0xc00380050216 0x6443e240038002))) (q (q (w 0x59454080ef025e 0x400180db016a 0x43c00481ed058a 0x2c002810b0226) (w 0x23bc4ef86228003 0x43c08580010f76 0x2c0f68005058a 0xe09f80018012)) (q (w 0xc06682670205 0x1eec09a8001000a 0x2c00481ed058a 0x277c32a88ee8007) (w 0x1eec09a800300ee 0x240f68005058a 0x415740078016 0x140018077008e))))))) (q (q (q (w 0x7b416287bb026a 0x1a006c00b0012 0x1eec001800d0402 0x2c00481ed058a) (w 0x4d40e381608007 0x12003c005037a 0x360008009134e 0x1994145805b0ce9)) (q (w 0x4fc06280cd0e2a 0x814038800d0162 0x4d40da81bd000e 0x7b40028023058a) (w 0xc000800b0012 0x1e000813a8007 0x12c55c80010271 0xc00582c5000e))) (q (q (w 0xc01d82ae8007 0xe00480050002 0x57a003c2af0009 0xc1348265026a) (w 0x3600080050012 0x2c16282830555 0x9940d28001000a 0x3e00680090006)) (q (w 0x74454181d901c1 0x9940068007001e 0xb1400480010006 0x4ca000c0050016) (w 0x10016 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h31 h55 h56 h59 h61 h76 h79 h80 h95 h97 h111 h123 h125 h128
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1871702 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4063,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1167,(R Z2114 u97 97),Z3220⟩,⟨⟨Z349,Z4155,Z349,Z349⟩,Z1416,Z2329,Z3680⟩,⟨Z650,Z1643,(R (R Z2616 u55 55) u59 59),Z3861⟩,⟨Z938,(R Z1900 u97 97),(R u56 Z2871 56),Z3959⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4083,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1216,(R u98 Z2161 98),Z3328⟩,⟨(R Z405 u80 80),Z1479,Z2358,Z3735⟩,⟨Z691,(R u98 Z1740 98),(R u56 Z2654 56),Z3898⟩,⟨(R u18 Z986 18),(R u98 Z1944 98),(R (R Z2959 u123 123) u125 125),Z4004⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4114,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1282,Z2227,Z3452⟩,⟨(R (R Z506 u66 66) u76 76),Z1516,Z2380,Z3784⟩,⟨Z788,Z1790,(R (R Z2724 u55 55) u61 61),Z3917⟩,⟨Z1069,(R u56 Z2019 56),Z2992,Z4026⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4132,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u31 Z1346 31),(R Z2274 u76 76),Z3596⟩,⟨Z572,Z1542,Z2513,Z3827⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1839 98),(R u56 Z2767 56),(R Z3939 u76 76)⟩,⟨(R u82 Z1115 82),Z2068,(R (R Z3094 u59 59) u64 64),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4068,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1176 u95 95),(R u34 Z2122 34),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z357,Z4160,Z357,Z357⟩,Z1427,Z2337,Z3686⟩,⟨Z654,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2623,Z3866⟩,⟨Z952,(R u34 Z1906 34),(R (R u56 (R Z2883 u55 55) 56) u64 64),Z3983⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4093,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1232 u120 120),(R (R Z2191 u47 47) u59 59),Z3341⟩,⟨(R u1 Z424 1),(R (R Z1495 u95 95) u125 125),Z2365,Z3741⟩,⟨Z695,Z1751,(R u56 Z2666 56),Z3902⟩,⟨(R u82 Z1007 82),Z1958,(R Z2963 u125 125),Z4012⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4118,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u18 Z1297 18),Z2233,Z3491⟩,⟨Z521,Z1528,(R (R Z2459 u47 47) u64 64),Z3791⟩,⟨Z792,(R Z1795 u97 97),(R u119 Z2730 119),(R Z3923 u76 76)⟩,⟨Z1074,(R u56 Z2031 56),Z2998,Z4031⟩⟩,⟨⟨⟨Z307,Z4138,Z307,Z307⟩,Z1375,(R (R Z2299 u47 47) u61 61),Z3619⟩,⟨Z588,Z1551,(R Z2539 u97 97),Z3831⟩,⟨(R u82 Z901 82),Z1854,Z2788,Z3944⟩,⟨Z1126,Z2077,Z3117,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4072,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u56 Z1191 56),(R u98 Z2145 98),(R Z3229 u128 128)⟩,⟨⟨Z378,Z4167,Z378,Z378⟩,(R Z1441 u76 76),Z2342,Z3710⟩,⟨(R u79 Z659 79),(R u34 (R u1 Z1668 1) 34),(R u119 Z2632 119),Z3875⟩,⟨Z963,(R u34 Z1917 34),(R (R Z2933 u59 59) u61 61),Z3987⟩⟩,⟨⟨⟨Z158,Z4104,Z158,Z158⟩,Z1262,Z2200,Z3395⟩,⟨(R u65 Z447 65),Z1500,Z2370,Z3760⟩,⟨(R Z720 u80 80),Z1764,Z2693,Z3908⟩,⟨Z1023,(R (R Z1984 u47 47) u55 55),Z2968,Z4017⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4123,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1319 82),Z2254,Z3505⟩,⟨Z554,Z1533,(R (R Z2482 u111 111) u128 128),Z3805⟩,⟨Z796,(R u34 Z1815 34),(R u119 Z2742 119),(R Z3928 u76 76)⟩,⟨(R u18 Z1087 18),Z2052,Z3015,Z4035⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4143,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1390 u95 95) u123 123),Z2309,Z3639⟩,⟨Z625,(R u63 (R u31 Z1562 31) 63),(R u34 (R u18 Z2561 18) 34),Z3837⟩,⟨(R u82 Z907 82),Z1868,(R Z2805 u120 120),Z3949⟩,⟨(R u31 Z1140 31),Z2091,(R Z3121 u123 123),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4077,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1210,(R u98 Z2154 98),Z3321⟩,⟨(R Z400 u80 80),(R u31 Z1449 31),Z2348,Z3721⟩,⟨Z669,(R u98 Z1735 98),(R Z2644 u123 123),Z3879⟩,⟨Z970,(R u98 Z1937 98),Z2946,Z3996⟩⟩,⟨⟨⟨Z194,Z4109,Z194,Z194⟩,Z1273,(R (R Z2221 u111 111) u123 123),Z3433⟩,⟨Z460,Z1508,Z2376,Z3764⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z1780,Z2706,Z3912⟩,⟨Z1057,(R Z2006 u111 111),Z2977,Z4022⟩⟩,⟨⟨⟨Z261,Z4127,Z261,Z261⟩,(R u82 Z1331 82),Z2266,Z3553⟩,⟨Z558,Z1538,Z2488,Z3810⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1828 98),(R u56 Z2755 56),(R Z3933 u76 76)⟩,⟨(R u82 Z1107 82),(R Z2062 u120 120),Z3085,Z4040⟩⟩,⟨⟨⟨(R u79 Z341 79),Z4150,(R u79 Z341 79),(R u79 Z341 79)⟩,Z1404,(R Z2324 u111 111),Z3661⟩,⟨(R u79 Z645 79),(R u31 (R Z1574 u15 15) 31),(R u98 (R u82 Z2587 82) 98),Z3854⟩,⟨(R u82 Z914 82),Z1888,(R u127 (R u119 Z2849 119) 127),Z3954⟩,⟨(R u119 Z1159 119),Z2103,(R (R Z3198 u61 61) u64 64),Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4064,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u119 Z1168 119),(R Z2115 u97 97),Z3221⟩,⟨⟨Z353,Z4156,Z353,Z353⟩,Z1421,Z2332,Z3682⟩,⟨Z651,(R (R Z1653 u80 80) u95 95),(R (R Z2619 u55 55) u59 59),Z3862⟩,⟨Z941,(R Z1901 u97 97),(R u56 Z2872 56),Z3960⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4085,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1222,Z2166,Z3333⟩,⟨Z406,Z1481,Z2359,Z3737⟩,⟨Z692,(R u98 Z1742 98),Z2655,Z3899⟩,⟨(R u82 Z997 82),(R u98 Z1948 98),(R (R Z2960 u123 123) u125 125),Z4006⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4115,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1285,Z2229,Z3458⟩,⟨(R (R Z509 u66 66) u76 76),Z1519,Z2435,Z3786⟩,⟨Z789,Z1792,(R (R Z2726 u55 55) u61 61),(R Z3918 u76 76)⟩,⟨Z1070,Z2020,Z2994,Z4027⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4134,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u31 Z1358 31),(R Z2275 u76 76),Z3606⟩,⟨Z573,Z1545,Z2525,Z3828⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1840 98),(R u56 Z2768 56),Z3941⟩,⟨(R u82 Z1119 82),Z2070,(R (R Z3096 u59 59) u64 64),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4069,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1182,(R u34 Z2125 34),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z361,Z4161,Z361,Z361⟩,Z1429,Z2338,Z3688⟩,⟨(R u79 Z656 79),(R (R (R Z1657 u80 80) u95 95) u128 128),(R u119 Z2626 119),Z3868⟩,⟨Z960,(R u34 Z1910 34),(R (R u56 (R Z2884 u55 55) 56) u64 64),Z3984⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4099,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1233 u120 120),(R (R Z2193 u47 47) u59 59),Z3349⟩,⟨(R u65 Z434 65),(R (R Z1496 u95 95) u125 125),Z2367,Z3756⟩,⟨Z707,Z1752,Z2671,Z3903⟩,⟨(R u82 Z1009 82),(R (R Z1979 u47 47) u55 55),(R (R Z2964 u123 123) u125 125),Z4014⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4119,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1302 18),Z2242,Z3495⟩,⟨Z522,Z1529,(R (R Z2460 u47 47) u64 64),Z3799⟩,⟨Z793,Z1799,Z2733,(R Z3924 u76 76)⟩,⟨Z1075,Z2039,Z3003,Z4032⟩⟩,⟨⟨⟨Z310,Z4139,Z310,Z310⟩,Z1381,(R (R Z2300 u47 47) u61 61),Z3620⟩,⟨Z590,Z1552,(R u34 (R u18 Z2551 18) 34),Z3832⟩,⟨(R u82 Z902 82),Z1855,Z2789,Z3945⟩,⟨Z1129,Z2080,(R (R Z3118 u123 123) u128 128),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4073,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u56 Z1192 56),(R u98 Z2148 98),Z3317⟩,⟨Z379,(R Z1444 u76 76),Z2343,Z3716⟩,⟨(R u79 Z660 79),(R u34 (R u1 Z1669 1) 34),(R u119 Z2633 119),Z3876⟩,⟨Z964,Z1929,(R (R Z2934 u59 59) u61 61),Z3988⟩⟩,⟨⟨⟨Z159,Z4105,Z159,Z159⟩,Z1264,Z2205,Z3397⟩,⟨(R u65 Z449 65),Z1503,Z2371,Z3761⟩,⟨(R Z721 u80 80),Z1765,(R Z2696 u120 120),Z3909⟩,⟨Z1044,(R u119 Z1987 119),Z2969,Z4018⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4124,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1323 82),Z2255,Z3506⟩,⟨(R u79 Z555 79),Z1534,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3806⟩,⟨Z797,Z1824,Z2745,(R Z3929 u76 76)⟩,⟨(R u18 Z1089 18),Z2055,Z3016,Z4036⟩⟩,⟨⟨⟨(R u79 Z334 79),Z4144,(R u79 Z334 79),(R u79 Z334 79)⟩,(R (R Z1392 u95 95) u123 123),Z2311,Z3641⟩,⟨Z627,(R u63 (R u31 Z1566 31) 63),(R u98 (R u82 Z2577 82) 98),Z3839⟩,⟨(R u82 Z909 82),Z1877,(R u127 (R u119 Z2843 119) 127),Z3950⟩,⟨(R Z1152 u55 55),Z2093,(R (R Z3122 u123 123) u128 128),Z4055⟩⟩⟩,⟨⟨⟨⟨Z113,Z4078,Z113,Z113⟩,Z1211,(R u98 Z2157 98),Z3323⟩,⟨(R Z401 u80 80),(R u31 Z1459 31),Z2349,Z3722⟩,⟨Z671,(R u98 Z1736 98),Z2647,Z3881⟩,⟨(R u18 Z974 18),(R u98 Z1938 98),Z2947,Z3997⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4111,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1274,(R (R Z2222 u111 111) u123 123),Z3436⟩,⟨Z466,Z1510,Z2377,Z3765⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z1781,Z2710,Z3913⟩,⟨Z1058,Z2011,Z2978,Z4023⟩⟩,⟨⟨⟨Z262,Z4128,Z262,Z262⟩,(R u82 Z1332 82),(R Z2271 u76 76),Z3555⟩,⟨(R Z562 u76 76),Z1539,Z2499,Z3813⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1836 98),(R u56 Z2756 56),(R Z3935 u76 76)⟩,⟨(R u82 Z1109 82),Z2064,Z3086,Z4041⟩⟩,⟨⟨⟨(R u79 Z343 79),Z4151,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1410,(R (R Z2325 u111 111) u125 125),Z3670⟩,⟨(R u79 Z646 79),Z1606,Z2594,Z3858⟩,⟨(R u82 (R Z916 u66 66) 82),Z1892,(R u127 (R u119 Z2850 119) 127),Z3955⟩,⟨Z1161,Z2106,(R (R Z3199 u61 61) u64 64),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4065,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u119 Z1171 119),(R Z2116 u97 97),Z3222⟩,⟨⟨Z354,Z4157,Z354,Z354⟩,Z1424,Z2333,Z3683⟩,⟨Z652,(R (R Z1654 u95 95) u128 128),(R (R Z2620 u55 55) u59 59),Z3863⟩,⟨Z948,(R Z1903 u97 97),(R (R u56 (R Z2880 u55 55) 56) u64 64),Z3981⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4087,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1225,Z2170,Z3335⟩,⟨(R u1 Z420 1),Z1490,Z2361,Z3738⟩,⟨Z693,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u56 Z2664 56),Z3900⟩,⟨(R u82 Z998 82),(R u98 Z1949 98),(R (R Z2961 u123 123) u125 125),Z4007⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4116,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1286,Z2230,Z3488⟩,⟨Z512,Z1520,(R (R Z2456 u47 47) u64 64),Z3787⟩,⟨Z790,(R Z1793 u97 97),(R u119 Z2727 119),(R Z3921 u76 76)⟩,⟨Z1071,(R u56 Z2021 56),Z2995,Z4028⟩⟩,⟨⟨⟨Z300,Z4135,Z300,Z300⟩,Z1369,Z2276,Z3613⟩,⟨Z574,Z1546,(R Z2537 u97 97),Z3829⟩,⟨(R u82 (R u65 Z866 65) 82),Z1850,Z2778,Z3942⟩,⟨(R u82 Z1120 82),Z2074,Z3111,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4070,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u56 Z1186 56),(R u34 Z2137 34),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z375,Z4165,Z375,Z375⟩,Z1433,Z2339,Z3697⟩,⟨(R u79 Z657 79),(R u34 (R u1 Z1663 1) 34),(R u119 Z2627 119),Z3873⟩,⟨Z961,(R u34 Z1911 34),Z2912,Z3985⟩⟩,⟨⟨⟨Z139,Z4101,Z139,Z139⟩,Z1235,(R (R Z2195 u47 47) u59 59),Z3388⟩,⟨(R u65 Z443 65),(R (R Z1497 u95 95) u125 125),Z2368,Z3758⟩,⟨(R Z718 u80 80),Z1754,Z2681,Z3906⟩,⟨(R u82 Z1010 82),(R (R Z1982 u47 47) u55 55),Z2965,Z4015⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4121,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1306 18),Z2250,Z3496⟩,⟨(R u79 Z550 79),Z1530,(R Z2461 u64 64),Z3801⟩,⟨Z794,(R u34 Z1802 34),(R u119 Z2738 119),(R Z3925 u76 76)⟩,⟨Z1076,Z2042,Z3004,Z4033⟩⟩,⟨⟨⟨(R Z321 u15 15),Z4140,(R Z321 u15 15),(R Z321 u15 15)⟩,(R Z1388 u95 95),(R (R Z2302 u47 47) u61 61),Z3632⟩,⟨Z618,(R u63 (R u31 Z1557 31) 63),(R u34 (R u18 Z2557 18) 34),Z3833⟩,⟨(R u82 Z903 82),Z1866,Z2799,Z3946⟩,⟨(R u31 Z1131 31),Z2083,(R (R Z3119 u123 123) u128 128),Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4074,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u56 Z1200 56),(R u98 Z2151 98),Z3318⟩,⟨Z382,(R Z1446 u76 76),Z2344,Z3718⟩,⟨Z663,(R u34 Z1723 34),Z2636,Z3877⟩,⟨Z966,(R u98 Z1932 98),(R (R Z2935 u59 59) u61 61),Z3991⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4107,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1265,(R (R Z2217 u111 111) u123 123),Z3399⟩,⟨(R u65 Z450 65),Z1504,Z2374,Z3762⟩,⟨(R Z723 u80 80),Z1766,(R Z2699 u120 120),Z3910⟩,⟨Z1051,(R u119 Z1990 119),Z2971,Z4019⟩⟩,⟨⟨⟨Z249,Z4125,Z249,Z249⟩,(R u82 Z1325 82),Z2257,Z3517⟩,⟨(R u79 Z556 79),Z1535,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3808⟩,⟨Z830,(R u98 Z1826 98),(R Z2751 u125 125),(R Z3930 u76 76)⟩,⟨(R u18 Z1095 18),(R Z2060 u120 120),Z3017,Z4038⟩⟩,⟨⟨⟨(R u79 Z335 79),Z4147,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1393 u95 95) u123 123),Z2320,Z3652⟩,⟨Z628,(R u63 (R u31 Z1568 31) 63),(R u98 (R u82 Z2583 82) 98),Z3840⟩,⟨(R u82 Z910 82),Z1886,(R u127 (R u119 Z2846 119) 127),Z3951⟩,⟨Z1156,Z2096,(R Z3123 u128 128),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4079,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1213,(R u98 Z2158 98),Z3325⟩,⟨(R Z403 u80 80),(R Z1472 u61 61),Z2356,Z3724⟩,⟨Z675,(R u98 Z1737 98),(R u56 Z2652 56),(R Z3895 u76 76)⟩,⟨(R u18 Z981 18),(R u98 Z1942 98),Z2948,Z3998⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4112,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1277,Z2223,Z3439⟩,⟨Z471,Z1512,Z2378,Z3773⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1782,(R (R Z2721 u55 55) u61 61),Z3915⟩,⟨Z1063,(R u56 Z2017 56),Z2981,Z4024⟩⟩,⟨⟨⟨Z277,Z4130,Z277,Z277⟩,Z1341,(R Z2272 u76 76),Z3559⟩,⟨Z569,Z1540,Z2511,Z3823⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1837 98),(R u56 Z2757 56),(R Z3937 u76 76)⟩,⟨(R u82 Z1113 82),Z2065,(R (R Z3092 u59 59) u64 64),Z4042⟩⟩,⟨⟨⟨(R u79 Z344 79),Z4152,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1413,(R (R Z2326 u111 111) u125 125),Z3674⟩,⟨(R u79 Z647 79),Z1620,Z2597,Z3859⟩,⟨Z917,Z1893,(R u127 (R u119 Z2852 119) 127),Z3956⟩,⟨(R u119 Z1162 119),Z2109,(R (R Z3200 u61 61) u64 64),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4067,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u119 Z1174 119),Z2117,Z3223⟩,⟨⟨Z356,Z4159,Z356,Z356⟩,Z1425,Z2336,Z3684⟩,⟨Z653,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u119 Z2621 119),Z3864⟩,⟨Z951,Z1905,(R (R u56 (R Z2881 u55 55) 56) u64 64),Z3982⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4091,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1231 u120 120),Z2174,Z3339⟩,⟨(R u1 Z421 1),(R Z1494 u95 95),Z2363,Z3739⟩,⟨Z694,Z1746,(R u56 Z2665 56),Z3901⟩,⟨(R u82 Z1000 82),(R u98 Z1950 98),(R Z2962 u123 123),Z4008⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4117,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1288,Z2232,Z3489⟩,⟨Z516,Z1527,(R (R Z2458 u47 47) u64 64),Z3789⟩,⟨Z791,(R Z1794 u97 97),(R u119 Z2729 119),(R Z3922 u76 76)⟩,⟨Z1072,(R u56 Z2028 56),Z2997,Z4029⟩⟩,⟨⟨⟨Z304,Z4136,Z304,Z304⟩,Z1370,(R (R Z2297 u47 47) u61 61),Z3614⟩,⟨Z587,Z1547,(R Z2538 u97 97),Z3830⟩,⟨(R u18 (R Z900 u2 2) 18),Z1852,Z2787,Z3943⟩,⟨(R u82 Z1121 82),Z2076,Z3113,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4071,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u56 Z1189 56),Z2140,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z377,Z4166,Z377,Z377⟩,Z1438,Z2341,Z3706⟩,⟨(R u79 Z658 79),(R u34 (R u1 Z1666 1) 34),Z2630,Z3874⟩,⟨Z962,(R u34 Z1916 34),Z2920,Z3986⟩⟩,⟨⟨⟨Z146,Z4103,Z146,Z146⟩,Z1256,(R (R Z2196 u47 47) u59 59),Z3392⟩,⟨(R u65 Z446 65),(R (R Z1499 u95 95) u125 125),Z2369,Z3759⟩,⟨(R Z719 u80 80),Z1763,Z2682,Z3907⟩,⟨(R u82 Z1011 82),(R (R Z1983 u47 47) u55 55),Z2966,Z4016⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4122,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1316 82),Z2252,Z3500⟩,⟨(R u79 Z551 79),Z1532,Z2472,Z3803⟩,⟨Z795,(R u34 Z1803 34),(R u119 Z2739 119),(R Z3926 u76 76)⟩,⟨(R u18 Z1083 18),Z2046,Z3013,Z4034⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4142,(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R Z1389 u95 95) u123 123),Z2307,Z3633⟩,⟨Z624,(R u63 (R u31 Z1560 31) 63),(R u34 (R u18 Z2560 18) 34),Z3835⟩,⟨(R u82 Z906 82),Z1867,(R Z2802 u120 120),Z3947⟩,⟨Z1135,Z2089,(R (R Z3120 u123 123) u128 128),Z4053⟩⟩⟩,⟨⟨⟨⟨Z88,Z4076,Z88,Z88⟩,(R u56 Z1202 56),(R u98 Z2152 98),Z3319⟩,⟨Z389,Z1447,Z2345,Z3719⟩,⟨Z664,(R u34 (R Z1729 u2 2) 34),(R u119 Z2639 119),Z3878⟩,⟨Z967,(R u98 Z1936 98),(R (R Z2938 u59 59) u61 61),Z3994⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4108,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1268,(R (R Z2219 u111 111) u123 123),Z3432⟩,⟨(R u65 Z452 65),Z1507,Z2375,Z3763⟩,⟨(R u79 Z761 79),Z1779,Z2700,Z3911⟩,⟨Z1052,(R u119 Z1994 119),Z2972,Z4020⟩⟩,⟨⟨⟨Z255,Z4126,Z255,Z255⟩,(R u82 Z1329 82),Z2261,Z3543⟩,⟨(R u79 Z557 79),Z1536,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3809⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1827 98),Z2753,(R Z3931 u76 76)⟩,⟨(R u82 Z1103 82),(R Z2061 u120 120),Z3071,Z4039⟩⟩,⟨⟨⟨(R u79 Z340 79),Z4148,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1394,(R (R Z2323 u111 111) u125 125),Z3658⟩,⟨(R Z639 u15 15),(R u63 (R u31 Z1571 31) 63),(R u98 (R u82 Z2586 82) 98),Z3841⟩,⟨(R u82 Z912 82),Z1887,(R u127 (R u119 Z2847 119) 127),Z3952⟩,⟨Z1158,Z2102,Z3177,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4081,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1214,(R u98 Z2160 98),Z3327⟩,⟨(R Z404 u80 80),Z1478,Z2357,Z3733⟩,⟨Z680,(R u98 Z1739 98),(R u56 Z2653 56),Z3896⟩,⟨(R u18 Z985 18),(R u98 Z1943 98),Z2958,Z4000⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4113,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1280,Z2224,Z3445⟩,⟨Z472,Z1515,Z2379,Z3774⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1789,(R (R Z2722 u55 55) u61 61),Z3916⟩,⟨Z1064,Z2018,Z2984,Z4025⟩⟩,⟨⟨⟨Z282,Z4131,Z282,Z282⟩,(R u31 Z1342 31),(R Z2273 u76 76),Z3582⟩,⟨Z571,Z1541,Z2512,Z3826⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1838 98),Z2763,(R Z3938 u76 76)⟩,⟨(R u82 Z1114 82),Z2067,(R (R Z3093 u59 59) u64 64),Z4043⟩⟩,⟨⟨⟨(R u79 Z346 79),Z4153,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1414,(R (R Z2328 u111 111) u125 125),Z3679⟩,⟨(R u79 Z648 79),(R Z1632 u64 64),(R (R Z2615 u55 55) u59 59),Z3860⟩,⟨Z937,Z1898,(R (R u119 Z2855 119) u120 120),Z3958⟩,⟨(R u119 Z1165 119),(R Z2112 u97 97),(R (R Z3201 u61 61) u64 64),Z4062⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
